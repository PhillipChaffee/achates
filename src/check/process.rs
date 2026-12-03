//! Running the C harness and the Lean driver as child processes, under
//! limits on time, memory and silence.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs::File;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use anyhow::{Context as _, Result};

use super::put;

pub(super) struct Ran {
    pub(super) stdout: String,
    pub(super) stderr: String,
    /// `None` when the process was killed for running too long.
    pub(super) code: Option<i32>,
    pub(super) signal: Option<i32>,
    pub(super) timed_out: bool,
}

/// Sends SIGKILL to every process in the group `id` leads.
fn kill_group(id: u32) {
    let _ = Command::new("kill")
        .args(["-KILL", "--", &format!("-{id}")])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
}

/// Runs a command with its output in files, so that a process that fills a
/// pipe cannot block. It is killed when it runs longer than `limit`, or
/// when its output does not grow for `idle`.
pub(super) fn run_limited(
    cmd: &mut Command,
    scratch: &Path,
    limit: Duration,
    idle: Option<Duration>,
) -> Result<Ran> {
    use std::os::unix::process::{CommandExt as _, ExitStatusExt as _};
    let (out_path, err_path) = (
        scratch.with_extension("stdout"),
        scratch.with_extension("stderr"),
    );
    let out =
        File::create(&out_path).with_context(|| format!("creating {}", out_path.display()))?;
    let err =
        File::create(&err_path).with_context(|| format!("creating {}", err_path.display()))?;
    let mut child = cmd
        .stdin(Stdio::null())
        .stdout(Stdio::from(out))
        .stderr(Stdio::from(err))
        // Its own process group, so that a child it forked (the harness
        // runs a call expected to abort in one) dies with it.
        .process_group(0)
        .spawn()
        .with_context(|| format!("starting {}", cmd.get_program().display()))?;
    let start = Instant::now();
    let (mut grew, mut size) = (start, 0);
    let mut timed_out = false;
    let status = loop {
        if let Some(s) = child.try_wait()? {
            break s;
        }
        let now = std::fs::metadata(&out_path).map_or(0, |m| m.len());
        if now != size {
            (grew, size) = (Instant::now(), now);
        }
        if start.elapsed() > limit || idle.is_some_and(|d| grew.elapsed() > d) {
            timed_out = true;
            kill_group(child.id());
            break child.wait()?;
        }
        std::thread::sleep(Duration::from_millis(2));
    };
    // Whatever the leader left behind in its group goes too.
    kill_group(child.id());
    Ok(Ran {
        stdout: std::fs::read_to_string(&out_path).unwrap_or_default(),
        stderr: String::from_utf8_lossy(&std::fs::read(&err_path).unwrap_or_default()).into_owned(),
        code: status.code(),
        signal: status.signal(),
        timed_out,
    })
}

pub(super) fn first_error(text: &str) -> String {
    text.lines()
        .find(|l| l.contains("error"))
        .or_else(|| text.lines().find(|l| !l.trim().is_empty()))
        .unwrap_or("no diagnostic")
        .trim()
        .chars()
        .take(300)
        .collect()
}

/// Most address space a Lean driver or a C harness may use, in KiB: an
/// input that makes either hold more is reported as a crash of that input
/// instead of taking the machine's memory from the other jobs.
pub(super) const MEMORY_KIB: u64 = 4 << 20;

/// One of the two programs that run a function on input lines.
pub(super) struct Runner<'a> {
    /// `c` or `lean`: names its files and its crashes.
    pub(super) tag: &'static str,
    pub(super) prog: &'a Path,
    /// Arguments before the input file.
    pub(super) args: &'a [&'a str],
    /// The longest single call, in milliseconds, of the runs that reported
    /// it (the C harness does when it finishes).
    pub(super) slowest: std::cell::Cell<u64>,
}

impl Runner<'_> {
    /// Runs the program over the lines of `input` and returns its line per
    /// index. An input on which it crashes, or prints nothing for `idle`,
    /// is recorded as a crash, and the run continues after it unless
    /// `stop_at_crash`.
    pub(super) fn run(
        &self,
        dir: &Path,
        input: &[(usize, String)],
        limit: Duration,
        idle: Duration,
        stop_at_crash: bool,
    ) -> Result<BTreeMap<usize, String>> {
        let mut results = BTreeMap::new();
        let mut rest: &[(usize, String)] = input;
        while !rest.is_empty() {
            let ran = self.launch(dir, rest, limit, idle)?;
            let done = self.collect(&ran, rest, &mut results);
            if ran.code == Some(0) && !ran.timed_out {
                break;
            }
            // The line of the input being run was cut off or never begun.
            if let Some((i, _)) = rest.get(done) {
                results.insert(*i, self.crash(&ran, limit, idle));
            }
            if stop_at_crash {
                break;
            }
            rest = rest.get(done + 1..).unwrap_or(&[]);
        }
        Ok(results)
    }

    /// Runs the program once over the lines `rest`.
    fn launch(
        &self,
        dir: &Path,
        rest: &[(usize, String)],
        limit: Duration,
        idle: Duration,
    ) -> Result<Ran> {
        let path = dir.join(format!("{}.in", self.tag));
        let mut text = String::new();
        for (i, l) in rest {
            let _ = writeln!(text, "{i} {l}");
        }
        put(&path, &text)?;
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c")
            // The CPU limit holds in every process the program forks,
            // whatever happens to this one.
            .arg(format!(
                "ulimit -v {MEMORY_KIB} && ulimit -t {} && exec \"$0\" \"$@\"",
                limit.as_secs() + 1
            ))
            .arg(self.prog)
            .args(self.args)
            .arg(&path);
        run_limited(&mut cmd, &dir.join(self.tag), limit, Some(idle))
    }

    /// Records the lines a run printed for the inputs `rest`, in order,
    /// and returns how many it finished.
    fn collect(
        &self,
        ran: &Ran,
        rest: &[(usize, String)],
        results: &mut BTreeMap<usize, String>,
    ) -> usize {
        for l in ran.stderr.lines() {
            if let Some(ms) = l.strip_prefix("ck_max_ms=").and_then(|v| v.parse().ok()) {
                self.slowest.set(self.slowest.get().max(ms));
            }
        }
        let mut done = 0;
        for l in ran.stdout.lines() {
            let Some((i, r)) = l.split_once(' ') else {
                continue;
            };
            if let (Ok(i), Some((want, _))) = (i.parse::<usize>(), rest.get(done))
                && i == *want
            {
                results.insert(i, r.to_owned());
                done += 1;
            }
        }
        done
    }

    /// The result of the input a run stopped on.
    fn crash(&self, ran: &Ran, limit: Duration, idle: Duration) -> String {
        // SIGALRM is the harness's own limit per call, SIGXCPU the CPU limit
        // set by `launch`.
        let timeout = ran.timed_out || matches!(ran.signal, Some(14 | 24));
        let how = if ran.timed_out {
            format!(
                "printed nothing for {} s or ran past {} s",
                idle.as_secs(),
                limit.as_secs()
            )
        } else if let Some(s) = ran.signal {
            format!("was killed by signal {s}")
        } else {
            format!(
                "exited with status {}: {}",
                ran.code.unwrap_or(-1),
                first_error(&ran.stderr)
            )
        };
        let kind = if timeout { "timeout" } else { "crash" };
        format!("{kind}: the {} program {how}", self.tag)
    }
}

/// How long a program may print nothing before the input it is on counts
/// as a crash. The C harness ends a call itself after `CK_SECONDS`.
pub(super) const IDLE: Duration = Duration::from_secs(30);

pub(super) fn c_runner(bin: &Path) -> Runner<'_> {
    Runner {
        tag: "c",
        prog: bin,
        args: &[],
        slowest: std::cell::Cell::new(0),
    }
}
