//! When a run of the tests ends before its last test. `cargo test` starts
//! the tests by name, so the one here comes first.

use std::io::Write as _;
use std::process::{self, Command};
use std::sync::Once;
use std::time::{Duration, Instant};

/// Set where only whether the tests pass counts, as for a mutant: the run
/// then ends at the first failure, and not when Lean is done.
const STOP: &str = "ACHATES_STOP_AT_FAILURE";

/// Every process below this one: a Lean build would go on without it.
fn descendants() -> Vec<u32> {
    let parents: Vec<(u32, u32)> = std::fs::read_dir("/proc")
        .into_iter()
        .flatten()
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let id = entry.file_name().to_str()?.parse().ok()?;
            let stat = std::fs::read_to_string(entry.path().join("stat")).ok()?;
            // The name, in parentheses, may hold anything.
            let (_, after) = stat.rsplit_once(')')?;
            Some((id, after.split_whitespace().nth(1)?.parse().ok()?))
        })
        .collect();
    let mut found = vec![process::id()];
    let mut next = 0;
    while let Some(parent) = found.get(next).copied() {
        found.extend(parents.iter().filter(|(_, p)| *p == parent).map(|(c, _)| c));
        next += 1;
    }
    found.split_off(1)
}

/// Ends the run as failed, with what it started and its scratch directories.
fn end(why: &str) {
    static ENDED: Once = Once::new();
    ENDED.call_once(|| {
        let _ = writeln!(std::io::stderr(), "{why}");
        let own = process::id().to_string();
        for entry in std::fs::read_dir(std::env::temp_dir())
            .into_iter()
            .flatten()
            .flatten()
        {
            let name = entry.file_name();
            let mut words = name.to_str().unwrap_or_default().split('-');
            if words.next() == Some("achates") && words.any(|w| w == own) {
                let _ = std::fs::remove_dir_all(entry.path());
            }
        }
        // The other tests go on until the last line, and start more.
        for _ in 0..50 {
            let ids = descendants().into_iter().map(|id| id.to_string());
            let _ = Command::new("kill").arg("-KILL").args(ids).output();
            std::thread::sleep(Duration::from_millis(10));
            if descendants().is_empty() {
                break;
            }
        }
        process::abort();
    });
}

/// The memory this process holds, in KiB.
fn memory() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let held = status.lines().find_map(|l| l.strip_prefix("VmRSS:"))?;
    held.split_whitespace().next()?.parse().ok()
}

/// Ends a run that hangs, which would else look like a slow one, or that
/// takes memory without end: the whole run takes about two minutes and
/// 400 MB. A run that ends in time takes the thread with it.
#[test]
fn ends() {
    if std::env::var_os(STOP).is_some() {
        std::panic::set_hook(Box::new(|failure| end(&failure.to_string())));
    }
    std::thread::spawn(|| {
        let start = Instant::now();
        while start.elapsed() < Duration::from_secs(600) {
            if memory().is_some_and(|kib| kib > 3 << 20) {
                end("the tests hold more than 3 GiB");
            }
            std::thread::sleep(Duration::from_millis(100));
        }
        end("a test hangs: the run took 600 seconds");
    });
}
