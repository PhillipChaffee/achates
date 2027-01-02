//! Runs the tries: each try is one theorem with one tier's script and
//! budget, in a Lean file of its own, checked by `lake env lean`. A pool
//! of `jobs` workers takes tries from one queue, so no try waits for
//! another; a theorem's second try is queued when its first ends.
//!
//! A theorem is proved by a try only when Lean reports no error inside it
//! and its `#print axioms` lists only Lean's own axioms.

use std::collections::VecDeque;
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;
use std::sync::{Condvar, Mutex, PoisonError};
use std::time::Instant;

use anyhow::{Context as _, Result, bail};
use serde_json::Value;

use crate::equiv::project::Project;
use crate::equiv::search::Failure;
use crate::equiv::seen;
use crate::equiv::world;

/// One theorem to prove: its name, and its statement up to `:= by`.
#[derive(Debug, Clone)]
pub(crate) struct Goal {
    pub(crate) name: String,
    /// The statement with `TACTIC` where the proof goes.
    pub(crate) text: String,
    /// The definitions both sides unfold to, for the tactic's simp set.
    pub(crate) unfold: Vec<String>,
    /// The digest of every definition either side reaches, for the cache.
    pub(crate) sources: String,
    /// The theorem's own script for the loop tier (`SCRIPT`), one tactic
    /// to the line, when the invariant template fits.
    pub(crate) script: Option<String>,
    /// The proof by another selection's theorem of the same function, for
    /// the transport tier (`TRANSPORT`), when that selection has one.
    pub(crate) transport: Option<String>,
    /// Modules of other selections' proofs the scripts use, imported after
    /// the project's own.
    pub(crate) imports: Vec<String>,
    /// Steps every tier's tactic starts with, one to the line: the
    /// theorems of the callees a call through a function pointer reaches,
    /// and the recursive definitions to unfold once (`dispatch`).
    pub(crate) prelude: Option<String>,
    /// Declarations the theorem's file states and proves before it, each
    /// theorem under [`STEP_BUDGET`]: the steps of a chain (`chain`).
    pub(crate) aux: Option<String>,
}

/// The line before each theorem of a goal's `aux`, which the try's file
/// gives the budget of the theorem's own.
pub(crate) const STEP_BUDGET: &str = "EQUIV_STEP_BUDGET\n";

/// A tier: a label for the report, the tactic it writes and its budget.
#[derive(Debug, Clone)]
pub(crate) struct Tier {
    pub(crate) label: String,
    /// The tactic, with `UNFOLD` where the unfold list goes and `SCRIPT`
    /// where the theorem's own script does.
    pub(crate) tactic: String,
    /// `maxHeartbeats` for one try at this tier.
    pub(crate) budget: u64,
}

/// What one try gave.
#[derive(Debug, Clone)]
pub(crate) struct Try {
    pub(crate) tier: usize,
    pub(crate) budget: u64,
    /// As `equiv_budget` reports them, in the units of `maxHeartbeats`.
    pub(crate) heartbeats: Option<u64>,
    /// Wall time of the Lean run, import included.
    pub(crate) seconds: f64,
    /// `None` when the try proved the theorem.
    pub(crate) failure: Option<Failure>,
    /// The first error, for the report; empty when proved.
    pub(crate) first_error: String,
    /// The `#print axioms` message, when it came.
    pub(crate) axioms: Option<String>,
}

/// The theorem with `tier`'s script as its proof, `budget` (a line that
/// sets one) before it. The theorems of its callees that the script
/// states and proves on the way come first, each under `budget` too:
/// see [`hoist`]; then the goal's own declarations (`aux`), whose
/// theorems' callees are hoisted with the theorem's.
pub(crate) fn proof(goal: &Goal, tier: &Tier, budget: &str) -> String {
    // The statement has `TACTIC` two spaces in: a script's further lines
    // go under it.
    let script = goal.script.as_deref().unwrap_or("skip");
    let transport = goal.transport.as_deref().unwrap_or("skip");
    let tac = tier
        .tactic
        .replace("SCRIPT", &script.replace('\n', "\n  "))
        .replace("TRANSPORT", &transport.replace('\n', "\n  "))
        .replace("UNFOLD", &goal.unfold.join(", "));
    let tac = match &goal.prelude {
        Some(p) => format!("{}\n  {tac}", p.replace('\n', "\n  ")),
        None => tac,
    };
    let text = goal.text.replace("TACTIC", &tac);
    let lines: Vec<&str> = text.lines().collect();
    let mut callees = Vec::new();
    let main = Main {
        name: &goal.name,
        world: world::world_binders(&goal.text),
    };
    let aux = goal.aux.as_deref().map(|a| {
        let lines: Vec<&str> = a.lines().collect();
        hoist(&lines, &main, &mut callees).join("\n")
    });
    let own = hoist(&lines, &main, &mut callees);
    let mut out = String::new();
    for Hoisted { name, theorem, .. } in &callees {
        let _ = writeln!(
            out,
            "{budget}/-- The theorem of `{name}`, for the proof of `{}`. -/\n{theorem}",
            goal.name
        );
    }
    if let Some(a) = aux {
        let _ = writeln!(out, "{}\n", a.replace(STEP_BUDGET, budget));
    }
    let _ = writeln!(out, "{budget}{}", own.join("\n"));
    out
}

/// The theorem whose script [`hoist`] moves callees' theorems out of.
struct Main<'a> {
    name: &'a str,
    /// Its binders of the world's type and instance, if it takes the
    /// world.
    world: Option<&'a str>,
}

/// One callee's theorem, as [`hoist`] moves it out.
struct Hoisted {
    /// The callee, as the script names it.
    name: String,
    /// The theorem's name under the main one's.
    id: String,
    /// The statement, from the binders on, as the script has it.
    statement: String,
    /// The theorem, with its proof.
    theorem: String,
}

/// Moves the theorems of callees out of a script: `have h_<callee> .. :
/// Equiv.Equal .. := by` and the lines under it become a theorem
/// `<main>.callee_<callee>` of their own (in `callees`, once for each
/// callee and statement, a callee's own callees before it), and the
/// script takes it by name. Lean keeps what a proof made until the
/// theorem ends, so a caller proved under its callees' proofs needs their
/// memory on top of its own (`mp_is_url`: over 3 GB, for 2.4 GB apart).
/// The facts of static tables (`Equiv/Global.lean`) and of string
/// literals move out the same way: `ms_bom_guess` under its two tables'
/// proofs passes 3 GB, and 1.2 GB with them apart; two literals' bytes
/// proved in one theorem pass 3 GB, where each alone takes 0.3 GB.
///
/// A callee needed with two statements (`bstr_splice`: plain under
/// `bstr_find`, and with the block of its result under `bstr_split_tok`,
/// which stores the result) gets a theorem for each, the second named
/// with a prime.
///
/// A callee's theorem in a script is about the caller's outside world
/// (`world::shared_world`). Moved out, it binds that world itself, and the
/// script applies it to the caller's. In a world that goes on it takes how that
/// world is seen too, which [`seen::ASKS`] gives it in a script that has it.
fn hoist(lines: &[&str], main: &Main<'_>, callees: &mut Vec<Hoisted>) -> Vec<String> {
    let indent = |l: &str| l.len() - l.trim_start().len();
    let asks = lines.iter().any(|l| l.trim() == seen::ASKS);
    let world = if asks { " H inst" } else { " H inst sees" };
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(line) = lines.get(i) {
        i += 1;
        let t = line.trim_start();
        let stated = t
            .strip_prefix("have h_")
            .and_then(|r| r.strip_suffix(":= by"))
            .filter(|r| {
                r.contains(" : Equiv.Equal (")
                    || ["StrTable", "IsTable", "IsCStr", "IsRows", "Region"]
                        .iter()
                        .any(|f| r.contains(&format!(") : Equiv.{f} m ")))
            })
            .and_then(|r| r.split_once(' '));
        let Some((name, statement)) = stated else {
            out.push((*line).to_owned());
            continue;
        };
        let k = indent(line);
        let under = lines
            .get(i..)
            .unwrap_or_default()
            .iter()
            .take_while(|l| indent(l) > k)
            .count();
        let block: Vec<&str> = lines
            .get(i..i + under)
            .unwrap_or_default()
            .iter()
            .enumerate()
            // The caller's hypotheses are not there to be in the way.
            .filter(|(j, l)| *j > 0 || !l.trim_start().starts_with("clear h_"))
            .map(|(_, l)| l.get(k..).unwrap_or(l))
            .collect();
        i += under;
        let body = hoist(&block, main, callees);
        let (bound, applied) = match main.world {
            Some(w) if seen::in_callers_world(statement) => {
                (format!("{w}{} ", seen::RELATION), world)
            }
            Some(w) if world::in_callers_world(statement) => (format!("{w} "), " H inst"),
            _ => (String::new(), ""),
        };
        let found = callees
            .iter()
            .find(|c| c.name == name && c.statement == statement)
            .map(|c| c.id.clone());
        let id = found.unwrap_or_else(|| {
            let primes = callees.iter().filter(|c| c.name == name).count();
            let id = format!("{name}{}", "'".repeat(primes));
            callees.push(Hoisted {
                name: name.to_owned(),
                id: id.clone(),
                statement: statement.to_owned(),
                theorem: format!(
                    "theorem {}.callee_{id} {bound}{statement}:= by\n{}\n",
                    main.name,
                    body.join("\n")
                ),
            });
            id
        });
        out.push(format!(
            "{}have h_{name} := @{}.callee_{id}{applied}",
            " ".repeat(k),
            main.name
        ));
    }
    out
}

/// The text of one try's file, and the first and last line of the
/// theorem in it.
///
/// The theorem is followed by `#print axioms` for it. It counts as proved
/// only when that message arrives and names only Lean's own axioms: a
/// Lean run that stops early (killed, out of memory) must not look like
/// success, and an error Lean recovers from by `sorry` must not either.
/// `header` ends by opening the namespace `ns`.
fn attempt_file(goal: &Goal, tier: &Tier, header: &str, ns: &str) -> (String, usize, usize) {
    let mut text = String::from(header);
    let start = text.lines().count() + 1;
    text.push_str(&proof(
        goal,
        tier,
        &format!("equiv_budget {} in\n", tier.budget),
    ));
    let _ = writeln!(text, "#print axioms {ns}.{}", goal.name);
    let end = text.lines().count();
    let _ = write!(text, "\nend {ns}\n");
    (text, start, end)
}

/// Lean's own axioms; a proof that needs any other is not counted. This
/// rules out `sorryAx`, and also the axioms `bv_decide` and `native_decide`
/// add for a result computed by compiled code rather than checked by the
/// kernel.
const KERNEL_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Whether a `#print axioms` message lists only Lean's own axioms.
fn clean_axioms(text: &str) -> bool {
    if text.contains("does not depend on any axioms") {
        return true;
    }
    text.split_once('[')
        .and_then(|(_, r)| r.split_once(']'))
        .is_some_and(|(list, _)| {
            list.split(',')
                .map(str::trim)
                .all(|a| KERNEL_AXIOMS.contains(&a))
        })
}

/// Builds what the attempt files of `goals` import in the project's Lake
/// directory. `lake env lean` loads whatever `.olean` files there are,
/// built or not from the sources the cache key hashes; building first
/// makes the two agree.
pub(crate) fn build_imports<'a>(
    project: &Project,
    goals: impl IntoIterator<Item = &'a Goal>,
) -> Result<()> {
    let mut imports = project.imports();
    for i in goals.into_iter().flat_map(|g| &g.imports) {
        if !imports.contains(i) {
            imports.push(i.clone());
        }
    }
    let out = Command::new(crate::tools::lake())
        .arg("build")
        .args(&imports)
        .current_dir(&project.lake_dir)
        .output()
        .context("running lake build (is Lean on PATH?)")?;
    if !out.status.success() {
        bail!(
            "lake build {} failed:\n{}{}",
            imports.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

/// What Lean said about one try's file.
#[derive(Debug, Default)]
struct Messages {
    /// Errors, as (line, text).
    errors: Vec<(usize, String)>,
    /// The `#print axioms` message for the theorem.
    axioms: Option<String>,
    heartbeats: Option<u64>,
}

/// Reads `lean --json`'s output for the theorem `name` (its full name).
fn messages(stdout: &str, name: &str) -> Messages {
    let mut msgs = Messages::default();
    let ours = format!("'{name}'");
    for line in stdout.lines() {
        let Ok(v) = serde_json::from_str::<Value>(line) else {
            continue;
        };
        let data = v
            .get("data")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        if v.get("severity").and_then(Value::as_str) != Some("error") {
            if data.starts_with(&ours) && data.contains("axioms") {
                msgs.axioms = Some(data);
            } else if let Some(n) = data.strip_prefix("heartbeats used: ") {
                // A theorem and its callees' report one by one.
                let n: Option<u64> = n.trim().parse().ok();
                msgs.heartbeats = n.map(|n| n + msgs.heartbeats.unwrap_or(0));
            }
            continue;
        }
        let at = v
            .pointer("/pos/line")
            .and_then(Value::as_u64)
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or(0);
        msgs.errors.push((at, data));
    }
    msgs
}

/// Why a try with the messages `msgs` and the errors `errors` failed, if
/// it did.
fn failure(
    msgs: &Messages,
    errors: &[String],
    tier: &Tier,
    out: &std::process::Output,
) -> Option<Failure> {
    if !errors.is_empty() {
        return Some(Failure::read(errors));
    }
    if msgs.axioms.as_deref().is_some_and(clean_axioms) {
        None
    } else if msgs.heartbeats.is_some_and(|h| h > tier.budget) {
        // Each of the theorems was within the budget; together they are
        // one proof, and that is not.
        Some(Failure::Budget {
            at: "the callees' theorems and the theorem together".into(),
        })
    } else if msgs.axioms.is_none() && !out.status.success() {
        Some(Failure::Stopped(format!(
            "lean exited with {} and no report: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        )))
    } else {
        Some(Failure::Axioms(msgs.axioms.clone().unwrap_or_default()))
    }
}

/// One try: `goal` at tier `t`, its file in `work`, Lean run in the
/// project's Lake directory.
fn attempt(goal: &Goal, t: usize, tier: &Tier, project: &Project, work: &Path) -> Result<Try> {
    let ns = project.namespace();
    let (text, start, end) = attempt_file(goal, tier, &project.header(&goal.imports), &ns);
    let file = work.join(format!("{}_T{t}.lean", goal.name));
    crate::fsx::write(&file, text.as_bytes())?;
    let clock = Instant::now();
    let out = Command::new(crate::tools::lake())
        .args(["env", "lean", "--json"])
        .arg(&file)
        .current_dir(&project.lake_dir)
        .output()
        .context("running lake env lean (is Lean on PATH?)")?;
    let seconds = clock.elapsed().as_secs_f64();
    let msgs = messages(
        &String::from_utf8_lossy(&out.stdout),
        &format!("{ns}.{}", goal.name),
    );
    // Only the theorem is in the file: an error outside it is the
    // library's or the header's, and says nothing about this theorem.
    if let Some((l, e)) = msgs.errors.iter().find(|(l, _)| !(start..=end).contains(l)) {
        bail!(
            "{}: line {l}, outside the theorem: {}",
            file.display(),
            summary(e)
        );
    }
    let errors: Vec<String> = msgs.errors.iter().map(|(_, e)| e.clone()).collect();
    let failure = failure(&msgs, &errors, tier, &out);
    Ok(Try {
        tier: t,
        budget: tier.budget,
        heartbeats: msgs.heartbeats,
        seconds,
        failure,
        first_error: errors.first().map(|e| summary(e)).unwrap_or_default(),
        axioms: msgs.axioms,
    })
}

/// A first try: the theorem, by index into the goals, and its tier.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Job {
    pub(crate) goal: usize,
    pub(crate) tier: usize,
}

/// The queue the workers share.
#[derive(Debug)]
struct Pool {
    queue: VecDeque<Job>,
    running: usize,
    tries: Vec<Vec<Try>>,
    error: Option<anyhow::Error>,
}

/// Runs `first` (in that order) and every further try `next` asks for,
/// `jobs` Lean runs at a time; files go to `work`, Lean runs in the
/// project's Lake directory. `next` sees a theorem's tries so far and names the tier of
/// the next one, if any; it is asked after every try. Returns the tries
/// of each goal, in order.
pub(crate) fn run(
    goals: &[Goal],
    tiers: &[Tier],
    first: &[Job],
    next: &(dyn Fn(usize, &[Try]) -> Option<usize> + Sync),
    project: &Project,
    work: &Path,
    jobs: usize,
) -> Result<Vec<Vec<Try>>> {
    std::fs::create_dir_all(work)?;
    // Lean runs in the Lake directory, so the files are named absolutely.
    let work = &work.canonicalize()?;
    let shared = Shared {
        pool: Mutex::new(Pool {
            queue: first.iter().copied().collect(),
            running: 0,
            tries: vec![Vec::new(); goals.len()],
            error: None,
        }),
        wake: Condvar::new(),
        goals,
        tiers,
        next,
        project,
        work,
    };
    std::thread::scope(|s| {
        for _ in 0..jobs.max(1) {
            s.spawn(|| shared.serve());
        }
    });
    let p = shared
        .pool
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner);
    if let Some(e) = p.error {
        return Err(e);
    }
    Ok(p.tries)
}

/// What the workers of [`run`] share.
struct Shared<'a> {
    pool: Mutex<Pool>,
    wake: Condvar,
    goals: &'a [Goal],
    tiers: &'a [Tier],
    next: &'a (dyn Fn(usize, &[Try]) -> Option<usize> + Sync),
    project: &'a Project,
    work: &'a Path,
}

impl Shared<'_> {
    fn lock(&self) -> std::sync::MutexGuard<'_, Pool> {
        self.pool.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// One worker: runs jobs until the queue is empty and nothing runs
    /// that could add to it, or a try fails.
    fn serve(&self) {
        while let Some(job) = self.take() {
            let (Some(goal), Some(tier)) = (self.goals.get(job.goal), self.tiers.get(job.tier))
            else {
                self.lock().running -= 1;
                self.wake.notify_all();
                continue;
            };
            let result = attempt(goal, job.tier, tier, self.project, self.work);
            let mut p = self.lock();
            p.running -= 1;
            match result {
                Ok(t) => {
                    report(goal, tier, &t);
                    self.record(&mut p, job.goal, t);
                }
                Err(e) => p.error = Some(e),
            }
            drop(p);
            self.wake.notify_all();
        }
    }

    /// The next job, once there is one; `None` when the work is over.
    fn take(&self) -> Option<Job> {
        let mut p = self.lock();
        loop {
            if p.error.is_some() {
                return None;
            }
            if let Some(j) = p.queue.pop_front() {
                p.running += 1;
                return Some(j);
            }
            if p.running == 0 {
                return None;
            }
            p = self.wake.wait(p).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Adds the try `t` of the goal `goal`, and queues the next it asks for.
    fn record(&self, p: &mut Pool, goal: usize, t: Try) {
        let Some(list) = p.tries.get_mut(goal) else {
            return;
        };
        list.push(t);
        if let Some(n) = (self.next)(goal, list) {
            // A second try goes first: its theorem has already waited once.
            p.queue.push_front(Job { goal, tier: n });
        }
    }
}

fn report(goal: &Goal, tier: &Tier, t: &Try) {
    let hb = t
        .heartbeats
        .map(|h| format!(", {h} of {} heartbeats", t.budget))
        .unwrap_or_default();
    let what = match &t.failure {
        None => "proved".to_owned(),
        Some(Failure::Budget { at }) => format!("out of heartbeats at `{at}`"),
        Some(_) => format!(
            "failed: {}",
            t.first_error.lines().next().unwrap_or("no error")
        ),
    };
    super::progress(format_args!(
        "achates equiv: {}: {}: {what} ({:.1} s{hb})",
        goal.name, tier.label, t.seconds
    ));
}

/// The first lines of an error, for the report.
pub(crate) fn summary(error: &str) -> String {
    let mut s = String::new();
    for l in error.lines().take(12) {
        let _ = writeln!(s, "{l}");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_lean_own_axioms_count_as_proved() {
        let ok = "'Equiv.Gen.bstrcmp' depends on axioms: [propext, Classical.choice, Quot.sound]";
        assert!(clean_axioms(ok));
        assert!(clean_axioms("'Equiv.Gen.f' does not depend on any axioms"));
        let bad = "'Equiv.Gen.f' depends on axioms: [propext, sorryAx]";
        assert!(!clean_axioms(bad));
        let native =
            "'Equiv.Gen.g' depends on axioms: [propext,\n Equiv.Gen.g._native.bv_decide.ax_1_7]";
        assert!(!clean_axioms(native));
        assert!(!clean_axioms("unrelated"));
    }

    #[test]
    fn the_theorem_span_covers_the_budget_line_and_the_axiom_report() {
        let goal = Goal {
            name: "f".into(),
            text: "/-- doc -/\ntheorem f : True := by\n  TACTIC\n".into(),
            unfold: vec!["A.f".into()],
            sources: String::new(),
            script: Some("first [UNFOLD]\n  second\nthird".into()),
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        };
        let own = Tier {
            label: "loop".into(),
            tactic: "SCRIPT".into(),
            budget: 7,
        };
        assert!(proof(&goal, &own, "").ends_with(":= by\n  first [A.f]\n    second\n  third\n"));
        let tier = Tier {
            label: "tier 0".into(),
            tactic: "equiv_tier0 [UNFOLD]".into(),
            budget: 7,
        };
        let (text, start, end) = attempt_file(&goal, &tier, "import A\n\n", "Equiv.Gen");
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.get(start - 1), Some(&"equiv_budget 7 in"));
        assert_eq!(lines.get(start), Some(&"/-- doc -/"));
        assert_eq!(lines.get(end - 2), Some(&"  equiv_tier0 [A.f]"));
        assert_eq!(lines.get(end - 1), Some(&"#print axioms Equiv.Gen.f"));
    }

    #[test]
    fn a_callee_theorem_stated_in_a_script_becomes_a_theorem_of_its_own() {
        let script = [
            "have h_g (m : M) : Equiv.Equal (R) (g) := by",
            "  clear h_p",
            "  have h_k (m : M) : Equiv.Equal (R) (k) := by",
            "    clear h_q",
            "    tier [k]",
            "  run [g]",
            "have h_k (m : M) : Equiv.Equal (R) (k) := by",
            "  clear h_p",
            "  tier [k]",
            "have h_count (s : S) : s < 2 := by",
            "  clear h_p",
            "  count",
            "run [f]",
        ]
        .join("\n");
        let goal = Goal {
            name: "f".into(),
            text: "/-- doc -/\ntheorem f : True := by\n  TACTIC\n".into(),
            unfold: Vec::new(),
            sources: String::new(),
            script: Some(script),
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        };
        let own = Tier {
            label: "loop".into(),
            tactic: "SCRIPT".into(),
            budget: 7,
        };
        assert_eq!(
            proof(&goal, &own, "B\n"),
            "B\n/-- The theorem of `k`, for the proof of `f`. -/\n\
             theorem f.callee_k (m : M) : Equiv.Equal (R) (k) := by\n  tier [k]\n\n\
             B\n/-- The theorem of `g`, for the proof of `f`. -/\n\
             theorem f.callee_g (m : M) : Equiv.Equal (R) (g) := by\n  \
             have h_k := @f.callee_k\n  run [g]\n\n\
             B\n/-- doc -/\ntheorem f : True := by\n  have h_g := @f.callee_g\n  \
             have h_k := @f.callee_k\n  have h_count (s : S) : s < 2 := by\n    clear h_p\n    \
             count\n  run [f]\n"
        );
    }

    #[test]
    fn a_callee_needed_with_two_statements_gets_a_theorem_for_each() {
        let lines = [
            "have h_g (m : M) : Equiv.Equal (R) (g) := by",
            "  have h_k (m : M) : Equiv.Equal (R) (k) := by",
            "    tier [k]",
            "  run [g]",
            "have h_k (m : M) : Equiv.Equal (R) (k ∧ B) := by",
            "  tier [k, B]",
            "have h_k2 (m : M) : Equiv.Equal (R) (k2) := by",
            "  have h_k (m : M) : Equiv.Equal (R) (k) := by",
            "    tier [k]",
            "  run [k2]",
            "run [f]",
        ];
        let mut callees = Vec::new();
        let main = Main {
            name: "f",
            world: None,
        };
        let script = hoist(&lines, &main, &mut callees);
        assert_eq!(
            script,
            [
                "have h_g := @f.callee_g",
                "have h_k := @f.callee_k'",
                "have h_k2 := @f.callee_k2",
                "run [f]",
            ]
        );
        let theorems: Vec<&str> = callees.iter().map(|c| c.theorem.as_str()).collect();
        assert_eq!(
            theorems,
            [
                "theorem f.callee_k (m : M) : Equiv.Equal (R) (k) := by\n  tier [k]\n",
                "theorem f.callee_g (m : M) : Equiv.Equal (R) (g) := by\n  \
                 have h_k := @f.callee_k\n  run [g]\n",
                "theorem f.callee_k' (m : M) : Equiv.Equal (R) (k ∧ B) := by\n  tier [k, B]\n",
                "theorem f.callee_k2 (m : M) : Equiv.Equal (R) (k2) := by\n  \
                 have h_k := @f.callee_k\n  run [k2]\n",
            ]
        );
    }

    #[test]
    fn a_callee_theorem_about_the_callers_world_binds_it() {
        let goal = Goal {
            name: "f".into(),
            text: "/-- doc -/\ntheorem f (H : Type) (inst : k.Host H) (h : H) : True := by\n  \
                   TACTIC\n"
                .into(),
            unfold: Vec::new(),
            sources: String::new(),
            script: Some(
                "have h_g (h : H) (m : M) : Equiv.Equal (R) (g inst) := by\n  tier [g]\n\
                 have h_k (m : M) : Equiv.Equal (R) (k) := by\n  tier [k]\n\
                 have h_s (h : H) (m : M) (h_sees : sees m.world h) : Equiv.Equal (R) (s inst) := by\n  tier [s]\nrun [f]"
                    .into(),
            ),
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        };
        let own = Tier {
            label: "loop".into(),
            tactic: "SCRIPT".into(),
            budget: 7,
        };
        assert_eq!(
            proof(&goal, &own, ""),
            "/-- The theorem of `g`, for the proof of `f`. -/\n\
             theorem f.callee_g (H : Type) (inst : k.Host H) (h : H) (m : M) : \
             Equiv.Equal (R) (g inst) := by\n  tier [g]\n\n\
             /-- The theorem of `k`, for the proof of `f`. -/\n\
             theorem f.callee_k (m : M) : Equiv.Equal (R) (k) := by\n  tier [k]\n\n\
             /-- The theorem of `s`, for the proof of `f`. -/\n\
             theorem f.callee_s (H : Type) (inst : k.Host H) (sees : Nat → H → Prop) (h : H) (m : M) \
             (h_sees : sees m.world h) : Equiv.Equal (R) (s inst) := by\n  tier [s]\n\n\
             /-- doc -/\ntheorem f (H : Type) (inst : k.Host H) (h : H) : True := by\n  \
             have h_g := @f.callee_g H inst\n  have h_k := @f.callee_k\n  \
             have h_s := @f.callee_s H inst sees\n  run [f]\n"
        );
        // A script that has the contracts ask gives each callee the relation so.
        let asks = Goal {
            script: goal
                .script
                .as_ref()
                .map(|s| s.replace("run [f]", "contracts_ask\nrun [f]")),
            ..goal
        };
        let text = proof(&asks, &own, "");
        assert!(
            text.ends_with("  have h_s := @f.callee_s H inst\n  contracts_ask\n  run [f]\n"),
            "{text}"
        );
    }

    #[test]
    fn the_callees_and_the_theorem_report_their_heartbeats_one_by_one() {
        let out = concat!(
            r#"{"data":"heartbeats used: 812","pos":{"line":15},"severity":"information"}"#,
            "\n",
            r#"{"data":"heartbeats used: 100","pos":{"line":25},"severity":"information"}"#,
            "\n"
        );
        assert_eq!(messages(out, "Equiv.Gen.f").heartbeats, Some(912));
    }

    #[test]
    fn messages_are_read_for_the_named_theorem() {
        let out = concat!(
            r#"{"data":"heartbeats used: 812","pos":{"line":15},"severity":"information"}"#,
            "\n",
            r#"{"data":"'Equiv.Gen.f' depends on axioms: [propext]","pos":{"line":20},"severity":"information"}"#,
            "\n",
            r#"{"data":"unsolved goals\n⊢ False","pos":{"line":18},"severity":"error"}"#,
            "\n"
        );
        let m = messages(out, "Equiv.Gen.f");
        assert_eq!(m.heartbeats, Some(812));
        assert_eq!(m.errors.len(), 1);
        assert!(m.axioms.is_some());
        assert!(messages(out, "Equiv.Gen.g").axioms.is_none());
    }
}
