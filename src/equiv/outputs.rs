//! What `achates equiv` writes: a module for each proved theorem and one
//! that imports them all, the open theorems' file, `results.json`, and the
//! summary it prints.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::Result;

use super::project::Project;
use super::prove::{self, Goal, Tier};
use super::{Found, Options, Outcome, Row};

/// The budget line and the statement with `tier`'s script. A file with
/// more than one theorem (a chain's steps, or the theorems of the callees
/// that the proof hoists beside its own) elaborates each before the next,
/// as its try did (`equiv_budget`). Elaborated side by side, those of
/// `stream_slice.c`'s `get_size` pass 3 GB when its module builds, and
/// one at a time the build stays under 2.4 GB; those of `mp_split_proto`
/// pass 3 GB too, and one at a time the build stays under 2.91 GB. The
/// info trees of the proofs, which nothing reads, stay until the file ends:
/// with them `mp_normalize_path`'s file passes 3 GB, one theorem at a time,
/// and without them it stays under 1.4 GB. `equiv_quiet` sees to both.
fn with_budget(goal: &Goal, tier: &Tier) -> String {
    let budget = format!("set_option maxHeartbeats {} in", tier.budget);
    let text = prove::proof(goal, tier, &format!("{budget}\n"));
    // Each theorem of the file has the budget line above it.
    if text.lines().filter(|l| *l == budget).count() < 2 {
        return text;
    }
    prove::proof(goal, tier, &format!("equiv_quiet in\n{budget}\n"))
}

pub(super) fn write_outputs(
    opts: &Options,
    project: &Project,
    goals: &[Goal],
    tiers: &[Tier],
    outcomes: Option<&Vec<Outcome>>,
    rows: &mut [Row],
) -> Result<()> {
    let ns = project.namespace();
    let mut modules: Vec<(String, String)> = Vec::new();
    let mut open = String::new();
    let mut open_imports: BTreeSet<String> = BTreeSet::new();
    let fallback = Tier {
        label: String::new(),
        tactic: "skip".to_owned(),
        budget: 0,
    };
    for (i, g) in goals.iter().enumerate() {
        let o = outcomes.and_then(|o| o.get(i));
        let found = found_of(rows, &g.name);
        if let Some((t, o)) = o.and_then(|o| Some((o.entry.proved?, o))) {
            let tier = tiers.get(t).unwrap_or(&fallback);
            modules.push((
                g.name.clone(),
                module_text(project, g, tier, o.entry.axioms.as_deref()),
            ));
            if let Some(r) = found {
                r.proved = Some(tier.label.clone());
                r.tries.clone_from(&o.entry.tries);
                r.cached = o.cached;
            }
        } else {
            open_imports.extend(g.imports.iter().cloned());
            write_open(
                &mut open,
                g,
                o,
                found,
                tiers.first().unwrap_or(&fallback),
                tiers,
            );
        }
    }
    for r in rows.iter_mut() {
        let closed = r.closed.iter_mut().flat_map(|c| &mut c.found.tries);
        let seen = r.seen.iter_mut().flat_map(|s| &mut s.found.tries);
        for t in r.found.tries.iter_mut().chain(closed).chain(seen) {
            t.first_error = None;
        }
    }
    if opts.prove {
        write_proved(project, &modules)?;
    }
    let open = format!(
        "/-! The generated theorems no tier proved, each with the script of its\n\
         last try and that try's first error. This file is not built. -/\n\n{}{open}end {ns}\n",
        project.header(&open_imports.into_iter().collect::<Vec<_>>())
    );
    std::fs::create_dir_all(project.out.join("open"))?;
    std::fs::write(project.out.join("open/Open.lean"), open)?;
    std::fs::write(
        project.out.join("results.json"),
        serde_json::to_string_pretty(&rows)? + "\n",
    )?;
    Ok(())
}

/// Where the rows say what became of the theorem `name`: a function's own
/// its closed one, or the one for a world that goes on.
fn found_of<'r>(rows: &'r mut [Row], name: &str) -> Option<&'r mut Found> {
    for r in rows {
        if r.theorem.as_deref() == Some(name) {
            return Some(&mut r.found);
        }
        if let Some(c) = r.closed.as_mut().filter(|c| c.theorem == name) {
            return Some(&mut c.found);
        }
        if let Some(s) = r.seen.as_mut().filter(|s| s.theorem == name) {
            return Some(&mut s.found);
        }
    }
    None
}

/// The module of the theorem `g`, proved at `tier`: the header, the
/// theorem, and the check that its axioms are `axioms`, the ones the run
/// accepted (Lean's own), when the run reported them.
fn module_text(project: &Project, g: &Goal, tier: &Tier, axioms: Option<&str>) -> String {
    let ns = project.namespace();
    let mut text = project.header(&g.imports);
    let _ = writeln!(text, "{}", with_budget(g, tier));
    if let Some(ax) = axioms {
        let _ = writeln!(
            text,
            "/-- info: {ax} -/\n#guard_msgs (whitespace := lax) in\n#print axioms {ns}.{}\n",
            g.name
        );
    }
    let _ = writeln!(text, "end {ns}");
    text
}

/// Writes the module of the one theorem `g` ([`module_text`]).
pub(super) fn write_module(
    project: &Project,
    g: &Goal,
    tier: &Tier,
    axioms: Option<&str>,
) -> Result<()> {
    let dir = project.proved_dir();
    std::fs::create_dir_all(&dir)?;
    let text = module_text(project, g, tier, axioms);
    std::fs::write(dir.join(format!("{}.lean", g.name)), text)?;
    Ok(())
}

/// Writes each proved theorem's module (`modules`, by theorem name, with
/// its text), removes the modules of theorems no longer proved, and
/// writes the module that imports them all.
pub(super) fn write_proved(project: &Project, modules: &[(String, String)]) -> Result<()> {
    let dir = project.proved_dir();
    std::fs::create_dir_all(&dir)?;
    for e in crate::fsx::read_dir(&dir)? {
        let path = e?.path();
        let stale = path.extension().is_some_and(|x| x == "lean")
            && path.file_stem().is_none_or(|n| {
                !modules
                    .iter()
                    .any(|(m, _)| n.to_string_lossy() == m.as_str())
            });
        if stale {
            std::fs::remove_file(path)?;
        }
    }
    let mut all = String::new();
    for (name, text) in modules {
        std::fs::write(dir.join(format!("{name}.lean")), text)?;
        let _ = writeln!(all, "import {}", project.module(name));
    }
    all.push_str(
        "\n/-! Generated by `achates equiv`; do not edit. Every proved theorem,\n\
         one module each. -/\n",
    );
    std::fs::write(project.proved_file(), all)?;
    Ok(())
}

/// Adds the open theorem `g` to `open`, with the script of its last try
/// (or `first_tier`'s) and that try's first error, and records them in its
/// row.
fn write_open(
    open: &mut String,
    g: &Goal,
    o: Option<&Outcome>,
    found: Option<&mut Found>,
    first_tier: &Tier,
    tiers: &[Tier],
) {
    let last = o.and_then(|o| o.entry.tries.last());
    let tier = last.and_then(|t| tiers.get(t.tier)).unwrap_or(first_tier);
    let err = last.and_then(|t| t.first_error.clone()).unwrap_or_default();
    let _ = writeln!(open, "/- First error of {}:\n{err}-/", tier.label);
    let _ = writeln!(open, "{}", with_budget(g, tier));
    if let (Some(r), Some(o)) = (found, o) {
        r.open_reason.clone_from(&o.entry.reason);
        r.first_error = Some(err);
        r.tries.clone_from(&o.entry.tries);
        r.cached = o.cached;
    }
}

/// How a row's outcome was reached, for the summary: the tiers tried and
/// whether the cache supplied it.
fn tried(r: &Found, tiers: &[Tier]) -> String {
    let labels: Vec<&str> = r
        .tries
        .iter()
        .map(|t| tiers.get(t.tier).map_or("?", |t| t.label.as_str()))
        .collect();
    let n = r.tries.len();
    format!(
        "{n} {} ({}){}",
        if n == 1 { "try" } else { "tries" },
        labels.join(", then "),
        if r.cached { ", cached" } else { "" }
    )
}

/// A status without what is particular to one function: the list in
/// brackets at its end, and the Rust names the naming rule gave or found.
fn reason(status: &str) -> String {
    let cut = status.find(" (").unwrap_or(status.len());
    let mut out = String::new();
    for (i, part) in status.get(..cut).unwrap_or(status).split('`').enumerate() {
        if i % 2 == 0 {
            out.push_str(part);
        } else if part.starts_with("rmpv_") {
            out.push_str("`..`");
        } else {
            out.push('`');
            out.push_str(part);
            out.push('`');
        }
    }
    out
}

pub(super) fn summary(rows: &[Row], tiers: &[Tier]) -> String {
    let mut s = String::new();
    let count = |f: &dyn Fn(&Row) -> bool| rows.iter().filter(|r| f(r)).count();
    let _ = writeln!(
        s,
        "C functions (selection and header helpers): {}",
        rows.len()
    );
    let _ = writeln!(
        s,
        "paired with a Rust function: {}",
        count(&|r| r.rust.is_some())
    );
    let _ = writeln!(
        s,
        "theorems generated: {}",
        count(&|r| r.status == "generated")
    );
    let layout: Vec<&str> = rows
        .iter()
        .filter(|r| r.status == "generated" && r.adjacency)
        .map(|r| r.c.as_str())
        .collect();
    let _ = writeln!(
        s,
        "theorems for every `Adjacency` (the C side compares pointers the layout may make equal): {}{}",
        layout.len(),
        if layout.is_empty() {
            String::new()
        } else {
            format!(" ({})", layout.join(", "))
        }
    );
    let _ = writeln!(
        s,
        "theorems with callees given their emitted definitions: {}",
        count(&|r| r.status == "generated" && !r.linked.is_empty())
    );
    let _ = writeln!(
        s,
        "theorems that assume contracts about callees: {}",
        count(&|r| r.status == "generated" && !r.contracts.is_empty())
    );
    let _ = writeln!(
        s,
        "theorems that assume that functions of mpv's do what the port's do: {}, closed: {}",
        count(&|r| r.closed.is_some()),
        count(&|r| r.closed.as_ref().is_some_and(|c| c.found.proved.is_some()))
    );
    seen_text(&mut s, rows);
    let mut by: BTreeMap<String, usize> = BTreeMap::new();
    for r in rows {
        let key = r
            .shape
            .as_ref()
            .map_or_else(|| reason(&r.status), |sh| format!("generated: {sh}"));
        *by.entry(key).or_default() += 1;
    }
    for (k, n) in &by {
        let _ = writeln!(s, "  {n:>3}  {k}");
    }
    for t in tiers {
        let _ = writeln!(
            s,
            "proved at {}: {}",
            t.label,
            count(&|r| r.found.proved.as_deref() == Some(t.label.as_str()))
        );
    }
    let fresh = || rows.iter().filter(|r| !r.found.cached);
    let _ = writeln!(
        s,
        "outcomes from the cache, not run again: {}",
        count(&|r| r.found.cached)
    );
    let _ = writeln!(
        s,
        "tries this run: {} ({} theorems with one, {} with two)",
        fresh().map(|r| r.found.tries.len()).sum::<usize>(),
        fresh().filter(|r| r.found.tries.len() == 1).count(),
        fresh().filter(|r| r.found.tries.len() == 2).count()
    );
    let mut open: BTreeMap<String, usize> = BTreeMap::new();
    for r in rows {
        if let Some(o) = &r.found.open_reason {
            *open.entry(o.clone()).or_default() += 1;
        }
    }
    for (k, n) in &open {
        let _ = writeln!(s, "open: {n:>3}  {k}");
    }
    let _ = writeln!(s);
    rows_text(&mut s, rows, tiers);
    contracts_text(&mut s, rows);
    s
}

/// How many theorems are for a world that goes on between calls, where there
/// is one.
fn seen_text(s: &mut String, rows: &[Row]) {
    let seen: Vec<_> = rows.iter().filter_map(|r| r.seen.as_ref()).collect();
    if seen.is_empty() {
        return;
    }
    let proved = seen.iter().filter(|s| s.found.proved.is_some()).count();
    let _ = writeln!(
        s,
        "theorems for a world that goes on between calls: {}, proved: {proved}",
        seen.len()
    );
}

/// Each contract the rows' theorems assume, by its hypothesis, in words:
/// what `assumes` at the end of a row names.
fn contracts_text(s: &mut String, rows: &[Row]) {
    let mut words: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for c in rows.iter().flat_map(|r| &r.contracts) {
        if let Some(name) = c.split('`').find(|p| p.starts_with("contract_")) {
            words.entry(name).or_default().insert(c);
        }
    }
    if words.is_empty() {
        return;
    }
    let _ = writeln!(s, "\nThe contracts the theorems assume, in words:");
    for (name, ws) in &words {
        for w in ws {
            let _ = writeln!(s, "{name}: {w}");
        }
    }
}

/// One line for each row: its pair, its status and its outcome.
fn rows_text(s: &mut String, rows: &[Row], tiers: &[Tier]) {
    for r in rows {
        let _ = writeln!(
            s,
            "{} -> {}: {}{}{}",
            r.c,
            r.rust.as_deref().unwrap_or("-"),
            r.status,
            outcome(&r.found, tiers),
            assumed(r)
        );
        if let Some(c) = &r.closed {
            let _ = writeln!(
                s,
                "  over mpv's own functions, with the contracts of {}{}: {}{}",
                c.contracts,
                if c.ends {
                    " and where the C run ends"
                } else {
                    ""
                },
                c.theorem,
                outcome(&c.found, tiers)
            );
        }
        if let Some(w) = &r.seen {
            let _ = writeln!(
                s,
                "  for a world that goes on between calls: {}{}",
                w.theorem,
                outcome(&w.found, tiers)
            );
        }
    }
}

/// What the search found for a theorem, for its line of the summary.
fn outcome(f: &Found, tiers: &[Tier]) -> String {
    let proved = f
        .proved
        .as_ref()
        .map(|p| format!(", proved at {p}, {}", tried(f, tiers)));
    let open = || {
        let o = f.open_reason.as_ref()?;
        Some(format!(", open after {}: {o}", tried(f, tiers)))
    };
    proved.or_else(open).unwrap_or_default()
}

/// The contracts a row's theorem assumes, by their hypotheses, for its
/// line of the summary.
fn assumed(r: &Row) -> String {
    let names: Vec<&str> = r
        .contracts
        .iter()
        .filter_map(|c| c.split('`').find(|p| p.starts_with("contract_")))
        .collect();
    if names.is_empty() {
        String::new()
    } else {
        format!("; assumes {}", names.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use super::super::Row;
    use super::super::prove::{Goal, STEP_BUDGET, Tier};
    use super::{contracts_text, reason, with_budget};

    #[test]
    fn a_file_with_more_than_one_theorem_elaborates_them_one_at_a_time() {
        let mut goal = Goal {
            name: "f".into(),
            text: "theorem f : True := by\n  TACTIC\n".into(),
            unfold: Vec::new(),
            sources: String::new(),
            script: None,
            transport: None,
            imports: Vec::new(),
            prelude: None,
            aux: None,
        };
        let tier = Tier {
            label: "chain".into(),
            tactic: "trivial".into(),
            budget: 8,
        };
        assert_eq!(
            with_budget(&goal, &tier),
            "set_option maxHeartbeats 8 in\ntheorem f : True := by\n  trivial\n"
        );
        goal.aux = Some(format!("{STEP_BUDGET}theorem f.step : True := trivial"));
        assert_eq!(
            with_budget(&goal, &tier),
            "equiv_quiet in\nset_option maxHeartbeats 8 in\n\
             theorem f.step : True := trivial\n\n\
             equiv_quiet in\nset_option maxHeartbeats 8 in\n\
             theorem f : True := by\n  trivial\n"
        );
        // A callee's theorem the proof hoists beside its own.
        goal.aux = None;
        goal.script =
            Some("have h_g (m : M) : Equiv.Equal (R) (g) := by\n  run [g]\nrun [f]".into());
        let own = Tier {
            label: "loop".into(),
            tactic: "SCRIPT".into(),
            budget: 8,
        };
        assert_eq!(
            with_budget(&goal, &own),
            "equiv_quiet in\nset_option maxHeartbeats 8 in\n\
             /-- The theorem of `g`, for the proof of `f`. -/\n\
             theorem f.callee_g (m : M) : Equiv.Equal (R) (g) := by\n  run [g]\n\n\
             equiv_quiet in\nset_option maxHeartbeats 8 in\n\
             theorem f : True := by\n  have h_g := @f.callee_g\n  run [f]\n"
        );
        // A tactic's own `set_option` line is not a theorem's.
        goal.script = Some("set_option maxHeartbeats 8 in\nrun [f]".into());
        assert_eq!(
            with_budget(&goal, &own),
            "set_option maxHeartbeats 8 in\ntheorem f : True := by\n  \
             set_option maxHeartbeats 8 in\n  run [f]\n"
        );
    }

    #[test]
    fn the_summary_ends_with_each_contract_in_words() {
        let mut a = Row::new("f", "f.c", &serde_json::Value::Null);
        a.contracts = vec!["`close` (`contract_close`) writes nothing".to_owned()];
        let mut b = Row::new("g", "g.c", &serde_json::Value::Null);
        b.contracts.clone_from(&a.contracts);
        let mut s = String::new();
        contracts_text(&mut s, &[a, b]);
        assert_eq!(
            s,
            "\nThe contracts the theorems assume, in words:\n\
             contract_close: `close` (`contract_close`) writes nothing\n"
        );
        let mut none = String::new();
        contracts_text(&mut none, &[]);
        assert!(none.is_empty());
    }

    #[test]
    fn a_reason_names_no_function() {
        assert_eq!(
            reason("not matched: no `rmpv_stream.ta.ta_oom_s` in the Aeneas output"),
            "not matched: no `..` in the Aeneas output"
        );
        assert_eq!(
            reason("not matched: naming rule gives `rmpv_a.b`, but `rmpv_a.d` exists"),
            "not matched: naming rule gives `..`, but `..` exists"
        );
        assert_eq!(
            reason("not generated: the C side takes external functions as parameters (mp_msg)"),
            "not generated: the C side takes external functions as parameters"
        );
        assert_eq!(
            reason("no template yet: argument `ptr<struct stream>` ↔ `stream_h.Stream`"),
            "no template yet: argument `ptr<struct stream>` ↔ `stream_h.Stream`"
        );
    }
}
