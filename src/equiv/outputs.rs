//! What `achates equiv` writes: the proved and open theorem files,
//! `results.json`, and the summary it prints.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::Result;

use super::prove::{self, Goal, Tier};
use super::{Options, Outcome, Row};

/// The budget line and the statement with `tier`'s script.
fn with_budget(goal: &Goal, tier: &Tier) -> String {
    prove::proof(
        goal,
        tier,
        &format!("set_option maxHeartbeats {} in\n", tier.budget),
    )
}

pub(super) fn write_outputs(
    opts: &Options,
    goals: &[Goal],
    tiers: &[Tier],
    outcomes: Option<&Vec<Outcome>>,
    rows: &mut [Row],
) -> Result<()> {
    let mut proved = String::from(prove::HEADER);
    let mut checks = String::new();
    let mut open = String::from(
        "/-! The generated theorems no tier proved, each with the script of its\n\
         last try and that try's first error. This file is not built. -/\n\n",
    );
    open.push_str(prove::HEADER);
    let fallback = Tier {
        label: String::new(),
        tactic: "skip".to_owned(),
        budget: 0,
    };
    for (i, g) in goals.iter().enumerate() {
        let o = outcomes.and_then(|o| o.get(i));
        let row = rows
            .iter_mut()
            .find(|r| r.c == g.name && r.status == "generated");
        if let Some((t, o)) = o.and_then(|o| Some((o.entry.proved?, o))) {
            let tier = tiers.get(t).unwrap_or(&fallback);
            let _ = writeln!(proved, "{}", with_budget(g, tier));
            // The build checks the axioms too: the message must be the one
            // the run accepted, which named only Lean's own. The checks go
            // after every theorem: `#print axioms` waits for the proof, and
            // in between it would stop the theorems from being checked in
            // parallel.
            if let Some(ax) = &o.entry.axioms {
                let _ = writeln!(
                    checks,
                    "/-- info: {ax} -/\n#guard_msgs (whitespace := lax) in\n#print axioms Equiv.Gen.{}\n",
                    g.name
                );
            }
            if let Some(r) = row {
                r.proved = Some(tier.label.clone());
                r.tries.clone_from(&o.entry.tries);
                r.cached = o.cached;
            }
        } else {
            write_open(
                &mut open,
                g,
                o,
                row,
                tiers.first().unwrap_or(&fallback),
                tiers,
            );
        }
    }
    for r in rows.iter_mut() {
        for t in &mut r.tries {
            t.first_error = None;
        }
    }
    proved.push_str(&checks);
    proved.push_str("end Equiv.Gen\n");
    open.push_str("end Equiv.Gen\n");
    if opts.prove {
        std::fs::write(opts.lake_dir.join("Equiv/Proved.lean"), proved)?;
    }
    std::fs::create_dir_all(opts.lake_dir.join("open"))?;
    std::fs::write(opts.lake_dir.join("open/Open.lean"), open)?;
    std::fs::write(
        opts.lake_dir.join("results.json"),
        serde_json::to_string_pretty(&rows)? + "\n",
    )?;
    Ok(())
}

/// Adds the open theorem `g` to `open`, with the script of its last try
/// (or `first_tier`'s) and that try's first error, and records them in its
/// row.
fn write_open(
    open: &mut String,
    g: &Goal,
    o: Option<&Outcome>,
    row: Option<&mut Row>,
    first_tier: &Tier,
    tiers: &[Tier],
) {
    let last = o.and_then(|o| o.entry.tries.last());
    let tier = last.and_then(|t| tiers.get(t.tier)).unwrap_or(first_tier);
    let err = last.and_then(|t| t.first_error.clone()).unwrap_or_default();
    let _ = writeln!(open, "/- First error of {}:\n{err}-/", tier.label);
    let _ = writeln!(open, "{}", with_budget(g, tier));
    if let (Some(r), Some(o)) = (row, o) {
        r.open_reason.clone_from(&o.entry.reason);
        r.first_error = Some(err);
        r.tries.clone_from(&o.entry.tries);
        r.cached = o.cached;
    }
}

/// How a row's outcome was reached, for the summary: the tiers tried and
/// whether the cache supplied it.
fn tried(r: &Row, tiers: &[Tier]) -> String {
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
    let mut by: BTreeMap<String, usize> = BTreeMap::new();
    for r in rows {
        let key = r.shape.as_ref().map_or_else(
            || {
                let st = &r.status;
                let cut = st.find(" (").or_else(|| st.find(": `")).unwrap_or(st.len());
                st.get(..cut).unwrap_or(st).to_owned()
            },
            |sh| format!("generated: {sh}"),
        );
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
            count(&|r| r.proved.as_deref() == Some(t.label.as_str()))
        );
    }
    let fresh = || rows.iter().filter(|r| !r.cached);
    let _ = writeln!(
        s,
        "outcomes from the cache, not run again: {}",
        count(&|r| r.cached)
    );
    let _ = writeln!(
        s,
        "tries this run: {} ({} theorems with one, {} with two)",
        fresh().map(|r| r.tries.len()).sum::<usize>(),
        fresh().filter(|r| r.tries.len() == 1).count(),
        fresh().filter(|r| r.tries.len() == 2).count()
    );
    let mut open: BTreeMap<String, usize> = BTreeMap::new();
    for r in rows {
        if let Some(o) = &r.open_reason {
            *open.entry(o.clone()).or_default() += 1;
        }
    }
    for (k, n) in &open {
        let _ = writeln!(s, "open: {n:>3}  {k}");
    }
    let _ = writeln!(s);
    for r in rows {
        let _ = writeln!(
            s,
            "{} -> {}: {}{}",
            r.c,
            r.rust.as_deref().unwrap_or("-"),
            r.status,
            r.proved
                .as_ref()
                .map(|p| format!(", proved at {p}, {}", tried(r, tiers)))
                .or_else(|| r
                    .open_reason
                    .as_ref()
                    .map(|o| format!(", open after {}: {o}", tried(r, tiers))))
                .unwrap_or_default()
        );
    }
    s
}
