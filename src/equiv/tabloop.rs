//! The template of a loop over static tables of strings (`ms_bom_guess`):
//! an `int` counts from 0 by 1 while it is below a constant, each pass
//! reads tables of strings at the count and calls functions that have
//! theorems, and returns an entry of a table where a call says so; after
//! the loop the result is NULL. The port counts a `usize` the same way,
//! reads each table through a function of the count and returns the entry
//! as `some`, or `none` after its loop.
//!
//! The tables are the facts `Equiv/Global.lean` states for each pair of a
//! static object and the port's counterpart (`sides::globals`); the
//! loop tier reads them with `table_step`. The invariant does not name the
//! memory: the calls leave dead blocks behind, so it is `Unchanged` from
//! the memory the loop starts in.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::calls::{Summary, all_have_theorems, start_memory};
use super::lean::Def;
use super::loops::{Alloca, bstr_local, cut, has};
use super::shape::Passed;
use super::sides::globals::{CObject, Global};

/// The count's bound, where `line` is the test that leaves the loop when
/// the count `var` reaches it: `if !(decide (var < (K : I32))) then break`.
fn bound(line: &str, var: &str) -> Option<u32> {
    line.trim()
        .strip_prefix(&format!("if !(decide ({var} < ("))?
        .strip_suffix(" : I32))) then break")?
        .parse()
        .ok()
}

/// Whether the C side's locals are the copies of its `bstr` arguments,
/// each written once.
fn copies_only(c: &Def, before: &[&str], allocas: &[Alloca], passed: &[(String, Passed)]) -> bool {
    let copies: Vec<Alloca> = passed
        .iter()
        .map(|(n, _)| Alloca {
            name: format!("{n}_p"),
            size: 16,
            align: 8,
        })
        .collect();
    let kept = passed
        .iter()
        .all(|(n, _)| has(before, &format!("Mem.storeAgg {n}_p {n} 8")));
    let stores = c
        .body
        .lines()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    allocas == copies.as_slice() && kept && stores == passed.len()
}

/// The C side's count and its bound, where the loop counts an `int` from
/// 0 by 1 below a constant and the function returns NULL after it.
fn count(c: &Def) -> Result<(String, u32), String> {
    let cut = cut(c)?;
    let var = cut
        .before
        .iter()
        .find_map(|l| {
            l.trim()
                .strip_prefix("let mut ")?
                .strip_suffix(" : I32 := (0 : I32)")
        })
        .ok_or("the loop does not count an `int` from 0")?;
    let k = cut
        .body
        .first()
        .and_then(|l| bound(l, var))
        .ok_or("the loop's first test is not its count below a constant")?;
    let increments = cut.body.iter().any(|l| {
        l.trim()
            .strip_prefix(&format!("{var} := "))
            .is_some_and(|t| has(&cut.body, &format!("let {t} : I32 ← SInt.add ")))
    });
    let lines: Vec<&str> = c.body.lines().collect();
    if !increments || !has(&lines, "return Ptr.null") {
        return Err(
            "the count does not go up by one, or the result after the loop is not NULL".to_owned(),
        );
    }
    Ok((var.to_owned(), k))
}

/// The Rust loop, where it counts a `usize` from 0 below `k` on the
/// slices `passed` and returns `none` after it.
fn rust_loop(
    rust: &str,
    passed: &[(String, Passed)],
    k: u32,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let r_loop = super::loops::rust_loop(r_defs, rust, passed.len(), "Std.Usize")?;
    let n = r_defs
        .get(&r_loop)
        .and_then(|d| d.params.last())
        .map_or("n", |(n, _)| n.as_str());
    let tests = r_defs.get(&r_loop).is_some_and(|d| {
        d.body.contains(&format!("if {n} < {k}#usize")) && d.body.contains("else ok none")
    });
    // The call names the loop as the port's module does: `module.f_loop`.
    let short = r_loop
        .rsplit_once('.')
        .and_then(|(m, f)| Some(format!("{}.{f}", m.rsplit('.').next()?)));
    let starts = r_defs.get(rust).zip(short).is_some_and(|(d, short)| {
        let names: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
        d.body
            .contains(&format!("{short} {} 0#usize", names.join(" ")))
    });
    if tests && starts {
        Ok(r_loop)
    } else {
        Err(format!(
            "`{r_loop}` does not count a `usize` from 0 below {k} and return `none` after it"
        ))
    }
}

/// The script of a loop over static tables of strings, or why the
/// template does not take the function.
pub(crate) fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    globals: &[Global],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if passed.is_empty() || passed.iter().any(|(_, k)| *k != Passed::Bstr) {
        return Err("a loop over static tables takes only `bstr` arguments".to_owned());
    }
    let cut = cut(c)?;
    if !copies_only(c, &cut.before, &cut.allocas, passed) {
        return Err(
            "the locals are not the copies of the `bstr` arguments, written once".to_owned(),
        );
    }
    if globals.is_empty()
        || globals
            .iter()
            .any(|g| !matches!(g.kind, CObject::Strings(_)))
    {
        return Err("the static objects the loop reads are not all tables of strings".to_owned());
    }
    let (_, k) = count(c)?;
    all_have_theorems(c, summaries, c_defs, None)?;
    let r_loop = rust_loop(rust, passed, k, r_defs)?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have(passed));
    }
    for g in globals {
        s.push_str(&g.have());
    }
    for (n, _) in passed {
        let _ = writeln!(s, "bstr_cases h_{n}");
    }
    let _ = writeln!(s, "loop_intro [UNFOLD] {}\nloop_run", k + 1);
    let data: Vec<String> = (0..passed.len()).map(|i| format!("d{i}")).collect();
    let sizes: Vec<String> = data.iter().map(|d| format!("{d}.size = 16")).collect();
    let locals: Vec<String> = passed
        .iter()
        .zip(&data)
        .map(|((n, _), d)| bstr_local(d, n, &format!("h_{n}_o"), &format!("s_{n}.val.length")))
        .collect();
    let slices: Vec<String> = passed.iter().map(|(n, _)| format!("s_{n}")).collect();
    let state = "(b : Option Achates.Ptr × Achates.I32) m'";
    let start = format!("Equiv.Unchanged {} m'", start_memory(passed.len()));
    let _ = write!(
        s,
        "loop_rule (rf := fun (i : Aeneas.Std.Usize) => {r_loop} {} i)\n  \
         (inv := fun {state} (i : Aeneas.Std.Usize) => ∃ {}, {start} ∧ {} ∧ {} ∧ \
         b = (none, Equiv.cI32u i) ∧ i.val ≤ {k})\n  \
         (post := fun {state} (y : Option (Aeneas.Std.Slice Aeneas.Std.U8)) => ∃ ({} : Array \
         Achates.MByte) (r : Option Achates.Ptr) (i : Aeneas.Std.Usize), {start} ∧ \
         b = (r, Equiv.cI32u i) ∧ Equiv.OptCStr m (r.getD .null) (y.map (·.val)))\n  \
         (measure := fun i => {k} - i.val) (start := 0#usize)\n  \
         (eq := {r_loop}.eq_1) (out := y) [UNFOLD]\nloop_run",
        slices.join(" "),
        data.join(" "),
        sizes.join(" ∧ "),
        locals.join(" ∧ "),
        data.join(" "),
    );
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_bound_is_read_off_the_first_test() {
        assert_eq!(
            bound("      if !(decide (n_1 < (3 : I32))) then break", "n_1"),
            Some(3)
        );
        assert_eq!(
            bound("      if !(decide (n_1 < k)) then break", "n_1"),
            None
        );
        assert_eq!(
            bound("      if !(decide (i < (3 : I32))) then break", "n_1"),
            None
        );
    }
}
