//! The struct tier's script for a loop with a literal number of passes on
//! both sides (`mp_rand_seed`): `for (int i = 1; i < 4; i++)` against a
//! loop of the port's from `1#usize` to `4#usize`. No invariant is needed:
//! the C side gets as much more fuel as it makes passes and unrolls them,
//! and the port's loop function is unrolled where its index is a literal.
//!
//! The lemmas are in `Equiv/Passes.lean`; only the theorems of this script
//! import it.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Scripted, Sides};
use crate::equiv::lean::{self, Def};
use crate::equiv::pattern::matched;
use crate::equiv::search::{CLoop, Reach};

/// The module of the script's lemmas, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.Passes", "Equiv/Passes.lean");

/// The most passes unrolled: each is as much work as the body run once.
const MOST: u64 = 8;

/// The C side's loop, from its counter's start to its test.
const HEAD: &str = "\
let mut $i : I32 := ($from : I32)
for _ in Fuel.mk fuel do
if !(decide ($i < ($to : I32))) then break";

/// Its count, one more after each pass.
const STEP: &str = "\
let $was : I32 := $i
let $next : I32 ← SInt.add $was 1
$i := $next";

impl Sides {
    /// The script, where both sides loop a literal number of times: it
    /// imports the lemmas' module.
    pub(super) fn passes_script(
        &self,
        c_def: &Def,
        rust: &str,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if reach.c_loop != CLoop::Untried || !reach.axioms.is_empty() {
            return None;
        }
        let n = c_passes(&c_def.body)?;
        let port = lean::reach(&self.r_defs, rust, &[self.project.r_root.as_str()]);
        let mut loops = port.iter().filter(|f| f.ends_with("_loop"));
        let (looped, None) = (loops.next()?, loops.next()) else {
            return None;
        };
        let unrolled = port_unrolled(&self.r_defs, looped)?;
        let mut s = Scripted::of(script(n, &unrolled), &[]);
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The number of passes of the one loop of the C side `body`, which
/// counts an `int` from a literal to a literal, if it has such a loop and
/// not many passes.
fn c_passes(body: &str) -> Option<u64> {
    let lines: Vec<&str> = body.lines().map(str::trim).collect();
    if lines.iter().filter(|l| l.contains("Fuel.mk")).count() != 1 {
        return None;
    }
    let find = |pattern: &'static str| {
        let n = pattern.lines().count();
        lines
            .windows(n)
            .map(|w| w.join("\n"))
            .find_map(|text| matched(&text, pattern).map(|h| owned(&h)))
    };
    let (head, step) = (find(HEAD)?, find(STEP)?);
    let number = |k: &str| head.get(k)?.parse::<u64>().ok();
    let n = number("to")?.checked_sub(number("from")?)?;
    (head.get("i") == step.get("i") && n <= MOST).then_some(n)
}

/// The holes of a match, kept past the text it matched.
fn owned(holes: &BTreeMap<&str, &str>) -> BTreeMap<String, String> {
    holes
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect()
}

/// The equation of the port's loop function `f` where its index, the
/// parameter it tests against a literal first, is a literal: a term for
/// the simplifier.
fn port_unrolled(r_defs: &BTreeMap<String, Def>, f: &str) -> Option<String> {
    let d = r_defs.get(f)?;
    let index = d
        .body
        .lines()
        .map(str::trim)
        .find(|l| !l.is_empty())?
        .strip_prefix("if ")?
        .split_once(" < ")
        .filter(|(_, to)| to.ends_with("#usize"))?
        .0;
    let at = d
        .params
        .iter()
        .position(|(n, ty)| n == index && ty == "Std.Usize")?;
    let mut binders = String::new();
    let mut args = String::new();
    for k in 0..d.params.len() {
        if k == at {
            args.push_str(" (Aeneas.Std.UScalar.ofNatCore k hk)");
        } else {
            let _ = write!(binders, " x{k}");
            let _ = write!(args, " x{k}");
        }
    }
    Some(format!("(fun{binders} k hk => {f}.eq_def{args})"))
}

/// The script for `n` passes and the test that ends them, with the
/// equation of the port's loop.
fn script(n: u64, unrolled: &str) -> String {
    format!(
        "refine Equiv.equal_shift {} ?_\n\
         equiv_struct [UNFOLD, Equiv.forIn_fuel_succ, Equiv.usize_lit_succ, Equiv.usize_lit_lt, \
         {unrolled}]",
        n + 1
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    const BODY: &str = "do
    let mut i_2 : I32 := (1 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (i_2 < (4 : I32))) then break
      for _ in Once.mk do
        Mem.store t13 t14
      let t15 : I32 := i_2
      let t16 : I32 ← SInt.add t15 1
      i_2 := t16
";

    #[test]
    fn a_loop_between_two_literals_has_as_many_passes() {
        assert_eq!(c_passes(BODY), Some(3));
        // A bound that is a variable, two loops, another counter, and more
        // passes than are unrolled.
        assert_eq!(c_passes(&BODY.replace("(4 : I32)", "n_v")), None);
        assert_eq!(c_passes(&format!("{BODY}{BODY}")), None);
        assert_eq!(c_passes(&BODY.replace("i_2 := t16", "j_3 := t16")), None);
        assert_eq!(c_passes(&BODY.replace("(4 : I32)", "(400 : I32)")), None);
    }

    #[test]
    fn the_ports_loop_is_unrolled_at_a_literal_index() {
        let def = |body: &str| Def {
            name: "k.r.f_loop".to_owned(),
            params: ["Std.U64", "Array Std.U64 4#usize", "Std.Usize"]
                .iter()
                .zip(["seed", "a", "i"])
                .map(|(t, n)| (n.to_owned(), (*t).to_owned()))
                .collect(),
            ret: String::new(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        let at = |body: &str| {
            let defs = BTreeMap::from([("k.r.f_loop".to_owned(), def(body))]);
            port_unrolled(&defs, "k.r.f_loop")
        };
        assert_eq!(
            at("\n  if i < 4#usize\n  then ok a\n  else ok a\n").as_deref(),
            Some("(fun x0 x1 k hk => k.r.f_loop.eq_def x0 x1 (Aeneas.Std.UScalar.ofNatCore k hk))")
        );
        assert_eq!(at("\n  if seed < 4#u64\n  then ok a\n  else ok a\n"), None);
    }

    #[test]
    fn the_script_gives_fuel_for_the_passes_and_the_last_test() {
        let s = script(3, "(eq)");
        assert!(s.starts_with("refine Equiv.equal_shift 4 ?_\nequiv_struct [UNFOLD, "));
        assert!(s.ends_with(", (eq)]"));
    }
}
