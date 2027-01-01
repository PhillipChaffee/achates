//! The struct tier's script for a loop with a literal number of passes on
//! both sides (`mp_rand_seed`): `for (int i = 1; i < 4; i++)` against a
//! loop of the port's from `1#usize` to `4#usize`. No invariant is needed:
//! the C side gets as much more fuel as it makes passes and unrolls them,
//! and the port's loop function is computed at each index it takes.
//!
//! The port's loop is computed apart, as an equation of the function that
//! calls it, and that function stays folded while the C side runs: the
//! values a pass computes are large, and every step of the tier would walk
//! them. The tier takes the equation when no other step is left
//! (`passes_unroll`).
//!
//! The lemmas are in `Equiv/Passes.lean`; only the theorems of this script
//! import it.

use std::collections::{BTreeMap, BTreeSet};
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
        let (from, to) = c_passes(&c_def.body)?;
        let port = lean::reach(&self.r_defs, rust, &[self.project.r_root.as_str()]);
        let mut loops = port.iter().filter(|f| f.ends_with("_loop"));
        let (looped, None) = (loops.next()?, loops.next()) else {
            return None;
        };
        let caller = caller(&self.r_defs, &port, looped)?;
        let unrolled = port_unrolled(&self.r_defs, looped, from, to)?;
        let script = script(to - from, &c_def.name, &caller, &unrolled);
        let mut s = Scripted::of(script, &[]);
        s.folded.insert(caller);
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The literals the one loop of the C side `body` counts an `int` from
/// and to, if it has such a loop and not many passes.
fn c_passes(body: &str) -> Option<(u64, u64)> {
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
    let (from, to) = (number("from")?, number("to")?);
    let n = to.checked_sub(from)?;
    (head.get("i") == step.get("i") && n <= MOST).then_some((from, to))
}

/// The one function of the port's that `reach` holds and that calls the
/// loop function `looped`.
fn caller(
    r_defs: &BTreeMap<String, Def>,
    reach: &BTreeSet<String>,
    looped: &str,
) -> Option<String> {
    let short = looped.rsplit('.').next()?;
    let calls = |f: &&String| {
        f.as_str() != looped
            && r_defs.get(*f).is_some_and(|d| {
                d.body
                    .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                    .any(|t| t == short)
            })
    };
    let mut callers = reach.iter().filter(calls);
    match (callers.next(), callers.next()) {
        (Some(f), None) => Some(f.clone()),
        _ => None,
    }
}

/// The holes of a match, kept past the text it matched.
fn owned(holes: &BTreeMap<&str, &str>) -> BTreeMap<String, String> {
    holes
        .iter()
        .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
        .collect()
}

/// The equations of the port's loop function `f` at each index from
/// `from` to `to`, where its index is the parameter it tests against a
/// literal first: terms for the simplifier. One equation for any literal
/// would unroll the loop past its end, and for ever: the simplifier
/// rewrites the branch a test does not take, too.
fn port_unrolled(r_defs: &BTreeMap<String, Def>, f: &str, from: u64, to: u64) -> Option<String> {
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
            args.push_str(" INDEX");
        } else {
            let _ = write!(binders, " x{k}");
            let _ = write!(args, " x{k}");
        }
    }
    let equation = format!("(fun{binders} => {f}.eq_def{args})");
    let all: Vec<String> = (from..=to)
        .map(|k| equation.replace("INDEX", &format!("{k}#usize")))
        .collect();
    Some(all.join(", "))
}

/// The script for `n` passes and the test that ends them: the port's
/// function `caller` computed with the equations `unrolled` of its loop,
/// and the tier with the C function `c` unfolded. `c` may take its own
/// address, which makes it look recursive, and so not be in the unfold
/// list. The tier's first step needs a hypothesis that is an `∧`:
/// `h_some`.
fn script(n: u64, c: &str, caller: &str, unrolled: &str) -> String {
    format!(
        "refine Equiv.equal_shift {} ?_\n\
         have h_passes := @{caller}.eq_def\n\
         simp only [{unrolled}, ↓ Equiv.usize_lit_succ, Nat.reduceAdd, Equiv.usize_lit_lt, \
         Nat.reduceLT, reduceIte, Aeneas.Std.bind_ok] at h_passes\n\
         replace h_passes := Equiv.Passes.later h_passes\n\
         have h_some : True ∧ True := ⟨trivial, trivial⟩\n\
         equiv_struct [{c}, UNFOLD, Equiv.forIn_fuel_succ]",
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
        assert_eq!(c_passes(BODY), Some((1, 4)));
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
            port_unrolled(&defs, "k.r.f_loop", 1, 2)
        };
        assert_eq!(
            at("\n  if i < 4#usize\n  then ok a\n  else ok a\n").as_deref(),
            Some(
                "(fun x0 x1 => k.r.f_loop.eq_def x0 x1 1#usize), \
                 (fun x0 x1 => k.r.f_loop.eq_def x0 x1 2#usize)"
            )
        );
        assert_eq!(at("\n  if seed < 4#u64\n  then ok a\n  else ok a\n"), None);
        // The function that calls the loop, if one does.
        let mut defs = BTreeMap::from([("k.r.f_loop".to_owned(), def("f_loop a"))]);
        let mut calling = def("\n  let a ← r.f_loop seed a 1#usize\n  ok a\n");
        calling.name = "k.r.f".to_owned();
        defs.insert("k.r.f".to_owned(), calling);
        let reach: BTreeSet<String> = defs.keys().cloned().collect();
        assert_eq!(
            caller(&defs, &reach, "k.r.f_loop").as_deref(),
            Some("k.r.f")
        );
        assert_eq!(caller(&defs, &reach, "k.r.g_loop"), None);
    }

    #[test]
    fn the_script_gives_fuel_for_the_passes_and_the_last_test() {
        let s = script(3, "C.f", "k.r.f", "(eq)");
        assert!(s.starts_with(
            "refine Equiv.equal_shift 4 ?_\nhave h_passes := @k.r.f.eq_def\nsimp only [(eq), "
        ));
        assert!(s.ends_with("\nequiv_struct [C.f, UNFOLD, Equiv.forIn_fuel_succ]"));
    }

    #[test]
    fn the_index_of_a_loop_is_its_usize_parameter() {
        let mut d = Def {
            name: "k.r.f_loop".to_owned(),
            params: vec![
                ("i".to_owned(), "Std.U64".to_owned()),
                ("j".to_owned(), "Std.Usize".to_owned()),
            ],
            ret: String::new(),
            body: "\n  if i < 4#usize\n  then ok i\n  else ok i\n".to_owned(),
            axiom: false,
            text: String::new(),
        };
        let unrolled = |d: &Def| {
            let defs = BTreeMap::from([(d.name.clone(), d.clone())]);
            port_unrolled(&defs, "k.r.f_loop", 0, 0)
        };
        assert_eq!(unrolled(&d), None);
        d.body = d.body.replace("if i ", "if j ");
        assert_eq!(
            unrolled(&d).as_deref(),
            Some("(fun x0 => k.r.f_loop.eq_def x0 0#usize)")
        );
    }
}
