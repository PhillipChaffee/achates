//! The loop tier's script for a C loop with loops inside it that walk
//! NUL-terminated strings, and the theorem of a callee as a step of its
//! caller.
//!
//! What is written from the two sides and what is not: the loops inside
//! the outer loop come from templates, picked by the shape of the Rust
//! loop each one runs against (a walk while a byte equals a constant, a
//! walk while a byte passes a test). The invariant of the outer loop, its
//! result relation and the invariant of the comparison loop are not
//! derived: they are the entry of a one-row table for the shape
//! "comparison of two C strings by runs" (`mp_natural_sort_cmp`), filled
//! in with the names both sides use. Every condition the row relies on is
//! checked on both sides first, so another function gets the script only
//! if it has that shape.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::lean::Def;
use crate::equiv::shape::Passed;

/// The theorem of a C function the caller calls, for use as a step: the
/// call stays folded on both sides and the theorem relates the results.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Summary {
    /// The theorem's name, which is the C function's.
    pub(crate) name: String,
    /// The binders of the statement, as the generator writes them.
    pub(crate) binders: String,
    /// The statement after the binders.
    pub(crate) statement: String,
    /// The definitions the callee's own proof unfolds.
    pub(crate) unfold: Vec<String>,
    /// The Rust function.
    pub(crate) rust: String,
}

impl Summary {
    /// Reads the binders and the statement out of a generated theorem
    /// whose proof is `TACTIC`.
    pub(crate) fn of(name: &str, text: &str, unfold: Vec<String>, rust: &str) -> Option<Self> {
        let after = text.split_once(&format!("theorem {name} "))?.1;
        let (binders, after) = after.split_once(" :\n")?;
        let (statement, _) = after.split_once(" := by\n")?;
        Some(Self {
            name: name.to_owned(),
            binders: binders.trim().to_owned(),
            statement: statement.split_whitespace().collect::<Vec<_>>().join(" "),
            unfold,
            rust: rust.to_owned(),
        })
    }

    /// The theorem as a hypothesis `h_<name>` of the caller's script,
    /// proved where it is stated by the tiers for functions without
    /// loops.
    fn have(&self) -> String {
        let Self {
            name,
            binders,
            statement,
            unfold,
            ..
        } = self;
        let list = unfold.join(", ");
        format!(
            "have h_{name} : ∀ {binders}, {statement} := by\n  intros\n  \
             first | equiv_tier1 [{list}] | equiv_tier2 [{list}]\n"
        )
    }
}

/// The C functions `c` calls by name that are among `c_defs`, in the
/// order of their first call.
pub(crate) fn callees(c: &Def, c_defs: &BTreeMap<String, Def>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for l in c.body.lines() {
        let mut words = l.split_whitespace().peekable();
        while let Some(w) = words.next() {
            if words.peek() != Some(&"fuel") {
                continue;
            }
            let w = w.trim_start_matches('(');
            let found = c_defs
                .keys()
                .find(|n| n.as_str() == w || n.ends_with(&format!(".{w}")));
            if let Some(n) = found
                && n != &c.name
                && !out.contains(n)
            {
                out.push(n.clone());
            }
        }
    }
    out
}

/// A Rust loop over a C string, by what its body does.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Kind {
    /// Advances while the byte equals a constant.
    SkipByte,
    /// Advances while the byte passes the test of this Rust function.
    SkipTest(String),
    /// Compares two runs of equal length byte by byte and stops at the
    /// first difference.
    Compare,
}

const SLICE: &str = "Slice Std.U8";
const USIZE: &str = "Std.Usize";

fn types(d: &Def) -> Vec<&str> {
    d.params.iter().map(|(_, t)| t.as_str()).collect()
}

fn kind(d: &Def, prefix: &str) -> Option<Kind> {
    let reads = d.body.contains("clib.cstr_at");
    match types(d).as_slice() {
        [SLICE, USIZE] if reads => {
            if d.body.contains("#u8\n") && d.body.contains(" = ") {
                return Some(Kind::SkipByte);
            }
            let test = d.body.lines().find_map(|l| {
                let call = l.trim().strip_prefix("let b ← ")?;
                call.split_whitespace().next()
            })?;
            d.body
                .contains("if b\n")
                .then(|| Kind::SkipTest(format!("{prefix}.{test}")))
        }
        [SLICE, USIZE, SLICE, USIZE, USIZE, "Std.I32"] if reads => {
            let stops = d.body.contains("if ret = 0#i32") && d.body.contains("else ok ret");
            stops.then_some(Kind::Compare)
        }
        _ => None,
    }
}

/// A call of a Rust function that only starts its loop function: the
/// loop function and the first argument, a slice.
struct Inner {
    kind: Kind,
    r_loop: String,
    slice: String,
}

/// The loops the Rust loop `outer` runs, in order.
fn inner(outer: &Def, r_defs: &BTreeMap<String, Def>, prefix: &str) -> Vec<Inner> {
    let mut out = Vec::new();
    for l in outer.body.lines() {
        let Some((_, call)) = l.split_once(" ← ") else {
            continue;
        };
        let mut words = call.split_whitespace();
        let (Some(f), Some(slice)) = (words.next(), words.next()) else {
            continue;
        };
        let r_loop = format!("{prefix}.{f}_loop");
        let starts = r_defs
            .get(&format!("{prefix}.{f}"))
            .is_some_and(|d| !d.recursive());
        if let (true, Some(k)) = (starts, r_defs.get(&r_loop).and_then(|d| kind(d, prefix))) {
            out.push(Inner {
                kind: k,
                r_loop,
                slice: slice.to_owned(),
            });
        }
    }
    out
}

const STATE: &str = "Option Achates.I32 × Achates.Ptr × Achates.Ptr";
const US: &str = "Aeneas.Std.Usize";

/// The place `i` bytes into the C string `p`.
fn at(p: &str, i: &str) -> String {
    format!("Achates.Ptr.obj h_{p}_b (h_{p}_o + (({i}.val : Nat) : Int))")
}

/// A walk of `p` from `start` while a byte holds: the invariant says
/// where the pointer is; with a test, also that every byte passed
/// passed the test, and the result relation that the last one did not.
fn skip(p: &str, start: &str, out: &str, i: &Inner) -> String {
    let mut inv = format!(
        "Equiv.Unchanged m m' ∧ p = {} ∧ {start}.val ≤ i.val ∧ i.val ≤ s_{p}.val.length",
        at(p, "i")
    );
    let post = if let Kind::SkipTest(test) = &i.kind {
        let _ = write!(
            inv,
            " ∧ (∀ k, {start}.val ≤ k → k < i.val → {test} (Equiv.Loop.cat s_{p}.val k) = .ok true)"
        );
        format!(" ∧ {test} (Equiv.Loop.cat s_{p}.val i.val) = .ok false")
    } else {
        String::new()
    };
    let r_loop = &i.r_loop;
    format!(
        "loop_rule (rf := fun (i : {US}) => {r_loop} s_{p} i)\n  \
         (inv := fun (p : Achates.Ptr) m' (i : {US}) => {inv})\n  \
         (post := fun (p : Achates.Ptr) m' (i : {US}) => {inv}{post})\n  \
         (measure := fun i => s_{p}.val.length - i.val) (start := {start})\n  \
         (eq := {r_loop}.eq_1) (out := {out}) [UNFOLD]\n"
    )
}

/// The table row: the outer loop of a comparison of the C strings `a` and
/// `b` by runs. It ends with a result (`some`), or at the end of either
/// string, where the result is what the tail of the function then reads.
fn outer(a: &str, b: &str, r_loop: &str) -> String {
    let places = |r: &str, i: &str, j: &str| format!("({r}, {}, {})", at(a, i), at(b, j));
    format!(
        "loop_nest (rf := fun (s : {US} × {US}) => {r_loop} s_{a} s_{b} s.1 s.2)\n  \
         (inv := fun (b : {STATE}) m' ((i1, i2) : {US} × {US}) => Equiv.Unchanged m m' ∧ \
         b = {} ∧ i1.val ≤ s_{a}.val.length ∧ i2.val ≤ s_{b}.val.length)\n  \
         (post := fun (b : {STATE}) m' (y : Aeneas.Std.I32) => \
         ∃ (i1 i2 : {US}) (r : Option Achates.I32), Equiv.Unchanged m m' ∧ b = {} ∧ \
         i1.val ≤ s_{a}.val.length ∧ i2.val ≤ s_{b}.val.length ∧ \
         (r = some (Equiv.Loop.cI32 y) ∨ (r = none ∧ y = \
         (if (Equiv.Loop.cat s_{b}.val i2.val != 0#u8) = true then (-1)#i32 \
         else if (Equiv.Loop.cat s_{a}.val i1.val != 0#u8) = true then 1#i32 else 0#i32))))\n  \
         (measure := fun s => s_{a}.val.length - s.1.val) (start := (0#usize, 0#usize))\n  \
         (eq := {r_loop}.eq_1) (names := i1 i2) (out := y) [UNFOLD]\n",
        places("none", "i1", "i2"),
        places("r", "i1", "i2"),
    )
}

/// The table row's comparison loop: two runs of equal length from `i11`
/// and `i21`, the first ending at `end1`.
fn compare(a: &str, b: &str, r_loop: &str) -> String {
    let places = |r: &str| format!("({r}, {}, {})", at(a, "j1"), at(b, "j2"));
    format!(
        "loop_rule (rf := fun (s : {US} × {US} × Aeneas.Std.I32) => \
         {r_loop} s_{a} end1 s_{b} s.1 s.2.1 s.2.2)\n  \
         (inv := fun (b : {STATE}) m' ((j1, j2, ret) : {US} × {US} × Aeneas.Std.I32) => \
         Equiv.Unchanged m m' ∧ b = {} ∧ ret = 0#i32 ∧ i11.val ≤ j1.val ∧ j1.val ≤ end1.val ∧ \
         j2.val + i11.val = j1.val + i21.val)\n  \
         (post := fun (b : {STATE}) m' (ret : Aeneas.Std.I32) => \
         ∃ (j1 j2 : {US}) (r : Option Achates.I32), Equiv.Unchanged m m' ∧ b = {} ∧ \
         j1.val ≤ s_{a}.val.length ∧ j2.val ≤ s_{b}.val.length ∧ \
         ((r = some (Equiv.Loop.cI32 ret) ∧ ret ≠ 0#i32) ∨ \
         (r = none ∧ ret = 0#i32 ∧ j1.val = end1.val ∧ j2.val = end2.val)))\n  \
         (measure := fun s => end1.val - s.1.val) (start := (i11, i21, 0#i32))\n  \
         (eq := {r_loop}.eq_1) (out := ret) [UNFOLD]\n",
        places("none"),
        places("r"),
    )
}

/// The script of the theorem for `c` and `rust` if the pair is a
/// comparison of two C strings by runs, or why it is not. `summaries`
/// are the theorems of the functions `c` calls, which stay folded.
pub(crate) fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let [(first, Passed::CStr), (second, Passed::CStr)] = passed else {
        return Err("a walk template takes two C strings".to_owned());
    };
    if c.body.contains("Mem.alloca") {
        return Err("the C function has locals in memory".to_owned());
    }
    let prefix = rust.split('.').next().unwrap_or(rust);
    let r_loop = format!("{rust}_loop");
    let Some(outer_def) = r_defs.get(&r_loop) else {
        return Err(format!("the Rust side has no `{r_loop}`"));
    };
    if types(outer_def) != [SLICE, SLICE, USIZE, USIZE] {
        return Err(format!(
            "`{r_loop}` does not take two byte slices and two places"
        ));
    }
    let short = r_loop.split_once('.').map_or(r_loop.as_str(), |(_, s)| s);
    let starts = r_defs.get(rust).is_some_and(|d| {
        d.body
            .contains(&format!("{short} {} 0#usize 0#usize", names(d).join(" ")))
    });
    if !starts {
        return Err(format!("`{rust}` does not start `{r_loop}` at 0 and 0"));
    }
    let loops = inner(outer_def, r_defs, prefix);
    let (n1, n2) = match outer_def.params.as_slice() {
        [(n1, _), (n2, _), ..] => (n1.as_str(), n2.as_str()),
        _ => ("", ""),
    };
    let [z1, z2, d1, d2, cmp] = loops.as_slice() else {
        return Err(format!(
            "`{r_loop}` runs {} loops over a C string, the template takes five",
            loops.len()
        ));
    };
    let test = match (&z1.kind, &z2.kind, &d1.kind, &d2.kind, &cmp.kind) {
        (
            Kind::SkipByte,
            Kind::SkipByte,
            Kind::SkipTest(test),
            Kind::SkipTest(other),
            Kind::Compare,
        ) if test == other => test,
        _ => {
            return Err(format!(
                "the loops of `{r_loop}` are not two walks over a byte, two over a test and a \
                 comparison"
            ));
        }
    };
    let slices = [&z1.slice, &z2.slice, &d1.slice, &d2.slice, &cmp.slice];
    if slices != [n1, n2, n1, n2, n1] {
        return Err(format!(
            "the loops of `{r_loop}` do not take its two strings in turn"
        ));
    }
    // The C side: as many loops, the two lengths compared as pointer
    // differences, the comparison loop bounded by a pointer comparison.
    let count = |what: &str| c.body.matches(what).count();
    if count("Fuel.mk fuel") != 6 || count("Ptr.diff ") != 4 || count("Ptr.lt ") != 1 {
        return Err(
            "the C function is not one loop with five inside it, two differences compared twice \
             and one pointer comparison"
                .to_owned(),
        );
    }
    if !summaries.iter().any(|s| &s.rust == test) {
        return Err(format!("no theorem for the test `{test}` to use as a step"));
    }
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have());
    }
    let _ = writeln!(s, "byte_test_facts {test}");
    let _ = writeln!(s, "cstr_cases h_{first}\ncstr_cases h_{second}");
    let _ = writeln!(
        s,
        "loop_intro [UNFOLD] (s_{first}.val.length + s_{second}.val.length + 1)\nloop_run"
    );
    s.push_str(&outer(first, second, &r_loop));
    s.push_str(&skip(first, "i1", "i11", z1));
    s.push_str(&skip(second, "i2", "i21", z2));
    s.push_str(&skip(first, "i11", "end1", d1));
    s.push_str(&skip(second, "i21", "end2", d2));
    s.push_str("loop_run\n");
    s.push_str(&compare(first, second, &cmp.r_loop));
    s.push_str("loop_run");
    Ok(s)
}

/// The parameter names of a definition.
fn names(d: &Def) -> Vec<&str> {
    d.params.iter().map(|(n, _)| n.as_str()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const C: &str = include_str!("testdata/walks_c.lean");
    const RUST: &str = include_str!("testdata/walks_rust.lean");
    /// The script the checked file `equiv/wip/loops/mp_natural_sort_cmp.lean`
    /// holds.
    const SCRIPT: &str = include_str!("testdata/walks_script.txt");

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    fn summaries() -> Vec<Summary> {
        let text = |name: &str, rel: &str| {
            format!(
                "/-- doc -/\ntheorem {name} (m : Achates.Mem) (c : Achates.I8) :\n    \
                 Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ {rel})\n      \
                 (fun fuel => Misc.Misc.Ctype_h.{name} fuel c) m\n      \
                 (rmpv_misc.ctype.{name} (Equiv.charU8 c)) := by\n  TACTIC\n"
            )
        };
        [
            ("mp_isdigit", "r = Equiv.ofBool y", vec!["mp_isdigit"]),
            (
                "mp_tolower",
                "y = (Equiv.charU8 r)",
                vec!["mp_isupper", "mp_tolower"],
            ),
        ]
        .iter()
        .filter_map(|(n, rel, reached)| {
            let c = reached.iter().map(|f| format!("Misc.Misc.Ctype_h.{f}"));
            let r = reached.iter().map(|f| format!("rmpv_misc.ctype.{f}"));
            let rust = format!("rmpv_misc.ctype.{n}");
            Summary::of(n, &text(n, rel), c.chain(r).collect(), &rust)
        })
        .collect()
    }

    const NAME: &str = "Misc.Misc.Natural_sort_c.mp_natural_sort_cmp";
    const R_NAME: &str = "rmpv_misc.natural_sort.mp_natural_sort_cmp";

    fn script_of(passed: &[(&str, Passed)], rust: &str) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs.get(NAME).ok_or("no C definition")?;
        script(c, rust, &passed, &summaries(), &r_defs)
    }

    const TWO: [(&str, Passed); 2] = [("name1", Passed::CStr), ("name2", Passed::CStr)];

    #[test]
    fn the_row_writes_the_script_that_was_checked() {
        assert_eq!(script_of(&TWO, R_NAME).as_deref(), Ok(SCRIPT.trim_end()));
    }

    #[test]
    fn a_callee_is_read_from_its_theorem() {
        let hs = summaries();
        assert_eq!(hs.len(), 2);
        let h = hs.first().map(Summary::have).unwrap_or_default();
        assert!(
            h.starts_with(
                "have h_mp_isdigit : ∀ (m : Achates.Mem) (c : Achates.I8), Equiv.Equal (fun r m' y \
                 => Equiv.Unchanged m m' ∧ r = Equiv.ofBool y) (fun fuel => \
                 Misc.Misc.Ctype_h.mp_isdigit fuel c) m (rmpv_misc.ctype.mp_isdigit (Equiv.charU8 \
                 c)) := by\n  intros\n"
            ),
            "{h}"
        );
        let c_defs = defs(C);
        let calls = c_defs.get(NAME).map(|c| callees(c, &c_defs));
        assert_eq!(
            calls,
            Some(vec![
                "Misc.Misc.Ctype_h.mp_isdigit".to_owned(),
                "Misc.Misc.Ctype_h.mp_tolower".to_owned()
            ])
        );
    }

    #[test]
    fn another_shape_has_a_reason() {
        let e = script_of(&[("name1", Passed::CStr)], R_NAME).unwrap_err();
        assert!(e.contains("two C strings"), "{e}");
        let e = script_of(&TWO, "rmpv_misc.natural_sort.skip_zeros").unwrap_err();
        assert!(
            e.contains("does not take two byte slices and two places"),
            "{e}"
        );
        let e = script_of(&TWO, "rmpv_misc.natural_sort.none").unwrap_err();
        assert!(e.contains("has no"), "{e}");
    }
}
