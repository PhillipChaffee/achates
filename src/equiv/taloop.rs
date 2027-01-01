//! The template of a loop that grows a talloc buffer by calls of functions
//! that have theorems (`add_indent`): the C side takes a `struct bstr *`
//! whose buffer it grows and `int` arguments; an `int` counts from 0 by 1
//! while it is below one of them, and each pass only calls functions that
//! have theorems, one of which grows the buffer (`bstr_xappend`). The port
//! takes the vector, gives it back, and counts an `i32` the same way.
//!
//! The script works from the port's result. The statement's room
//! hypothesis gives the port's result `z`; replaying the port's body on
//! that equation (`ta_replay`) gives each call it makes and what the call
//! returned. The C side then runs alone (`ta_run`): each call is a step
//! by the callee's theorem (`known_call_step`), and the buffer's facts go
//! from call to call (`Equiv.TaChain`). The loop is a loop rule
//! (`ta_count`) whose invariant is that chain and the port's loop
//! returning `z`. The tactics are in `Equiv/TaLoop.lean`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::blocks::with_block;
use super::calls::{Summary, all_have_theorems, callees};
use super::lean::Def;
use super::loops::{cut, has, short};
use super::shape::Passed;

/// The module of the tactics, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TaLoop", "Equiv/TaLoop.lean");

/// The Rust type of the buffer.
const VEC: &str = "alloc.vec.Vec Std.U8";

/// The Rust result of a function that gives the buffer back.
const RESULT: &str = "Result (alloc.vec.Vec Std.U8)";

/// The Rust loop's state: the buffer and the count.
const STATE: &str = "Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32";

/// What a callee's statement says of a buffer it may grow.
const GROWS: &str = "Equiv.TaGrown m m'";

/// The names the script gives, which no argument may have.
const TAKEN: [&str; 5] = ["z", "hz", "fuel", "hfuel", "m"];

/// The one buffer among the arguments `passed`, where the others are
/// `int`s, or why not.
fn buffer(passed: &[(String, Passed)]) -> Result<&str, String> {
    let mut buffers = passed.iter().filter(|(_, k)| *k == Passed::TaBstr);
    let (Some((b, _)), None) = (buffers.next(), buffers.next()) else {
        return Err("the template takes one talloc buffer".to_owned());
    };
    if passed
        .iter()
        .any(|(n, k)| !matches!(k, Passed::TaBstr | Passed::Scalar) || TAKEN.contains(&n.as_str()))
    {
        return Err(
            "the arguments besides the talloc buffer are not all scalars, or one has a name \
             the script gives"
                .to_owned(),
        );
    }
    Ok(b)
}

/// The C count and the argument it counts below: the loop's first test
/// is `if !(decide (k < x_v)) then break`, where `k` starts at 0 and goes
/// up by 1 at the end of each pass and `x_v` is the copy of the `int`
/// argument `x`. The count is the only variable the loop sets, and the
/// test is its only way out.
fn count<'a>(c: &'a Def, passed: &[(String, Passed)]) -> Result<(&'a str, String), String> {
    let cut = cut(c)?;
    let not = || "the loop is not a count from 0 by 1 below an `int` argument".to_owned();
    let test = cut
        .body
        .iter()
        .find(|l| !l.trim().is_empty())
        .and_then(|l| {
            l.trim()
                .strip_prefix("if !(decide (")?
                .strip_suffix(")) then break")?
                .split_once(" < ")
        })
        .ok_or_else(not)?;
    let (k, copy) = test;
    let bound = passed
        .iter()
        .find(|(n, k)| *k == Passed::Scalar && copy == format!("{n}_v"))
        .map(|(n, _)| n.clone())
        .ok_or_else(not)?;
    let starts = has(&cut.before, &format!("let mut {k} : I32 := (0 : I32)"))
        && has(&cut.before, &format!("let mut {copy} : I32 := {bound}"));
    let sets: Vec<&str> = cut
        .body
        .iter()
        .filter_map(|l| l.trim().split_once(" := "))
        .filter(|(lhs, _)| !lhs.starts_with("let "))
        .map(|(lhs, _)| lhs)
        .collect();
    let goes_up = cut.body.iter().any(|l| {
        l.trim()
            .strip_prefix(&format!("{k} := "))
            .is_some_and(|t| has(&cut.body, &format!("let {t} : I32 ← SInt.add ")))
    });
    let one_way_out =
        cut.body.iter().filter(|l| l.contains("break")).count() == 1 && !has(&cut.body, "return");
    if !starts || sets != [k] || !goes_up || !one_way_out {
        return Err(not());
    }
    Ok((k, bound))
}

/// Whether the C function `name` and every function it calls run
/// without a loop: its theorem then holds at any fuel, as a step takes
/// it (`Equiv.equal_any_fuel`).
fn fuel_free(name: &str, c_defs: &BTreeMap<String, Def>, seen: &mut BTreeSet<String>) -> bool {
    if !seen.insert(name.to_owned()) {
        return true;
    }
    let Some(d) = c_defs.get(name) else {
        return true;
    };
    !d.recursive()
        && !d.body.contains("Fuel.mk")
        && callees(d, c_defs)
            .iter()
            .all(|n| fuel_free(n, c_defs, seen))
}

/// The Rust loop of `rust`, where it counts an `i32` from 0 by 1 below
/// the argument at `bound` and gives the buffer back after it: `rust`
/// calls it on the buffer, that argument and 0.
fn rust_count(rust: &str, bound: usize, r_defs: &BTreeMap<String, Def>) -> Result<String, String> {
    let r_loop = format!("{rust}_loop");
    let not = || {
        format!(
            "`{r_loop}` does not count an `i32` from 0 by 1 below an argument and give the \
             buffer back after it"
        )
    };
    let (Some(lp), Some(top)) = (r_defs.get(&r_loop), r_defs.get(rust)) else {
        return Err(not());
    };
    let [(buf, t_buf), (top_arg, t_top), (count, t_count)] = lp.params.as_slice() else {
        return Err(not());
    };
    let typed = t_buf == VEC && t_top == "Std.I32" && t_count == "Std.I32" && lp.ret == RESULT;
    let tests = lp
        .body
        .trim_start()
        .starts_with(&format!("if {count} < {top_arg}"))
        && lp.body.contains(&format!("{count} + 1#i32"))
        && lp.body.contains(&format!("else ok {buf}"));
    let arg = top
        .params
        .get(bound)
        .map(|(a, _)| a.as_str())
        .unwrap_or_default();
    let starts = top.ret == RESULT
        && top.params.first().is_some_and(|(_, t)| t == VEC)
        && top.body.lines().any(|l| {
            l.contains(&format!("{} ", short(&r_loop)))
                && l.trim_end().ends_with(&format!(" {arg} 0#i32"))
        });
    if typed && tests && starts {
        Ok(r_loop)
    } else {
        Err(not())
    }
}

/// That the port's function `h.rust`, a callee that grows the buffer,
/// gives back a vector at least as long as the one it takes first:
/// `h_grows_<i>`, by `ta_grows_fn`.
fn grows_fn(i: usize, h: &Summary, r_defs: &BTreeMap<String, Def>) -> Result<String, String> {
    let r = &h.rust;
    let d = r_defs
        .get(r)
        .filter(|d| d.ret == RESULT && d.params.first().is_some_and(|(_, t)| t == VEC))
        .ok_or_else(|| format!("`{r}` does not take the buffer first and give it back"))?;
    let names: Vec<String> = d.params.iter().map(|(n, _)| format!("{n}'")).collect();
    let (names, first) = (names.join(" "), names.first().cloned().unwrap_or_default());
    Ok(format!(
        "have h_grows_{i} : ∀ {names} w', {r} {names} = .ok w' → {first}.val.length ≤ w'.val.length := by\n  \
         intro {names} w' hw\n  \
         ta_grows_fn {r} hw\n"
    ))
}

/// The Rust loop as a function of its state, and its measure: what is
/// left to count below `x`.
fn loop_fns(r_loop: &str, x: &str) -> (String, String) {
    (
        format!("fun (s : {STATE}) => {r_loop} s.1 ({x}) s.2"),
        format!("fun (s : {STATE}) => (({x}).val - s.2.val).toNat"),
    )
}

/// The script of a loop that grows a talloc buffer by calls, or why the
/// template does not take the function. `statics` is the selection's
/// `Statics.init` and the static objects the C side names itself.
pub(crate) fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    (init, statics): (&str, &[String]),
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let b = buffer(passed)?;
    let (_, bound) = count(c, passed)?;
    all_have_theorems(c, summaries, c_defs, Some("the loop calls no function"))?;
    let growing: Vec<&Summary> = summaries
        .iter()
        .filter(|h| h.statement.contains(GROWS))
        .collect();
    if growing.is_empty() {
        return Err("no function it calls grows the buffer".to_owned());
    }
    if !callees(c, c_defs)
        .iter()
        .all(|n| fuel_free(n, c_defs, &mut BTreeSet::new()))
    {
        return Err("a function it calls loops: its theorem holds at its own fuel".to_owned());
    }
    let at = passed
        .iter()
        .position(|(n, _)| *n == bound)
        .unwrap_or_default();
    let r_loop = rust_count(rust, at, r_defs)?;
    let x = format!("Equiv.i32 {bound}");
    let (rf, measure) = loop_fns(&r_loop, &x);
    let mut s = String::new();
    // Where a callee's view lies (`PtrBlock`) shows it apart from the
    // buffer, for the next call (`Equiv.TaApart`).
    for h in summaries {
        s.push_str(&with_block(h).have(passed));
    }
    let mut objects: Vec<String> = statics.to_vec();
    objects.extend([rust.to_owned(), r_loop.clone()]);
    let _ = write!(
        s,
        "obtain ⟨z, hz, h_room⟩ := h_{b}_room\n\
         have h_keeps : Equiv.Keeps {init} := by keeps_run\n\
         have h_chain := Equiv.taChain_start h_statics h_{b} h_{b}_fits\n\
         ta_strings [{}]\n",
        objects.join(", ")
    );
    for (i, h) in growing.iter().enumerate() {
        s.push_str(&grows_fn(i, h, r_defs)?);
    }
    let _ = write!(
        s,
        "have h_grows_{} : ∀ b' n' w', {r_loop} b' ({x}) n' = .ok w' → b'.val.length ≤ w'.val.length := by\n  \
         intro b' n' w' hw\n  \
         ta_grows_loop (rf := {rf})\n    \
         (measure := {measure})\n    \
         (eq := {r_loop}.eq_1) (start := (b', n')) (next := (_, _)) hw\n\
         refine ⟨({x}).val.toNat + 1, fun fuel hfuel => ?_⟩\n\
         rw [hz]\n\
         simp only [StateT.run_bind, Equiv.except_bind_ok, {c_name}, {rust}]\n\
         simp only [{c_name}, {rust}] at hz\n\
         ta_replay hz\n\
         ta_run\n\
         all_goals first\n  \
         | ta_leaf\n  \
         | ta_count (rf := {rf})\n      \
         (cst := fun (s : {STATE}) => Equiv.Loop.cI32 s.2)\n      \
         (measure := {measure})\n      \
         (next := (_, _)) (eq := {r_loop}.eq_1) (init := {init}) (p := {b}) (q := q_{b})",
        growing.len(),
        c_name = c.name,
    );
    Ok(s)
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const C: &str = include_str!("testdata/taloop_c.lean");
    const RUST: &str = include_str!("testdata/taloop_rust.lean");
    /// The script the generator wrote for `add_indent`, which Lean checked
    /// with the theorems of `bstr0` and `bstr_xappend` given.
    const SCRIPT: &str = include_str!("testdata/taloop_script.txt");

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    fn summary(name: &str, binders: &str, rel: &str, calls: (&str, &str), tactic: &str) -> Summary {
        let (c, r) = calls;
        let text = format!(
            "/-- doc -/\ntheorem {name} (m : Achates.Mem) {binders} :\n    \
             Equiv.Equal (fun r m' y => {rel})\n      \
             (fun fuel => {c}) m\n      ({r}) := by\n  TACTIC\n"
        );
        let rust = r.split_whitespace().next().unwrap_or_default();
        Summary::of(name, &text, tactic.to_owned(), vec![], rust).expect("a summary")
    }

    /// The theorems of `bstr0` and `bstr_xappend` as the generator states
    /// them.
    fn summaries() -> Vec<Summary> {
        vec![
            summary(
                "bstr0",
                "(s : Achates.Ptr) (s_s : Aeneas.Std.Slice Aeneas.Std.U8) (h_s : Equiv.IsCStr m s s_s)",
                "Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y",
                ("Misc.Misc.Bstr_h.bstr0 fuel s", "rmpv_misc.bstr.bstr0 s_s"),
                "equiv_tier2 [Misc.Misc.Bstr_h.bstr0, rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, \
                 rmpv_misc.clib.strlen]",
            ),
            summary(
                "bstr_xappend",
                XAPPEND,
                "Equiv.TaGrown m m' s q_s ∧ ∃ q', Equiv.TaBstr m' s q' y.val ∧ Equiv.TaFits m' q' \
                y.val.length ∧ Equiv.TaFresh m q_s q'",
                (
                    "Misc.Misc.Bstr_c.bstr_xappend fuel talloc_ctx s append",
                    "rmpv_misc.bstr.bstr_xappend v_s s_append",
                ),
                "equiv_alloc [Misc.Misc.Bstr_c.bstr_xappend, Misc.Misc.Bstr_c.resize_append, \
                 Misc.Statics.str_21, Misc.Statics.str_22, Misc.Statics.str_23, Misc.Statics.str_24, \
                 rmpv_misc.bstr.bstr_xappend, rmpv_misc.bstr.resize_append]",
            ),
        ]
    }

    /// The binders of `bstr_xappend`'s theorem after its memory.
    const XAPPEND: &str = "(h_statics : Equiv.StaticsReady Misc.Statics.init m) (talloc_ctx : Achates.Ptr) \
    (h_talloc_ctx : Equiv.TallocParent m talloc_ctx) (s : Achates.Ptr) (q_s : \
    Achates.Ptr) (v_s : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (h_s : Equiv.TaBstr \
    m s q_s v_s.val) (append : Achates.Agg) (s_append : (Aeneas.Std.Slice \
    Aeneas.Std.U8)) (h_append : Equiv.IsBstr m append s_append) (h_s_append : \
    Equiv.TaApart s q_s append) (h_s_fits : Equiv.TaFits m q_s v_s.val.length) \
    (h_s_short : Equiv.TaRoom v_s.val) (h_append_small : s_append.length < \
    Equiv.allocBound) (h_s_room : ∃ y, (rmpv_misc.bstr.bstr_xappend v_s s_append) = \
    .ok y ∧ Equiv.TaRoom y.val) (h_s_heap : Equiv.NotStatic Misc.Statics.init s)";

    const PASSED: [(&str, Passed); 2] = [("b", Passed::TaBstr), ("indent", Passed::Scalar)];

    fn script_of(c: &str, passed: &[(&str, Passed)], hs: &[Summary]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let statics = [
            "Misc.Statics.str_20".to_owned(),
            "Misc.Statics.str_95".to_owned(),
        ];
        let c = c_defs.get(c).ok_or("no C definition")?;
        script(
            c,
            "rmpv_misc.json.add_indent",
            &passed,
            hs,
            ("Misc.Statics.init", &statics),
            &c_defs,
            &r_defs,
        )
    }

    #[test]
    fn appending_spaces_up_to_an_int_argument_is_a_count_of_steps() {
        let s = script_of("Misc.Misc.Json_c.add_indent", &PASSED, &summaries());
        assert_eq!(s.as_deref(), Ok(SCRIPT.trim_end()));
    }

    #[test]
    fn a_callee_without_a_theorem_leaves_the_loop_without_a_script() {
        let hs = summaries().into_iter().take(1).collect::<Vec<_>>();
        let s = script_of("Misc.Misc.Json_c.add_indent", &PASSED, &hs);
        assert_eq!(
            s,
            Err("no theorem to use as a step for `Misc.Misc.Bstr_c.bstr_xappend`".to_owned())
        );
    }

    #[test]
    fn calls_that_only_read_the_buffer_are_not_this_template() {
        let mut hs = summaries();
        for h in &mut hs {
            h.statement = h.statement.replace(GROWS, "Equiv.Unchanged m m'");
        }
        let s = script_of("Misc.Misc.Json_c.add_indent", &PASSED, &hs);
        assert_eq!(s, Err("no function it calls grows the buffer".to_owned()));
    }

    #[test]
    fn a_count_that_goes_down_is_not_this_template() {
        let s = script_of("Misc.Misc.Json_c.add_dedent", &PASSED, &summaries());
        assert_eq!(
            s,
            Err("the loop is not a count from 0 by 1 below an `int` argument".to_owned())
        );
    }

    #[test]
    fn a_second_buffer_or_a_slice_argument_is_not_this_template() {
        let two = [("b", Passed::TaBstr), ("c", Passed::TaBstr)];
        let slice = [("b", Passed::TaBstr), ("indent", Passed::Bstr)];
        for passed in [&two[..], &slice[..]] {
            let s = script_of("Misc.Misc.Json_c.add_indent", passed, &summaries());
            assert!(s.is_err(), "{s:?}");
        }
    }

    #[test]
    fn a_callee_with_a_loop_of_its_own_is_not_a_step_at_any_fuel() {
        let mut c_defs = defs(C);
        let x = "Misc.Misc.Bstr_c.bstr_xappend";
        let mut d = c_defs.get(x).cloned().expect("bstr_xappend");
        d.body.push_str("\n  for _ in Fuel.mk fuel do\n    break\n");
        c_defs.insert(x.to_owned(), d);
        assert!(!fuel_free(x, &c_defs, &mut BTreeSet::new()));
        assert!(fuel_free(
            "Misc.Misc.Bstr_h.bstr0",
            &c_defs,
            &mut BTreeSet::new()
        ));
    }

    /// `defs` of the test data `text` with `old` written as `new`.
    fn edited(text: &str, old: &str, new: &str) -> BTreeMap<String, Def> {
        assert!(text.contains(old), "{old}");
        defs(&text.replacen(old, new, 1))
    }

    #[test]
    fn a_c_loop_with_another_way_out_or_another_count_is_not_this_template() {
        let passed = PASSED.map(|(n, k)| (n.to_owned(), k));
        let of = |c_defs: &BTreeMap<String, Def>| {
            let c = c_defs
                .get("Misc.Misc.Json_c.add_indent")
                .expect("the C side");
            count(c, &passed).map(|(k, bound)| (k.to_owned(), bound))
        };
        assert_eq!(of(&defs(C)), Ok(("n_1".to_owned(), "indent".to_owned())));
        let step = "    let t3 : I32 := n_1\n";
        let first = "    if !(decide (n_1 < indent_v)) then break\n";
        for (old, new) in [
            (step, "    if t9 then break\n    let t3 : I32 := n_1\n"),
            (step, "    return ()\n    let t3 : I32 := n_1\n"),
            (step, "    indent_v := t2\n    let t3 : I32 := n_1\n"),
            (first, "    if !(decide (n_1 ≤ indent_v)) then break\n"),
            (first, "    if !(decide (n_1 < other_v)) then break\n"),
            (
                "let mut n_1 : I32 := (0 : I32)",
                "let mut n_1 : I32 := (1 : I32)",
            ),
            (
                "let mut indent_v : I32 := indent",
                "let mut indent_v : I32 := n",
            ),
            (
                "let t4 : I32 ← SInt.add t3 1",
                "let t4 : I32 ← SInt.sub t3 1",
            ),
        ] {
            assert!(of(&edited(C, old, new)).is_err(), "{new}");
        }
    }

    #[test]
    fn a_rust_loop_that_is_no_such_count_is_not_this_template() {
        let rust = "rmpv_misc.json.add_indent";
        let r_loop = format!("{rust}_loop");
        assert_eq!(rust_count(rust, 1, &defs(RUST)), Ok(r_loop));
        assert!(rust_count(rust, 0, &defs(RUST)).is_err());
        assert!(rust_count("rmpv_misc.bstr.bstr_xappend", 1, &defs(RUST)).is_err());
        let params = "(b : alloc.vec.Vec Std.U8) (indent : Std.I32) (n : Std.I32)";
        let top = "def json.add_indent\n  (b : alloc.vec.Vec Std.U8) (indent : Std.I32) :\n  \
                   Result (alloc.vec.Vec Std.U8)";
        for (old, new) in [
            (
                params,
                params.replace("(b : alloc.vec.Vec Std.U8)", "(b : Slice Std.U8)"),
            ),
            (
                params,
                params.replace("(indent : Std.I32)", "(indent : Std.U32)"),
            ),
            (params, params.replace("(n : Std.I32)", "(n : Std.Usize)")),
            (params, format!("{params} (more : Bool)")),
            ("if n < indent", "if n <= indent".to_owned()),
            ("n + 1#i32", "n + 2#i32".to_owned()),
            ("else ok b", "else ok v".to_owned()),
            ("b1 indent 0#i32", "b1 indent 1#i32".to_owned()),
            (
                top,
                top.replace("Result (alloc.vec.Vec Std.U8)", "Result Std.I32"),
            ),
            (
                top,
                top.replace("(b : alloc.vec.Vec Std.U8)", "(b : Slice Std.U8)"),
            ),
        ] {
            assert!(
                rust_count(rust, 1, &edited(RUST, old, &new)).is_err(),
                "{new}"
            );
        }
    }

    #[test]
    fn the_arguments_besides_the_buffer_are_scalars_with_names_of_their_own() {
        let of = |others: &[(&str, Passed)]| {
            let mut passed = vec![("b".to_owned(), Passed::TaBstr)];
            passed.extend(others.iter().map(|(n, k)| ((*n).to_owned(), *k)));
            buffer(&passed).map(str::to_owned)
        };
        assert_eq!(of(&[]), Ok("b".to_owned()));
        assert_eq!(of(&[("n", Passed::Scalar)]), Ok("b".to_owned()));
        for name in TAKEN {
            assert!(of(&[(name, Passed::Scalar)]).is_err(), "{name}");
        }
        assert!(of(&[("n", Passed::CStr)]).is_err());
    }
}
