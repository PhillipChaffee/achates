//! The steps of `Equiv/Views.lean`: a `struct bstr` through a pointer
//! whose `len` member the C side writes alone (`bstr_eatend`'s
//! `s->len -= prefix.len`), the facts a Rust callee's result gives of
//! the tests it made (`rust_guard`: a true `bstr_endswith` had a suffix
//! no longer than the string, which the port's `s.len() - prefix.len()`
//! needs), and where a view a callee returns lies in its argument
//! (`Equiv.TailAt`), for a caller that measures a pointer from the start
//! of a `bstr` (`split_ext`'s `ext.start - 1 - path.start`). Only the
//! theorems whose script uses them import the module.

use std::collections::{BTreeMap, BTreeSet};

use super::calls::{self, Summary};
use super::lean::{self, Def};
use super::shape::Passed;

/// The Lean module and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Views", "Equiv/Views.lean");

/// The module of the run that stores under the fuel bound
/// (`ev_run_store`), so that a callee with a loop after a store fixes the
/// bound, and its file. With it, the steps of the functions that need that
/// run: for `split_ext`, which measures a view a callee returned from the
/// start of its argument, the facts of where the views lie and the tests
/// both sides make of the measure; for `bstr_split_tok`, the port's casts
/// of an `int` position as C's and the stores into two `bstr`s through
/// pointers.
pub(crate) const MEASURE: (&str, &str) = ("Equiv.Measure", "Equiv/Measure.lean");

/// The run that fixes the fuel bound at a callee with a loop, and the one
/// that also stores under the bound.
const EV_RUN: &str = "\nev_run [";
const EV_RUN_STORE: &str = "\nev_run_store [";

/// The run of a function with a `bstr` through a pointer, and the one
/// that also takes the facts of a callee's tests where it is stuck.
const SLOT_RUN: &str = "\nslot_run\n";
const VIEWS_SLOT_RUN: &str = "\nviews_slot_run\n";

/// Whether `script` uses the module's steps or relations.
pub(crate) fn uses(script: &str) -> bool {
    script.contains(VIEWS_SLOT_RUN) || script.contains("Equiv.Tail")
}

/// The modules `script`, which uses the theorems `summaries`, imports:
/// theirs, this one where it uses its steps, and [`MEASURE`] where it
/// stores under the fuel bound.
pub(crate) fn imports(script: &str, summaries: &[Summary]) -> BTreeSet<String> {
    let mut imports: BTreeSet<String> = summaries.iter().flat_map(|h| h.imports.clone()).collect();
    if uses(script) {
        imports.insert(MODULE.0.to_owned());
    }
    if script.contains(EV_RUN_STORE) {
        imports.insert(MEASURE.0.to_owned());
    }
    imports
}

/// `script`, the script of `c` (whose parameters pass as `passed`), with
/// the run that the module's steps extend where `c` writes the `len`
/// member of a `struct bstr` it was given through a pointer by itself,
/// and with where its callees' views lie where `c` needs it
/// ([`positions`]).
pub(crate) fn adjust(
    script: String,
    c: &Def,
    passed: &[(String, Passed)],
    c_defs: &BTreeMap<String, Def>,
) -> String {
    adjust_linked(script, c, passed, c_defs, &[])
}

/// [`adjust`], where `c` also calls through instance binders the first
/// selection's functions `linked`, given their emitted definitions, and
/// those named so loop (`stream/`'s `mp_split_proto` calls
/// `Ext.bstr_split_tok.call`).
pub(crate) fn adjust_linked(
    script: String,
    c: &Def,
    passed: &[(String, Passed)],
    c_defs: &BTreeMap<String, Def>,
    linked: &[&str],
) -> String {
    let script = if stores_len(c, passed) {
        script.replacen(SLOT_RUN, VIEWS_SLOT_RUN, 1)
    } else {
        script
    };
    let script = if stores_before_loop(c, c_defs, linked) {
        script.replacen(EV_RUN, EV_RUN_STORE, 1)
    } else {
        script
    };
    positions(script, c, passed)
}

/// Whether `c` stores what a callee returned, or stores anything after a
/// callee with a loop, and then calls a callee with a loop:
/// `bstr_split_tok` stores `bstr0(tok)` in a local
/// (`Mem.storeAgg bsep_1 t1 8`) before it calls `bstr_find`, and
/// `mp_split_proto` clears its local `r` (`Mem.undefine r_1 16`) between
/// `mp_is_url` and `bstr_split_tok`. The run stops at a store into memory
/// a callee left, short of the call that fixes the fuel bound, unless it
/// stores under the bound.
fn stores_before_loop(c: &Def, c_defs: &BTreeMap<String, Def>, linked: &[&str]) -> bool {
    let loops = |n: &str| {
        lean::reach(c_defs, n, &[])
            .iter()
            .filter_map(|r| c_defs.get(r))
            .any(|d| d.recursive() || d.body.contains("Fuel.mk"))
    };
    let mut returned: Vec<&str> = Vec::new();
    let mut stored = false;
    let mut after_loop = false;
    for l in c.body.lines().map(str::trim) {
        let called = calls::called(l, c, c_defs);
        let loop_call = called.iter().any(|n| loops(n))
            || linked.iter().any(|n| l.contains(&format!("Ext.{n}.call ")));
        if stored && loop_call {
            return true;
        }
        after_loop |= loop_call;
        if !called.is_empty()
            && let Some((var, _)) = l.strip_prefix("let ").and_then(|r| r.split_once(" : "))
        {
            returned.push(var);
        }
        stored |= l
            .strip_prefix("Mem.storeAgg ")
            .and_then(|args| args.split_whitespace().nth(1))
            .is_some_and(|v| returned.contains(&v));
        stored |= after_loop
            && ["Mem.store ", "Mem.storeAgg ", "Mem.undefine ", "Mem.zero "]
                .iter()
                .any(|s| l.starts_with(s));
    }
    false
}

/// `script`, the script of `c` (whose parameters pass as `passed`): where
/// `c` measures a view a callee returned from the start of a `struct bstr`
/// argument ([`measures_view`]), each callee's theorem that returns a view
/// of one `bstr` argument (`SameBlock [x] r`) also says where the view lies
/// in `x`, and the run stores under the fuel bound: `split_ext` stores
/// `mp_basename_bstr`'s view before it calls `bstrspn`, which has a loop.
fn positions(script: String, c: &Def, passed: &[(String, Passed)]) -> String {
    if !passed
        .iter()
        .any(|(n, k)| *k == Passed::Bstr && measures_view(c, n))
    {
        return script;
    }
    let mut out: String = script
        .lines()
        .map(|l| tail_have(l).unwrap_or_else(|| l.to_owned()))
        .collect::<Vec<_>>()
        .join("\n");
    if script.ends_with('\n') {
        out.push('\n');
    }
    out.replacen(EV_RUN, EV_RUN_STORE, 1)
}

/// A callee's theorem as a `have` line, with where its view lies added
/// after `SameBlock [x] r`: the end of `x` from its first `int` argument
/// where its last `int` argument is `x`'s length (`bstr_splice(x, a,
/// x.len)`), from its only `int` argument (`bstr_cut(x, a)`), or from a
/// position its theorem does not name (`mp_basename_bstr(x)`).
pub(crate) fn tail_have(line: &str) -> Option<String> {
    let rest = line.trim_start().strip_prefix("have h_")?;
    let (binders, statement) = rest.split_once(" : Equiv.Equal (fun r m' y => ")?;
    let x = statement
        .split_once("Equiv.SameBlock [")?
        .1
        .split_once("] r)")?
        .0;
    if x.contains(',') {
        return None;
    }
    let s = binders
        .split_once(&format!(" : Equiv.IsBstr m {x} "))?
        .1
        .split(')')
        .next()?;
    let ints: Vec<&str> = binders
        .split('(')
        .filter_map(|b| b.trim_end().strip_suffix(" : Achates.I32)"))
        .collect();
    let len = format!("(Achates.UInt.toS 32 (Achates.UInt.ofNat 64 {s}.length))");
    let conj = match ints.as_slice() {
        [] => format!("Equiv.Tail {x} {s} r y"),
        [j] => format!("Equiv.TailAt {x} {s} r y (Equiv.i32 {j}).val {len}"),
        [j, .., e] => format!("Equiv.TailAt {x} {s} r y (Equiv.i32 {j}).val {e}"),
    };
    let block = format!("Equiv.SameBlock [{x}] r)");
    Some(line.replacen(&block, &format!("Equiv.SameBlock [{x}] r ∧ {conj})"), 1))
}

/// Whether `c` measures from the start of its `bstr` parameter `n`
/// ([`measures`]) and gets a `struct bstr` from a call
/// (`let t : Agg ← f fuel ..`): `split_ext`, not `bstrrchr`, whose
/// pointer is libc's `memrchr`'s.
pub(crate) fn measures_view(c: &Def, n: &str) -> bool {
    measures(c, n)
        && c.body.lines().any(|l| {
            l.trim()
                .strip_prefix("let ")
                .is_some_and(|l| l.contains(" : Agg ← ") && l.contains(" fuel "))
        })
}

/// Whether `c` reads the start of its `bstr` parameter `n` from the local
/// copy `n_p` (`let t : Ptr ← Mem.load Ptr n_p`) and takes a pointer
/// difference from it (`Ptr.diff _ t 1`).
fn measures(c: &Def, n: &str) -> bool {
    let load = format!(" : Ptr ← Mem.load Ptr {n}_p");
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let starts: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("let ")?.strip_suffix(&load))
        .collect();
    lines.iter().any(|l| {
        l.split_once("← Ptr.diff ").is_some_and(|(_, args)| {
            let words: Vec<&str> = args.split_whitespace().collect();
            matches!(words.as_slice(), [_, base, "1"] if starts.contains(base))
        })
    })
}

/// Whether `c` stores to the `len` member of a `struct bstr` it was given
/// through a pointer (`Ptr.add s_v 1 8`, a local copy of the pointer, or
/// `Ptr.add s 1 8`), and not the whole `bstr`.
fn stores_len(c: &Def, passed: &[(String, Passed)]) -> bool {
    let slots: Vec<&str> = passed
        .iter()
        .filter(|(_, k)| matches!(k, Passed::BstrRef | Passed::BstrOut))
        .map(|(n, _)| n.as_str())
        .collect();
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let members: Vec<&str> = lines
        .iter()
        .filter_map(|l| {
            let (var, value) = l.strip_prefix("let ")?.split_once(" : Ptr ← Ptr.add ")?;
            let base = value.strip_suffix(" 1 8")?;
            let base = base.strip_suffix("_v").unwrap_or(base);
            slots.contains(&base).then_some(var)
        })
        .collect();
    lines.iter().any(|l| {
        l.strip_prefix("Mem.store ")
            .and_then(|rest| rest.split_whitespace().next())
            .is_some_and(|p| members.contains(&p))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(body: &str) -> Def {
        Def {
            name: "M.B.f".to_owned(),
            params: Vec::new(),
            ret: "M Bool".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    /// `bstr_eatend` as `achates emit` writes it, after the call.
    const EATEND: &str = "    let t4 : Ptr ← Ptr.add s_v 1 8\n    let t5 : U64 ← Mem.load U64 t4\n    \
        let t6 : Ptr ← Ptr.add v_prefix_p 1 8\n    let t7 : U64 ← Mem.load U64 t6\n    \
        let t8 : U64 := (t5 - t7)\n    Mem.store t4 t8\n";

    fn slot() -> Vec<(String, Passed)> {
        vec![
            ("s".to_owned(), Passed::BstrRef),
            ("v_prefix".to_owned(), Passed::Bstr),
        ]
    }

    #[test]
    fn a_store_to_the_len_member_of_a_bstr_through_a_pointer_takes_the_views_run() {
        let script = "other_facts\nev_run [UNFOLD] 0\nslot_run\nall_goals first | slot_leaf";
        let out = adjust(script.to_owned(), &def(EATEND), &slot(), &BTreeMap::new());
        assert_eq!(
            out,
            "other_facts\nev_run [UNFOLD] 0\nviews_slot_run\nall_goals first | slot_leaf"
        );
        assert!(uses(&out));
        assert!(!uses(script));
    }

    #[test]
    fn a_read_of_the_len_member_or_a_store_of_a_whole_bstr_keeps_the_run() {
        let read = "    let t4 : Ptr ← Ptr.add s_v 1 8\n    let t5 : U64 ← Mem.load U64 t4\n";
        let whole = "    let t2 : Agg ← M.B.bstr_cut fuel t1 t3\n    Mem.storeAgg s_v t2 8\n";
        let script = "ev_run [UNFOLD] 0\nslot_run\nall_goals first | slot_leaf";
        for body in [read, whole] {
            assert_eq!(
                adjust(script.to_owned(), &def(body), &slot(), &BTreeMap::new()),
                script
            );
        }
        // The `len` member of a local `bstr`, not one through a pointer.
        let local = [("s".to_owned(), Passed::Bstr)];
        assert_eq!(
            adjust(script.to_owned(), &def(EATEND), &local, &BTreeMap::new()),
            script
        );
    }

    /// `split_ext` as `achates emit` writes it: a call, and where it sets
    /// `*root`.
    const SPLIT_EXT: &str = "    let t2 : Agg ← M.P.mp_basename_bstr fuel t1\n    \
        let t24 : Ptr ← Mem.load Ptr ext_3\n    \
        let t25 : Ptr ← Ptr.sub t24 1 (SInt.toInt (1 : I32))\n    \
        let t26 : Ptr ← Mem.load Ptr path_p\n    let t27 : I64 ← Ptr.diff t25 t26 1\n";

    /// `bstrrchr` as `achates emit` writes it: it measures libc's pointer.
    const RCHR: &str = "    let t5 : Ptr ← Ext.memrchr.call t2 t3 t4\n    \
        let t7 : Ptr ← Mem.load Ptr str_p\n    let t8 : I64 ← Ptr.diff pos_1 t7 1\n";

    const SPLICE: &str = "have h_bstr_splice (m : Achates.Mem) (str : Achates.Agg) \
        (s_str : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_str : Equiv.IsBstr m str s_str) \
        (start : Achates.I32) (v_end : Achates.I32) : Equiv.Equal (fun r m' y => \
        Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y ∧ Equiv.SameBlock [str] r) (fun fuel => \
        B.bstr_splice fuel str start v_end) m (R.bstr_splice s_str (Equiv.i32 start) \
        (Equiv.i32 v_end)) := by";

    const BASENAME: &str = "  have h_mp_basename_bstr (m : Achates.Mem) (path : Achates.Agg) \
        (s_path : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_path : Equiv.IsBstr m path s_path) : \
        Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y ∧ \
        Equiv.SameBlock [path] r) (fun fuel => P.mp_basename_bstr fuel path) m \
        (R.mp_basename_bstr s_path) := by";

    #[test]
    fn a_caller_that_measures_from_a_bstr_start_learns_where_its_callees_views_lie() {
        let path = [("path".to_owned(), Passed::Bstr)];
        let script = format!("{SPLICE}\n  equiv_tier2m [B.bstr_splice]\n{BASENAME}\n  calls_run\n");
        let out = adjust(script.clone(), &def(SPLIT_EXT), &path, &BTreeMap::new());
        assert!(out.contains(
            "Equiv.SameBlock [str] r ∧ Equiv.TailAt str s_str r y (Equiv.i32 start).val v_end)"
        ));
        assert!(out.contains("Equiv.SameBlock [path] r ∧ Equiv.Tail path s_path r y)"));
        assert!(out.ends_with("calls_run\n") && uses(&out));
        // Its run stores under the fuel bound, with the module's steps.
        let run = format!("{script}other_facts\nev_run [UNFOLD] 0\nslot_run\n");
        let out = adjust(run, &def(SPLIT_EXT), &path, &BTreeMap::new());
        assert!(out.contains("\nev_run_store [UNFOLD] 0\n") && !out.contains("\nev_run [UNFOLD]"));
        assert!(imports(&out, &[]).contains(MEASURE.0));
        assert!(!imports(&script, &[]).contains(MEASURE.0));
        // A caller that does not measure, measures no callee's view, or
        // measures from no `bstr` it was given.
        assert_eq!(
            adjust(script.clone(), &def(EATEND), &path, &BTreeMap::new()),
            script
        );
        assert!(measures(&def(RCHR), "str") && !measures_view(&def(RCHR), "str"));
        let str_ = [("str".to_owned(), Passed::Bstr)];
        assert_eq!(
            adjust(script.clone(), &def(RCHR), &str_, &BTreeMap::new()),
            script
        );
        let local = [("path".to_owned(), Passed::CStr)];
        assert_eq!(
            adjust(script.clone(), &def(SPLIT_EXT), &local, &BTreeMap::new()),
            script
        );
    }

    #[test]
    fn a_view_from_one_int_takes_the_length_as_its_end_and_two_bstrs_take_nothing() {
        let cut = "have h_bstr_cut (m : Achates.Mem) (str : Achates.Agg) (s_str : S) \
            (h_str : Equiv.IsBstr m str s_str) (n : Achates.I32) : Equiv.Equal (fun r m' y => \
            Equiv.IsBstr m' r y ∧ Equiv.SameBlock [str] r) (fun fuel => f) m (g) := by";
        let out = tail_have(cut).unwrap_or_default();
        assert!(out.contains(
            "Equiv.TailAt str s_str r y (Equiv.i32 n).val (Achates.UInt.toS 32 \
             (Achates.UInt.ofNat 64 s_str.length)))"
        ));
        let two = "have h_f (m : Achates.Mem) : Equiv.Equal (fun r m' y => \
            Equiv.SameBlock [a, b] r) (fun fuel => f) m (g) := by";
        assert_eq!(tail_have(two), None);
        assert_eq!(tail_have("have h_x := @f.callee_x"), None);
    }

    /// `bstr_split_tok` as `achates emit` writes it, to its first call
    /// after the store, and the callees as far as they matter: `bstr0`
    /// has no loop, `bstr_find` reaches one.
    const SPLIT_TOK: &str = "    let t1 : Agg ← M.B.bstr0 fuel tok_v\n    \
        Mem.storeAgg bsep_1 t1 8\n    let t2 : Agg ← Mem.loadAgg str_p 16 8\n    \
        let t3 : Agg ← Mem.loadAgg bsep_1 16 8\n    \
        let t4 : I32 ← M.B.bstr_find fuel t2 t3\n";

    fn callees() -> BTreeMap<String, Def> {
        let named = |name: &str, body: &str| Def {
            name: name.to_owned(),
            ..def(body)
        };
        [
            named("M.B.bstr0", "  pure s\n"),
            named("M.B.bstr_find", "  let t : I32 ← M.B.bstr_find0 fuel a b\n"),
            named(
                "M.B.bstr_find0",
                "  let l ← Fuel.mk fuel (fun _ => pure ())\n",
            ),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
    }

    #[test]
    fn a_store_of_a_callees_result_before_a_callee_with_a_loop_stores_under_the_fuel_bound() {
        let script = "other_facts\nev_run [UNFOLD] 0\nslot_run\n";
        let slots = [("out_left".to_owned(), Passed::BstrOut)];
        let out = adjust(script.to_owned(), &def(SPLIT_TOK), &slots, &callees());
        assert_eq!(out, "other_facts\nev_run_store [UNFOLD] 0\nslot_run\n");
        assert!(imports(&out, &[]).contains(MEASURE.0));
        // No store between the calls, a store of what no callee returned,
        // or a callee without a loop after the store: the run stays.
        let unstored = SPLIT_TOK.replace("Mem.storeAgg bsep_1 t1 8", "Mem.storeAgg bsep_1 t0 8");
        let no_loop = SPLIT_TOK.replace("bstr_find fuel", "bstr0 fuel");
        let before = "    let t4 : I32 ← M.B.bstr_find fuel t2 t3\n    \
            let t1 : Agg ← M.B.bstr0 fuel tok_v\n    Mem.storeAgg bsep_1 t1 8\n";
        for body in [unstored.as_str(), no_loop.as_str(), before] {
            assert_eq!(
                adjust(script.to_owned(), &def(body), &slots, &callees()),
                script
            );
        }
        // Any store between two callees with a loop.
        let between = "    let t4 : I32 ← M.B.bstr_find fuel t2 t3\n    \
            Mem.undefine r_1 16\n    let t5 : I32 ← M.B.bstr_find fuel t2 t3\n";
        assert_eq!(
            adjust(script.to_owned(), &def(between), &slots, &callees()),
            "other_facts\nev_run_store [UNFOLD] 0\nslot_run\n"
        );
    }
}
