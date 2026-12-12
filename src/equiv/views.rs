//! The steps of `Equiv/Views.lean`: a `struct bstr` through a pointer
//! whose `len` member the C side writes alone (`bstr_eatend`'s
//! `s->len -= prefix.len`), and the facts a Rust callee's result gives of
//! the tests it made (`rust_guard`: a true `bstr_endswith` had a suffix
//! no longer than the string, which the port's `s.len() - prefix.len()`
//! needs). Only the theorems whose script uses them import the module.

use std::collections::BTreeSet;

use super::calls::Summary;
use super::lean::Def;
use super::shape::Passed;

/// The Lean module and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Views", "Equiv/Views.lean");

/// The run of a function with a `bstr` through a pointer, and the one
/// that also takes the facts of a callee's tests where it is stuck.
const SLOT_RUN: &str = "\nslot_run\n";
const VIEWS_SLOT_RUN: &str = "\nviews_slot_run\n";

/// Whether `script` uses the module's steps.
pub(crate) fn uses(script: &str) -> bool {
    script.contains(VIEWS_SLOT_RUN)
}

/// The modules `script`, which uses the theorems `summaries`, imports:
/// theirs, and this one where it uses its steps.
pub(crate) fn imports(script: &str, summaries: &[Summary]) -> BTreeSet<String> {
    let mut imports: BTreeSet<String> = summaries.iter().flat_map(|h| h.imports.clone()).collect();
    if uses(script) {
        imports.insert(MODULE.0.to_owned());
    }
    imports
}

/// `script`, the script of `c` (whose parameters pass as `passed`), with
/// the run that the module's steps extend where `c` writes the `len`
/// member of a `struct bstr` it was given through a pointer by itself.
pub(crate) fn adjust(script: String, c: &Def, passed: &[(String, Passed)]) -> String {
    if stores_len(c, passed) {
        script.replacen(SLOT_RUN, VIEWS_SLOT_RUN, 1)
    } else {
        script
    }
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
        let out = adjust(script.to_owned(), &def(EATEND), &slot());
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
            assert_eq!(adjust(script.to_owned(), &def(body), &slot()), script);
        }
        // The `len` member of a local `bstr`, not one through a pointer.
        let local = [("s".to_owned(), Passed::Bstr)];
        assert_eq!(adjust(script.to_owned(), &def(EATEND), &local), script);
    }
}
