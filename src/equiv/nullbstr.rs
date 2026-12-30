//! A `bstr` result the C side may build as `(bstr){0}`: its `start` is
//! NULL and its `len` 0, where the port returns an empty slice
//! (`split_ext`, `bstr_split_utf8`, `mp_split_proto`). `IsBstr` needs a
//! `start` in a live block, so such a function's statement relates its
//! result by `IsBstrOrNull` (`Equiv/NullBstr.lean`), which also admits that
//! value. Other `bstr` results keep `IsBstr`: their callers need the view.

use std::collections::{BTreeMap, BTreeSet};

use super::calls;
use super::lean::Def;
use super::shape::Statement;

/// The Lean module that defines `IsBstrOrNull`, and its file; only the
/// theorems whose statement uses it import it.
pub(crate) const MODULE: (&str, &str) = ("Equiv.NullBstr", "Equiv/NullBstr.lean");

/// The result relation of a `bstr` view, and the one that admits
/// `(bstr){0}`.
const VIEW: &str = "Equiv.IsBstr m' r ";
const OR_NULL: &str = "Equiv.IsBstrOrNull m' r ";

/// The result kind in the shape, and the one that admits `(bstr){0}`.
const VIEW_KIND: &str = "bstr view result";
const OR_NULL_KIND: &str = "bstr view or `(bstr){0}` result";

/// Whether the statement `st` relates its result by `IsBstrOrNull`.
pub(crate) fn admits_null(st: &Statement) -> bool {
    st.text.contains(OR_NULL)
}

/// `st`, the statement of `c`, with its `bstr` result allowed to be
/// `(bstr){0}` where `c` may return that ([`may_return_null`]).
pub(crate) fn admit_null(st: &mut Statement, c: &Def, c_defs: &BTreeMap<String, Def>) {
    if !st.text.contains(VIEW) || !may_return_null(c, c_defs) {
        return;
    }
    st.text = st
        .text
        .replacen(VIEW, OR_NULL, 1)
        .replacen(VIEW_KIND, OR_NULL_KIND, 1);
    st.shape = st.shape.replacen(VIEW_KIND, OR_NULL_KIND, 1);
}

/// Whether `c` may return a `bstr` whose `start` is NULL: it returns a
/// compound literal (`clN`) whose `start` it set to NULL, or the result of
/// a call of a function that may.
pub(crate) fn may_return_null(c: &Def, c_defs: &BTreeMap<String, Def>) -> bool {
    may_null(c, c_defs, &mut BTreeSet::new())
}

fn may_null(c: &Def, c_defs: &BTreeMap<String, Def>, seen: &mut BTreeSet<String>) -> bool {
    if !seen.insert(c.name.clone()) {
        return false;
    }
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let returned: BTreeSet<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("return "))
        .collect();
    let nulls = null_literals(&lines);
    let callees = calls::callees(c, c_defs);
    lines.iter().any(|l| {
        let Some((var, value)) = agg_let(l) else {
            return false;
        };
        if !returned.contains(var) {
            return false;
        }
        if let Some(from) = value.strip_prefix("Mem.loadAgg ") {
            return from
                .split_whitespace()
                .next()
                .is_some_and(|v| nulls.contains(v));
        }
        let Some(f) = value.split_whitespace().next() else {
            return false;
        };
        callees
            .iter()
            .filter(|n| n.as_str() == f || n.ends_with(&format!(".{f}")))
            .filter_map(|n| c_defs.get(n))
            .any(|d| may_null(d, c_defs, seen))
    })
}

/// The compound literals (`clN`) whose `start` the C side sets to NULL.
fn null_literals<'a>(lines: &[&'a str]) -> BTreeSet<&'a str> {
    lines
        .iter()
        .filter_map(|l| {
            l.trim()
                .strip_prefix("Mem.store ")?
                .strip_suffix(" Ptr.null")
        })
        .filter(|v| is_literal(v))
        .collect()
}

/// The lines of a C body that return `(bstr){0}` itself, by their indices
/// in `lines`.
pub(crate) fn null_returns(lines: &[&str]) -> BTreeSet<usize> {
    let nulls = null_literals(lines);
    let loaded: BTreeSet<&str> = lines
        .iter()
        .filter_map(|l| {
            let (var, value) = agg_let(l.trim())?;
            let from = value.strip_prefix("Mem.loadAgg ")?;
            let from = from.split_whitespace().next()?;
            nulls.contains(from).then_some(var)
        })
        .collect();
    lines
        .iter()
        .enumerate()
        .filter_map(|(i, l)| {
            let var = l.trim().strip_prefix("return ")?;
            loaded.contains(var).then_some(i)
        })
        .collect()
}

/// A compound literal's local, as the emitter names it: `cl` and a number.
fn is_literal(v: &str) -> bool {
    v.strip_prefix("cl")
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// `let t : Agg ← value` as `(t, value)`.
fn agg_let(l: &str) -> Option<(&str, &str)> {
    let (var, value) = l.strip_prefix("let ")?.split_once(" : Agg ← ")?;
    Some((var, value))
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(name: &str, body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: Vec::new(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    const NULL_LITERAL: &str = "    if t13 then\n      Mem.undefine cl14 16\n      \
        Mem.store cl14 Ptr.null\n      let t15 : Ptr ← Ptr.add cl14 1 8\n      \
        Mem.zero t15 8\n      let t16 : Agg ← Mem.loadAgg cl14 16 8\n      return t16\n    \
        let t30 : Agg ← Mem.loadAgg ext_3 16 8\n    return t30\n";

    fn defs() -> BTreeMap<String, Def> {
        let split = def("M.P.split_ext", NULL_LITERAL);
        let get = def(
            "M.P.mp_get_ext",
            "    let t1 : Agg ← Mem.loadAgg path_p 16 8\n    \
             let t2 : Agg ← M.P.split_ext fuel t1 Ptr.null\n    return t2\n",
        );
        // A local set to `{0}` that the function returns only when its
        // length is not 0.
        let strip = def(
            "M.P.mp_strip_ext",
            "    Mem.store root_1 Ptr.null\n    let t3 : Agg ← M.P.split_ext fuel t2 root_1\n    \
             let t6 : Agg ← Mem.loadAgg root_1 16 8\n    t8 := t6\n    return t8\n",
        );
        [split, get, strip]
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    #[test]
    fn a_returned_null_literal_or_a_callee_that_returns_one_may_be_null() {
        let defs = defs();
        let may = |n: &str| may_return_null(&defs[n], &defs);
        assert!(may("M.P.split_ext"));
        assert!(may("M.P.mp_get_ext"));
        assert!(!may("M.P.mp_strip_ext"));
    }

    #[test]
    fn a_literal_is_a_local_the_emitter_names_cl() {
        assert!(is_literal("cl14"));
        assert!(!is_literal("cl"));
        assert!(!is_literal("root_1"));
        assert!(!is_literal("clx"));
    }

    fn statement(text: &str) -> Statement {
        Statement {
            shape: "bstr arguments, bstr view result".to_owned(),
            text: text.to_owned(),
            preconditions: Vec::new(),
            bstr_arg: true,
            cstr_arg: false,
            byte_arg: false,
            relations: Vec::new(),
            result_struct: None,
            passed: Vec::new(),
            back: Vec::new(),
        }
    }

    #[test]
    fn a_result_that_may_be_null_is_related_by_is_bstr_or_null() {
        let defs = defs();
        let text = "/-- `a` and `b`. Shape: bstr arguments, bstr view result. -/\n\
            theorem t (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ \
            Equiv.IsBstr m' r y.1 ∧ Equiv.BstrIn m' root y.2)";
        let mut st = statement(text);
        admit_null(&mut st, &defs["M.P.split_ext"], &defs);
        assert!(
            st.text
                .contains("Equiv.IsBstrOrNull m' r y.1 ∧ Equiv.BstrIn m' root y.2")
        );
        assert!(
            st.text
                .contains("Shape: bstr arguments, bstr view or `(bstr){0}` result.")
        );
        assert_eq!(st.shape, "bstr arguments, bstr view or `(bstr){0}` result");
        assert!(admits_null(&st));
        let mut kept = statement(text);
        admit_null(&mut kept, &defs["M.P.mp_strip_ext"], &defs);
        assert_eq!(kept.text, text);
        assert!(!admits_null(&kept));
    }
}
