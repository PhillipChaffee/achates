//! A hypothesis for a function that frees an allocation itself
//! (`bstr_decode_hex`'s `talloc_free(arr)` where a byte is not a hex
//! digit, `stream_env.c`'s `open2` freeing the name it looked up): every
//! live block of the memory, of any kind, names as its parent, if it has
//! one, a block the memory holds (`Equiv.ParentsIn`,
//! `equiv/Equiv/Parents.lean`).
//!
//! The C model's `ta_free` frees the allocation and every live allocation
//! whose chain of parents reaches it. A call's allocation takes the next
//! block number, so in a memory where a live allocation names a parent
//! number past the end, freeing the call's allocation would free that one
//! too, which the port never touches. That holds whether the allocation
//! freed is under a parent the function takes or not. The model's
//! `ta_realloc_size` gives every live block whose parent is the allocation
//! it moves the new block as its parent, so a block that names a number
//! past the end would change too. No C program builds such a
//! memory: talloc sets a parent only from a live allocation, a moved
//! allocation's children follow it, and an allocation's children are freed
//! before it. The parent the model keeps of a freed block is read by
//! nothing, and the hypothesis leaves those blocks out, so a call that
//! leaves the memory as it is (`Equiv.Unchanged`) keeps it
//! (`Equiv.ParentsIn.unchanged`): a function may log and then call one
//! that takes it.
//! `docs/research/parents-check` runs mpv's talloc to check this.
//!
//! A function that frees nothing itself takes the hypothesis too where it
//! calls, by name, one that frees an allocation it made, held in a local
//! it declares (`stream_memory.c`'s `open2` calls `bstr_decode_hex`): the
//! tiers inline the callee's body, or take its theorem, which assumes it,
//! as the step at its call. A callee that frees only a pointer it read
//! from memory or was given (`stream_resize_buffer` frees the ring the
//! stream held, `free_stream` the stream) passes nothing on: one such
//! call frees a block of the caller's memory, which no number past the
//! end reaches. A caller that makes a block and then frees it through
//! such a callee (a second ring in one call) is not found by this rule.
//!
//! A statement whose relation is `Equiv.NewNames` (a call that makes a list of C
//! strings, growing its array) takes the hypothesis too, whatever it
//! frees: the model's `ta_realloc_size` gives the children of the array
//! it moves the new block, so only the hypothesis keeps
//! every block of the caller's memory as it was.
//!
//! So does a statement whose frame is `Equiv.Grown` (a call that leaves
//! its caller an allocation) where the function reaches a
//! `ta_xrealloc_size`: the buffer it leaves was moved on the way
//! (`bstr_sanitize_utf8_latin1` appends to a `struct bstr` of its own).

use std::collections::BTreeMap;

use crate::equiv::lean::{self, Def};
use crate::equiv::shape::{Statement, stolen, strlist};

/// A call of the C model's `talloc_free`.
const FREE: &str = "Talloc.ta_free ";

/// The binder of the hypothesis.
const BINDER: &str = "(h_parents : Equiv.ParentsIn m)";

/// The hypothesis in words.
const WHY: &str = "every live block names as its parent, if it has one, a block the memory \
                   holds: talloc sets a parent only from a live allocation, a moved \
                   allocation's children follow it, and an allocation's children are freed \
                   before it";

/// Where the statement's binders end.
const BINDERS_END: &str = " :\n    Equiv.Equal";

/// The frame of a call that leaves its caller an allocation.
const GROWN: &str = "Equiv.Grown m m' ";

/// A call of the C model's `realloc`, which moves an allocation and
/// gives its children the new parent.
const REALLOC: &str = "Talloc.ta_xrealloc_size ";

/// The binder and the precondition in words, for `c`, where it calls
/// `ta_free` itself.
pub(super) fn held(c: &Def) -> Vec<(String, String)> {
    if !c.body.contains(FREE) {
        return Vec::new();
    }
    vec![(BINDER.to_owned(), WHY.to_owned())]
}

/// `st`, the statement of `c`, with the hypothesis where `c` does not
/// call `ta_free` itself but a function of `c_defs` it reaches by name
/// frees one of its own locals (an allocation that function made),
/// where `st` returns a new list of names, or where it is `Grown` and a
/// function `c` reaches moves an allocation: the buffer `c` leaves its
/// caller was grown on the way, and a block of the caller's that named a
/// block the memory does not hold as its parent could be taken for a
/// child of the buffer that moved.
pub(crate) fn reached(st: &mut Statement, c: &Def, c_defs: &BTreeMap<String, Def>) {
    if c.body.contains(FREE) {
        return;
    }
    let callees: Vec<&Def> = lean::reach(c_defs, &c.name, &[])
        .iter()
        .filter_map(|n| c_defs.get(n))
        .collect();
    let frees = st.text.contains(strlist::NEW) || callees.iter().any(|d| frees_local(d));
    let grown = [GROWN, stolen::FRAME].iter().any(|f| st.text.contains(f));
    let moves = grown && callees.iter().any(|d| d.body.contains(REALLOC));
    if !frees && !moves {
        return;
    }
    st.text = st
        .text
        .replacen(BINDERS_END, &format!(" {BINDER}{BINDERS_END}"), 1);
    st.preconditions.push(WHY.to_owned());
}

/// Whether `d` frees a local it declares (`let mut arr_1 : Ptr := t7`,
/// then `Talloc.ta_free arr_1`): what it allocated, not a pointer it read
/// from memory, as `stream_resize_buffer` frees the ring the stream held,
/// nor one it was given, as `free_stream` frees its stream
/// (`let mut s_v : Ptr := s`).
fn frees_local(d: &Def) -> bool {
    let declared = |v: &str| {
        let decl = format!("let mut {v} : Ptr := ");
        d.body.lines().any(|l| {
            l.trim()
                .strip_prefix(&decl)
                .is_some_and(|init| !d.params.iter().any(|(p, _)| p == init))
        })
    };
    d.body
        .lines()
        .filter_map(|l| l.trim().strip_prefix(FREE))
        .any(declared)
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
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

    /// The part of `bstr_decode_hex` that frees its array.
    const FREES: &str = "      if ((decide (a_3 < (0 : I32))) || (decide (b_4 < (0 : I32)))) then\n        \
        Talloc.ta_free arr_1\n        return ((0 : I32) != 0)\n";

    #[test]
    fn a_function_that_frees_an_allocation_assumes_the_parents_are_held() {
        let out = held(&def(FREES));
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_parents : Equiv.ParentsIn m)")
        );
        assert!(
            out.iter()
                .all(|(_, w)| w.starts_with("every live block names")
                    && w.contains("children are freed before it"))
        );
        // No `ta_free`: nothing to assume.
        assert!(held(&def("  pure true\n")).is_empty());
    }

    fn statement() -> Statement {
        Statement {
            shape: String::new(),
            text: format!("theorem open2 (m : Achates.Mem){BINDERS_END} R)\n"),
            preconditions: Vec::new(),
            bstr_arg: false,
            cstr_arg: false,
            byte_arg: false,
            relations: Vec::new(),
            passed: Vec::new(),
            result_struct: None,
            back: Vec::new(),
        }
    }

    /// `stream_memory.c`'s `open2`, which calls `bstr_decode_hex`;
    /// `stream_drop_buffers`, which calls `stream_resize_buffer`, which
    /// frees the ring the stream held; a function that calls nothing; and
    /// `stream_slice.c`'s `s_close`, which calls `free_stream`, which
    /// frees the stream it is given.
    fn defs() -> BTreeMap<String, Def> {
        let named = |name: &str, body: &str| Def {
            name: name.to_owned(),
            ..def(body)
        };
        let decode = format!("    let mut arr_1 : Ptr := t7\n{FREES}");
        [
            named("M.B.open2", "      let ok ← M.B.bstr_decode_hex fuel s t\n"),
            named("M.B.bstr_decode_hex", &decode),
            named("M.B.drop", "  M.B.stream_resize_buffer fuel s_v 0 0\n"),
            named(
                "M.B.stream_resize_buffer",
                "  let t54 : Ptr ← Mem.load Ptr t53\n  Talloc.ta_free t54\n",
            ),
            named("M.B.fill_buffer", "  pure true\n"),
            Def {
                params: vec![("s".to_owned(), "Ptr".to_owned())],
                ..named(
                    "M.B.free_stream",
                    "  let mut s_v : Ptr := s\n  Talloc.ta_free s_v\n",
                )
            },
            named("M.B.s_close", "  M.B.free_stream fuel t4\n"),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
    }

    #[test]
    fn a_function_that_calls_one_that_frees_assumes_the_parents_are_held() {
        let defs = defs();
        let mut st = statement();
        reached(&mut st, &defs["M.B.open2"], &defs);
        assert!(
            st.text
                .contains(&format!("(m : Achates.Mem) {BINDER}{BINDERS_END}"))
        );
        assert_eq!(st.preconditions, vec![WHY.to_owned()]);
        // The function that frees has it from `held` already; one that
        // reaches only a `ta_free` of a pointer read from memory or given
        // as an argument, or none, gets none.
        for f in [
            "M.B.bstr_decode_hex",
            "M.B.drop",
            "M.B.s_close",
            "M.B.fill_buffer",
        ] {
            let mut st = statement();
            reached(&mut st, &defs[f], &defs);
            assert!(!st.text.contains(BINDER), "{f}");
            assert!(st.preconditions.is_empty(), "{f}");
        }
    }

    #[test]
    fn a_call_that_leaves_a_buffer_it_grew_assumes_the_parents_are_held() {
        let mut defs = defs();
        for (name, body) in [
            (
                "M.B.append",
                "  let t3 : Ptr ← Talloc.ta_xrealloc_size ctx t1 t2\n",
            ),
            ("M.B.fill", "  M.B.append fuel talloc_ctx new_1 t12\n"),
        ] {
            let d = Def {
                name: name.to_owned(),
                ..def(body)
            };
            defs.insert(d.name.clone(), d);
        }
        let grown = |f: &str| {
            let mut st = statement();
            st.text = st.text.replace(" R)", &format!(" {GROWN}talloc_ctx ∧ R)"));
            reached(&mut st, &defs[f], &defs);
            st
        };
        let st = grown("M.B.fill");
        assert!(
            st.text
                .contains(&format!("(m : Achates.Mem) {BINDER}{BINDERS_END}"))
        );
        assert_eq!(st.preconditions, vec![WHY.to_owned()]);
        // An allocation that no call moves: `bstrdup0`'s.
        assert!(!grown("M.B.fill_buffer").text.contains(BINDER));
        // A buffer moved, where the statement leaves the caller none.
        let mut st = statement();
        reached(&mut st, &defs["M.B.fill"], &defs);
        assert!(!st.text.contains(BINDER));
    }

    #[test]
    fn a_call_that_grows_a_list_assumes_the_parents_are_held() {
        let defs = defs();
        let mut st = statement();
        st.text = st
            .text
            .replace(" R)", &format!(" {}12 m m' r y.1.val)", strlist::NEW));
        reached(&mut st, &defs["M.B.fill_buffer"], &defs);
        assert!(
            st.text
                .contains(&format!("(m : Achates.Mem) {BINDER}{BINDERS_END}"))
        );
        assert_eq!(st.preconditions, vec![WHY.to_owned()]);
    }
}
