//! Tests of the template for a function that makes room in a talloc
//! buffer.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Passed, Proto, StructArgs, statement};
use super::{arg, makes_room};
use crate::equiv::lean::Def;

fn def(name: &str, params: &[(&str, &str)], ret: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

/// The parts of `resize_append` the template reads.
const BODY: &str = "  let mut s_v : Ptr := s\n  \
    let t1 : Ptr ← Mem.load Ptr s_v\n  \
    let t2 : U64 ← Talloc.ta_get_size t1\n  \
    let t11 : Ptr ← Mem.load Ptr s_v\n    \
    let t12 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v t11 (size_1 + append_min_v)\n    \
    Mem.store s_v t12\n  pure ()\n";

fn sides(body: &str, more: &[(&str, &str, &str, &str)]) -> (Def, Def, Proto) {
    let mut params = vec![
        ("fuel", "Nat"),
        ("talloc_ctx", "Ptr"),
        ("s", "Ptr"),
        ("append_min", "U64"),
    ];
    let mut irs = vec!["ptr<void>", "ptr<struct bstr>", "unsigned long:u64"];
    let mut rust = vec![("append_min", "Std.Usize")];
    for (n, lean, ir, r) in more {
        params.push((n, lean));
        irs.push(ir);
        rust.push((n, r));
    }
    (
        def("C.resize_append", &params, "M Unit", body),
        def("R.resize_append", &rust, "Result Unit", ""),
        Proto {
            params: irs.iter().map(|ir| (*ir).to_owned()).collect(),
            ret: "void".to_owned(),
        },
    )
}

#[test]
fn room_made_in_a_buffer_the_port_does_not_take() {
    let (c, r, p) = sides(BODY, &[]);
    let st = statement("t", &c, &p, &r, Some("S.init"), false, &StructArgs::new()).unwrap();
    // The bytes the buffer holds, and the count as the same number on both
    // sides.
    assert!(st.text.contains(
        "(s : Achates.Ptr) (q_s : Achates.Ptr) (b_s : List Aeneas.Std.U8) \
         (h_s : Equiv.TaBstr m s q_s b_s) (append_min : Achates.U64) \
         (n_append_min : Aeneas.Std.Usize) (h_append_min : n_append_min.bv.toNat = \
         append_min.bv.toNat)"
    ));
    assert!(st.text.contains(
        "(h_s_fits : Equiv.TaFits m q_s b_s.length) (h_s_short : Equiv.TaRoom b_s) \
         (h_append_min_small : append_min.bv.toNat ≤ Equiv.allocBound) \
         (h_s_heap : Equiv.NotStatic S.init s) :"
    ));
    // After the call the bytes are as they were, with room for the count.
    assert!(
        st.text.contains(
            "(fun r m' y => Equiv.TaGrown m m' s q_s ∧ ∃ q', Equiv.TaBstr m' s q' b_s ∧ \
             Equiv.TaFits m' q' (b_s.length + append_min.bv.toNat) ∧ \
             Equiv.TaSpace m' q' (b_s.length + append_min.bv.toNat) ∧ Equiv.TaFresh m q_s q')"
        ),
        "{}",
        st.text
    );
    assert!(st.text.contains("(R.resize_append n_append_min) := by"));
    assert_eq!(
        st.shape,
        "size and talloc buffer the port does not take and talloc parent arguments, no result, \
         room made in a talloc buffer"
    );
    assert!(st.alloc() && st.ta_buffer() && !st.bstr_slots());
    assert_eq!(
        st.passed.last(),
        Some(&("append_min".to_owned(), Passed::Size))
    );
}

#[test]
fn a_buffer_the_call_writes_into_is_no_such_buffer() {
    // The `len` member is written too: the port would have to give it back.
    let body = BODY.replace(
        "    Mem.store s_v t12\n",
        "    Mem.store s_v t12\n    let t13 : Ptr ← Ptr.add s_v 1 8\n    Mem.store t13 t2\n",
    );
    let (c, r, p) = sides(&body, &[]);
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("the port does not give `s`"), "{why}");
    // A `struct bstr *` the C side only writes is an output.
    let (c, r, p) = sides("  Mem.storeAgg s_v t1 8\n  pure ()\n", &[]);
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("the port does not give `s`"), "{why}");
}

#[test]
fn room_made_next_to_another_argument_is_refused() {
    let (c, r, p) = sides(BODY, &[("b", "Agg", "struct bstr", "Slice Std.U8")]);
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("the template takes one buffer"), "{why}");
}

#[test]
fn a_size_alone_needs_no_bound() {
    let c = def("C.f", &[("fuel", "Nat"), ("n", "U64")], "M I32", "");
    let r = def("R.f", &[("n", "Std.Usize")], "Result Std.I32", "");
    let p = Proto {
        params: vec!["unsigned long:u64".to_owned()],
        ret: "int:i32".to_owned(),
    };
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.text.contains(
        "(n : Achates.U64) (n_n : Aeneas.Std.Usize) (h_n : n_n.bv.toNat = n.bv.toNat) :"
    ));
    assert!(!st.text.contains("allocBound"));
    assert!(st.text.contains("(R.f n_n) := by"));
}

#[test]
fn a_function_makes_room_only_where_it_stores_the_new_buffer_and_no_more() {
    let makes = |body: &str| makes_room(&def("C.f", &[], "M Unit", body), "s");
    assert!(makes(BODY));
    assert!(!makes(&BODY.replace("    Mem.store s_v t12\n", "")));
    assert!(!makes(
        &BODY.replace("  pure ()", "  Mem.store len_1 t9\n  pure ()")
    ));
    assert!(!makes(&BODY.replace("ta_get_size t1", "ta_get_size t9")));
    assert!(!makes_room(&def("C.f", &[], "M Unit", BODY), "other"));
}

#[test]
fn a_size_is_a_size_t_the_port_takes_as_a_usize() {
    assert!(arg("U64", "unsigned long:u64", "Std.Usize").is_some());
    for (lean, ir, rust) in [
        ("I64", "unsigned long:u64", "Std.Usize"),
        ("U64", "unsigned long long:u64", "Std.Usize"),
        ("U64", "unsigned long:u64", "Std.U64"),
    ] {
        assert!(arg(lean, ir, rust).is_none(), "{lean} {ir} {rust}");
    }
}
