//! Tests of the talloc buffer template.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Passed, Proto, StructArgs, statement};
use crate::equiv::lean::Def;

fn def(name: &str, params: &[(&str, &str)], ret: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: String::new(),
        axiom: false,
        text: String::new(),
    }
}

#[test]
fn a_bstr_appended_to_under_a_parent() {
    let c = def(
        "C.bstr_xappend",
        &[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("s", "Ptr"),
            ("append", "Agg"),
        ],
        "M Unit",
    );
    let r = def(
        "R.bstr_xappend",
        &[("s", "alloc.vec.Vec Std.U8"), ("append", "Slice Std.U8")],
        "Result (alloc.vec.Vec Std.U8)",
    );
    let p = Proto {
        params: vec![
            "ptr<void>".into(),
            "ptr<struct bstr>".into(),
            "struct bstr".into(),
        ],
        ret: "void".into(),
    };
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.alloc());
    assert!(st.ta_buffer());
    assert!(st.text.contains(
        "(s : Achates.Ptr) (q_s : Achates.Ptr) (v_s : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) \
         (h_s : Equiv.TaBstr m s q_s v_s.val)"
    ));
    assert!(
        st.text
            .contains("(h_s_append : Equiv.TaApart s q_s append)")
    );
    assert!(st.text.contains(
        "(h_s_fits : Equiv.TaFits m q_s v_s.val.length) (h_s_short : Equiv.TaRoom v_s.val)"
    ));
    assert!(
        st.text
            .contains("(h_append_small : s_append.length < Equiv.allocBound)")
    );
    // The result gives a next call its hypotheses: the bound, and a
    // buffer the caller's frame of two calls can follow.
    assert!(st.text.contains(
        "(fun r m' y => Equiv.TaGrown m m' s q_s ∧ ∃ q', Equiv.TaBstr m' s q' y.val ∧ \
         Equiv.TaFits m' q' y.val.length ∧ Equiv.TaFresh m q_s q')"
    ));
    assert!(
        st.text.contains(
            "(h_s_room : ∃ y, (R.bstr_xappend v_s s_append) = .ok y ∧ Equiv.TaRoom y.val)"
        )
    );
    assert!(st.text.contains("(R.bstr_xappend v_s s_append) := by"));
    assert_eq!(
        st.shape,
        "bstr and talloc buffer and talloc parent arguments, no result, talloc buffer given back"
    );
    assert_eq!(
        st.passed,
        [
            ("talloc_ctx".to_owned(), Passed::Parent),
            ("s".to_owned(), Passed::TaBstr),
            ("append".to_owned(), Passed::Bstr),
        ]
    );
}

#[test]
fn a_bstr_appended_to_without_a_parent() {
    // Without a parent, and with a C string: the buffer still bounds.
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("b", "Ptr"), ("str", "Ptr")],
        "M Unit",
    );
    let r = def(
        "R.f",
        &[("b", "alloc.vec.Vec Std.U8"), ("str", "Slice Std.U8")],
        "Result (alloc.vec.Vec Std.U8)",
    );
    let p = Proto {
        params: vec!["ptr<struct bstr>".into(), "ptr<unsigned char:u8>".into()],
        ret: "void".into(),
    };
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.alloc());
    assert!(st.text.contains("(h_b_str : Equiv.TaApartPtr b q_b str)"));
    assert!(
        st.text
            .contains("(h_b_fits : Equiv.TaFits m q_b v_b.val.length)")
    );
    assert!(st.text.contains("Equiv.TaGrown m m' b q_b ∧"));
    // Where the C side reads the static objects, the `struct bstr` is
    // not one of them.
    assert!(!st.text.contains("NotStatic"));
    let st = statement("t", &c, &p, &r, Some("S.init"), false, &StructArgs::new()).unwrap();
    assert!(
        st.text
            .contains("(h_b_heap : Equiv.NotStatic S.init b) :\n")
    );
}

#[test]
fn a_bstr_appended_to_after_a_result() {
    // With a result before it, the vector is the second part.
    let c = def("C.g", &[("fuel", "Nat"), ("b", "Ptr")], "M I32");
    let r = def(
        "R.g",
        &[("b", "alloc.vec.Vec Std.U8")],
        "Result (Std.I32 × (alloc.vec.Vec Std.U8))",
    );
    let p = Proto {
        params: vec!["ptr<struct bstr>".into()],
        ret: "int:i32".into(),
    };
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text
            .contains("(h_b_room : ∃ y, (R.g v_b) = .ok y ∧ Equiv.TaRoom y.2.val)")
    );
    assert!(st.text.contains(
        "∃ q', Equiv.TaBstr m' b q' y.2.val ∧ Equiv.TaFits m' q' y.2.val.length ∧ \
         Equiv.TaFresh m q_b q'"
    ));
}

#[test]
fn what_the_talloc_buffer_template_does_not_take() {
    let p = Proto {
        params: vec!["ptr<struct bstr>".into(), "ptr<struct bstr>".into()],
        ret: "void".into(),
    };
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("a", "Ptr"), ("b", "Ptr")],
        "M Unit",
    );
    // Two buffers.
    let r = def(
        "R.f",
        &[("a", "alloc.vec.Vec Std.U8"), ("b", "alloc.vec.Vec Std.U8")],
        "Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))",
    );
    let e = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("two talloc buffers"), "{e}");
    // A buffer the port does not give back.
    let c1 = def("C.g", &[("fuel", "Nat"), ("a", "Ptr")], "M Unit");
    let p1 = Proto {
        params: vec!["ptr<struct bstr>".into()],
        ret: "void".into(),
    };
    let r1 = def("R.g", &[("a", "alloc.vec.Vec Std.U8")], "Result Unit");
    let e = statement("t", &c1, &p1, &r1, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.contains("does not give `a`"), "{e}");
    // A buffer and a `bstr` through a pointer, both given back.
    let p2 = Proto {
        params: vec!["ptr<struct bstr>".into(), "ptr<struct bstr>".into()],
        ret: "void".into(),
    };
    let r2 = def(
        "R.h",
        &[("a", "alloc.vec.Vec Std.U8"), ("b", "Slice Std.U8")],
        "Result ((alloc.vec.Vec Std.U8) × (Slice Std.U8))",
    );
    let e = statement("t", &c, &p2, &r2, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("a talloc buffer and another output"), "{e}");
    // Next to a buffer of bytes, no apartness yet.
    let p3 = Proto {
        params: vec![
            "ptr<struct bstr>".into(),
            "ptr<void>".into(),
            "unsigned long:u64".into(),
        ],
        ret: "void".into(),
    };
    let c3 = def(
        "C.k",
        &[("fuel", "Nat"), ("a", "Ptr"), ("buf", "Ptr"), ("n", "U64")],
        "M Unit",
    );
    let r3 = def(
        "R.k",
        &[
            ("a", "alloc.vec.Vec Std.U8"),
            ("buf", "Slice Std.U8"),
            ("n", "Std.U64"),
        ],
        "Result (alloc.vec.Vec Std.U8)",
    );
    let e = statement("t", &c3, &p3, &r3, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("no apartness yet for `a`"), "{e}");
}
