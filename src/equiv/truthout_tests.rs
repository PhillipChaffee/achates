//! Tests of the template for a truth value and a value written through a
//! pointer.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Passed, Proto, StructArgs, statement};
use super::uses;
use crate::equiv::lean::Def;
use crate::equiv::shape::truthout::OrView;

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

/// The C side of `bstr_decode_hex`, with the body `body`.
fn decode_hex(body: &str) -> Def {
    def(
        "C.bstr_decode_hex",
        &[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("hex", "Agg"),
            ("out", "Ptr"),
        ],
        "M Bool",
        body,
    )
}

fn decode_hex_proto() -> Proto {
    Proto {
        params: vec![
            "ptr<void>".into(),
            "struct bstr".into(),
            "ptr<struct bstr>".into(),
        ],
        ret: "_Bool:u8".into(),
    }
}

fn decode_hex_port() -> Def {
    def(
        "R.bstr_decode_hex",
        &[("hex", "Slice Std.U8")],
        "Result (Option (alloc.vec.Vec Std.U8))",
        "",
    )
}

/// A body that returns false early and true right after it writes `out`.
const ON_TRUE: &str = "    if (!(out_v != Ptr.null)) then
      return ((0 : I32) != 0)
    let t29 : Agg ← Mem.loadAgg cl27 16 8
    Mem.storeAgg out_v t29 8
    return ((1 : I32) != 0)
";

#[test]
fn an_output_written_where_true_against_an_option() {
    let st = statement(
        "t",
        &decode_hex(ON_TRUE),
        &decode_hex_proto(),
        &decode_hex_port(),
        None,
        false,
        &StructArgs::new(),
    )
    .unwrap();
    // Where the port returns `None`, the C side wrote nothing but what it
    // allocated; where `Some`, the 16 bytes at `out` too, which hold a view
    // of the vector.
    assert!(st.text.contains(
        "(fun r m' y => Equiv.OrNull (fun r => r = false ∧ Equiv.Grown m m' talloc_ctx) \
         (fun r v => r = true ∧ Equiv.GrownIn m m' talloc_ctx [(out, 16)] ∧ \
         Equiv.BstrIn m' out v.slice ∧ Equiv.StartNew m m' out) r y)"
    ));
    assert!(st.text.contains("(h_out : Equiv.BstrSlot m out)"));
    assert!(st.text.contains("(h_out_hex : Equiv.OtherView out hex)"));
    assert!(
        st.text
            .contains("(h_hex_small : s_hex.length < Equiv.allocBound)")
    );
    assert!(st.text.contains("(R.bstr_decode_hex s_hex) := by"));
    assert!(uses(&st.text));
    assert_eq!(
        st.shape,
        "bstr and bstr output and talloc parent arguments, truth value result, bstr written \
         where true"
    );
    assert!(st.back.is_empty());
    assert_eq!(
        st.passed,
        [
            ("talloc_ctx".to_owned(), Passed::Parent),
            ("hex".to_owned(), Passed::Bstr),
            ("out".to_owned(), Passed::BstrOut),
        ]
    );
}

#[test]
fn an_output_written_elsewhere_has_no_template() {
    // A store with no `return true` after it, and a `return true` with no
    // store before it: the port's `None` would not say what C left there.
    for body in [
        "    Mem.storeAgg out_v t29 8\n    return ((0 : I32) != 0)\n",
        "    Mem.storeAgg out_v t29 8\n    return ((1 : I32) != 0)\n    return ((1 : I32) != 0)\n",
        "    return ((1 : I32) != 0)\n",
    ] {
        let why = statement(
            "t",
            &decode_hex(body),
            &decode_hex_proto(),
            &decode_hex_port(),
            None,
            false,
            &StructArgs::new(),
        )
        .unwrap_err();
        assert!(
            why.starts_with("output through a pointer: the C side writes `out` other than"),
            "{why}"
        );
    }
}

/// A function of a talloc buffer `dst` and a `struct bstr` through a
/// pointer `other`, returning a truth value, against a port that returns
/// `first` and the vector.
fn buffer_and_bstr(name: &str, first: &str) -> (Def, Proto, Def) {
    let c = def(
        &format!("C.{name}"),
        &[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("dst", "Ptr"),
            ("other", "Ptr"),
        ],
        "M Bool",
        "",
    );
    let p = Proto {
        params: vec![
            "ptr<void>".into(),
            "ptr<struct bstr>".into(),
            "ptr<struct bstr>".into(),
        ],
        ret: "_Bool:u8".into(),
    };
    let r = def(
        &format!("R.{name}"),
        &[("dst", "alloc.vec.Vec Std.U8"), ("other", "Slice Std.U8")],
        &format!("Result (({first}) × (alloc.vec.Vec Std.U8))"),
        "",
    );
    (c, p, r)
}

#[test]
fn a_bstr_moved_against_a_pair_beside_a_talloc_buffer() {
    let (c, p, r) = buffer_and_bstr("mp_parse_escape", "Bool × (Slice Std.U8)");
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.text.contains(
        "(fun r m' y => Equiv.TaGrownIn m m' dst q_dst [(other, 16)] ∧ y.1.1 = r ∧ \
         Equiv.BstrIn m' other y.1.2 ∧ ∃ q', Equiv.TaBstr m' dst q' y.2.val ∧ \
         Equiv.TaFits m' q' y.2.val.length ∧ Equiv.TaFresh m q_dst q')"
    ));
    assert!(
        st.text
            .contains("(h_dst_other : Equiv.TaApartRef m dst q_dst other)")
    );
    assert!(st.text.contains(
        "(h_dst_room : ∃ y, (R.mp_parse_escape v_dst s_other) = .ok y ∧ Equiv.TaRoom y.2.val)"
    ));
    // Each pair of pointers once: from the buffer's side.
    assert!(!st.text.contains("h_other_dst"));
    assert!(!st.text.contains("FirstView"));
    // Where the C side reads the static objects, neither `struct bstr` is
    // one of them: it may write the second before it grows the first.
    assert!(!st.text.contains("NotStatic"));
    let st = statement("t", &c, &p, &r, Some("S.init"), false, &StructArgs::new()).unwrap();
    assert!(st.text.contains(
        "(h_dst_heap : Equiv.NotStatic S.init dst) (h_other_heap : Equiv.NotStatic S.init other)"
    ));
    assert_eq!(st.back, [1]);
    assert_eq!(
        st.shape,
        "bstr pointer and talloc buffer and talloc parent arguments, truth value result, bstr \
         given back, talloc buffer given back"
    );
}

#[test]
fn a_bstr_moved_where_true_against_an_option_beside_a_talloc_buffer() {
    let (c, p, r) = buffer_and_bstr("mp_append_escaped_string", "Option (Slice Std.U8)");
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    // The buffer grows on both paths; the `struct bstr` keeps its slice
    // where the C side returns false.
    assert!(st.text.contains(
        "(fun r m' y => Equiv.TaGrownIn m m' dst q_dst [(other, 16)] ∧ Equiv.OrNull \
         (fun r => r = false ∧ Equiv.BstrIn m' other s_other) (fun r v => r = true ∧ \
         Equiv.BstrIn m' other v) r y.1 ∧ ((∃ q', Equiv.TaBstr m' dst q' y.2.val"
    ));
    // Or the C side leaves the buffer's `struct bstr` a view of the string.
    let v = OrView::of(&st.text).unwrap();
    assert_eq!(
        v.held,
        "∃ q', Equiv.TaBstr m' dst q' y.2.val ∧ Equiv.TaFits m' q' y.2.val.length ∧ \
         Equiv.TaFresh m q_dst q'"
    );
    assert_eq!(v.buf, "dst");
    assert_eq!(v.view, "Equiv.FirstView m m' dst other y.2.slice");
    assert_eq!(
        v.copied(),
        "q_dst ≠ Achates.Ptr.null ∨ Equiv.EscapeFirst s_other.val"
    );
    assert!(OrView::of(&st.text.replace("FirstView", "Other")).is_none());
}

#[test]
fn a_bstr_moved_where_true_with_no_allocation() {
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("s", "Ptr"), ("a", "Agg")],
        "M Bool",
        "",
    );
    let p = Proto {
        params: vec!["ptr<struct bstr>".into(), "struct bstr".into()],
        ret: "_Bool:u8".into(),
    };
    let r = def(
        "R.f",
        &[("s", "Slice Std.U8"), ("a", "Slice Std.U8")],
        "Result (Option (Slice Std.U8))",
        "",
    );
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.text.contains(
        "(fun r m' y => Equiv.OrNull (fun r => r = false ∧ Equiv.Unchanged m m') \
         (fun r v => r = true ∧ Equiv.UnchangedIn m m' [(s, 16)] ∧ Equiv.BstrIn m' s v) r y)"
    ));
    assert!(st.text.contains("(h_s_a : Equiv.OtherView s a)"));
    assert!(!uses(&st.text));
}

#[test]
fn what_the_template_does_not_carry() {
    // A C result other than a truth value, and two `struct bstr`s through
    // pointers, one of which the port would carry.
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("s", "Ptr"), ("u", "Ptr")],
        "M Bool",
        "",
    );
    let p = Proto {
        params: vec!["ptr<struct bstr>".into(), "ptr<struct bstr>".into()],
        ret: "_Bool:u8".into(),
    };
    let r = def(
        "R.f",
        &[("s", "Slice Std.U8"), ("u", "Slice Std.U8")],
        "Result ((Option (Slice Std.U8)) × (Slice Std.U8))",
        "",
    );
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.starts_with("result `_Bool:u8`"), "{why}");
    let c = def("C.g", &[("fuel", "Nat"), ("s", "Ptr")], "M I32", "");
    let p = Proto {
        params: vec!["ptr<struct bstr>".into()],
        ret: "int:i32".into(),
    };
    let r = def(
        "R.g",
        &[("s", "Slice Std.U8")],
        "Result (Option (Slice Std.U8))",
        "",
    );
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.starts_with("result `int:i32`"), "{why}");
}
