//! Tests of the template for a `struct bstr` whose bytes the C side
//! writes.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Passed, Proto, StructArgs, statement};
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

/// A store of a byte through the `start` of the copy of `str`.
const STORES: &str = "  let str_p ← Mem.alloca 16 8\n  \
    let t3 : Ptr ← Mem.load Ptr str_p\n  \
    let t4 : Ptr ← Ptr.add t3 1 (SInt.toInt i_1)\n  \
    Mem.store t4 t9\n  pure ()\n";

fn proto(params: &[&str], ret: &str) -> Proto {
    Proto {
        params: params.iter().map(|p| (*p).to_owned()).collect(),
        ret: ret.to_owned(),
    }
}

#[test]
fn the_bytes_of_a_bstr_written_and_given_back() {
    let c = def(
        "C.lower",
        &[("fuel", "Nat"), ("str", "Agg")],
        "M Unit",
        STORES,
    );
    let r = def(
        "R.lower",
        &[("s", "Slice Std.U8")],
        "Result (Slice Std.U8)",
        "",
    );
    let p = proto(&["struct bstr"], "void");
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text.contains(
            "(h_str : Equiv.IsBstr m str s_str) (p_str : Achates.Ptr) \
             (h_str_ptr : Achates.Agg.get Achates.Ptr str 0 = .ok p_str)"
        ),
        "{}",
        st.text
    );
    // The frame names the bytes at `start`, and the same `struct bstr`
    // value holds the port's slice.
    assert!(st.text.contains(
        "(fun r m' y => Equiv.UnchangedIn m m' [(p_str, s_str.length)] ∧ Equiv.IsBstr m' str y)"
    ));
    assert!(st.text.contains("(R.lower s_str)"));
    assert_eq!(
        st.shape,
        "bstr arguments, no result, bstr's bytes given back"
    );
    assert_eq!(st.passed, [("str".to_owned(), Passed::BstrBytes)]);
    assert!(st.writes_bytes() && st.bstr_arg);
}

#[test]
fn bytes_written_and_not_given_back_are_refused() {
    let c = def("C.f", &[("fuel", "Nat"), ("str", "Agg")], "M I32", STORES);
    let r = def("R.f", &[("s", "Slice Std.U8")], "Result Std.I32", "");
    let p = proto(&["struct bstr"], "int:i32");
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(
        why.contains("the C side writes the bytes of `str`"),
        "{why}"
    );
    // A slice given back for bytes the C side does not write is no result
    // of this kind.
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("str", "Agg")],
        "M Unit",
        "  pure ()\n",
    );
    let r = def("R.f", &[("s", "Slice Std.U8")], "Result (Slice Std.U8)", "");
    let p = proto(&["struct bstr"], "void");
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("which no parameter gives back"), "{why}");
}

#[test]
fn bytes_written_next_to_another_pointer_need_apartness() {
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("str", "Agg"), ("other", "Ptr")],
        "M Unit",
        STORES,
    );
    let r = def(
        "R.f",
        &[("s", "Slice Std.U8"), ("other", "Slice Std.U8")],
        "Result (Slice Std.U8)",
        "",
    );
    let p = proto(&["struct bstr", "ptr<const char:i8>"], "void");
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("no apartness yet for `str`"), "{why}");
}
