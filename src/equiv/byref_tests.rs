//! Tests of the template for an integer through a pointer.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::*;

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

fn proto(params: &[&str], ret: &str) -> Proto {
    Proto {
        params: params.iter().map(|p| (*p).to_owned()).collect(),
        ret: ret.to_owned(),
    }
}

fn state(c: &Def, p: &Proto, r: &Def) -> Result<Statement, String> {
    statement("t", c, p, r, None, false, &StructArgs::new())
}

#[test]
fn an_integer_through_a_pointer_given_back() {
    let c = def("C.f", &[("fuel", "Nat"), ("x", "Ptr")], "M U64");
    // `uint64_t *const x`: the pointer is `const`, what it points to is not.
    let p = proto(&["const ptr<unsigned long:u64>"], "unsigned long:u64");
    let r = def("R.f", &[("x", "Std.U64")], "Result (Std.U64 × Std.U64)");
    let st = state(&c, &p, &r).unwrap();
    assert!(st.text.contains(
        "(x : Achates.Ptr) (v_x : Aeneas.Std.U64) (h_x : Equiv.FieldIs m x 0 Achates.U64 ⟨v_x.bv⟩)"
    ));
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(x, 8)] ∧ y.1 = (Equiv.u64 r) ∧ Equiv.FieldIs m' x 0 Achates.U64 ⟨y.2.bv⟩"
        ),
        "{}",
        st.text
    );
    assert!(st.text.contains("(R.f v_x)"));
    assert_eq!(
        st.shape,
        "scalar pointer arguments, scalar result, integer given back"
    );
    assert!(st.struct_tier());
    assert_eq!(st.passed, [("x".to_owned(), Passed::Struct)]);
}

#[test]
fn an_integer_given_back_is_apart_from_the_other_pointers() {
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("buf", "Ptr"), ("n", "U64"), ("x", "Ptr")],
        "M Unit",
    );
    let p = proto(
        &["ptr<const char:i8>", "unsigned long:u64", "ptr<int:i32>"],
        "void",
    );
    let r = def(
        "R.f",
        &[("buf", "Slice Std.U8"), ("n", "Std.U64"), ("x", "Std.I32")],
        "Result Std.I32",
    );
    let st = state(&c, &p, &r).unwrap();
    assert!(
        st.text
            .contains("(h_x_buf : Equiv.ApartAt x 4 buf (s_buf.length + 1))"),
        "{}",
        st.text
    );
    assert!(
        st.text
            .contains("Equiv.UnchangedIn m m' [(x, 4)] ∧ Equiv.FieldIs m' x 0 Achates.I32 ⟨y.bv⟩"),
        "{}",
        st.text
    );
}

#[test]
fn what_the_integer_template_does_not_take() {
    let c = def("C.f", &[("fuel", "Nat"), ("x", "Ptr")], "M U64");
    let r = def("R.f", &[("x", "Std.U64")], "Result (Std.U64 × Std.U64)");
    // The integer's width must be the port's.
    let narrow = proto(&["ptr<unsigned int:u32>"], "unsigned long:u64");
    assert!(state(&c, &narrow, &r).is_err());
    // A pointer to a `const` integer is read only: no template.
    let read_only = proto(&["ptr<const unsigned long:u64>"], "unsigned long:u64");
    assert!(state(&c, &read_only, &r).is_err());
    // Not given back: the C side's write would be lost.
    let p = proto(&["ptr<unsigned long:u64>"], "unsigned long:u64");
    let dropped = def("R.f", &[("x", "Std.U64")], "Result Std.U64");
    let e = state(&c, &p, &dropped).unwrap_err();
    assert_eq!(
        e,
        "output through a pointer: the port does not give `x` (`ptr<unsigned long:u64>`) back"
    );
    // A pointer to a float has no integer template.
    let float = proto(&["ptr<float:f32>"], "unsigned long:u64");
    assert!(state(&c, &float, &r).is_err());
}

#[test]
fn every_integer_width_through_a_pointer() {
    for (ir, ty, bytes) in [
        ("unsigned char:u8", "U8", 1),
        ("signed char:i8", "I8", 1),
        ("unsigned short:u16", "U16", 2),
        ("short:i16", "I16", 2),
        ("unsigned int:u32", "U32", 4),
        ("int:i32", "I32", 4),
        ("long:i64", "I64", 8),
    ] {
        let c = def("C.f", &[("fuel", "Nat"), ("x", "Ptr")], "M Unit");
        let p = proto(&[&format!("ptr<{ir}>")], "void");
        let r = def(
            "R.f",
            &[("x", &format!("Std.{ty}"))],
            &format!("Result Std.{ty}"),
        );
        let st = state(&c, &p, &r).unwrap();
        let after = format!(
            "Equiv.UnchangedIn m m' [(x, {bytes})] ∧ Equiv.FieldIs m' x 0 Achates.{ty} ⟨y.bv⟩"
        );
        assert!(st.text.contains(&after), "{after}\n{}", st.text);
    }
}
