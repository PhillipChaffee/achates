//! Tests of the template for a `struct bstr` through a pointer.

use super::super::*;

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

fn proto(params: &[&str], ret: &str) -> Proto {
    Proto {
        params: params.iter().map(|p| (*p).to_owned()).collect(),
        ret: ret.to_owned(),
    }
}

fn state(c: &Def, p: &Proto, r: &Def) -> Result<Statement, String> {
    statement("t", c, p, r, None, false, &StructArgs::new())
}

/// `bstr_splitchar(struct bstr str, struct bstr *rest, char c)`: the C
/// side writes `rest`, the port returns it with the result.
fn splitchar(body: &str) -> (Def, Proto, Def) {
    (
        def(
            "C.split",
            &[
                ("fuel", "Nat"),
                ("str", "Agg"),
                ("rest", "Ptr"),
                ("c", "I8"),
            ],
            "M Agg",
            body,
        ),
        proto(
            &["struct bstr", "ptr<struct bstr>", "const char:i8"],
            "struct bstr",
        ),
        def(
            "R.split",
            &[("str", "Slice Std.U8"), ("c", "Std.U8")],
            "Result ((Slice Std.U8) × (Slice Std.U8))",
            "",
        ),
    )
}

const SPLIT_BODY: &str = "\
    if (rest_v != Ptr.null) then
      let t8 : Agg ← C.cut fuel t6 t7
      Mem.storeAgg rest_v t8 8
    return t11";

#[test]
fn a_bstr_read_and_written_through_a_pointer() {
    let c = def(
        "C.eat",
        &[("fuel", "Nat"), ("s", "Ptr"), ("v_prefix", "Agg")],
        "M Bool",
        "",
    );
    let p = proto(&["ptr<struct bstr>", "struct bstr"], "_Bool:u8");
    let r = def(
        "R.eat",
        &[("s", "Slice Std.U8"), ("prefix", "Slice Std.U8")],
        "Result (Bool × (Slice Std.U8))",
        "",
    );
    let st = state(&c, &p, &r).unwrap();
    assert!(
        st.text.contains(
            "(s : Achates.Ptr) (s_s : Aeneas.Std.Slice Aeneas.Std.U8) (h_s : Equiv.BstrIn m s s_s)"
        ),
        "{}",
        st.text
    );
    assert!(
        st.text
            .contains("(h_s_v_prefix : Equiv.OtherView s v_prefix)")
    );
    assert!(
        st.text
            .contains("Equiv.UnchangedIn m m' [(s, 16)] ∧ y.1 = r ∧ Equiv.BstrIn m' s y.2"),
        "{}",
        st.text
    );
    assert!(st.text.contains("(R.eat s_s s_v_prefix)"), "{}", st.text);
    assert_eq!(
        st.shape,
        "bstr and bstr pointer arguments, scalar result, bstr given back"
    );
    assert!(st.bstr_slots());
    assert_eq!(
        st.passed,
        [
            ("s".to_owned(), Passed::BstrRef),
            ("v_prefix".to_owned(), Passed::Bstr)
        ]
    );
}

#[test]
fn a_bstr_the_c_side_only_writes() {
    let (c, p, r) = splitchar(SPLIT_BODY);
    let st = state(&c, &p, &r).unwrap();
    assert!(
        st.text
            .contains("(rest : Achates.Ptr) (h_rest : Equiv.BstrSlot m rest)"),
        "{}",
        st.text
    );
    assert!(st.text.contains("(h_rest_str : Equiv.OtherView rest str)"));
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(rest, 16)] ∧ Equiv.IsBstr m' r y.1 ∧ Equiv.BstrIn m' rest y.2"
        ),
        "{}",
        st.text
    );
    // The port takes nothing for `rest`.
    assert!(st.text.contains("(R.split s_str "), "{}", st.text);
    assert_eq!(
        st.passed,
        [
            ("str".to_owned(), Passed::Bstr),
            ("rest".to_owned(), Passed::BstrOut),
            ("c".to_owned(), Passed::Scalar)
        ]
    );
}

#[test]
fn an_output_written_only_on_some_paths_has_no_template() {
    // `bstr_decode_utf8`: the store is under a test of the result too.
    let guarded = "\
    if ((decide (res_1 ≥ (0 : I32))) && (rest_v != Ptr.null)) then
      Mem.storeAgg rest_v t2 8
    return res_1";
    let (c, p, r) = splitchar(guarded);
    let e = state(&c, &p, &r).unwrap_err();
    assert_eq!(
        e,
        "output through a pointer: the C side writes `rest` (`ptr<struct bstr>`) only on some paths"
    );
    // `bstr_split_utf8`: a path returns before the store.
    let early = "\
    if (str_len == 0) then
      return t5
    Mem.storeAgg rest_v t2 8
    return t9";
    let (c, p, r) = splitchar(early);
    assert!(state(&c, &p, &r).is_err());
}

#[test]
fn what_the_bstr_pointer_template_does_not_take() {
    let (c, p, _) = splitchar(SPLIT_BODY);
    // The port does not give the output back: the write would be lost.
    let dropped = def(
        "R.split",
        &[("str", "Slice Std.U8"), ("c", "Std.U8")],
        "Result (Slice Std.U8)",
        "",
    );
    assert!(state(&c, &p, &dropped).is_err());
    // The C side has two parameters more than the port, but one output.
    let fewer = def(
        "R.split",
        &[("str", "Slice Std.U8")],
        "Result (Slice Std.U8)",
        "",
    );
    assert!(state(&c, &p, &fewer).is_err());
}

#[test]
fn two_bstrs_through_pointers_are_apart() {
    let body = "\
    Mem.storeAgg a_v t1 8
    Mem.storeAgg b_v t2 8
    return t3";
    let c = def(
        "C.two",
        &[("fuel", "Nat"), ("a", "Ptr"), ("b", "Ptr"), ("str", "Ptr")],
        "M Unit",
        body,
    );
    let p = proto(
        &["ptr<struct bstr>", "ptr<struct bstr>", "ptr<const char:i8>"],
        "void",
    );
    let r = def(
        "R.two",
        &[("str", "Slice Std.U8")],
        "Result ((Slice Std.U8) × (Slice Std.U8))",
        "",
    );
    let st = state(&c, &p, &r).unwrap();
    assert!(st.text.contains("Equiv.ApartAt a 16 b 16"), "{}", st.text);
    assert!(st.text.contains("Equiv.OtherBlock a str"), "{}", st.text);
    assert!(
        st.text
            .contains("Equiv.UnchangedIn m m' [(a, 16), (b, 16)]"),
        "{}",
        st.text
    );
}
