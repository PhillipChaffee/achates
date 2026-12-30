//! Tests of the template for a `struct bstr` through a pointer.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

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

/// `bstr_decode_utf8(struct bstr s, struct bstr *out_next)`: the C side
/// writes `out_next` only where its result is not negative.
const DECODE_BODY: &str = "\
    let t1 : I32 ← C.partial fuel s_p
    let mut res_1 : I32 := t1
    if ((decide (res_1 ≥ (0 : I32))) && (out_next_v != Ptr.null)) then
      let t2 : Agg ← Mem.loadAgg s_p 16 8
      Mem.storeAgg out_next_v t2 8
    return res_1";

fn decode(body: &str) -> (Def, Proto, Def) {
    (
        def(
            "C.decode",
            &[("fuel", "Nat"), ("s", "Agg"), ("out_next", "Ptr")],
            "M I32",
            body,
        ),
        proto(&["struct bstr", "ptr<struct bstr>"], "int:i32"),
        def(
            "R.decode",
            &[("s", "Slice Std.U8")],
            "Result (Std.I32 × (Slice Std.U8))",
            "",
        ),
    )
}

#[test]
fn an_output_written_where_the_result_is_not_negative() {
    let (c, p, r) = decode(DECODE_BODY);
    let st = state(&c, &p, &r).unwrap();
    // Written where the result is not negative; otherwise the memory is
    // as it was, and the port gives back the slice it took.
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(out_next, 16)] ∧ y.1 = (Equiv.i32 r) ∧ \
             (0 ≤ Achates.SInt.toInt r → Equiv.BstrIn m' out_next y.2) ∧ \
             (Achates.SInt.toInt r < 0 → Equiv.Unchanged m m' ∧ y.2 = s_s)"
        ),
        "{}",
        st.text
    );
    assert!(st.text.contains("(R.decode s_s)"), "{}", st.text);
    // A store on every path as well: written on every path.
    let both = DECODE_BODY.replace(
        "    return res_1",
        "    Mem.storeAgg out_next_v t2 8\n    return res_1",
    );
    let (c, p, r) = decode(&both);
    let st = state(&c, &p, &r).unwrap();
    assert!(
        st.text
            .contains("y.1 = (Equiv.i32 r) ∧ Equiv.BstrIn m' out_next y.2"),
        "{}",
        st.text
    );
    // A `return` of something else: not only where the result says so.
    let other = DECODE_BODY.replace("    return res_1", "    return t1");
    let (c, p, r) = decode(&other);
    assert!(state(&c, &p, &r).is_err());
}

#[test]
fn an_output_written_only_on_some_paths_has_no_template() {
    // As `bstr_decode_utf8`, with a `bstr` result: the port's rest where
    // the C side writes nothing has nothing to be.
    let guarded = "\
    if ((decide (res_1 ≥ (0 : I32))) && (rest_v != Ptr.null)) then
      Mem.storeAgg rest_v t2 8
    return res_1";
    let (c, p, r) = splitchar(guarded);
    let e = state(&c, &p, &r).unwrap_err();
    assert_eq!(
        e,
        "output through a pointer: `rest` is written where the result is not negative, and the \
         function does not take one `bstr` and return an `int`"
    );
    // Under a test of something else.
    let other = guarded
        .replace("res_1 ≥", "t9 ≥")
        .replace("return res_1", "return t9 + 1");
    let (c, p, r) = splitchar(&other);
    assert_eq!(
        state(&c, &p, &r).unwrap_err(),
        "output through a pointer: the C side writes `rest` (`ptr<struct bstr>`) only on some \
         paths, under a test of more than its result's sign"
    );
    // `bstr_split_utf8`: a path returns before the store.
    let early = "\
    if (str_len == 0) then
      return t5
    Mem.storeAgg rest_v t2 8
    return t9";
    let (c, p, r) = splitchar(early);
    assert_eq!(
        state(&c, &p, &r).unwrap_err(),
        "output through a pointer: the C side writes `rest` (`ptr<struct bstr>`) only on some \
         paths, and returns before the store on others"
    );
}

/// `bstr_split_utf8(struct bstr str, struct bstr *out_next)`: `(bstr){0}`
/// and no write where the bytes decode to no code point, else the first
/// code point's bytes, with the rest written.
const SPLIT_UTF8_BODY: &str = "\
    let t2 : I32 ← C.decode fuel t1 rest_1
    if (decide (code_2 < (0 : I32))) then
      Mem.store cl3 Ptr.null
      let t5 : Agg ← Mem.loadAgg cl3 16 8
      return t5
    if (out_next_v != Ptr.null) then
      let t6 : Agg ← Mem.loadAgg rest_1 16 8
      Mem.storeAgg out_next_v t6 8
    let t12 : Agg ← C.splice fuel t7 (0 : I32) t11
    return t12";

fn split_utf8(body: &str) -> (Def, Proto, Def) {
    let (c, _, r) = splitchar(body);
    let c = Def {
        params: vec![
            ("fuel".to_owned(), "Nat".to_owned()),
            ("str".to_owned(), "Agg".to_owned()),
            ("out_next".to_owned(), "Ptr".to_owned()),
        ],
        ..c
    };
    let r = Def {
        params: vec![("s".to_owned(), "Slice Std.U8".to_owned())],
        ..r
    };
    let p = proto(&["struct bstr", "ptr<struct bstr>"], "struct bstr");
    (c, p, r)
}

#[test]
fn an_output_written_where_the_result_is_a_view() {
    let (c, p, r) = split_utf8(SPLIT_UTF8_BODY);
    let st = state(&c, &p, &r).unwrap();
    assert!(
        st.text.contains(
            "(fun r m' y => Equiv.UnchangedIn m m' [(out_next, 16)] ∧ \
             Equiv.SplitOrNull m m' out_next r y.1 y.2 s_str)"
        ),
        "{}",
        st.text
    );
    assert!(
        st.shape
            .ends_with("bstr view or `(bstr){0}` result, bstr given back")
    );
    // `(bstr){0}` after the store too, or a view before it: the result
    // does not say in which calls the output is written.
    for body in [
        SPLIT_UTF8_BODY.replace("    return t12", "    return t5"),
        SPLIT_UTF8_BODY.replace("      return t5", "      return t1"),
    ] {
        let (c, p, r) = split_utf8(&body);
        let why = state(&c, &p, &r).unwrap_err();
        assert!(why.contains("returns before the store on others"), "{why}");
    }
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
