#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Proto, Statement, StructArgs, statement};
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

/// `bstr guess(bstr name, int *lang_start, enum track_flags *flags)`,
/// whose body is `body`, against a port that returns `r_ret`.
fn state(body: &str, r_ret: &str) -> Result<Statement, String> {
    state_with(body, r_ret, None)
}

/// The same where the C side reads the static objects that `statics` builds.
fn state_with(body: &str, r_ret: &str, statics: Option<&str>) -> Result<Statement, String> {
    let c = def(
        "C.guess",
        &[
            ("fuel", "Nat"),
            ("name", "Agg"),
            ("lang_start", "Ptr"),
            ("flags", "Ptr"),
        ],
        "M Agg",
        body,
    );
    let p = Proto {
        params: vec![
            "struct bstr".into(),
            "ptr<int:i32>".into(),
            "ptr<enum track_flags>".into(),
        ],
        ret: "struct bstr".into(),
    };
    let r = def("R.guess", &[("name", "Slice Std.U8")], r_ret, "");
    statement("t", &c, &p, &r, statics, false, &StructArgs::new())
}

const BODY: &str = "\
    let mut lang_start_v : Ptr := lang_start
    let mut flags_v : Ptr := flags
    let t1 : Agg ← Mem.loadAgg name_p 16 8
    if (lang_start_v != Ptr.null) then
      let t4 : I32 := (SInt.ofInt 32 (-1))
      Mem.store lang_start_v t4
    if (flags_v != Ptr.null) then
      let t5 : U32 := (SInt.toU 32 (0 : I32))
      Mem.store flags_v t5
    if t7 then
      return t1
    return t1";

const RET: &str = "Result ((Slice Std.U8) × Std.I32 × Std.U32)";

#[test]
fn integers_the_c_side_writes_come_back_from_the_port() {
    let st = state(BODY, RET).unwrap();
    let has = |s: &str| assert!(st.text.contains(s), "{}", st.text);
    has("(lang_start : Achates.Ptr) (h_lang_start : Equiv.IntSlot m lang_start 4)");
    has("(h_lang_start_name : Equiv.OtherView lang_start name)");
    has("(h_lang_start_flags : Equiv.ApartAt lang_start 4 flags 4)");
    has("Equiv.UnchangedIn m m' [(lang_start, 4), (flags, 4)]");
    has("Equiv.IntOutIs m' lang_start Achates.I32 ⟨y.2.1.bv⟩");
    has("Equiv.IntOutIs m' flags Achates.U32 ⟨y.2.2.bv⟩");
    has("(fun fuel => C.guess fuel name lang_start flags) m");
    has("(R.guess s_name)");
}

#[test]
fn such_a_pointer_is_no_static_object_where_the_c_side_reads_them() {
    assert!(!state(BODY, RET).unwrap().text.contains("NotStatic"));
    let st = state_with(BODY, RET, Some("S.init")).unwrap();
    for n in ["lang_start", "flags"] {
        let binder = format!("(h_{n}_heap : Equiv.NotStatic S.init {n})");
        assert!(st.text.contains(&binder), "{}", st.text);
    }
}

#[test]
fn an_integer_written_after_a_return_has_no_template() {
    // The C side returns before it writes `flags`.
    let body = BODY.replace(
        "    if (flags_v != Ptr.null) then\n",
        "    if t2 then\n      return t1\n    if (flags_v != Ptr.null) then\n",
    );
    let why = state(&body, RET).unwrap_err();
    assert_eq!(why, "parameter lists differ: C has 3, Rust has 1");
    // It reads `lang_start` before it writes it.
    let body = BODY.replace(
        "    if (lang_start_v != Ptr.null) then\n",
        "    let t3 : I32 ← Mem.load I32 lang_start_v\n    if (lang_start_v != Ptr.null) then\n",
    );
    let why = state(&body, RET).unwrap_err();
    assert_eq!(why, "parameter lists differ: C has 3, Rust has 1");
}

#[test]
fn an_integer_the_port_does_not_return_is_named() {
    let why = state(BODY, "Result ((Slice Std.U8) × Std.I32)").unwrap_err();
    assert_eq!(
        why,
        "output through a pointer: the port does not return what the C side writes to `flags` \
         (`ptr<enum track_flags>`)"
    );
}

#[test]
fn a_bstr_walked_backwards_from_an_int_is_short() {
    let walk = BODY.replace(
        "    if t7 then\n",
        "    let t11 : Ptr ← Ptr.add name_p 1 8\n    let t12 : U64 ← Mem.load U64 t11\n    \
         let mut i_2 : I32 := (UInt.toS 32 (t12 - (SInt.toU 64 (1 : I32))))\n    \
         let t14 : Ptr ← Ptr.add t13 1 (SInt.toInt i_2)\n    if t7 then\n",
    );
    let short = "(h_name_short : s_name.length < 2 ^ 31)";
    assert!(state(&walk, RET).unwrap().text.contains(short));
    assert!(!state(BODY, RET).unwrap().text.contains(short));
}
