#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Proto, Statement, StructArgs, statement};
use crate::equiv::lean::Def;

/// `mp_iconv_to_utf8(struct mp_log *log, bstr buf, int flags)`, whose body
/// is `body`.
fn state(body: &str) -> Result<Statement, String> {
    let d = |name: &str, params: &[(&str, &str)], ret: &str, body: &str| Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    };
    let c = d(
        "C.iconv",
        &[
            ("fuel", "Nat"),
            ("log", "Ptr"),
            ("buf", "Agg"),
            ("flags", "I32"),
        ],
        "M Agg",
        body,
    );
    let p = Proto {
        params: vec![
            "ptr<struct mp_log>".into(),
            "struct bstr".into(),
            "int:i32".into(),
        ],
        ret: "struct bstr".into(),
    };
    let r = d(
        "R.iconv",
        &[("buf", "Slice Std.U8"), ("flags", "Std.I32")],
        "Result (Option (alloc.vec.Vec Std.U8))",
        "",
    );
    statement("t", &c, &p, &r, None, false, &StructArgs::new())
}

const BODY: &str = "\
    let mut log_v : Ptr := log
    Mem.storeAgg buf_p buf 8
    let t1 : Agg ← Mem.loadAgg buf_p 16 8
    return t1";

#[test]
fn a_logger_the_c_side_never_reads_is_any_pointer() {
    let st = state(BODY).unwrap();
    assert!(st.text.contains("(log : Achates.Ptr) (buf : Achates.Agg)"));
    assert!(
        st.text
            .contains("(fun fuel => C.iconv fuel log buf flags) m")
    );
    assert!(st.text.contains("(R.iconv s_buf (Equiv.i32 flags))"));
    // What it allocates has no talloc parent.
    assert!(
        st.text
            .contains("Equiv.Grown m m' Achates.Ptr.null ∧ Equiv.OrNull (· = buf)"),
        "{}",
        st.text
    );
    assert!(
        st.text
            .contains("(h_buf_small : s_buf.length < Equiv.allocBound)")
    );
    assert!(st.alloc());
    assert!(st.shape.contains("unread logger"), "{}", st.shape);
}

#[test]
fn a_logger_the_c_side_logs_through_has_no_template() {
    let body = format!("{BODY}\n    Ext.mp_msg.call log_v (5 : I32) Statics.str_1 []");
    let why = state(&body).unwrap_err();
    assert!(why.starts_with("logger: "), "{why}");
}

/// `const char *guess(void *talloc_ctx, struct mp_log *log, bstr buf,
/// const char *user_cp)`, whose body is `body`, against a port that logs.
fn guess(body: &str) -> Result<Statement, String> {
    let pairs = |params: &[(&str, &str)]| {
        params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect()
    };
    let c = Def {
        name: "C.guess".to_owned(),
        params: pairs(&[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("log", "Ptr"),
            ("buf", "Agg"),
            ("user_cp", "Ptr"),
        ]),
        ret: "M Ptr".to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    };
    let p = Proto {
        params: vec![
            "ptr<void>".into(),
            "ptr<struct mp_log>".into(),
            "struct bstr".into(),
            "ptr<const char:i8>".into(),
        ],
        ret: "ptr<const char:i8>".into(),
    };
    let r = Def {
        name: "R.net.guess".to_owned(),
        params: pairs(&[
            ("hostHostInst", "host.Host H"),
            ("h", "H"),
            ("log", "msg.MpLog"),
            ("buf", "Slice Std.U8"),
            ("user_cp", "Slice Std.U8"),
        ]),
        ret: "Result ((Slice Std.U8) × H)".to_owned(),
        body: String::new(),
        axiom: false,
        text: String::new(),
    };
    statement("t", &c, &p, &r, None, false, &StructArgs::new())
}

const LOGS: &str = "\
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut log_v : Ptr := log
    let mut user_cp_v : Ptr := user_cp
    if ((SInt.toS 32 t2) == (43 : I32)) then
      Ext.mp_msg.call log_v (5 : I32) Statics.str_1 []
      return Statics.str_2
    return user_cp_v";

#[test]
fn a_logger_both_sides_take_is_any_pointer_and_any_logger() {
    let st = guess(LOGS).unwrap();
    assert!(
        st.text
            .contains("(talloc_ctx : Achates.Ptr) (log : Achates.Ptr) (v_log : R.msg.MpLog)"),
        "{}",
        st.text
    );
    assert!(st.text.contains("v_log s_buf s_user_cp"), "{}", st.text);
    // The string returned is the argument or a literal.
    assert!(
        st.text
            .contains("Equiv.Unchanged m m' ∧ Equiv.IsCStr m' r y.1"),
        "{}",
        st.text
    );
    for kind in ["unread talloc parent", "logger"] {
        assert!(st.shape.contains(kind), "{}", st.shape);
    }
}

#[test]
fn a_talloc_parent_that_is_read_is_not_dropped() {
    let body = format!("{LOGS}\n    let t9 : Ptr ← Talloc.ta_alloc_size talloc_ctx_v 8");
    let st = guess(&body).unwrap();
    let parent = "(h_talloc_ctx : Equiv.TallocParent m talloc_ctx)";
    assert!(st.text.contains(parent), "{}", st.text);
}
