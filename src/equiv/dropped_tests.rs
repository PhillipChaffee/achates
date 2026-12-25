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
