use super::{Case, Passed, edited, of, with};

const CHARSET_C: &str = include_str!("../../../pilot/stream/Stream/Misc/Charset_conv_c.lean");

pub(super) const GUESS: Case = Case {
    c_text: CHARSET_C,
    c: "Stream.Misc.Charset_conv_c.mp_charset_guess",
    rust: "rmpv_stream.network.charset_guess",
    passed: &[
        ("talloc_ctx", Passed::Dropped),
        ("log", Passed::Dropped),
        ("buf", Passed::Bstr),
        ("user_cp", Passed::CStr),
        ("flags", Passed::Scalar),
    ],
    callees: &[
        (
            "ms_bom_guess",
            "(buf : Achates.Agg) (s_buf : T) (h_buf : Equiv.IsBstr m buf s_buf)",
            "Equiv.OptCStr m' r (y.map (·.val))",
        ),
        (
            "mp_charset_is_utf8",
            "(user_cp : Achates.Ptr) (s_user_cp : T) (h_user_cp : Equiv.IsCStr m user_cp s_user_cp)",
            "y = r",
        ),
    ],
    statics: &[],
    texts: &[
        "Stream.Statics.str_315",
        "Stream.Statics.str_326",
        "Stream.Statics.str_327",
        "Stream.Statics.str_328",
        "Stream.Statics.str_329",
        "Stream.Statics.str_330",
        "Stream.Statics.str_331",
        "Stream.Statics.str_332",
    ],
};

#[test]
fn the_cascade_template_takes_the_function_it_was_written_for() {
    let s = of(&GUESS);
    let (net, misc) = ("rmpv_stream.network", "rmpv_stream.rmpv_misc");
    let end = format!(
        "static_first h_ms_bom_guess_first of buf s_buf LOOKUP\n\
         sim_guess text h_buf buf s_buf name h_user_cp s_user_cp flags flags \
         {misc}.charset_conv.MP_ICONV_ALLOW_CUTOFF first h_ms_bom_guess_first \
         utf8 h_mp_charset_is_utf8 valid h_bstr_validate_utf8 port {net}.charset_guess \
         inner {misc}.charset_conv.guess_charset content {misc}.bstr.bstr0 \
         get {misc}.clib.cstr_at compare {misc}.clib.strcmp \
         names {misc}.charset_conv.ENC_UTF8 {misc}.charset_conv.ENC_UTF8_BROKEN \
         one {net}.verbose none {net}.verbose0 log contract_mp_msg \
         case contract_strcasecmp texts h_str_326 h_str_327 h_str_328 h_str_329 h_str_315 h_str_330 h_str_331 h_str_332"
    );
    assert!(s.ends_with(&end), "{s}");
    assert!(s.contains(
        "have h_str_332 (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m) : \
         Equiv.IsCStr m Stream.Statics.str_332 (Aeneas.Std.Array.make 2#usize [104#u8, 105#u8])\
         .to_slice := by\n  static_region h_statics\n"
    ));
    // The template says itself what the first callee does.
    assert!(!s.contains("have h_ms_bom_guess "), "{s}");
}

#[test]
fn a_cascade_with_another_test_is_no_template_s() {
    let cases = [
        ("if (t9 != (0 : I32)) then", "if (t9 == (0 : I32)) then"),
        ("Ext.strcasecmp.call", "Libc.strcmp"),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&GUESS, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
}

#[test]
fn a_port_that_logs_with_one_function_only_is_no_template_s() {
    let port = with(
        "network.verbose0 hostHostInst",
        "network.verbose hostHostInst",
    );
    assert_eq!(edited(&GUESS, str::to_owned, port), None);
}

/// The C file's own selection, whose port has a function of its own that
/// logs and which holds the check itself.
const OWN: Case = Case {
    c_text: include_str!("../../../pilot/misc/Misc/Misc/Charset_conv_c.lean"),
    c: "Misc.Misc.Charset_conv_c.mp_charset_guess",
    rust: "rmpv_misc.charset_conv.mp_charset_guess",
    passed: GUESS.passed,
    callees: &[
        GUESS.callees[0],
        ("bstr_validate_utf8", "(s : Achates.Agg)", "y = r"),
        GUESS.callees[1],
    ],
    statics: &[],
    texts: &[
        "Misc.Statics.str_29",
        "Misc.Statics.str_30",
        "Misc.Statics.str_31",
        "Misc.Statics.str_32",
        "Misc.Statics.str_33",
        "Misc.Statics.str_34",
        "Misc.Statics.str_35",
        "Misc.Statics.str_5",
    ],
};

#[test]
fn the_check_can_be_a_function_of_the_same_selection() {
    let s = of(&OWN);
    let own = "rmpv_misc.charset_conv";
    let end = format!(
        "utf8 h_mp_charset_is_utf8 valid h_bstr_validate_utf8 port {own}.mp_charset_guess \
         inner {own}.guess_charset content rmpv_misc.bstr.bstr0 \
         get rmpv_misc.clib.cstr_at compare rmpv_misc.clib.strcmp \
         names {own}.ENC_UTF8 {own}.ENC_UTF8_BROKEN one {own}.verbose none {own}.verbose0 "
    );
    assert!(s.contains(&end), "{s}");
    assert_eq!(s.matches("have h_bstr_validate_utf8 ").count(), 1, "{s}");
    // By the C body's first use of each, not by name.
    let texts = " texts h_str_29 h_str_30 h_str_31 h_str_32 h_str_5 h_str_33 h_str_34 h_str_35";
    assert!(s.ends_with(texts), "{s}");
    let from = "Bstr_c.bstr_validate_utf8 fuel t7";
    let checked = edited(&OWN, with(from, "Ext.other.call t7"), str::to_owned);
    assert_eq!(checked, None);
}
