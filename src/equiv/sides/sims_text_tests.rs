use super::{Case, Passed, defs, edited, of, with};
use crate::equiv::calls::Summary;
use crate::equiv::sides::sims::{null, text};

const STREAM_C: &str = concat!(
    include_str!("../../../pilot/stream/Stream/Stream/Stream_c.lean"),
    include_str!("../../../pilot/stream/Stream/Ta/Ta_h.lean")
);
const FILE_C: &str = include_str!("../../../pilot/stream/Stream/Stream/Stream_file_c.lean");
const LAVF_C: &str = include_str!("../../../pilot/stream/Stream/Stream/Stream_lavf_c.lean");
const PATH_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Path_utils_c.lean");

const HEX2DEC: (&str, &str, &str) = ("hex2dec", "(c : Achates.I8)", "r = Equiv.i32 y");
const SPLIT: (&str, &str, &str) = (
    "mp_split_proto",
    "(path : Achates.Agg) (s_path : T) (h_path : Equiv.IsBstr m path s_path) (out : Achates.Ptr)",
    "Equiv.IsBstrOrNull m' r y.1",
);
const TO0: (&str, &str, &str) = (
    "bstrto0",
    "(talloc_ctx : Achates.Ptr) (str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str)",
    "Equiv.IsCStr m' r y.slice",
);

const DECODE: Case = Case {
    c_text: STREAM_C,
    c: "Stream.Stream.Stream_c.mp_url_unescape_inplace",
    rust: "rmpv_stream.stream.mp_url_unescape_inplace",
    passed: &[("url", Passed::CStr)],
    callees: &[HEX2DEC],
    statics: &[],
    texts: &[],
};
const COPIED: Case = Case {
    c_text: STREAM_C,
    c: "Stream.Stream.Stream_c.mp_url_unescape",
    rust: "rmpv_stream.stream.mp_url_unescape",
    passed: &[("talloc_ctx", Passed::Parent), ("url", Passed::CStr)],
    callees: &[(
        "mp_url_unescape_inplace",
        "(url : Achates.Ptr) (s_url : T) (h_url : Equiv.IsCStr m url s_url)",
        "Equiv.IsCStr m' url y",
    )],
    statics: &[],
    texts: &[],
};
const REST: Case = Case {
    c_text: FILE_C,
    c: "Stream.Stream.Stream_file_c.mp_file_url_to_filename",
    rust: "rmpv_stream.stream_file.mp_file_url_to_filename",
    passed: &[("talloc_ctx", Passed::Parent), ("url", Passed::Bstr)],
    callees: &[
        SPLIT,
        ("bstrcasecmp0", "(s1 : Achates.Agg)", "y = Equiv.i32 r"),
        TO0,
        (
            "mp_url_unescape_inplace",
            "(url : Achates.Ptr) (s_url : T) (h_url : Equiv.IsCStr m url s_url)",
            "Equiv.IsCStr m' url y",
        ),
    ],
    statics: &["Stream.Statics.str_60"],
    texts: &[],
};
const EITHER: Case = Case {
    c_text: FILE_C,
    c: "Stream.Stream.Stream_file_c.mp_file_get_path",
    rust: "rmpv_stream.stream_file.mp_file_get_path",
    passed: &[("talloc_ctx", Passed::Parent), ("url", Passed::Bstr)],
    callees: &[
        SPLIT,
        (
            "mp_file_url_to_filename",
            "(talloc_ctx : Achates.Ptr) (url : Achates.Agg)",
            "Equiv.OptCStr m' r (y.map (·.val))",
        ),
        TO0,
    ],
    statics: &[],
    texts: &[],
};
const SCAN: Case = Case {
    c_text: PATH_C,
    c: "Misc.Misc.Path_utils_c.mp_is_url",
    rust: "rmpv_misc.path_utils.mp_is_url",
    passed: &[("path", Passed::Bstr)],
    callees: &[
        ("bstr_find0", "(haystack : Achates.Agg)", "y = Equiv.i32 r"),
        ("mp_isalpha", "(c : Achates.I8)", "r = Equiv.ofBool y"),
        ("mp_isalnum", "(c : Achates.I8)", "r = Equiv.ofBool y"),
    ],
    statics: &[],
    texts: &[],
};
const PERCENT: Case = Case {
    c_text: STREAM_C,
    c: "Stream.Stream.Stream_c.mp_url_escape",
    rust: "rmpv_stream.stream.mp_url_escape",
    passed: &[
        ("talloc_ctx", Passed::Parent),
        ("url", Passed::CStr),
        ("ok", Passed::OptStr),
    ],
    callees: &[],
    statics: &[],
    texts: &[],
};

const LISTED: Case = Case {
    c_text: LAVF_C,
    c: "Stream.Stream.Stream_lavf_c.normalize_url",
    rust: "rmpv_stream.stream_lavf.normalize_url",
    passed: &[("ta_parent", Passed::Parent), ("filename", Passed::CStr)],
    callees: &[
        ("bstr0", "(s : Achates.Ptr)", "Equiv.IsBstr m' r y"),
        SPLIT,
        (
            "bstr_equals0",
            "(str1 : Achates.Agg) (str2 : Achates.Ptr)",
            "y = r",
        ),
        (
            "mp_url_escape",
            "(talloc_ctx : Achates.Ptr) (url : Achates.Ptr) (ok : Achates.Ptr)",
            "Equiv.IsCStr m' r y.slice",
        ),
    ],
    statics: &[
        "Stream.Statics.g_Stream_Stream_lavf_c_http_like",
        "Stream.Statics.str_270",
    ],
    texts: &[],
};

const KNOWN: Case = Case {
    c_text: FILE_C,
    c: "Stream.Stream.Stream_file_c.check_stream_network",
    rust: "rmpv_stream.stream_file.check_stream_network",
    passed: &[("fd", Passed::Scalar)],
    callees: &[],
    statics: &[],
    texts: &[],
};

const COLUMNS: Case = Case {
    c_text: include_str!("../../../pilot/stream/Stream/Stream/Cookies_c.lean"),
    c: "Stream.Stream.Cookies_c.parse_line",
    rust: "rmpv_stream.cookies.parse_line",
    passed: &[("ptr", Passed::Cursor), ("cols", Passed::Columns)],
    callees: &[],
    statics: &[],
    texts: &[],
};

#[test]
fn each_template_takes_the_function_it_was_written_for() {
    let cases = [
        (
            &DECODE,
            "sim_text_decode h_url s_url digit h_hex2dec port \
             rmpv_stream.stream.mp_url_unescape_inplace loop \
             rmpv_stream.stream.mp_url_unescape_inplace_loop length \
             rmpv_stream.rmpv_misc.clib.strlen get rmpv_stream.rmpv_misc.clib.cstr_at put \
             rmpv_stream.stream.url_put",
        ),
        (
            &COPIED,
            "sim_text_copied h_url s_url short h_url_small parent h_talloc_ctx rewrite \
             h_mp_url_unescape_inplace port rmpv_stream.stream.mp_url_unescape content \
             rmpv_stream.rmpv_misc.clib.cstr length rmpv_stream.rmpv_misc.clib.strlen cut \
             rmpv_stream.stream.cstr_prefix",
        ),
        (
            &REST,
            "sim_text_rest h_url s_url short h_url_small parent talloc_ctx h_talloc_ctx statics \
             h_statics split h_mp_split_proto \
             rmpv_stream.rmpv_misc.path_utils.mp_split_proto compare h_bstrcasecmp0 \
             rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 whole",
        ),
        (
            &EITHER,
            "sim_text_either h_url url s_url short h_url_small parent talloc_ctx h_talloc_ctx \
             statics h_statics split h_mp_split_proto rest h_mp_file_url_to_filename copy \
             h_bstrto0 port rmpv_stream.stream_file.mp_file_get_path",
        ),
        (
            &SCAN,
            "sim_scan h_path path s_path find h_bstr_find0 first h_mp_isalpha then h_mp_isalnum \
             port rmpv_misc.path_utils.mp_is_url loop rmpv_misc.path_utils.mp_is_url_loop search \
             rmpv_misc.bstr.bstr_find0 rmpv_misc.bstr.bstr_find rmpv_misc.bstr.bstr_find_loop",
        ),
        (
            &PERCENT,
            "sim_percent h_url s_url short h_url_small given ok s_ok h_ok parent talloc_ctx \
             h_talloc_ctx statics h_statics mem m guard Stream.Ta.Ta_h.ta_oom_p port \
             rmpv_stream.stream.mp_url_escape loop rmpv_stream.stream.mp_url_escape_loop test \
             rmpv_stream.stream.url_escape_as_is set \
             Stream.Statics.g_Stream_Stream_c_url_default_ok rmpv_stream.stream.URL_DEFAULT_OK \
             digits Stream.Statics.g_Stream_Stream_c_hex_digits rmpv_stream.stream.HEX_DIGITS \
             content rmpv_stream.rmpv_misc.clib.cstr find rmpv_stream.rmpv_misc.clib.strchr byte \
             rmpv_stream.rmpv_misc.clib.cstr_at",
        ),
        (
            &LISTED,
            "sim_listed h_filename filename s_filename short h_filename_small parent ta_parent \
             h_ta_parent statics h_statics whole h_bstr0 rmpv_stream.rmpv_misc.bstr.bstr0 split \
             h_mp_split_proto same h_bstr_equals0 rmpv_stream.rmpv_misc.bstr.bstr_equals0 inner \
             rmpv_stream.rmpv_misc.bstr.bstr_equals rewrite h_mp_url_escape list \
             Stream.Statics.g_Stream_Stream_lavf_c_http_like rmpv_stream.stream_lavf.http_like \
             test rmpv_stream.stream_lavf.is_http_like loop \
             rmpv_stream.stream_lavf.is_http_like_loop port \
             rmpv_stream.stream_lavf.normalize_url",
        ),
        (
            &KNOWN,
            "sim_known call contract_fstatfs list rmpv_stream.stream_file.STYPES test \
             rmpv_stream.stream_file.is_network_fs_type loop \
             rmpv_stream.stream_file.is_network_fs_type_loop port \
             rmpv_stream.stream_file.check_stream_network",
        ),
        (
            &COLUMNS,
            "sim_columns cursor b_ptr o_ptr s_ptr pos_ptr h_ptr_str h_ptr_pos h_ptr_fits h_ptr \
             columns 7 x_cols h_cols h_cols_away h_ptr_cols skip \
             rmpv_stream.cookies.skip_column loop rmpv_stream.cookies.skip_column_loop above \
             rmpv_stream.cookies.above_31 byte rmpv_stream.rmpv_misc.clib.cstr_at port \
             rmpv_stream.cookies.parse_line loop rmpv_stream.cookies.parse_line_loop",
        ),
    ];
    for (case, tactic) in cases {
        let s = of(case);
        assert!(s.contains(tactic), "{s}");
    }
}

#[test]
fn a_tactic_that_names_only_a_table_is_given_the_string_literals() {
    assert!(of(&LISTED).contains(
        "static_strings [Stream.Statics.g_Stream_Stream_lavf_c_http_like, \
         Stream.Statics.str_270, rmpv_stream.stream_lavf.normalize_url]\nsim_listed "
    ));
}

#[test]
fn another_c_side_is_not_a_template_s() {
    let cases = [
        // The mark's digits put together the other way round.
        (&DECODE, "SInt.mul ", "SInt.add "),
        // The copy returned as it is.
        (&COPIED, "mp_url_unescape_inplace fuel", "Libc.strlen"),
        // The scheme looked for the other way.
        (&REST, "!= (0 : I32)", "== (0 : I32)"),
        (&EITHER, "(t5 != 0)", "(t5 == 0)"),
        // `~` tested the other way.
        (&PERCENT, "== (126 : I32)", "!= (126 : I32)"),
        (&PERCENT, "SInt.rem", "SInt.div"),
        // The line cut at the bytes above 31.
        (
            &COLUMNS,
            "(SInt.toS 32 t6) > (31 : I32)",
            "(SInt.toS 32 t6) < (31 : I32)",
        ),
        // The numbers that differ.
        (&KNOWN, "(UInt.toS 64 t5) == t6", "(UInt.toS 64 t5) != t6"),
        // The list read from its end.
        (&LISTED, "SInt.add t10", "SInt.sub t10"),
    ];
    for (case, from, to) in cases {
        assert_eq!(edited(case, with(from, to), str::to_owned), None, "{from}");
    }
}

#[test]
fn a_port_without_the_part_a_template_names_is_no_template_s() {
    let cases = [
        // A second function beside the one that writes a byte.
        (&DECODE, "stream.url_put", "stream.url_set"),
        (&COPIED, "def stream.cstr_prefix", "def stream.prefix"),
        (&PERCENT, "stream.HEX_DIGITS", "stream.url_put"),
        (
            &PERCENT,
            "def stream.URL_DEFAULT_OK",
            "def stream.DEFAULT_OK",
        ),
        (&LISTED, "is_http_like_loop", "is_http_like_from"),
        (&KNOWN, "Array Std.U32 24#usize", "Array Std.I32 24#usize"),
    ];
    for (case, from, to) in cases {
        let (now, then) = (of(case), edited(case, str::to_owned, with(from, to)));
        assert_ne!(then.as_ref(), Some(&now), "{from}");
    }
}

/// A callee's theorem with the relation `relation`.
fn callee(relation: &str) -> Summary {
    let text = format!(
        "theorem f (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => {relation})\n      \
         (fun fuel => C.f fuel) m\n      (R.f) := by\n  TACTIC\n"
    );
    Summary::of("f", &text, "its_proof".to_owned(), vec![], "f").expect("a summary")
}

#[test]
fn a_callee_that_allocates_is_also_told_to_return_a_block_it_made() {
    let made = |relation: &str| text::made(&callee(relation)).statement;
    let s = made("Equiv.Grown m m' ctx ∧ Equiv.IsCStr m' r y.slice");
    assert!(
        s.contains("Equiv.IsCStr m' r y.slice ∧ Equiv.NewPtr m r)"),
        "{s}"
    );
    let s = made("Equiv.Grown m m' ctx ∧ Equiv.OptCStr m' r (y.map (·.val))");
    assert!(
        s.contains("Equiv.OptCStr m' r (y.map (·.val)) ∧ Equiv.NewOrNull m r)"),
        "{s}"
    );
    // One that does not allocate may return a pointer it was given.
    let s = made("Equiv.Unchanged m m' ∧ Equiv.IsCStr m' r y.slice");
    assert!(!s.contains("Equiv.NewPtr"), "{s}");
    // What it leaves in a local that the caller does not read again.
    let s = made("Equiv.BstrIn m' out y.2 ∧ Equiv.SlotOrNull m' out [s] ∧ P");
    assert!(s.contains("Equiv.BstrIn m' out y.2 ∧ P)"), "{s}");
}

/// The theorem of `mp_split_proto` with `out` for its out-pointer.
fn split(out: &str) -> Summary {
    let c = defs(PATH_C).remove("Misc.Misc.Path_utils_c.mp_split_proto");
    let text = format!(
        "theorem mp_split_proto (path : Achates.Agg) :\n    Equiv.Equal (fun r m' y => P)\n      \
         (fun fuel => C.mp_split_proto fuel path {out}) m\n      (R.f s_path) := by\n  TACTIC\n"
    );
    let own = "have h_mp_is_url := by\n  a\nhave h_bstr_split_tok := by\n  \
               static_strings [y]\n  b\nstatic_strings [x]\nbstr_cases h_path\nslot_run";
    let h = Summary::of("mp_split_proto", &text, own.to_owned(), vec![], "R.f").expect("a summary");
    null::at_null(h, &c.expect("its definition"))
}

#[test]
fn a_split_at_null_has_a_script_of_its_own() {
    let h = split("Achates.Ptr.null");
    assert_eq!(
        h.tactic,
        "have h_mp_is_url := by\n  a\nhave h_bstr_split_tok := by\n  static_strings [y]\n  b\n\
         static_strings [x]\nsim_split_null h_path path s_path short h_path_short statics \
         h_statics test h_mp_is_url cut h_bstr_split_tok port R.f"
    );
    assert_eq!(h.imports, [null::MODULE]);
    let h = split("out_url");
    assert!(h.tactic.ends_with("slot_run"), "{}", h.tactic);
}
