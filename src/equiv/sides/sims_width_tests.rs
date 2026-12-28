use super::{Case, Passed, edited, of, with};

const BSTR: &str = "(s : Achates.Agg) (s_s : T) (h_s : Equiv.IsBstr m s s_s)";

const WIDTH: Case = Case {
    c_text: include_str!("../../../pilot/misc/Misc/Misc/Codepoint_width_c.lean"),
    c: "Misc.Misc.Codepoint_width_c.term_disp_width",
    rust: "rmpv_misc.codepoint_width.term_disp_width",
    passed: &[
        ("str", Passed::Bstr),
        ("max_width", Passed::Scalar),
        ("cut_pos", Passed::ViewPos),
    ],
    callees: &[
        ("bstr_eatstart0", "", "y.1 = r"),
        ("bstr_cut", BSTR, "Equiv.IsBstr m' r y"),
        ("bstr_decode_partial_utf8", "", "y.1 = r"),
        ("is_valid_partial_sequence", BSTR, "y = r"),
        ("ucdLookup", "(cp : Achates.U32)", "y = r"),
        ("ucdToCharacterWidth", "(val : Achates.I32)", "y = r"),
        ("bstr_decode_utf8", BSTR, "y.1 = r"),
        ("ucdGraphemeJoins", "(state : Achates.I32)", "y = r"),
        ("ucdGraphemeDone", "(state : Achates.I32)", "y = r"),
    ],
    statics: &[
        "Misc.Statics.str_37",
        "Misc.Statics.str_39",
        "Misc.Statics.s_ambiguous_width",
        "Misc.Statics.str_38",
    ],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&WIDTH);
    let end = "sim_width m h_str s_str max max_width out cut_pos h_cut_pos x_cut_pos statics \
               h_statics init Misc.Statics.init escape Misc.Statics.str_37 \
               (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [ 27#u8, 91#u8 ])) wide \
               Misc.Statics.s_ambiguous_width \
               rmpv_misc.codepoint_width.cluster_width.AMBIGUOUS_WIDTH eat h_bstr_eatstart0 cut \
               h_bstr_cut part h_bstr_decode_partial_utf8 valid h_is_valid_partial_sequence look \
               h_ucdLookup cells h_ucdToCharacterWidth next h_bstr_decode_utf8 joins \
               h_ucdGraphemeJoins done h_ucdGraphemeDone port \
               rmpv_misc.codepoint_width.term_disp_width loop \
               rmpv_misc.codepoint_width.term_disp_width_loop item \
               rmpv_misc.codepoint_width.next_item_width skip \
               rmpv_misc.codepoint_width.skip_escape_parameters loop \
               rmpv_misc.codepoint_width.skip_escape_parameters_loop cluster \
               rmpv_misc.codepoint_width.cluster_width loop \
               rmpv_misc.codepoint_width.cluster_width_loop";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The tactic proves what the static objects hold itself.
    assert!(!s.contains("static_strings"), "{s}");
}

#[test]
fn another_function_is_not_the_template_s() {
    // A sum that stops at the limit, not past it.
    let c = with("> max_width_v)", "≥ max_width_v)");
    assert_eq!(edited(&WIDTH, c, str::to_owned), None);
    // A port that has no loop of its own over the string.
    let r = with(
        "codepoint_width.term_disp_width_loop",
        "codepoint_width.other_loop",
    );
    assert_eq!(edited(&WIDTH, str::to_owned, r), None);
}
