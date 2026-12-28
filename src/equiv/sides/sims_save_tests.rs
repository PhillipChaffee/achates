use super::{Case, Passed, edited, of, with};

const SAVE: Case = Case {
    c_text: concat!(
        include_str!("../../../pilot/misc/Misc/Ta/Ta_h.lean"),
        include_str!("../../../pilot/misc/Misc/Misc/Io_utils_c.lean")
    ),
    c: "Misc.Misc.Io_utils_c.mp_save_to_file",
    rust: "rmpv_misc.io_utils.mp_save_to_file",
    passed: &[
        ("filepath", Passed::CStr),
        ("data", Passed::Bytes),
        ("size", Passed::Count),
    ],
    callees: &[(
        "mp_mkostemps",
        "(template : Achates.Ptr)",
        "y.1 = (Equiv.i32 r)",
    )],
    statics: &[
        "Misc.Statics.str_76",
        "Misc.Statics.str_77",
        "Misc.Statics.str_78",
        "Misc.Statics.str_79",
        "Misc.Statics.str_80",
    ],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&SAVE);
    let end = "sim_save filepath s_filepath h_filepath small h_filepath_small apart \
               h_errno_filepath bytes data s_data h_data count size h_size apart h_errno_data \
               format Misc.Statics.str_79 mode Misc.Statics.str_80 checked \
               Misc.Ta.Ta_h.ta_oom_s make h_mp_mkostemps print contract_ta_asprintf open \
               contract_fdopen write contract_fwrite end contract_fclose close contract_close \
               rename contract_rename unlink contract_unlink";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(s.contains("have h_mp_mkostemps "), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The descriptor left open where there is no stream.
        ("        let t11 : I32 ← Ext.close.call t10\n", ""),
        // The file left there where a call fails.
        ("        let t27 : I32 ← Ext.unlink.call t26\n", ""),
        // The name kept.
        ("    Talloc.ta_free t28\n", ""),
        // An empty file taken for one that was not written.
        ("(t19 > (SInt.toU", "(t19 ≥ (SInt.toU"),
    ];
    for (from, to) in cases {
        assert_eq!(edited(&SAVE, with(from, to), str::to_owned), None, "{from}");
    }
}
