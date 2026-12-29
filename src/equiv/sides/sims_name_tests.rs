use super::{Case, Passed, edited, of, with};

const NAME: Case = Case {
    c_text: concat!(
        include_str!("../../../pilot/misc/Misc/Misc/Random_c.lean"),
        include_str!("../../../pilot/misc/Misc/Misc/Io_utils_c.lean")
    ),
    c: "Misc.Misc.Io_utils_c.mp_mkostemps",
    rust: "rmpv_misc.io_utils.mp_mkostemps",
    passed: &[
        ("template", Passed::CStr),
        ("suffixlen", Passed::Scalar),
        ("flags", Passed::Scalar),
    ],
    callees: &[("mp_rand_next", "(s : Achates.Ptr)", "y.1 = (Equiv.u64 r)")],
    statics: &["Misc.Statics.str_74", "Misc.Statics.str_75"],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&NAME);
    let end = "sim_mkostemps template suffixlen flags text s_template h_template short \
               h_template_short apart h_errno_template end Misc.Statics.str_74 format \
               Misc.Statics.str_75 next h_mp_rand_next seed Misc.Misc.Random_c.mp_rand_seed bytes \
               contract_random_errno word contract_errno set contract_set_errno print \
               contract_mp_tprintf_buf open contract_open";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(s.contains("have h_mp_rand_next "), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The string that is no longer than the characters refused.
        ("if (decide (len_1 ≥ ", "if (decide (len_1 > "),
        // `errno` not set where the string is no template, or where no try
        // is left.
        ("      Mem.store t8 t9\n", ""),
        ("    Mem.store t20 t21\n", ""),
        // The buffer not cleared.
        ("        Mem.zero crap_6 7\n", ""),
        // The error that lets the loop go on any but one.
        ("t17 := (t16 != (17", "t17 := (t16 == (17"),
    ];
    for (from, to) in cases {
        assert_eq!(edited(&NAME, with(from, to), str::to_owned), None, "{from}");
    }
}
