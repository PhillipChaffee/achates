use super::{Case, Passed, edited, of, with};

const NORMAL: Case = Case {
    c_text: concat!(
        include_str!("../../../pilot/misc/Misc/Ta/Ta_h.lean"),
        include_str!("../../../pilot/misc/Misc/Misc/Bstr_h.lean"),
        include_str!("../../../pilot/misc/Misc/Misc/Path_utils_c.lean")
    ),
    c: "Misc.Misc.Path_utils_c.mp_normalize_path",
    rust: "rmpv_misc.path_utils.mp_normalize_path",
    passed: &[("talloc_ctx", Passed::Parent), ("path", Passed::CStr)],
    callees: &[
        ("bstr0", "(s : Achates.Ptr)", "Equiv.IsBstr m' r y"),
        ("mp_is_url", "(path : Achates.Agg)", "y = r"),
        ("mp_path_is_absolute", "(path : Achates.Agg)", "y = r"),
        ("mp_getcwd", "(h : H)", "Equiv.OptCStr m' r y.1"),
        (
            "mp_path_join",
            "(talloc_ctx : Achates.Ptr)",
            "Equiv.IsCStr m' r y.slice",
        ),
    ],
    statics: &[
        "Misc.Statics.str_105",
        "Misc.Statics.str_138",
        "Misc.Statics.str_97",
    ],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&NORMAL);
    let end = "sim_normal context talloc_ctx h_talloc_ctx path h_path short h_path_small apart \
               h_errno_path dash Misc.Statics.str_105 slash Misc.Statics.str_138 empty \
               Misc.Statics.str_97 checked Misc.Ta.Ta_h.ta_oom_p text h_bstr0 url h_mp_is_url \
               absolute h_mp_path_is_absolute cwd h_mp_getcwd join h_mp_path_join errno \
               contract_errno real contract_realpath append \
               contract_ta_talloc_strdup_append_buffer part \
               contract_ta_talloc_strndup_append_buffer blocks contract_getcwd_blocks \
               contract_stat_blocks contract_getenv_blocks contract_ta_asprintf_blocks";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(s.contains("have h_mp_getcwd "), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The context not freed, and the result left in it.
        ("    Talloc.ta_free t61\n", ""),
        ("Talloc.ta_steal_ talloc_ctx_v t59", "pure t59"),
        // The path the world gives kept.
        ("                Libc.free tmp_result_7\n", ""),
        // A loop that goes one part too far.
        (
            "let t23 : Bool ← Ptr.lt ptr_6 t22",
            "let t23 : Bool ← Ptr.le ptr_6 t22",
        ),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&NORMAL, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
}
