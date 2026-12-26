use super::{Case, Passed, edited, of, with};

const HASH: Case = Case {
    c_text: concat!(
        include_str!("../../../pilot/misc/Misc/Misc/Bstr_c.lean"),
        include_str!("../../../pilot/misc/Misc/Misc/Hash_c.lean")
    ),
    c: "Misc.Misc.Hash_c.mp_hash_to_bstr",
    rust: "rmpv_misc.hash.mp_hash_to_bstr",
    passed: &[
        ("talloc_ctx", Passed::Parent),
        ("data", Passed::Bytes),
        ("len", Passed::Count),
        ("algorithm", Passed::CStr),
    ],
    callees: &[(
        "bstr_xappend_asprintf",
        "(talloc_ctx : Achates.Ptr)",
        "Equiv.PrintfRes r y.1",
    )],
    statics: &["Misc.Statics.str_70", "Misc.Statics.str_73"],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&HASH);
    let end = "sim_hash parent talloc_ctx h_talloc_ctx bytes h_data count h_len algorithm \
               h_algorithm known h_algorithm_known parents h_parents statics Misc.Statics.init \
               format Misc.Statics.str_73 print h_bstr_xappend_asprintf blocks \
               contract_vsnprintf_blocks alloc contract_av_hash_alloc size \
               contract_av_hash_get_size init contract_av_hash_init update \
               contract_av_hash_update final contract_av_hash_final free contract_av_hash_freep";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(s.contains("have h_bstr_xappend_asprintf "), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The context not started, or not ended.
        ("    Ext.av_hash_init.call t6\n", ""),
        ("    Ext.av_hash_freep.call ctx_1\n", ""),
        // The room for the text not cleared.
        ("    Mem.zero t9 8\n", ""),
        // One byte more than the digest has.
        ("(decide (n_5 < size_2))", "(decide (n_5 ≤ size_2))"),
    ];
    for (from, to) in cases {
        assert_eq!(edited(&HASH, with(from, to), str::to_owned), None, "{from}");
    }
}
