use super::{Case, Passed, SPLICE, edited, of, with};

const COMMON_C: &str = include_str!("../../../pilot/misc/Misc/Common/Common_c/Part3.lean");

const BUFFER: &str = "(talloc_ctx : Achates.Ptr) (s : Achates.Ptr) (q_s : Achates.Ptr) (v_s : V) \
     (h_s : Equiv.TaBstr m s q_s v_s.val)";

const ESCAPE: Case = Case {
    c_text: COMMON_C,
    c: "Misc.Common.Common_c.mp_parse_escape",
    rust: "rmpv_misc.common.mp_parse_escape",
    passed: &[
        ("talloc_ctx", Passed::Parent),
        ("dst", Passed::TaBstr),
        ("code", Passed::BstrRef),
    ],
    callees: &[
        ("bstr_xappend", BUFFER, "Equiv.TaGrown m m' s q_s"),
        (
            "bstr_cut",
            "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) (n : Achates.I32)",
            "Equiv.IsBstr m' r y",
        ),
        SPLICE,
        (
            "bstrtoll",
            "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) \
             (rest : Achates.Ptr) (h_rest : Equiv.BstrSlot m rest) (base : Achates.I32)",
            "Equiv.BstrIn m' rest y.2",
        ),
        ("mp_append_utf8_bstr", BUFFER, "Equiv.TaGrown m m' s q_s"),
    ],
    statics: &[],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&ESCAPE);
    let end = "sim_escape h_dst fits h_dst_fits short h_dst_short room h_dst_room heap h_dst_heap \
               code h_code s_code apart h_dst_code moved h_code_heap parent h_talloc_ctx statics \
               h_statics xappend h_bstr_xappend cut h_bstr_cut splice h_bstr_splice toll \
               h_bstrtoll put h_mp_append_utf8_bstr";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    for (name, ..) in ESCAPE.callees {
        assert!(s.contains(&format!("have h_{name} ")), "{s}");
    }
    // `bstr_cut` takes a position from the end: its theorem says which
    // block its view lies in, and not where.
    assert!(s.contains("Equiv.SameBlock [str] r)"), "{s}");
    assert!(!s.contains("Equiv.TailAt"), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // A `case` less in the `switch`.
        (
            "      if t7 ≤ 9 then\n        let t17 : I8 := (SInt.toS 8 (39 : I32))\n        \
             Mem.store replace_1 t17\n        break\n",
            "",
        ),
        // `*code` not moved after the append.
        ("      Mem.storeAgg code_v t23 8\n", ""),
        // The low surrogate not joined with the high one.
        ("UInt.shl (c_5 - ", "UInt.shr (c_5 - "),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&ESCAPE, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
    // The same operations on arguments that pass another way.
    let other = Case {
        passed: &[
            ("talloc_ctx", Passed::Parent),
            ("dst", Passed::TaBstr),
            ("code", Passed::BstrRead),
        ],
        ..ESCAPE
    };
    assert_eq!(edited(&other, str::to_owned, str::to_owned), None);
    // A callee less.
    let fewer = Case {
        callees: &[SPLICE],
        ..ESCAPE
    };
    assert_eq!(edited(&fewer, str::to_owned, str::to_owned), None);
}
