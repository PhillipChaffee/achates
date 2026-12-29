use super::{BSTR_C, Case, Passed, SPLICE, edited, of, with};

const SPLIT: Case = Case {
    c_text: BSTR_C,
    c: "Misc.Misc.Bstr_c.bstr_split_utf8",
    rust: "rmpv_misc.bstr.bstr_split_utf8",
    passed: &[("str", Passed::Bstr), ("out_next", Passed::BstrOut)],
    callees: &[
        (
            "bstr_decode_utf8",
            "(s : Achates.Agg) (s_s : T) (h_s : Equiv.IsBstr m s s_s) (out_next : Achates.Ptr) \
             (h_out_next : Equiv.BstrSlot m out_next)",
            "y.1 = (Equiv.i32 r)",
        ),
        SPLICE,
    ],
    statics: &[],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&SPLIT);
    let end = "sim_split h_str s_str out h_out_next other h_out_next_str decode \
               h_bstr_decode_utf8 cut h_bstr_splice port rmpv_misc.bstr.bstr_split_utf8";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    for (name, ..) in SPLIT.callees {
        assert!(s.contains(&format!("have h_{name} ")), "{s}");
    }
    // The cut's theorem says which block its view lies in: the argument's,
    // which the store does not write.
    assert!(s.contains("Equiv.SameBlock [str] r)"), "{s}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The rest not stored.
        ("      Mem.storeAgg out_next_v t6 8\n", ""),
        // The rest stored before the decoder's result is looked at.
        (
            "    let mut code_2 : I32 := t2\n",
            "    let mut code_2 : I32 := t2\n    Mem.storeAgg out_next_v t1 8\n",
        ),
        // No character is one decoded as 0.
        ("decide (code_2 < (0 : I32))", "decide (code_2 ≤ (0 : I32))"),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&SPLIT, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
    // The same operations on a pointer the function reads too.
    let other = Case {
        passed: &[("str", Passed::Bstr), ("out_next", Passed::BstrRef)],
        ..SPLIT
    };
    assert_eq!(edited(&other, str::to_owned, str::to_owned), None);
    // A callee less.
    let fewer = Case {
        callees: &[SPLICE],
        ..SPLIT
    };
    assert_eq!(edited(&fewer, str::to_owned, str::to_owned), None);
}

const CHAR: Case = Case {
    c_text: BSTR_C,
    c: "Misc.Misc.Bstr_c.bstr_splitchar",
    rust: "rmpv_misc.bstr.bstr_splitchar",
    passed: &[
        ("str", Passed::Bstr),
        ("rest", Passed::BstrOut),
        ("c", Passed::Scalar),
    ],
    callees: &[
        (
            "bstrchr",
            "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) (c : Achates.I32)",
            "y = (Equiv.i32 r)",
        ),
        (
            "bstr_cut",
            "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) (n : Achates.I32)",
            "Equiv.IsBstr m' r y",
        ),
        SPLICE,
    ],
    statics: &[],
    texts: &[],
};

#[test]
fn a_split_past_a_character_calls_the_search_the_cut_and_the_splice() {
    let s = of(&CHAR);
    let end = "sim_split_char h_str s_str out h_rest other h_rest_str find h_bstrchr \
               cut h_bstr_cut splice h_bstr_splice port rmpv_misc.bstr.bstr_splitchar";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The search told apart from a function that stores the rest first.
    let first = |t: &str| {
        t.replacen(
            "if (decide (pos_1 < (0 : I32))) then",
            "if (pos_1 != (0 : I32)) then",
            1,
        )
    };
    assert_eq!(edited(&CHAR, first, str::to_owned), None);
}
