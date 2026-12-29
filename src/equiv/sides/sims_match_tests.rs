use super::super::parts::as_stated;
use super::{BSTR0, Case, Passed, edited, summary, with};

const LANGUAGE_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Language_c.lean");

const LOOKUP: (&str, &str, &str) = (
    "canonicalize",
    "(h_statics : Equiv.StaticsReady Misc.Statics.init m) (lang : Achates.Agg) (s_lang : T) \
     (h_lang : Equiv.IsBstr m lang s_lang)",
    "Equiv.IsBstr m' r y",
);
const MATCHED: Case = Case {
    c_text: LANGUAGE_C,
    c: "Misc.Misc.Language_c.mp_match_lang",
    rust: "rmpv_misc.language.mp_match_lang",
    passed: &[("langs", Passed::StrList), ("lang", Passed::CStr)],
    callees: &[
        BSTR0,
        (
            "bstr_split",
            "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str)",
            "Equiv.IsBstr m' r y.1",
        ),
        LOOKUP,
        (
            "bstrcasecmp",
            "(str1 : Achates.Agg) (s_str1 : T) (h_str1 : Equiv.IsBstr m str1 s_str1)",
            "y = (Equiv.i32 r)",
        ),
    ],
    statics: &["Misc.Statics.str_105"],
    texts: &[],
};

/// The C side with the definition of a function it calls that the port
/// does not have.
fn with_unported(name: &str) -> impl Fn(&str) -> String {
    let def =
        format!("\ndef Misc.Ta.Ta_h.{name} (fuel : Nat) (p : Ptr) : M Ptr := do\n  return p\n");
    move |c| c.replace("Ta.Ta_h.ta_oom_p", &def_name(&def)) + &def
}

/// The name a call uses of the function `def` defines.
fn def_name(def: &str) -> String {
    let name = def.split_whitespace().nth(1);
    name.unwrap_or_default()
        .trim_start_matches("Misc.")
        .to_owned()
}

#[test]
fn the_template_unfolds_the_check_of_an_allocation() {
    let s = edited(&MATCHED, with_unported("ta_oom_p"), str::to_owned).expect("a script");
    let end = "sim_match_parts h_langs s_langs string h_lang s_lang short h_lang_small separator \
               h_static_0 mem m parents h_parents context Misc.Ta.Ta_h.ta_oom_p view h_bstr0 \
               split h_bstr_split lookup h_canonicalize compare h_bstrcasecmp port \
               rmpv_misc.language.mp_match_lang";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The separator's literal is in the function Aeneas made of the first
    // loop.
    let literals = "static_strings [Misc.Statics.str_105, rmpv_misc.language.mp_match_lang_loop0]";
    assert!(s.contains(literals), "{s}");
    // Another function without a theorem is no step.
    let other = with_unported("ta_dbg_check");
    assert_eq!(edited(&MATCHED, other, str::to_owned), None);
}

#[test]
fn the_view_of_a_static_object_is_not_in_the_argument_s_block() {
    let lookup = summary(&LOOKUP);
    assert_eq!(as_stated(&lookup), lookup);
    let view = as_stated(&summary(&BSTR0));
    assert!(view.statement.contains("Equiv.PtrBlock [s] r"), "{view:?}");
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let oom = with_unported("ta_oom_p");
    let cases = [
        // The context not freed.
        ("    Talloc.ta_free t63\n", ""),
        // The best score the least.
        ("decide (t58 > score_10)", "decide (t58 < score_10)"),
        // The place in the array not looked at.
        (
            "            if (decide (part_9 ≥ t45)) then\n              break\n",
            "",
        ),
    ];
    for (from, to) in cases {
        let c = |t: &str| oom(&with(from, to)(t));
        assert_eq!(edited(&MATCHED, c, str::to_owned), None, "{from}");
    }
    // The same C side against another function of the port.
    let renamed = Case {
        rust: "rmpv_misc.language.canonicalize",
        ..MATCHED
    };
    assert_eq!(edited(&renamed, &oom, str::to_owned), None);
}
