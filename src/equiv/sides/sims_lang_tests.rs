use super::{Case, Passed, defs, edited, lang, of, with};

const BSTR: &str = "(s : Achates.Agg) (s_s : T) (h_s : Equiv.IsBstr m s s_s)";

const LANG: Case = Case {
    c_text: include_str!("../../../pilot/misc/Misc/Misc/Language_c.lean"),
    c: "Misc.Misc.Language_c.mp_guess_lang_from_filename",
    rust: "rmpv_misc.language.mp_guess_lang_from_filename",
    passed: &[
        ("name", Passed::Bstr),
        ("lang_start", Passed::IntOut),
        ("flags", Passed::IntOut),
    ],
    callees: &[
        ("mp_strip_ext", BSTR, "Equiv.IsBstr m' r y"),
        ("bstr_strip", BSTR, "Equiv.IsBstr m' r y"),
        ("mp_isalpha", "(c : Achates.I8)", "r = ofBool y"),
        ("bstrcasecmp0", BSTR, "y = r"),
    ],
    statics: &[
        "Misc.Statics.table",
        "Misc.Statics.str_1",
        "Misc.Statics.str_2",
        "Misc.Statics.str_3",
        "Misc.Statics.str_4",
        "Misc.Statics.str_5",
    ],
    texts: &[],
};

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&LANG);
    let end = "sim_lang m name lang_start flags init Misc.Statics.init table Misc.Statics.table \
               [Misc.Statics.str_1, Misc.Statics.str_2, Misc.Statics.str_3] forced \
               Misc.Statics.str_4 default Misc.Statics.str_5 ext h_mp_strip_ext strip \
               h_bstr_strip alpha h_mp_isalpha same h_bstrcasecmp0 port \
               rmpv_misc.language.mp_guess_lang_from_filename loop \
               rmpv_misc.language.mp_guess_lang_from_filename_loop bracket \
               rmpv_misc.language.closing_delimiter letters \
               rmpv_misc.language.skip_alpha_backwards_loop";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
}

#[test]
fn another_function_is_not_the_template_s() {
    // A scan that goes on at the start of the name.
    let c = with(
        "if (decide (i_2 ≥ (0 : I32)))",
        "if (decide (i_2 > (0 : I32)))",
    );
    assert_eq!(edited(&LANG, c, str::to_owned), None);
}

#[test]
fn the_strings_of_a_table_come_after_it() {
    let text = "def g (fuel : Nat) : M Unit := do\n  use Statics.str_9\n  use Statics.table\n\n\
                def Statics.init_7 : M Unit := do\n  \
                Mem.storeList Statics.table [Statics.str_3, Statics.str_10]\n";
    let defs = defs(&format!("namespace M\n\n{text}\nend M\n"));
    let c = defs.get("M.g").expect("the function");
    let mut statics = vec!["M.Statics.table".to_owned(), "M.Statics.str_9".to_owned()];
    lang::with_elements(&mut statics, c, &defs);
    let want = ["str_9", "table", "str_3", "str_10"].map(|n| format!("M.Statics.{n}"));
    assert_eq!(statics, want);
}
