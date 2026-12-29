use super::super::hand_on::takes;
use super::{Case, Passed, edited, of, with};

const CHARSET_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Charset_conv_c.lean");

const SANITIZE: (&str, &str, &str) = (
    "bstr_sanitize_utf8_latin1",
    "(talloc_ctx : Achates.Ptr) (s : Achates.Agg) (s_s : T) (h_s : Equiv.IsBstr m s s_s)",
    "Equiv.OrNull (· = s) (fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y",
);

const ICONV: Case = Case {
    c_text: CHARSET_C,
    c: "Misc.Misc.Charset_conv_c.mp_iconv_to_utf8",
    rust: "rmpv_misc.charset_conv.mp_iconv_to_utf8",
    passed: &[
        ("log", Passed::Dropped),
        ("buf", Passed::Bstr),
        ("cp", Passed::CStr),
        ("flags", Passed::Scalar),
    ],
    callees: &[SANITIZE],
    statics: &[],
    texts: &[],
};

fn words(s: &str) -> Vec<String> {
    s.split_whitespace().map(str::to_owned).collect()
}

#[test]
fn the_template_takes_the_function_it_was_written_for() {
    let s = of(&ICONV);
    let end = "sim_hand_on h_buf parents h_parents mem m parent Achates.Ptr.null call \
               h_bstr_sanitize_utf8_latin1 port [rmpv_misc.charset_conv.mp_iconv_to_utf8, \
               rmpv_misc.charset_conv.MP_NO_LATIN1_FALLBACK]";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    assert!(
        s.contains("(fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y)"),
        "{s}"
    );
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The callee's result not returned.
        ("      return t3\n", "      return t2\n      return t3\n"),
        // The flag compared, not tested.
        (
            "if ((SInt.band flags_v (8 : I32)) != 0) then",
            "if (decide (flags_v < (8 : I32))) then",
        ),
        // The argument changed before the callee gets it.
        (
            "      let t2 : Agg ← Mem.loadAgg buf_p 16 8\n",
            "      Mem.zero buf_p 8\n      let t2 : Agg ← Mem.loadAgg buf_p 16 8\n",
        ),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&ICONV, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
    // A callee whose theorem says nothing of an allocated result.
    let other = Case {
        callees: &[(SANITIZE.0, SANITIZE.1, "Equiv.IsBstr m' r y")],
        ..ICONV
    };
    assert_eq!(edited(&other, str::to_owned, str::to_owned), None);
}

#[test]
fn takes_the_argument_or_the_callees_result_whatever_the_other_arguments() {
    let two = words(
        "Mem.alloca do Mem.storeAgg let if!= Mem.loadAgg return else Mem.loadAgg call return \
         Mem.popFrame pure",
    );
    assert!(takes(&[Passed::Bstr, Passed::Scalar], &two));
    // The argument's local is made where the argument comes.
    assert!(!takes(&[Passed::Scalar, Passed::Bstr], &two));
    // A talloc parent is not handed on, and two `bstr`s are not one.
    assert!(!takes(&[Passed::Bstr, Passed::Parent], &two));
    assert!(!takes(&[Passed::Bstr, Passed::Bstr], &two));
    // A second call, or none, is another function.
    let twice = words(
        "Mem.alloca do Mem.storeAgg let if!= Mem.loadAgg return else Mem.loadAgg call call return \
         Mem.popFrame pure",
    );
    assert!(!takes(&[Passed::Bstr, Passed::Scalar], &twice));
    let none = words("Mem.alloca do Mem.storeAgg let Mem.loadAgg return Mem.popFrame pure");
    assert!(!takes(&[Passed::Bstr, Passed::Scalar], &none));
}
