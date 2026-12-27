use super::{Case, Passed, edited, of, with};

const NETWORK_C: &str = include_str!("../../../pilot/stream/Stream/Stream/Network_c.lean");

const GUESS: (&str, &str, &str) = (
    "mp_charset_guess",
    "(buf : Achates.Agg) (s_buf : T) (h_buf : Equiv.IsBstr m buf s_buf)",
    "Equiv.IsCStr m' r y.1",
);

const ICONV: (&str, &str, &str) = (
    "mp_iconv_to_utf8",
    "(buf : Achates.Agg) (s_buf : T) (h_buf : Equiv.IsBstr m buf s_buf)",
    "Equiv.OrNull (· = buf) (fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y",
);

const HEADER: Case = Case {
    c_text: NETWORK_C,
    c: "Stream.Stream.Network_c.header_to_utf8",
    rust: "rmpv_stream.network.header_to_utf8",
    passed: &[
        ("tmp", Passed::Parent),
        ("s", Passed::Struct),
        ("text", Passed::Bstr),
        ("cp", Passed::CStr),
    ],
    callees: &[GUESS, ICONV],
    statics: &[],
    texts: &[],
};

#[test]
fn the_template_takes_a_function_that_moves_an_allocation() {
    let s = of(&HEADER);
    let end = "sim_stolen h_text s_text parent tmp h_tmp parents h_parents log h_s_log \
               names h_mp_charset_guess converts h_mp_iconv_to_utf8 \
               port rmpv_stream.network.header_to_utf8";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The second callee's theorem is stated with where its allocation lies.
    assert!(
        s.contains("(fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y)"),
        "{s}"
    );
}

#[test]
fn a_function_that_forgets_the_test_or_the_move_is_no_template_s() {
    let cases = [
        // Moves the argument too.
        ("let t11 : Bool ← Ptr.ne t9 t10", "let t11 : Bool := true"),
        // Moves nothing.
        (
            "let t13 : Ptr ← Talloc.ta_steal_ tmp_v t12",
            "let t13 : Ptr := t12",
        ),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&HEADER, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
}

#[test]
fn a_second_callee_that_may_return_anything_is_no_template_s() {
    const ANY: (&str, &str, &str) = (ICONV.0, ICONV.1, "Equiv.IsBstr m' r y.slice");
    let case = Case {
        callees: &[GUESS, ANY],
        ..HEADER
    };
    assert_eq!(edited(&case, str::to_owned, str::to_owned), None);
}
