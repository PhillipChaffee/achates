#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;
use crate::equiv::lean;

const C: &str = include_str!("../testdata/fill_c.lean");
const RUST: &str = include_str!("../testdata/fill_rust.lean");
/// The script the generator wrote for `bstr_decode_hex`, which Lean
/// checked with the theorems of `h_to_i` and `bstr_splice` given.
const SCRIPT: &str = include_str!("../testdata/fill_script.txt");

fn defs(text: &str) -> BTreeMap<String, Def> {
    lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

fn summary(name: &str, binders: &str, rel: &str, calls: (&str, &str), tactic: &str) -> Summary {
    let (c, r) = calls;
    let text = format!(
        "/-- doc -/\ntheorem {name} (m : Achates.Mem) {binders} :\n    \
         Equiv.Equal (fun r m' y => {rel})\n      \
         (fun fuel => {c}) m\n      ({r}) := by\n  TACTIC\n"
    );
    let rust = r.split_whitespace().next().unwrap_or_default();
    Summary::of(name, &text, tactic.to_owned(), vec![], rust).expect("a summary")
}

/// The theorems of `h_to_i` and `bstr_splice` as the generator states
/// them for `bstr_decode_hex`.
fn summaries() -> Vec<Summary> {
    vec![
        summary(
            "h_to_i",
            "(c : Achates.U8)",
            "Equiv.Unchanged m m' ∧ y = (Equiv.i32 r)",
            (
                "Misc.Misc.Bstr_c.h_to_i fuel c",
                "rmpv_misc.bstr.h_to_i (Equiv.u8 c)",
            ),
            "equiv_enum [Misc.Misc.Bstr_c.h_to_i, rmpv_misc.bstr.h_to_i]",
        ),
        summary(
            "bstr_splice",
            "(str : Achates.Agg) (s_str : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_str : \
             Equiv.IsBstr m str s_str) (start : Achates.I32) (v_end : Achates.I32)",
            "Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y",
            (
                "Misc.Misc.Bstr_c.bstr_splice fuel str start v_end",
                "rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)",
            ),
            "equiv_tier2m [Misc.Misc.Bstr_c.bstr_splice, rmpv_misc.bstr.bstr_splice]",
        ),
    ]
}

const PASSED: [(&str, Passed); 3] = [
    ("talloc_ctx", Passed::Parent),
    ("hex", Passed::Bstr),
    ("out", Passed::BstrOut),
];

fn script_with(
    c_text: &str,
    r_text: &str,
    passed: &[(&str, Passed)],
    hs: &[Summary],
) -> Result<String, String> {
    let (c_defs, r_defs) = (defs(c_text), defs(r_text));
    let passed: Vec<(String, Passed)> = passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
    let c = c_defs
        .get("Misc.Misc.Bstr_c.bstr_decode_hex")
        .ok_or("no C definition")?;
    script(
        c,
        "rmpv_misc.bstr.bstr_decode_hex",
        &passed,
        hs,
        (&c_defs, &r_defs),
    )
}

/// The script with `from` replaced by `to` in the C test data.
fn c_edited(from: &str, to: &str) -> Result<String, String> {
    assert!(C.contains(from), "{from}");
    script_with(&C.replace(from, to), RUST, &PASSED, &summaries())
}

/// The script with `from` replaced by `to` in the Rust test data.
fn rust_edited(from: &str, to: &str) -> Result<String, String> {
    assert!(RUST.contains(from), "{from}");
    script_with(C, &RUST.replace(from, to), &PASSED, &summaries())
}

#[test]
fn decoding_pairs_of_bytes_into_an_array_allocated_before_is_the_fill_loop() {
    let s = script_with(C, RUST, &PASSED, &summaries());
    assert_eq!(s.as_deref(), Ok(SCRIPT.trim_end()));
}

#[test]
fn the_callee_that_moves_the_bstr_says_where_its_view_lies() {
    let s = script_with(C, RUST, &PASSED, &summaries()).unwrap_or_default();
    assert!(s.contains(
        "Equiv.SameBlock [str] r ∧ Equiv.TailAt str s_str r y (Equiv.i32 start).val v_end)"
    ));
    assert_eq!(
        with_tail("have h_x := @f.callee_x\n"),
        "have h_x := @f.callee_x\n"
    );
}

#[test]
fn other_parameters_are_not_this_template() {
    let two = [("talloc_ctx", Passed::Parent), ("hex", Passed::Bstr)];
    let e = script_with(C, RUST, &two, &summaries()).unwrap_err();
    assert!(e.contains("takes a talloc parent, one `bstr`"), "{e}");
}

#[test]
fn a_c_side_of_another_shape_is_not_this_template() {
    let cases = [
        (
            (
                "Talloc.ta_alloc_size talloc_ctx_v t4",
                "Talloc.ta_alloc_size Ptr.null t4",
            ),
            "does not allocate an array",
        ),
        (
            (
                "if !(decide (t9 ≥ (SInt.toU 64 (2 : I32)))) then break",
                "if !(decide (t9 ≥ (SInt.toU 64 (3 : I32)))) then break",
            ),
            "fewer than two bytes",
        ),
        (("        Talloc.ta_free arr_1\n", ""), "only way out"),
        (
            (
                "let t25 : I32 ← SInt.shl a_3 (SInt.toInt (4 : I32))",
                "let t25 : I32 ← SInt.shl a_3 (SInt.toInt (3 : I32))",
            ),
            "store `(a << 4) | b`",
        ),
        (
            ("Mem.storeAgg out_v t29 8", "Mem.storeAgg out_v t18 8"),
            "after the loop",
        ),
        (
            (
                "let mut len_2 : I32 := (0 : I32)",
                "let mut len_2 : I32 := (1 : I32)",
            ),
            "no `int` count from 0",
        ),
    ];
    for ((from, to), why) in cases {
        let e = c_edited(from, to).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    }
}

#[test]
fn a_callee_without_a_theorem_leaves_the_loop_without_a_script() {
    let hs = summaries().into_iter().take(1).collect::<Vec<_>>();
    let e = script_with(C, RUST, &PASSED, &hs).unwrap_err();
    assert!(
        e.contains("no theorem to use as a step for `Misc.Misc.Bstr_c.bstr_splice`"),
        "{e}"
    );
}

#[test]
fn a_port_of_another_shape_is_not_this_template() {
    for (from, to) in [
        ("if i >= 2#usize", "if i >= 3#usize"),
        (
            "let arr1 ← alloc.vec.Vec.push arr i7",
            "let arr1 ← alloc.vec.Vec.extend arr i7",
        ),
        (
            "alloc.vec.Vec.with_capacity Std.U8 i1",
            "alloc.vec.Vec.new Std.U8",
        ),
    ] {
        let e = rust_edited(from, to).unwrap_err();
        assert!(
            e.contains("is not a loop that pushes a byte"),
            "{from}: {e}"
        );
    }
}
