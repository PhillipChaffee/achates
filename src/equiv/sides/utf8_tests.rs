#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::lean;

const C: &str = include_str!("../testdata/utf8_c.lean");
const RUST: &str = include_str!("../testdata/utf8_rust.lean");

const C_NAME: &str = "Misc.Common.Common_c.mp_append_utf8_bstr";
const RUST_NAME: &str = "rmpv_misc.common.mp_append_utf8_bstr";

fn defs(text: &str) -> BTreeMap<String, Def> {
    lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

/// The theorem of `bstr_xappend`, cut short: the template passes its
/// arguments by place.
fn append() -> Summary {
    let text = "/-- doc -/\ntheorem bstr_xappend (m : Achates.Mem) (talloc_ctx : Achates.Ptr) \
                (s : Achates.Ptr) :\n    Equiv.Equal (fun r m' y => Equiv.TaGrown m m' s s)\n      \
                (fun fuel => Misc.Misc.Bstr_c.bstr_xappend fuel talloc_ctx s) m\n      \
                (rmpv_misc.bstr.bstr_xappend s) := by\n  TACTIC\n";
    Summary::of(
        "bstr_xappend",
        text,
        "equiv_alloc [Misc.Misc.Bstr_c.bstr_xappend]".to_owned(),
        vec![],
        "rmpv_misc.bstr.bstr_xappend",
    )
    .expect("a summary")
}

const PASSED: [(&str, Passed); 3] = [
    ("talloc_ctx", Passed::Parent),
    ("buf", Passed::TaBstr),
    ("codepoint", Passed::Scalar),
];

fn contract() -> Vec<(String, String)> {
    vec![(
        "contract_av_log2".to_owned(),
        "rmpv_misc.common.mp_log2".to_owned(),
    )]
}

fn script_with(
    c_text: &str,
    r_text: &str,
    passed: &[(&str, Passed)],
    contracts: &[(String, String)],
    hs: &[Summary],
) -> Result<String, String> {
    let (c_defs, r_defs) = (defs(c_text), defs(r_text));
    let passed: Vec<(String, Passed)> = passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
    let c = c_defs.get(C_NAME).ok_or("no C definition")?;
    script(c, RUST_NAME, &passed, contracts, hs, &r_defs)
}

fn c_edited(from: &str, to: &str) -> Result<String, String> {
    assert!(C.contains(from), "{from}");
    script_with(
        &C.replace(from, to),
        RUST,
        &PASSED,
        &contract(),
        &[append()],
    )
}

#[test]
fn put_utf8_into_a_local_array_appended_is_the_utf8_template() {
    let s = script_with(C, RUST, &PASSED, &contract(), &[append()]).expect("a script");
    assert!(s.starts_with("have h_bstr_xappend "), "{s}");
    assert!(
        s.ends_with(
            "loop_intro [Misc.Common.Common_c.mp_append_utf8_bstr, \
             rmpv_misc.common.mp_append_utf8_bstr] 10\n\
             utf8_append talloc_ctx buf codepoint h_bstr_xappend contract_av_log2 \
             rmpv_misc.common.mp_append_utf8_bstr rmpv_misc.common.mp_append_utf8_bstr_loop \
             rmpv_misc.common.mp_log2"
        ),
        "{s}"
    );
}

#[test]
fn other_parameters_are_not_this_template() {
    let two = [("talloc_ctx", Passed::Parent), ("buf", Passed::TaBstr)];
    let e = script_with(C, RUST, &two, &contract(), &[append()]).unwrap_err();
    assert!(
        e.contains("a talloc parent, a `bstr` whose buffer grows"),
        "{e}"
    );
}

#[test]
fn a_c_side_of_another_shape_is_not_this_template() {
    let cases = [
        (
            ("Mem.alloca 8 1", "Mem.alloca 16 1"),
            "locals are not those",
        ),
        (
            ("SInt.shr (256 : I32)", "SInt.shr (512 : I32)"),
            "not `PUT_UTF8`",
        ),
        (("(UInt.band t26", "(UInt.bor t26"), "not `PUT_UTF8`"),
        (("Ptr.diff output_3", "Ptr.sub output_3"), "not `PUT_UTF8`"),
    ];
    for ((from, to), why) in cases {
        let e = c_edited(from, to).unwrap_err();
        assert!(e.contains(why), "{why}: {e}");
    }
}

#[test]
fn the_callee_and_the_contract_are_the_ones_the_tactic_takes() {
    let e = script_with(C, RUST, &PASSED, &contract(), &[]).unwrap_err();
    assert!(e.contains("one callee with a theorem"), "{e}");
    let mut other = append();
    other.name = "bstr_xappend0".to_owned();
    let e = script_with(C, RUST, &PASSED, &contract(), &[other]).unwrap_err();
    assert!(e.contains("not appended by `bstr_xappend`"), "{e}");
    let e = script_with(C, RUST, &PASSED, &[], &[append()]).unwrap_err();
    assert!(e.contains("no contract gives `av_log2`"), "{e}");
}

#[test]
fn a_port_of_another_shape_is_not_this_template() {
    for (from, to) in [
        ("shift - 6#u32", "shift - 7#u32"),
        (
            "def common.mp_append_utf8_bstr_loop",
            "def common.mp_append_utf8_bstr_loop2",
        ),
    ] {
        assert!(RUST.contains(from), "{from}");
        let r = RUST.replace(from, to);
        let e = script_with(C, &r, &PASSED, &contract(), &[append()]).unwrap_err();
        assert!(e.contains("is not the loop of `PUT_UTF8`"), "{from}: {e}");
    }
}

#[test]
fn the_steps_after_the_loop_are_looked_for_after_it() {
    // The count taken inside the loop too, and no longer after it.
    let diff = "    let t33 : I64 ← Ptr.diff output_3 data_1 1\n";
    assert!(C.contains(diff));
    let moved = C.replace(diff, "").replace(
        "        Mem.store t28 t31\n",
        "        Mem.store t28 t31\n        let t33 : I64 ← Ptr.diff output_3 data_1 1\n",
    );
    let e = script_with(&moved, RUST, &PASSED, &contract(), &[append()]).unwrap_err();
    assert!(e.contains("not `PUT_UTF8`"), "{e}");
}
