use super::super::unescape::{WORK, restated, with_moved};
use super::*;

const COMMON_C: &str = include_str!("../../../pilot/misc/Misc/Common/Common_c/Part3.lean");

const PASSED: &[(&str, Passed)] = &[
    ("talloc_ctx", Passed::Parent),
    ("dst", Passed::TaBstr),
    ("src", Passed::BstrRef),
];
const APPEND: (&str, &str, &str) = (
    "bstr_xappend",
    "(talloc_ctx : Achates.Ptr) (s : Achates.Ptr) (append : Achates.Agg) (s_append : T) \
     (h_append_small : s_append.length < Equiv.allocBound)",
    "Equiv.TaGrown m m' s q_s",
);
const AROUND: Case = Case {
    c_text: COMMON_C,
    c: "Misc.Common.Common_c.mp_append_escaped_string",
    rust: "rmpv_misc.common.mp_append_escaped_string",
    passed: PASSED,
    callees: &[
        (
            "mp_append_escaped_string_noalloc",
            "(dst : Achates.Ptr)",
            "Equiv.TaGrownIn m m' dst q_dst [(src, 16)]",
        ),
        APPEND,
    ],
    statics: &[],
    texts: 0,
};
const ESCAPE: (&str, &str, &str) = (
    "mp_parse_escape",
    "(dst : Achates.Ptr) (code : Achates.Ptr)",
    "Equiv.TaGrownIn m m' dst q_dst [(code, 16)] ∧ y.1.1 = r ∧ Equiv.BstrIn m' code y.1.2 ∧ \
     ∃ q', Equiv.TaBstr m' dst q' y.2.val",
);

#[test]
fn the_template_takes_the_function_around_the_work() {
    let s = of(&AROUND);
    let end = "sim_unescaped h_dst fits h_dst_fits short h_dst_short room h_dst_room heap \
               h_dst_heap beside h_dst_ctx held h_dst_held code h_src apart h_dst_src moved \
               h_src_heap parent h_talloc_ctx statics h_statics Misc.Statics.init work \
               h_mp_append_escaped_string_noalloc xappend h_bstr_xappend";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The copy is of all the bytes the port returned.
    assert!(
        s.contains("(h_append_small : s_append.length < 2 * Equiv.allocBound)"),
        "{s}"
    );
}

#[test]
fn another_c_side_is_not_the_template_s() {
    let cases = [
        // The view kept, not copied; the two pointers tested the other way.
        ("        Mem.storeAgg res_1 t7 8\n", ""),
        ("Ptr.eq t3 t4", "Ptr.ne t3 t4"),
        // The work's result not looked at.
        ("    if t1 then\n      let t2", "    let t2"),
    ];
    for (from, to) in cases {
        assert_eq!(
            edited(&AROUND, with(from, to), str::to_owned),
            None,
            "{from}"
        );
    }
}

/// The script of the work with its C edited; none where it is another
/// function's.
fn work(c: impl Fn(&str) -> String, r: impl Fn(&str) -> String) -> Option<String> {
    let (c_defs, r_defs) = (defs(&c(COMMON_C)), defs(&r(RUST)));
    let passed: Vec<(String, Passed)> = PASSED.iter().map(|(n, p)| ((*n).into(), *p)).collect();
    let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
    let d = c_defs.get("Misc.Common.Common_c.mp_append_escaped_string_noalloc")?;
    if !WORK.takes.takes(&kinds, &ops(&d.body)) {
        return None;
    }
    let cut = ("bstr_cut", SPLICE.1, SPLICE.2);
    let callees: Vec<Summary> = [cut, SPLICE, APPEND, ESCAPE]
        .iter()
        .map(|c| with_moved(summary(c)))
        .collect();
    let site = Site {
        c_def: d,
        passed: &passed,
        callees: &callees,
        unfolded: &[],
        rust: AROUND.rust,
        r_defs: &r_defs,
        tables: &BTreeMap::new(),
        init: "Misc.Statics.init",
        host: &[],
        contracts: &[],
        libc: &[],
        statics: &[],
        moved: false,
        texts: &[],
        guess: None,
    };
    script(&WORK, &site)
}

#[test]
fn the_work_is_a_loop_over_a_copy_of_the_bstr() {
    let s = work(str::to_owned, str::to_owned).expect("a script");
    let end = "sim_unescape h_dst buffer dst q_dst v_dst fits h_dst_fits room h_dst_room heap \
               h_dst_heap beside h_dst_ctx held h_dst_held code h_src s_src apart h_dst_src moved \
               h_src_heap parent h_talloc_ctx talloc_ctx statics h_statics Misc.Statics.init mem m \
               cut h_bstr_cut splice h_bstr_splice xappend h_bstr_xappend C.bstr_xappend escape \
               h_mp_parse_escape port rmpv_misc.common.mp_append_escaped_string loop \
               rmpv_misc.common.mp_append_escaped_string_loop";
    assert!(s.ends_with(&format!("\n{end}")), "{s}");
    // The copy stays in its block, so the caller's `struct bstr` does.
    assert!(
        s.contains("Equiv.BstrIn m' code y.1.2 ∧ Equiv.SlotSame m m' code ∧ ∃ q'"),
        "{s}"
    );
    // A loop that goes on past an escape that is none, and a port whose loop
    // is not a function of its own.
    let past = with("              j33 := true\n", "");
    assert_eq!(work(past, str::to_owned), None);
    let no_loop = with(
        "def common.mp_append_escaped_string_loop",
        "def common.mp_append_escaped_string_loop2",
    );
    assert_eq!(work(str::to_owned, no_loop), None);
}

#[test]
fn the_work_s_theorem_is_its_caller_s_with_two_facts_more() {
    let text = "theorem f [Achates.Adjacency] (m : M) :\n    Equiv.Equal (fun r m' y => \
                Equiv.TaGrownIn m m' dst q_dst [(src, 16)] ∧ P ∧ ∃ q', Equiv.TaBstr m' dst q' y.2)\n      \
                (fun fuel => C.f fuel dst src) m\n      (R.f) := by\n  TACTIC\n";
    assert_eq!(
        restated(text, "C.f", "C.g").as_deref(),
        Some(
            "theorem f (m : M) :\n    Equiv.Equal (fun r m' y => \
             Equiv.TaGrownIn m m' dst q_dst [(src, 16)] ∧ Equiv.SlotSame m m' src ∧ P ∧ \
             ∃ q', (r = true → q' ≠ Achates.Ptr.null) ∧ Equiv.TaBstr m' dst q' y.2)\n      \
             (fun fuel => C.g fuel dst src) m\n      (R.f) := by\n  TACTIC\n"
        )
    );
    // The statement of another call, or without the buffer given back.
    assert_eq!(restated(text, "C.h", "C.g"), None);
    assert_eq!(restated(&text.replace("∃ q', ", ""), "C.f", "C.g"), None);
}
