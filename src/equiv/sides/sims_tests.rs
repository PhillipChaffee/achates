#![expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::lean;

#[path = "sims_ends_tests.rs"]
mod ends;

#[path = "sims_escape_tests.rs"]
mod escape;

#[path = "sims_guess_tests.rs"]
mod guess_tests;
#[path = "sims_lang_tests.rs"]
mod lang_tests;

#[path = "sims_stolen_tests.rs"]
mod stolen_tests;

#[path = "sims_lists_tests.rs"]
mod lists;

#[path = "sims_match_tests.rs"]
mod parts;
#[path = "sims_text_tests.rs"]
mod text;

#[path = "sims_save_tests.rs"]
mod save;

#[path = "sims_hash_tests.rs"]
mod hash;

#[path = "sims_name_tests.rs"]
mod name;

#[path = "sims_normal_tests.rs"]
mod normal;

#[path = "sims_seed_tests.rs"]
mod seed;

#[path = "sims_split_tests.rs"]
mod split;

#[path = "sims_unescape_tests.rs"]
mod unescape;

#[path = "sims_width_tests.rs"]
mod width;

#[path = "sims_hand_on_tests.rs"]
mod hand_on;

/// The committed C and port of the functions the templates were written
/// for.
const PATH_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Path_utils_c.lean");
const BSTR_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Bstr_c/Part2.lean");
const BSTR3_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Bstr_c/Part3.lean");
const RUST: &str = include_str!("../testdata/MiscRec/RmpvMisc.lean");
const STREAM_RUST: &str = include_str!("../testdata/StreamRec/RmpvStream.lean");

fn defs(text: &str) -> BTreeMap<String, Def> {
    lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

/// A function of the pilot, as a template meets it.
struct Case {
    c_text: &'static str,
    /// The C module and function, and the port's.
    c: &'static str,
    rust: &'static str,
    /// Its parameters, and how each passes.
    passed: &'static [(&'static str, Passed)],
    /// The functions it calls, in order, each with the binders after `m`
    /// and the end of the relation of its theorem.
    callees: &'static [(&'static str, &'static str, &'static str)],
    statics: &'static [&'static str],
    /// The string literals the C side names, in the order of their names.
    texts: &'static [&'static str],
}

const FIND: (&str, &str, &str) = (
    "bstrrchr",
    "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) (c : Achates.I32)",
    "y = (Equiv.i32 r)",
);
const SPLICE: (&str, &str, &str) = (
    "bstr_splice",
    "(str : Achates.Agg) (s_str : T) (h_str : Equiv.IsBstr m str s_str) \
     (start : Achates.I32) (v_end : Achates.I32)",
    "Equiv.IsBstr m' r y",
);
const BSTR0: (&str, &str, &str) = (
    "bstr0",
    "(s : Achates.Ptr) (s_s : T) (h_s : Equiv.IsCStr m s s_s)",
    "Equiv.IsBstr m' r y",
);

const AFTER_LAST: Case = Case {
    c_text: PATH_C,
    c: "Misc.Misc.Path_utils_c.mp_basename_bstr",
    rust: "rmpv_misc.path_utils.mp_basename_bstr",
    passed: &[("path", Passed::Bstr)],
    callees: &[FIND, SPLICE],
    statics: &[],
    texts: &[],
};
const START_OF: Case = Case {
    c_text: PATH_C,
    c: "Misc.Misc.Path_utils_c.mp_basename",
    rust: "rmpv_misc.path_utils.mp_basename",
    passed: &[("path", Passed::CStr)],
    callees: &[
        BSTR0,
        (
            "mp_basename_bstr",
            "(path : Achates.Agg) (s_path : T) (h_path : Equiv.IsBstr m path s_path)",
            "Equiv.IsBstr m' r y",
        ),
    ],
    statics: &[],
    texts: &[],
};
const MEASURED: Case = Case {
    c_text: PATH_C,
    c: "Misc.Misc.Path_utils_c.mp_dirname",
    rust: "rmpv_misc.path_utils.mp_dirname",
    passed: &[("path", Passed::CStr)],
    callees: &[
        (
            "mp_basename",
            "(path : Achates.Ptr) (s_path : T) (h_path : Equiv.IsCStr m path s_path)",
            "Equiv.CTail path s_path r y",
        ),
        BSTR0,
    ],
    statics: &["Misc.Statics.str_136"],
    texts: &[],
};
const DIRECTORIES: Case = Case {
    c_text: PATH_C,
    c: "Misc.Misc.Path_utils_c.mp_mkdirp",
    rust: "rmpv_misc.path_utils.mp_mkdirp",
    passed: &[("dir", Passed::CStr)],
    callees: &[(
        "mp_path_exists",
        "(path : Achates.Ptr) (s_path : T) (h_path : Equiv.IsCStr m path s_path)",
        "y.1 = r",
    )],
    statics: &[],
    texts: &[],
};
const DECODE: (&str, &str, &str) = (
    "bstr_decode_utf8",
    "(s : Achates.Agg) (s_s : T) (h_s : Equiv.IsBstr m s s_s) (out_next : Achates.Ptr) \
     (h_out_next : Equiv.BstrSlot m out_next)",
    "(0 ≤ Achates.SInt.toInt r → Equiv.BstrIn m' out_next y.2)",
);
const VALIDATED: Case = Case {
    c_text: BSTR_C,
    c: "Misc.Misc.Bstr_c.bstr_validate_utf8",
    rust: "rmpv_misc.bstr.bstr_validate_utf8",
    passed: &[("s", Passed::Bstr)],
    callees: &[
        DECODE,
        (
            "bstr_parse_utf8_code_length",
            "(b : Achates.U8)",
            "y = i32 r",
        ),
    ],
    statics: &[],
    texts: &[],
};

const FILLED: Case = Case {
    c_text: BSTR3_C,
    c: "Misc.Misc.Bstr_c.bstr_sanitize_utf8_latin1",
    rust: "rmpv_misc.bstr.bstr_sanitize_utf8_latin1",
    passed: &[("talloc_ctx", Passed::Parent), ("s", Passed::Bstr)],
    callees: &[
        DECODE,
        (
            "bstr_xappend",
            "(talloc_ctx : Achates.Ptr) (s : Achates.Ptr) (q_s : Achates.Ptr) (v_s : V) \
             (h_s : Equiv.TaBstr m s q_s v_s.val) (append : Achates.Agg) (s_append : T) \
             (h_append : Equiv.IsBstr m append s_append)",
            "Equiv.TaGrown m m' s q_s",
        ),
        (
            "mp_append_utf8_bstr",
            "(talloc_ctx : Achates.Ptr) (buf : Achates.Ptr) (q_buf : Achates.Ptr) (v_buf : V) \
             (h_buf : Equiv.TaBstr m buf q_buf v_buf.val) (codepoint : Achates.U32)",
            "Equiv.TaGrown m m' buf q_buf",
        ),
    ],
    statics: &[],
    texts: &[],
};

/// [`summary_of`] for a callee whose port the script does not name.
fn summary(h: &(&str, &str, &str)) -> Summary {
    summary_of(h, &BTreeMap::new())
}

/// The theorem `name`, cut short: the templates pass its arguments by
/// place. The port's function is the one of `r_defs` with that name.
fn summary_of(
    &(name, binders, relation): &(&str, &str, &str),
    r_defs: &BTreeMap<String, Def>,
) -> Summary {
    let own = format!(".{name}");
    let rust = r_defs.keys().find(|n| n.ends_with(&own));
    let rust = rust.map_or(name, String::as_str);
    let text = format!(
        "/-- doc -/\ntheorem {name} (m : Achates.Mem) {binders} :\n    Equiv.Equal (fun r m' y => \
         Equiv.Unchanged m m' ∧ {relation})\n      (fun fuel => C.{name} fuel) m\n      \
         (R.{name}) := by\n  TACTIC\n"
    );
    Summary::of(name, &text, "its_proof".to_owned(), vec![], rust).expect("a summary")
}

/// The script of the case with its C and port edited.
fn edited(case: &Case, c: impl Fn(&str) -> String, r: impl Fn(&str) -> String) -> Option<String> {
    let port = if case.rust.starts_with("rmpv_stream.") {
        STREAM_RUST
    } else {
        RUST
    };
    let (c_defs, r_defs) = (defs(&c(case.c_text)), defs(&r(port)));
    let passed: Vec<(String, Passed)> = case
        .passed
        .iter()
        .map(|(n, p)| ((*n).to_owned(), *p))
        .collect();
    let c_def = c_defs.get(case.c)?;
    let t = template(c_def, &passed)?;
    let callees: Vec<Summary> = case
        .callees
        .iter()
        .map(|h| summary_of(h, &r_defs))
        .collect();
    let unfolded = t.unfolded(calls::missing(c_def, &callees, &c_defs))?;
    let statics: Vec<String> = case.statics.iter().map(|s| (*s).to_owned()).collect();
    let site = Site {
        c_def,
        passed: &passed,
        callees: &callees,
        unfolded: &unfolded,
        rust: case.rust,
        r_defs: &r_defs,
        tables: &BTreeMap::new(),
        init: "Misc.Statics.init",
        host: &[
            ("mkdir", "mkdir"),
            ("av_random_bytes", "randomBytes"),
            ("random_errno", "WithErrno.randomBytes"),
            ("errno", "errnoLocation"),
            ("set_errno", "errnoSet"),
            ("open", "WithErrno.«open»"),
            ("fdopen", "Files.fdopen"),
            ("fwrite", "Files.fwrite"),
            ("fclose", "Files.fclose"),
            ("close", "Files.close"),
            ("rename", "Files.rename"),
            ("unlink", "Files.unlink"),
            ("fstatfs", "fstatfs"),
            ("protocols", "strList"),
            ("mp_msg", "mpMsg"),
            ("getcwd", "WithErrno.getcwd"),
            ("getenv", "WithErrno.getenv"),
            ("realpath", "Files.realpath"),
            ("stat", "WithErrno.stat"),
        ]
        .map(|(n, of)| (format!("contract_{n}"), format!("Equiv.Host.{of}"))),
        contracts: &[
            (
                "contract_mp_tprintf_buf",
                "rmpv_misc.io_utils.mkostemps_name",
            ),
            (
                "contract_strcasecmp",
                "rmpv_stream.rmpv_misc.clib.strcasecmp",
            ),
        ]
        .map(|(n, of)| (n.to_owned(), of.to_owned())),
        libc: &[
            ("ta_asprintf", "taAsprintf"),
            ("vsnprintf", "vsnprintf"),
            ("av_hash_alloc", "hashAlloc"),
            ("av_hash_get_size", "hashGetSize"),
            ("av_hash_init", "hashInit"),
            ("av_hash_update", "hashUpdate"),
            ("av_hash_final", "hashFinal"),
            ("av_hash_freep", "hashFreep"),
            ("ta_talloc_strdup_append_buffer", "strdupAppendBuffer"),
            ("ta_talloc_strndup_append_buffer", "strndupAppendBuffer"),
        ]
        .map(|(n, of)| (format!("contract_{n}"), format!("Equiv.Contract.{of}"))),
        statics: &statics,
        moved: false,
        texts: &case
            .texts
            .iter()
            .map(|n| ((*n).to_owned(), b"hi".to_vec()))
            .collect::<Vec<_>>(),
        guess: (t.module == guess::MODULE).then(|| {
            let step = |name| summary_of(&(name, "(s : Achates.Agg)", "y = r"), &r_defs);
            guess::Guess {
                test: step("bstr_startswith0"),
                tables: String::new(),
                first: "LOOKUP".to_owned(),
                valid: (!case.callees.iter().any(|c| c.0 == "bstr_validate_utf8"))
                    .then(|| step("bstr_validate_utf8")),
            }
        }),
    };
    script(t, &site)
}

fn of(case: &Case) -> String {
    edited(case, str::to_owned, str::to_owned).expect("a script")
}

/// `text` with one `from` made `to`.
fn with(from: &'static str, to: &'static str) -> impl Fn(&str) -> String {
    move |text| {
        assert!(text.contains(from), "{from}");
        text.replace(from, to)
    }
}

#[test]
fn each_template_takes_the_function_it_was_written_for() {
    let cases = [
        (
            &AFTER_LAST,
            "sim_after_last h_path s_path find h_bstrrchr cut h_bstr_splice port \
             rmpv_misc.path_utils.mp_basename_bstr",
        ),
        (
            &START_OF,
            "sim_start_of h_path view h_bstr0 tail h_mp_basename_bstr port \
             rmpv_misc.path_utils.mp_basename",
        ),
        (
            &MEASURED,
            "static_strings [Misc.Statics.str_136, rmpv_misc.path_utils.mp_dirname]\n\
             sim_measured h_path s_path h_path_short tail h_mp_basename view h_bstr0 port \
             rmpv_misc.path_utils.mp_dirname literal rmpv_misc.path_utils.DOT",
        ),
        (
            &DIRECTORIES,
            "sim_mkdirs h_dir s_dir short h_dir_small parents h_parents exists h_mp_path_exists \
             mkdir contract_mkdir port rmpv_misc.path_utils.mp_mkdirp \
             loop rmpv_misc.path_utils.mp_mkdirp_loop",
        ),
        (
            &VALIDATED,
            "sim_validate h_s s_s decode h_bstr_decode_utf8 length h_bstr_parse_utf8_code_length \
             port rmpv_misc.bstr.bstr_validate_utf8_loop cutoff rmpv_misc.bstr.validate_cutoff_loop",
        ),
        (
            &FILLED,
            "sim_fill h_s s_s short h_s_small parent talloc_ctx h_talloc_ctx parents h_parents \
             statics h_statics mem m arg s decode h_bstr_decode_utf8 append h_bstr_xappend put \
             h_mp_append_utf8_bstr port rmpv_misc.bstr.bstr_sanitize_utf8_latin1 \
             loop rmpv_misc.bstr.bstr_sanitize_utf8_latin1_loop",
        ),
    ];
    for (case, end) in cases {
        let s = of(case);
        assert!(s.ends_with(&format!("\n{end}")), "{s}");
        for (name, ..) in case.callees {
            assert!(s.contains(&format!("have h_{name} ")), "{s}");
        }
    }
}

#[test]
fn the_callees_theorems_say_where_the_views_they_return_lie() {
    let cut = of(&AFTER_LAST);
    assert!(
        cut.contains(
            "Equiv.SameBlock [str] r ∧ Equiv.TailAt str s_str r y (Equiv.i32 start).val v_end)"
        ),
        "{cut}"
    );
    let start = of(&START_OF);
    assert!(start.contains("Equiv.PtrBlock [s] r)"), "{start}");
    assert!(
        start.contains("Equiv.SameBlock [path] r ∧ Equiv.TailIn path s_path r y)"),
        "{start}"
    );
    let next = of(&VALIDATED);
    assert!(
        next.contains("Equiv.BstrIn m' out_next y.2 ∧ Equiv.SlotView m' out_next [s])"),
        "{next}"
    );
    // A function that keeps a pointer into its argument's bytes is also
    // told where the view ends.
    let filled = of(&FILLED);
    assert!(
        filled.contains(
            "Equiv.BstrIn m' out_next y.2 ∧ Equiv.SlotView m' out_next [s] ∧ \
             Equiv.SlotEnds m' out_next s)"
        ),
        "{filled}"
    );
}

#[test]
fn a_c_side_with_another_operation_is_no_template_s() {
    let cases = [
        (&AFTER_LAST, "SInt.add t6", "SInt.sub t6"),
        (&AFTER_LAST, "(decide (t3 < (0", "(decide (t3 > (0"),
        (&START_OF, "Agg.get Ptr t2 0", "Mem.load Ptr path_v"),
        (&MEASURED, "Ptr.diff t1 path_v 1", "Ptr.add t1 path_v 1"),
        // The `/` not written back; the copy not freed.
        (&DIRECTORIES, "      Mem.store t7 t9\n", ""),
        (&DIRECTORIES, "  Talloc.ta_free path_1\n", ""),
        (
            &VALIDATED,
            "(decide (n_3 < bytes_2))",
            "(decide (n_3 ≤ bytes_2))",
        ),
        (&VALIDATED, "if j19 then break", "if j19 then"),
        // The two pointers tested the other way.
        (&FILLED, "Ptr.ne first_ok_3 t24", "Ptr.eq first_ok_3 t24"),
    ];
    for (case, from, to) in cases {
        assert_eq!(edited(case, with(from, to), str::to_owned), None, "{from}");
    }
    // The same operations on an argument that passes another way.
    let other = Case {
        passed: &[("path", Passed::CStr)],
        ..AFTER_LAST
    };
    assert_eq!(edited(&other, str::to_owned, str::to_owned), None);
}

#[test]
fn a_port_without_the_part_a_template_names_is_no_template_s() {
    let cases = [
        (&MEASURED, "def path_utils.DOT :", "def path_utils.DASH :"),
        (
            &DIRECTORIES,
            "def path_utils.mp_mkdirp_loop",
            "def path_utils.mp_mkdirp_loop2",
        ),
        (
            &VALIDATED,
            "def bstr.validate_cutoff_loop",
            "def bstr.validate_cutoff_loop2",
        ),
        (
            &FILLED,
            "def bstr.bstr_sanitize_utf8_latin1_loop",
            "def bstr.bstr_sanitize_utf8_latin1_loop2",
        ),
    ];
    for (case, from, to) in cases {
        assert_eq!(edited(case, str::to_owned, with(from, to)), None, "{from}");
    }
}

#[test]
fn a_body_is_read_as_its_operations_in_order() {
    let body = "  let p ← Mem.alloca 16 8\n  let r : I32 ← (do\n    let mut n : I32 := (1 : I32)\n    \
                for _ in Fuel.mk fuel do\n      if !(decide (n < b)) then break\n      \
                for _ in Once.mk do\n        if (t != 0) then\n          break\n        else\n          \
                n := t1\n      ok := (decide (t10 ≥ n))\n      let t : I32 ← A.f_c.g fuel n\n      \
                Mem.store p t\n    return n\n    : M I32)\n  Mem.popFrame [p]\n  pure r\n\nmutual\n\nend\n";
    assert_eq!(
        ops(body).join(" "),
        "Mem.alloca do let loop break-if< once if!= break else set set≥ call Mem.store return \
         Mem.popFrame pure"
    );
}

/// The theorem of `name`, a function of the port's crate `root`, with a
/// contract about `log`.
fn copied(root: &str, name: &str, log: &str) -> Summary {
    let text = format!(
        "/-- doc -/\ntheorem {name} (m : Achates.Mem) (contract_log : C {log}) :\n    \
         Equiv.Equal (fun r m' y => True)\n      (fun fuel => C.{name} fuel) m\n      \
         ({root}.{name}) := by\n  TACTIC\n"
    );
    let rust = format!("{root}.{name}");
    Summary::of(name, &text, "its_proof".to_owned(), vec![], &rust).expect("a summary")
}

#[test]
fn a_copy_of_a_function_proved_in_the_first_selection_is_proved_about_that_copy() {
    let r_defs = BTreeMap::new();
    let log = "rmpv_stream.rmpv_misc.log";
    let callees = [
        copied("rmpv_stream.rmpv_misc", "put", log),
        copied("rmpv_stream.rmpv_misc", "get", "its.own"),
        copied("rmpv_stream.stream", "read", "its.own"),
    ];
    let contracts = [("contract_log".to_owned(), log.to_owned())];
    let c_defs = defs(PATH_C);
    let mut site = Site {
        c_def: &c_defs["Misc.Misc.Path_utils_c.mp_basename"],
        passed: &[],
        callees: &callees,
        unfolded: &[],
        rust: "rmpv_stream.rmpv_misc.fill",
        r_defs: &r_defs,
        tables: &BTreeMap::new(),
        init: "Stream.Statics.init",
        host: &[],
        contracts: &contracts,
        libc: &[],
        statics: &[],
        moved: true,
        texts: &[],
        guess: None,
    };
    let tactic = "sim_fill h_put port rmpv_stream.rmpv_misc.fill";
    let same = |f: &str| {
        format!("show @rmpv_stream.rmpv_misc.{f} = @rmpv_misc.{f} by with_unfolding_all rfl")
    };
    // `read` is the selection's own: its theorem stays as it is.
    let want = format!(
        "rw [{}, {}] at h_put\nrw [{}] at h_get\nrw [{}] at contract_log\nrw [{}]\n\
         sim_fill h_put port rmpv_misc.fill",
        same("put"),
        same("log"),
        same("get"),
        same("log"),
        same("fill"),
    );
    assert_eq!(site.placed(tactic), want);
    // A function the first selection has no theorem of.
    site.moved = false;
    assert_eq!(site.placed(tactic), tactic);
    // A name with no crate inside a crate has nothing to move to.
    site.moved = true;
    site.rust = "fill";
    assert_eq!(site.placed("sim_fill"), "sim_fill");
}
