//! `achates check` on `tests/fixtures/check.c`: a correct function agrees
//! and its planted bugs are caught, a deliberately wrong emitted definition
//! disagrees on a named input, an unsupported parameter type is reported
//! with its reason, and a function whose only mutant is equivalent is not
//! called sensitive.

#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use anyhow::{Context as _, Result};

use crate::check::{self, FnResult, Options, Report, Status};
use crate::compdb;

/// The files of a fixture: (path in its directory, text). The first is
/// the one compiled.
pub(super) type Files = [(&'static str, &'static str)];

const CHECK: &Files = &[("check.c", include_str!("../../tests/fixtures/check.c"))];

/// A function per kind of parameter and result, with stand-ins for mpv's
/// `bstr` and `ta` headers.
const SHAPES: &Files = &[
    (
        "shapes.c",
        include_str!("../../tests/fixtures/check_shapes/shapes.c"),
    ),
    (
        "misc/bstr.h",
        include_str!("../../tests/fixtures/check_shapes/misc/bstr.h"),
    ),
    (
        "ta/ta.h",
        include_str!("../../tests/fixtures/check_shapes/ta/ta.h"),
    ),
];

fn fixture_dir(tag: &str, files: &Files, given: &[&str]) -> Result<PathBuf> {
    let dir = std::env::temp_dir().join(format!("achates-check-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (name, text) in files {
        let path = dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(path, text)?;
    }
    let units: Vec<String> = files
        .first()
        .map(|f| f.0)
        .iter()
        .chain(given)
        .map(|file| {
            format!(
                r#"{{"directory": "{}", "file": "{file}", "command": "cc -std=c11 -O1 -I. -c {file}"}}"#,
                dir.display()
            )
        })
        .collect();
    std::fs::write(
        dir.join("compile_commands.json"),
        format!("[{}]", units.join(", ")),
    )?;
    Ok(dir)
}

pub(super) fn run(
    tag: &str,
    files: &Files,
    functions: &[&str],
    count: usize,
    tamper: Option<&check::Tamper>,
) -> Result<Report, String> {
    run_with(tag, files, &[], functions, count, tamper)
}

/// Runs the check on the first of `files`, with the files `given` emitted
/// beside it and not checked.
pub(super) fn run_with(
    tag: &str,
    files: &Files,
    given: &[&str],
    functions: &[&str],
    count: usize,
    tamper: Option<&check::Tamper>,
) -> Result<Report, String> {
    run_files(tag, files, &[], given, functions, count, tamper)
}

/// Runs the check on the first of `files` and the files `more`, with the
/// files `given` emitted beside them and not checked.
pub(super) fn run_files(
    tag: &str,
    files: &Files,
    more: &[&str],
    given: &[&str],
    functions: &[&str],
    count: usize,
    tamper: Option<&check::Tamper>,
) -> Result<Report, String> {
    let go = || -> Result<Report> {
        let units: Vec<&str> = more.iter().chain(given).copied().collect();
        let dir = fixture_dir(tag, files, &units)?;
        let entries = compdb::load(&dir.join("compile_commands.json"))?;
        let mut picked = compdb::select(&entries, files.first().map_or("", |f| f.0))?;
        for m in more {
            picked.extend(compdb::select(&entries, m)?);
        }
        let mut beside = Vec::new();
        for g in given {
            for e in compdb::select(&entries, g)? {
                beside.push(e.path.clone());
                picked.push(e);
            }
        }
        let opts = Options {
            name: "Fix".into(),
            runtime: Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"),
            work: dir.join("work"),
            functions: functions.iter().map(|f| (*f).to_owned()).collect(),
            count,
            seed: 1,
            mutants: 24,
            jobs: 2,
            cflags_file: None,
            // A fixture that needs more than its one file names it here.
            link_file: Some(dir.join("link.rsp")).filter(|p| p.exists()),
            given: beside,
        };
        let r = check::run(&picked, &opts, tamper);
        let _ = std::fs::remove_dir_all(&dir);
        r
    };
    go().map_err(|e| format!("{e:#}"))
}

fn honest() -> &'static Report {
    static RUN: OnceLock<Result<Report, String>> = OnceLock::new();
    let all = [
        "clamp_add",
        "twice",
        "count_a",
        "order",
        "same",
        "via_union",
        "half",
        "format_sum",
        "vformat_sum",
        "list_chars",
        "scan_into",
        "follows",
    ];
    match RUN.get_or_init(|| run("honest", CHECK, &all, 400, None)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    }
}

pub(super) fn result<'a>(r: &'a Report, name: &str) -> &'a FnResult {
    r.functions
        .iter()
        .find(|f| f.function == name)
        .unwrap_or_else(|| panic!("{name} missing from the report:\n{}", r.summary()))
}

#[test]
fn a_correct_function_agrees_and_catches_its_mutants() {
    let r = honest();
    for name in ["clamp_add", "twice", "count_a", "order"] {
        let f = result(r, name);
        assert_eq!(
            f.status,
            Status::CheckedSensitive,
            "{name}:\n{}",
            r.summary()
        );
        assert_eq!(f.disagreements, 0);
        assert!(f.compared > 0);
        let m = f.mutants.as_ref().expect("mutants were run");
        assert!(m.caught > 0 && m.caught <= m.compiled && m.compiled <= m.generated);
        assert_eq!(m.survivors.len(), m.compiled - m.caught);
    }
}

#[test]
fn printf_arguments_and_string_lists_are_checked() {
    let r = honest();
    for name in ["format_sum", "vformat_sum", "list_chars"] {
        let f = result(r, name);
        assert_eq!(
            f.status,
            Status::CheckedSensitive,
            "{name}:\n{}",
            r.summary()
        );
        assert_eq!(f.disagreements, 0);
        assert!(f.compared > f.inputs / 2, "{name}: {f:?}");
    }
}

#[test]
fn scanf_arguments_are_checked() {
    let f = result(honest(), "scan_into");
    assert!(
        matches!(
            f.status,
            Status::CheckedSensitive | Status::CheckedNotShownSensitive
        ),
        "{f:?}"
    );
    assert_eq!(f.disagreements, 0);
    assert!(f.compared > f.inputs / 2, "{f:?}");
}

#[test]
fn undefined_inputs_are_counted_and_not_compared() {
    let r = honest();
    // `x / 2 * 4` overflows for large `x`; a null `p` is dereferenced.
    for name in ["twice", "order"] {
        let f = result(r, name);
        assert!(f.undefined > 0, "{name}");
        assert_eq!(f.compared + f.undefined + f.aborts, f.inputs, "{name}");
    }
}

#[test]
fn a_failed_assertion_must_abort_the_compiled_c_too() {
    let f = result(honest(), "half");
    assert_eq!(f.status, Status::CheckedSensitive, "{f:?}");
    assert!(f.aborts > 0 && f.compared > 0, "{f:?}");
}

#[test]
fn a_comparison_the_layout_decides_agrees_with_either_answer() {
    let f = result(honest(), "follows");
    assert_eq!(f.disagreements, 0, "{f:?}");
    // Every input with a string `a` asks whether its end meets `b`; the
    // model answers both ways, and the compiled C one of them.
    assert!(f.layout_dependent > 0 && f.compared > 0, "{f:?}");
    assert_eq!(f.status, Status::CheckedSensitive, "{f:?}");
    // A mutant counts as caught only if C disagrees with both answers.
    // Comparing `a + n + 2` instead leaves the C's answer "not adjacent",
    // which the model allows: it survives.
    let m = f.mutants.as_ref().expect("mutants were run");
    assert!(m.caught > 0, "{m:?}");
    assert!(
        m.survivors
            .iter()
            .any(|s| s.operator == "constant" && s.before == "1" && s.after == "2"),
        "{m:?}"
    );
}

#[test]
fn an_equivalent_mutant_is_not_evidence_of_sensitivity() {
    let f = result(honest(), "same");
    assert_eq!(f.status, Status::CheckedNotShownSensitive);
    let m = f.mutants.as_ref().expect("mutants were run");
    assert_eq!((m.generated, m.caught), (1, 0));
    assert_eq!(
        m.survivors.first().map(|s| s.before.as_str()),
        Some("y = x;")
    );
}

#[test]
fn an_unsupported_parameter_is_not_checkable_with_its_reason() {
    let f = result(honest(), "via_union");
    assert_eq!(f.status, Status::NotCheckable);
    assert_eq!(
        f.reasons,
        vec!["parameter type: union u: a union".to_owned()]
    );
    assert_eq!(f.inputs, 0);
}

#[test]
fn a_corrupted_definition_disagrees_on_a_reported_input() {
    let tamper = |dir: &Path| -> Result<()> {
        let path = dir.join("Fix/Check_c.lean");
        let text = std::fs::read_to_string(&path).context("reading the emitted fixture")?;
        let wrong = "SInt.mul t1 (5 : I32)";
        let fixed = text.replacen("SInt.mul t1 (4 : I32)", wrong, 1);
        anyhow::ensure!(
            fixed.contains(wrong),
            "the definition of `twice` changed shape"
        );
        std::fs::write(&path, fixed).context("writing the corrupted fixture")
    };
    let r = match run("tampered", CHECK, &["twice"], 400, Some(&tamper)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, "twice");
    assert_eq!(f.status, Status::Disagrees, "{}", r.summary());
    assert!(r.any_disagreement());
    let d = f.first.as_ref().expect("the first disagreement is kept");
    // The input is the one argument; the C result is twice the Lean one's
    // four-fifths, so the two lines differ in `ret` only.
    let x: i64 = d.input.parse().expect("one integer argument");
    let c_ret = x / 2 * 4;
    assert_eq!(d.c, format!("ok ret={c_ret}"));
    assert_eq!(d.lean, format!("ok ret={}", x / 2 * 5));
    assert!(
        f.mutants.is_none(),
        "no mutants are tried once the original disagrees"
    );
}

#[test]
fn many_calls_do_not_make_the_model_quadratic() {
    // Before `Mem.alloc` stopped copying the block array, the 90,000 calls
    // took about 14 s per input; now they take well under one. Only the
    // model's run is timed: the C compiler and the planted bugs take longer
    // than it does, and longer still beside the other tests.
    let r = match run("calls", CHECK, &["many_calls"], 2, None) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, "many_calls");
    assert_eq!(f.compared, 2, "{}", r.summary());
    assert!(f.lean_seconds < 10.0, "{} s", f.lean_seconds);
}

fn shapes() -> &'static Report {
    static RUN: OnceLock<Result<Report, String>> = OnceLock::new();
    match RUN.get_or_init(|| run("shapes", SHAPES, &[], 100, None)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    }
}

const SUPPORTED: [&str; 23] = [
    "mode_level",
    "bstr_size",
    "bstr_rest",
    "c_length",
    "after_first",
    "pair_sum",
    "pair_set",
    "read_through",
    "next_color",
    "half",
    "scaled",
    "both",
    "widen",
    "count_strings",
    "skip_spaces",
    "clear_slot",
    "no_object",
    "new_block",
    "block_via",
    // A `void *` is a byte buffer; a pointer the check has no object for,
    // as a member or to a record the file only declares, is null.
    "raw_pointer",
    "void_record",
    "held",
    "opaque_null",
];

const REFUSED: [(&str, &str); 12] = [
    ("pick_fn", "result type: a function pointer"),
    ("make_num", "result type: union num: a union"),
    (
        "nest_first",
        "parameter type: struct nest: member `ps` is array<struct pair; 2>: an array whose elements are not scalars",
    ),
    (
        "anon_a",
        "parameter type: struct anon: has an anonymous member or a bit-field",
    ),
    (
        "atom_read",
        "parameter type: a pointer to struct atom: member `a` is an atomic member",
    ),
    (
        "list_first",
        "variadic arguments: the check makes them only for a format just before `...` or a `va_list` that reaches vsnprintf or vsscanf",
    ),
    ("union_value", "parameter type: union num: a union"),
    ("call_it", "parameter type: a function pointer"),
    (
        "bytes_first",
        "parameter type: ptr<unsigned char:u8>: a pointer to bytes without an evident length",
    ),
    (
        "indexed",
        "parameter type: ptr<int:i32>: a pointer used as an array without an evident length",
    ),
    (
        "pass_on",
        "parameter type: ptr<ptr<int:i32>>: a pointer to a pointer that the function reads or passes on",
    ),
    (
        "flag_on",
        "parameter type: struct flags: has an anonymous member or a bit-field",
    ),
];

#[test]
fn each_supported_shape_of_argument_gets_inputs() {
    let r = shapes();
    for name in SUPPORTED {
        let f = result(r, name);
        assert!(
            matches!(
                f.status,
                Status::CheckedSensitive | Status::CheckedNotShownSensitive
            ),
            "{name}:\n{}",
            r.summary()
        );
        assert_eq!(f.disagreements, 0, "{name}");
        assert!(f.compared > 0, "{name}: {f:?}");
    }
}

#[test]
fn each_refused_shape_of_argument_has_its_reason() {
    let r = shapes();
    for (name, why) in REFUSED {
        let f = result(r, name);
        assert_eq!(f.status, Status::NotCheckable, "{name}: {f:?}");
        assert_eq!(f.reasons, vec![why.to_owned()], "{name}");
    }
    let variadic = result(r, "sum_args");
    assert!(
        variadic
            .reasons
            .iter()
            .any(|w| w.starts_with("variadic arguments:")),
        "{variadic:?}"
    );
    // `offsetof` is the constant clang computes, checked like any other.
    let off = result(r, "offset_of_b");
    assert!(
        matches!(
            off.status,
            Status::CheckedSensitive | Status::CheckedNotShownSensitive
        ),
        "{off:?}"
    );
    assert!(off.compared > 0 && off.disagreements == 0, "{off:?}");
    // What a function needs and the check has no model of stops every
    // input here, and the reason names it.
    let needy = result(r, "copy_name");
    assert_eq!(needy.status, Status::NotCheckable, "{needy:?}");
    assert!(
        needy
            .reasons
            .iter()
            .any(|w| w.ends_with("unsupported the check has no model of strcpy")),
        "{needy:?}"
    );
}

#[test]
fn a_function_without_defined_inputs_or_with_a_dead_branch() {
    let r = shapes();
    let never = result(r, "never_defined");
    assert_eq!(never.status, Status::NotCheckable, "{never:?}");
    assert!(
        never
            .reasons
            .iter()
            .any(|w| w.starts_with("no generated input has a defined result in the model")),
        "{never:?}"
    );
    // A change inside `#if 0` preprocesses to the same text.
    let dead = result(r, "with_dead_branch");
    let m = dead.mutants.as_ref().expect("mutants were run");
    assert!(!m.equivalent.is_empty(), "{m:?}");
}

#[test]
fn the_report_is_text_and_json() {
    let r = shapes();
    let summary = r.summary();
    assert!(
        summary.contains("Reasons a function is not checkable, by number of functions:"),
        "{summary}"
    );
    let json: serde_json::Value = match r.json().map(|j| serde_json::from_str(&j)) {
        Ok(Ok(v)) => v,
        other => panic!("{other:?}"),
    };
    assert!(
        json.get("functions")
            .is_some_and(serde_json::Value::is_array)
    );
}

#[test]
fn a_definition_the_driver_cannot_use_leaves_the_others_checked() {
    // `twice` is no longer defined under its name: its module of the
    // driver does not build, and the check goes on without it.
    let tamper = |dir: &Path| -> Result<()> {
        let path = dir.join("Fix/Check_c.lean");
        let text = std::fs::read_to_string(&path).context("reading the emitted fixture")?;
        let renamed = text.replacen("def twice ", "def twice_renamed ", 1);
        anyhow::ensure!(renamed != text, "the definition of `twice` changed shape");
        std::fs::write(&path, renamed).context("writing the changed fixture")
    };
    let r = match run("renamed", CHECK, &["twice", "clamp_add"], 20, Some(&tamper)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, "twice");
    assert_eq!(f.status, Status::NotCheckable, "{f:?}");
    assert!(
        f.reasons
            .iter()
            .any(|w| w.starts_with("the generated Lean driver does not compile: ")),
        "{f:?}"
    );
    assert_ne!(result(&r, "clamp_add").status, Status::NotCheckable);
}

#[test]
fn a_driver_broken_outside_the_generated_modules_is_an_error() {
    let tamper = |dir: &Path| -> Result<()> {
        let path = dir.join("Fix/Check_c.lean");
        let text = std::fs::read_to_string(&path).context("reading the emitted fixture")?;
        std::fs::write(&path, format!("{text}\nthis is not Lean\n"))
            .context("writing the broken fixture")
    };
    match run("broken", CHECK, &["twice"], 20, Some(&tamper)) {
        Ok(r) => panic!("the check ran:\n{}", r.summary()),
        Err(e) => assert!(
            e.contains("the check driver does not build, and no generated module is to blame"),
            "{e}"
        ),
    }
}
