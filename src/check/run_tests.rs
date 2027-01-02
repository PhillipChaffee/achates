//! The check of one function, from its inputs to its verdict, with a shell
//! script in place of the Lean driver: it answers each input as a right, a
//! wrong or a stopping definition would. The C side is the real one.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Duration;

use super::input::Dictionary;
use super::supply::Supply;
use super::{Ctx, FnResult, Options, Status, Trial, Verdict, own_cflags, plan_all, report, rsp};
use crate::ir::{ExprKind, Origin};
use crate::{emit, tools};

const C: &str = "\
#include <assert.h>
int half(int x)
{
    assert(x >= 0);
#if 0
    x = x + 1;
#endif
    return x / 2;
}
int positive(int x)
{
    return x > 0 ? x : 0;
}
int same(int x) { return x; }
int wrong(int x) { return x; }
int stops(int x) { return x; }
int undefined(int x) { return x; }
int spins(int x)
{
    volatile int again = x;
    while (again == 31)
        ;
    return x;
}
int beside(int x)
{
    int a = 0, b = 0;
    return &a == &b + 1 ? x : 0;
}
int endless(int x) { return x; }
int never(int x)
{
    assert(x != x);
    return x;
}
";

/// Called with the function's module and the file of its inputs.
const DRIVER: &str = r#"#!/bin/sh
while read -r i x; do
  case "$1" in
    *_half) [ "$x" -lt 0 ] && echo "$i assert x >= 0" || echo "$i ok ret=$((x / 2))" ;;
    *_positive) [ "$x" -gt 0 ] && echo "$i ok ret=$x" || echo "$i ok ret=0" ;;
    *_wrong) [ "$x" -lt 0 ] && echo "$i ok ret=1" || echo "$i ok ret=$x" ;;
    *_stops) case $((i % 5)) in
      0) echo "$i ub overflow" ;;
      1) echo "$i unsupported a union" ;;
      2) echo "$i unsupported a goto" ;;
      3) echo "$i ok ret=7 ‖ ok ret=$x" ;;
      *) echo "$i ok ret=$x" ;;
    esac ;;
    *_spins) [ "$x" = 31 ] && echo "$i fuel" || echo "$i ok ret=$x" ;;
    *_beside) echo "$i ok ret=$x ‖ ok ret=0" ;;
    *_undefined) echo "$i ub overflow" ;;
    *_never) echo "$i assert x != x" ;;
    *_endless) [ "$i" = 3 ] && echo "$i fuel" || echo "$i ok ret=$x" ;;
    *) echo "$i ok ret=$x" ;;
  esac
done < "$2"
"#;

const COUNT: usize = 50;

fn results(mutants: usize) -> (PathBuf, BTreeMap<String, FnResult>) {
    use std::os::unix::fs::PermissionsExt as _;
    let (dir, entries) = crate::tests::fixture(&[("main.c", C)]);
    let driver = dir.join("driver");
    std::fs::write(&driver, DRIVER).unwrap();
    std::fs::set_permissions(&driver, std::fs::Permissions::from_mode(0o755)).unwrap();
    let opts = Options {
        name: "Fix".into(),
        runtime: PathBuf::new(),
        work: dir.join("work"),
        functions: Vec::new(),
        count: COUNT,
        seed: 1,
        mutants,
        jobs: 4,
        cflags_file: None,
        link_file: None,
        given: Vec::new(),
    };
    let picked: Vec<_> = entries.iter().collect();
    let a = emit::analyse(&picked, &[]).unwrap();
    let mut refused = BTreeMap::new();
    let targets = plan_all(&picked, &opts, &a, &mut Supply::default(), &mut refused).unwrap();
    assert!(refused.is_empty(), "{refused:?}");
    let ctx = Ctx {
        opts: &opts,
        link: Vec::new(),
        driver,
        cc: tools::cc().unwrap(),
    };
    let found = ctx
        .check_all(&targets)
        .into_iter()
        .map(|(_, r)| r.unwrap())
        .map(|r| (r.function.clone(), r))
        .collect();
    (dir, found)
}

#[test]
fn a_function_gets_the_verdict_its_results_give() {
    let (dir, r) = results(100);
    let of = |name: &str| r.get(name).unwrap();

    let half = of("half");
    assert_eq!(half.status, Status::CheckedSensitive);
    assert_eq!((half.inputs, half.disagreements), (COUNT, 0));
    assert!(half.aborts > 0 && half.compared > 0, "{half:?}");
    assert_eq!(half.aborts + half.compared, COUNT);
    let m = half.mutants.as_ref().unwrap();
    assert_eq!((m.generated, m.compiled, m.caught), (m.candidates, 5, 5));
    // The planted bugs in the branch of `#if` that is not compiled.
    let same = m.equivalent.first().unwrap();
    assert_eq!((m.equivalent.len(), same.line), (3, 6));
    assert!(same.note.as_ref().unwrap().contains("#if"), "{same:?}");

    // `x >= 0 ? x : 0` is the same function: no input can tell.
    let positive = of("positive");
    assert_eq!(positive.status, Status::CheckedSensitive);
    let m = positive.mutants.as_ref().unwrap();
    let kept: Vec<_> = m
        .survivors
        .iter()
        .map(|s| (s.line, s.before.as_str(), s.after.as_str(), s.note.as_ref()))
        .collect();
    assert_eq!(kept, [(12, ">", ">=", None)]);
    assert_eq!(m.compiled, m.caught + 1);

    // Nothing to plant a bug in.
    assert_eq!(of("same").status, Status::CheckedNotShownSensitive);

    let wrong = of("wrong");
    assert_eq!(wrong.status, Status::Disagrees);
    assert_eq!(wrong.compared + wrong.disagreements, COUNT);
    assert!(wrong.mutants.is_none());
    let first = wrong.first.as_ref().unwrap();
    assert!(first.input.starts_with('-'), "{first:?}");
    assert_eq!(first.lean, "ok ret=1");
    assert_eq!(first.c, format!("ok ret={}", first.input));

    let stops = of("stops");
    assert_eq!(stops.status, Status::CheckedNotShownSensitive);
    assert_eq!(
        (stops.undefined, stops.unsupported, stops.compared),
        (10, 20, 20)
    );
    // Which of the two choices a result depends on is told from what the
    // definition takes.
    let beside = of("beside");
    let of_choices = |f: &FnResult| (f.layout_dependent, f.zero_dependent);
    assert_eq!(of_choices(beside), (50, 0), "{beside:?}");
    assert_eq!(of_choices(stops), (0, 10));
    assert_eq!(
        stops.stops,
        [
            "10 inputs: ub overflow",
            "10 inputs: unsupported a goto",
            "10 inputs: unsupported a union"
        ]
    );

    let spins = of("spins");
    assert!(spins.endless > 0, "{spins:?}");
    assert_eq!(spins.compared + spins.endless, COUNT);
    assert_eq!(spins.disagreements, 0);

    let undefined = of("undefined");
    assert_eq!(undefined.status, Status::NotCheckable);
    assert_eq!(
        undefined.reasons,
        [
            "no generated input has a defined result in the model (50 undefined, 0 unsupported of 50)",
            "50 inputs: ub overflow"
        ]
    );

    let never = of("never");
    assert_eq!((never.aborts, never.compared), (COUNT, 0));
    assert_eq!(never.status, Status::CheckedSensitive);

    let endless = of("endless");
    assert_eq!(
        (endless.status, endless.disagreements),
        (Status::Disagrees, 1)
    );
    let first = endless.first.as_ref().unwrap();
    assert_eq!((first.index, first.c.as_str()), (3, "returned"));

    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn without_planted_bugs_agreement_is_not_shown_to_be_sensitive() {
    let (dir, r) = results(0);
    let half = r.get("half").unwrap();
    assert!(half.mutants.is_none());
    assert_eq!(half.status, Status::CheckedNotShownSensitive);
    std::fs::remove_dir_all(dir).unwrap();
}

/// The summary for people and the JSON for programs, of functions of each
/// status, one of a header and one called on another file's stream.
#[test]
fn a_report_says_what_was_found() {
    let (dir, r) = results(100);
    let mut functions: Vec<FnResult> = r.into_values().collect();
    for f in &mut functions {
        match f.function.as_str() {
            "half" => f.origin = Origin::ProjectHeader,
            "stops" => f.via = Some("other.c".into()),
            "positive" => {
                f.models = vec!["strlen".into()];
                let m = f.mutants.as_mut().unwrap();
                (m.candidates, m.caught_by_timeout, m.timeouts_not_counted) = (9, 1, 1);
                m.survivors.first_mut().unwrap().note = Some("timed out".into());
            }
            "same" => {
                f.status = Status::NotEmitted;
                f.reasons = vec!["a goto".into(), "a union".into()];
            }
            _ => {}
        }
    }
    let mut unlike = functions.last().unwrap().clone();
    unlike.status = Status::NotCheckable;
    unlike.reasons = vec!["no harness".into()];
    functions.extend([unlike.clone(), unlike]);
    let report = report::Report {
        seed: 1,
        count: COUNT,
        mutant_cap: 100,
        models: [("strlen".to_owned(), "the length".to_owned())].into(),
        functions,
        build_seconds: 2.4,
        seconds: 7.6,
    };
    assert!(report.any_disagreement());
    let texts = [
        ("summary.txt", report.summary()),
        ("report.json", report.json().unwrap()),
    ];
    let texts = texts.map(|(file, text)| (file.into(), text.replace(dir.to_str().unwrap(), "DIR")));
    crate::golden_tests::compare("check-report", texts.into());
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_mutant_that_only_times_out_is_caught_when_the_original_is_quick() {
    let c_input = [(0, String::new()), (2, String::new())];
    let lean = ["ok 1", "ub", "ok 2"].map(str::to_owned);
    let judge = |quick: bool, c: [&str; 2]| {
        let trial = Trial {
            dir: Path::new(""),
            c_input: &c_input,
            lean: &lean,
            limit: Duration::ZERO,
            slowest: Duration::from_millis(12),
            timeouts_count: quick,
        };
        let mut out = report::Mutants::default();
        let c = [(0, c[0].to_owned()), (2, c[1].to_owned())].into();
        let note = match trial.judge(&c, &mut out) {
            Verdict::Caught => None,
            Verdict::Survived(note) => Some(note),
        };
        (note, out.caught_by_timeout, out.timeouts_not_counted)
    };
    assert_eq!(judge(true, ["ok 1", "ok 2"]), (Some(None), 0, 0));
    assert_eq!(judge(false, ["ok 1", "ok 3"]), (None, 0, 0));
    assert_eq!(judge(false, ["timeout", "ok 3"]), (None, 0, 0));
    assert_eq!(judge(true, ["ok 1", "timeout"]), (None, 1, 0));
    let late = "timed out, but the original's slowest call took 12 ms";
    assert_eq!(
        judge(false, ["ok 1", "timeout"]),
        (Some(Some(late.to_owned())), 0, 1)
    );
}

#[test]
fn the_harness_is_compiled_with_the_units_own_arguments() {
    let (dir, entries) = crate::tests::fixture(&[("main.c", ""), ("args", " -O1\n\n  -lm\n")]);
    // `cc -std=c11 -O2 -Wall -fconserve-stack -MD -MQ main.o -MF main.o.d -o main.o -c main.c`
    assert_eq!(
        own_cflags(entries.first().unwrap()),
        ["-std=c11", "-O2", "-Wall", "-fconserve-stack"]
    );
    assert_eq!(rsp(&dir.join("args")).unwrap(), ["-O1", "-lm"]);
    std::fs::remove_dir_all(dir).unwrap();
}

/// A function that calls itself is read once, and a long chain of calls is
/// followed for forty functions.
#[test]
fn constants_are_collected_from_the_callees() {
    let mut c = "int f60(int x) { return x ? f60(x - 1) : 60; }\n".to_owned();
    for i in (1..60).rev() {
        writeln!(c, "int f{i}(int x) {{ return f{}(x) + {i}; }}", i + 1).unwrap();
    }
    let (dir, entries) = crate::tests::fixture(&[("main.c", &c)]);
    let a = emit::analyse(&entries.iter().collect::<Vec<_>>(), &[]).unwrap();
    let of = |name: &str| {
        let row = a.rows.iter().find(|r| r.name == name).unwrap();
        super::dictionary(&a, &row.key).ints
    };
    assert_eq!(of("f1"), (1..=40).collect::<Vec<i128>>());
    assert_eq!(of("f60"), [1, 60]);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_functions_constants_become_inputs() {
    let mut d = Dictionary::default();
    for s in ["", "abc", &"x".repeat(24), &"x".repeat(25)] {
        d.note(&ExprKind::StringLit(s.as_bytes().to_vec()));
    }
    assert_eq!(d.strings, [b"abc".to_vec(), vec![b'x'; 24]]);
    d.note(&ExprKind::CharLit(0x141));
    d.note(&ExprKind::IntLit(7));
    assert_eq!(d.strings.last().unwrap(), b"A");
    assert_eq!(d.ints, [0x141, 7]);
}
