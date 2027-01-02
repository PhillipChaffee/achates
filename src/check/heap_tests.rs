//! `achates check` on `tests/fixtures/check_heap`: functions on records that
//! point to each other, that lock a mutex, write to `stderr` and `stdout` or
//! sort, agree with the compiled C and their planted bugs are caught; and
//! each kind of thing a wrong definition could leave behind disagrees.

#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use std::path::Path;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::{Context as _, Result};

use super::tests::{Files, result, run};
use crate::check::{Report, Status};

const HEAP: &Files = &[
    (
        "heap.c",
        include_str!("../../tests/fixtures/check_heap/heap.c"),
    ),
    (
        "support.c",
        include_str!("../../tests/fixtures/check_heap/support.c"),
    ),
    (
        "link.rsp",
        include_str!("../../tests/fixtures/check_heap/link.rsp"),
    ),
    (
        "misc/bstr.h",
        include_str!("../../tests/fixtures/check_heap/misc/bstr.h"),
    ),
    (
        "ta/ta.h",
        include_str!("../../tests/fixtures/check_heap/ta/ta.h"),
    ),
    ("flags", "-D_GNU_SOURCE -fno-signed-zeros"),
];

fn heap() -> &'static Report {
    static RUN: OnceLock<Result<Report, String>> = OnceLock::new();
    match RUN.get_or_init(|| run("heap", HEAP, &[], 400, None)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    }
}

#[test]
fn functions_on_records_that_point_to_each_other_agree_and_catch_their_mutants() {
    let r = heap();
    for (name, least) in [
        ("list_remove", 4),
        ("list_drop", 4),
        ("item_copy", 2),
        ("item_words", 2),
        ("item_near", 6),
        ("ring_read", 2),
        ("list_say", 2),
        ("by_index", 4),
        ("list_sort", 4),
        ("points_sum", 2),
        ("item_forget", 2),
        ("show_size", 2),
        ("try_once", 2),
        ("home_dir", 2),
        ("tally_up", 2),
        ("tally_spoil", 2),
        ("box_sum", 2),
        ("box_paint", 2),
        ("take_both", 2),
    ] {
        let f = result(r, name);
        assert_eq!(
            f.status,
            Status::CheckedSensitive,
            "{name}:\n{}",
            r.summary()
        );
        assert_eq!(f.disagreements, 0, "{name}");
        assert!(f.compared > f.inputs / least, "{name}: {f:?}");
    }
}

/// What a call leaves behind is not seen by the next: each input has the
/// clock, the thread and the static storage of a new process.
#[test]
fn the_surroundings_are_those_of_the_model() {
    for name in ["time_spent", "name_thread", "list_use"] {
        let f = result(heap(), name);
        assert_eq!(f.disagreements, 0, "{f:?}");
        assert!(f.compared > f.inputs / 2, "{f:?}");
    }
    let (lean, c) = planted("time_spent", "1000000000", "1000000001");
    assert!(
        c == "ok ret=5000000123" || c == "ok ret=2000000045",
        "{lean}\n{c}"
    );
}

/// An array of no stated length: what reads past its end is not compared.
#[test]
fn an_array_without_a_length_is_read_only_as_far_as_it_goes() {
    let f = result(heap(), "point_first");
    assert_eq!(f.disagreements, 0, "{f:?}");
    assert!(f.compared > 0 && f.undefined > 0, "{f:?}");
}

#[test]
fn a_zero_of_either_sign_will_do_where_the_build_allows_it() {
    let r = heap();
    let f = result(r, "show_size");
    assert!(f.zero_dependent > 0, "{f:?}");
    assert_eq!(f.layout_dependent, 0, "{f:?}");
    assert!(
        r.summary()
            .contains("with a result that depends on the sign of a zero"),
        "{}",
        r.summary()
    );
    assert_eq!(result(r, "points_sum").zero_dependent, 0);
}

#[test]
fn elements_that_compare_equal_are_not_sorted() {
    let f = result(heap(), "list_sort");
    assert!(
        f.stops
            .iter()
            .any(|s| s.contains("qsort with a comparison that does not order the elements")),
        "{:?}",
        f.stops
    );
}

/// Runs the check of `name` with `from` replaced by `to` in the emitted
/// fixture, and returns the two results of the first disagreement.
fn planted(name: &'static str, from: &'static str, to: &'static str) -> (String, String) {
    // Two tests may plant in the same function at the same time.
    static RUNS: AtomicUsize = AtomicUsize::new(0);
    let tag = format!("heap-{name}-{}", RUNS.fetch_add(1, Ordering::Relaxed));
    let tamper = move |dir: &Path| -> Result<()> {
        let path = dir.join("Fix/Heap_c.lean");
        let text = std::fs::read_to_string(&path).context("reading the emitted fixture")?;
        let at = text
            .find(&format!("def {name} "))
            .context("the definition")?;
        let (before, body) = text.split_at(at);
        let fixed = body.replacen(from, to, 1);
        anyhow::ensure!(fixed != body, "the definition of `{name}` changed shape");
        std::fs::write(&path, format!("{before}{fixed}")).context("writing the corrupted fixture")
    };
    let r = match run(&tag, HEAP, &[name], 300, Some(&tamper)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, name);
    assert_eq!(f.status, Status::Disagrees, "{}", r.summary());
    let d = f.first.as_ref().expect("the first disagreement is kept");
    (d.lean.clone(), d.c.clone())
}

#[test]
fn a_wrong_parent_and_a_lock_left_locked_disagree() {
    // The item stays a child of its list.
    let (lean, c) = planted("list_remove", "Talloc.ta_set_parent", "pure () --");
    assert!(lean.contains("=o0{") && c.contains("=-{"), "{lean}\n{c}");
    let (lean, c) = planted("list_say", "Ext.pthread_mutex_unlock.call l_v", "pure 0");
    assert!(lean.contains("{locked,"), "{lean}\n{c}");
    assert!(c.contains("{unlocked,"), "{lean}\n{c}");
}

/// A name that is not there is an error, not a check of fewer functions.
#[test]
fn a_function_that_is_not_there_is_refused() {
    let err = run("heap-no-such", HEAP, &["ring_read", "ring_reed"], 10, None)
        .expect_err("one of the two names is wrong");
    assert!(err.contains("no function `ring_reed`"), "{err}");
}

/// The text written is part of the result, with the stream it goes to.
#[test]
fn another_text_or_stream_disagrees() {
    let term = |s: &str| s.split_once(" term=").map_or("", |(_, t)| t).to_owned();
    for (from, to) in [
        ("fwrite.call Statics.str_9", "fwrite.call Statics.str_8"),
        ("Ptr Statics.x_stderr", "Ptr Statics.x_stdout"),
        ("Ext.fflush.call f_1", "pure 0"),
    ] {
        let (lean, c) = planted("list_say", from, to);
        assert_ne!(term(&lean), term(&c), "{from}: {lean}\n{c}");
    }
}
