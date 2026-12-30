//! `achates check` on `tests/fixtures/check_stream`: functions that take a
//! live stream are run on generated streams and their planted bugs caught,
//! a wrong emitted definition disagrees, and a function that reaches
//! something the check has no model of is compared on the other inputs.

#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use std::path::Path;
use std::sync::OnceLock;

use anyhow::{Context as _, Result};

use super::tests::{Files, result, run, run_files, run_with};
use crate::check::{Report, Status};

const STREAM: &Files = &[
    (
        "stream.c",
        include_str!("../../tests/fixtures/check_stream/stream.c"),
    ),
    (
        "support.c",
        include_str!("../../tests/fixtures/check_stream/support.c"),
    ),
    (
        "link.rsp",
        include_str!("../../tests/fixtures/check_stream/link.rsp"),
    ),
    (
        "misc/bstr.h",
        include_str!("../../tests/fixtures/check_stream/misc/bstr.h"),
    ),
    (
        "ta/ta.h",
        include_str!("../../tests/fixtures/check_stream/ta/ta.h"),
    ),
    (
        "common/msg.h",
        include_str!("../../tests/fixtures/check_stream/common/msg.h"),
    ),
];

fn streams() -> &'static Report {
    static RUN: OnceLock<Result<Report, String>> = OnceLock::new();
    match RUN.get_or_init(|| run("stream", STREAM, &[], 300, None)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    }
}

#[test]
fn functions_on_a_live_stream_agree_and_catch_their_mutants() {
    let r = streams();
    for name in [
        "stream_read_some",
        "window_first",
        "joined_size",
        "state_of",
        "drop_or_close",
        "fill_bytes",
        "stream_bstr_open2",
    ] {
        let f = result(r, name);
        assert_eq!(
            f.status,
            Status::CheckedSensitive,
            "{name}:\n{}",
            r.summary()
        );
        assert_eq!(f.disagreements, 0, "{name}");
        assert!(f.compared > f.inputs / 4, "{name}: {f:?}");
    }
}

#[test]
fn a_pointer_to_a_record_the_file_only_declares_is_null() {
    let f = result(streams(), "has_cancel");
    assert_eq!(f.compared, f.inputs, "{f:?}");
}

#[test]
fn what_the_check_has_no_model_of_stops_only_the_inputs_that_reach_it() {
    let r = streams();
    let f = result(r, "through_outside");
    assert_eq!(f.status, Status::CheckedSensitive, "{}", r.summary());
    assert!(f.unsupported > 0 && f.compared > 0, "{f:?}");
    assert!(
        f.stops
            .iter()
            .any(|s| s.contains("the check has no model of outside")),
        "{:?}",
        f.stops
    );
    assert!(
        f.models
            .iter()
            .any(|m| m == "outside (not supplied: unsupported when reached)"),
        "{:?}",
        f.models
    );
    assert!(r.summary().contains("  stopped: "), "{}", r.summary());
    let f = result(r, "calls_refused");
    assert!(f.unsupported > 0 && f.compared > 0, "{f:?}");
    assert!(
        f.stops.iter().any(|s| s.contains("is not emitted")),
        "{:?}",
        f.stops
    );
}

#[test]
fn a_corrupted_definition_on_a_stream_disagrees() {
    let tamper = |dir: &Path| -> Result<()> {
        let path = dir.join("Fix/Stream_c.lean");
        let text = std::fs::read_to_string(&path).context("reading the emitted fixture")?;
        let fixed = text.replacen("(1000 : I32)", "(1001 : I32)", 1);
        anyhow::ensure!(fixed != text, "the definition of `state_of` changed shape");
        std::fs::write(&path, fixed).context("writing the corrupted fixture")
    };
    let r = match run("stream-tampered", STREAM, &["state_of"], 300, Some(&tamper)) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, "state_of");
    assert_eq!(f.status, Status::Disagrees, "{}", r.summary());
    let d = f.first.as_ref().expect("the first disagreement is kept");
    assert!(d.lean.starts_with("ok ret=") && d.c.starts_with("ok ret="));
    assert!(d.lean.contains(" a0=stream( "), "{}", d.lean);
}

#[test]
fn a_function_of_a_file_given_beside_is_its_emitted_definition() {
    // `outside` is defined in `support.c`. With that file emitted beside
    // the checked one, no input stops for want of a model of it, and the
    // file's own functions are not checked.
    let r = match run_with(
        "stream-given",
        STREAM,
        &["support.c"],
        &["through_outside", "outside"],
        300,
        None,
    ) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let f = result(&r, "through_outside");
    assert_eq!(f.status, Status::CheckedSensitive, "{}", r.summary());
    assert_eq!(f.unsupported, 0, "{f:?}");
    assert_eq!(f.compared + f.undefined, f.inputs, "{f:?}");
    assert!(f.models.is_empty(), "{:?}", f.models);
    assert!(
        r.functions.iter().all(|f| f.function != "outside"),
        "{}",
        r.summary()
    );
}

const THROUGH: &Files = &[
    (
        "reader.c",
        include_str!("../../tests/fixtures/check_through/reader.c"),
    ),
    (
        "window.c",
        include_str!("../../tests/fixtures/check_through/window.c"),
    ),
    (
        "stream.h",
        include_str!("../../tests/fixtures/check_through/stream.h"),
    ),
    (
        "link.rsp",
        include_str!("../../tests/fixtures/check_through/link.rsp"),
    ),
    (
        "support.c",
        include_str!("../../tests/fixtures/check_stream/support.c"),
    ),
    (
        "misc/bstr.h",
        include_str!("../../tests/fixtures/check_stream/misc/bstr.h"),
    ),
    (
        "ta/ta.h",
        include_str!("../../tests/fixtures/check_stream/ta/ta.h"),
    ),
    (
        "common/msg.h",
        include_str!("../../tests/fixtures/check_stream/common/msg.h"),
    ),
];

#[test]
fn callbacks_are_reached_through_a_function_of_another_file() {
    // `window.c` stores its callbacks in the stream; `reader.c` calls them.
    // `stream_read_some` is also called on streams of `window.c`, whose
    // `fill_buffer` reaches itself through `stream_read_some`.
    let r = match run_files(
        "stream-through",
        THROUGH,
        &["window.c"],
        &[],
        &["stream_read_some", "stream_size", "window_open"],
        200,
        None,
    ) {
        Ok(r) => r,
        Err(e) => panic!("{e}"),
    };
    let summary = r.summary();
    for name in ["stream_read_some", "stream_size"] {
        let f = r
            .functions
            .iter()
            .find(|f| {
                f.function == name && f.via.as_deref().is_some_and(|v| v.ends_with("window.c"))
            })
            .unwrap_or_else(|| panic!("no call of {name} on a stream of window.c:\n{summary}"));
        assert_eq!(f.status, Status::CheckedSensitive, "{name}:\n{summary}");
        assert!(f.compared > f.inputs / 4, "{name}: {f:?}");
        assert!(
            f.stops.iter().all(|s| !s.contains("reaches itself")),
            "{:?}",
            f.stops
        );
        let survivors = f.mutants.as_ref().map_or(0, |m| m.survivors.len());
        assert!(
            f.mutants.as_ref().is_some_and(|m| m
                .survivors
                .iter()
                .all(|s| s.function.starts_with("window_"))),
            "bugs are planted in the callbacks ({survivors} survived)"
        );
    }
    assert!(
        summary.contains("Calls on a stream of another file by status (2 in all)"),
        "{summary}"
    );
    let open = result(&r, "window_open");
    assert_eq!(open.via, None);
    assert_eq!(open.status, Status::CheckedSensitive, "{summary}");
}
