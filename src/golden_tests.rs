//! What `emit`, `survey` and `dump` write for every C file of `tests/fixtures`, as
//! committed in `tests/fixtures/golden`.
//!
//! The other tests say which of this text is right: they build it with
//! Lean and compare what it computes with the compiled C. This one notices
//! any change in it. `make golden` writes the files again after a change
//! that is meant.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::fmt::Write as _;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::compdb::{self, Entry};
use crate::emit::{self, Options};
use crate::tests::fixture_multi;
use crate::{dump, frontend, survey};

#[path = "../tests/common/golden.rs"]
mod kept;

use kept::texts;
pub(crate) use kept::{compare, root};

/// A directory of `tests/fixtures`, and each of its C files with its flags.
pub(crate) type Group = (&'static str, &'static [(&'static str, &'static str)]);

pub(crate) const CHECK: Group = ("", &[("check.c", "-std=c11 -O1")]);
pub(crate) const SHAPES: Group = ("check_shapes", &[("shapes.c", "-std=c11 -O1")]);
pub(crate) const STREAM: Group = ("check_stream", &[("stream.c", "-std=c11 -O1")]);
pub(crate) const HEAP: Group = (
    "check_heap",
    &[("heap.c", "-std=c11 -O1 -D_GNU_SOURCE -fno-signed-zeros")],
);
pub(crate) const THROUGH: Group = (
    "check_through",
    &[
        ("reader.c", "-std=c11 -O1 -I../check_stream"),
        ("window.c", "-std=c11 -O1 -I../check_stream"),
    ],
);

/// The C files of `group`, as a compilation database that names them where
/// they are.
pub(crate) fn entries((fixture, units): Group) -> Vec<Entry> {
    static N: AtomicUsize = AtomicUsize::new(0);
    let dir = root().join("tests/fixtures").join(fixture);
    let commands: Vec<String> = units
        .iter()
        .map(|(file, flags)| {
            format!(
                r#"{{"directory": "{}", "file": "{file}", "command": "cc {flags} -I. -c {file}"}}"#,
                dir.display()
            )
        })
        .collect();
    let db = std::env::temp_dir().join(format!(
        "achates-golden-{}-{}.json",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&db, format!("[{}]", commands.join(","))).unwrap();
    let entries = compdb::load(&db).unwrap();
    std::fs::remove_file(&db).unwrap();
    entries
}

fn check(name: &str, group: Group) {
    let entries = entries(group);
    let picked: Vec<&Entry> = entries.iter().collect();
    // Under the repository, so that the path from the project to the
    // runtime is the same everywhere.
    let opts = Options {
        out: root().join(format!("target/golden-{name}-{}", std::process::id())),
        name: "Fix".into(),
        runtime: root().join("lean"),
    };
    let summary = emit::run(&picked, &[], &opts).unwrap();
    let mut now = texts(&opts.out);
    std::fs::remove_dir_all(&opts.out).unwrap();
    now.insert("summary.txt".into(), summary);
    let survey =
        survey::run(&picked, true).map_or_else(|why| format!("{why:#}\n"), |s| survey::render(&s));
    now.insert("survey.txt".into(), survey);
    let mut dumps = String::new();
    for entry in &picked {
        let loaded = frontend::load(entry, true).unwrap();
        for f in &loaded.tu.functions {
            writeln!(dumps, "{}", dump::function(f, &loaded.tu)).unwrap();
        }
    }
    now.insert("dump.txt".into(), dumps);
    compare(name, now);
}

#[test]
fn fidelity() {
    check("fidelity", ("", &[("fidelity.c", "-std=c11 -O1")]));
}

#[test]
fn constructs() {
    check(
        "constructs",
        (
            "constructs",
            &[
                ("constructs.c", "-std=gnu11 -O1"),
                ("floats.c", "-O1 -fno-signed-zeros"),
                ("fast.c", "-O1 -ffast-math"),
                ("edges.c", "-std=c11 -O1"),
            ],
        ),
    );
}

#[test]
fn rare_forms() {
    check(
        "rare",
        (
            "constructs",
            &[
                ("rare.c", "-std=gnu11 -O1"),
                ("rare_too.c", "-std=gnu11 -O1"),
            ],
        ),
    );
}

#[test]
fn operands_in_no_order() {
    check("order", ("", &[("order.c", "-std=gnu11 -O1")]));
}

#[test]
fn files_that_call_each_other() {
    check(
        "mutual",
        (
            "mutual",
            &[
                ("ping.c", "-std=c11 -O1"),
                ("pong.c", "-std=c11 -O1"),
                ("apart.c", "-std=c11 -O1"),
            ],
        ),
    );
}

#[test]
fn functions_to_check() {
    check("check", CHECK);
    check("shapes", SHAPES);
}

#[test]
fn records() {
    check("heap", HEAP);
}

#[test]
fn streams() {
    check("stream", STREAM);
    check("through", THROUGH);
}

/// The runtime models x86-64 Linux, so a file compiled for a machine whose
/// integers or pointers are of other sizes is refused.
#[test]
fn another_machine() {
    let refused = |flags: &str| {
        let files = [("main.c", "int f(void) { return 1; }\n")];
        let (_dir, entries) = fixture_multi(&files, &[("main.c", flags)]);
        emit::analyse(&entries.iter().collect::<Vec<_>>(), &[]).is_err()
    };
    assert!(!refused("--target=x86_64-unknown-linux-gnu"));
    for other in ["x86_64-pc-windows-msvc", "i686-linux-gnu", "msp430-elf"] {
        assert!(refused(&format!("--target={other}")), "{other}");
    }
}
