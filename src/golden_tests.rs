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

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::compdb::{self, Entry};
use crate::emit::{self, Options};
use crate::{dump, frontend, survey};

/// A directory of `tests/fixtures`, and each of its C files with its flags.
pub(crate) type Group = (&'static str, &'static [(&'static str, &'static str)]);

pub(crate) const CHECK: Group = ("", &[("check.c", "-std=c11 -O1")]);
pub(crate) const SHAPES: Group = ("check_shapes", &[("shapes.c", "-std=c11 -O1")]);
pub(crate) const STREAM: Group = ("check_stream", &[("stream.c", "-std=c11 -O1")]);
pub(crate) const THROUGH: Group = (
    "check_through",
    &[
        ("reader.c", "-std=c11 -O1 -I../check_stream"),
        ("window.c", "-std=c11 -O1 -I../check_stream"),
    ],
);

pub(crate) fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// Every file under `dir`, by its path there.
fn texts(dir: &Path) -> BTreeMap<PathBuf, String> {
    let mut out = BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(at) = todo.pop() {
        for entry in std::fs::read_dir(at).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                todo.push(path);
            } else {
                let name = path.strip_prefix(dir).unwrap().to_path_buf();
                out.insert(name, std::fs::read_to_string(&path).unwrap());
            }
        }
    }
    out
}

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

/// Fails unless `now` is what `tests/fixtures/golden/<name>` holds, or
/// makes it so when `make golden` asks for that.
pub(crate) fn compare(name: &str, mut now: BTreeMap<PathBuf, String>) {
    // Where the repository is checked out is not part of the output.
    let here = root().display().to_string();
    for text in now.values_mut() {
        *text = text.replace(&here, "REPO");
    }
    let kept = root().join("tests/fixtures/golden").join(name);
    if std::env::var_os("ACHATES_GOLDEN").is_some_and(|v| v == "write") {
        let _ = std::fs::remove_dir_all(&kept);
        for (file, text) in &now {
            crate::fsx::put(&kept.join(file), text).unwrap();
        }
        return;
    }
    let want = texts(&kept);
    assert_eq!(
        now.keys().collect::<Vec<_>>(),
        want.keys().collect::<Vec<_>>(),
        "{name}: the files"
    );
    for ((file, now), want) in now.iter().zip(want.values()) {
        let differs = now
            .lines()
            .zip(want.lines())
            .find(|(now, want)| now != want);
        assert_eq!(differs, None, "{name}/{}", file.display());
        assert_eq!(now.len(), want.len(), "{name}/{}", file.display());
    }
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
fn functions_to_check() {
    check("check", CHECK);
    check("shapes", SHAPES);
}

#[test]
fn streams() {
    check("stream", STREAM);
    check("through", THROUGH);
}
