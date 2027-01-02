//! The pilots: `achates equiv` on mpv's `misc/`, `stream/` and `common/` as
//! committed. With the tiers the cache records, the generator writes the
//! proofs Lean checked (`equiv/Equiv/Proved/`, `equiv/stream/StreamEquiv/Proved/`,
//! `equiv/common/CommonEquiv/Proved/`),
//! the strings modules, the open theorems (`open/Open.lean`) and the report
//! (`results.json`, `summary.txt`) again,
//! byte for byte.
//!
//! The C side is the committed `pilot/<selection>`; the Rust side is the
//! Aeneas output of the rmpv port, in a directory named after its library
//! as in rmpv (`testdata/MiscRec/RmpvMisc.lean`), and the C prototypes,
//! struct layouts and tagged trees, which come from mpv's build, are
//! recorded in `testdata/<selection>_protos.json`,
//! `testdata/<selection>_records.json`, `testdata/<selection>_trees.json` and
//! `testdata/<selection>_objects.json`.
//! The bridge is copied into a directory `equiv` beside a link `pilot` to
//! the committed one, as its configuration names the first selection's C
//! (`../pilot/misc`), which a later selection's callees may come from.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use serde_json::Value;

use super::tree::CTree;
use super::{
    Closer, Options, Outcome, Proto, Record, Row, Sides, add_closed, add_seen, cache, closed,
    search, write_outputs,
};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn protos(json: &str) -> BTreeMap<(String, String), Proto> {
    let list: Vec<Value> = serde_json::from_str(json).unwrap();
    let text = |v: &Value, k: &str| v.get(k).and_then(Value::as_str).unwrap().to_owned();
    list.iter()
        .map(|v| {
            let params = v
                .get("params")
                .and_then(Value::as_array)
                .unwrap()
                .iter()
                .map(|p| p.as_str().unwrap().to_owned())
                .collect();
            (
                (text(v, "file"), text(v, "function")),
                Proto {
                    params,
                    ret: text(v, "ret"),
                },
            )
        })
        .collect()
}

/// The struct layouts recorded in `json`, by tag.
fn records(json: &str) -> BTreeMap<String, Record> {
    let list: Vec<Record> = serde_json::from_str(json).unwrap();
    list.into_iter().map(|r| (r.key(), r)).collect()
}

/// The tagged trees recorded in `json`, by tag.
fn trees(json: &str) -> BTreeMap<String, CTree> {
    let list: Vec<CTree> = serde_json::from_str(json).unwrap();
    list.into_iter()
        .map(|t| (t.record.tag.clone(), t))
        .collect()
}

/// A selection as committed: its emitted C, the Aeneas output, the C
/// prototypes and struct layouts it was run with, and where its outputs
/// are in `equiv/`.
pub(super) struct Pilot {
    name: &'static str,
    c_project: &'static str,
    rust_lean: &'static str,
    protos: &'static str,
    records: &'static str,
    /// The tagged trees, as a JSON list.
    trees: &'static str,
    /// The file-scope objects, as a JSON map ([`super::sides::globals::of_unit`]).
    objects: &'static str,
    /// The outputs' directory, relative to `equiv/`.
    out: &'static str,
    generated: usize,
}

/// Copies the files of `from`, if it exists, into `to`.
fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).into_iter().flatten() {
        let p = e.unwrap().path();
        if p.is_file() {
            std::fs::copy(&p, to.join(p.file_name().unwrap())).unwrap();
        }
    }
}

fn same(written: &Path, kept: &Path) {
    let w = std::fs::read_to_string(written).unwrap();
    let k = std::fs::read_to_string(kept).unwrap();
    assert!(
        w == k,
        "{} differs from {}",
        written.display(),
        kept.display()
    );
}

/// The names of the files in `dir`, sorted.
fn names(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir)
        .map(|d| {
            d.map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    v.sort();
    v
}

/// Compares the modules the generator writes beside the proofs in the
/// library's directory `out` with the committed ones in `kept`.
fn same_modules(out: &Path, kept: &Path) {
    same(&out.join("Proved.lean"), &kept.join("Proved.lean"));
    for module in [
        "Structs.lean",
        "Trees.lean",
        "Strings.lean",
        "Literals.lean",
    ] {
        assert_eq!(out.join(module).exists(), kept.join(module).exists());
        if kept.join(module).exists() {
            same(&out.join(module), &kept.join(module));
        }
    }
    for dir in ["Strings", "Literals", "Stated"] {
        assert_eq!(names(&out.join(dir)), names(&kept.join(dir)));
        for n in names(&kept.join(dir)) {
            same(&out.join(dir).join(&n), &kept.join(dir).join(&n));
        }
    }
}

/// Copies the library files that the closed theorems are read from, where
/// the library has them.
fn copy_closing(from: &Path, to: &Path) {
    for module in ["IoAll.lean", "IoAllSeen.lean", "OpAll.lean"] {
        if from.join(module).is_file() {
            std::fs::copy(from.join(module), to.join(module)).unwrap();
        }
    }
}

/// Of the theorem of each row, whether the run that wrote the committed
/// report took its outcome from the cache.
fn from_cache(results: &Path, rows: &[Row]) -> BTreeMap<String, bool> {
    let kept: Vec<Value> =
        serde_json::from_str(&std::fs::read_to_string(results).unwrap()).unwrap();
    let cached = |v: &Value| v.get("cached").and_then(Value::as_bool).unwrap();
    let mut out = BTreeMap::new();
    for (row, kept) in rows.iter().zip(&kept) {
        out.extend(row.theorem.clone().map(|t| (t, cached(kept))));
        if let (Some(c), Some(kept)) = (&row.closed, kept.get("closed")) {
            out.insert(c.theorem.clone(), cached(kept));
        }
        if let (Some(s), Some(kept)) = (&row.seen, kept.get("seen")) {
            out.insert(s.theorem.clone(), cached(kept));
            if let (Some(c), Some(kept)) = (&s.closed, kept.get("closed")) {
                out.insert(c.theorem.clone(), cached(kept));
            }
        }
    }
    out
}

/// Writes the outputs of `pilot` with the tiers its committed cache
/// records, in a copy of the bridge that holds what it reads (the Lake
/// configuration, the first selection's proofs, and the selection's own,
/// as a caller imports a callee's module that states it alike), and
/// compares them with the committed ones.
fn check(pilot: &Pilot) {
    let (dir, opts, status, sides) = open(pilot);
    let out = opts.out.clone();
    let kept = root().join("equiv").join(pilot.out);
    let lib = sides.project.proved_lib();
    let proved = Path::new(&lib).join("Proved");
    copy_dir(&kept.join(&proved), &out.join(&proved));
    copy_closing(&kept.join(&lib), &out.join(&lib));
    sides.write_structs().unwrap();
    sides.write_trees().unwrap();
    sides.write_closings().unwrap();
    sides.write_strings().unwrap();
    let (mut rows, mut goals, mut reach) = (Vec::new(), Vec::new(), Vec::new());
    for e in &status {
        let (row, goal) = sides.pair(e);
        rows.push(row);
        if let Some((g, r)) = goal {
            goals.push(g);
            reach.push(r);
        }
    }
    sides.state_contracts(&mut goals);
    sides.write_stated().unwrap();
    add_seen(&sides, &status, (&mut rows, &mut goals, &mut reach));
    let closed = Closer::load(&sides.project)
        .unwrap()
        .map(|c| c.close(&goals));
    if let Some(closed) = closed {
        add_closed(&mut rows, &closed);
        goals.extend(closed.into_iter().filter_map(|c| c.goal.ok()));
        reach.resize_with(goals.len(), closed::reach);
    }
    let cached = cache::load(&out.join("tiers.json"));
    // A search of these theorems starts where the one that proved them did.
    for (g, r) in goals.iter().zip(&reach) {
        let first = cached.theorems.get(&g.name).unwrap().tries.first();
        assert_eq!(
            Some(search::predict(r)),
            first.map(|t| t.tier),
            "{}",
            g.name
        );
    }
    let from_cache = from_cache(&kept.join("results.json"), &rows);
    let outcomes: Vec<Outcome> = goals
        .iter()
        .map(|g| Outcome {
            entry: cached.theorems.get(&g.name).cloned().unwrap(),
            cached: from_cache.get(&g.name).copied().unwrap(),
        })
        .collect();
    let tiers = search::tiers();
    write_outputs(
        &opts,
        &sides.project,
        &goals,
        &tiers,
        Some(&outcomes),
        &mut rows,
    )
    .unwrap();
    assert_eq!(names(&out.join(&proved)), names(&kept.join(&proved)));
    for n in names(&kept.join(&proved)) {
        same(&out.join(&proved).join(&n), &kept.join(&proved).join(&n));
    }
    same_modules(&out.join(&lib), &kept.join(&lib));
    same(&out.join("open/Open.lean"), &kept.join("open/Open.lean"));
    let summary = super::summary(&rows, &tiers);
    std::fs::write(out.join("summary.txt"), &summary).unwrap();
    assert!(
        summary.contains(&format!("theorems generated: {}\n", pilot.generated)),
        "{summary}"
    );
    for report in ["results.json", "summary.txt"] {
        same(&out.join(report), &kept.join(report));
    }
    let _ = std::fs::remove_dir_all(dir);
}

/// Loads both sides of `pilot` in a copy of the bridge that holds what the
/// generator reads.
pub(super) fn open(pilot: &Pilot) -> (PathBuf, Options, Vec<Value>, Sides) {
    static N: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "achates-pilot-{}-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed),
        pilot.name
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let lake_dir = dir.join("equiv");
    std::fs::create_dir_all(&lake_dir).unwrap();
    std::os::unix::fs::symlink(root().join("pilot"), dir.join("pilot")).unwrap();
    let committed = root().join("equiv");
    copy_dir(
        &committed.join("Equiv/Proved"),
        &lake_dir.join("Equiv/Proved"),
    );
    std::fs::copy(
        committed.join("lakefile.toml"),
        lake_dir.join("lakefile.toml"),
    )
    .unwrap();
    let out = lake_dir.join(pilot.out);
    let kept = committed.join(pilot.out);
    std::fs::create_dir_all(&out).unwrap();
    std::fs::copy(kept.join("tiers.json"), out.join("tiers.json")).unwrap();
    let opts = Options {
        c_project: root().join(pilot.c_project),
        rust_lean: root().join("src/equiv/testdata").join(pilot.rust_lean),
        lake_dir,
        out,
        prove: true,
        jobs: 1,
        no_cache: false,
        keep: false,
        only: vec![],
    };
    let status: Vec<Value> =
        serde_json::from_str(&std::fs::read_to_string(opts.c_project.join("status.json")).unwrap())
            .unwrap();
    let sides = Sides::load(
        protos(pilot.protos),
        &records(pilot.records),
        &trees(pilot.trees),
        serde_json::from_str(pilot.objects).unwrap(),
        &opts,
        &status,
    )
    .unwrap();
    (dir, opts, status, sides)
}

pub(super) const MISC: Pilot = Pilot {
    name: "misc",
    c_project: "pilot/misc",
    rust_lean: "MiscRec/RmpvMisc.lean",
    protos: include_str!("testdata/misc_protos.json"),
    records: include_str!("testdata/misc_records.json"),
    trees: include_str!("testdata/misc_trees.json"),
    objects: include_str!("testdata/misc_objects.json"),
    out: ".",
    generated: 127,
};

pub(super) const STREAM: Pilot = Pilot {
    name: "stream",
    c_project: "pilot/stream",
    rust_lean: "StreamRec/RmpvStream.lean",
    protos: include_str!("testdata/stream_protos.json"),
    records: include_str!("testdata/stream_records.json"),
    trees: "[]",
    objects: include_str!("testdata/stream_objects.json"),
    out: "stream",
    generated: 151,
};

const COMMON: Pilot = Pilot {
    name: "common",
    c_project: "pilot/common",
    rust_lean: "CommonRec/RmpvCommon.lean",
    protos: include_str!("testdata/common_protos.json"),
    records: include_str!("testdata/common_records.json"),
    trees: include_str!("testdata/common_trees.json"),
    objects: include_str!("testdata/common_objects.json"),
    out: "common",
    generated: 79,
};

#[test]
fn the_committed_proofs_are_what_the_generator_writes() {
    check(&MISC);
}

#[test]
fn the_committed_stream_proofs_are_what_the_generator_writes() {
    check(&STREAM);
}

#[test]
fn the_committed_common_proofs_are_what_the_generator_writes() {
    check(&COMMON);
}
