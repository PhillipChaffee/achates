//! The pilot: `achates equiv` on mpv's `misc/` as committed. With the
//! tiers the cache records, the generator writes the proofs Lean checked
//! (`equiv/Equiv/Proved.lean`) and the open theorems (`equiv/open`) again,
//! byte for byte.
//!
//! The C side is the committed `pilot/misc`; the Rust side is the Aeneas
//! output of the rmpv port (`testdata/rmpv_misc.lean`), and the C
//! prototypes, which come from mpv's build, are recorded in
//! `testdata/misc_protos.json`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde_json::Value;

use super::{Options, Outcome, Proto, Sides, cache, search, write_outputs};

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn protos() -> BTreeMap<(String, String), Proto> {
    let list: Vec<Value> = serde_json::from_str(include_str!("testdata/misc_protos.json")).unwrap();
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

#[test]
fn the_committed_proofs_are_what_the_generator_writes() {
    let lake_dir = std::env::temp_dir().join(format!("achates-pilot-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&lake_dir);
    std::fs::create_dir_all(lake_dir.join("Equiv")).unwrap();
    let committed = root().join("equiv");
    std::fs::copy(committed.join("tiers.json"), lake_dir.join("tiers.json")).unwrap();
    let opts = Options {
        c_project: root().join("pilot/misc"),
        rust_lean: root().join("src/equiv/testdata/rmpv_misc.lean"),
        lake_dir: lake_dir.clone(),
        prove: true,
        jobs: 1,
        no_cache: false,
        only: vec![],
    };
    let status: Vec<Value> =
        serde_json::from_str(&std::fs::read_to_string(opts.c_project.join("status.json")).unwrap())
            .unwrap();
    let sides = Sides::load(protos(), &opts, &status).unwrap();
    let (mut rows, mut goals) = (Vec::new(), Vec::new());
    for e in &status {
        let (row, goal) = sides.pair(e);
        rows.push(row);
        goals.extend(goal.map(|(g, _)| g));
    }
    let cached = cache::load(&lake_dir.join("tiers.json"));
    let outcomes: Vec<Outcome> = goals
        .iter()
        .map(|g| Outcome {
            entry: cached.theorems.get(&g.name).cloned().unwrap(),
            cached: true,
        })
        .collect();
    let tiers = search::tiers();
    write_outputs(&opts, &goals, &tiers, Some(&outcomes), &mut rows).unwrap();
    let same = |written: &Path, kept: &Path| {
        let w = std::fs::read_to_string(written).unwrap();
        let k = std::fs::read_to_string(kept).unwrap();
        assert!(
            w == k,
            "{} differs from {}",
            written.display(),
            kept.display()
        );
    };
    same(
        &lake_dir.join("Equiv/Proved.lean"),
        &committed.join("Equiv/Proved.lean"),
    );
    same(
        &lake_dir.join("open/Open.lean"),
        &committed.join("open/Open.lean"),
    );
    let summary = super::summary(&rows, &tiers);
    assert!(summary.contains("theorems generated: 36"), "{summary}");
    let _ = std::fs::remove_dir_all(lake_dir);
}
