//! The `achates` program run as its users run it: each subcommand on the
//! fixtures, its output and its exit status. `equiv --prove` runs against
//! a stand-in for lake (`tests/fixtures/equiv/lake.sh`, named by
//! `ACHATES_LAKE`) whose answer for each theorem is fixed, so the search,
//! its cache and its reports are tested without Mathlib.

#![expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

// The package's dependencies are the binary's; this crate only runs it.
use anyhow as _;
use clap as _;
use serde as _;

#[path = "common/golden.rs"]
mod golden;

type R<T> = Result<T, Box<dyn std::error::Error>>;

static N: AtomicUsize = AtomicUsize::new(0);

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

/// A fresh directory holding `source` at `file` and a
/// `compile_commands.json` with one entry for it.
fn project(tag: &str, file: &str, source: &Path) -> R<PathBuf> {
    let dir = std::env::temp_dir().join(format!(
        "achates-cli-{tag}-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let at = dir.join(file);
    std::fs::create_dir_all(at.parent().ok_or("a file in a directory")?)?;
    std::fs::copy(source, &at)?;
    std::fs::write(
        dir.join("compile_commands.json"),
        format!(
            r#"[{{"directory": "{}", "file": "{file}", "command": "cc -std=c11 -O1 -c {file}"}}]"#,
            dir.display()
        ),
    )?;
    Ok(dir)
}

fn achates(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> R<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_achates"))
        .args(args)
        .current_dir(dir)
        .envs(env.iter().copied())
        .output()?)
}

/// Stdout of a run that must succeed.
fn ok(out: &Output) -> String {
    assert!(
        out.status.success(),
        "achates failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// Stderr of a run that must fail.
fn failed(out: &Output) -> String {
    assert!(
        !out.status.success(),
        "achates succeeded:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn check_c() -> PathBuf {
    fixtures().join("check.c")
}

#[test]
fn survey_says_which_functions_are_fully_represented() -> R<()> {
    let dir = project("survey", "check.c", &check_c())?;
    let out = ok(&achates(
        &dir,
        &[
            "survey",
            "--compile-commands",
            "compile_commands.json",
            "--select",
            "check.c",
        ],
        &[],
    )?);
    assert!(out.contains("clamp_add"), "{out}");
    Ok(())
}

#[test]
fn emit_writes_a_lake_project_and_a_summary() -> R<()> {
    let dir = project("emit", "check.c", &check_c())?;
    let runtime = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean");
    for extra in [
        vec![],
        vec!["--runtime", runtime.to_str().ok_or("a UTF-8 path")?],
    ] {
        let mut args = vec![
            "emit",
            "--compile-commands",
            "compile_commands.json",
            "--select",
            "check.c",
            "--out",
            "out",
            "--name",
            "Fix",
        ];
        args.extend(extra);
        let out = ok(&achates(&dir, &args, &[])?);
        assert!(out.contains("check.c"), "{out}");
        let lakefile = std::fs::read_to_string(dir.join("out/lakefile.toml"))?;
        assert!(lakefile.contains("name = \"achates\""), "{lakefile}");
    }
    Ok(())
}

#[test]
fn dump_prints_a_function_as_text_or_json_and_refuses_an_unknown_one() -> R<()> {
    let dir = project("dump", "check.c", &check_c())?;
    let base = [
        "dump",
        "--compile-commands",
        "compile_commands.json",
        "--select",
        "check.c",
        "--function",
    ];
    let text = ok(&achates(&dir, &[&base[..], &["twice"]].concat(), &[])?);
    assert!(text.contains("twice"), "{text}");
    let json = ok(&achates(
        &dir,
        &[&base[..], &["twice", "--json"]].concat(),
        &[],
    )?);
    let v: serde_json::Value = serde_json::from_str(json.trim())?;
    assert!(v.is_object(), "{json}");
    let err = failed(&achates(&dir, &[&base[..], &["nowhere"]].concat(), &[])?);
    assert!(
        err.starts_with("achates: no function named `nowhere`"),
        "{err}"
    );
    Ok(())
}

/// `shapes.c` calls functions of two headers; they count as part of the
/// file unless `--no-reachable-inlines` leaves them out.
#[test]
fn header_functions_are_shown_unless_left_out() -> R<()> {
    let dir = project(
        "inlines",
        "shapes.c",
        &fixtures().join("check_shapes/shapes.c"),
    )?;
    for header in ["misc/bstr.h", "ta/ta.h"] {
        let to = dir.join(header);
        std::fs::create_dir_all(to.parent().ok_or("a file in a directory")?)?;
        std::fs::copy(fixtures().join("check_shapes").join(header), to)?;
    }
    let db = dir.join("compile_commands.json");
    let text = std::fs::read_to_string(&db)?;
    std::fs::write(&db, text.replace("-O1", "-O1 -I."))?;
    let run = |command: &[&str], more: &[&str]| {
        let base = ["--compile-commands", "compile_commands.json", "--select"];
        achates(&dir, &[command, &base, &["shapes.c"], more].concat(), &[])
    };
    let left_out = "--no-reachable-inlines";
    let survey = ok(&run(&["survey"], &[])?);
    assert!(survey.contains("ta_strdup  project header"), "{survey}");
    let survey = ok(&run(&["survey"], &[left_out])?);
    assert!(!survey.contains("project header"), "{survey}");
    let dump = ["dump", "--function", "ta_strdup"];
    assert!(ok(&run(&dump, &[])?).starts_with("function ta_strdup("));
    let err = failed(&run(&dump, &[left_out])?);
    assert!(err.contains("no function named `ta_strdup`"), "{err}");
    Ok(())
}

#[test]
fn check_compares_a_function_with_the_compiled_c_and_writes_json() -> R<()> {
    let dir = project("check", "check.c", &check_c())?;
    // The unit is compiled in another directory than the command runs in,
    // where the relative paths it is given lead.
    std::fs::create_dir(dir.join("build"))?;
    std::fs::write(
        dir.join("compile_commands.json"),
        format!(
            r#"[{{"directory": "{}/build", "file": "../check.c", "command": "cc -std=c11 -O1 -c ../check.c"}}]"#,
            dir.display()
        ),
    )?;
    let runtime = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean");
    std::os::unix::fs::symlink(runtime, dir.join("runtime"))?;
    // The harness's compiler and linker arguments from files, as
    // `make check-misc` passes mpv's.
    std::fs::write(dir.join("cflags.rsp"), "-std=c11\n\n-O1\n")?;
    std::fs::write(dir.join("link.rsp"), "-lm\n")?;
    let out = ok(&achates(
        &dir,
        &[
            "check",
            "--compile-commands",
            "compile_commands.json",
            "--select",
            "check.c",
            "--name",
            "Fix",
            "--work",
            "work",
            "--runtime",
            "runtime",
            "--function",
            "twice",
            "--count",
            "50",
            "--mutants",
            "2",
            "--jobs",
            "1",
            "--json",
            "check.json",
            "--cflags-file",
            "cflags.rsp",
            "--link-file",
            "link.rsp",
        ],
        &[],
    )?);
    assert!(out.contains("twice"), "{out}");
    let json = std::fs::read_to_string(dir.join("check.json"))?;
    let v: serde_json::Value = serde_json::from_str(&json)?;
    let status = v.pointer("/functions/0/status").and_then(|s| s.as_str());
    assert_eq!(status, Some("checked-and-sensitive"), "{json}");
    Ok(())
}

/// `fix.c` emitted as the project `Misc` (`c/`), its Aeneas-style port
/// (`rust.lean`), and a bridge project (`lake/`) with what the cache key
/// reads: a Lake configuration, a manifest naming a path package, and the
/// Equiv library.
fn equiv_project(tag: &str) -> R<PathBuf> {
    let dir = project(tag, "misc/fix.c", &fixtures().join("equiv/fix.c"))?;
    std::fs::copy(fixtures().join("equiv/rust.lean"), dir.join("rust.lean"))?;
    ok(&achates(
        &dir,
        &[
            "emit",
            "--compile-commands",
            "compile_commands.json",
            "--select",
            "misc/",
            "--out",
            "c",
            "--name",
            "Misc",
        ],
        &[],
    )?);
    let lake = dir.join("lake");
    std::fs::create_dir_all(lake.join("Equiv"))?;
    std::fs::create_dir_all(lake.join("runtime"))?;
    std::fs::write(lake.join("Equiv/Tactic.lean"), "-- tactics\n")?;
    // The cache key reads the library's files at every depth, but not a
    // build directory.
    std::fs::create_dir_all(lake.join("Equiv/Sub/.lake"))?;
    std::fs::write(lake.join("Equiv/Sub/More.lean"), "-- more\n")?;
    std::fs::write(lake.join("Equiv/Sub/.lake/Built.lean"), "-- built\n")?;
    std::fs::write(lake.join("lakefile.toml"), "name = \"equiv\"\n")?;
    std::fs::write(lake.join("lean-toolchain"), "leanprover/lean4:v4.36.0\n")?;
    std::fs::write(
        lake.join("lake-manifest.json"),
        r#"{"packages": [{"type": "path", "dir": "runtime"}, {"type": "path"}, {"type": "git"}]}"#,
    )?;
    std::fs::write(lake.join("runtime/lakefile.toml"), "name = \"runtime\"\n")?;
    Ok(dir)
}

const EQUIV: [&str; 11] = [
    "equiv",
    "--compile-commands",
    "compile_commands.json",
    "--select",
    "misc/",
    "--c-project",
    "c",
    "--rust-lean",
    "rust.lean",
    "--lake-dir",
    "lake",
];

fn fake_lake() -> String {
    fixtures().join("equiv/lake.sh").display().to_string()
}

#[test]
fn equiv_without_prove_writes_the_statements_and_says_why_others_have_none() -> R<()> {
    let dir = equiv_project("equiv-statements")?;
    let out = ok(&achates(&dir, &EQUIV, &[])?);
    for line in [
        "theorems generated: 8",
        "add_one -> rmpv_misc.fix.add_one: generated",
        "counter_total -> rmpv_misc.fix.counter_total: generated",
        "no_counterpart -> -: not matched: no `rmpv_misc.fix.no_counterpart` in the Aeneas output",
        "declared_only -> -: not generated: `rmpv_misc.fix.declared_only` is an Aeneas declaration without a body",
        "wrong_name -> -: not matched: naming rule gives `rmpv_misc.fix.wrong_name`, but `rmpv_misc.fix2.wrong_name` exists",
        "apply -> rmpv_misc.fix.apply: no template yet: argument",
        "blen -> rmpv_misc.fix.blen: no template yet: result",
    ] {
        assert!(out.contains(line), "missing `{line}` in:\n{out}");
    }
    let open = std::fs::read_to_string(dir.join("lake/open/Open.lean"))?;
    assert!(open.contains("theorem add_one"), "{open}");
    let results = std::fs::read_to_string(dir.join("lake/results.json"))?;
    let rows: serde_json::Value = serde_json::from_str(&results)?;
    assert_eq!(rows.as_array().map(Vec::len), Some(13));
    assert!(!dir.join("lake/Equiv/Proved.lean").exists());
    // The relation of the struct `counter_total` takes, with its members.
    let structs = std::fs::read_to_string(dir.join("lake/Equiv/Structs.lean"))?;
    for fact in [
        "def Rel_counter (m : Achates.Mem) (p : Achates.Ptr) (v : rmpv_misc.fix.Counter) : Prop :=",
        "Equiv.FieldIs m p 0 Achates.I64 ⟨v.total.bv⟩ ∧",
        "Equiv.BitsAre m p 12 1 1 v.loud.toNat ∧",
        "| .AddOne => .fn \"add_one\"",
    ] {
        assert!(structs.contains(fact), "missing `{fact}` in:\n{structs}");
    }

    // `--only` without `--prove`: the tier each would start at.
    let only = ok(&achates(
        &dir,
        &[&EQUIV[..], &["--only", "add_one,pick,sum_to"]].concat(),
        &[],
    )?);
    assert!(only.contains("add_one: starts at tier 1"), "{only}");
    assert!(only.contains("pick: starts at tier 1"), "{only}");
    assert!(
        only.contains("sum_to: loop: no invariant template fits the C loop: "),
        "{only}"
    );
    let err = failed(&achates(
        &dir,
        &[&EQUIV[..], &["--only", "nothing"]].concat(),
        &[],
    )?);
    assert!(
        err.contains("--only nothing: no theorem of that name"),
        "{err}"
    );
    Ok(())
}

#[test]
fn equiv_prove_searches_caches_and_reports_each_outcome() -> R<()> {
    let dir = equiv_project("equiv-prove")?;
    let lake = fake_lake();
    let env = [("ACHATES_LAKE", lake.as_str())];
    let prove = [&EQUIV[..], &["--prove", "--jobs", "2"]].concat();
    let out = ok(&achates(&dir, &prove, &env)?);
    for line in [
        "add_one -> rmpv_misc.fix.add_one: generated, proved at tier 1, 1 try (tier 1)",
        "pick -> rmpv_misc.fix.pick: generated, proved at tier 3, 2 tries (tier 1, then tier 3)",
        "is_small -> rmpv_misc.fix.is_small: generated, open after 1 try",
        "outcomes from the cache, not run again: 0",
    ] {
        assert!(out.contains(line), "missing `{line}` in:\n{out}");
    }
    let proved = std::fs::read_to_string(dir.join("lake/Equiv/Proved.lean"))?;
    assert!(proved.contains("import Equiv.Proved.add_one\n"), "{proved}");
    let add_one = std::fs::read_to_string(dir.join("lake/Equiv/Proved/add_one.lean"))?;
    assert!(
        add_one.contains("#print axioms Equiv.Gen.add_one"),
        "{add_one}"
    );
    let cache = std::fs::read_to_string(dir.join("lake/tiers.json"))?;
    assert!(cache.contains("\"add_one\""), "{cache}");
    // A Lean run that stopped is kept, marked as stopped, so that the
    // outputs can be written from the cache again.
    let v: serde_json::Value = serde_json::from_str(&cache)?;
    let stopped = v["theorems"]["sum_to"]["tries"][0]["result"].as_str();
    assert!(
        stopped.is_some_and(|r| r.starts_with("stopped: ")),
        "{cache}"
    );

    // Again: every outcome but the stopped one comes from the cache.
    let again = ok(&achates(&dir, &prove, &env)?);
    assert!(
        again.contains("outcomes from the cache, not run again: 7"),
        "{again}"
    );
    assert!(again.contains("1 try (tier 1), cached"), "{again}");

    // A stale entry is searched again; its time orders the queue.
    let tiers = dir.join("lake/tiers.json");
    let stale = std::fs::read_to_string(&tiers)?.replacen("\"key\": \"", "\"key\": \"0", 1);
    std::fs::write(&tiers, stale)?;
    let rerun = ok(&achates(&dir, &prove, &env)?);
    assert!(
        rerun.contains("outcomes from the cache, not run again: 6"),
        "{rerun}"
    );
    let fresh = ok(&achates(
        &dir,
        &[&prove[..], &["--no-cache"]].concat(),
        &env,
    )?);
    assert!(
        fresh.contains("outcomes from the cache, not run again: 0"),
        "{fresh}"
    );

    // `--only` with `--prove`: the tries, and why a theorem stays open.
    let only = ok(&achates(
        &dir,
        &[&prove[..], &["--only", "pick,is_small,low_byte,twice_plus"]].concat(),
        &env,
    )?);
    for line in [
        "pick: tier 1: unsolved goals",
        "pick: tier 3: proved",
        "is_small: open: ",
        "low_byte: tier 0: axioms not Lean's own",
        "twice_plus: tier",
    ] {
        assert!(only.contains(line), "missing `{line}` in:\n{only}");
    }
    Ok(())
}

#[test]
fn equiv_prove_fails_on_an_error_outside_the_theorem_or_a_failed_build() -> R<()> {
    let dir = equiv_project("equiv-errors")?;
    let lake = fake_lake();
    let prove = [&EQUIV[..], &["--prove"]].concat();
    let err = failed(&achates(
        &dir,
        &prove,
        &[("ACHATES_LAKE", lake.as_str()), ("FAKE_OUTSIDE", "1")],
    )?);
    assert!(err.contains("outside the theorem"), "{err}");
    let err = failed(&achates(
        &dir,
        &prove,
        &[("ACHATES_LAKE", lake.as_str()), ("FAKE_BUILD_FAILS", "1")],
    )?);
    assert!(err.contains("failed:"), "{err}");
    Ok(())
}

/// Every file of `dir`'s Lake project that `equiv` wrote, without the
/// measured times.
fn written(dir: &Path) -> std::collections::BTreeMap<PathBuf, String> {
    let mut files = golden::texts(&dir.join("lake"));
    files.retain(|file, _| !file.starts_with("runtime") && !file.starts_with("Equiv/Sub"));
    for text in files.values_mut() {
        let lines = text.lines().map(|l| match l.split_once("\"seconds\": ") {
            Some((before, _)) => format!("{before}\"seconds\": _,\n"),
            None => format!("{l}\n"),
        });
        *text = lines.collect();
    }
    files
}

#[test]
fn equiv_writes_the_committed_files() -> R<()> {
    let dir = equiv_project("equiv-golden")?;
    let lake = fake_lake();
    let env = [("ACHATES_LAKE", lake.as_str())];
    let out = ok(&achates(&dir, &[&EQUIV[..], &["--prove"]].concat(), &env)?);
    let mut now = written(&dir);
    now.insert("stdout.txt".into(), out);
    golden::compare("equiv-prove", now);
    Ok(())
}

/// `--only --keep` writes what a whole search would of the theorems it
/// names and proves, and nothing of the others.
#[test]
fn equiv_keep_writes_the_proofs_of_the_named_theorems() -> R<()> {
    let dir = equiv_project("equiv-keep")?;
    let lake = fake_lake();
    let env = [("ACHATES_LAKE", lake.as_str())];
    let prove = [&EQUIV[..], &["--prove"]].concat();
    let module = |name: &str| PathBuf::from(format!("Equiv/Proved/{name}.lean"));
    let cache = |files: &std::collections::BTreeMap<PathBuf, String>| -> R<serde_json::Value> {
        let text = files[Path::new("tiers.json")].replace("_,", "0,");
        Ok(serde_json::from_str::<serde_json::Value>(&text)?["theorems"].take())
    };
    let named = ["--only", "add_one,is_small"];
    ok(&achates(&dir, &[&prove[..], &named].concat(), &env)?);
    assert!(!written(&dir).contains_key(Path::new("tiers.json")));

    ok(&achates(
        &dir,
        &[&prove[..], &named, &["--keep"]].concat(),
        &env,
    )?);
    let alone = written(&dir);
    assert!(!alone.contains_key(&module("is_small")));
    let kept = cache(&alone)?;
    assert_eq!(kept.as_object().map(serde_json::Map::len), Some(1));

    let out = ok(&achates(&dir, &prove, &env)?);
    assert!(out.contains("not run again: 1"), "{out}");
    let whole = written(&dir);
    assert_eq!(alone[&module("add_one")], whole[&module("add_one")]);
    assert_eq!(kept["add_one"], cache(&whole)?["add_one"]);
    Ok(())
}
