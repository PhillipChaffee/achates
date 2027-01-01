//! The tier cache (`equiv/tiers.json`): for each theorem, what the last
//! search found, under a key that hashes everything the result depends
//! on. An entry whose key differs from the theorem's key now is stale and
//! the theorem is searched again; its time still serves as the cost
//! estimate that orders the queue. So is an entry whose last try's Lean
//! process stopped without a report ([`Entry::stopped`]).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

use anyhow::{Context as _, Result};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::equiv::lean::Def;
use crate::equiv::project::Project;
use crate::equiv::prove::{Goal, Tier};
use crate::equiv::sha256::Sha256;

/// Bumped when the search itself (the prediction, the failure mapping,
/// the try limit) changes, which the hashed files do not show.
const SEARCH_VERSION: &str = "equiv-search 8";

/// One try, as recorded.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub(crate) struct TryRecord {
    pub(crate) tier: usize,
    /// The `maxHeartbeats` it ran with.
    pub(crate) budget: u64,
    /// What it used, when Lean reported it.
    pub(crate) heartbeats: Option<u64>,
    pub(crate) seconds: f64,
    /// `proved`, or what the failure was.
    pub(crate) result: String,
    /// The first error's first lines, when it failed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) first_error: Option<String>,
}

/// What became of one theorem.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub(crate) struct Entry {
    pub(crate) key: String,
    /// The tier that proved it, if one did.
    pub(crate) proved: Option<usize>,
    /// Why it is open, when it is.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) reason: Option<String>,
    pub(crate) tries: Vec<TryRecord>,
    /// The `#print axioms` message of the proof.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) axioms: Option<String>,
}

/// How a try's result starts when its Lean process stopped without a
/// report (killed, out of memory).
pub(crate) const STOPPED: &str = "stopped: ";

impl Entry {
    /// Wall time of its tries, the cost estimate for the next search.
    pub(crate) fn seconds(&self) -> f64 {
        self.tries.iter().map(|t| t.seconds).sum()
    }

    /// Whether its last try's Lean process stopped without a report. That
    /// says nothing about the theorem: the entry is kept, so that the
    /// outputs can be written from the cache again, but it is never taken
    /// as the theorem's outcome, so the next search runs it again.
    pub(crate) fn stopped(&self) -> bool {
        self.tries
            .last()
            .is_some_and(|t| t.result.starts_with(STOPPED))
    }

    /// Whether it is the outcome of a theorem whose key is `key` now: the
    /// key is the same and its last try did not stop.
    pub(crate) fn holds_for(&self, key: &str) -> bool {
        self.key == key && !self.stopped()
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq)]
pub(crate) struct Cache {
    #[serde(default)]
    pub(crate) about: String,
    pub(crate) theorems: BTreeMap<String, Entry>,
}

const ABOUT: &str = "Written by `achates equiv --prove`: per theorem, the outcome of its \
    last search and the key it holds for. See docs/equiv-report.md, \"The cache\".";

/// The cache at `path`; empty if there is none, or if it cannot be read
/// (with a warning: the search then starts over).
pub(crate) fn load(path: &Path) -> Cache {
    let Ok(text) = std::fs::read_to_string(path) else {
        return Cache::default();
    };
    serde_json::from_str(&text).unwrap_or_else(|e| {
        super::progress(format_args!(
            "achates equiv: ignoring {}: {e}; every theorem is searched",
            path.display()
        ));
        Cache::default()
    })
}

/// Writes `cache` to `path`, through a file beside it that is then
/// renamed over `path`: a run stopped while it writes leaves the cache it
/// wrote before, whole.
pub(crate) fn save(path: &Path, cache: &Cache) -> Result<()> {
    let mut c = cache.clone();
    ABOUT.clone_into(&mut c.about);
    let part = path.with_extension("json.part");
    crate::fsx::write(&part, (serde_json::to_string_pretty(&c)? + "\n").as_bytes())?;
    std::fs::rename(&part, path).with_context(|| format!("writing {}", path.display()))
}

/// The cache as a search goes on: each theorem's entry is saved as soon
/// as its search ends, over the cache the search started from. A run
/// stopped part way, as when the machine restarts, so leaves the theorems
/// it finished for the next run to take from the cache, with the entries
/// it would have written at its end.
pub(crate) struct Running<'a> {
    path: &'a Path,
    cache: Mutex<Cache>,
}

impl<'a> Running<'a> {
    pub(crate) fn new(path: &'a Path, start: &Cache) -> Self {
        Running {
            path,
            cache: Mutex::new(start.clone()),
        }
    }

    /// Records `entry` for the theorem `name`, and saves the cache. A
    /// save that fails is reported, and costs only a later run's search
    /// of the theorem.
    pub(crate) fn keep(&self, name: &str, entry: Entry) {
        let mut c = self.cache.lock().unwrap_or_else(PoisonError::into_inner);
        c.theorems.insert(name.to_owned(), entry);
        let saved = save(self.path, &c);
        drop(c);
        if let Err(e) = saved {
            super::progress(format_args!("achates equiv: {e:#}"));
        }
    }
}

/// Feeds `part` with its length first, so that no two lists of parts
/// hash the same.
fn feed(h: &mut Sha256, part: &[u8]) {
    h.update(&(part.len() as u64).to_le_bytes());
    h.update(part);
}

/// The digest of the definitions `names` of `defs`, each with its name
/// and text, in name order; a name with no definition is skipped.
pub(crate) fn defs_digest<'a>(
    defs: &BTreeMap<String, Def>,
    names: impl IntoIterator<Item = &'a String>,
) -> String {
    let mut names: Vec<&String> = names.into_iter().collect();
    names.sort();
    names.dedup();
    let mut h = Sha256::default();
    for n in names {
        if let Some(d) = defs.get(n) {
            feed(&mut h, n.as_bytes());
            feed(&mut h, d.text.as_bytes());
        }
    }
    h.hex()
}

/// Every file under `dir` whose name satisfies `keep`, skipping `.lake`,
/// sorted.
fn files(dir: &Path, keep: &dyn Fn(&Path) -> bool, out: &mut Vec<PathBuf>) -> Result<()> {
    for e in crate::fsx::read_dir(dir)? {
        let p = e?.path();
        if p.file_name().is_some_and(|n| n == ".lake" || n == ".git") {
            continue;
        }
        if p.is_dir() {
            files(&p, keep, out)?;
        } else if keep(&p) {
            out.push(p);
        }
    }
    out.sort();
    Ok(())
}

/// The Lake configuration as far as the theorems of `project` see it:
/// the packages it requires and the libraries its attempt files import,
/// without comments. Another selection's libraries are not part of it.
fn lake_config(text: &str, project: &Project) -> String {
    let names: Vec<String> = project
        .imports()
        .iter()
        .map(|i| format!("name = \"{}\"", i.split('.').next().unwrap_or(i)))
        .collect();
    let keep = |block: &str| {
        block.starts_with("[[require]]")
            || (block.starts_with("[[lean_lib]]")
                && block.lines().any(|l| names.iter().any(|n| n == l)))
    };
    let mut blocks: Vec<String> = Vec::new();
    for line in text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
    {
        if line.starts_with('[') || blocks.is_empty() {
            blocks.push(String::new());
        }
        if let Some(b) = blocks.last_mut() {
            b.push_str(line);
            b.push('\n');
        }
    }
    blocks.into_iter().filter(|b| keep(b)).collect()
}

/// The files of the library `lib` (in `dir`) that the modules `roots`
/// import, directly or through each other, in name order. A module of the
/// library that no attempt file reaches, such as a generated proof, is
/// not among them.
pub(crate) fn imported(dir: &Path, lib: &str, roots: &[String]) -> Result<Vec<PathBuf>> {
    let file = |module: &str| -> Option<PathBuf> {
        let rest = module.strip_prefix(lib)?.strip_prefix('.')?;
        let p = dir.join(rest.replace('.', "/")).with_extension("lean");
        p.is_file().then_some(p)
    };
    let mut todo: Vec<PathBuf> = roots.iter().filter_map(|m| file(m)).collect();
    let mut seen: BTreeSet<PathBuf> = BTreeSet::new();
    while let Some(p) = todo.pop() {
        if !seen.insert(p.clone()) {
            continue;
        }
        let text = crate::fsx::read_to_string(&p)?;
        todo.extend(
            text.lines()
                .filter_map(|l| l.strip_prefix("import "))
                .filter_map(|m| file(m.trim())),
        );
    }
    Ok(seen.into_iter().collect())
}

/// The part of every key that does not depend on the theorem: the
/// search's version, the attempt header, every tier's script and budget,
/// the toolchain (`lean --version` and `lean-toolchain`), the Lake
/// configuration as the theorems see it ([`lake_config`]) and the
/// manifest (which pins Mathlib), every Lean file of the path packages the
/// manifest names (the Achates runtime, the Aeneas library) and of the
/// Equiv library as far as the attempt files import it ([`imported`]).
/// The two generated sides
/// enter per theorem, by the definitions it reaches; so do the proofs of
/// another selection a theorem uses.
pub(crate) fn global_key(project: &Project, tiers: &[Tier], toolchain: &str) -> Result<String> {
    let lake_dir = project.lake_dir.as_path();
    let mut h = Sha256::default();
    feed(&mut h, SEARCH_VERSION.as_bytes());
    feed(&mut h, project.header(&[]).as_bytes());
    for t in tiers {
        feed(&mut h, t.label.as_bytes());
        feed(&mut h, t.tactic.as_bytes());
        feed(&mut h, &t.budget.to_le_bytes());
    }
    feed(&mut h, toolchain.as_bytes());
    // Each file with the name it is hashed under, which does not depend
    // on where the checkout is.
    let mut paths: Vec<(PathBuf, PathBuf)> = Vec::new();
    for f in ["lean-toolchain", "lake-manifest.json"] {
        let p = lake_dir.join(f);
        if p.exists() {
            paths.push((p, PathBuf::from(f)));
        }
    }
    let config = lake_dir.join("lakefile.toml");
    if config.exists() {
        feed(
            &mut h,
            lake_config(&crate::fsx::read_to_string(&config)?, project).as_bytes(),
        );
    }
    let lean = |p: &Path| p.extension().is_some_and(|x| x == "lean");
    let (dir, name) = project.library();
    for p in imported(&dir, name, &project.imports())? {
        let rel = Path::new(name).join(p.strip_prefix(&dir).unwrap_or(&p));
        paths.push((p, rel));
    }
    let manifest: Value = std::fs::read_to_string(lake_dir.join("lake-manifest.json"))
        .ok()
        .and_then(|t| serde_json::from_str(&t).ok())
        .unwrap_or(Value::Null);
    let packages = manifest
        .get("packages")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    for p in packages {
        if p.get("type").and_then(Value::as_str) != Some("path") {
            continue;
        }
        let Some(dir) = p.get("dir").and_then(Value::as_str) else {
            continue;
        };
        let mut pkg = Vec::new();
        files(
            &lake_dir.join(dir),
            &|p| {
                lean(p)
                    || p.file_name()
                        .is_some_and(|n| n.to_string_lossy().starts_with("lakefile"))
            },
            &mut pkg,
        )?;
        for p in pkg {
            let rel = p.strip_prefix(lake_dir).unwrap_or(&p).to_owned();
            paths.push((p, rel));
        }
    }
    for (p, rel) in paths {
        let text = crate::fsx::read(&p)?;
        feed(&mut h, rel.to_string_lossy().as_bytes());
        feed(&mut h, &text);
    }
    Ok(h.hex())
}

/// The key of one theorem: the global part, the statement, the unfold
/// list its scripts get, its own loop script, transport script, prelude
/// and declarations if it has them, the modules it imports, and the
/// digest of the definitions it reaches (with the text of those modules).
pub(crate) fn key(global: &str, goal: &Goal) -> String {
    let mut h = Sha256::default();
    feed(&mut h, global.as_bytes());
    feed(&mut h, goal.name.as_bytes());
    feed(&mut h, goal.text.as_bytes());
    for u in &goal.unfold {
        feed(&mut h, u.as_bytes());
    }
    feed(&mut h, goal.sources.as_bytes());
    if let Some(s) = &goal.script {
        feed(&mut h, s.as_bytes());
    }
    if let Some(s) = &goal.transport {
        feed(&mut h, s.as_bytes());
    }
    if let Some(s) = &goal.prelude {
        feed(&mut h, s.as_bytes());
    }
    if let Some(s) = &goal.aux {
        feed(&mut h, s.as_bytes());
    }
    for i in &goal.imports {
        feed(&mut h, i.as_bytes());
    }
    h.hex()
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const SIDE: &str = "namespace A\n\n\
        def f (fuel : Nat) (c : I8) : M I32 := do\n  let x ← A.g fuel c\n  return x\n\n\
        def g (fuel : Nat) (c : I8) : M I32 := do\n  A.h fuel c\n\n\
        def h (fuel : Nat) (c : I8) : M I32 := do\n  return 0\n\n\
        def k (fuel : Nat) (c : I8) : M I32 := do\n  return 1\n\nend A\n";

    /// The digest `achates equiv` keys `A.f` by: every definition it
    /// reaches.
    fn digest_of_f(text: &str) -> String {
        let defs: BTreeMap<String, Def> = lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        defs_digest(&defs, &lean::reach(&defs, "A.f", &[]))
    }

    #[test]
    fn the_key_follows_the_definitions_reached_and_only_those() {
        let base = digest_of_f(SIDE);
        assert_eq!(base, digest_of_f(SIDE));
        // `h` is reached through `g`: a comment in it changes the key.
        let callee = SIDE.replace("  return 0", "  -- a comment\n  return 0");
        assert_ne!(base, digest_of_f(&callee));
        let own = SIDE.replace("  return x", "  return x -- here");
        assert_ne!(base, digest_of_f(&own));
        // `k` is not reached.
        let unrelated = SIDE.replace("  return 1", "  return 2");
        assert_eq!(base, digest_of_f(&unrelated));
    }

    fn scratch(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("achates-cache-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        d
    }

    #[test]
    fn the_key_follows_the_library_the_tiers_and_the_toolchain() -> Result<()> {
        let dir = scratch("lib");
        std::fs::create_dir_all(dir.join("Equiv"))?;
        std::fs::create_dir_all(dir.join("runtime/.lake"))?;
        std::fs::write(
            dir.join("lake-manifest.json"),
            r#"{"packages":[{"type":"path","name":"achates","dir":"runtime"}]}"#,
        )?;
        std::fs::write(dir.join("runtime/R.lean"), "def r := 1\n")?;
        std::fs::write(dir.join("runtime/.lake/Built.lean"), "x")?;
        std::fs::write(
            dir.join("Equiv/Tactic.lean"),
            "macro \"t\" : tactic => `(tactic| rfl)\n",
        )?;
        std::fs::write(dir.join("Equiv/Proved.lean"), "-- generated\n")?;
        let tiers = crate::equiv::search::tiers();
        let project = Project::sample(&dir);
        let k = |tiers: &[Tier], tc: &str| global_key(&project, tiers, tc);
        let base = k(&tiers, "Lean 4.36.0")?;
        assert_eq!(base, k(&tiers, "Lean 4.36.0")?);
        assert_ne!(base, k(&tiers, "Lean 4.37.0")?);
        let mut more = tiers.clone();
        if let Some(t) = more.first_mut() {
            t.budget += 1;
        }
        assert_ne!(base, k(&more, "Lean 4.36.0")?);
        // The generated proofs and the build directory do not count.
        std::fs::write(dir.join("Equiv/Proved.lean"), "-- generated again\n")?;
        std::fs::write(dir.join("runtime/.lake/Built.lean"), "y")?;
        assert_eq!(base, k(&tiers, "Lean 4.36.0")?);
        // Nor do the proofs of one module each, nor a module no attempt
        // file imports.
        std::fs::create_dir_all(dir.join("Equiv/Proved"))?;
        std::fs::write(dir.join("Equiv/Proved/f.lean"), "-- generated\n")?;
        std::fs::write(dir.join("Equiv/Other.lean"), "-- elsewhere\n")?;
        assert_eq!(base, k(&tiers, "Lean 4.36.0")?);
        // A module an imported one imports does.
        std::fs::write(dir.join("Equiv/Tactic.lean"), "import Equiv.Other\n")?;
        let with_other = k(&tiers, "Lean 4.36.0")?;
        std::fs::write(dir.join("Equiv/Other.lean"), "-- changed\n")?;
        assert_ne!(with_other, k(&tiers, "Lean 4.36.0")?);
        std::fs::write(
            dir.join("Equiv/Tactic.lean"),
            "macro \"t\" : tactic => `(tactic| rfl)\n",
        )?;
        assert_eq!(base, k(&tiers, "Lean 4.36.0")?);
        // The configuration counts as far as the theorems see it: not
        // another selection's library, nor a comment.
        let lib = |name: &str, src: &str| {
            format!("[[lean_lib]]\nname = \"{name}\"\nsrcDir = \"{src}\"\n")
        };
        std::fs::write(dir.join("lakefile.toml"), lib("Misc", "a"))?;
        let config = k(&tiers, "Lean 4.36.0")?;
        assert_ne!(base, config);
        std::fs::write(
            dir.join("lakefile.toml"),
            format!(
                "name = \"equiv\"\n# the C side\n{}\n{}",
                lib("Misc", "a"),
                lib("Stream", "b")
            ),
        )?;
        assert_eq!(config, k(&tiers, "Lean 4.36.0")?);
        std::fs::write(dir.join("lakefile.toml"), lib("Misc", "c"))?;
        assert_ne!(config, k(&tiers, "Lean 4.36.0")?);
        std::fs::write(dir.join("Equiv/Tactic.lean"), "-- changed\n")?;
        let lib = k(&tiers, "Lean 4.36.0")?;
        assert_ne!(base, lib);
        std::fs::write(dir.join("runtime/R.lean"), "def r := 2\n")?;
        assert_ne!(lib, k(&tiers, "Lean 4.36.0")?);
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn a_cache_reads_back_as_written() -> Result<()> {
        let dir = scratch("rt");
        std::fs::create_dir_all(&dir)?;
        let path = dir.join("tiers.json");
        assert_eq!(load(&path), Cache::default());
        let mut c = Cache::default();
        c.theorems.insert(
            "bstrcmp".into(),
            Entry {
                key: "ab".into(),
                proved: Some(2),
                reason: None,
                tries: vec![TryRecord {
                    tier: 2,
                    budget: 4_000_000,
                    heartbeats: Some(812_000),
                    seconds: 42.5,
                    result: "proved".into(),
                    first_error: None,
                }],
                axioms: Some("'Equiv.Gen.bstrcmp' depends on axioms: [propext]".into()),
            },
        );
        c.theorems.insert(
            "bstrchr".into(),
            Entry {
                key: "cd".into(),
                proved: None,
                reason: Some("loop: a Rust recursion needs an induction".into()),
                tries: vec![TryRecord {
                    tier: 2,
                    budget: 4_000_000,
                    heartbeats: None,
                    seconds: 1.0,
                    result: "unsolved goals".into(),
                    first_error: Some("unsolved goals\n".into()),
                }],
                axioms: None,
            },
        );
        save(&path, &c)?;
        let back = load(&path);
        assert_eq!(back.theorems, c.theorems);
        // Written beside, then renamed: no part file is left.
        assert!(!dir.join("tiers.json.part").exists());
        std::fs::write(&path, "not json")?;
        assert_eq!(load(&path), Cache::default());
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn a_running_search_saves_each_entry_as_it_ends() -> Result<()> {
        let dir = scratch("running");
        std::fs::create_dir_all(&dir)?;
        let path = dir.join("tiers.json");
        let entry = |key: &str| Entry {
            key: key.into(),
            proved: Some(2),
            reason: None,
            tries: Vec::new(),
            axioms: None,
        };
        let mut start = Cache::default();
        start.theorems.insert("old".into(), entry("o"));
        let running = Running::new(&path, &start);
        running.keep("new", entry("n"));
        let back = load(&path);
        assert_eq!(back.theorems.get("old"), Some(&entry("o")));
        assert_eq!(back.theorems.get("new"), Some(&entry("n")));
        // A save that fails leaves the search going, and writes nothing.
        let missing = dir.join("missing").join("tiers.json");
        Running::new(&missing, &start).keep("new", entry("n"));
        assert!(!missing.exists());
        std::fs::remove_dir_all(&dir)?;
        Ok(())
    }

    #[test]
    fn an_entry_whose_lean_stopped_is_never_the_outcome() {
        let entry = |result: &str| Entry {
            key: "k".into(),
            proved: None,
            reason: Some("budget".into()),
            tries: vec![TryRecord {
                tier: 9,
                budget: 4_000_000,
                heartbeats: None,
                seconds: 147.7,
                result: result.into(),
                first_error: None,
            }],
            axioms: None,
        };
        let open = entry("unsolved goals");
        assert!(!open.stopped());
        assert!(open.holds_for("k"));
        assert!(!open.holds_for("other"));
        let stopped = entry(&format!(
            "{STOPPED}lean exited with exit status: 137 and no report: "
        ));
        assert!(stopped.stopped());
        assert!(!stopped.holds_for("k"));
        // Only the last try counts: one that stopped and was then run
        // again to its end is an outcome.
        let mut again = stopped;
        again.tries.push(open.tries[0].clone());
        assert!(again.holds_for("k"));
    }

    #[test]
    fn a_theorem_costs_the_time_of_all_its_tries() {
        let entry = |seconds: &[f64]| Entry {
            key: "k".into(),
            proved: None,
            reason: None,
            tries: seconds
                .iter()
                .map(|s| TryRecord {
                    tier: 0,
                    budget: 1,
                    heartbeats: None,
                    seconds: *s,
                    result: String::new(),
                    first_error: None,
                })
                .collect(),
            axioms: None,
        };
        assert!((entry(&[1.5, 2.25]).seconds() - 3.75).abs() < 1e-9);
        assert!(entry(&[]).seconds().abs() < 1e-9);
    }
}
