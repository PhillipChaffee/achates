//! `achates equiv`: for each C function of the selection that has a Rust
//! counterpart in the Aeneas output, the Lean theorem that the two are
//! equal, and the search for its proof by fixed tactic tiers: each
//! theorem starts at the tier its shape predicts, gets at most two tries,
//! and the outcome is cached under a key of everything it depends on.
//!
//! The pairing is by name only: mpv's `misc/x.c` (or `x.h`) becomes the
//! port's module `x`, and the C function's name in snake case its name
//! there, as the port's conventions say. Where that module has parts, or a
//! crate the port's file holds has the module, the one function of that name
//! there is its pair ([`project::Project::rust_elsewhere`]). A function the
//! rules do not find is reported, never guessed.

mod arrays;
mod asserts;
mod blocks;
mod byvalue;
mod cache;
mod callbacks;
mod calleefn;
mod calls;
mod carry;
mod chain;
mod closed;
mod closing;
mod cstr_views;
mod dispatch;
mod ended;
mod errno;
mod handles;
mod inner;
mod lean;
mod links;
mod logged;
mod loops;
mod nullbstr;
mod opened;
mod outputs;
mod owned;
mod pattern;
mod privout;
mod project;
mod prove;
mod rebuffer;
mod ring;
mod round;
mod search;
mod seen;
mod sha256;
mod shape;
mod sides;
mod special;
mod stated;
mod strloop;
mod structs;
mod tabloop;
mod taloop;
mod tree;
mod tree_add;
mod tree_eq;
mod tree_get;
mod tree_key_add;
mod tree_make;
mod tree_map_add;
mod tree_own;
mod tree_read;
mod tree_read_value;
mod tree_set;
mod tree_set_bstr;
mod tree_set_str;
mod views;
mod walks;
mod world;
mod worldfn;

#[cfg(test)]
mod golden_tests;
#[cfg(test)]
mod pilot_tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use anyhow::{Context as _, Result};
use serde::Serialize;
use serde_json::Value;

use crate::compdb::Entry;
use crate::frontend;
use crate::ir::TranslationUnit;
use cache::TryRecord;
use closed::{Closed, Closer};
use lean::Def;
use outputs::{summary, write_outputs};
use project::Project;
use prove::{Goal, Job, Tier, Try};
use search::{CLoop, Failure, Next, Reach};
use shape::Proto;
use sides::Sides;
use structs::Record;

#[derive(Debug)]
pub(crate) struct Options {
    /// The emitted C project (`status.json` and the `.lean` files).
    pub(crate) c_project: PathBuf,
    /// The Lean file Aeneas wrote.
    pub(crate) rust_lean: PathBuf,
    /// The bridge Lake project, which builds both sides of every
    /// selection: theorems are checked with its `lake env`.
    pub(crate) lake_dir: PathBuf,
    /// Where the outputs go: the Lake directory itself for the first
    /// selection, a directory of its own for a later one.
    pub(crate) out: PathBuf,
    /// Search for the proofs; otherwise only write the statements.
    pub(crate) prove: bool,
    pub(crate) jobs: usize,
    /// Do not read `tiers.json`: search every theorem.
    pub(crate) no_cache: bool,
    /// Search only these theorems, without the cache, and write no
    /// output but the report of their tries (without `prove`, of the
    /// tier each would start at).
    pub(crate) only: Vec<String>,
    /// Write the module and the cache entry of each of `only` proved.
    pub(crate) keep: bool,
}

/// What became of one C function.
#[derive(Debug, Clone, Serialize)]
struct Row {
    c: String,
    /// The theorem's name, when one is generated: the function's name
    /// unless another file has a function of that name.
    #[serde(skip)]
    theorem: Option<String>,
    file: String,
    rust: Option<String>,
    /// Where the Rust function was found, when the naming rule alone does
    /// not name it.
    #[serde(skip_serializing_if = "Option::is_none")]
    rule: Option<&'static str>,
    /// `generated`, or why not.
    status: String,
    shape: Option<String>,
    preconditions: Vec<String>,
    /// The C side's named assumptions, from `status.json`.
    assumptions: Vec<String>,
    /// The C side takes `Adjacency`: the theorem holds for every answer
    /// the layout may give to a one-past-the-end comparison.
    adjacency: bool,
    /// Axioms the Rust side reaches.
    rust_axioms: Vec<String>,
    /// The contracts the theorem assumes about callees it takes as
    /// parameters, in words.
    contracts: Vec<String>,
    /// The callees it gives their emitted definitions, by Lean name.
    linked: Vec<String>,
    /// A contract it assumes is a callee's own theorem.
    #[serde(skip)]
    stated: bool,
    #[serde(flatten)]
    found: Found,
    /// The closed theorem (`closed`), for a theorem that assumes that
    /// functions of mpv's do what the port's do. Its absence says that the
    /// theorem assumes no such thing.
    #[serde(skip_serializing_if = "Option::is_none")]
    closed: Option<ClosedRow>,
    /// The theorem for a world that goes on between calls ([`seen`]), where
    /// the function has one.
    #[serde(skip_serializing_if = "Option::is_none")]
    seen: Option<SeenRow>,
}

/// What the search found for one theorem.
#[derive(Debug, Clone, Default, Serialize)]
struct Found {
    proved: Option<String>,
    open_reason: Option<String>,
    first_error: Option<String>,
    /// The tries behind the outcome, in order.
    tries: Vec<TryRecord>,
    /// The outcome is the cache's: nothing was run for it this time.
    cached: bool,
}

/// The closed theorem of a row's function.
#[derive(Debug, Clone, Serialize)]
struct ClosedRow {
    theorem: String,
    /// The structure of contracts it assumes.
    contracts: &'static str,
    /// It takes that the C run ends.
    ends: bool,
    #[serde(flatten)]
    found: Found,
}

impl ClosedRow {
    fn found(&mut self) -> (&str, &mut Found) {
        (&self.theorem, &mut self.found)
    }
}

/// The theorem of a row's function for a world that goes on between calls.
#[derive(Debug, Clone, Serialize)]
struct SeenRow {
    theorem: String,
    #[serde(flatten)]
    found: Found,
    /// Its closed theorem, as a row's own.
    #[serde(skip_serializing_if = "Option::is_none")]
    closed: Option<ClosedRow>,
}

impl Row {
    /// Where the row says what closes its theorem `open`.
    fn closed_of(&mut self, open: &str) -> Option<&mut Option<ClosedRow>> {
        if self.theorem.as_deref() == Some(open) {
            return Some(&mut self.closed);
        }
        let seen = self.seen.as_mut().filter(|s| s.theorem == open)?;
        Some(&mut seen.closed)
    }

    /// Everything the row says of a theorem: its own, the one for a world
    /// that goes on, and what closes each.
    fn founds(&mut self) -> Vec<(&str, &mut Found)> {
        let mut out = Vec::new();
        out.extend(self.theorem.as_deref().map(|t| (t, &mut self.found)));
        out.extend(self.closed.as_mut().map(ClosedRow::found));
        if let Some(s) = self.seen.as_mut() {
            out.push((s.theorem.as_str(), &mut s.found));
            out.extend(s.closed.as_mut().map(ClosedRow::found));
        }
        out
    }

    /// The row of the C function `c` of `file`, whose `status.json` entry
    /// is `e`, before anything is known of its pair.
    fn new(c: &str, file: &str, e: &Value) -> Self {
        Self {
            c: c.to_owned(),
            theorem: None,
            file: file.to_owned(),
            rust: None,
            rule: None,
            status: String::new(),
            shape: None,
            preconditions: vec![],
            assumptions: strings(e, "assumptions")
                .iter()
                .map(|s| s.split(':').next().unwrap_or(s).to_owned())
                .collect(),
            adjacency: e.get("adjacency").and_then(Value::as_bool) == Some(true),
            rust_axioms: vec![],
            contracts: vec![],
            linked: vec![],
            stated: false,
            found: Found::default(),
            closed: None,
            seen: None,
        }
    }
}

fn lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    for e in crate::fsx::read_dir(dir)? {
        let p = e?.path();
        if p.is_dir() {
            lean_files(&p, out)?;
        } else if p.extension().is_some_and(|x| x == "lean") {
            out.push(p);
        }
    }
    Ok(())
}

fn defs_of(files: &[PathBuf]) -> Result<BTreeMap<String, Def>> {
    let mut m = BTreeMap::new();
    for f in files {
        let text = crate::fsx::read_to_string(f)?;
        for d in lean::parse(&text) {
            m.insert(d.name.clone(), d);
        }
    }
    Ok(m)
}

/// The C prototypes of the selection, by (file name, function name).
type Protos = BTreeMap<(String, String), Proto>;

/// The C side of the selection as the front end reads it: the prototypes
/// (a `const void *` as what the function reads through it,
/// [`structs::read_as`]), and the layout of each struct a function takes a pointer to, by its
/// tag, from the first file that defines it, and of each file's own
/// `struct priv`, by `priv_<stem>`; and of those structs, the tagged
/// trees ([`tree`]), by tag.
fn c_side(entries: &[&Entry]) -> Result<CSide> {
    let mut protos = Protos::new();
    let mut records = BTreeMap::new();
    let mut trees = BTreeMap::new();
    let mut objects = BTreeMap::new();
    for e in entries {
        let loaded = frontend::load(e, true)?;
        objects.extend(sides::globals::of_unit(&e.file, &loaded.tu));
        let mut tags = BTreeSet::new();
        for f in &loaded.tu.functions {
            let base = f
                .def_file
                .rsplit('/')
                .next()
                .unwrap_or(&f.def_file)
                .to_owned();
            let proto = protos
                .entry((base, f.name.clone()))
                .or_insert_with(|| Proto {
                    params: f
                        .params
                        .iter()
                        .enumerate()
                        .map(|(i, p)| structs::read_as(f, i).unwrap_or_else(|| p.ty.to_string()))
                        .collect(),
                    ret: f.ret.to_string(),
                });
            tags.extend(
                proto
                    .params
                    .iter()
                    .filter_map(|p| structs::pointee_tag(p))
                    .filter(|t| !records.contains_key(*t))
                    .map(str::to_owned),
            );
        }
        add_records(e, &loaded.tu, &tags, &mut records)?;
        tree::add(e, &loaded.tu, &records, &mut trees)?;
    }
    Ok((protos, records, trees, objects))
}

/// What [`c_side`] gives; last, the file-scope objects, by the suffixes of
/// their Lean names ([`sides::globals::of_unit`]).
type CSide = (
    Protos,
    BTreeMap<String, Record>,
    BTreeMap<String, tree::CTree>,
    BTreeMap<String, sides::globals::CObject>,
);

/// Adds the layouts `e` gives of the structs `tags` by their tag, and of
/// the file's own `struct priv`, which a struct's `void *priv` points to
/// while the file's backend runs it, by `priv_<stem>`.
fn add_records(
    e: &Entry,
    tu: &TranslationUnit,
    tags: &BTreeSet<String>,
    records: &mut BTreeMap<String, Record>,
) -> Result<()> {
    let stem = Path::new(&e.file).file_stem().and_then(|s| s.to_str());
    let backend = stem.filter(|_| structs::defines(tu, structs::BACKEND_TAG));
    let mut wanted = tags.clone();
    if backend.is_some() {
        wanted.insert(structs::BACKEND_TAG.to_owned());
    }
    if wanted.is_empty() {
        return Ok(());
    }
    for r in structs::records(e, tu, &wanted)? {
        if let Some(stem) = backend.filter(|_| r.tag == structs::BACKEND_TAG) {
            let own = Record {
                owner: Some(stem.to_owned()),
                ..r.clone()
            };
            records.entry(own.key()).or_insert(own);
        }
        if tags.contains(&r.tag) {
            records.entry(r.tag.clone()).or_insert(r);
        }
    }
    Ok(())
}

fn strings(e: &Value, key: &str) -> Vec<String> {
    e.get(key)
        .and_then(Value::as_array)
        .map(|a| {
            a.iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect()
        })
        .unwrap_or_default()
}

pub(crate) fn run(entries: &[&Entry], opts: &Options) -> Result<String> {
    let status: Vec<Value> = serde_json::from_str(
        &std::fs::read_to_string(opts.c_project.join("status.json"))
            .context("reading status.json")?,
    )?;
    std::fs::create_dir_all(&opts.out)?;
    let (protos, records, trees, objects) = c_side(entries)?;
    let sides = Sides::load(protos, &records, &trees, objects, opts, &status)?;
    // The attempts of struct theorems import it.
    sides.write_structs()?;
    sides.write_trees()?;
    sides.write_closings()?;
    sides.write_strings()?;
    let mut rows = Vec::new();
    let mut goals = Vec::new();
    let mut reach = Vec::new();
    for e in &status {
        let (row, goal) = sides.pair(e);
        rows.push(row);
        if let Some((g, r)) = goal {
            goals.push(g);
            reach.push(r);
        }
    }
    // The attempts of the theorems that state contracts import them.
    sides.state_contracts(&mut goals);
    sides.write_stated()?;
    let tiers = search::tiers();
    let project = &sides.project;
    let closing = Closer::load(project)?;
    add_seen(&sides, &status, (&mut rows, &mut goals, &mut reach));
    let mut closed = closing.as_ref().map_or_else(Vec::new, |c| c.close(&goals));
    if !opts.only.is_empty() {
        for c in closed {
            match c.goal {
                Ok(g) => {
                    goals.push(g);
                    reach.push(closed::reach());
                }
                Err(why) if opts.only.contains(&closed::name(&c.open)) => {
                    anyhow::bail!("--only {}: {why}", closed::name(&c.open));
                }
                Err(_) => {}
            }
        }
        return search_only(opts, project, &goals, &reach, &tiers);
    }
    add_closed(&mut rows, &closed);
    if !opts.prove {
        write_outputs(opts, project, &goals, &tiers, None, &mut rows)?;
        return Ok(summary(&rows, &tiers));
    }
    clear_attempts(&project.out.join("attempts"));
    let mut outcomes = search_all(opts, project, (&goals, &reach), &tiers, &closed::is_closed)?;
    write_outputs(opts, project, &goals, &tiers, Some(&outcomes), &mut rows)?;
    // The closed theorems' proofs import the open ones' modules, so they
    // are searched once those are written, and only where there is one.
    closed.retain(|c| {
        outputs::found_of(&mut rows, &c.open).is_some_and(|found| found.proved.is_some())
    });
    let own: Vec<Goal> = closing
        .iter()
        .flat_map(|c| c.close(&goals))
        .filter(|c| closed.iter().any(|d| d.open == c.open))
        .filter_map(|c| c.goal.ok())
        .collect();
    if !own.is_empty() {
        let carried = |n: &str| goals.iter().any(|g| g.name == n);
        let reach = vec![closed::reach(); own.len()];
        let more = search_all(opts, project, (&own, &reach), &tiers, &carried)?;
        outcomes.extend(more);
        goals.extend(own);
        write_outputs(opts, project, &goals, &tiers, Some(&outcomes), &mut rows)?;
    }
    Ok(summary(&rows, &tiers))
}

/// Notes in each row the closed theorem its function has, before anything
/// is known of its proof.
fn add_closed(rows: &mut [Row], closed: &[Closed]) {
    for c in closed {
        let Some(slot) = rows.iter_mut().find_map(|r| r.closed_of(&c.open)) else {
            continue;
        };
        let (theorem, why) = match &c.goal {
            Ok(g) => (g.name.clone(), None),
            Err(why) => (String::new(), Some(why.clone())),
        };
        *slot = Some(ClosedRow {
            theorem,
            contracts: c.host,
            ends: c.ends,
            found: Found {
                open_reason: why,
                ..Found::default()
            },
        });
    }
}

/// Adds the theorems for a world that goes on between calls to the goals,
/// and notes each in its function's row.
fn add_seen(
    sides: &Sides,
    status: &[Value],
    (rows, goals, reach): (&mut [Row], &mut Vec<Goal>, &mut Vec<Reach>),
) {
    for (e, row) in status.iter().zip(rows) {
        let Some((g, r)) = sides.seen_pair(e) else {
            continue;
        };
        row.seen = Some(SeenRow {
            theorem: g.name.clone(),
            found: Found::default(),
            closed: None,
        });
        goals.push(g);
        reach.push(r);
    }
    goals.iter_mut().for_each(seen::settle);
}

/// What became of one theorem in a run.
#[derive(Debug, Clone)]
struct Outcome {
    entry: cache::Entry,
    cached: bool,
}

/// `lean --version`, as `lake env` finds it in `lake_dir`.
fn toolchain(lake_dir: &Path) -> Result<String> {
    let out = std::process::Command::new(crate::tools::lake())
        .args(["env", "lean", "--version"])
        .current_dir(lake_dir)
        .output()
        .context("running lake env lean --version (is Lean on PATH?)")?;
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// The cache's record of one try.
fn record(t: &Try) -> TryRecord {
    let result = match &t.failure {
        None => "proved".to_owned(),
        Some(Failure::Budget { at }) => format!("out of heartbeats at `{at}`"),
        Some(Failure::Unsolved(_)) => "unsolved goals".to_owned(),
        Some(Failure::Script(line)) => format!("script step failed: {line}"),
        Some(Failure::Axioms(a)) => format!("axioms not Lean's own: {a}"),
        Some(Failure::Stopped(why)) => format!("{}{why}", cache::STOPPED),
    };
    TryRecord {
        tier: t.tier,
        budget: t.budget,
        heartbeats: t.heartbeats,
        seconds: (t.seconds * 10.0).round() / 10.0,
        result,
        first_error: (!t.first_error.is_empty()).then(|| t.first_error.clone()),
    }
}

/// After a theorem's tries so far, the tier of the next, if it gets one:
/// never after a proof, never a third, and only where the failure points
/// to a tier that has what the theorem lacks.
fn next_tier(tries: &[Try], r: &Reach) -> Option<usize> {
    let last = tries.last()?;
    let failure = last.failure.as_ref()?;
    if tries.len() >= search::TRIES {
        return None;
    }
    match search::decide(last.tier, failure, r) {
        Next::Tier(t) => Some(t),
        Next::Stop(_) => None,
    }
}

/// Why a theorem is open after `tries`.
fn open_reason(tries: &[Try], r: &Reach, tiers: &[Tier]) -> String {
    let Some((last, failure)) = tries.last().and_then(|t| Some((t, t.failure.as_ref()?))) else {
        return String::new();
    };
    match search::decide(last.tier, failure, r) {
        Next::Stop(why) => why,
        Next::Tier(t) => format!(
            "{} tries made; {} would be next",
            tries.len(),
            tiers.get(t).map_or("another tier", |t| t.label.as_str())
        ),
    }
}

/// The search of the theorems `opts.only` names alone, each from its
/// predicted tier, with neither the cache nor any output file: a report
/// of the tries. Without `--prove`, only the tier each would start at
/// and, for a C loop no template takes, the reason.
fn search_only(
    opts: &Options,
    project: &Project,
    goals: &[Goal],
    reach: &[Reach],
    tiers: &[Tier],
) -> Result<String> {
    let mut first = Vec::new();
    for name in &opts.only {
        let Some(i) = goals.iter().position(|g| &g.name == name) else {
            anyhow::bail!("--only {name}: no theorem of that name is generated");
        };
        let tier = reach.get(i).map_or(0, search::predict);
        first.push(Job { goal: i, tier });
    }
    if !opts.prove {
        let mut s = String::new();
        for job in &first {
            let (Some(g), Some(r)) = (goals.get(job.goal), reach.get(job.goal)) else {
                continue;
            };
            let label = tiers.get(job.tier).map_or("?", |t| t.label.as_str());
            let _ = writeln!(s, "{}: starts at {label}", g.name);
            if let CLoop::NoTemplate(why) = &r.c_loop {
                let _ = writeln!(s, "{}: {}: {why}", g.name, search::C_LOOP);
            }
        }
        return Ok(s);
    }
    // What these theorems' files import; the others' imports stay as they are.
    prove::build_imports(project, first.iter().filter_map(|j| goals.get(j.goal)))?;
    let next = |g: usize, tries: &[Try]| next_tier(tries, reach.get(g)?);
    let work = project.out.join("attempts");
    let tries = prove::run(goals, tiers, &first, &next, project, &work, opts.jobs)?;
    let mut s = String::new();
    for job in &first {
        let (Some(g), Some(r), Some(ts)) = (
            goals.get(job.goal),
            reach.get(job.goal),
            tries.get(job.goal),
        ) else {
            continue;
        };
        let label = |t: usize| tiers.get(t).map_or("?", |t| t.label.as_str());
        for t in ts {
            let _ = writeln!(
                s,
                "{}: {}: {} ({:.1} s, {} of {} heartbeats)",
                g.name,
                label(t.tier),
                record(t).result,
                t.seconds,
                t.heartbeats
                    .map_or_else(|| "?".to_owned(), |h| h.to_string()),
                t.budget
            );
        }
        if ts.last().is_some_and(|t| t.failure.is_some()) {
            let _ = writeln!(s, "{}: open: {}", g.name, open_reason(ts, r, tiers));
        }
    }
    if opts.keep {
        let found: Vec<(&Goal, &Reach, &[Try])> = first
            .iter()
            .filter_map(|j| {
                let ts = tries.get(j.goal)?.as_slice();
                Some((goals.get(j.goal)?, reach.get(j.goal)?, ts))
            })
            .collect();
        keep_proved(opts, project, tiers, &found)?;
    }
    Ok(s)
}

/// Writes the module and the cache entry of each theorem of `found` that
/// its tries proved, as [`search_all`] would; the other entries and
/// modules stay as they are.
fn keep_proved(
    opts: &Options,
    project: &Project,
    tiers: &[Tier],
    found: &[(&Goal, &Reach, &[Try])],
) -> Result<()> {
    let cache_path = project.out.join("tiers.json");
    let running = cache::Running::new(&cache_path, &cache::load(&cache_path));
    let global = cache::global_key(project, tiers, &toolchain(&opts.lake_dir)?)?;
    for (g, r, ts) in found {
        let entry = searched(&cache::key(&global, g), ts, r, tiers).entry;
        let Some(tier) = entry.proved.and_then(|t| tiers.get(t)) else {
            continue;
        };
        outputs::write_module(project, g, tier, entry.axioms.as_deref())?;
        running.keep(&g.name, entry);
    }
    Ok(())
}

/// The search: theorems whose cache entry holds for their key now are
/// not run; the rest start at their predicted tier, the longest expected
/// first. The cache keeps the entries of the theorems searched, and those
/// whose names `carried` takes.
fn search_all(
    opts: &Options,
    project: &Project,
    (goals, reach): (&[Goal], &[Reach]),
    tiers: &[Tier],
    carried: &dyn Fn(&str) -> bool,
) -> Result<Vec<Outcome>> {
    prove::build_imports(project, goals)?;
    let cache_path = project.out.join("tiers.json");
    let mut old = cache::load(&cache_path);
    let mut new_cache = cache::Cache::default();
    for (name, e) in &old.theorems {
        if carried(name) {
            new_cache.theorems.insert(name.clone(), e.clone());
        }
    }
    if opts.no_cache {
        old.theorems.retain(|n, _| carried(n));
    }
    let global = cache::global_key(project, tiers, &toolchain(&opts.lake_dir)?)?;
    let keys: Vec<String> = goals.iter().map(|g| cache::key(&global, g)).collect();
    let mut out: Vec<Option<Outcome>> = vec![None; goals.len()];
    let mut first = Vec::new();
    for (i, (g, k)) in goals.iter().zip(&keys).enumerate() {
        let entry = old.theorems.get(&g.name);
        if let (Some(e), Some(slot)) = (entry.filter(|e| e.holds_for(k)), out.get_mut(i)) {
            *slot = Some(Outcome {
                entry: e.clone(),
                cached: true,
            });
            continue;
        }
        let tier = reach.get(i).map_or(0, search::predict);
        // A stale entry's time still estimates the cost; a theorem with
        // none goes first, as possibly the longest.
        let cost = entry.map_or(f64::INFINITY, cache::Entry::seconds);
        first.push((cost, Job { goal: i, tier }));
    }
    first.sort_by(|a, b| b.0.total_cmp(&a.0));
    let first: Vec<Job> = first.into_iter().map(|(_, j)| j).collect();
    progress(format_args!(
        "achates equiv: {} theorems, {} from the cache, {} to search",
        goals.len(),
        goals.len() - first.len(),
        first.len()
    ));
    let work = project.out.join("attempts");
    // Each theorem's entry is saved as its search ends, so that a run
    // stopped part way leaves what it found to the next.
    let running = cache::Running::new(&cache_path, &old);
    let next = |g: usize, ts: &[Try]| {
        let r = reach.get(g)?;
        let n = next_tier(ts, r);
        if let (None, Some(goal), Some(k)) = (n, goals.get(g), keys.get(g)) {
            running.keep(&goal.name, searched(k, ts, r, tiers).entry);
        }
        n
    };
    let tries = prove::run(goals, tiers, &first, &next, project, &work, opts.jobs)?;
    for (i, g) in goals.iter().enumerate() {
        let (Some(slot), Some(k)) = (out.get_mut(i), keys.get(i)) else {
            continue;
        };
        let ts = tries.get(i).map(Vec::as_slice).unwrap_or_default();
        if slot.is_none() {
            let r = reach.get(i).cloned().unwrap_or_default();
            *slot = Some(searched(k, ts, &r, tiers));
        }
        // A Lean run that stopped says nothing about the theorem: its entry
        // is kept, so that the outputs can be written from the cache again,
        // but the next run does not take it (`Entry::holds_for`) and
        // searches the theorem again.
        if let Some(o) = slot {
            new_cache.theorems.insert(g.name.clone(), o.entry.clone());
        }
    }
    cache::save(&cache_path, &new_cache)?;
    Ok(out.into_iter().flatten().collect())
}

/// Removes the attempt files an earlier run left in `work`.
fn clear_attempts(work: &Path) {
    let Ok(dir) = std::fs::read_dir(work) else {
        return;
    };
    for e in dir.flatten() {
        if e.path().extension().is_some_and(|x| x == "lean") {
            let _ = std::fs::remove_file(e.path());
        }
    }
}

/// The outcome of a theorem searched in this run, with the key `k`.
fn searched(k: &str, ts: &[Try], r: &Reach, tiers: &[Tier]) -> Outcome {
    let proved = ts.last().filter(|t| t.failure.is_none());
    Outcome {
        entry: cache::Entry {
            key: k.to_owned(),
            proved: proved.map(|t| t.tier),
            reason: proved.is_none().then(|| open_reason(ts, r, tiers)),
            tries: ts.iter().map(record).collect(),
            axioms: proved.and_then(|t| t.axioms.clone()),
        },
        cached: false,
    }
}

/// A progress line on stderr. The search goes on if stderr is closed.
fn progress(line: std::fmt::Arguments<'_>) {
    use std::io::Write as _;
    let _ = writeln!(std::io::stderr(), "{line}");
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn failed(tier: usize, failure: Failure) -> Try {
        Try {
            tier,
            budget: 1,
            heartbeats: None,
            seconds: 1.0,
            failure: Some(failure),
            first_error: "e".into(),
            axioms: None,
        }
    }

    #[test]
    fn a_theorem_gets_at_most_two_tries() {
        let r = Reach {
            args: search::Args::Bstrs,
            branches: true,
            ..Reach::default()
        };
        let branch = Failure::Unsolved(search::Residual {
            branch: true,
            ..search::Residual::default()
        });
        let memory = Failure::Unsolved(search::Residual {
            memory: search::Left::Memory,
            ..search::Residual::default()
        });
        // An `if` left at tier 0 points to tier 1.
        let one = [failed(0, branch.clone())];
        assert_eq!(next_tier(&one, &r), Some(1));
        // Memory left at tier 1 points to tier 2, but that would be a
        // third try.
        let two = [failed(0, branch), failed(1, memory.clone())];
        assert_eq!(search::decide(1, &memory, &r), Next::Tier(2));
        assert_eq!(next_tier(&two, &r), None);
        let tiers = search::tiers();
        assert_eq!(
            open_reason(&two, &r, &tiers),
            "2 tries made; tier 2 would be next"
        );
        // A proof ends the search.
        let mut proved = failed(2, memory);
        proved.failure = None;
        assert_eq!(next_tier(&[proved], &r), None);
    }

    #[test]
    fn a_row_says_why_its_theorem_is_not_closed() {
        let mut row = Row::new("f", "a.c", &Value::Null);
        row.theorem = Some("f".to_owned());
        let mut rows = [row];
        let closed = Closed {
            open: "f".to_owned(),
            host: "IoHost",
            ends: false,
            goal: Err("no field for `h`".to_owned()),
        };
        add_closed(&mut rows, &[closed]);
        let found = rows.iter().filter_map(|r| r.closed.as_ref());
        let why: Vec<_> = found.map(|c| c.found.open_reason.as_deref()).collect();
        assert_eq!(why, [Some("no field for `h`")]);
    }

    #[test]
    fn a_try_whose_lean_stopped_is_kept_but_not_taken_from_the_cache() {
        let r = Reach::default();
        let tiers = search::tiers();
        let stopped = failed(9, Failure::Stopped("lean exited with signal: 9".into()));
        let o = searched("k", &[stopped], &r, &tiers);
        assert!(o.entry.stopped());
        assert!(!o.entry.holds_for("k"));
        let open = searched("k", &[failed(9, Failure::Script("e".into()))], &r, &tiers);
        assert!(!open.entry.stopped());
        assert!(open.entry.holds_for("k"));
    }

    #[test]
    fn a_try_is_kept_with_its_result_and_its_time_to_a_tenth() {
        let of = |failure: Option<Failure>| {
            let mut t = failed(3, Failure::Script(String::new()));
            t.failure = failure;
            t.seconds = 12.345;
            record(&t)
        };
        let r = of(Some(Failure::Budget { at: "whnf".into() }));
        assert_eq!((r.tier, r.budget), (3, 1));
        assert!((r.seconds - 12.3).abs() < 1e-9, "{}", r.seconds);
        assert_eq!(r.result, "out of heartbeats at `whnf`");
        assert_eq!(r.first_error.as_deref(), Some("e"));
        assert_eq!(of(None).result, "proved");
        assert_eq!(
            of(Some(Failure::Axioms("x".into()))).result,
            "axioms not Lean's own: x"
        );
    }

    #[test]
    fn only_an_earlier_runs_attempts_are_removed() {
        let dir = std::env::temp_dir().join(format!("achates-attempts-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a directory");
        for f in ["a.lean", "b.lean", "cache.json"] {
            std::fs::write(dir.join(f), "x").expect("a file");
        }
        clear_attempts(&dir);
        let left: Vec<_> = std::fs::read_dir(&dir)
            .expect("the directory")
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert_eq!(left, ["cache.json"]);
        std::fs::remove_dir_all(&dir).expect("removed");
        // A first run has no directory to clear.
        clear_attempts(&dir);
    }
}
