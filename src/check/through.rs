//! Callbacks reached the way mpv reaches them: through a function of
//! another file, on a stream whose callbacks are the file's own.
//!
//! A file such as `stream_concat.c` keeps its state in `priv` and stores
//! its functions in the stream's callback members. The check gives the
//! functions of such a file streams of its own (`Stream::wired`); here it
//! also calls the functions of other files that call those members
//! (`stream_read_partial` calls `fill_buffer`) on such a stream. The C
//! harness includes the callbacks' file, so its static functions can be
//! stored, and links the caller from the library; bugs are planted in the
//! callbacks.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::check::input::Dictionary;
use crate::check::shape::{Plan, Shape, Shapes};
use crate::check::stream::{Stream, called_member};
use crate::check::supply::Supply;
use crate::check::{Region, Target, dictionary, module_name, own_cflags, regions};
use crate::compdb::Entry;
use crate::emit::order::for_each_expr;
use crate::emit::project::emitted;
use crate::emit::{Analysis, Row};
use crate::ir::{ExprKind, Linkage};

/// How deep the search for a call through a member goes, in calls to
/// static functions of the caller's own file.
const MAX_DEPTH: usize = 3;

/// The stream of one file whose functions store callbacks.
struct Wired<'a> {
    unit: usize,
    entry: &'a Entry,
    stream: Stream,
    /// The file the callbacks are defined in.
    def_file: PathBuf,
}

/// The first wired stream a function of each unit takes, whatever
/// functions the run is limited to.
fn wired_streams<'a>(a: &Analysis, shapes: &Shapes<'_>, entries: &[&'a Entry]) -> Vec<Wired<'a>> {
    let mut out: Vec<Wired<'a>> = Vec::new();
    for r in a.rows.iter().filter(|r| emitted(r)) {
        let Some(unit) = a.unit_of(&r.key) else {
            continue;
        };
        if out.iter().any(|w| w.unit == unit) {
            continue;
        }
        let (Ok(plan), Some(entry), Some((f, _, _))) =
            (shapes.plan(&r.key), entries.get(unit), a.function(&r.key))
        else {
            continue;
        };
        let stream = plan.params.into_iter().find_map(|(_, s)| match s {
            Shape::Stream(st) if !st.wired.is_empty() => Some(*st),
            _ => None,
        });
        if let Some(stream) = stream {
            out.push(Wired {
                unit,
                entry,
                stream,
                def_file: PathBuf::from(&f.def_file),
            });
        }
    }
    out
}

/// The callback members `key` calls, each with the fewest calls to static
/// functions of its file it takes to get there.
fn reached(a: &Analysis, key: &str) -> Vec<(String, usize)> {
    let mut out: Vec<(String, usize)> = Vec::new();
    let mut seen = BTreeSet::new();
    let mut level = vec![key.to_owned()];
    for depth in 0..=MAX_DEPTH {
        let mut next = Vec::new();
        for k in level {
            if !seen.insert(k.clone()) {
                continue;
            }
            let Some((f, _, _)) = a.function(&k) else {
                continue;
            };
            for_each_expr(&f.body, &mut |e| {
                if let Some(m) = called_member(e)
                    && !out.iter().any(|(x, _)| x == m)
                {
                    out.push((m.to_owned(), depth));
                }
                if let ExprKind::Call {
                    direct: Some(name), ..
                } = &e.kind
                    && let Some(c) = a.resolve(&k, name)
                    && a.unit_of(&c) == a.unit_of(key)
                    && a.function(&c)
                        .is_some_and(|(g, _, _)| g.linkage == Linkage::Internal)
                {
                    next.push(c);
                }
            });
        }
        level = next;
    }
    out
}

/// A function of the selection that takes a stream, its plan, and the
/// callback members it reaches with their depth.
#[derive(Clone)]
struct Caller<'a> {
    row: &'a Row,
    plan: Plan,
    members: Vec<(String, usize)>,
}

impl Caller<'_> {
    fn depth(&self, member: &str) -> Option<usize> {
        self.members
            .iter()
            .find(|(m, _)| m == member)
            .map(|(_, d)| *d)
    }
}

/// A plan in which every stream parameter is a stream of `w`.
fn on_stream(plan: &Plan, w: &Wired<'_>) -> Plan {
    let mut p = plan.clone();
    for (_, s) in &mut p.params {
        if matches!(s, Shape::Stream(_)) {
            *s = Shape::Stream(Box::new(w.stream.clone()));
        }
    }
    p
}

/// The functions to call on streams of `w`: for each callback, those that
/// reach it in the fewest calls, among `callers`.
fn chosen(w: &Wired<'_>, callers: &[Caller<'_>]) -> Vec<usize> {
    let mut out = BTreeSet::new();
    for wire in &w.stream.wired {
        let Some(best) = callers.iter().filter_map(|c| c.depth(&wire.member)).min() else {
            continue;
        };
        out.extend(
            callers
                .iter()
                .enumerate()
                .filter(|(_, c)| c.depth(&wire.member) == Some(best))
                .map(|(i, _)| i),
        );
    }
    out.into_iter().collect()
}

/// Bugs are planted in the callbacks the caller reaches, and in what they
/// call in their file.
fn callback_regions(a: &Analysis, w: &Wired<'_>, members: &[(String, usize)]) -> Vec<Region> {
    let mut out: Vec<Region> = Vec::new();
    for wire in &w.stream.wired {
        if !members.iter().any(|(m, _)| *m == wire.member) {
            continue;
        }
        let Some(row) = a.rows.iter().find(|r| r.key == wire.key) else {
            continue;
        };
        for r in regions(a, row, &w.def_file, &w.entry.path) {
            if !out.contains(&r) {
                out.push(r);
            }
        }
    }
    out
}

/// The functions of the selection, among those `wanted`, that take a
/// stream and that a C file of another unit can call.
fn callers<'a>(
    a: &'a Analysis,
    shapes: &Shapes<'_>,
    wanted: &dyn Fn(&Row) -> bool,
) -> Vec<Caller<'a>> {
    a.rows
        .iter()
        .filter(|r| emitted(r) && wanted(r))
        .filter(|r| {
            a.function(&r.key)
                .is_some_and(|(f, _, _)| f.linkage == Linkage::External)
        })
        .filter_map(|r| {
            let plan = shapes.plan(&r.key).ok()?;
            plan.params
                .iter()
                .any(|(_, s)| matches!(s, Shape::Stream(_)))
                .then(|| Caller {
                    row: r,
                    plan,
                    members: reached(a, &r.key),
                })
        })
        .collect()
}

/// Supplies what `row` calls, the callbacks of `w`, and what the harness
/// calls to make the streams of `plan`.
fn provide(a: &Analysis, supply: &mut Supply, row: &Row, w: &Wired<'_>, plan: &Plan) {
    let helpers = plan.helpers();
    let helper_exts = a
        .rows
        .iter()
        .filter(|r| helpers.contains(&r.key))
        .flat_map(|r| &r.res.exts);
    for e in row
        .res
        .exts
        .iter()
        .chain(w.stream.wired.iter().map(|x| &x.key))
        .chain(helper_exts)
    {
        supply.provide(a, e, &mut Vec::new());
    }
}

/// The constants of `row` and of the callbacks of `w`, for the generator.
fn merged_dictionary(a: &Analysis, row: &Row, w: &Wired<'_>) -> Dictionary {
    let mut dict = dictionary(a, &row.key);
    for wire in &w.stream.wired {
        let d = dictionary(a, &wire.key);
        dict.strings.extend(d.strings);
        dict.ints.extend(d.ints);
    }
    dict.strings.sort();
    dict.strings.dedup();
    dict.ints.sort_unstable();
    dict.ints.dedup();
    dict
}

/// The targets that call a function of another file on streams of each
/// file whose functions store callbacks; `wanted` limits the callers.
pub(super) fn targets<'a>(
    a: &'a Analysis,
    entries: &[&Entry],
    supply: &mut Supply,
    wanted: &dyn Fn(&Row) -> bool,
    cflags: Option<&Vec<String>>,
) -> Vec<Target<'a>> {
    let shapes = Shapes::new(a);
    let callers = callers(a, &shapes, wanted);
    let mut out = Vec::new();
    for w in wired_streams(a, &shapes, entries) {
        let here: Vec<_> = callers
            .iter()
            .filter(|c| a.unit_of(&c.row.key) != Some(w.unit))
            .cloned()
            .collect();
        for i in chosen(&w, &here) {
            let Some(Caller { row, plan, members }) = here.get(i) else {
                continue;
            };
            let row = *row;
            let plan = on_stream(plan, &w);
            provide(a, supply, row, &w, &plan);
            let stem = Path::new(&w.entry.path)
                .file_stem()
                .map_or_else(String::new, |s| s.to_string_lossy().into_owned());
            out.push(Target {
                row,
                id: format!("{}@{}", row.key, w.entry.path.display()),
                via: Some(w.entry.path.display().to_string()),
                module: format!(
                    "V{}",
                    module_name(out.len(), &format!("{}_{stem}", row.name))
                ),
                needs: supply.needs(a, row),
                regions: callback_regions(a, &w, members),
                def_file: w.def_file.clone(),
                main_file: w.entry.path.clone(),
                plan,
                dict: merged_dictionary(a, row, &w),
                cflags: cflags.cloned().unwrap_or_else(|| own_cflags(w.entry)),
                cwd: w.entry.directory.clone(),
            });
        }
    }
    out
}
