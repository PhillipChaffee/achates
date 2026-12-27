//! From a compilation database entry to a [`TranslationUnit`].

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use anyhow::Result;
use serde_json::Value;

use crate::clang;
use crate::compdb::{self, Entry, normalize};
use crate::convert::{Unit, kind, raw_function_refs, tags_in, text};
use crate::ir::{Function, Global, Origin, RecordDef, TranslationUnit};
use crate::offsetof;
use crate::probe;
use crate::scan;
use crate::target;
use crate::types::{IntType, QualType, RecordKind, TagName, Type, TypeCtx, to_c};

#[derive(Debug)]
pub(crate) struct Loaded {
    pub(crate) tu: TranslationUnit,
    /// Arguments removed from the database's command line.
    pub(crate) stripped: Vec<String>,
}

/// Header functions with a body that the main file's functions reach
/// through references, transitively: calls and taken addresses both count,
/// since either way a back end needs the body.
fn reachable_headers(raw: &clang::RawTu) -> Vec<&Value> {
    let by_name: HashMap<&str, &Value> = raw
        .header_functions
        .iter()
        .filter_map(|f| Some((text(f, "name")?, f)))
        .collect();
    let mut todo = BTreeSet::new();
    for f in &raw.functions {
        raw_function_refs(f, &mut todo);
    }
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    while let Some(n) = todo.pop_first() {
        if !seen.insert(n.clone()) {
            continue;
        }
        if let Some(f) = by_name.get(n.as_str()) {
            out.push(*f);
            let mut more = BTreeSet::new();
            raw_function_refs(f, &mut more);
            todo.extend(more.into_iter().filter(|m| !seen.contains(m)));
        }
    }
    out
}

/// Keeps of the main file's functions those `only` names and those they
/// call, transitively, and returns the file-scope objects `only` names; an
/// error names what the file defines as neither.
fn keep_only(
    raw: &mut clang::RawTu,
    only: &BTreeSet<String>,
    file: &str,
    is_main: &dyn Fn(&str) -> bool,
) -> Result<BTreeSet<String>> {
    let by_name: HashMap<String, Value> = raw
        .functions
        .iter()
        .filter_map(|f| Some((text(f, "name")?.to_owned(), f.clone())))
        .collect();
    let object = |n: &str| {
        raw.decls.iter().any(|d| {
            text(d, "name") == Some(n)
                && kind(d) == "VarDecl"
                && text(d, "storageClass") != Some("extern")
                && clang::node_loc(d).is_some_and(|l| is_main(&l.file))
        })
    };
    let (mut todo, objects): (BTreeSet<String>, BTreeSet<String>) =
        only.iter().cloned().partition(|n| by_name.contains_key(n));
    if let Some(n) = objects.iter().find(|n| !object(n)) {
        anyhow::bail!("{file} defines no function or object `{n}`");
    }
    let mut keep = BTreeSet::new();
    while let Some(n) = todo.pop_first() {
        if let Some(f) = by_name.get(&n)
            && keep.insert(n)
        {
            let mut more = BTreeSet::new();
            raw_function_refs(f, &mut more);
            todo.extend(more.into_iter().filter(|m| !keep.contains(m)));
        }
    }
    raw.functions
        .retain(|f| text(f, "name").is_some_and(|n| keep.contains(n)));
    Ok(objects)
}

/// The definitions of `keys` and of every record their fields reach.
fn record_closure(
    unit: &mut Unit<'_>,
    keys: BTreeSet<(RecordKind, TagName)>,
    enum_names: &mut BTreeSet<TagName>,
) -> BTreeMap<(RecordKind, TagName), RecordDef> {
    let mut records = BTreeMap::new();
    let mut todo: Vec<_> = keys.into_iter().collect();
    while let Some(key) = todo.pop() {
        if records.contains_key(&key) {
            continue;
        }
        let def = unit.record_def(&key);
        let mut more = BTreeSet::new();
        for fld in def.fields.iter().flatten() {
            tags_in(&fld.ty, &mut more, enum_names);
        }
        todo.extend(more.into_iter().filter(|k| !records.contains_key(k)));
        records.insert(key, def);
    }
    records
}

/// The records, enums and globals the functions use.
fn used_names(
    functions: &[Function],
) -> (
    BTreeSet<(RecordKind, TagName)>,
    BTreeSet<TagName>,
    BTreeSet<String>,
) {
    let mut record_keys = BTreeSet::new();
    let mut enum_names = BTreeSet::new();
    let mut global_names = BTreeSet::new();
    for f in functions {
        for t in scan::types_of(f) {
            tags_in(t, &mut record_keys, &mut enum_names);
        }
        global_names.extend(f.globals.iter().cloned());
    }
    (record_keys, enum_names, global_names)
}

/// For each enum without a name that is the type of a member clang can be
/// asked about, an expression of that type: the member of a null pointer to
/// the record that has a C name, reached through its unnamed records.
fn unnamed_enum_members(
    records: &BTreeMap<(RecordKind, TagName), RecordDef>,
    enums: &BTreeSet<TagName>,
) -> Vec<(TagName, String)> {
    fn walk(
        records: &BTreeMap<(RecordKind, TagName), RecordDef>,
        def: &RecordDef,
        path: &str,
        depth: usize,
        out: &mut BTreeMap<TagName, String>,
    ) {
        for f in def.fields.iter().flatten() {
            // `_Generic` on a bit-field is not asked: compilers disagree
            // on the type it has there.
            if f.name.is_empty() || f.bit_width.is_some() {
                continue;
            }
            let here = format!("{path}{}", f.name);
            match &f.ty.ty {
                Type::Enum(n @ TagName::Anon(_)) => {
                    out.entry(n.clone()).or_insert(here);
                }
                Type::Record {
                    kind,
                    name: name @ TagName::Anon(_),
                } if depth < 8 => {
                    if let Some(d) = records.get(&(*kind, name.clone())) {
                        walk(records, d, &format!("{here}."), depth + 1, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeMap::new();
    for def in records.values() {
        let ty = QualType::plain(Type::Record {
            kind: def.kind,
            name: def.name.clone(),
        });
        if let Some(c) = to_c(&ty) {
            walk(records, def, &format!("(({c} *)0)->"), 0, &mut out);
        }
    }
    out.into_iter().filter(|(n, _)| enums.contains(n)).collect()
}

/// The integer type of the enum `n`, as the probes found it, or why there
/// is none.
fn underlying(
    probed: &HashMap<TagName, Result<IntType, String>>,
    n: &TagName,
) -> Result<IntType, String> {
    probed.get(n).cloned().unwrap_or_else(|| {
        Err(match n {
            TagName::Anon(_) => "anonymous enum that is not the type of a member of a named record: clang cannot be asked about a type without a name".into(),
            _ => "enum never defined in this unit".into(),
        })
    })
}

/// The globals the unit needs: those its functions name, those their
/// initialisers name in turn, and every one the main file defines with
/// external linkage. Adds the record and enum types they use.
fn global_closure(
    unit: &mut Unit<'_>,
    decls: &[Value],
    is_main: &dyn Fn(&str) -> bool,
    mut todo: BTreeSet<String>,
    record_keys: &mut BTreeSet<(RecordKind, TagName)>,
    enum_names: &mut BTreeSet<TagName>,
) -> BTreeMap<String, Global> {
    // A variable the main file defines with external linkage belongs to the
    // program whether or not a function of this file names it: another file
    // may.
    todo.extend(
        decls
            .iter()
            .filter(|d| {
                kind(d) == "VarDecl"
                    && text(d, "storageClass").is_none()
                    && clang::node_loc(d).is_some_and(|l| is_main(&l.file))
            })
            .filter_map(|d| text(d, "name").map(str::to_owned)),
    );
    let mut globals = BTreeMap::new();
    while let Some(name) = todo.pop_first() {
        if globals.contains_key(&name) {
            continue;
        }
        if let Some((g, named)) = unit.global(&name, is_main) {
            tags_in(&g.ty, record_keys, enum_names);
            if let Some(init) = &g.init {
                for t in scan::types_of_expr(init) {
                    tags_in(t, record_keys, enum_names);
                }
            }
            todo.extend(named);
            globals.insert(name, g);
        }
    }
    globals
}

pub(crate) fn load(entry: &Entry, with_inlines: bool) -> Result<Loaded> {
    let args = compdb::clang_args(entry)?;
    let target = target::query(entry, &args)?;
    let mut raw = clang::load_ast(entry, &args)?;
    let is_main = |f: &str| normalize(&entry.directory.join(f)) == entry.path;
    // A file taken in part brings only the objects asked for and what its
    // functions name.
    let whole = entry.only.is_none();
    let asked = match &entry.only {
        Some(only) => keep_only(&mut raw, only, &entry.file, &is_main)?,
        None => BTreeSet::new(),
    };
    let headers = if with_inlines {
        reachable_headers(&raw)
    } else {
        vec![]
    };
    let system = if headers.is_empty() {
        HashSet::new()
    } else {
        clang::system_files(entry, &args)?
    };
    let mut unit = Unit::new(TypeCtx::new(target.clone()), &raw);
    let mut roots: Vec<&Value> = raw
        .functions
        .iter()
        .chain(headers.iter().copied())
        .collect();
    roots.extend(raw.decls.iter().filter(|d| {
        whole && kind(d) == "VarDecl" && clang::node_loc(d).is_some_and(|l| is_main(&l.file))
    }));
    unit.offsetofs = offsetof::texts(entry, &args, &raw)?;
    let enum_types = probe::run(entry, &args, &mut unit, &roots)?;
    let def_file = |v: &Value| {
        clang::node_loc(v).map_or_else(String::new, |l| {
            normalize(&entry.directory.join(&l.file))
                .display()
                .to_string()
        })
    };
    let mut functions: Vec<Function> = raw
        .functions
        .iter()
        .map(|f| unit.function(f, Origin::MainFile, def_file(f)))
        .collect();
    for h in &headers {
        let file = def_file(h);
        let origin = if system.contains(std::path::Path::new(&file)) {
            Origin::SystemHeader
        } else {
            Origin::ProjectHeader
        };
        functions.push(unit.function(h, origin, file));
    }

    let (mut record_keys, mut enum_names, mut todo) = used_names(&functions);
    todo.extend(asked);
    let globals = global_closure(
        &mut unit,
        if whole { &raw.decls } else { &[] },
        &is_main,
        todo,
        &mut record_keys,
        &mut enum_names,
    );
    let records = record_closure(&mut unit, record_keys, &mut enum_names);
    let mut enum_types = enum_types;
    let unnamed = unnamed_enum_members(&records, &enum_names);
    enum_types.extend(probe::enums_of(entry, &args, &mut unit, &unnamed)?);
    let enums = enum_names
        .into_iter()
        .map(|n| {
            let def = unit.enum_def(&n, underlying(&enum_types, &n));
            (n, def)
        })
        .collect();
    Ok(Loaded {
        tu: TranslationUnit {
            file: entry.file.clone(),
            target,
            functions,
            records,
            enums,
            globals,
        },
        stripped: args.stripped,
    })
}
