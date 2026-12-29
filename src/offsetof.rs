//! The text of each `offsetof`, so that clang can evaluate it as a probe.
//!
//! clang's JSON prints an `OffsetOfExpr` with neither its type nor its
//! member designator, and the range it gives lies in the macro `offsetof`
//! of `<stddef.h>`. The preprocessed file has no macros: there the range
//! covers `__builtin_offsetof(type, designator)` itself. Achates parses the
//! preprocessed file too and pairs the two syntax trees: they are of one
//! program, so the n-th `OffsetOfExpr` of a top-level declaration in one is
//! the n-th of the same declaration in the other.

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use anyhow::Result;
use serde_json::Value;

use crate::clang::{self, RawTu};
use crate::compdb::{ClangArgs, Entry};
use crate::convert::{inner, kind, text};

/// A top-level declaration: its kind, its name, and how many before it in
/// the dump have that kind and name.
type DeclKey = (String, String, usize);

/// The `OffsetOfExpr` nodes under `v`, in the order clang printed them.
fn collect<'v>(v: &'v Value, out: &mut Vec<&'v Value>) {
    if kind(v) == "OffsetOfExpr" {
        out.push(v);
    }
    for c in inner(v) {
        collect(c, out);
    }
    if let Some(a) = v.get("array_filler").and_then(Value::as_array) {
        for c in a {
            collect(c, out);
        }
    }
}

/// Every top-level declaration that holds an `offsetof`, with its nodes.
fn by_decl(raw: &RawTu) -> HashMap<DeclKey, Vec<&Value>> {
    let mut seen: HashMap<(String, String), usize> = HashMap::new();
    let mut out = HashMap::new();
    for d in raw
        .functions
        .iter()
        .chain(&raw.header_functions)
        .chain(&raw.decls)
    {
        let name = (kind(d).to_owned(), text(d, "name").unwrap_or("").to_owned());
        let n = seen.entry(name.clone()).or_default();
        let mut nodes = Vec::new();
        collect(d, &mut nodes);
        if !nodes.is_empty() {
            out.insert((name.0, name.1, *n), nodes);
        }
        *n += 1;
    }
    out
}

/// The source text a node of the preprocessed file covers.
fn covered<'s>(src: &'s [u8], v: &Value) -> Option<&'s str> {
    let r = v.get("range")?;
    let at =
        |l: &str, k: &str| -> Option<usize> { usize::try_from(r.get(l)?.get(k)?.as_u64()?).ok() };
    let (start, end) = (at("begin", "offset")?, at("end", "offset")?);
    let bytes = src.get(start..end.checked_add(at("end", "tokLen")?)?)?;
    std::str::from_utf8(bytes).ok()
}

static COUNTER: AtomicUsize = AtomicUsize::new(0);

/// The preprocessed text of the entry, and clang's syntax tree of it.
fn preprocessed(entry: &Entry, args: &ClangArgs) -> Result<(Vec<u8>, RawTu)> {
    let mut cmd = args.flags.clone();
    cmd.push("-E".into());
    cmd.push(entry.file.clone());
    let src = clang::run(entry, &cmd, "preprocessor")?;
    let dir = std::env::temp_dir().join(format!(
        "achates-offsetof-{}-{}",
        std::process::id(),
        COUNTER.fetch_add(1, Ordering::Relaxed)
    ));
    crate::fsx::create_dir_all(&dir)?;
    let path = dir.join("preprocessed.i");
    let parsed = crate::fsx::write(&path, &src).and_then(|()| {
        let mut cmd = args.flags.clone();
        cmd.extend(["-fsyntax-only", "-Xclang", "-ast-dump=json"].map(String::from));
        cmd.push(path.display().to_string());
        let out = clang::run(entry, &cmd, "syntax tree of the preprocessed file")?;
        clang::parse_ast(entry, &out)
    });
    let _ = std::fs::remove_dir_all(&dir);
    Ok((src, parsed?))
}

/// For each `OffsetOfExpr` of `raw`, by node id, the `__builtin_offsetof`
/// expression it is, or why it could not be found.
pub(crate) fn texts(
    entry: &Entry,
    args: &ClangArgs,
    raw: &RawTu,
) -> Result<HashMap<String, Result<String, String>>> {
    let mine = by_decl(raw);
    if mine.is_empty() {
        return Ok(HashMap::new());
    }
    let (src, pre) = preprocessed(entry, args)?;
    let theirs = by_decl(&pre);
    let mut out = HashMap::new();
    for (key, nodes) in mine {
        let found = theirs.get(&key).filter(|t| t.len() == nodes.len());
        for (i, v) in nodes.iter().enumerate() {
            let t = found
                .and_then(|t| t.get(i))
                .and_then(|p| covered(&src, p))
                .filter(|t| t.starts_with("__builtin_offsetof"))
                .map(str::to_owned)
                .ok_or_else(|| {
                    "`offsetof` not found in the preprocessed file's syntax tree".to_owned()
                });
            out.insert(text(v, "id").unwrap_or("").to_owned(), t);
        }
    }
    Ok(out)
}
