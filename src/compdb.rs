//! Reading `compile_commands.json`, choosing entries, and turning a gcc
//! command line into one clang accepts.

use std::collections::{BTreeSet, HashSet};
use std::path::{Component, Path, PathBuf};

use anyhow::{Context as _, Result, bail};
use serde::Deserialize;

#[derive(Debug, Deserialize)]
struct RawEntry {
    directory: String,
    file: String,
    command: Option<String>,
    arguments: Option<Vec<String>>,
}

/// One translation unit from the compilation database.
#[derive(Debug, Clone)]
pub(crate) struct Entry {
    pub(crate) directory: PathBuf,
    /// The file as the database spells it; clang echoes this spelling back.
    pub(crate) file: String,
    /// Absolute, lexically normalized path of the file.
    pub(crate) path: PathBuf,
    /// Full argument vector, compiler included.
    pub(crate) argv: Vec<String>,
    /// The functions to take from the file, with those of its functions
    /// they call; every function when `None`.
    pub(crate) only: Option<BTreeSet<String>>,
}

pub(crate) fn load(path: &Path) -> Result<Vec<Entry>> {
    let text = std::fs::read_to_string(path)
        .with_context(|| format!("reading compilation database {}", path.display()))?;
    let raw: Vec<RawEntry> = serde_json::from_str(&text)
        .with_context(|| format!("parsing compilation database {}", path.display()))?;
    let db_dir = path.parent().unwrap_or_else(|| Path::new("."));
    let mut seen = HashSet::new();
    let mut entries = Vec::new();
    for r in raw {
        let directory = normalize(&db_dir.join(&r.directory));
        let file_path = normalize(&directory.join(&r.file));
        let argv = match (r.arguments, r.command) {
            (Some(a), _) => a,
            (None, Some(c)) => {
                shell_split(&c).with_context(|| format!("splitting the command for {}", r.file))?
            }
            (None, None) => bail!("entry for {} has neither `arguments` nor `command`", r.file),
        };
        // A file compiled twice would be surveyed twice; the first command wins.
        if seen.insert(file_path.clone()) {
            entries.push(Entry {
                directory,
                file: r.file,
                path: file_path,
                argv,
                only: None,
            });
        }
    }
    Ok(entries)
}

/// Lexical normalization: no symlink resolution, so paths stay comparable
/// with the spellings clang prints.
pub(crate) fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// A selector is a path prefix, or a glob when it contains `*` or `?`. It
/// matches when the file's absolute path, or any trailing run of its
/// components, matches; so `misc/` selects `/x/.mpv/misc/bstr.c`.
pub(crate) fn select<'a>(entries: &'a [Entry], selector: &str) -> Result<Vec<&'a Entry>> {
    let is_glob = selector.contains(['*', '?']);
    let picked: Vec<&Entry> = entries
        .iter()
        .filter(|e| {
            suffixes(&e.path).iter().any(|s| {
                if is_glob {
                    glob_match(selector, s)
                } else {
                    s.starts_with(selector)
                }
            })
        })
        .collect();
    if picked.is_empty() {
        bail!("selector `{selector}` matches no file in the compilation database");
    }
    Ok(picked)
}

/// The entries of several selectors, each file once. A selector
/// `<files>:<f>,<g>` takes only the functions `f` and `g` of the files
/// `<files>` selects (and the functions of the file they call); a file
/// that one selector takes whole stays whole.
pub(crate) fn select_all(entries: &[Entry], selectors: &[String]) -> Result<Vec<Entry>> {
    let mut out: Vec<Entry> = Vec::new();
    for sel in selectors {
        let (files, only) = match sel.split_once(':') {
            Some((files, names)) => {
                let names: BTreeSet<String> = names
                    .split(',')
                    .filter(|n| !n.is_empty())
                    .map(str::to_owned)
                    .collect();
                if names.is_empty() {
                    bail!("selector `{sel}` names no function after `:`");
                }
                (files, Some(names))
            }
            None => (sel.as_str(), None),
        };
        for e in select(entries, files)? {
            match out.iter_mut().find(|o| o.path == e.path) {
                None => out.push(Entry {
                    only: only.clone(),
                    ..e.clone()
                }),
                Some(o) => match (&mut o.only, &only) {
                    (Some(have), Some(more)) => have.extend(more.iter().cloned()),
                    (have @ Some(_), None) => *have = None,
                    (None, _) => {}
                },
            }
        }
    }
    Ok(out)
}

fn suffixes(p: &Path) -> Vec<String> {
    let full = p.to_string_lossy().into_owned();
    let mut out = vec![full.clone()];
    let mut rest = full.as_str();
    while let Some(i) = rest.find('/') {
        rest = rest.get(i + 1..).unwrap_or("");
        if !rest.is_empty() {
            out.push(rest.to_owned());
        }
    }
    out
}

/// `*` matches within one path component, `**` across components, `?` one
/// character other than `/`.
pub(crate) fn glob_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    glob_rec(&p, &t)
}

fn glob_rec(p: &[char], t: &[char]) -> bool {
    match p.split_first() {
        None => t.is_empty(),
        Some(('*', rest)) => {
            let (cross, rest) = match rest.split_first() {
                Some(('*', r)) => (true, r),
                _ => (false, rest),
            };
            (0..=t.len()).any(|i| {
                let (skipped, tail) = t.split_at(i);
                (cross || !skipped.contains(&'/')) && glob_rec(rest, tail)
            })
        }
        Some(('?', rest)) => {
            matches!(t.split_first(), Some((c, tail)) if *c != '/' && glob_rec(rest, tail))
        }
        Some((c, rest)) => {
            matches!(t.split_first(), Some((d, tail)) if d == c && glob_rec(rest, tail))
        }
    }
}

/// gcc accepts these and clang 18 rejects them with "unknown argument"
/// (each checked against clang 18.1.3). Unknown `-W` options only warn and
/// are silenced with `-Wno-unknown-warning-option` instead.
pub(crate) const GCC_ONLY_FLAGS: &[&str] = &[
    "-fconserve-stack",
    "-fipa-pta",
    "-fno-allow-store-data-races",
    "-fno-var-tracking-assignments",
    "-fvar-tracking",
    "-fno-ipa-cp-clone",
    "-fanalyzer",
    "-fno-gnu-unique",
];
pub(crate) const GCC_ONLY_PREFIXES: &[&str] = &["-flto-partition="];

/// Flags whose value is the next argument.
const TAKES_VALUE: &[&str] = &[
    "-I",
    "-D",
    "-U",
    "-include",
    "-imacros",
    "-isystem",
    "-iquote",
    "-idirafter",
    "-isysroot",
    "--sysroot",
    "-x",
    "-target",
    "-Xclang",
    "-Xpreprocessor",
];

/// Arguments for clang, without compiler name, source file, outputs or
/// dependency-file flags.
#[derive(Debug, Clone)]
pub(crate) struct ClangArgs {
    pub(crate) flags: Vec<String>,
    /// Every argument removed, in order, for the report.
    pub(crate) stripped: Vec<String>,
}

/// An argument that names an output or dependency file, or that clang
/// does not take.
fn is_stripped(a: &str) -> bool {
    let output_or_dep = matches!(a, "-c" | "-M" | "-MM" | "-MD" | "-MMD" | "-MP" | "-MG")
        || a.starts_with("-Wp,-M")
        || a.starts_with("-o");
    output_or_dep
        || GCC_ONLY_FLAGS.contains(&a)
        || GCC_ONLY_PREFIXES.iter().any(|p| a.starts_with(p))
}

pub(crate) fn clang_args(entry: &Entry) -> Result<ClangArgs> {
    let mut flags = Vec::new();
    let mut stripped = Vec::new();
    let mut found_source = false;
    let mut it = entry.argv.iter().skip(1);
    while let Some(a) = it.next() {
        let a = a.as_str();
        match a {
            "-o" | "-MF" | "-MT" | "-MQ" => {
                stripped.push(a.to_owned());
                stripped.extend(it.next().cloned());
            }
            _ if is_stripped(a) => stripped.push(a.to_owned()),
            _ if TAKES_VALUE.contains(&a) => {
                flags.push(a.to_owned());
                flags.extend(it.next().cloned());
            }
            _ if !a.starts_with('-') && normalize(&entry.directory.join(a)) == entry.path => {
                found_source = true;
            }
            _ => flags.push(a.to_owned()),
        }
    }
    if !found_source {
        bail!(
            "the command for {} does not name the file itself",
            entry.file
        );
    }
    flags.push("-Wno-unknown-warning-option".to_owned());
    flags.push("-fno-color-diagnostics".to_owned());
    Ok(ClangArgs { flags, stripped })
}

/// Appends to `cur` the inside of a single-quoted string, up to and past
/// the closing quote.
fn single_quoted(chars: &mut std::str::Chars<'_>, cur: &mut String) -> Result<()> {
    loop {
        match chars.next() {
            Some('\'') => return Ok(()),
            Some(x) => cur.push(x),
            None => bail!("unterminated single quote"),
        }
    }
}

/// Appends to `cur` the inside of a double-quoted string, with its escapes
/// read, up to and past the closing quote.
fn double_quoted(chars: &mut std::str::Chars<'_>, cur: &mut String) -> Result<()> {
    loop {
        match chars.next() {
            Some('"') => return Ok(()),
            Some('\\') => match chars.next() {
                Some(x @ ('"' | '\\' | '$' | '`')) => cur.push(x),
                Some('\n') => {}
                Some(x) => {
                    cur.push('\\');
                    cur.push(x);
                }
                None => bail!("unterminated double quote"),
            },
            Some(x) => cur.push(x),
            None => bail!("unterminated double quote"),
        }
    }
}

/// POSIX shell word splitting, enough for compilation databases: blanks,
/// single quotes, double quotes and backslash escapes.
pub(crate) fn shell_split(s: &str) -> Result<Vec<String>> {
    let mut words = Vec::new();
    let mut cur = String::new();
    let mut in_word = false;
    let mut chars = s.chars();
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' | '\n' => {
                if in_word {
                    words.push(std::mem::take(&mut cur));
                    in_word = false;
                }
            }
            '\'' => {
                in_word = true;
                single_quoted(&mut chars, &mut cur)?;
            }
            '"' => {
                in_word = true;
                double_quoted(&mut chars, &mut cur)?;
            }
            '\\' => {
                in_word = true;
                match chars.next() {
                    Some('\n') | None => {}
                    Some(x) => cur.push(x),
                }
            }
            x => {
                in_word = true;
                cur.push(x);
            }
        }
    }
    if in_word {
        words.push(cur);
    }
    Ok(words)
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn splits_quotes_and_escapes() {
        let w = shell_split(r#"cc -DX="a b" -D'Y=1' a\ b.c "q\"x""#).unwrap();
        assert_eq!(w, ["cc", "-DX=a b", "-DY=1", "a b.c", "q\"x"]);
    }

    #[test]
    fn selects_by_prefix_and_glob() {
        assert!(glob_match("misc/*.c", "misc/bstr.c"));
        assert!(!glob_match("misc/*.c", "misc/sub/bstr.c"));
        assert!(glob_match("misc/**.c", "misc/sub/bstr.c"));
        assert!(glob_match("misc/b?tr.c", "misc/bstr.c"));
        let s = suffixes(Path::new("/x/.mpv/misc/bstr.c"));
        assert!(s.iter().any(|x| x.starts_with("misc/")));
    }

    #[test]
    fn strips_outputs_dependencies_and_gcc_only_flags() {
        let e = Entry {
            directory: PathBuf::from("/b"),
            file: "../s/a.c".into(),
            path: PathBuf::from("/s/a.c"),
            argv: shell_split("cc -I. -MD -MQ x.o -MF x.d -fconserve-stack -O2 -o x.o -c ../s/a.c")
                .unwrap(),
            only: None,
        };
        let a = clang_args(&e).unwrap();
        assert_eq!(
            a.flags,
            [
                "-I.",
                "-O2",
                "-Wno-unknown-warning-option",
                "-fno-color-diagnostics"
            ]
        );
        assert_eq!(
            a.stripped,
            [
                "-MD",
                "-MQ",
                "x.o",
                "-MF",
                "x.d",
                "-fconserve-stack",
                "-o",
                "x.o",
                "-c"
            ]
        );
    }

    #[test]
    fn an_argument_of_another_argument_is_kept_as_it_is() {
        let e = Entry {
            directory: PathBuf::from("/b"),
            file: "a.c".into(),
            path: PathBuf::from("/b/a.c"),
            argv: shell_split("cc -Xclang -MP -include a.c -oa.o -Wp,-MD,a.d a.c").unwrap(),
            only: None,
        };
        let a = clang_args(&e).unwrap();
        let kept: Vec<&String> = a.flags.iter().take(4).collect();
        assert_eq!(kept, ["-Xclang", "-MP", "-include", "a.c"]);
        assert_eq!(a.stripped, ["-oa.o", "-Wp,-MD,a.d"]);
    }

    #[test]
    fn splitting_reads_every_escape_and_refuses_an_open_quote() {
        let w = shell_split("a\\\nb \"x\\\ny\\q\" c\\").unwrap();
        assert_eq!(w, ["ab", "xy\\q", "c"]);
        for (open, why) in [
            ("cc 'a", "unterminated single quote"),
            ("cc \"a", "unterminated double quote"),
            ("cc \"a\\", "unterminated double quote"),
        ] {
            assert_eq!(shell_split(open).unwrap_err().to_string(), why, "{open}");
        }
    }

    #[test]
    fn normalizes_lexically() {
        assert_eq!(normalize(Path::new("./a/../../b/./c")), Path::new("../b/c"));
        assert_eq!(normalize(Path::new("/x/./y/../z")), Path::new("/x/z"));
    }

    #[test]
    fn loads_arguments_or_a_command_once_per_file_and_says_what_is_wrong() {
        let dir = std::env::temp_dir().join(format!("achates-compdb-{}", std::process::id()));
        crate::fsx::create_dir_all(&dir).unwrap();
        let db = dir.join("compile_commands.json");
        let write = |text: &str| crate::fsx::write(&db, text.as_bytes()).unwrap();
        write(
            r#"[{"directory": "b", "file": "a.c", "arguments": ["cc", "-I", "inc", "-c", "a.c"]},
                {"directory": "b", "file": "./a.c", "command": "cc -O2 a.c"},
                {"directory": "b", "file": "c.c", "command": "cc -c c.c"}]"#,
        );
        let entries = load(&db).unwrap();
        assert_eq!(entries.len(), 2);
        let a = entries.first().unwrap();
        assert_eq!(a.path, dir.join("b/a.c"));
        assert_eq!(
            clang_args(a).unwrap().flags,
            [
                "-I",
                "inc",
                "-Wno-unknown-warning-option",
                "-fno-color-diagnostics"
            ]
        );
        assert_eq!(select(&entries, "b/c.c").unwrap().len(), 1);
        assert_eq!(
            select(&entries, "nowhere/").unwrap_err().to_string(),
            "selector `nowhere/` matches no file in the compilation database"
        );
        let other = Entry {
            argv: vec!["cc".into(), "-c".into(), "other.c".into()],
            ..entries.first().unwrap().clone()
        };
        assert_eq!(
            clang_args(&other).unwrap_err().to_string(),
            "the command for a.c does not name the file itself"
        );
        let error = |text: &str| {
            write(text);
            format!("{:#}", load(&db).unwrap_err())
        };
        assert_eq!(
            error(r#"[{"directory": ".", "file": "a.c"}]"#),
            "entry for a.c has neither `arguments` nor `command`"
        );
        assert_eq!(
            error(r#"[{"directory": ".", "file": "a.c", "command": "cc 'a.c"}]"#),
            "splitting the command for a.c: unterminated single quote"
        );
        assert!(error("{").starts_with("parsing compilation database"));
        let missing = format!("{:#}", load(&dir.join("missing.json")).unwrap_err());
        assert!(missing.starts_with("reading compilation database"));
        crate::fsx::remove_dir_all(&dir).unwrap();
    }
}
