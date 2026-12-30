//! Where a pointer a function returns lies in its C string argument
//! (`Equiv/CStrViews.lean`): a `const char *` result into the one C string
//! argument, against the port's slice of the rest of that string
//! (`path_utils.c`'s `mp_basename`). The statement's relation is
//! `Equiv.CTail`. The caller's script gets two facts from its callees'
//! theorems: a callee that returns a view of its one C string argument
//! says the view starts there (`Equiv.StartsAt`, `bstr0`), and a callee
//! that returns a view of its one `bstr` argument says where in it the
//! view lies (`Equiv.TailIn`, inside it or at its end, which a caller that
//! measures the pointer needs), or, for a callee given positions in the
//! `bstr`, how they place it (`Equiv.TailAt`).
//!
//! A `const char *` result that is NULL or a pointer moved from one of
//! the C string arguments, against the port's `Option<usize>` of the
//! offset (`stream.c`'s `match_proto`), is related by `Equiv.OrNull
//! Equiv.IsNull (Equiv.MovedBy p)`: [`moved_from`] finds the argument `p`
//! in the C side's returns.

use std::collections::BTreeMap;

use super::views;
use crate::equiv::lean::Def;

/// The Lean module and its file. Only the theorems whose result is a
/// pointer into a C string argument import it.
pub(crate) const MODULE: (&str, &str) = ("Equiv.CStrViews", "Equiv/CStrViews.lean");

/// The relation of such a result.
const CTAIL: &str = "Equiv.CTail";

/// The relation of the result `r` (the port's `y`), a pointer into the C
/// string argument `p`.
pub(crate) fn relation(p: &str, y: &str) -> String {
    format!("{CTAIL} {p} s_{p} r {y}")
}

/// Whether the statement `text` has such a result.
pub(crate) fn takes(text: &str) -> bool {
    text.contains(&format!("{CTAIL} "))
}

/// The relation of the result `r` (the port's `y`), NULL or a pointer
/// moved from the C string argument `p` by the port's offset.
pub(crate) fn moved_relation(p: &str, y: &str) -> String {
    format!("Equiv.OrNull Equiv.IsNull (Equiv.MovedBy {p}) r {y}")
}

/// The C string parameter, among `strings`, that every pointer `c`
/// returns other than NULL is moved from: the parameter itself, a local
/// copy of it, or such a pointer moved by `Ptr.add`, through any number
/// of locals. Fails where no one parameter is.
pub(crate) fn moved_from<'a>(
    c: &Def,
    strings: impl Iterator<Item = &'a str>,
) -> Result<&'a str, String> {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let mut from: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for l in &lines {
        if let Some((var, src)) = pointer_source(l) {
            from.entry(var).or_default().push(src);
        }
    }
    let returned: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("return "))
        .filter(|r| *r != "Ptr.null")
        .collect();
    let mut strings = strings;
    strings
        .find(|p| {
            !returned.is_empty() && returned.iter().all(|r| moved(r, p, &from, &mut Vec::new()))
        })
        .ok_or_else(|| {
            "result `char *` ↔ `Option Std.Usize`: no one C string argument every pointer it \
             returns is moved from"
                .to_owned()
        })
}

/// The local a line makes or sets from another pointer: a copy (`let x :
/// Ptr := y`, `x := y`) or a move (`let x : Ptr ← Ptr.add y ..`).
fn pointer_source(line: &str) -> Option<(&str, &str)> {
    let simple = |w: &str| w.chars().all(|ch| ch.is_alphanumeric() || ch == '_');
    if let Some(rest) = line.strip_prefix("let ") {
        let rest = rest.strip_prefix("mut ").unwrap_or(rest);
        let (var, value) = rest
            .split_once(" : Ptr := ")
            .or_else(|| rest.split_once(" : Ptr ← Ptr.add "))?;
        let src = value.split_whitespace().next()?;
        return simple(src).then_some((var, src));
    }
    let (var, src) = line.split_once(" := ")?;
    (simple(var) && simple(src)).then_some((var, src))
}

/// Whether the local `v` is the parameter `p`, or is made only from
/// pointers moved from it; `path` holds the locals on the way, where a
/// cycle (a pointer moved in a loop) adds no other source.
fn moved<'a>(
    v: &'a str,
    p: &str,
    from: &BTreeMap<&'a str, Vec<&'a str>>,
    path: &mut Vec<&'a str>,
) -> bool {
    if v == p || path.contains(&v) {
        return true;
    }
    let Some(srcs) = from.get(v) else {
        return false;
    };
    path.push(v);
    let all = srcs.iter().all(|s| moved(s, p, from, path));
    path.pop();
    all
}

/// Whether some `return` of `c` names a string literal of the C side.
pub(crate) fn returns_literal(c: &Def) -> bool {
    c.body
        .lines()
        .any(|l| l.trim().starts_with("return Statics."))
}

/// Fails unless exactly one of the parameters (whether each is a C
/// string) is a C string: the one the result points into.
pub(crate) fn one_string(strings: impl Iterator<Item = bool>) -> Result<(), String> {
    match strings.filter(|&s| s).count() {
        1 => Ok(()),
        n => Err(format!(
            "result `char *` ↔ `Slice Std.U8` with {n} C string arguments: no one string it \
             points into"
        )),
    }
}

/// `script` with the callees' theorems stated as the caller's result
/// needs them: where a view of one C string argument starts, and where a
/// view of one `bstr` argument lies in it.
pub(crate) fn adjust(script: &str) -> String {
    let mut out: String = script
        .lines()
        .map(|l| {
            starts_have(l)
                .or_else(|| tail_in_have(l))
                .unwrap_or_else(|| l.to_owned())
        })
        .collect::<Vec<_>>()
        .join("\n");
    if script.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// A callee's theorem as a `have` line, with where its view lies in its
/// one `bstr` argument: as [`views::tail_have`] says it for a callee given
/// positions, and inside the argument or at its end for one given none.
/// `bstr_splice` alone promises no such thing, as it takes a start past
/// the end.
pub(crate) fn tail_in_have(line: &str) -> Option<String> {
    let line = views::tail_have(line)?;
    Some(line.replacen(" ∧ Equiv.Tail ", " ∧ Equiv.TailIn ", 1))
}

/// A callee's theorem as a `have` line, with where its view starts added
/// after `PtrBlock [p] r`, for a callee with one C string argument `p`.
fn starts_have(line: &str) -> Option<String> {
    line.trim_start().strip_prefix("have h_")?;
    let p = line.split_once("Equiv.PtrBlock [")?.1.split_once("] r)")?.0;
    if p.contains(',') {
        return None;
    }
    let block = format!("Equiv.PtrBlock [{p}] r)");
    Some(line.replacen(
        &block,
        &format!("Equiv.PtrBlock [{p}] r ∧ Equiv.StartsAt {p} r)"),
        1,
    ))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean::Def;
    use crate::equiv::shape::{Proto, StructArgs, statement};

    fn def(name: &str, params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: String::new(),
            axiom: false,
            text: String::new(),
        }
    }

    #[test]
    fn a_char_pointer_into_the_one_c_string_against_a_slice() {
        let c = def(
            "C.mp_basename",
            &[("fuel", "Nat"), ("path", "Ptr")],
            "M Ptr",
        );
        let r = def(
            "R.mp_basename",
            &[("path", "Slice Std.U8")],
            "Result (Slice Std.U8)",
        );
        let p = Proto {
            params: vec!["ptr<const char:i8>".into()],
            ret: "ptr<const char:i8>".into(),
        };
        let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
        assert!(
            s.text
                .contains("(fun r m' y => Equiv.Unchanged m m' ∧ Equiv.CTail path s_path r y)"),
            "{}",
            s.text
        );
        assert_eq!(
            s.shape,
            "C string arguments, pointer into a C string argument result"
        );
        // Two strings: no one string the result points into.
        let c2 = def(
            "C.f",
            &[("fuel", "Nat"), ("a", "Ptr"), ("b", "Ptr")],
            "M Ptr",
        );
        let r2 = def(
            "R.f",
            &[("a", "Slice Std.U8"), ("b", "Slice Std.U8")],
            "Result (Slice Std.U8)",
        );
        let p2 = Proto {
            params: vec!["ptr<const char:i8>".into(), "ptr<const char:i8>".into()],
            ret: "ptr<const char:i8>".into(),
        };
        let why = statement("t", &c2, &p2, &r2, None, false, &StructArgs::new()).unwrap_err();
        assert!(why.contains("2 C string arguments"), "{why}");
    }

    /// The callees' theorems in `mp_basename`'s script, shortened.
    const BSTR0: &str = "have h_bstr0 (m : Achates.Mem) (s : Achates.Ptr) (s_s : Aeneas.Std.Slice \
        Aeneas.Std.U8) (h_s : Equiv.IsCStr m s s_s) : Equiv.Equal (fun r m' y => Equiv.Unchanged \
        m m' ∧ Equiv.IsBstr m' r y ∧ Equiv.PtrBlock [s] r) (fun fuel => f fuel s) m (g s_s) := by";
    const BASENAME: &str = "  have h_mp_basename_bstr (m : Achates.Mem) (path : Achates.Agg) \
        (s_path : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_path : Equiv.IsBstr m path s_path) : \
        Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y ∧ \
        Equiv.SameBlock [path] r) (fun fuel => f fuel path) m (g s_path) := by";

    /// `match_proto`'s C side, as `stream.c` emits it, shortened.
    const MATCH_PROTO: &str = "  let mut url_v : Ptr := url\n  let mut proto_v : Ptr := proto\n  \
        if (decide (l_1 > (0 : I32))) then\n    \
        let t3 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)\n    if t5 then\n      \
        let t6 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)\n      \
        let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (3 : I32))\n      return t7\n  else\n    \
        if (!t9) then\n      return url_v\n  return Ptr.null\n";

    #[test]
    fn a_pointer_or_null_is_moved_from_one_c_string() {
        let mut c = def(
            "C.match_proto",
            &[("fuel", "Nat"), ("url", "Ptr"), ("proto", "Ptr")],
            "M Ptr",
        );
        c.body = MATCH_PROTO.to_owned();
        assert_eq!(moved_from(&c, ["url", "proto"].into_iter()), Ok("url"));
        assert_eq!(moved_from(&c, ["proto", "url"].into_iter()), Ok("url"));
        assert_eq!(
            moved_relation("url", "y"),
            "Equiv.OrNull Equiv.IsNull (Equiv.MovedBy url) r y"
        );
        // A return moved from the other argument, or only NULL: no one.
        c.body = MATCH_PROTO.replace("return url_v", "return proto_v");
        assert!(moved_from(&c, ["url", "proto"].into_iter()).is_err());
        c.body = "  return Ptr.null\n".to_owned();
        assert!(moved_from(&c, ["url", "proto"].into_iter()).is_err());
        // A pointer moved in a loop comes from where it started.
        c.body = "  let mut p_1 : Ptr := url\n  p_1 := t2\n  \
            let t2 : Ptr ← Ptr.add p_1 1 1\n  return p_1\n"
            .to_owned();
        assert_eq!(moved_from(&c, ["url", "proto"].into_iter()), Ok("url"));
    }

    #[test]
    fn the_result_points_into_the_one_c_string() {
        assert_eq!(relation("path", "y"), "Equiv.CTail path s_path r y");
        assert!(takes("Equiv.Unchanged m m' ∧ Equiv.CTail path s_path r y"));
        assert!(!takes("Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y"));
        assert!(one_string([false, true].into_iter()).is_ok());
        assert!(one_string([true, true].into_iter()).is_err());
        assert!(one_string([false].into_iter()).is_err());
    }

    #[test]
    fn a_view_of_a_c_string_starts_there_and_a_view_of_a_bstr_lies_in_it() {
        let script = format!("{BSTR0}\n{BASENAME}\ncstr_cases h_path\n");
        let out = adjust(&script);
        assert!(
            out.contains("Equiv.PtrBlock [s] r ∧ Equiv.StartsAt s r)"),
            "{out}"
        );
        assert!(
            out.contains("Equiv.SameBlock [path] r ∧ Equiv.TailIn path s_path r y)"),
            "{out}"
        );
        assert!(out.ends_with("cstr_cases h_path\n"));
        // A callee given a position: where that puts the view.
        let cut = BASENAME.replace("path s_path)", "path s_path) (n : Achates.I32)");
        assert!(
            adjust(&cut).contains("Equiv.TailAt path s_path r y (Equiv.i32 n).val"),
            "{cut}"
        );
        // Two strings: no one start.
        let two = BSTR0.replace("PtrBlock [s]", "PtrBlock [s, t]");
        assert_eq!(adjust(&two), two);
    }
}
