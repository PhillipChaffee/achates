//! The search of a NULL-terminated array of C strings by calls
//! (`bstr.c`'s `bstr_find_in_list0`): `for (int n = 0; list && list[n];
//! n++)`, where each pass calls functions that have theorems and may
//! return `n`, and -1 after the last string. The port walks its slice of
//! vectors with an index (`i < strings.len()`).
//!
//! The invariant is the search by calls' ([`calls::Count`]), bounded by
//! the list's length; the steps of the walk (`list + n`, its load, the
//! test against NULL, and the string there as a callee's argument) are in
//! `Equiv/StrListLoop.lean`, which only these theorems, and their callers
//! that use them as steps, import.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::calls::{self, Count, Summary};
use crate::equiv::lean::Def;
use crate::equiv::loops::{Alloca, cut, has, short};
use crate::equiv::shape::Passed;

/// The module of the walk's steps, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.StrListLoop", "Equiv/StrListLoop.lean");

/// The script of `c`, whose parameters pass as `passed`, against `rust`,
/// which the statement calls on `args`; `summaries` are the theorems of
/// the functions it calls.
pub(crate) fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    args: &[String],
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let lists: Vec<&str> = passed
        .iter()
        .filter(|(_, k)| *k == Passed::StrList)
        .map(|(n, _)| n.as_str())
        .collect();
    let &[list] = lists.as_slice() else {
        return Err("a walk of a list of C strings takes one such list".to_owned());
    };
    if passed
        .iter()
        .any(|(_, k)| !matches!(k, Passed::StrList | Passed::Bstr | Passed::Scalar))
    {
        return Err("a walk of a list takes only `bstr` and scalar arguments besides".to_owned());
    }
    let bstrs: Vec<&str> = passed
        .iter()
        .filter(|(_, k)| *k == Passed::Bstr)
        .map(|(n, _)| n.as_str())
        .collect();
    c_walks(c, list, &bstrs)?;
    calls::all_have_theorems(c, summaries, c_defs, Some("the loop calls no function"))?;
    let r_loop = format!("{rust}_loop");
    rust_walks(rust, &r_loop, list, args, r_defs)?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have(passed));
    }
    let mut cases = bstrs.iter().fold(String::new(), |mut c, n| {
        let _ = writeln!(c, "bstr_cases h_{n}");
        c
    });
    let _ = writeln!(cases, "strlist_cases h_{list}");
    let count = Count {
        cases: &cases,
        bstrs: &bstrs,
        len: &format!("s_{list}.val.length"),
        args: &args.join(" "),
        r_loop: &r_loop,
    };
    s.push_str(&count.rule());
    Ok(s)
}

/// Whether `c`'s locals are the copies of its `bstr` arguments `bstrs`,
/// written once, and its loop counts an `int` from 0 by 1 while `list`
/// holds a string there, with -1 after it, calling the selection only.
fn c_walks(c: &Def, list: &str, bstrs: &[&str]) -> Result<(), String> {
    let cut = cut(c)?;
    let copies: Vec<Alloca> = bstrs
        .iter()
        .map(|n| Alloca {
            name: format!("{n}_p"),
            size: 16,
            align: 8,
        })
        .collect();
    let lines: Vec<&str> = c.body.lines().collect();
    let stores = lines
        .iter()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    let kept = bstrs
        .iter()
        .all(|n| has(&cut.before, &format!("Mem.storeAgg {n}_p {n} 8")));
    if cut.allocas != copies || !kept || stores != bstrs.len() {
        return Err(
            "the locals are not the copies of the `bstr` arguments, written once".to_owned(),
        );
    }
    let cursor = format!("{list}_v");
    let walks = has(&cut.before, ": I32 := (0 : I32)")
        && has(&cut.body, &format!("if ({cursor} != Ptr.null) then"))
        && has(&cut.body, &format!("← Ptr.add {cursor} 8 (SInt.toInt "))
        && has(&cut.body, "← Mem.load Ptr ")
        && has(&cut.body, " != Ptr.null)")
        && has(&cut.body, "← SInt.add ")
        && !has(&cut.body, &format!("{cursor} := "))
        && !has(&lines, ".call ")
        && has(&lines, "return (SInt.ofInt 32 (-1))");
    if !walks {
        return Err(
            "the loop does not count an `int` from 0 by 1 while the list holds a string \
             there, with -1 after it, or it calls outside the selection itself"
                .to_owned(),
        );
    }
    Ok(())
}

/// Whether `rust` starts `r_loop` on its arguments `args` and 0, and the
/// loop walks the slice of `list` with an index and ends with -1.
fn rust_walks(
    rust: &str,
    r_loop: &str,
    list: &str,
    args: &[String],
    r_defs: &BTreeMap<String, Def>,
) -> Result<(), String> {
    let (Some(r_def), Some(r_loop_def)) = (r_defs.get(rust), r_defs.get(r_loop)) else {
        return Err(format!("the Rust side has no `{r_loop}`"));
    };
    let params: Vec<&str> = r_def.params.iter().map(|(n, _)| n.as_str()).collect();
    let loop_params: Vec<&str> = r_loop_def.params.iter().map(|(n, _)| n.as_str()).collect();
    let state_last = r_loop_def
        .params
        .last()
        .is_some_and(|(_, t)| t == "Std.I32");
    let position = args.iter().position(|a| *a == format!("s_{list}"));
    let strings = position.and_then(|i| params.get(i));
    let fits = params.len() == args.len()
        && loop_params.len() == params.len() + 1
        && loop_params.iter().zip(&params).all(|(a, b)| a == b)
        && state_last
        && r_def
            .body
            .contains(&format!("{} {} 0#i32", short(r_loop), params.join(" ")))
        && r_loop_def.body.contains("else ok (-1)#i32")
        && strings.is_some_and(|s| {
            let len = format!(":= Slice.len {s}");
            r_loop_def.body.lines().any(|l| l.ends_with(&len))
        });
    if fits {
        Ok(())
    } else {
        Err(format!(
            "`{rust}` does not start `{r_loop}` on its arguments at 0, or the loop does not \
             walk the list's slice with an index and end with -1"
        ))
    }
}

/// The arguments of the call of `rust` that ends the statement `text`
/// (`(rmpv_misc.bstr.bstr_find_in_list0 s_str s_list case_sensitive)`),
/// each a word or a parenthesized term.
pub(crate) fn rust_args(text: &str, rust: &str) -> Option<Vec<String>> {
    let line = text
        .lines()
        .map(str::trim)
        .find(|l| l.starts_with(&format!("({rust} ")) && l.ends_with(" := by"))?;
    let inner = line
        .strip_suffix(" := by")?
        .strip_prefix('(')?
        .strip_suffix(')')?;
    let tail = inner.strip_prefix(rust)?;
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for ch in tail.chars() {
        match ch {
            ' ' if depth == 0 => {
                if !cur.is_empty() {
                    args.push(std::mem::take(&mut cur));
                }
                continue;
            }
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.checked_sub(1)?,
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.is_empty() {
        args.push(cur);
    }
    (depth == 0).then_some(args)
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const C: &str = include_str!("testdata/strloop_c.lean");
    const RUST: &str = include_str!("testdata/strloop_rust.lean");
    /// The script the generator wrote for `bstr_find_in_list0`, which Lean
    /// checked with the theorems of `bstrcmp0` and `bstrcasecmp0` taken as
    /// given.
    const SCRIPT: &str = include_str!("testdata/strloop_script.txt");

    const STATEMENT: &str = "theorem bstr_find_in_list0 (m : Achates.Mem) :\n    \
        Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))\n      \
        (fun fuel => Misc.Misc.Bstr_c.bstr_find_in_list0 fuel str list case_sensitive) m\n      \
        (rmpv_misc.bstr.bstr_find_in_list0 s_str s_list case_sensitive) := by\n  TACTIC\n";

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    fn summaries() -> Vec<Summary> {
        let theorem = |name: &str, binders: &str| {
            let text = format!(
                "theorem {name} (m : Achates.Mem) {binders} :\n    Equiv.Equal (fun r m' y => \
                 Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))\n      (fun fuel => \
                 Misc.Misc.Bstr_h.{name} fuel str1 str2) m\n      (rmpv_misc.bstr.{name} \
                 s_str1 s_str2) := by\n  TACTIC\n"
            );
            Summary::of(
                name,
                &text,
                format!("prove_{name}"),
                Vec::new(),
                &format!("rmpv_misc.bstr.{name}"),
            )
        };
        let args = "(str1 : Achates.Agg) (s_str1 : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_str1 : \
                    Equiv.IsBstr m str1 s_str1) (str2 : Achates.Ptr) (s_str2 : \
                    Aeneas.Std.Slice Aeneas.Std.U8) (h_str2 : Equiv.IsCStr m str2 s_str2)";
        [
            theorem("bstrcmp0", args),
            theorem(
                "bstrcasecmp0",
                &format!(
                    "{args} [Misc.Ext.strncasecmp] (contract_strncasecmp : \
                     Equiv.Contract.strncasecmp Misc.Ext.strncasecmp.call \
                     rmpv_misc.clib.strncasecmp)"
                ),
            ),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    const PASSED: [(&str, Passed); 3] = [
        ("str", Passed::Bstr),
        ("list", Passed::StrList),
        ("case_sensitive", Passed::Scalar),
    ];

    fn script_of(passed: &[(&str, Passed)], hs: &[Summary]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs
            .get("Misc.Misc.Bstr_c.bstr_find_in_list0")
            .ok_or("no C definition")?;
        let rust = "rmpv_misc.bstr.bstr_find_in_list0";
        let args = rust_args(STATEMENT, rust).ok_or("no Rust call")?;
        script(c, rust, &passed, &args, hs, &c_defs, &r_defs)
    }

    #[test]
    fn the_statement_gives_the_rust_arguments() {
        let rust = "rmpv_misc.bstr.bstr_find_in_list0";
        assert_eq!(
            rust_args(STATEMENT, rust),
            Some(vec![
                "s_str".to_owned(),
                "s_list".to_owned(),
                "case_sensitive".to_owned()
            ])
        );
        let text = "      (f (Equiv.i32 n) s_a) := by\n";
        assert_eq!(
            rust_args(text, "f"),
            Some(vec!["(Equiv.i32 n)".to_owned(), "s_a".to_owned()])
        );
        assert_eq!(rust_args(text, "g"), None);
    }

    #[test]
    fn a_search_of_a_list_gets_the_script_that_was_checked() {
        assert_eq!(
            script_of(&PASSED, &summaries()).as_deref(),
            Ok(SCRIPT.trim_end())
        );
    }

    #[test]
    fn a_list_search_needs_its_callees_theorems_and_one_list() {
        let hs = summaries();
        let e = script_of(&PASSED, hs.get(1..).unwrap_or_default()).unwrap_err();
        assert!(e.contains("no theorem to use as a step for"), "{e}");
        assert!(e.contains("bstrcmp0"), "{e}");
        let e = script_of(&[("str", Passed::Bstr), ("list", Passed::CStr)], &hs).unwrap_err();
        assert!(e.contains("takes one such list"), "{e}");
        let e = script_of(&[("str", Passed::CStr), ("list", Passed::StrList)], &hs).unwrap_err();
        assert!(e.contains("only `bstr` and scalar arguments"), "{e}");
    }

    #[test]
    fn a_loop_that_moves_the_list_is_not_a_search_of_it() {
        let c_defs = defs(&C.replace(
            "      let t14 : I32 ← SInt.add t13 1",
            "      list_v := t5\n      let t14 : I32 ← SInt.add t13 1",
        ));
        let r_defs = defs(RUST);
        let c = c_defs
            .get("Misc.Misc.Bstr_c.bstr_find_in_list0")
            .expect("the C definition");
        let passed: Vec<(String, Passed)> =
            PASSED.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let rust = "rmpv_misc.bstr.bstr_find_in_list0";
        let args = rust_args(STATEMENT, rust).expect("the Rust call");
        let e = script(c, rust, &passed, &args, &summaries(), &c_defs, &r_defs).unwrap_err();
        assert!(e.contains("while the list holds a string there"), "{e}");
    }

    #[test]
    fn the_port_starts_its_loop_on_its_arguments_at_zero_and_walks_the_list() {
        let rust = "rmpv_misc.bstr.bstr_find_in_list0";
        let args = rust_args(STATEMENT, rust).unwrap();
        let walks = |list: &str, args: &[String], from: &str, to: &str| {
            assert!(RUST.contains(from), "{from}");
            let r_defs = defs(&RUST.replace(from, to));
            rust_walks(rust, &format!("{rust}_loop"), list, args, &r_defs).is_ok()
        };
        assert!(walks("list", &args, "0#i32", "0#i32"));
        // Another argument than the list, an argument fewer, no such list.
        assert!(!walks("str", &args, "0#i32", "0#i32"));
        assert!(!walks("list", args.get(1..).unwrap(), "0#i32", "0#i32"));
        assert!(!walks("other", &args, "0#i32", "0#i32"));
        for (from, to) in [
            ("case_sensitive 0#i32", "case_sensitive 1#i32"),
            ("else ok (-1)#i32", "else ok 1#i32"),
            ("Slice.len strings", "Slice.len other"),
        ] {
            assert!(!walks("list", &args, from, to), "{from}");
        }
    }
}
