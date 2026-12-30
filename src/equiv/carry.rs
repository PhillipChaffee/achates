//! A callee's bound on the length of a `struct bstr` argument, carried to
//! its caller. A callee whose theorem holds for an argument shorter than
//! 2^31 bytes (`short.rs`: `split_ext`, `bstr_split_tok`) is a step of a
//! caller that passes it its own `struct bstr` parameter only where the
//! caller's theorem has the same bound on that parameter: `mp_get_ext`
//! and `mp_strip_ext` hand their `path` to `split_ext`, `mp_split_proto`
//! hands its `path` to `bstr_split_tok`. The caller then gets the bound,
//! with the callee named in the words of its precondition.

use std::collections::BTreeMap;

use crate::equiv::calls;
use crate::equiv::lean::Def;
use crate::equiv::shape::{Passed, Statement};

/// Where a statement's binders end.
const BINDERS_END: &str = " :\n    Equiv.Equal (fun r m' y =>";

/// The bound of the `struct bstr` parameter `n`, as a binder.
pub(crate) fn binder(n: &str) -> String {
    format!("(h_{n}_short : s_{n}.length < 2 ^ 31)")
}

/// The names of the parameters whose bound the binders `binders` state.
pub(crate) fn bounded(binders: &str) -> Vec<String> {
    binders
        .split("(h_")
        .skip(1)
        .filter_map(|b| {
            let (name, rest) = b.split_once("_short : s_")?;
            rest.starts_with(&format!("{name}.length < 2 ^ 31)"))
                .then(|| name.to_owned())
        })
        .collect()
}

/// `st`, the statement of `c`, with the bound of each `struct bstr`
/// parameter that `c` passes, unchanged, to a callee whose theorem bounds
/// that argument. `bounds_of` gives a callee's bounded parameters by its
/// Lean name.
pub(crate) fn carry_short(
    st: &mut Statement,
    c: &Def,
    c_defs: &BTreeMap<String, Def>,
    bounds_of: &dyn Fn(&str) -> Vec<String>,
) {
    let bstrs: Vec<String> = st
        .passed
        .iter()
        .filter(|(_, k)| *k == Passed::Bstr)
        .map(|(n, _)| n.clone())
        .collect();
    let bstrs: Vec<&str> = bstrs.iter().map(String::as_str).collect();
    for (callee, n, param) in passed_on(c, c_defs, &bstrs) {
        let Some(d) = c_defs.get(&callee) else {
            continue;
        };
        let at = d.params.get(param).map(|(p, _)| p.as_str());
        if at.is_some_and(|p| bounds_of(&callee).iter().any(|b| b == p)) {
            add_bound(st, n, &callee);
        }
    }
}

/// [`carry_short`] for the calls `c` makes through an instance binder
/// given an emitted definition of the first selection (`Ext.<name>.call`,
/// which takes no fuel): `stream/`'s `mp_split_proto` hands its `path` to
/// `misc/`'s `bstr_split_tok`. `linked` holds those callees' definitions;
/// `bounds_of` gives the bounded parameters of the first selection's
/// theorem of one, by its Lean name.
pub(crate) fn carry_linked(
    st: &mut Statement,
    c: &Def,
    linked: &[&Def],
    bounds_of: &dyn Fn(&str) -> Vec<String>,
) {
    let bstrs: Vec<String> = st
        .passed
        .iter()
        .filter(|(_, k)| *k == Passed::Bstr)
        .map(|(n, _)| n.clone())
        .collect();
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    for d in linked {
        let bounded = bounds_of(&d.name);
        let short = d.name.rsplit('.').next().unwrap_or(&d.name);
        let calls = lines
            .iter()
            .filter_map(|l| l.split_once(&format!("Ext.{short}.call ")))
            .map(|(_, after)| words(after));
        for args in calls {
            for (i, a) in args.iter().enumerate() {
                let Some(n) = bstrs.iter().find(|n| copy_of(&lines, a, n)) else {
                    continue;
                };
                // The definition's parameters start with `fuel`.
                let at = d.params.get(i + 1).map(|(p, _)| p.as_str());
                if at.is_some_and(|p| bounded.iter().any(|b| b == p)) {
                    add_bound(st, n, &d.name);
                }
            }
        }
    }
}

/// `st` with the bound of its `struct bstr` parameter `n`, which it passes
/// to `callee`, once.
fn add_bound(st: &mut Statement, n: &str, callee: &str) {
    let b = binder(n);
    if st.text.contains(&b) || !st.text.contains(BINDERS_END) {
        return;
    }
    st.text = st
        .text
        .replacen(BINDERS_END, &format!(" {b}{BINDERS_END}"), 1);
    let short = callee.rsplit('.').next().unwrap_or(callee);
    st.preconditions.push(format!(
        "`s_{n}` is shorter than 2^31 bytes, as the theorem of `{short}`, which it is \
         passed to, needs of it"
    ));
}

/// The parameter of `c` among `bstrs` and the index of the callee's
/// parameter it is passed as, for each call of a function of `c_defs` by
/// name that passes one: the parameter itself, or its copy in its local
/// (`Mem.loadAgg path_p 16 8` where `path_p` holds `path` and nothing
/// else).
fn passed_on<'a>(
    c: &Def,
    c_defs: &BTreeMap<String, Def>,
    bstrs: &[&'a str],
) -> Vec<(String, &'a str, usize)> {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let mut out = Vec::new();
    for l in &lines {
        let Some(callee) = calls::called(l, c, c_defs).into_iter().next() else {
            continue;
        };
        let Some(args) = call_args(l, callee) else {
            continue;
        };
        for (i, a) in args.iter().enumerate() {
            let Some(n) = bstrs.iter().find(|n| copy_of(&lines, a, n)) else {
                continue;
            };
            // The callee's parameters start with `fuel`.
            out.push((callee.clone(), *n, i + 1));
        }
    }
    out
}

/// The arguments after `fuel` of the call of `callee` (a Lean name) on the
/// line `l`, each a word or a parenthesized term.
pub(crate) fn call_args(l: &str, callee: &str) -> Option<Vec<String>> {
    let short = callee.rsplit('.').next().unwrap_or(callee);
    let (_, after) = l.split_once(&format!("{short} fuel"))?;
    Some(words(after))
}

/// The arguments at the start of `after`, each a word or a parenthesized
/// term, up to a closing bracket.
pub(crate) fn words(after: &str) -> Vec<String> {
    let mut args = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for ch in after.chars() {
        match ch {
            ' ' if depth == 0 => {
                if !cur.is_empty() {
                    args.push(std::mem::take(&mut cur));
                }
                continue;
            }
            '(' | '[' => depth += 1,
            ')' | ']' if depth == 0 => break,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.is_empty() {
        args.push(cur);
    }
    args
}

/// Whether the argument `a` of a call is the parameter `n`, or a load of
/// the local `n_p` that holds `n` and is stored nothing else.
fn copy_of(lines: &[&str], a: &str, n: &str) -> bool {
    if a == n {
        return true;
    }
    let local = format!("{n}_p");
    let loads = lines
        .iter()
        .any(|l| *l == format!("let {a} : Agg ← Mem.loadAgg {local} 16 8"));
    let stores: Vec<&&str> = lines
        .iter()
        .filter(|l| l.starts_with(&format!("Mem.storeAgg {local} ")))
        .collect();
    loads && matches!(stores.as_slice(), [s] if **s == format!("Mem.storeAgg {local} {n} 8"))
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(name: &str, params: &[&str], body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: std::iter::once("fuel")
                .chain(params.iter().copied())
                .map(|p| (p.to_owned(), "T".to_owned()))
                .collect(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn statement() -> Statement {
        Statement {
            shape: String::new(),
            text: format!(
                "theorem mp_get_ext (m : Achates.Mem) (path : Achates.Agg) (s_path : S) \
                 (h_path : Equiv.IsBstr m path s_path){BINDERS_END} R)\n"
            ),
            preconditions: Vec::new(),
            bstr_arg: true,
            cstr_arg: false,
            byte_arg: false,
            relations: Vec::new(),
            passed: vec![("path".to_owned(), Passed::Bstr)],
            result_struct: None,
            back: Vec::new(),
        }
    }

    const GET_EXT: &str = "    let path_p ← Mem.alloca 16 8\n    \
        Mem.storeAgg path_p path 8\n    let t1 : Agg ← Mem.loadAgg path_p 16 8\n    \
        let t2 : Agg ← M.P.split_ext fuel t1 Ptr.null\n    return t2\n";

    fn defs(body: &str) -> BTreeMap<String, Def> {
        [
            def("M.P.mp_get_ext", &["path"], body),
            def("M.P.split_ext", &["path", "root"], ""),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
    }

    fn carried(body: &str, bounds: &[&str]) -> Statement {
        let defs = defs(body);
        let mut st = statement();
        let bounds: Vec<String> = bounds.iter().map(|b| (*b).to_owned()).collect();
        carry_short(&mut st, &defs["M.P.mp_get_ext"], &defs, &|n: &str| {
            if n == "M.P.split_ext" {
                bounds.clone()
            } else {
                Vec::new()
            }
        });
        st
    }

    #[test]
    fn a_bstr_passed_to_a_callee_that_bounds_it_is_bounded() {
        let st = carried(GET_EXT, &["path"]);
        assert!(st.text.contains(&format!(
            "(h_path : Equiv.IsBstr m path s_path) (h_path_short : s_path.length < 2 ^ 31){BINDERS_END}"
        )));
        assert_eq!(st.preconditions.len(), 1);
        assert!(st.preconditions.iter().all(|p| p.contains("`split_ext`")));
        assert_eq!(bounded(&st.text), ["path"]);
        // Once only.
        let defs = defs(GET_EXT);
        let mut again = st.clone();
        carry_short(&mut again, &defs["M.P.mp_get_ext"], &defs, &|_| {
            vec!["path".to_owned()]
        });
        assert_eq!(again.text, st.text);
    }

    #[test]
    fn a_bstr_passed_through_a_binder_to_the_first_selection_is_bounded() {
        let body = "    let path_p ← Mem.alloca 16 8\n    Mem.storeAgg path_p path 8\n    \
            let t6 : Agg ← Mem.loadAgg path_p 16 8\n    \
            let t10 : Bool ← Ext.bstr_split_tok.call t6 Statics.str_156 r_1 t9\n";
        let c = def("S.P.mp_split_proto", &["path", "out_url"], body);
        let tok = def(
            "M.B.bstr_split_tok",
            &["str", "tok", "out_left", "out_right"],
            "",
        );
        let bounds = |n: &str| {
            if n == "M.B.bstr_split_tok" {
                vec!["str".to_owned()]
            } else {
                Vec::new()
            }
        };
        let mut st = statement();
        carry_linked(&mut st, &c, &[&tok], &bounds);
        assert_eq!(bounded(&st.text), ["path"]);
        assert!(
            st.preconditions
                .iter()
                .all(|p| p.contains("`bstr_split_tok`"))
        );
        // A bound on another parameter, or another callee, adds none.
        let mut st = statement();
        carry_linked(&mut st, &c, &[&tok], &|_: &str| vec!["tok".to_owned()]);
        assert!(bounded(&st.text).is_empty());
        let other = def("M.B.bstr_find", &["str"], "");
        let mut st = statement();
        carry_linked(&mut st, &c, &[&other], &|_: &str| vec!["str".to_owned()]);
        assert!(bounded(&st.text).is_empty());
    }

    #[test]
    fn a_call_s_arguments_are_its_words_and_parenthesized_terms() {
        let l = "let t8 : Agg ← M.B.bstr_splice fuel t3 (UInt.toS 32 t7) path)";
        assert_eq!(
            call_args(l, "M.B.bstr_splice").unwrap_or_default(),
            ["t3", "(UInt.toS 32 t7)", "path"]
        );
        assert!(call_args(l, "M.B.other").is_none());
    }

    #[test]
    fn no_bound_where_the_callee_bounds_another_argument_or_gets_another_value() {
        // The callee bounds its `root`, which is given NULL.
        assert!(bounded(&carried(GET_EXT, &["root"]).text).is_empty());
        // The local holds another value too before the call.
        let changed = GET_EXT.replace("let t1 :", "Mem.storeAgg path_p t0 8\n    let t1 :");
        assert!(bounded(&carried(&changed, &["path"]).text).is_empty());
        // The callee bounds nothing.
        assert!(bounded(&carried(GET_EXT, &[]).text).is_empty());
    }
}
