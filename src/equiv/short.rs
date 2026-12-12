//! A hypothesis for a function that measures how far into a `struct bstr`
//! or C string argument a pointer lies: `split_ext`'s
//! `ext.start - 1 - path.start`, `mp_dirname`'s `mp_basename(path) - path`.
//! C's positions in the argument are `int`s (`bstrrchr`'s result,
//! `bstr_splice`'s `(int)str.len`), which wrap where the bytes are 2^31 or
//! more; the port's lengths are `usize`s. So the theorem is stated for an
//! argument shorter than 2^31 bytes. For a path of 2^31 + 5 bytes,
//! `docs/research/views-check` shows the C `split_ext` giving `*root` a
//! length of 1 where the port's `path.len() - ext.len() - 1` is
//! 2147483644, and the C `mp_dirname` a length of 2 where the port's is
//! 2147483645.

use super::{Arg, Param};
use crate::equiv::lean::Def;
use crate::equiv::views::measures_view;

/// The bounds on the arguments' sizes: `small`'s, for what the C model
/// allocates, and then `short`'s.
pub(super) fn sizes(c: &Def, params: &[Param<'_>]) -> Vec<(String, String)> {
    let mut out = super::small(params);
    out.extend(short(c, params));
    out
}

/// For each `struct bstr` parameter of `c` from whose start `c` measures a
/// view a callee returned (`measures_view`), and each C string parameter
/// from which it measures a pointer a callee returned
/// (`measures_pointer`), that its bytes are shorter than 2^31: the binder
/// and the precondition in words.
fn short(c: &Def, params: &[Param<'_>]) -> Vec<(String, String)> {
    params
        .iter()
        .filter(|p| {
            (p.arg == Arg::Bstr && measures_view(c, p.name))
                || (p.arg == Arg::CStr && measures_pointer(c, p.name))
        })
        .map(|p| {
            let n = p.name;
            (
                format!("(h_{n}_short : s_{n}.length < 2 ^ 31)"),
                format!(
                    "`s_{n}` is shorter than 2^31 bytes, so that C's `int` positions in it are \
                     exact"
                ),
            )
        })
        .collect()
}

/// Whether `c` takes the difference of a pointer a callee returned
/// (`let t : Ptr ← f fuel ..`) and its C string parameter `n`, as given or
/// as its local copy (`Ptr.diff t n_v 1`): `mp_dirname`.
fn measures_pointer(c: &Def, n: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let returned: Vec<&str> = lines
        .iter()
        .filter_map(|l| {
            let (var, value) = l.strip_prefix("let ")?.split_once(" : Ptr ← ")?;
            value.contains(" fuel ").then_some(var)
        })
        .collect();
    let local = format!("{n}_v");
    lines.iter().any(|l| {
        l.split_once("← Ptr.diff ").is_some_and(|(_, args)| {
            let words: Vec<&str> = args.split_whitespace().collect();
            matches!(words.as_slice(), [t, base, "1"]
                if returned.contains(t) && (*base == n || *base == local))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(body: &str) -> Def {
        Def {
            name: "M.P.f".to_owned(),
            params: Vec::new(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn param<'a>(name: &'a str, arg: Arg<'a>) -> Param<'a> {
        Param {
            name,
            lean: "Agg",
            ir: "struct bstr",
            rust: "Slice Std.U8",
            arg,
            backend: None,
        }
    }

    #[test]
    fn a_bstr_that_a_callees_view_is_measured_from_is_short() {
        let body = "    let t2 : Agg ← M.P.mp_basename_bstr fuel t1\n    \
            let t26 : Ptr ← Mem.load Ptr path_p\n    let t27 : I64 ← Ptr.diff t25 t26 1\n";
        let params = [param("path", Arg::Bstr), param("other", Arg::Bstr)];
        let out = short(&def(body), &params);
        assert_eq!(out.len(), 1);
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_path_short : s_path.length < 2 ^ 31)")
        );
        assert!(
            out.iter()
                .all(|(_, w)| w.contains("shorter than 2^31 bytes"))
        );
        // `bstrrchr` measures libc's pointer, not a callee's view.
        let rchr =
            "    let t7 : Ptr ← Mem.load Ptr str_p\n    let t8 : I64 ← Ptr.diff pos_1 t7 1\n";
        assert!(short(&def(rchr), &[param("str", Arg::Bstr)]).is_empty());
    }

    #[test]
    fn a_c_string_that_a_callees_pointer_is_measured_from_is_short() {
        let dirname = "    let mut path_v : Ptr := path\n    \
            let t1 : Ptr ← M.P.mp_basename fuel path_v\n    \
            let t2 : I64 ← Ptr.diff t1 path_v 1\n";
        let path = Param {
            ir: "ptr<const char:i8>",
            lean: "Ptr",
            ..param("path", Arg::CStr)
        };
        let out = short(&def(dirname), std::slice::from_ref(&path));
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_path_short : s_path.length < 2 ^ 31)")
        );
        // A difference of two arguments measures no callee's pointer.
        let two = "    let t2 : I64 ← Ptr.diff end_v path_v 1\n";
        assert!(short(&def(two), std::slice::from_ref(&path)).is_empty());
        // A `bstr` argument is measured by `measures_view` alone.
        assert!(short(&def(dirname), &[param("path", Arg::Bstr)]).is_empty());
    }
}
