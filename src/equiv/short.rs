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
//!
//! `bstr_split_tok` keeps `str.len` in the `int` `pos` where it finds no
//! token, and returns `pos != str.len`, which compares `pos` widened back
//! to `size_t`. From 2^31 bytes the `int` wraps and C's test is true. The
//! port's `pos as usize != s.len()` is false there where `usize` has 32
//! bits: the cast back undoes the wrap. The theorems hold for both widths
//! of `usize`, so this one is stated for an argument shorter than 2^31
//! bytes too.
//!
//! The bound on a string the C side copies into an allocation no caller
//! sees is here too ([`copied`]), and on one whose parts it keeps in an
//! array of its own: the model refuses 64 MiB or more, which no result of
//! the port agrees with.
//!
//! `mp_guess_lang_from_filename` walks its name backwards from the `int`
//! `name.len - 1`. At 2^31 bytes the port casts the length to `i32` before
//! it subtracts, which overflows, and from there on C's `int` wraps.
//!
//! `mp_mkostemps` compares `strlen (template)` with an `int` it widens to
//! `size_t`. Where that is negative, C's 64 bits and the port's `usize` of
//! 32 are different large numbers, and a string of 2^31 bytes or more may
//! be longer than one and shorter than the other.

use super::{Arg, Param, Res};
use crate::equiv::lean::Def;
use crate::equiv::views::measures_view;

/// The bounds on the arguments' sizes: `small`'s or `copied`'s, for what
/// the C model allocates, and then `short`'s.
pub(super) fn sizes(c: &Def, params: &[Param<'_>], result: Res<'_>) -> Vec<(String, String)> {
    let mut out = super::small(c, params, result);
    if out.is_empty() {
        out = copied(c, params);
    }
    out.extend(short(c, params));
    out
}

/// That the slice of the parameter `n` is shorter than
/// `Equiv.allocBound`: the binder and the precondition in words.
fn small_slice(n: &str) -> (String, String) {
    (
        format!("(h_{n}_small : s_{n}.length < Equiv.allocBound)"),
        format!("`s_{n}` is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more"),
    )
}

/// For each C string parameter that `c` copies into an allocation that no
/// caller sees (`talloc_strdup(NULL, dir)`: `mp_mkdirp`), or prints into
/// one (`talloc_asprintf(NULL, "%sXXXXXX", filepath)`: `mp_save_to_file`),
/// or whose parts it keeps in an array no caller sees ([`takes_apart`]), what `small` asks
/// of the arguments of a function that gives its allocation back: the C
/// model refuses the copy of a string of 64 MiB, and the port, which
/// copies nothing, has a result for it.
fn copied(c: &Def, params: &[Param<'_>]) -> Vec<(String, String)> {
    let copies: Vec<&str> = c
        .body
        .lines()
        .filter_map(|l| l.split_once("← Talloc.ta_xstrdup ")?.1.split_once(' '))
        .map(|(_, of)| of.trim())
        .collect();
    params
        .iter()
        .filter(|p| {
            p.arg == Arg::CStr
                && (takes_apart(c, p.name)
                    || prints(c, p.name)
                    || copies
                        .iter()
                        .any(|of| of.strip_suffix("_v").unwrap_or(of) == p.name))
        })
        .map(|p| small_slice(p.name))
        .collect()
}

/// Whether `c` prints its C string parameter `n` into an allocation under
/// no parent (`talloc_asprintf(NULL, ..)`).
fn prints(c: &Def, n: &str) -> bool {
    let printed = format!("(VArg.ptr \"const char\" {n}_v)");
    let mut lines = c.body.lines();
    lines.any(|l| l.contains("← Ext.ta_asprintf.call Ptr.null ") && l.contains(&printed))
}

/// Whether `c` views its C string parameter `n` as a `struct bstr` and
/// appends to an array in a talloc context of its own (`mp_match_lang`'s
/// parts of `lang`, `MP_TARRAY_APPEND`): each element has 16 bytes for as
/// little as one byte of the string, and the C model refuses an array of
/// 64 MiB. The port's vector holds as many as the string has.
fn takes_apart(c: &Def, n: &str) -> bool {
    let views = format!(".bstr0 fuel {n}_v");
    [
        "← Talloc.ta_new_context Ptr.null",
        "← Talloc.ta_calc_prealloc_elems ",
    ]
    .iter()
    .all(|op| c.body.contains(op))
        && c.body.lines().any(|l| l.ends_with(&views))
}

/// For each `struct bstr` parameter of `c` from whose start `c` measures a
/// view a callee returned (`measures_view`), whose length it compares with
/// an `int` it kept the length in (`int_length_compared`) or whose bytes it
/// indexes by an `int` that starts from the length (`int_position`), and
/// each C string parameter from which it measures a pointer a callee
/// returned (`measures_pointer`) or whose length it compares with an `int`
/// ([`strlen_compared`]), that its bytes are shorter than 2^31: the
/// binder and the precondition in words.
fn short(c: &Def, params: &[Param<'_>]) -> Vec<(String, String)> {
    params
        .iter()
        .filter(|p| {
            (p.arg == Arg::Bstr
                && (measures_view(c, p.name)
                    || int_length_compared(c, p.name)
                    || int_position(c, p.name)))
                || (p.arg == Arg::CStr
                    && (measures_pointer(c, p.name) || strlen_compared(c, p.name)))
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

/// Whether `c` compares the length of its C string parameter `n`, which
/// it keeps in a `size_t`, with an `int` made a `size_t`.
fn strlen_compared(c: &Def, n: &str) -> bool {
    let call = format!(" : U64 ← Libc.strlen {n}_v");
    let mut lines = c.body.lines().map(str::trim);
    let Some(length) = lines.find_map(|l| l.strip_prefix("let ")?.strip_suffix(&call)) else {
        return false;
    };
    let kept = format!(" : U64 := {length}");
    let Some(kept) = lines.find_map(|l| l.strip_prefix("let mut ")?.strip_suffix(&kept)) else {
        return false;
    };
    let test = format!("if (decide ({kept} ≥ (SInt.toU 64 ");
    lines.any(|l| l.starts_with(&test))
}

/// For a result that is NULL or a pointer moved from the C string
/// parameter `n` by an `int` (`Ptr.add n 1 (SInt.toInt ..)`, on `n` as
/// given or on its local copy), against the port's `Option` of the offset:
/// that `n`'s bytes are shorter than 2^31, the binder and the
/// precondition in words. C adds the `int` to the pointer, and the port
/// adds the same `int`s as an `i32` before it widens the sum to `usize`
/// (`match_proto`'s `l + 3`), which overflows from 2^31 on.
pub(super) fn moved(c: &Def, result: Res<'_>) -> Option<(String, String)> {
    let Res::OptMoved(Some(n)) = result else {
        return None;
    };
    let local = format!("{n}_v");
    c.body
        .lines()
        .any(|l| {
            l.split_once("← Ptr.add ").is_some_and(|(_, args)| {
                let words: Vec<&str> = args.split_whitespace().take(3).collect();
                matches!(words.as_slice(), [base, "1", "(SInt.toInt"]
                    if *base == n || *base == local)
            })
        })
        .then(|| {
            (
                format!("(h_{n}_short : s_{n}.length < 2 ^ 31)"),
                format!(
                    "`s_{n}` is shorter than 2^31 bytes, so that the port's `i32` sum of the \
                     `int`s C moves `{n}` by does not overflow"
                ),
            )
        })
}

/// Whether `c` puts the length of its `struct bstr` parameter `n` in an
/// `int` (`UInt.toS 32 t`, `t` loaded from `Ptr.add n_p 1 8`) and tests an
/// `int` widened back to `size_t` for equality with that length
/// (`SInt.toU 64 pos_2 != t15`): `bstr_split_tok`.
fn int_length_compared(c: &Def, n: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let lengths = lengths(&lines, n);
    lines
        .iter()
        .any(|l| followed_by(l, "UInt.toS 32 ", &lengths))
        && lines
            .iter()
            .filter(|l| l.contains("SInt.toU 64 "))
            .any(|l| followed_by(l, " != ", &lengths) || followed_by(l, " == ", &lengths))
}

/// The temporaries of `lines` that hold the length of the `struct bstr`
/// parameter `n` (`t12`, loaded from `Ptr.add n_p 1 8`).
fn lengths<'a>(lines: &[&'a str], n: &str) -> Vec<&'a str> {
    let member = format!(" : Ptr ← Ptr.add {n}_p 1 8");
    let members: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("let ")?.strip_suffix(&member))
        .collect();
    lines
        .iter()
        .filter_map(|l| {
            let (var, from) = l
                .strip_prefix("let ")?
                .split_once(" : U64 ← Mem.load U64 ")?;
            members.contains(&from).then_some(var)
        })
        .collect()
}

/// Whether `c` starts an `int` at one less than the length of its
/// `struct bstr` parameter `n` (`let mut i_2 : I32 := (UInt.toS 32 (t12 -
/// ..))`) and moves a pointer by it: `mp_guess_lang_from_filename`.
fn int_position(c: &Def, n: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let lengths = lengths(&lines, n);
    lines
        .iter()
        .filter_map(|l| {
            let (var, value) = l
                .strip_prefix("let mut ")?
                .split_once(" : I32 := (UInt.toS 32 (")?;
            lengths
                .contains(&value.split(' ').next()?)
                .then(|| format!(" 1 (SInt.toInt {var})"))
        })
        .any(|index| {
            lines
                .iter()
                .any(|l| l.contains("← Ptr.add ") && l.ends_with(&index))
        })
}

/// Whether some `pat` in `line` is followed by one of the names `words`.
fn followed_by(line: &str, pat: &str, words: &[&str]) -> bool {
    line.split(pat).skip(1).any(|rest| {
        let end = rest
            .find(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .unwrap_or(rest.len());
        words.contains(&&rest[..end])
    })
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
    fn a_c_string_whose_length_is_compared_with_a_widened_int_is_short() {
        // `mp_mkostemps`: `len >= 6 + suffixlen`.
        let body = "    let t1 : U64 ← Libc.strlen template_v\n    let mut len_1 : U64 := t1\n    \
            let t2 : I32 ← SInt.add (6 : I32) suffixlen_v\n    \
            if (decide (len_1 ≥ (SInt.toU 64 t2))) then\n";
        let params = [param("template", Arg::CStr), param("other", Arg::CStr)];
        let out = short(&def(body), &params);
        assert_eq!(out.len(), 1);
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_template_short : s_template.length < 2 ^ 31)")
        );
        // Against a `size_t` of the caller's there is no `int` to widen.
        let sizes = body.replace("(SInt.toU 64 t2)", "n_v");
        assert!(short(&def(&sizes), &params).is_empty());
    }

    #[test]
    fn a_bstr_whose_length_an_int_kept_is_compared_with_is_short() {
        // `bstr_split_tok`: `pos = str.len` and then `pos != str.len`.
        let split_tok = "    let t5 : Ptr ← Ptr.add str_p 1 8\n    \
            let t6 : U64 ← Mem.load U64 t5\n    let t7 : I32 := (UInt.toS 32 t6)\n    \
            pos_2 := t7\n    let t14 : Ptr ← Ptr.add str_p 1 8\n    \
            let t15 : U64 ← Mem.load U64 t14\n    \
            return ((SInt.ofBool 32 ((SInt.toU 64 pos_2) != t15)) != 0)\n";
        let params = [param("str", Arg::Bstr)];
        let out = short(&def(split_tok), &params);
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_str_short : s_str.length < 2 ^ 31)")
        );
        // `bstr_cut` tests the length with `>`; `bstr_splitchar` keeps it
        // in an `int` and does not test it; another `bstr`'s length.
        let greater = split_tok.replace(" != t15", " > t15");
        let untested = split_tok.replace("(SInt.toU 64 pos_2) != t15", "true");
        let other = split_tok.replace("Ptr.add str_p 1 8", "Ptr.add sep_p 1 8");
        for body in [greater, untested, other] {
            assert!(short(&def(&body), &params).is_empty(), "{body}");
        }
    }

    #[test]
    fn a_c_string_that_a_pointer_or_null_is_moved_from_by_an_int_is_short() {
        // `match_proto`: `url + l + 3`, with `l` an `int`.
        let body = "    let t6 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)\n    \
            let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (3 : I32))\n    return t7\n";
        let out = moved(&def(body), Res::OptMoved(Some("url")));
        assert_eq!(
            out.as_ref().map(|(b, _)| b.as_str()),
            Some("(h_url_short : s_url.length < 2 ^ 31)")
        );
        assert!(out.is_some_and(|(_, w)| w.contains("shorter than 2^31 bytes")));
        // Moved by a constant, another argument moved, another result.
        let constant = body.replace("(SInt.toInt l_1)", "8");
        assert!(moved(&def(&constant), Res::OptMoved(Some("url"))).is_none());
        assert!(moved(&def(body), Res::OptMoved(Some("proto"))).is_none());
        assert!(moved(&def(body), Res::CTail).is_none());
    }

    #[test]
    fn a_c_string_that_the_function_copies_for_itself_is_small() {
        // `mp_mkdirp`: `char *path = talloc_strdup(NULL, dir)`.
        let body = "    let mut dir_v : Ptr := dir\n    \
            let t2 : Ptr ← Talloc.ta_xstrdup Ptr.null dir_v\n    Talloc.ta_free t2\n";
        let path = |name| Param {
            ir: "ptr<const char:i8>",
            lean: "Ptr",
            ..param(name, Arg::CStr)
        };
        let params = [path("dir"), path("other")];
        let out = sizes(&def(body), &params, Res::Truth);
        assert_eq!(out.len(), 1);
        assert_eq!(
            out.first().map(|(b, _)| b.as_str()),
            Some("(h_dir_small : s_dir.length < Equiv.allocBound)")
        );
        assert!(out.iter().all(|(_, w)| w.contains("shorter than 1 MiB")));
        // Of a function whose caller gets the allocation, every slice is
        // small already.
        let parent = Param {
            arg: Arg::Parent,
            ..path("talloc_ctx")
        };
        let [dir, other] = params;
        assert_eq!(
            sizes(&def(body), &[parent, dir, other], Res::Truth).len(),
            2
        );
        // A copy of another string.
        let literal = body.replace("null dir_v", "null Statics.str_97");
        assert!(sizes(&def(&literal), &[path("dir")], Res::Truth).is_empty());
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

    #[test]
    fn a_c_string_whose_parts_the_function_keeps_in_an_array_is_small() {
        // `mp_match_lang`: `MP_TARRAY_APPEND(ta_ctx, lang_parts, ..)`.
        let body = "    let t1 : Ptr ← Talloc.ta_new_context Ptr.null\n    \
            let t3 : Agg ← Misc.Bstr_h.bstr0 fuel lang_v\n    \
            let t14 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__6\n";
        let named = |n: &'static str| Param {
            ir: "ptr<const char:i8>",
            lean: "Ptr",
            ..param(n, Arg::CStr)
        };
        let params = [named("lang"), named("sep")];
        let out = sizes(&def(body), &params, Res::Truth);
        let binders: Vec<&str> = out.iter().map(|(b, _)| b.as_str()).collect();
        assert_eq!(
            binders,
            ["(h_lang_small : s_lang.length < Equiv.allocBound)"]
        );
        // An array of the caller's, and one that never grows.
        for (from, to) in [
            ("Ptr.null", "ctx_v"),
            ("Talloc.ta_calc_prealloc_elems", "Talloc.ta_get_size"),
        ] {
            let other = body.replace(from, to);
            assert!(
                sizes(&def(&other), &params, Res::Truth).is_empty(),
                "{from}"
            );
        }
    }

    #[test]
    fn an_int_position_is_one_that_moves_a_pointer() {
        let body = "    let t3 : Ptr ← Ptr.add name_p 1 8\n    \
            let t4 : U64 ← Mem.load U64 t3\n    \
            let mut i_2 : I32 := (UInt.toS 32 (t4 - (1 : U64)))\n    \
            let t9 : Ptr ← Ptr.add t8 1 (SInt.toInt i_2)\n";
        assert!(int_position(&def(body), "name"));
        assert!(!int_position(&def(body), "other"));
        // Another index, the same index in another step, another length.
        for (from, to) in [
            ("1 (SInt.toInt i_2)", "1 (SInt.toInt j_2)"),
            ("← Ptr.add t8 1 (", "← Ptr.sub t8 1 ("),
            ("(t4 - ", "(t5 - "),
        ] {
            let other = body.replace(from, to);
            assert_ne!(other, body);
            assert!(!int_position(&def(&other), "name"), "{other}");
        }
    }
}
