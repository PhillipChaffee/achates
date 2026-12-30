//! The template for a cursor into a C string: a `char **` the C side
//! reads through and moves (`json.c`'s `eat_c (char **s, char c)`: `**s`,
//! then `*s += 1`), where the port takes the string as a slice and the
//! position as a `usize`, and gives the position back. The pointer the C
//! side holds is the string's start plus the position, a member at
//! offset 0 (`FieldIs`) that the struct tier reads and writes as it does
//! an integer through a pointer (`byref`). Its step for the byte at the
//! cursor is in `Equiv/Cursor.lean`.

use super::{Arg, Param};

/// The Lean module of the cursor's steps, and its file; only the
/// theorems that take a cursor import it.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Cursor", "Equiv/Cursor.lean");

/// The port's read of a C string's byte, which stays folded so that the
/// step relates it to the C side's read as a whole (`cstr_at_eq`).
pub(crate) const CSTR_AT: &str = ".clib.cstr_at";

/// The Rust type of the bytes a cursor points into.
const BYTES: &str = "Slice Std.U8";

/// Whether the C parameter `ir` (Lean type `c_lean`) is a cursor: a
/// pointer to a pointer to `char`, which the C side may move.
pub(super) fn is_cursor(c_lean: &str, ir: &str) -> bool {
    let Some(inner) = ir
        .strip_prefix("ptr<ptr<")
        .and_then(|i| i.strip_suffix(">>"))
    else {
        return false;
    };
    let inner = inner.strip_prefix("const ").unwrap_or(inner);
    let inner = inner.strip_prefix("unsigned ").unwrap_or(inner);
    c_lean == "Ptr" && matches!(inner, "char:i8" | "char:u8")
}

/// Whether the two Rust parameters `string` and `position` are what the
/// port takes for a cursor: the bytes and a `usize` into them.
pub(super) fn takes(string: &str, position: &str) -> bool {
    string == BYTES && position == "Std.Usize"
}

/// How many of the C parameters `c` (with their C types) are cursors:
/// walking them with the Rust parameters `r`, a cursor takes two, the
/// bytes and the position, where the port has them, a talloc parent
/// none, and any other parameter one. Another `char **`, such as a string
/// the C side appends to or a list of strings, is no cursor.
pub(super) fn count(c: &[(&(String, String), &str)], r: &[(String, String)]) -> usize {
    let (mut cursors, mut k) = (0, 0);
    for ((name, lean), ir) in c {
        if super::PARENTS.contains(&name.as_str()) {
            continue;
        }
        let pair = matches!(r.get(k..k + 2), Some([(_, bytes), (_, pos)]) if takes(bytes, pos));
        if is_cursor(lean, ir) && pair {
            cursors += 1;
            k += 2;
        } else {
            k += 1;
        }
    }
    cursors
}

/// If the C parameter of Lean type `lean` and C type `ir` is a cursor
/// that the port takes as bytes (the Rust parameter of type `rt`), its
/// position: the Rust parameter after the bytes, which it takes from
/// `rest`.
pub(super) fn position<'a>(
    lean: &str,
    ir: &str,
    rt: &str,
    rest: &mut std::slice::Iter<'a, (String, String)>,
) -> Option<Result<&'a str, String>> {
    if !is_cursor(lean, ir) || rt != BYTES {
        return None;
    }
    Some(
        rest.next()
            .filter(|(_, pos)| takes(rt, pos))
            .map(|(_, pos)| pos.as_str())
            .ok_or_else(|| format!("cursor `{ir}` ↔ `{rt}` and no `Std.Usize` after it")),
    )
}

/// The Rust type a cursor comes back as: its position.
pub(super) fn back_type<'a>(p: &Param<'a>) -> Option<&'a str> {
    (p.arg == Arg::Cursor).then_some(p.rust)
}

/// Fails when the parameters given back (`back`, their indices) leave out
/// a cursor: the C side may move it, and a statement would lose that.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let lost = params
        .iter()
        .enumerate()
        .find(|(k, p)| back_type(p).is_some() && !back.contains(k));
    match lost {
        Some((_, p)) => Err(format!(
            "cursor: the port does not give the position of `{}` (`{}`) back",
            p.name, p.ir
        )),
        None => Ok(()),
    }
}

/// The pointer at the cursor `n`, `pos` bytes into its string.
fn at(n: &str, pos: &str) -> String {
    format!("(.obj b_{n} (o_{n} + ({pos}.val : Int)))")
}

/// The binders of a cursor parameter, the Rust arguments it gives, the
/// kind of its argument for the shape, and the hypothesis it adds, in
/// words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    let binders = format!(
        "({n} : Achates.Ptr) (b_{n} : Nat) (o_{n} : Int) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) \
         (pos_{n} : Aeneas.Std.Usize) (h_{n}_str : Equiv.IsCStr m (.obj b_{n} o_{n}) s_{n}) \
         (h_{n}_pos : pos_{n}.val ≤ s_{n}.length) (h_{n}_fits : s_{n}.length < Aeneas.Std.Usize.max) \
         (h_{n} : Equiv.FieldIs m {n} 0 Achates.Ptr {})",
        at(n, &format!("pos_{n}"))
    );
    let why = format!(
        "`{n}` (`{ir}`) points to a pointer `pos_{n}` bytes into live memory that holds the bytes of \
         `s_{n}` and then a NUL, at most at the NUL; `s_{n}` and its NUL are at most `Usize.max` \
         bytes, so `pos_{n} + 1` is a `usize`"
    );
    (binders, format!("s_{n} pos_{n}"), "cursor", Some(why))
}

/// For a cursor given back as `yk`: the bytes the C side may write, and
/// where the pointer there points after the call.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("({n}, 8)"),
        format!("Equiv.FieldIs m' {n} 0 Achates.Ptr {}", at(n, yk)),
    )
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::super::{Def, Passed, Proto, StructArgs, statement};
    use super::*;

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

    /// `eat_c (const char **s, char c)`: the port takes the bytes and the
    /// position, and gives the position back with the result.
    #[test]
    fn a_cursor_read_moved_and_given_back() {
        let c = def(
            "C.eat_c",
            &[("fuel", "Nat"), ("s", "Ptr"), ("c", "I8")],
            "M Bool",
        );
        let p = Proto {
            params: vec!["ptr<ptr<const char:i8>>".into(), "char:i8".into()],
            ret: "_Bool:u8".into(),
        };
        let r = def(
            "R.eat_c",
            &[
                ("src", "Slice Std.U8"),
                ("pos", "Std.Usize"),
                ("c", "Std.U8"),
            ],
            "Result (Bool × Std.Usize)",
        );
        let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
        assert!(
            st.text.contains(
                "(h_s_pos : pos_s.val ≤ s_s.length) (h_s_fits : s_s.length < Aeneas.Std.Usize.max) \
                 (h_s : Equiv.FieldIs m s 0 Achates.Ptr (.obj b_s (o_s + (pos_s.val : Int))))"
            ),
            "{}",
            st.text
        );
        assert!(
            st.text.contains(
                "Equiv.UnchangedIn m m' [(s, 8)] ∧ y.1 = r ∧ \
                 Equiv.FieldIs m' s 0 Achates.Ptr (.obj b_s (o_s + (y.2.val : Int)))"
            ),
            "{}",
            st.text
        );
        assert!(
            st.text.contains("(R.eat_c s_s pos_s (Equiv.charU8 c))"),
            "{}",
            st.text
        );
        assert!(st.cursor());
        assert_eq!(st.passed[0], ("s".to_owned(), Passed::Cursor));
        assert_eq!(st.preconditions.len(), 1, "{:?}", st.preconditions);
        // The port must give the position back.
        let lost = def(
            "R.eat_c",
            &[
                ("src", "Slice Std.U8"),
                ("pos", "Std.Usize"),
                ("c", "Std.U8"),
            ],
            "Result Bool",
        );
        let e = statement("t", &c, &p, &lost, None, false, &StructArgs::new()).unwrap_err();
        assert!(e.contains("does not give the position"), "{e}");
    }

    #[test]
    fn a_cursor_is_a_pointer_to_a_char_pointer() {
        assert!(is_cursor("Ptr", "ptr<ptr<char:i8>>"));
        assert!(is_cursor("Ptr", "ptr<ptr<const char:i8>>"));
        assert!(is_cursor("Ptr", "ptr<ptr<const unsigned char:u8>>"));
        assert!(!is_cursor("Ptr", "ptr<char:i8>"));
        assert!(!is_cursor("Ptr", "ptr<ptr<struct bstr>>"));
        assert!(!is_cursor("Agg", "ptr<ptr<char:i8>>"));
    }

    #[test]
    fn the_port_takes_a_cursor_as_bytes_and_a_position() {
        assert!(takes("Slice Std.U8", "Std.Usize"));
        assert!(!takes("Slice Std.U8", "Std.U32"));
        assert!(!takes("alloc.vec.Vec Std.U8", "Std.Usize"));
        let rest = [("pos".to_owned(), "Std.Usize".to_owned())];
        assert_eq!(
            position("Ptr", "ptr<ptr<char:i8>>", "Slice Std.U8", &mut rest.iter()),
            Some(Ok("Std.Usize"))
        );
        assert_eq!(
            position("Ptr", "ptr<char:i8>", "Slice Std.U8", &mut rest.iter()),
            None
        );
        let byte = [("c".to_owned(), "Std.U8".to_owned())];
        let e = position("Ptr", "ptr<ptr<char:i8>>", "Slice Std.U8", &mut byte.iter());
        assert!(
            matches!(&e, Some(Err(why)) if why.contains("no `Std.Usize` after it")),
            "{e:?}"
        );
        // `term_disp_width`'s `cut_pos`, which the port takes as an offset
        // alone, keeps its own reason.
        let cut = "ptr<ptr<const unsigned char:u8>>";
        assert_eq!(position("Ptr", cut, "Std.Usize", &mut rest.iter()), None);
    }

    /// A `char **` is a cursor where the port takes the bytes and a
    /// position for it, and no other.
    #[test]
    fn only_a_char_pointer_pointer_the_port_takes_as_bytes_and_a_position_is_a_cursor() {
        let r = |types: &[&str]| -> Vec<(String, String)> {
            types
                .iter()
                .map(|t| ("x".to_owned(), (*t).to_owned()))
                .collect()
        };
        let c = |params: &[(&str, &str, &str)]| -> Vec<((String, String), String)> {
            params
                .iter()
                .map(|(n, lean, ir)| (((*n).to_owned(), (*lean).to_owned()), (*ir).to_owned()))
                .collect()
        };
        let n = |c: &[((String, String), String)], r: &[(String, String)]| {
            count(
                &c.iter().map(|(p, ir)| (p, ir.as_str())).collect::<Vec<_>>(),
                r,
            )
        };
        let cursor = ("s", "Ptr", "ptr<ptr<char:i8>>");
        // `eat_c (char **s, char c)`, and after a talloc parent.
        let eat_c = r(&["Slice Std.U8", "Std.Usize", "Std.U8"]);
        assert_eq!(n(&c(&[cursor, ("c", "I8", "char:i8")]), &eat_c), 1);
        let parent = ("ta_parent", "Ptr", "ptr<void>");
        assert_eq!(n(&c(&[parent, cursor, ("c", "I8", "char:i8")]), &eat_c), 1);
        // A string the C side appends to, against the port's vector.
        let append = r(&["alloc.vec.Vec Std.U8", "Slice Std.U8", "Std.Usize"]);
        assert_eq!(n(&c(&[cursor, cursor]), &append), 1);
        assert_eq!(n(&c(&[cursor]), &r(&["alloc.vec.Vec Std.U8"])), 0);
        // A list of strings.
        let list = r(&["Slice (alloc.vec.Vec Std.U8)", "Slice Std.U8"]);
        let bstr = ("b", "Agg", "struct bstr");
        assert_eq!(n(&c(&[cursor, bstr]), &list), 0);
    }
}
