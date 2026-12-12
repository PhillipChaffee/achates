//! Where a pointer a function returns lies in its C string argument
//! (`Equiv/CStrViews.lean`): a `const char *` result into the one C string
//! argument, against the port's slice of the rest of that string
//! (`path_utils.c`'s `mp_basename`). The statement's relation is
//! `Equiv.CTail`. The caller's script gets two facts from its callees'
//! theorems: a callee that returns a view of its one C string argument
//! says the view starts there (`Equiv.StartsAt`, `bstr0`), and a callee
//! that returns a view of its one `bstr` argument says where in it the
//! view lies (`Equiv.Tail`, as the views round's callers get it).

use super::views;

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
                .or_else(|| views::tail_have(l))
                .unwrap_or_else(|| l.to_owned())
        })
        .collect::<Vec<_>>()
        .join("\n");
    if script.ends_with('\n') {
        out.push('\n');
    }
    out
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
            out.contains("Equiv.SameBlock [path] r ∧ Equiv.Tail path s_path r y)"),
            "{out}"
        );
        assert!(out.ends_with("cstr_cases h_path\n"));
        // Two strings: no one start.
        let two = BSTR0.replace("PtrBlock [s]", "PtrBlock [s, t]");
        assert_eq!(adjust(&two), two);
    }
}
