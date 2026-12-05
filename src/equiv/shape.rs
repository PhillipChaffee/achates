//! The templates: from the C and Rust signatures of a pair, the Lean
//! statement of their equality, or the reason no template applies.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::lean::Def;
use crate::equiv::structs::pointee_tag;

/// How a C scalar becomes the Rust one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Conv {
    /// The same Lean type on both sides (`Bool`).
    Id,
    /// Through this function of `Equiv`.
    Fn(&'static str),
}

/// How one argument is passed on each side.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Arg<'a> {
    /// An integer or `_Bool`.
    Scalar(Conv),
    /// A `struct bstr` by value; Rust takes the bytes as a slice.
    Bstr,
    /// A pointer to a NUL-terminated string; Rust takes the bytes before
    /// the NUL as a slice.
    CStr,
    /// A pointer to a struct; Rust takes the struct, which the relation
    /// relates to the C struct in memory.
    Struct(&'a StructArg),
}

/// The relation of a struct argument, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StructArg {
    /// The relation's full name.
    pub(crate) rel: String,
    /// The Rust struct's full name.
    pub(crate) rust: String,
    /// The C struct's size in bytes: what a function that gives the
    /// struct back may write.
    pub(crate) size: u64,
}

/// The relation of each C struct and Rust struct, by the C tag and the
/// Rust type as the Aeneas file names it, or why there is none.
pub(crate) type StructArgs = BTreeMap<(String, String), Result<StructArg, String>>;

/// How an argument passes, for the scripts that depend on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Passed {
    Scalar,
    Bstr,
    CStr,
    Struct,
}

/// How the result corresponds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Res {
    /// `y = conv r`.
    Scalar(Conv),
    /// A C truth value (0 or 1) and a Rust `bool`.
    Truth,
    /// A `struct bstr` view and a Rust slice, compared by bytes.
    Bstr,
}

/// A pair the templates cover.
#[derive(Debug, Clone)]
pub(crate) struct Statement {
    pub(crate) shape: String,
    pub(crate) text: String,
    /// The hypotheses of the statement, each in words, for the report.
    pub(crate) preconditions: Vec<String>,
    /// Some argument is a `bstr` (`IsBstr` hypothesis).
    pub(crate) bstr_arg: bool,
    /// Some argument is a C string (`IsCStr` hypothesis).
    pub(crate) cstr_arg: bool,
    /// The only argument is an 8-bit integer and the result is not a
    /// `bstr`.
    pub(crate) byte_arg: bool,
    /// The relations of the struct arguments, by their full names.
    pub(crate) relations: Vec<String>,
    /// The C parameters by their Lean names, in order, and how each
    /// passes.
    pub(crate) passed: Vec<(String, Passed)>,
}

/// The C prototype as the front end reads it, for what the Lean types do
/// not say (which struct an `Agg` is, what a `Ptr` points to).
#[derive(Debug, Clone)]
pub(crate) struct Proto {
    pub(crate) params: Vec<String>,
    pub(crate) ret: String,
}

fn int_conv(c: &str, r: &str) -> Option<Conv> {
    Some(Conv::Fn(match (c, r) {
        ("U8", "Std.U8") => "Equiv.u8",
        ("U16", "Std.U16") => "Equiv.u16",
        ("U32", "Std.U32") => "Equiv.u32",
        ("U64", "Std.U64") => "Equiv.u64",
        ("I8", "Std.I8") => "Equiv.i8",
        ("I16", "Std.I16") => "Equiv.i16",
        ("I32", "Std.I32") => "Equiv.i32",
        ("I64", "Std.I64") => "Equiv.i64",
        ("I8", "Std.U8") => "Equiv.charU8",
        ("Bool", "Bool") => return Some(Conv::Id),
        _ => return None,
    }))
}

fn is_char_ptr(ir: &str) -> bool {
    ir.starts_with("ptr<") && (ir.contains("char:i8") || ir.contains("char:u8"))
}

fn arg<'a>(c_lean: &str, ir: &str, rust: &str, structs: &'a StructArgs) -> Result<Arg<'a>, String> {
    if let Some(conv) = int_conv(c_lean, rust) {
        return Ok(Arg::Scalar(conv));
    }
    if let (Some(tag), "Ptr") = (pointee_tag(ir), c_lean)
        && let Some(found) = structs.get(&(tag.to_owned(), rust.to_owned()))
    {
        return found
            .as_ref()
            .map(Arg::Struct)
            .map_err(|why| format!("argument `{ir}` ↔ `{rust}`: {why}"));
    }
    match (c_lean, rust) {
        ("Agg", "Slice Std.U8") if ir == "struct bstr" => Ok(Arg::Bstr),
        ("Ptr", "Slice Std.U8") if is_char_ptr(ir) => Ok(Arg::CStr),
        _ => Err(format!("argument `{ir}` ↔ `{rust}`")),
    }
}

fn res(c_lean: &str, ir: &str, rust: &str) -> Result<Res, String> {
    if let Some(conv) = int_conv(c_lean, rust) {
        return Ok(Res::Scalar(conv));
    }
    match (c_lean, rust) {
        ("I32", "Bool") => Ok(Res::Truth),
        ("Agg", "Slice Std.U8") if ir == "struct bstr" => Ok(Res::Bstr),
        _ => Err(format!("result `{ir}` ↔ `{rust}`")),
    }
}

fn apply(conv: Conv, x: &str) -> String {
    match conv {
        Conv::Id => x.to_owned(),
        Conv::Fn(c) => format!("({c} {x})"),
    }
}

/// The C parameters a port drops: the talloc parent of what the function
/// allocates, and the logger.
const DROPPED: [&str; 3] = ["talloc_ctx", "ta_parent", "log"];

/// One C parameter: its Lean name and type, its C type, the Rust type,
/// and how it passes.
struct Param<'a> {
    name: &'a str,
    lean: &'a str,
    ir: &'a str,
    rust: &'a str,
    arg: Arg<'a>,
}

/// `A × B` as `A` and `B`: split at the first `×` outside parentheses.
fn pair_type(t: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    for (i, c) in t.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '×' if depth == 0 => {
                return Some((t.get(..i)?.trim(), t.get(i + '×'.len_utf8()..)?.trim()));
            }
            _ => {}
        }
    }
    None
}

/// `(t)` as `t`.
fn unparen(t: &str) -> &str {
    t.strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(t)
}

/// The parameters and result of a pair, and the struct parameter the Rust
/// side gives back with its result, if it does; or why no template takes
/// them.
fn signature<'a>(
    c: &'a Def,
    proto: &'a Proto,
    rust: &'a Def,
    structs: &'a StructArgs,
) -> Result<(Vec<Param<'a>>, Res, Option<usize>), String> {
    let c_params: Vec<(&(String, String), &String)> = c
        .params
        .iter()
        .filter(|(n, _)| n != "fuel")
        .zip(&proto.params)
        .collect();
    if c_params
        .iter()
        .any(|((n, _), _)| DROPPED.contains(&n.as_str()))
    {
        return Err("allocation: the C side takes a talloc parent or a logger".to_owned());
    }
    if c_params.len() != rust.params.len() {
        return Err(format!(
            "parameter lists differ: C has {}, Rust has {}",
            c_params.len(),
            rust.params.len()
        ));
    }
    let mut params = Vec::new();
    for (((n, ct), ir), (_, rt)) in c_params.iter().zip(&rust.params) {
        params.push(Param {
            name: n,
            lean: ct,
            ir,
            rust: rt,
            arg: arg(ct, ir, rt, structs)?,
        });
    }
    let c_ret = c.ret.strip_prefix("M ").unwrap_or(&c.ret);
    let r_ret = unparen(rust.ret.strip_prefix("Result ").unwrap_or(&rust.ret));
    let Some((first, back)) = pair_type(r_ret) else {
        return Ok((params, res(c_ret, &proto.ret, r_ret)?, None));
    };
    // A struct the Rust side takes by value and gives back: the C side
    // changes it in place.
    let k = params
        .iter()
        .position(|p| matches!(p.arg, Arg::Struct(_)) && p.rust == back)
        .ok_or_else(|| "output through a pointer: Rust returns a tuple".to_owned())?;
    Ok((params, res(c_ret, &proto.ret, unparen(first))?, Some(k)))
}

/// The statement for one pair, or why there is none. Its proof is
/// `TACTIC`, which the runner replaces.
///
/// `reads_statics` says that the C side reads objects with static storage,
/// so the memory must hold them as `Statics.init` leaves them.
/// `adjacency` says that the C side takes `[Adjacency]`: the theorem then
/// takes one too, so it holds for every answer the layout may give.
/// `structs` relates the C structs the C side takes pointers to and the
/// Rust structs the Rust side takes.
pub(crate) fn statement(
    thm: &str,
    c: &Def,
    proto: &Proto,
    rust: &Def,
    reads_statics: bool,
    adjacency: bool,
    structs: &StructArgs,
) -> Result<Statement, String> {
    let (params, result, back) = signature(c, proto, rust, structs)?;
    let mut binders = String::from(if adjacency {
        "[Achates.Adjacency] (m : Achates.Mem)"
    } else {
        "(m : Achates.Mem)"
    });
    let mut c_args = String::new();
    let mut r_args = String::new();
    let mut pre = Vec::new();
    let mut kinds = Vec::new();
    if reads_statics {
        binders.push_str(" (h_statics : Equiv.StaticsReady m)");
        pre.push("the memory holds the static objects as `Statics.init` leaves them".to_owned());
    }
    for p in &params {
        let (binder, r_arg, kind, why) = param_text(p);
        let _ = write!(c_args, " {}", p.name);
        let _ = write!(binders, " {binder}");
        let _ = write!(r_args, " {r_arg}");
        pre.extend(why);
        kinds.push(kind);
    }
    let (rel, res_kind) = result_text(result, back.and_then(|k| params.get(k)));
    kinds.sort_unstable();
    kinds.dedup();
    let arg_kinds = if kinds.is_empty() {
        "no".to_owned()
    } else {
        kinds.join(" and ")
    };
    let shape = format!("{arg_kinds} arguments, {res_kind}");
    let text = format!(
        "/-- `{}` and `{}`. Shape: {shape}. -/\ntheorem {thm} {binders} :\n    \
         Equiv.Equal (fun r m' y => {rel})\n      \
         (fun fuel => {} fuel{c_args}) m\n      ({}{r_args}) := by\n  TACTIC\n",
        c.name, rust.name, c.name, rust.name
    );
    Ok(Statement {
        shape,
        text,
        preconditions: pre,
        bstr_arg: params.iter().any(|p| p.arg == Arg::Bstr),
        cstr_arg: params.iter().any(|p| p.arg == Arg::CStr),
        byte_arg: matches!(params.as_slice(), [p] if matches!(p.arg, Arg::Scalar(_))
            && matches!(p.lean, "I8" | "U8"))
            && !matches!(result, Res::Bstr),
        relations: params
            .iter()
            .filter_map(|p| match p.arg {
                Arg::Struct(s) => Some(s.rel.clone()),
                _ => None,
            })
            .collect(),
        passed: params
            .iter()
            .map(|p| {
                let how = match p.arg {
                    Arg::Scalar(_) => Passed::Scalar,
                    Arg::Bstr => Passed::Bstr,
                    Arg::CStr => Passed::CStr,
                    Arg::Struct(_) => Passed::Struct,
                };
                (p.name.to_owned(), how)
            })
            .collect(),
    })
}

/// A parameter's binders, the Rust argument it gives, the kind of its
/// argument for the shape, and the hypothesis it adds, in words.
fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    match p.arg {
        Arg::Scalar(conv) => (
            format!("({n} : Achates.{})", p.lean),
            apply(conv, n),
            "scalar",
            None,
        ),
        Arg::Bstr => (
            format!(
                "({n} : Achates.Agg) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.IsBstr m {n} s_{n})"
            ),
            format!("s_{n}"),
            "bstr",
            Some(format!(
                "`{n}` (`{ir}`) is a view of `s_{n}`: its start is an object pointer to live memory holding those bytes"
            )),
        ),
        Arg::CStr => (
            format!(
                "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.IsCStr m {n} s_{n})"
            ),
            format!("s_{n}"),
            "C string",
            Some(format!(
                "`{n}` (`{ir}`) points to live memory holding the bytes of `s_{n}` and then a NUL"
            )),
        ),
        Arg::Struct(s) => (
            format!(
                "({n} : Achates.Ptr) (v_{n} : {}) (h_{n} : {} m {n} v_{n})",
                s.rust, s.rel
            ),
            format!("v_{n}"),
            "struct pointer",
            Some(format!(
                "`{n}` (`{ir}`) points to a struct whose members hold the fields of `v_{n}`, as `{}` relates them",
                s.rel
            )),
        ),
    }
}

/// The relation of the results and the memory after, and the result's
/// kind for the shape. With `back`, the struct parameter the Rust side
/// gives back: the C side may change that struct's bytes and nothing else,
/// and afterwards the struct relates to the one given back.
fn result_text(result: Res, back: Option<&Param<'_>>) -> (String, String) {
    let y = if back.is_some() { "y.1" } else { "y" };
    let (rel, kind) = match result {
        Res::Scalar(conv) => (format!("{y} = {}", apply(conv, "r")), "scalar"),
        Res::Truth => (format!("r = Equiv.ofBool {y}"), "truth value"),
        Res::Bstr => (format!("Equiv.IsBstr m' r {y}"), "bstr view"),
    };
    match back.map(|p| (p.name, p.arg)) {
        Some((n, Arg::Struct(s))) => (
            format!(
                "Equiv.UnchangedBut m m' {n} {} ∧ {rel} ∧ {} m' {n} y.2",
                s.size, s.rel
            ),
            format!("{kind} result, struct given back"),
        ),
        _ => (
            format!("Equiv.Unchanged m m' ∧ {rel}"),
            format!("{kind} result"),
        ),
    }
}

#[cfg(test)]
mod tests {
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

    #[test]
    fn bstr_arguments_and_an_int_result() {
        let c = def(
            "C.bstrcmp",
            &[("fuel", "Nat"), ("a", "Agg"), ("b", "Agg")],
            "M I32",
        );
        let r = def(
            "R.bstrcmp",
            &[("a", "Slice Std.U8"), ("b", "Slice Std.U8")],
            "Result Std.I32",
        );
        let p = Proto {
            params: vec!["struct bstr".into(), "struct bstr".into()],
            ret: "int:i32".into(),
        };
        let s = statement("t", &c, &p, &r, false, false, &StructArgs::new()).unwrap();
        assert!(s.text.contains("theorem t (m : Achates.Mem)"));
        let s = statement("t", &c, &p, &r, false, true, &StructArgs::new()).unwrap();
        assert!(
            s.text
                .contains("theorem t [Achates.Adjacency] (m : Achates.Mem)")
        );
        assert_eq!(s.shape, "bstr arguments, scalar result");
        assert!(s.text.contains("(h_a : Equiv.IsBstr m a s_a)"));
        assert!(s.text.contains("y = (Equiv.i32 r)"));
        assert!(s.text.contains("(R.bstrcmp s_a s_b)"));
        assert_eq!(s.preconditions.len(), 2);
        assert!(s.bstr_arg && !s.cstr_arg);
        let passed = vec![
            ("a".to_owned(), Passed::Bstr),
            ("b".to_owned(), Passed::Bstr),
        ];
        assert_eq!(s.passed, passed);
    }

    fn structs() -> StructArgs {
        BTreeMap::from([
            (
                ("s".to_owned(), "m.S".to_owned()),
                Ok(StructArg {
                    rel: "Equiv.KGen.Rel_s".to_owned(),
                    rust: "k.m.S".to_owned(),
                    size: 24,
                }),
            ),
            (
                ("t".to_owned(), "m.T".to_owned()),
                Err("no fields of `m.T` in the Aeneas output".to_owned()),
            ),
        ])
    }

    #[test]
    fn a_struct_pointer_read_and_given_back() {
        let c = def(
            "C.f",
            &[("fuel", "Nat"), ("p", "Ptr"), ("x", "I64")],
            "M I32",
        );
        let proto = Proto {
            params: vec!["ptr<struct s>".into(), "long:i64".into()],
            ret: "int:i32".into(),
        };
        let read = def("R.f", &[("p", "m.S"), ("x", "Std.I64")], "Result Std.I32");
        let st = statement("t", &c, &proto, &read, false, false, &structs()).unwrap();
        assert!(st.text.contains(
            "(p : Achates.Ptr) (v_p : k.m.S) (h_p : Equiv.KGen.Rel_s m p v_p) (x : Achates.I64)"
        ));
        assert!(st.text.contains("Equiv.Unchanged m m' ∧ y = (Equiv.i32 r)"));
        assert!(st.text.contains("(R.f v_p (Equiv.i64 x))"));
        assert_eq!(
            st.shape,
            "scalar and struct pointer arguments, scalar result"
        );
        assert_eq!(st.relations, ["Equiv.KGen.Rel_s"]);
        assert_eq!(st.passed[0].1, Passed::Struct);
        let back = def(
            "R.f",
            &[("p", "m.S"), ("x", "Std.I64")],
            "Result (Std.I32 × m.S)",
        );
        let st = statement("t", &c, &proto, &back, false, false, &structs()).unwrap();
        assert!(
            st.text.contains(
                "Equiv.UnchangedBut m m' p 24 ∧ y.1 = (Equiv.i32 r) ∧ Equiv.KGen.Rel_s m' p y.2"
            ),
            "{}",
            st.text
        );
        assert_eq!(
            st.shape,
            "scalar and struct pointer arguments, scalar result, struct given back"
        );
        // A struct with no relation, and a pair whose second part is not
        // the struct.
        let other = def("R.f", &[("p", "m.T"), ("x", "Std.I64")], "Result Std.I32");
        let tproto = Proto {
            params: vec!["ptr<const struct t>".into(), "long:i64".into()],
            ret: "int:i32".into(),
        };
        let e = statement("t", &c, &tproto, &other, false, false, &structs()).unwrap_err();
        assert_eq!(
            e,
            "argument `ptr<const struct t>` ↔ `m.T`: no fields of `m.T` in the Aeneas output"
        );
        let pair = def(
            "R.f",
            &[("p", "m.S"), ("x", "Std.I64")],
            "Result (Std.I32 × Std.I64)",
        );
        let e = statement("t", &c, &proto, &pair, false, false, &structs()).unwrap_err();
        assert!(e.starts_with("output through a pointer"));
        assert_eq!(pair_type("(A × B) × C"), Some(("(A × B)", "C")));
    }

    #[test]
    fn a_tuple_result_has_no_template() {
        let c = def("C.f", &[("fuel", "Nat"), ("a", "Agg")], "M I32");
        let r = def(
            "R.f",
            &[("a", "Slice Std.U8")],
            "Result (Std.I32 × (Slice Std.U8))",
        );
        let p = Proto {
            params: vec!["struct bstr".into()],
            ret: "int:i32".into(),
        };
        let e = statement("t", &c, &p, &r, false, false, &StructArgs::new()).unwrap_err();
        assert!(e.starts_with("output through a pointer"));
    }
}
