//! The templates: from the C and Rust signatures of a pair, the Lean
//! statement of their equality, or the reason no template applies.

use std::collections::{BTreeMap, BTreeSet};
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
    /// A pointer to bytes (`void *`); Rust takes them as a slice, whose
    /// length the next parameter bounds.
    Buffer,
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
    /// The full name of the predicate that says a region shares no byte
    /// with the struct and what its members point to.
    pub(crate) apart: String,
    /// The backends the struct can run on, by the stem of their file and
    /// so by the port's module of their functions.
    pub(crate) backends: BTreeMap<String, BackendArg>,
}

/// A backend of a struct argument, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BackendArg {
    /// The full name of the predicate that the struct runs on it.
    pub(crate) pred: String,
    /// The full name of the relation of the backend's own record.
    pub(crate) rel: String,
    /// The Rust struct's field the port matches on to reach the state.
    pub(crate) field: String,
    /// The functions of the backend's module that match on `field` of
    /// their first argument, as the port names them in a call: calling
    /// one with the struct reaches the state as a `match` of its own does.
    pub(crate) matchers: Vec<String>,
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
    Buffer,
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
    /// Nothing on either side.
    Unit,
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
    /// The relations of the struct arguments and their apartness
    /// predicates, by their full names.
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
        ("Agg", "Slice Std.U8" | "alloc.vec.Vec Std.U8") if ir == "struct bstr" => Ok(Arg::Bstr),
        ("Ptr", "Slice Std.U8") if is_char_ptr(ir) => Ok(Arg::CStr),
        ("Ptr", "Slice Std.U8") if matches!(ir, "ptr<void>" | "ptr<const void>") => Ok(Arg::Buffer),
        _ => Err(format!("argument `{ir}` ↔ `{rust}`")),
    }
}

/// A C pointer parameter the callee may write through: not to `const`.
fn writable(ir: &str) -> bool {
    ir.starts_with("ptr<") && !ir.starts_with("ptr<const ")
}

fn res(c_lean: &str, ir: &str, rust: &str) -> Result<Res, String> {
    if let Some(conv) = int_conv(c_lean, rust) {
        return Ok(Res::Scalar(conv));
    }
    match (c_lean, rust) {
        ("I32", "Bool") => Ok(Res::Truth),
        ("Agg", "Slice Std.U8") if ir == "struct bstr" => Ok(Res::Bstr),
        ("Unit", "Unit") => Ok(Res::Unit),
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
    /// For a struct the Rust side reaches a backend's state through: that
    /// backend, the one of the Rust function's module.
    backend: Option<&'a BackendArg>,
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

/// The parts of `t` as a right-nested product: `A × B × C` gives `A`,
/// `B` and `C`; a part in parentheses stays whole.
fn components(t: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = t;
    while let Some((a, b)) = pair_type(rest) {
        out.push(unparen(a));
        rest = b;
    }
    out.push(unparen(rest));
    out
}

/// The parameters and result of a pair, and the parameters the Rust side
/// gives back after its result, in the order it returns them.
struct Signature<'a> {
    params: Vec<Param<'a>>,
    result: Res,
    /// The Rust result is a tuple whose first part is the result; with a
    /// C `void` result, every part is a parameter given back.
    leading_result: bool,
    back: Vec<usize>,
    /// The port's outside world, when the Rust side takes it: the full
    /// name of its structure.
    host: Option<String>,
    /// Where the Rust result holds the world after the call, among its
    /// parts: no part of the C side's result.
    world: Option<usize>,
}

/// The port's outside world, when the Rust function takes it first, as
/// Aeneas translates a function generic in the trait `Host`
/// (`(hostHostInst : host.Host H) (h : H)`): the full name of the
/// structure and the parameters after the world's.
fn host_params(rust: &Def) -> (Option<String>, &[(String, String)]) {
    match rust.params.as_slice() {
        [(_, inst), (_, w), rest @ ..] if w == "H" => inst
            .strip_suffix(" H")
            .filter(|s| s.ends_with("host.Host"))
            .map_or((None, &rust.params[..]), |s| {
                let root = rust.name.split('.').next().unwrap_or_default();
                (Some(format!("{root}.{s}")), rest)
            }),
        _ => (None, &rust.params),
    }
}

/// The Rust function takes the port's outside world.
pub(crate) fn takes_world(rust: &Def) -> bool {
    host_params(rust).0.is_some()
}

/// The methods of the port's outside world that the definitions `defs`
/// call: `inst.m` for the instance `inst` each one takes first.
pub(crate) fn world_methods<'a>(defs: impl IntoIterator<Item = &'a Def>) -> BTreeSet<String> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = BTreeSet::new();
    for d in defs {
        let (Some(_), Some((inst, _))) = (host_params(d).0, d.params.first()) else {
            continue;
        };
        let head = format!("{inst}.");
        for (i, _) in d.body.match_indices(&head) {
            let before = d.body.get(..i).and_then(|b| b.chars().next_back());
            if before.is_some_and(|c| ident(c) || c == '.') {
                continue;
            }
            let rest = d.body.get(i + head.len()..).unwrap_or_default();
            let name: String = rest.chars().take_while(|c| ident(*c)).collect();
            if !name.is_empty() {
                out.insert(name);
            }
        }
    }
    out
}

/// `body` calls `f` with `arg` first: `f arg` and then no more of a name.
fn calls_with(body: &str, f: &str, arg: &str) -> bool {
    let call = format!("{f} {arg}");
    body.match_indices(&call).any(|(i, _)| {
        body.get(i + call.len()..)
            .and_then(|r| r.chars().next())
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'))
    })
}

/// The binders a theorem gives the port's outside world (the structure
/// `host`): every type of state, every instance and every state, so the
/// theorem holds for every world.
pub(crate) fn world_binders(host: &str) -> String {
    format!("(H : Type) (inst : {host} H) (h : H)")
}

/// `binders` without the world's type and instance, which a callee's
/// statement then shares with its caller's: a contract or a step stated
/// by a callee's theorem is about the caller's world, in every state.
pub(crate) fn shared_world(binders: &str) -> &str {
    binders
        .strip_prefix("(H : Type) (inst : ")
        .and_then(|r| r.split_once(" H) "))
        .map_or(binders, |(_, rest)| rest)
}

/// The parameters and result of a pair, or why no template takes them.
fn signature<'a>(
    c: &'a Def,
    proto: &'a Proto,
    rust: &'a Def,
    structs: &'a StructArgs,
) -> Result<Signature<'a>, String> {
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
    let (host, r_params) = host_params(rust);
    if c_params.len() != r_params.len() {
        return Err(format!(
            "parameter lists differ: C has {}, Rust has {}",
            c_params.len(),
            r_params.len()
        ));
    }
    let module = rust.name.rsplit('.').nth(1).unwrap_or_default();
    let mut params = Vec::new();
    for (((n, ct), ir), (rn, rt)) in c_params.iter().zip(r_params) {
        let arg = arg(ct, ir, rt, structs)?;
        // The Rust side matches on the field that holds the backend's
        // state, itself or through a function of its module that does:
        // the C side then reads the backend's own record.
        let backend = match arg {
            Arg::Struct(s) => s.backends.get(module).filter(|b| {
                rust.body.contains(&format!("match {rn}.{} with", b.field))
                    || b.matchers.iter().any(|f| calls_with(&rust.body, f, rn))
            }),
            _ => None,
        };
        params.push(Param {
            name: n,
            lean: ct,
            ir,
            rust: rt,
            arg,
            backend,
        });
    }
    let c_ret = c.ret.strip_prefix("M ").unwrap_or(&c.ret);
    let r_ret = unparen(rust.ret.strip_prefix("Result ").unwrap_or(&rust.ret));
    let mut parts = components(r_ret);
    // The world after the call is no part of the C side's result.
    let world = host
        .as_ref()
        .and_then(|_| parts.iter().position(|p| *p == "H"));
    if let Some(w) = world {
        parts.remove(w);
    }
    let (result, leading_result, backs) = match parts.split_first() {
        None if c_ret == "Unit" && world.is_some() => (Res::Unit, false, &parts[..]),
        Some(_) if c_ret == "Unit" && r_ret != "Unit" => (Res::Unit, false, &parts[..]),
        Some((first, later)) => (res(c_ret, &proto.ret, first)?, true, later),
        None => return Err(format!("result `{}` ↔ `{r_ret}`", proto.ret)),
    };
    let back = given_back(&params, backs)?;
    Ok(Signature {
        params,
        result,
        leading_result,
        back,
        host,
        world,
    })
}

/// The parameters the Rust side gives back as `backs`: for each, in
/// order, the next parameter of its type that the C side may write
/// through; or why they cannot be told apart.
fn given_back(params: &[Param<'_>], backs: &[&str]) -> Result<Vec<usize>, String> {
    let can = |p: &Param<'_>, ty: &str| {
        matches!(p.arg, Arg::Struct(_) | Arg::Buffer | Arg::CStr) && writable(p.ir) && p.rust == ty
    };
    let mut out = Vec::new();
    let mut from = 0;
    for b in backs {
        let candidates = params.iter().filter(|p| can(p, b)).count();
        if candidates > backs.iter().filter(|x| *x == b).count() {
            return Err(format!(
                "output through a pointer: which `{b}` parameter the port gives back is ambiguous"
            ));
        }
        let k = (from..params.len())
            .find(|&k| params.get(k).is_some_and(|p| can(p, b)))
            .ok_or_else(|| {
                format!(
                    "output through a pointer: Rust returns `{b}`, which no parameter gives back"
                )
            })?;
        out.push(k);
        from = k + 1;
    }
    Ok(out)
}

/// The statement for one pair, or why there is none. Its proof is
/// `TACTIC`, which the runner replaces.
///
/// `statics` is the definition that builds the static objects (the
/// selection's `Statics.init`), when the C side reads objects with static
/// storage: the memory must then hold them as it leaves them.
/// `adjacency` says that the C side takes `[Adjacency]`: the theorem then
/// takes one too, so it holds for every answer the layout may give.
/// `structs` relates the C structs the C side takes pointers to and the
/// Rust structs the Rust side takes.
pub(crate) fn statement(
    thm: &str,
    c: &Def,
    proto: &Proto,
    rust: &Def,
    statics: Option<&str>,
    adjacency: bool,
    structs: &StructArgs,
) -> Result<Statement, String> {
    let sig = signature(c, proto, rust, structs)?;
    let params = &sig.params;
    let mut binders = sig
        .host
        .as_deref()
        .map(|h| format!("{} ", world_binders(h)))
        .unwrap_or_default();
    binders.push_str(if adjacency {
        "[Achates.Adjacency] (m : Achates.Mem)"
    } else {
        "(m : Achates.Mem)"
    });
    let mut c_args = String::new();
    let mut r_args = String::from(if sig.host.is_some() { " inst h" } else { "" });
    let mut pre = Vec::new();
    let mut kinds = Vec::new();
    if let Some(init) = statics {
        let _ = write!(binders, " (h_statics : Equiv.StaticsReady {init} m)");
        pre.push(format!(
            "the memory holds the static objects as `{init}` leaves them"
        ));
    }
    for p in params {
        let (binder, r_arg, kind, why) = param_text(p);
        let _ = write!(c_args, " {}", p.name);
        let _ = write!(binders, " {binder}");
        let _ = write!(r_args, " {r_arg}");
        pre.extend(why);
        kinds.push(kind);
    }
    for (binder, why) in lengths(params)?
        .into_iter()
        .chain(apartness(params, &sig.back)?)
    {
        let _ = write!(binders, " {binder}");
        pre.push(why);
    }
    let (rel, res_kind) = result_text(&sig);
    kinds.sort_unstable();
    kinds.dedup();
    let arg_kinds = if kinds.is_empty() {
        "no".to_owned()
    } else {
        kinds.join(" and ")
    };
    let world = if sig.host.is_some() {
        " and the outside world"
    } else {
        ""
    };
    let shape = format!("{arg_kinds} arguments{world}, {res_kind}");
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
            && !matches!(sig.result, Res::Bstr),
        relations: params
            .iter()
            .flat_map(|p| match p.arg {
                Arg::Struct(s) => {
                    let mut names = vec![s.rel.clone(), s.apart.clone()];
                    names.extend(
                        p.backend
                            .iter()
                            .flat_map(|b| [b.pred.clone(), b.rel.clone()]),
                    );
                    names
                }
                _ => vec![],
            })
            .collect(),
        passed: params
            .iter()
            .map(|p| {
                let how = match p.arg {
                    Arg::Scalar(_) => Passed::Scalar,
                    Arg::Bstr => Passed::Bstr,
                    Arg::CStr => Passed::CStr,
                    Arg::Buffer => Passed::Buffer,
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
                "({n} : Achates.Agg) (s_{n} : {}) (h_{n} : Equiv.IsBstr m {n} s_{n})",
                rust_bytes(p.rust)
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
        Arg::Buffer => (
            format!(
                "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.Region m {n} s_{n}.val)"
            ),
            format!("s_{n}"),
            "buffer",
            Some(format!(
                "`{n}` (`{ir}`) points to live memory holding the bytes of `s_{n}`, each of them written"
            )),
        ),
        Arg::Struct(s) => {
            let mut binder = format!(
                "({n} : Achates.Ptr) (v_{n} : {}) (h_{n} : {} m {n} v_{n})",
                s.rust, s.rel
            );
            let mut why = format!(
                "`{n}` (`{ir}`) points to a struct whose members hold the fields of `v_{n}`, as `{}` relates them",
                s.rel
            );
            if let Some(b) = p.backend {
                let _ = write!(binder, " (h_{n}_backend : {} m {n} v_{n})", b.pred);
                let _ = write!(
                    why,
                    ", and it runs on this function's backend: its state is related to the port's as `{}` says",
                    b.pred
                );
            }
            (binder, format!("v_{n}"), "struct pointer", Some(why))
        }
    }
}

/// The Lean type of the bytes a `bstr` argument is a view of.
fn rust_bytes(rust: &str) -> &'static str {
    if rust.starts_with("alloc.vec.Vec") {
        "(Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)"
    } else {
        "(Aeneas.Std.Slice Aeneas.Std.U8)"
    }
}

/// The number of bytes at a pointer parameter's address that its Rust
/// value stands for, as Lean text: none for a struct, whose bytes its
/// predicates name.
fn bytes_of(p: &Param<'_>) -> Option<String> {
    match p.arg {
        Arg::Buffer => Some(format!("s_{}.length", p.name)),
        Arg::CStr => Some(format!("(s_{}.length + 1)", p.name)),
        _ => None,
    }
}

/// For each buffer, that the integer parameter after it is at most the
/// length of its slice: the C side may use that many bytes there. A
/// signed one must also be at least 0: the C side converts it to `size_t`
/// where it counts bytes, so a negative one counts more than any slice
/// holds (`bs_fill_buffer` then copies all it has, past the slice).
/// A buffer with no integer after it has no template.
fn lengths(params: &[Param<'_>]) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for (k, p) in params.iter().enumerate() {
        if p.arg != Arg::Buffer {
            continue;
        }
        let n = p.name;
        let len = params
            .get(k + 1)
            .filter(|l| matches!(l.arg, Arg::Scalar(Conv::Fn(_))))
            .ok_or_else(|| {
                format!(
                    "buffer `{n}` (`{}`) without a length parameter after it",
                    p.ir
                )
            })?;
        let l = len.name;
        let (value, bound) = if len.lean.starts_with('I') {
            (
                format!(
                    "0 ≤ Achates.SInt.toInt {l} ∧ Achates.SInt.toInt {l} ≤ (s_{n}.length : Int)"
                ),
                "at least 0 and at most",
            )
        } else {
            (format!("Achates.UInt.toNat {l} ≤ s_{n}.length"), "at most")
        };
        out.push((
            format!("(h_{n}_room : {value})"),
            format!(
                "`{l}` is {bound} the length of `s_{n}`: the C side may use that many bytes at `{n}`"
            ),
        ));
    }
    Ok(out)
}

/// For each parameter given back and each other pointer parameter, that
/// their bytes are apart, as Rust's borrow rules make a `&mut` and any
/// other borrow; or why no predicate says so yet.
fn apartness(params: &[Param<'_>], back: &[usize]) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for &g in back {
        let Some(gp) = params.get(g) else { continue };
        for (k, o) in params.iter().enumerate() {
            if k == g || matches!(o.arg, Arg::Scalar(_)) || (back.contains(&k) && k < g) {
                continue;
            }
            let (a, b) = (gp.name, o.name);
            let fact = match (gp.arg, o.arg, bytes_of(gp), bytes_of(o)) {
                (Arg::Struct(s), _, _, Some(len)) => format!("{} m {a} v_{a} {b} {len}", s.apart),
                (_, Arg::Struct(s), Some(len), _) => format!("{} m {b} v_{b} {a} {len}", s.apart),
                (_, _, Some(la), Some(lb)) => format!("Equiv.ApartAt {a} {la} {b} {lb}"),
                _ => {
                    return Err(format!(
                        "no apartness yet for `{a}` (`{}`), given back, and `{b}` (`{}`)",
                        gp.ir, o.ir
                    ));
                }
            };
            out.push((
                format!("(h_{a}_{b} : {fact})"),
                format!(
                    "the bytes of `{a}` and of `{b}` are apart, as Rust's borrow rules make them"
                ),
            ));
        }
    }
    Ok(out)
}

/// The projection of the part `i` of `n` parts of a right-nested tuple
/// `y`.
fn proj(i: usize, n: usize) -> String {
    let mut s = String::from("y");
    for _ in 0..i {
        s.push_str(".2");
    }
    if i + 1 < n {
        s.push_str(".1");
    }
    s
}

/// The relation of the results and the memory after, and the result's
/// kind for the shape. Each parameter given back is a region the C side
/// may write, and nothing else; afterwards it relates to the value given
/// back.
fn result_text(sig: &Signature<'_>) -> (String, String) {
    let offset = usize::from(sig.leading_result);
    // The parts of the Rust tuple, the world's among them; `at` is where
    // a part of the C side's result is, past the world's.
    let n = offset + sig.back.len() + usize::from(sig.world.is_some());
    let at = |i: usize| i + usize::from(sig.world.is_some_and(|w| w <= i));
    let y = proj(at(0), n);
    let (rel, kind) = match sig.result {
        Res::Scalar(conv) => (Some(format!("{y} = {}", apply(conv, "r"))), "scalar"),
        Res::Truth => (Some(format!("r = Equiv.ofBool {y}")), "truth value"),
        Res::Bstr => (Some(format!("Equiv.IsBstr m' r {y}")), "bstr view"),
        Res::Unit => (None, "no"),
    };
    let mut regions = Vec::new();
    let mut after = Vec::new();
    let mut backs = Vec::new();
    for (j, &k) in sig.back.iter().enumerate() {
        let Some(p) = sig.params.get(k) else { continue };
        let (name, yk) = (p.name, proj(at(offset + j), n));
        match p.arg {
            Arg::Struct(s) => {
                regions.push(format!("({name}, {})", s.size));
                after.push(format!("{} m' {name} {yk}", s.rel));
                backs.push("struct");
            }
            Arg::Buffer => {
                regions.push(format!("({name}, s_{name}.length)"));
                after.push(format!("Equiv.Region m' {name} {yk}.val"));
                backs.push("buffer");
            }
            _ => {
                regions.push(format!("({name}, s_{name}.length + 1)"));
                after.push(format!("Equiv.IsCStr m' {name} {yk}"));
                backs.push("C string");
            }
        }
    }
    let frame = if regions.is_empty() {
        "Equiv.Unchanged m m'".to_owned()
    } else {
        format!("Equiv.UnchangedIn m m' [{}]", regions.join(", "))
    };
    let parts: Vec<String> = std::iter::once(frame).chain(rel).chain(after).collect();
    let mut kind = format!("{kind} result");
    backs.dedup();
    for b in backs {
        let _ = write!(kind, ", {b} given back");
    }
    (parts.join(" ∧ "), kind)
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
        let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
        assert!(s.text.contains("theorem t (m : Achates.Mem)"));
        let s = statement("t", &c, &p, &r, None, true, &StructArgs::new()).unwrap();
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
                    apart: "Equiv.KGen.Apart_s".to_owned(),
                    backends: BTreeMap::from([(
                        "bk".to_owned(),
                        BackendArg {
                            pred: "Equiv.KGen.Backend_bk".to_owned(),
                            rel: "Equiv.KGen.Rel_priv_bk".to_owned(),
                            field: "priv_".to_owned(),
                            matchers: vec!["bk.priv_fd".to_owned()],
                        },
                    )]),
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
        let st = statement("t", &c, &proto, &read, None, false, &structs()).unwrap();
        assert!(st.text.contains(
            "(p : Achates.Ptr) (v_p : k.m.S) (h_p : Equiv.KGen.Rel_s m p v_p) (x : Achates.I64)"
        ));
        assert!(st.text.contains("Equiv.Unchanged m m' ∧ y = (Equiv.i32 r)"));
        assert!(st.text.contains("(R.f v_p (Equiv.i64 x))"));
        assert_eq!(
            st.shape,
            "scalar and struct pointer arguments, scalar result"
        );
        assert_eq!(st.relations, ["Equiv.KGen.Rel_s", "Equiv.KGen.Apart_s"]);
        assert_eq!(st.passed[0].1, Passed::Struct);
        let back = def(
            "R.f",
            &[("p", "m.S"), ("x", "Std.I64")],
            "Result (Std.I32 × m.S)",
        );
        let st = statement("t", &c, &proto, &back, None, false, &structs()).unwrap();
        assert!(
            st.text.contains(
                "Equiv.UnchangedIn m m' [(p, 24)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.KGen.Rel_s m' p y.2"
            ),
            "{}",
            st.text
        );
        assert_eq!(
            st.shape,
            "scalar and struct pointer arguments, scalar result, struct given back"
        );
        // A function of the backend's module that matches on the field
        // holding the backend's state: the struct runs on that backend.
        let mut on = def(
            "R.bk.f",
            &[("s", "m.S"), ("x", "Std.I64")],
            "Result Std.I32",
        );
        on.body = "match s.priv_ with\n  | m.Priv.Bk w => ok 0#i32\n  | _ => fail panic".to_owned();
        let st = statement("t", &c, &proto, &on, None, false, &structs()).unwrap();
        assert!(
            st.text.contains(
                "(h_p : Equiv.KGen.Rel_s m p v_p) (h_p_backend : Equiv.KGen.Backend_bk m p v_p)"
            ),
            "{}",
            st.text
        );
        assert_eq!(
            st.relations,
            [
                "Equiv.KGen.Rel_s",
                "Equiv.KGen.Apart_s",
                "Equiv.KGen.Backend_bk",
                "Equiv.KGen.Rel_priv_bk"
            ]
        );
        // Another module's function, or one that never matches on it.
        let other = Def {
            name: "R.other.f".to_owned(),
            ..on
        };
        let st = statement("t", &c, &proto, &other, None, false, &structs()).unwrap();
        assert!(!st.text.contains("backend"), "{}", st.text);
        let plain = def(
            "R.bk.f",
            &[("s", "m.S"), ("x", "Std.I64")],
            "Result Std.I32",
        );
        let st = statement("t", &c, &proto, &plain, None, false, &structs()).unwrap();
        assert!(!st.text.contains("backend"), "{}", st.text);
        // A struct with no relation, and a pair whose second part is not
        // the struct.
        let other = def("R.f", &[("p", "m.T"), ("x", "Std.I64")], "Result Std.I32");
        let tproto = Proto {
            params: vec!["ptr<const struct t>".into(), "long:i64".into()],
            ret: "int:i32".into(),
        };
        let e = statement("t", &c, &tproto, &other, None, false, &structs()).unwrap_err();
        assert_eq!(
            e,
            "argument `ptr<const struct t>` ↔ `m.T`: no fields of `m.T` in the Aeneas output"
        );
        let pair = def(
            "R.f",
            &[("p", "m.S"), ("x", "Std.I64")],
            "Result (Std.I32 × Std.I64)",
        );
        let e = statement("t", &c, &proto, &pair, None, false, &structs()).unwrap_err();
        assert!(e.starts_with("output through a pointer"));
        assert_eq!(pair_type("(A × B) × C"), Some(("(A × B)", "C")));
    }

    #[test]
    fn a_function_of_the_outside_world_holds_for_every_world() {
        let c = def(
            "C.seek",
            &[("fuel", "Nat"), ("p", "Ptr"), ("x", "I64")],
            "M I32",
        );
        let proto = Proto {
            params: vec!["ptr<struct s>".into(), "long:i64".into()],
            ret: "int:i32".into(),
        };
        let world = [("hostHostInst", "host.Host H"), ("h", "H")];
        let mut r = def(
            "k.bk.seek",
            &[world[0], world[1], ("s", "m.S"), ("x", "Std.I64")],
            "Result (Std.I32 × H × m.S)",
        );
        r.body = "let i ← bk.priv_fd s\n  let (i1, h1) ← hostHostInst.lseek_set h i x\n  \
                  ok (i1, h1, s)"
            .to_owned();
        assert!(takes_world(&r));
        let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
        for part in [
            "theorem t (H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem)",
            // The backend, through the module's function that matches on
            // the field that holds its state.
            "(h_p_backend : Equiv.KGen.Backend_bk m p v_p)",
            "Equiv.UnchangedIn m m' [(p, 24)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.KGen.Rel_s m' p y.2.2",
            "(k.bk.seek inst h v_p (Equiv.i64 x))",
        ] {
            assert!(st.text.contains(part), "missing `{part}` in:\n{}", st.text);
        }
        assert_eq!(
            st.shape,
            "scalar and struct pointer arguments and the outside world, scalar result, struct \
             given back"
        );
        assert_eq!(world_methods([&r]), BTreeSet::from(["lseek_set".to_owned()]));
        // A C `void` function: the world and the struct given back.
        let cv = def("C.close", &[("fuel", "Nat"), ("p", "Ptr")], "M Unit");
        let vproto = Proto {
            params: vec!["ptr<struct s>".into()],
            ret: "void".into(),
        };
        let rv = def(
            "k.bk.close",
            &[world[0], world[1], ("s", "m.S")],
            "Result (H × m.S)",
        );
        let st = statement("t", &cv, &vproto, &rv, None, false, &structs()).unwrap();
        assert!(
            st.text
                .contains("Equiv.UnchangedIn m m' [(p, 24)] ∧ Equiv.KGen.Rel_s m' p y.2"),
            "{}",
            st.text
        );
        assert!(!st.text.contains("backend"), "{}", st.text);
        assert_eq!(
            st.shape,
            "struct pointer arguments and the outside world, no result, struct given back"
        );
        // Only the world, given back.
        let cw = def("C.log", &[("fuel", "Nat")], "M Unit");
        let wproto = Proto {
            params: vec![],
            ret: "void".into(),
        };
        let rw = def("k.m.log", &world, "Result H");
        let st = statement("t", &cw, &wproto, &rw, None, false, &structs()).unwrap();
        assert!(st.text.contains("Equiv.Equal (fun r m' y => Equiv.Unchanged m m')"));
        assert_eq!(st.shape, "no arguments and the outside world, no result");
    }

    #[test]
    fn the_world_of_a_callee_is_its_callers() {
        assert_eq!(
            shared_world("(H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem)"),
            "(h : H) (m : Achates.Mem)"
        );
        assert_eq!(shared_world("(m : Achates.Mem)"), "(m : Achates.Mem)");
        // Methods of the instance each definition takes, and no other.
        let mut d = def(
            "k.m.f",
            &[("hostHostInst", "host.Host H"), ("h", "H")],
            "Result H",
        );
        d.body = "let a ← hostHostInst.read h\n  let b ← x.hostHostInst.write h\n  \
                  myhostHostInst.close h"
            .to_owned();
        let mut plain = def("k.m.g", &[("hostHostInst", "m.T")], "Result Std.I32");
        plain.body = "hostHostInst.fstat".to_owned();
        assert!(!takes_world(&plain));
        assert_eq!(
            world_methods([&d, &plain]),
            BTreeSet::from(["read".to_owned()])
        );
        assert!(calls_with("bk.priv_fd s\n", "bk.priv_fd", "s"));
        assert!(!calls_with("bk.priv_fd s1", "bk.priv_fd", "s"));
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
        let e = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
        assert!(e.starts_with("output through a pointer"));
    }

    #[test]
    fn a_buffer_written_next_to_a_struct_read() {
        let c = def(
            "C.copy",
            &[
                ("fuel", "Nat"),
                ("s", "Ptr"),
                ("dst", "Ptr"),
                ("len", "I32"),
                ("pos", "I32"),
            ],
            "M I32",
        );
        let proto = Proto {
            params: vec![
                "ptr<struct s>".into(),
                "ptr<void>".into(),
                "int:i32".into(),
                "int:i32".into(),
            ],
            ret: "int:i32".into(),
        };
        let r = def(
            "R.copy",
            &[
                ("s", "m.S"),
                ("dst", "Slice Std.U8"),
                ("len", "Std.I32"),
                ("pos", "Std.I32"),
            ],
            "Result (Std.I32 × (Slice Std.U8))",
        );
        let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
        for part in [
            "(dst : Achates.Ptr) (s_dst : Aeneas.Std.Slice Aeneas.Std.U8) (h_dst : Equiv.Region m dst s_dst.val)",
            "(h_dst_room : 0 ≤ Achates.SInt.toInt len ∧ Achates.SInt.toInt len ≤ (s_dst.length : Int))",
            "(h_dst_s : Equiv.KGen.Apart_s m s v_s dst s_dst.length)",
            "Equiv.UnchangedIn m m' [(dst, s_dst.length)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.Region m' dst y.2.val",
            "(R.copy v_s s_dst (Equiv.i32 len) (Equiv.i32 pos))",
        ] {
            assert!(
                st.text.contains(part),
                "missing `{part}` in:
{}",
                st.text
            );
        }
        assert_eq!(
            st.shape,
            "buffer and scalar and struct pointer arguments, scalar result, buffer given back"
        );
        // The same buffer with no length after it.
        let short = Proto {
            params: vec!["ptr<struct s>".into(), "ptr<void>".into()],
            ret: "int:i32".into(),
        };
        let c2 = def(
            "C.copy",
            &[("fuel", "Nat"), ("s", "Ptr"), ("dst", "Ptr")],
            "M I32",
        );
        let r2 = def(
            "R.copy",
            &[("s", "m.S"), ("dst", "Slice Std.U8")],
            "Result (Std.I32 × (Slice Std.U8))",
        );
        let e = statement("t", &c2, &short, &r2, None, false, &structs()).unwrap_err();
        assert!(e.contains("without a length parameter"), "{e}");
    }

    #[test]
    fn a_struct_and_a_buffer_both_given_back() {
        let c = def(
            "C.fill",
            &[
                ("fuel", "Nat"),
                ("s", "Ptr"),
                ("buf", "Ptr"),
                ("max", "I32"),
            ],
            "M I32",
        );
        let proto = Proto {
            params: vec!["ptr<struct s>".into(), "ptr<void>".into(), "int:i32".into()],
            ret: "int:i32".into(),
        };
        let r = def(
            "R.fill",
            &[("s", "m.S"), ("buf", "Slice Std.U8"), ("max", "Std.I32")],
            "Result (Std.I32 × m.S × (Slice Std.U8))",
        );
        let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
        assert!(
            st.text.contains(
                "Equiv.UnchangedIn m m' [(s, 24), (buf, s_buf.length)] ∧ y.1 = (Equiv.i32 r) ∧ \
             Equiv.KGen.Rel_s m' s y.2.1 ∧ Equiv.Region m' buf y.2.2.val"
            ),
            "{}",
            st.text
        );
        assert!(
            st.text
                .contains("(h_s_buf : Equiv.KGen.Apart_s m s v_s buf s_buf.length)")
        );
    }

    #[test]
    fn a_c_string_changed_in_place_for_a_void_result() {
        let c = def("C.unescape", &[("fuel", "Nat"), ("url", "Ptr")], "M Unit");
        let proto = Proto {
            params: vec!["ptr<char:i8>".into()],
            ret: "void".into(),
        };
        let r = def(
            "R.unescape",
            &[("url", "Slice Std.U8")],
            "Result (Slice Std.U8)",
        );
        let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
        assert!(
            st.text.contains(
                "Equiv.UnchangedIn m m' [(url, s_url.length + 1)] ∧ Equiv.IsCStr m' url y"
            ),
            "{}",
            st.text
        );
        assert_eq!(
            st.shape,
            "C string arguments, no result, C string given back"
        );
        // A `const` string cannot be the one given back.
        let read = Proto {
            params: vec!["ptr<const char:i8>".into()],
            ret: "void".into(),
        };
        let e = statement("t", &c, &read, &r, None, false, &StructArgs::new()).unwrap_err();
        assert!(e.starts_with("output through a pointer"), "{e}");
    }

    #[test]
    fn a_bstr_argument_the_port_takes_as_a_vector() {
        let c = def("C.f", &[("fuel", "Nat"), ("data", "Agg")], "M I32");
        let proto = Proto {
            params: vec!["struct bstr".into()],
            ret: "int:i32".into(),
        };
        let r = def("R.f", &[("data", "alloc.vec.Vec Std.U8")], "Result Std.I32");
        let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
        assert!(st.text.contains(
            "(data : Achates.Agg) (s_data : (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (h_data : Equiv.IsBstr m data s_data)"
        ), "{}", st.text);
    }

    #[test]
    fn the_parts_of_a_product() {
        assert_eq!(components("A × B × (C)"), ["A", "B", "C"]);
        assert_eq!(components("A × (B × C)"), ["A", "B × C"]);
        assert_eq!(proj(0, 1), "y");
        assert_eq!(proj(1, 3), "y.2.1");
        assert_eq!(proj(2, 3), "y.2.2");
    }
}
