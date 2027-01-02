//! The arguments and the result of a function that formats `printf`-style
//! (`bstr.c`'s `bstr_xappend_vasprintf (talloc_ctx, s, fmt, va_list ap)`
//! and its variadic wrapper `bstr_xappend_asprintf (talloc_ctx, s, fmt,
//! ...)`), where the port takes the arguments as a slice of its
//! `cprintf::CArg` (`PrintfArg` in the translation of `misc/`) and returns
//! `Result<i32, PrintfError>` for C's `int`.
//!
//! A `va_list` argument points to the list's object, which holds the
//! arguments the callee has not read yet (`Equiv.Contract.VaHolds`); the
//! variadic arguments of a call are the C model's list of them. Each is
//! the port's argument at its place as `vsnprintf` reads it
//! (`Equiv.Contract.ArgsAre`). The result is the count of bytes, or -1
//! where the port returns an error (`Equiv.PrintfRes`,
//! `equiv/Equiv/Printf.lean`). The template that proves the theorems is
//! `sides/printf.rs`.

use super::{Arg, Param};

/// The C type of a `va_list` parameter.
const VA_LIST: &str = "ptr<struct __va_list_tag>";

/// The Lean type of a C function's variadic arguments, its last
/// parameter, which the prototype does not list.
pub(super) const VARIADIC: &str = "List VArg";

/// The C type the statement gives the variadic arguments.
pub(super) const VARIADIC_IR: &str = "...";

/// The name the statement gives the variadic arguments: the emitted
/// parameter's name (`«variadic args»`) holds a space.
pub(super) const VARIADIC_NAME: &str = "args";

/// The C side's parameters `params` but the fuel, each with its type in
/// the prototype's `proto`, then the variadic arguments, which the
/// prototype does not list: the emitted function's last parameter.
pub(super) fn c_params<'a>(
    params: &'a [(String, String)],
    proto: &'a [String],
) -> Vec<(&'a (String, String), &'a str)> {
    let own: Vec<&(String, String)> = params.iter().filter(|(n, _)| n != "fuel").collect();
    let mut out: Vec<(&(String, String), &str)> = own
        .iter()
        .copied()
        .zip(proto.iter().map(String::as_str))
        .collect();
    if let Some(&last) = own.last()
        && last.1 == VARIADIC
        && own.len() == proto.len() + 1
    {
        out.push((last, VARIADIC_IR));
    }
    out
}

/// The name the statement gives the C parameter `name` of kind `arg`.
pub(super) const fn param_name<'a>(arg: &Arg<'_>, name: &'a str) -> &'a str {
    if matches!(arg, Arg::VaArgs(_)) {
        VARIADIC_NAME
    } else {
        name
    }
}

/// The port's type of the arguments, as the translation of `misc/` names
/// it, and as that of `common/` does.
const ARGS: [&str; 2] = [
    "Slice cprintf.PrintfArg",
    "Slice rmpv_misc.cprintf.CommonCArg",
];

/// The port's result for C's `int`, in the two translations.
const RESULTS: [&str; 2] = [
    "core.result.Result Std.I32 cprintf.PrintfError",
    "core.result.Result Std.I32 rmpv_misc.cprintf.CommonPrintfError",
];

/// The root of the translation of `common/`, which has names of its own for
/// the types of `cprintf`.
const COMMON: &str = "rmpv_common";

/// The crate with the module `cprintf`, where the port's crate is `root`.
pub(crate) fn home(root: &str) -> String {
    let inner = if root == COMMON { ".rmpv_misc" } else { "" };
    format!("{root}{inner}")
}

/// `text` with the crate `home` for `{misc}`, and the types of `cprintf`,
/// which it names as the translation of `misc/` does, as `home` names them.
pub(crate) fn placed(text: &str, home: &str) -> String {
    let text = text.replace("{misc}", home);
    if home.split('.').next() != Some(COMMON) {
        return text;
    }
    text.replace("cprintf.PrintfArg", "cprintf.CommonCArg")
        .replace("cprintf.PrintfError", "cprintf.CommonPrintfError")
}

/// The constructors of the port's argument under the crate `root`, as
/// `Equiv.Contract.ArgCtors` takes them, `%p`'s left out (the libc
/// contract of `vsnprintf` takes the same, `links.rs`).
pub(crate) fn ctors(root: &str) -> String {
    let t = placed("{misc}.cprintf.PrintfArg", &home(root));
    format!("⟨{t}.Int, {t}.UInt, {t}.Long, {t}.ULong, {t}.Double, {t}.Str⟩")
}

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it is a `va_list` or the variadic arguments and the
/// port takes its slice of arguments; `root` is the port's crate.
pub(super) fn arg<'a>(c_lean: &str, ir: &str, rust: &str, root: &'a str) -> Option<Arg<'a>> {
    match (c_lean, ir) {
        _ if !ARGS.contains(&rust) => None,
        ("Ptr", VA_LIST) => Some(Arg::VaList(root)),
        (VARIADIC, VARIADIC_IR) => Some(Arg::VaArgs(root)),
        _ => None,
    }
}

/// Whether C's `int` result `c_lean` is the port's `Result<i32,
/// PrintfError>`, `rust`.
pub(super) fn counts(c_lean: &str, rust: &str) -> bool {
    c_lean == "I32" && RESULTS.contains(&rust)
}

/// The relation of such a result `r` and the port's `y`.
pub(super) fn relation(y: &str) -> String {
    format!("Equiv.PrintfRes r {y}")
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    let (Arg::VaList(root) | Arg::VaArgs(root)) = p.arg else {
        return (String::new(), String::new(), "", None);
    };
    let ty = placed("Aeneas.Std.Slice {misc}.cprintf.PrintfArg", &home(root));
    let are = format!("Equiv.Contract.ArgsAre {} m", ctors(root));
    let each = format!(
        "each the port's argument of `s_{n}` at its place as `vsnprintf` reads it: an `int` \
         or a `long` as an integer of its width and value, a `double` as its bits, a C string \
         as its bytes, NULL as none"
    );
    if matches!(p.arg, Arg::VaList(_)) {
        (
            format!(
                "({n} : Achates.Ptr) (va_{n} : List Achates.VArg) (s_{n} : {ty}) \
                 (h_{n} : Equiv.Contract.VaHolds m {n} va_{n}) (h_{n}_args : {are} va_{n} s_{n}.val)"
            ),
            format!("s_{n}"),
            "va_list",
            Some(format!(
                "`{n}` (`{ir}`) points to a `va_list` that is open and that no callee has read, of \
                 a call whose arguments are still there; the arguments it has not read yet are \
                 `va_{n}`, {each}"
            )),
        )
    } else {
        (
            format!("({n} : List Achates.VArg) (s_{n} : {ty}) (h_{n} : {are} {n} s_{n}.val)"),
            format!("s_{n}"),
            "variadic",
            Some(format!("the variadic arguments `{n}` are, {each}")),
        )
    }
}

/// For each `va_list` or variadic arguments, that the port's `vsnprintf`
/// formats them with the format before them or fails where glibc fails:
/// what it refuses (a conversion it does not model, an argument of
/// another kind than its conversion reads) the contract of `vsnprintf`
/// says nothing of. Fails where the arguments follow no format.
pub(super) fn modelled(params: &[Param<'_>]) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for (k, p) in params.iter().enumerate() {
        let (Arg::VaList(root) | Arg::VaArgs(root)) = p.arg else {
            continue;
        };
        let fmt = k
            .checked_sub(1)
            .and_then(|j| params.get(j))
            .filter(|f| f.arg == Arg::CStr)
            .ok_or_else(|| format!("the arguments `{}` (`{}`) follow no format", p.name, p.ir))?;
        let (n, f) = (p.name, fmt.name);
        let failed = placed("{misc}.cprintf.PrintfError.Failed", &home(root));
        let home = home(root);
        out.push((
            format!(
                "(h_{n}_modelled : ∀ e, {home}.cprintf.vsnprintf s_{f} s_{n} = .ok (.Err e) → \
                 ∃ c, e = {failed} c)"
            ),
            format!(
                "the port's `cprintf::vsnprintf` formats `s_{f}` with `s_{n}`, or fails where \
                 glibc fails (`Failed`): it refuses no conversion as one it does not model \
                 (`Unsupported`) and no argument as of another kind than its conversion reads \
                 (`BadArgument`)"
            ),
        ));
    }
    Ok(out)
}

/// The apartness of a talloc buffer given back, `g`, and the arguments
/// `o`: each C string among them is in another block than the `struct
/// bstr` and than its buffer (`Equiv.ArgsApart`), and for a `va_list`, so
/// is the list's object. None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    if g.arg != Arg::TaBstr {
        return None;
    }
    let (a, b) = (g.name, o.name);
    match o.arg {
        Arg::VaList(_) => Some(format!(
            "Equiv.TaApartPtr {a} q_{a} {b} ∧ Equiv.ArgsApart {a} q_{a} va_{b}"
        )),
        Arg::VaArgs(_) => Some(format!("Equiv.ArgsApart {a} q_{a} {b}")),
        _ => None,
    }
}

#[cfg(test)]
#[expect(
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn param<'a>(name: &'a str, ir: &'a str, rust: &'a str, arg: Arg<'a>) -> Param<'a> {
        Param {
            name,
            lean: "Ptr",
            ir,
            rust,
            arg,
            backend: None,
        }
    }

    #[test]
    fn a_va_list_or_the_variadic_arguments_is_the_ports_slice_of_arguments() {
        assert_eq!(
            arg("Ptr", VA_LIST, ARGS[0], "rmpv_misc"),
            Some(Arg::VaList("rmpv_misc"))
        );
        assert_eq!(
            arg(VARIADIC, VARIADIC_IR, ARGS[0], "rmpv_misc"),
            Some(Arg::VaArgs("rmpv_misc"))
        );
        // A `va_list` the port takes as something else, or another pointer.
        assert_eq!(arg("Ptr", VA_LIST, "Slice Std.U8", "rmpv_misc"), None);
        assert_eq!(arg("Ptr", "ptr<void>", ARGS[0], "rmpv_misc"), None);
        assert!(counts("I32", RESULTS[0]));
        assert!(!counts("I32", "Std.I32"));
    }

    #[test]
    fn the_translation_of_common_names_the_types_its_own_way() {
        let root = "rmpv_common";
        assert_eq!(
            arg(VARIADIC, VARIADIC_IR, ARGS[1], root),
            Some(Arg::VaArgs(root))
        );
        assert!(counts("I32", RESULTS[1]));
        let args = ctors(root);
        assert!(args.starts_with("⟨rmpv_common.rmpv_misc.cprintf.CommonCArg.Int, "));
        let failed = |root: &str| placed("{misc}.cprintf.PrintfError.Failed", &home(root));
        assert_eq!(
            failed(root),
            "rmpv_common.rmpv_misc.cprintf.CommonPrintfError.Failed"
        );
        assert_eq!(failed("rmpv_misc"), "rmpv_misc.cprintf.PrintfError.Failed");
    }

    #[test]
    fn the_arguments_follow_a_format_the_port_models() {
        let fmt = param("fmt", "ptr<const char:i8>", "Slice Std.U8", Arg::CStr);
        let ap = param("ap", VA_LIST, ARGS[0], Arg::VaList("rmpv_misc"));
        let (binders, r_arg, kind, why) = param_text(&ap);
        assert!(binders.contains("(h_ap : Equiv.Contract.VaHolds m ap va_ap)"));
        assert!(binders.contains(&format!(
            "(h_ap_args : Equiv.Contract.ArgsAre {} m va_ap s_ap.val)",
            ctors("rmpv_misc")
        )));
        assert_eq!((r_arg.as_str(), kind), ("s_ap", "va_list"));
        assert!(why.is_some_and(|w| w.contains("no callee has read")));
        let held = modelled(&[fmt, ap]).unwrap_or_default();
        let [(binder, _)] = held.as_slice() else {
            panic!("one hypothesis: {held:?}");
        };
        assert!(binder.starts_with(
            "(h_ap_modelled : ∀ e, rmpv_misc.cprintf.vsnprintf s_fmt s_ap = .ok (.Err e)"
        ));
        // Arguments with no format before them.
        let args = param(
            VARIADIC_NAME,
            VARIADIC_IR,
            ARGS[0],
            Arg::VaArgs("rmpv_misc"),
        );
        assert!(modelled(&[args]).is_err());
    }

    #[test]
    fn the_arguments_are_apart_from_the_buffer() {
        let s = param("s", "ptr<struct bstr>", "alloc.vec.Vec Std.U8", Arg::TaBstr);
        let ap = param("ap", VA_LIST, ARGS[0], Arg::VaList("rmpv_misc"));
        let args = param(
            VARIADIC_NAME,
            VARIADIC_IR,
            ARGS[0],
            Arg::VaArgs("rmpv_misc"),
        );
        assert_eq!(
            apart(&s, &ap).as_deref(),
            Some("Equiv.TaApartPtr s q_s ap ∧ Equiv.ArgsApart s q_s va_ap")
        );
        assert_eq!(
            apart(&s, &args).as_deref(),
            Some("Equiv.ArgsApart s q_s args")
        );
        assert_eq!(apart(&ap, &s), None);
    }
}
