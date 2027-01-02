//! The template for a function that formats `printf`-style into a talloc
//! `struct bstr`: `bstr.c`'s `bstr_xappend_vasprintf (talloc_ctx, s, fmt,
//! va_list ap)`, which formats into the buffer's spare room through a copy
//! of `ap` and, where the text did not fit, grows the buffer
//! (`resize_append`) and formats again, and its variadic wrapper
//! `bstr_xappend_asprintf (talloc_ctx, s, fmt, ...)`, which starts a
//! `va_list` and hands it to the first. The port formats once
//! (`cprintf::vsnprintf`) and appends.
//!
//! The proof is `Equiv.Printf.vasprintf_equal` or `asprintf_equal`
//! (`equiv/Equiv/Printf.lean`): the emitted function is the template's C
//! body at every fuel, with the four string literals of `resize_append`'s
//! assertion as its parameters (`rfl`), and the port's function is its
//! Rust body (a case split of its `?`). `vsnprintf` is a libc contract,
//! with its clause on the `va_list`s (`links::LIBC`); the statement's
//! arguments and result are `shape::printf`'s.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Scripted, Sides};
use crate::equiv::lean::{Def, named_in_order};
use crate::equiv::links::{Linked, clause_name};
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::shape::printf::{ctors, home, placed};

/// The module of the template's theorems, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.Printf", "Equiv/Printf.lean");

/// The modules its proofs build on beyond those every theorem imports, in
/// the order they import each other.
pub(super) const LEMMAS: [(&str, &str); 2] = [
    ("Equiv.Framed", "Equiv/Framed.lean"),
    ("Equiv.FrameSteps", "Equiv/FrameSteps.lean"),
];

/// What the C function that takes a `va_list` does: copies it, formats
/// through the copy with `vsnprintf`, and grows the buffer with
/// `resize_append` where the text did not fit.
const VA_BODY: [&str; 4] = [
    "VaList.copy",
    "VaList.passing",
    "Ext.vsnprintf.call",
    ".resize_append fuel",
];

/// What the variadic wrapper does: starts a `va_list` and hands it on.
const VARIADIC_BODY: [&str; 3] = ["VaList.enter", "VaList.start", "VaList.passing"];

/// The libc contract the template takes, and the suffix of its clause on
/// the `va_list`s.
const CONTRACT: (&str, &str) = ("Equiv.Contract.vsnprintf", "va");

impl Sides {
    /// The script of the template, or why it does not fit: it imports the
    /// template's module.
    pub(super) fn printf_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, Passed)],
        linked: &Linked,
        reach: &mut Reach,
    ) -> Result<Scripted, String> {
        if !reach.axioms.is_empty() {
            return Err("the port's side reaches an axiom".to_owned());
        }
        let script = script(c_def, rust, passed, linked, (&self.c_defs, &self.r_defs))?;
        let mut s = Scripted::of(script, &[]);
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Ok(s)
    }
}

/// Whether the statement passes printf arguments: a `va_list` or the
/// variadic arguments.
pub(super) fn takes(passed: &[(String, Passed)]) -> bool {
    passed
        .iter()
        .any(|(_, k)| matches!(k, Passed::VaList | Passed::VaArgs))
}

/// The C function `d` formats through a `va_list` it copies and grows the
/// buffer by `resize_append`.
fn formats(d: &Def) -> bool {
    VA_BODY.iter().all(|w| d.body.contains(w))
}

/// The definition among those `d`'s body names, in order, for which `pick`
/// holds.
fn named<'a>(
    defs: &'a BTreeMap<String, Def>,
    d: &Def,
    pick: impl Fn(&Def) -> bool,
) -> Option<&'a Def> {
    named_in_order(defs, &d.name, &d.body)
        .iter()
        .filter_map(|n| defs.get(n))
        .find(|x| pick(x))
}

/// The C function that formats through a copy of its `va_list`: `c`, or
/// the one the wrapper `c` hands its list to (`variadic`); and the four
/// string literals its `resize_append` reads, in order.
fn c_side<'a>(
    c: &'a Def,
    variadic: bool,
    c_defs: &'a BTreeMap<String, Def>,
) -> Result<(&'a Def, [String; 4]), String> {
    let va = if variadic {
        if !VARIADIC_BODY.iter().all(|w| c.body.contains(w)) {
            return Err("the C function does not start a `va_list` and hand it on".to_owned());
        }
        named(c_defs, c, formats).ok_or_else(|| {
            "the C function hands its `va_list` to no function that formats through a copy \
             of it"
                .to_owned()
        })?
    } else {
        c
    };
    if !formats(va) {
        return Err(
            "the C function does not format through a copy of its `va_list` and grow \
                    the buffer by `resize_append`"
                .to_owned(),
        );
    }
    let resize = named(c_defs, va, |d| d.name.ends_with(".resize_append"))
        .ok_or_else(|| "no `resize_append` among the C function's callees".to_owned())?;
    let strings: Vec<String> = named_in_order(c_defs, &resize.name, &resize.body)
        .into_iter()
        .filter(|n| n.contains(".Statics."))
        .collect();
    let statics: [String; 4] = strings.try_into().map_err(|_| {
        "`resize_append` does not read the four string literals of its assertion".to_owned()
    })?;
    Ok((va, statics))
}

/// The port's function that formats: `rust`, or the one the wrapper
/// `rust` calls (`variadic`); and the function it checks the length it
/// appends with.
fn rust_side<'a>(
    rust: &str,
    variadic: bool,
    r_defs: &'a BTreeMap<String, Def>,
) -> Result<(&'a Def, &'a Def), String> {
    let r = r_defs
        .get(rust)
        .ok_or_else(|| format!("no `{rust}` in the port's translation"))?;
    let r_va = if variadic {
        named(r_defs, r, |d| d.body.contains("cprintf.vsnprintf"))
            .ok_or_else(|| format!("`{rust}` calls no function that formats"))?
    } else {
        r
    };
    if !r_va.body.contains("cprintf.vsnprintf") {
        return Err(format!(
            "`{}` does not call the port's `vsnprintf`",
            r_va.name
        ));
    }
    let rr = named(r_defs, r_va, |d| {
        d.params.len() == 1
            && d.params.first().is_some_and(|(_, t)| t == "Std.Usize")
            && d.ret == "Result Unit"
    })
    .ok_or_else(|| {
        format!(
            "`{}` checks the length it appends by no function",
            r_va.name
        )
    })?;
    Ok((r_va, rr))
}

/// The hypotheses of `vsnprintf`'s contract and of its clause on the
/// `va_list`s among the binders of `linked`.
pub(super) fn contract(linked: &Linked) -> Result<(&str, String), String> {
    let (h, _) = linked
        .libc
        .iter()
        .find(|(_, d)| d == CONTRACT.0)
        .ok_or_else(|| "no contract gives `vsnprintf` the port's".to_owned())?;
    let h_va = clause_name(h, CONTRACT.1);
    if !linked
        .binders
        .iter()
        .any(|b| b.starts_with(&format!("({h_va} :")))
    {
        return Err(format!(
            "the contract of `vsnprintf` has no clause `{h_va}`"
        ));
    }
    Ok((h, h_va))
}

/// The script of `c` against `rust`, or why the template does not fit:
/// `defs` are the C and the Rust definitions.
fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    linked: &Linked,
    (c_defs, r_defs): (&BTreeMap<String, Def>, &BTreeMap<String, Def>),
) -> Result<String, String> {
    let (ctx, s, fmt, (args, how)) = match passed {
        [
            (ctx, Passed::Parent),
            (s, Passed::TaBstr),
            (fmt, Passed::CStr),
            (args, how @ (Passed::VaList | Passed::VaArgs)),
        ] => (ctx, s, fmt, (args, *how)),
        _ => {
            return Err(
                "the printf template takes a talloc parent, a `bstr` whose buffer \
                        grows, a format and its arguments"
                    .to_owned(),
            );
        }
    };
    let variadic = how == Passed::VaArgs;
    let (_, [a1, a2, a3, a4]) = c_side(c, variadic, c_defs)?;
    let (r_va, rr) = rust_side(rust, variadic, r_defs)?;
    let (h, h_va) = contract(linked)?;
    let root = rust.split('.').next().unwrap_or_default();
    let failed = placed("{misc}.cprintf.PrintfError.Failed", &home(root));
    let (thm, unfold, held) = if variadic {
        (
            "asprintf_equal",
            format!("{rust} {}", r_va.name),
            format!("h_{args}"),
        )
    } else {
        (
            "vasprintf_equal",
            rust.to_owned(),
            format!("h_{args} h_{args}_args"),
        )
    };
    let mut out = format!(
        "exact Equiv.Printf.{thm} {} {failed}\n  \
         (a1 := {a1}) (a2 := {a2}) (a3 := {a3}) (a4 := {a4}) (rr := {})\n  \
         (c := fun fuel => {} fuel) (p := {rust})\n  \
         {h} {h_va} (fun _ => rfl)\n  \
         (fun _ _ _ => by\n    \
         unfold {unfold} Equiv.Printf.vasprintfR\n    \
         congr 1; funext r; congr 1; funext cf; cases cf <;> rfl)\n  ",
        ctors(root),
        rr.name,
        c.name,
    );
    let _ = write!(
        out,
        "h_{ctx} h_{s} h_{fmt} {held} h_{s}_{fmt} h_{s}_{args} h_{s}_fits h_{s}_short \
         h_{s}_room h_{args}_modelled"
    );
    Ok(out)
}

#[cfg(test)]
#[path = "printf_tests.rs"]
mod tests;
