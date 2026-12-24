//! The template for a function that makes room in a talloc buffer and
//! writes nothing else: `resize_append(void *talloc_ctx, bstr *s, size_t
//! append_min)`, against the port's `resize_append(append_min: usize)`. The
//! port's vector makes its own room, so the port takes no buffer; its
//! function takes the count alone and tests it.
//!
//! The theorem says what the C side leaves in the buffer the port does not
//! take: the `struct bstr` holds the bytes it held (`Equiv.TaBstr`), and
//! its buffer, the one before or a block the call made, has room for the
//! count after them (`Equiv.TaSpace`, `Equiv/TaSpace.lean`) and keeps the
//! bound of `Equiv/TaBuf.lean` on its size (`Equiv.TaFits`).
//! `docs/research/tabuf-check/room_check.c` checks that against mpv's own
//! code.
//!
//! A `size_t` against a `usize` is the same number on both sides: the
//! theorem holds for every pair of them, whatever the width Aeneas gives
//! `usize`, and that every `size_t` has such a `usize` is a fact about the
//! target, which has 64 bits for both (`docs/research/usize-check`).

use super::{Arg, Param};
use crate::equiv::lean::Def;

/// The module of `Equiv.TaSpace` and of the closer of such a call, and its
/// file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TaSpace", "Equiv/TaSpace.lean");

/// The predicate a statement of this kind names.
pub(crate) const SPACE: &str = "Equiv.TaSpace ";

/// Whether the C function `c` makes room in the talloc buffer of the
/// `struct bstr` its parameter `n` points to and stores nothing else: it
/// asks talloc for the size of the buffer (`Talloc.ta_get_size` of the
/// `start` member), and each store it makes is of that member.
pub(super) fn makes_room(c: &Def, n: &str) -> bool {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let start = format!(" : Ptr ← Mem.load Ptr {n}_v");
    let asks = lines.iter().any(|l| {
        l.strip_prefix("let ")
            .and_then(|l| l.strip_suffix(&start))
            .is_some_and(|t| {
                lines
                    .iter()
                    .any(|l| l.ends_with(&format!("← Talloc.ta_get_size {t}")))
            })
    });
    let stores = || lines.iter().filter(|l| l.starts_with("Mem.store"));
    asks && stores().count() > 0 && stores().all(|l| l.starts_with(&format!("Mem.store {n}_v ")))
}

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it is a `size_t` the port takes as a `usize`.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (c_lean == "U64" && ir == "unsigned long:u64" && rust == "Std.Usize").then_some(Arg::Size)
}

/// Fails where a function makes room in a buffer (`Arg::TaRoom`) and the
/// statement has no words for it: it takes one buffer, its talloc parent
/// and the count the room is for.
pub(super) fn check(params: &[Param<'_>]) -> Result<(), String> {
    let of = |what: fn(&Arg<'_>) -> bool| params.iter().filter(|p| what(&p.arg)).count();
    let buffers = of(|a| *a == Arg::TaRoom);
    let others = of(|a| !matches!(a, Arg::TaRoom | Arg::Size | Arg::Parent));
    if buffers == 0 || (buffers == 1 && others == 0 && of(|a| *a == Arg::Size) == 1) {
        return Ok(());
    }
    Err(
        "a talloc buffer the port does not take: the template takes one buffer, its parent and \
         the count its room is for"
            .to_owned(),
    )
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    if p.arg == Arg::Size {
        return (
            format!(
                "({n} : Achates.U64) (n_{n} : Aeneas.Std.Usize) (h_{n} : n_{n}.bv.toNat = {n}.bv.toNat)"
            ),
            format!("n_{n}"),
            "size",
            Some(format!(
                "the port's `usize` `n_{n}` is the same number as the `size_t` `{n}`: both have 64 bits on the \
                 target, so every `size_t` is one"
            )),
        );
    }
    (
        format!(
            "({n} : Achates.Ptr) (q_{n} : Achates.Ptr) (b_{n} : List Aeneas.Std.U8) \
             (h_{n} : Equiv.TaBstr m {n} q_{n} b_{n})"
        ),
        String::new(),
        "talloc buffer the port does not take",
        Some(format!(
            "`{n}` (`{ir}`) points to a `struct bstr` the C side may read and write, in another block than its \
             `start` `q_{n}`, which is NULL with no bytes or the start of a live talloc allocation the C side \
             may write, holding the bytes `b_{n}` first; its `len` is their number"
        )),
    )
}

/// The hypotheses that bound such a parameter where the function
/// allocates: the C model refuses an allocation of 64 MiB or more, and the
/// buffer grows to at most twice its size and the count.
pub(super) fn small(p: &Param<'_>) -> (String, String) {
    let n = p.name;
    if p.arg == Arg::Size {
        return (
            format!("(h_{n}_small : {n}.bv.toNat ≤ Equiv.allocBound)"),
            format!("`{n}` is at most 1 MiB: the C model refuses to allocate 64 MiB or more"),
        );
    }
    (
        format!(
            "(h_{n}_fits : Equiv.TaFits m q_{n} b_{n}.length) (h_{n}_short : Equiv.TaRoom b_{n})"
        ),
        format!(
            "the allocation at `q_{n}` holds at most 1 MiB or twice the number of the bytes `b_{n}` and one \
             byte, whichever is more, and there are fewer than 2 MiB of them: the C model refuses to allocate \
             64 MiB or more"
        ),
    )
}

/// What the `struct bstr` at the buffer `p` holds after the call: the
/// bytes it held, in a buffer that has room for the count `need` after
/// them, fits that number, and is the one before or a block the call made.
pub(super) fn back_text(p: &Param<'_>, need: &str) -> String {
    let n = p.name;
    let room = format!("(b_{n}.length + {need}.bv.toNat)");
    format!(
        "∃ q', Equiv.TaBstr m' {n} q' b_{n} ∧ Equiv.TaFits m' q' {room} ∧ {SPACE}m' q' {room} ∧ \
         Equiv.TaFresh m q_{n} q'"
    )
}

/// The buffer a function makes room in and the count the room is for.
pub(super) fn of<'p, 'a>(params: &'p [Param<'a>]) -> Option<(&'p Param<'a>, &'a str)> {
    let buffer = params.iter().find(|p| p.arg == Arg::TaRoom)?;
    let need = params.iter().find(|p| p.arg == Arg::Size)?;
    Some((buffer, need.name))
}

#[cfg(test)]
#[path = "taroom_tests.rs"]
mod tests;
