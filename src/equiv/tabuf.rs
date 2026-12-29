//! The template for a C parameter that points to a `struct bstr` whose
//! `start` is a talloc buffer the C side may grow, where the port takes a
//! `Vec<u8>` and gives it back: `s` of `bstr_xappend(talloc_ctx, s,
//! append)`. The relation (`Equiv.TaBstr`, `Equiv/TaBuf.lean`) relates the
//! bytes the `struct bstr` holds to the vector's and leaves out the size of
//! the allocation, the buffer's capacity, which the port has no
//! counterpart of. The memory after is `Equiv.TaGrown`: the C side may move
//! the buffer to a new talloc allocation and write the 16 bytes of the
//! `struct bstr`, and nothing else.
//!
//! A caller may call such a function again on what the last call gave
//! back: what the statement assumes of the buffer (`Equiv.TaFits`, the
//! allocation's size against the buffer's length) its result says again,
//! and the buffer after is the one before or a block the call made
//! (`Equiv.TaFresh`), as `Equiv.taGrown_trans` needs to chain two frames.

use super::{Arg, Param, intout, tastr};

/// The C type of such a parameter.
const IR: &str = "ptr<struct bstr>";

/// The Rust type of the vector it stands for.
const RUST: &str = "alloc.vec.Vec Std.U8";

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to a `bstr`, or to a C string (`tastr`),
/// the port takes as a vector.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    let bstr = (ir == IR && rust == RUST).then_some(Arg::TaBstr);
    bstr.or_else(|| tastr::arg(ir, rust, RUST))
        .filter(|_| c_lean == "Ptr")
}

/// The Rust type a parameter of this kind comes back as: the vector.
pub(super) fn back_type(p: &Param<'_>) -> Option<&'static str> {
    matches!(p.arg, Arg::TaBstr | Arg::TaStr).then_some(RUST)
}

/// Fails unless the parameters given back (`back`, their indices) are one
/// buffer and nothing else, when there is a buffer: the frame states what
/// one buffer's growth changes, and the statement would lose a buffer the
/// port does not give back.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let buffers: Vec<usize> = (0..params.len())
        .filter(|&k| params.get(k).and_then(back_type).is_some())
        .collect();
    match buffers.as_slice() {
        [] => Ok(()),
        [k] if back == [*k] => Ok(()),
        [k] if !back.contains(k) => Err(format!(
            "output through a pointer: the port does not give {} back",
            params
                .get(*k)
                .map_or_else(String::new, |p| format!("`{}` (`{}`)", p.name, p.ir))
        )),
        [_] => Err(
            "a talloc buffer and another output: no frame states both a buffer that grows \
             and another write"
                .to_owned(),
        ),
        _ => Err("two talloc buffers: no frame states two buffers that grow".to_owned()),
    }
}

/// The binders of such a parameter, the Rust argument it gives, the kind
/// of its argument for the shape, and the hypothesis it adds, in words.
pub(super) fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    if p.arg == Arg::TaStr {
        return tastr::param_text(p);
    }
    let (n, ir) = (p.name, p.ir);
    (
        format!(
            "({n} : Achates.Ptr) (q_{n} : Achates.Ptr) (v_{n} : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) \
             (h_{n} : Equiv.TaBstr m {n} q_{n} v_{n}.val)"
        ),
        format!("v_{n}"),
        "talloc buffer",
        Some(format!(
            "`{n}` (`{ir}`) points to a `struct bstr` the C side may read and write, in another block than its \
             `start` `q_{n}`, which is NULL with no bytes or the start of a live talloc allocation the C side \
             may write, holding the bytes of `v_{n}` first; its `len` is their number"
        )),
    )
}

/// The hypotheses that bound the buffer of such a parameter: the C model
/// refuses an allocation of 2^26 bytes or more, and the buffer grows to
/// at most twice its size and what is appended. The first bound is one
/// `resize_append` keeps, so a call's result gives it to the next call
/// (`docs/research/tabuf-check/bound_check.c` checks it against mpv's
/// code); the second holds of every vector a loop builds on the way to a
/// short one.
pub(super) fn small(p: &Param<'_>) -> (String, String) {
    if p.arg == Arg::TaStr {
        return tastr::small(p);
    }
    let n = p.name;
    (
        format!(
            "(h_{n}_fits : Equiv.TaFits m q_{n} v_{n}.val.length) (h_{n}_short : Equiv.TaRoom v_{n}.val)"
        ),
        format!(
            "the allocation at `q_{n}` holds at most 1 MiB or twice the length of `v_{n}` and one byte, \
             whichever is more, and `v_{n}` holds fewer than 2 MiB: the C model refuses to allocate 64 MiB \
             or more, and `resize_append` keeps the first bound"
        ),
    )
}

/// The hypothesis that bounds what the call appends to such a parameter,
/// given back as `yk` of the result `y` of the Rust call `call`: the port's
/// call returns, and the vector it gives back holds fewer than 2 MiB
/// (`Equiv.TaRoom`). A C loop may append any number of times, and the C
/// model refuses an allocation of 64 MiB or more; with this and `small`,
/// every size the buffer grows to stays below 16 MiB. That the port
/// returns is what lets a loop's pass bound the vector so far: it is
/// part of what the port returns (`TaRoom` of each pass's vector).
pub(super) fn room(p: &Param<'_>, call: &str, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("(h_{n}_room : ∃ y, {call} = .ok y ∧ Equiv.TaRoom {yk}.val)"),
        format!(
            "the port's call returns, and the vector it gives back for `{n}` holds fewer than 2 MiB: \
             a C loop may append any number of times, and the C model refuses to allocate 64 MiB or more"
        ),
    )
}

/// That such a parameter is not a static object, where the C side reads
/// them (`init` builds them): the buffer's growth writes the `struct
/// bstr`, which would change a static object a caller's later steps read
/// as `init` left it (`Equiv.taChain_step`).
pub(super) fn heap(p: &Param<'_>, init: &str) -> (String, String) {
    let n = p.name;
    (
        format!("(h_{n}_heap : Equiv.NotStatic {init} {n})"),
        format!(
            "`{n}` points to a local or an allocation, not to a variable at file scope or a string \
             literal"
        ),
    )
}

/// The apartness of a parameter given back, `g`, that points to a `bstr`
/// with a talloc buffer, and another pointer parameter `o`: the bytes of a
/// `bstr` or a C string are in another block than the `struct bstr` and
/// than its buffer. For a `struct bstr` through a pointer, its 16 bytes
/// are apart from those of `g` and in another block than the buffer, and
/// the bytes it views are in another block than both
/// (`Equiv.TaApartRef`, `Equiv/Outs.lean`). None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    let (a, b) = (g.name, o.name);
    if g.arg != Arg::TaBstr {
        return None;
    }
    match o.arg {
        Arg::Bstr => Some(format!("Equiv.TaApart {a} q_{a} {b}")),
        Arg::CStr => Some(format!("Equiv.TaApartPtr {a} q_{a} {b}")),
        Arg::BstrRef | Arg::BstrOut => Some(format!("Equiv.TaApartRef m {a} q_{a} {b}")),
        _ => None,
    }
}

/// The frame of a call that gives such a parameter back.
pub(super) fn frame(p: &Param<'_>) -> String {
    if p.arg == Arg::TaStr {
        return tastr::frame(p);
    }
    format!("Equiv.TaGrown m m' {} q_{}", p.name, p.name)
}

/// What such a parameter, given back as `yk`, holds after the call: the
/// port's vector, in a buffer that fits its length and is the one before
/// or a block the call made.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> String {
    if p.arg == Arg::TaStr {
        return tastr::back_text(p, yk);
    }
    let n = p.name;
    format!(
        "∃ q', Equiv.TaBstr m' {n} q' {yk}.val ∧ Equiv.TaFits m' q' {yk}.val.length ∧ \
         Equiv.TaFresh m q_{n} q'"
    )
}

/// For each talloc buffer, where the C side reads static objects, that
/// the buffer's `struct bstr` is not one of them ([`heap`]); and the
/// same for a `struct bstr` the C side writes through a pointer beside
/// one, which it may write before it grows the buffer
/// (`Equiv.St.regrow_store`). The same for an integer the C side writes
/// through a pointer ([`intout::heap`]).
pub(super) fn heaps(params: &[Param<'_>], statics: Option<&str>) -> Vec<(String, String)> {
    let Some(init) = statics else {
        return Vec::new();
    };
    let buffer = |p: &Param<'_>| matches!(p.arg, Arg::TaBstr | Arg::TaRoom);
    let beside = params.iter().any(buffer);
    params
        .iter()
        .filter_map(|p| match p.arg {
            Arg::IntOut(_) => Some(intout::heap(p, init)),
            Arg::BstrRef if beside => Some(heap(p, init)),
            _ => buffer(p).then(|| heap(p, init)),
        })
        .collect()
}

/// For each talloc buffer given back, that the vector the port gives
/// back for it is short ([`room`]): `call` is the Rust call.
pub(super) fn rooms(sig: &super::Signature<'_>, call: &str) -> Vec<(String, String)> {
    sig.back
        .iter()
        .enumerate()
        .filter_map(|(j, &k)| {
            let p = sig.params.get(k).filter(|p| back_type(p).is_some())?;
            Some(room(p, call, &super::results::back_part(sig, j)))
        })
        .collect()
}

#[cfg(test)]
#[path = "tabuf_tests.rs"]
mod tests;
