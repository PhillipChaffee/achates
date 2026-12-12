//! The template for a C parameter that points to a `struct bstr` whose
//! `start` is a talloc buffer the C side may grow, where the port takes a
//! `Vec<u8>` and gives it back: `s` of `bstr_xappend(talloc_ctx, s,
//! append)`. The relation (`Equiv.TaBstr`, `Equiv/TaBuf.lean`) relates the
//! bytes the `struct bstr` holds to the vector's and leaves out the size of
//! the allocation, the buffer's capacity, which the port has no
//! counterpart of. The memory after is `Equiv.TaGrown`: the C side may move
//! the buffer to a new talloc allocation and write the 16 bytes of the
//! `struct bstr`, and nothing else.

use super::{Arg, Param};

/// The C type of such a parameter.
const IR: &str = "ptr<struct bstr>";

/// The Rust type of the vector it stands for.
const RUST: &str = "alloc.vec.Vec Std.U8";

/// The kind of the C parameter `ir` (Lean type `c_lean`) that the port
/// takes as `rust`, if it points to a `bstr` the port takes as a vector.
pub(super) fn arg(c_lean: &str, ir: &str, rust: &str) -> Option<Arg<'static>> {
    (c_lean == "Ptr" && ir == IR && rust == RUST).then_some(Arg::TaBstr)
}

/// The Rust type a parameter of this kind comes back as: the vector.
pub(super) fn back_type(p: &Param<'_>) -> Option<&'static str> {
    (p.arg == Arg::TaBstr).then_some(RUST)
}

/// Fails unless the parameters given back (`back`, their indices) are one
/// buffer and nothing else, when there is a buffer: the frame states what
/// one buffer's growth changes, and the statement would lose a buffer the
/// port does not give back.
pub(super) fn check_given_back(params: &[Param<'_>], back: &[usize]) -> Result<(), String> {
    let buffers: Vec<usize> = (0..params.len())
        .filter(|&k| params.get(k).is_some_and(|p| p.arg == Arg::TaBstr))
        .collect();
    match buffers.as_slice() {
        [] => Ok(()),
        [k] if back == [*k] => Ok(()),
        [k] if !back.contains(k) => Err(format!(
            "output through a pointer: the port does not give `{}` (`{IR}`) back",
            params.get(*k).map_or("", |p| p.name)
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

/// The hypothesis that bounds the buffer of such a parameter: the C model
/// refuses an allocation of 2^26 bytes or more, and the buffer grows to
/// at most twice its size and what is appended.
pub(super) fn small(p: &Param<'_>) -> (String, String) {
    let n = p.name;
    (
        format!("(h_{n}_small : Equiv.TaSmall m q_{n})"),
        format!(
            "the allocation at `q_{n}` holds fewer than 1 MiB: the C model refuses to allocate 64 MiB or more"
        ),
    )
}

/// The hypothesis that bounds what the call appends to such a parameter,
/// given back as `yk` of the result `y` of the Rust call `call`: the
/// vector the port gives back holds fewer than 2 MiB (`Equiv.TaRoom`). A
/// C loop may append any number of times, and the C model refuses an
/// allocation of 64 MiB or more; with this and `small`, every size the
/// buffer grows to stays below 4 MiB.
pub(super) fn room(p: &Param<'_>, call: &str, yk: &str) -> (String, String) {
    let n = p.name;
    (
        format!("(h_{n}_room : ∀ y, {call} = .ok y → Equiv.TaRoom {yk}.val)"),
        format!(
            "the vector the port gives back for `{n}` holds fewer than 2 MiB: a C loop may append \
             any number of times, and the C model refuses to allocate 64 MiB or more"
        ),
    )
}

/// The apartness of a parameter given back, `g`, that points to a `bstr`
/// with a talloc buffer, and another pointer parameter `o`: the bytes of a
/// `bstr` or a C string are in another block than the `struct bstr` and
/// than its buffer. None for any other pair.
pub(super) fn apart(g: &Param<'_>, o: &Param<'_>) -> Option<String> {
    let (a, b) = (g.name, o.name);
    back_type(g)?;
    match o.arg {
        Arg::Bstr => Some(format!("Equiv.TaApart {a} q_{a} {b}")),
        Arg::CStr => Some(format!("Equiv.TaApartPtr {a} q_{a} {b}")),
        _ => None,
    }
}

/// The frame of a call that gives such a parameter back.
pub(super) fn frame(p: &Param<'_>) -> String {
    format!("Equiv.TaGrown m m' {} q_{}", p.name, p.name)
}

/// What such a parameter, given back as `yk`, holds after the call.
pub(super) fn back_text(p: &Param<'_>, yk: &str) -> String {
    format!("∃ q', Equiv.TaBstr m' {} q' {yk}.val", p.name)
}

#[cfg(test)]
#[path = "tabuf_tests.rs"]
mod tests;
