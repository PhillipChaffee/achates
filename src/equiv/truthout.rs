//! The template for a C function that returns a truth value and writes a
//! `struct bstr` through a pointer, where the port returns the value
//! written in its result rather than giving the parameter back:
//!
//! * in an `Option`: `Some` of the value where the C side returns true
//!   and has written it, `None` where it returns false
//!   (`bstr_decode_hex(ctx, hex, &out)` against `Option<Vec<u8>>`,
//!   `mp_append_escaped_string(ctx, &dst, &src)` against `Option<&[u8]>`);
//! * as the second half of a pair whose first half is the C side's
//!   result (`mp_parse_escape(ctx, &dst, &code)` against `(bool, &[u8])`).
//!
//! These functions also allocate under a talloc parent or grow a talloc
//! buffer, so the frame names the 16 bytes written as well: `GrownIn`
//! (`Grown` but for those bytes) or `TaGrownIn` (`TaGrown` but for those
//! bytes), in `Equiv/Outs.lean`, with `TaApartRef` for a talloc buffer and
//! a `struct bstr` the C side moves.

use super::{Arg, Param, pair_type, unparen};

/// The module of the frames and the apartness, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Outs", "Equiv/Outs.lean");

/// The bytes of a `struct bstr`.
const SIZE: u32 = 16;

/// The names `MODULE` defines, as a statement uses them.
const NAMES: [&str; 3] = ["Equiv.GrownIn ", "Equiv.TaGrownIn ", "Equiv.TaApartRef "];

/// That a string has an escape before its closing quote, as a statement
/// says it.
pub(crate) const ESCAPE: &str = "Equiv.EscapeFirst ";

/// That a `struct bstr` views the first bytes of another after the call.
const VIEW: &str = "Equiv.FirstView m m' ";

/// Whether the statement `text` uses a name `MODULE` defines.
pub(crate) fn uses(text: &str) -> bool {
    NAMES.iter().any(|n| text.contains(n))
}

/// How the port carries the value the C side writes through a pointer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Carry {
    /// `Some` of the value where the C side returns true, `None` where it
    /// returns false.
    Option,
    /// The second half of a pair whose first half is the C side's result.
    Pair,
}

/// The parameter (its index into `params`) whose value the port returns
/// in the first part of its result, `first`, and how, for a C function
/// that returns a truth value (`c_ret`, its Lean type). It must be the
/// one `struct bstr` through a pointer among `params`, and `first` must
/// hold it as the port takes or returns such a parameter: a slice for one
/// the C side reads and writes, a vector, in an `Option`, for one it only
/// writes and fills with bytes it allocates.
pub(super) fn carried(c_ret: &str, first: &str, params: &[Param<'_>]) -> Option<(usize, Carry)> {
    if c_ret != "Bool" {
        return None;
    }
    let (ty, carry) = match pair_type(first) {
        Some(("Bool", b)) => (unparen(b), Carry::Pair),
        _ => (unparen(first.strip_prefix("Option ")?), Carry::Option),
    };
    let fits = |p: &Param<'_>| match p.arg {
        Arg::BstrRef => ty == "Slice Std.U8",
        Arg::BstrOut => carry == Carry::Option && ty == "alloc.vec.Vec Std.U8",
        _ => false,
    };
    let mut found = params
        .iter()
        .enumerate()
        .filter(|(_, p)| matches!(p.arg, Arg::BstrRef | Arg::BstrOut));
    match (found.next(), found.next()) {
        (Some((k, p)), None) if fits(p) => Some((k, carry)),
        _ => None,
    }
}

/// Fails unless the C side writes the output `name` (its Lean name
/// `{name}_v` in `body`) only right before it returns true, and returns
/// true nowhere else: the statement says that where the port returns
/// `None`, the C side returned false and left the output as it was.
pub(super) fn check_on_true(body: &str, name: &str) -> Result<(), String> {
    let var = format!("{name}_v");
    let lines: Vec<&str> = body
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let (store, store_agg) = (format!("Mem.store {var} "), format!("Mem.storeAgg {var} "));
    let stores: Vec<usize> = (0..lines.len())
        .filter(|&k| {
            lines
                .get(k)
                .is_some_and(|l| l.starts_with(&store) || l.starts_with(&store_agg))
        })
        .collect();
    let trues: Vec<usize> = (0..lines.len())
        .filter(|&k| lines.get(k) == Some(&"return ((1 : I32) != 0)"))
        .collect();
    let paired = stores.len() == trues.len() && stores.iter().zip(&trues).all(|(s, t)| s + 1 == *t);
    if stores.is_empty() || !paired {
        return Err(format!(
            "output through a pointer: the C side writes `{name}` other than right before it \
             returns true, or returns true without writing it"
        ));
    }
    Ok(())
}

/// The parameter that the C side moves where it returns true, a `struct
/// bstr` the port carries in an `Option` (`carried`), as mpv's
/// `mp_append_escaped_string` has it.
fn moved<'a, 'b>(
    params: &'a [Param<'b>],
    carried: Option<(usize, Carry)>,
) -> Option<&'a Param<'b>> {
    carried
        .filter(|(_, c)| *c == Carry::Option)
        .and_then(|(k, _)| params.get(k))
        .filter(|p| p.arg == Arg::BstrRef)
}

/// The hypotheses of a talloc buffer given back (`back`, indices into
/// `params`) beside a `struct bstr` the C side moves ([`moved`]): the
/// buffer is not the talloc parent the C side allocates under, which a
/// growth of the buffer may free.
pub(super) fn beside(
    params: &[Param<'_>],
    back: &[usize],
    carried: Option<(usize, Carry)>,
) -> Vec<(String, String)> {
    let parent = params.iter().find(|p| p.arg == Arg::Parent);
    let (Some(_), Some(Param { name: ctx, .. })) = (moved(params, carried), parent) else {
        return Vec::new();
    };
    let buffers = back.iter().filter_map(|&k| params.get(k));
    buffers
        .filter(|p| p.arg == Arg::TaBstr)
        .map(|Param { name: buf, .. }| {
            (
                format!("(h_{buf}_ctx : Equiv.OtherBlock {ctx} q_{buf})"),
                format!(
                    "the talloc buffer of `{buf}` is not `{ctx}`, the talloc parent, itself: the C \
                     side allocates under the parent after a growth of the buffer may have freed it"
                ),
            )
        })
        .collect()
}

/// What the talloc buffer `buf`, given back as `yk`, holds after the call,
/// beside a `struct bstr` the C side moves ([`moved`]): what `held` says,
/// or, where the buffer held no allocation and the other has no escape
/// before its closing quote, a view of the other's first bytes. The C side
/// copies them in no such case but that of no byte
/// (`docs/research/outs-check/outs_check.c`).
pub(super) fn or_view(
    params: &[Param<'_>],
    carried: Option<(usize, Carry)>,
    buf: &Param<'_>,
    (yk, held): (&str, String),
) -> String {
    match moved(params, carried) {
        Some(Param { name: o, .. }) if buf.arg == Arg::TaBstr => {
            let n = buf.name;
            format!(
                "(({held}) ∨ q_{n} = Achates.Ptr.null ∧ ¬ {ESCAPE}s_{o}.val ∧ {VIEW}{n} {o} \
                 {yk}.slice)"
            )
        }
        _ => held,
    }
}

/// A statement that says what [`or_view`] says, in its parts.
pub(crate) struct OrView<'a> {
    /// The text before.
    pub(crate) before: &'a str,
    /// What holds of a buffer that is copied to.
    pub(crate) held: &'a str,
    /// The buffer's name.
    pub(crate) buf: &'a str,
    /// That the string has an escape before its closing quote.
    pub(crate) escape: &'a str,
    /// The view, of the two parameters and the bytes.
    pub(crate) view: &'a str,
    /// The text after.
    pub(crate) after: &'a str,
}

impl<'a> OrView<'a> {
    /// The parts of `text`; none where it does not say it.
    pub(crate) fn of(text: &'a str) -> Option<Self> {
        let (left, rest) = text.split_once(") ∨ q_")?;
        let (before, held) = left.rsplit_once("((∃ ")?;
        let held = text.get(before.len() + 2..before.len() + 2 + "∃ ".len() + held.len())?;
        let (buf, rest) = rest.split_once(" = Achates.Ptr.null ∧ ¬ ")?;
        let (escape, rest) = rest.split_once(" ∧ ")?;
        let (view, _) = rest.split_once(')')?;
        let after = rest.get(view.len() + 1..)?;
        (escape.starts_with(ESCAPE) && view.starts_with(VIEW)).then_some(Self {
            before,
            held,
            buf,
            escape,
            view,
            after,
        })
    }

    /// That the buffer holds an allocation, or gets one: then the C side
    /// copies to it.
    pub(crate) fn copied(&self) -> String {
        format!("q_{} ≠ Achates.Ptr.null ∨ {}", self.buf, self.escape)
    }
}

/// The region of the 16 bytes at `p`, a `struct bstr`.
fn region(p: &Param<'_>) -> String {
    format!("({}, {SIZE})", p.name)
}

/// The frame of a call that grows the talloc buffer of `buf` and writes
/// the regions `rs`.
pub(super) fn buffer_frame(buf: &Param<'_>, rs: &[String]) -> String {
    let n = buf.name;
    format!("Equiv.TaGrownIn m m' {n} q_{n} [{}]", rs.join(", "))
}

/// The frame of a call that allocates under the parent `ctx` and writes
/// the regions `rs`: a struct or a buffer it gives back, or the 16 bytes
/// of a `struct bstr` it writes where it returns true.
pub(super) fn parent_frame(ctx: &Param<'_>, rs: &[String]) -> String {
    format!("Equiv.GrownIn m m' {} [{}]", ctx.name, rs.join(", "))
}

/// The frame, if it stands apart, the relation of the result `r` against
/// the port's `y`, and the result's kind in words, for a call whose port
/// carries the value of `p` as `carry`. `frame` gives the frame of a call
/// that also writes the regions it is given. Where the port carries the
/// value in an `Option` and the frame is not a talloc buffer's (`buffer`),
/// the frame of each case is part of the relation: where the C side
/// returns false it wrote nothing more. Otherwise the frame names `p`'s
/// region in both cases, and a parameter the C side also reads holds,
/// where it returns false, the slice it held.
pub(super) fn relation(
    p: &Param<'_>,
    carry: Carry,
    y: &str,
    buffer: bool,
    frame: &dyn Fn(&[String]) -> String,
) -> (Option<String>, String, &'static str) {
    let n = p.name;
    let written = [region(p)];
    if carry == Carry::Pair {
        return (
            Some(frame(&written)),
            format!("{y}.1 = r ∧ Equiv.BstrIn m' {n} {y}.2"),
            "truth value result, bstr given back",
        );
    }
    let value = if p.arg == Arg::BstrRef {
        "v"
    } else {
        "v.slice"
    };
    let (outside, on_false, on_true) = if buffer {
        let kept = if p.arg == Arg::BstrRef {
            format!(" ∧ Equiv.BstrIn m' {n} s_{n}")
        } else {
            String::new()
        };
        (Some(frame(&written)), kept, String::new())
    } else {
        (
            None,
            format!(" ∧ {}", frame(&[])),
            format!(" ∧ {}", frame(&written)),
        )
    };
    // A buffer the call allocated is a block of its own, whose start the
    // `struct bstr` holds.
    let new = if on_true.contains(" Equiv.GrownIn ") {
        format!(" ∧ Equiv.StartNew m m' {n}")
    } else {
        String::new()
    };
    (
        outside,
        format!(
            "Equiv.OrNull (fun r => r = false{on_false}) \
             (fun r v => r = true{on_true} ∧ Equiv.BstrIn m' {n} {value}{new}) r {y}"
        ),
        "truth value result, bstr written where true",
    )
}

#[cfg(test)]
#[path = "truthout_tests.rs"]
mod tests;
