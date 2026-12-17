//! The memory after a call that may replace a ring buffer (`ring.rs`):
//! `stream_resize_buffer` allocates a new ring under the struct with
//! `ta_alloc_size`, copies into it, frees the old one with `ta_free` and
//! points the struct at the new one. `UnchangedIn`, which says every block
//! of the memory before is there after with its bytes but for the regions
//! written, and that no block after them is live, is false of that.
//!
//! A theorem whose C side may call the ring's replacer, directly or
//! through its callees, states its memory after by `Equiv.Rebuffered`
//! (`Equiv/Ring.lean`): every block but the rings its struct arguments
//! point to is there with its bytes but for the regions written, and
//! every block after them that is live is a talloc allocation with no
//! destructor. The ring the struct points to after is in the relation.
//! So does one that also allocates under a talloc parent
//! (`stream_read_complete`), in place of `Equiv.GrownIn`: what it
//! allocates is such a block too.
//!
//! The C model refuses an allocation of 64 MiB or more, which no Rust
//! result agrees with, and `stream_resize_buffer` asks for up to 512 MiB,
//! rounded up to a power of 2: the size callers ask for (`new`), or more
//! where the struct asks for more (`requested_buffer_size`). Such a
//! theorem takes that the struct asks for at most 16 MiB and that each
//! `int` argument is at most 16 MiB, so that each ring the C side makes
//! from a ring of at most 512 MiB, the most mpv makes, is below 64 MiB
//! (`Equiv.ringBound`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::lean::{self, Def};
use super::ring::{FIELD, RINGS, Ring};
use super::shape::Statement;
use super::structs::Relation;

/// The module of the struct tier's steps for such a theorem, and its
/// file: the closer of `Equiv.Rebuffered`.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Rebuffer", "Equiv/Rebuffer.lean");

/// The module `MODULE` imports for the talloc calls of a path that
/// replaces the ring (`ta_alloc_size`, `ta_dbg_set_loc`, `ta_free`), and
/// its file: its text is in the key of each theorem that imports
/// `MODULE`.
pub(crate) const STEPS: (&str, &str) = ("Equiv.RingSteps", "Equiv/RingSteps.lean");

/// The frame the template gives a function that writes a struct.
const FRAME: &str = "Equiv.UnchangedIn m m' ";

/// The frame the template gives a function that writes a struct and
/// allocates under a talloc parent, before the parent's name.
const GROWN_FRAME: &str = "Equiv.GrownIn m m' ";

/// The frame of a function that may replace a ring.
const REBUFFERED: &str = "Equiv.Rebuffered m m' ";

/// Where the statement's binders end.
const BINDERS_END: &str = " :\n    Equiv.Equal";

/// Whether the statement `st` is of a function that may replace a ring.
pub(crate) fn rebuffers(st: &Statement) -> bool {
    st.text.contains(REBUFFERED)
}

/// `st`, the statement of `c`, with the frame and the hypotheses of a
/// function that may replace the ring of a struct argument: one whose C
/// side reaches the ring's replacer.
pub(crate) fn rebuffer(
    st: &mut Statement,
    c: &Def,
    c_defs: &BTreeMap<String, Def>,
    relations: &[Relation],
) {
    let reach = lean::reach(c_defs, &c.name, &[]);
    let mut slots = Vec::new();
    let mut hyps = Vec::new();
    for ring in RINGS.iter().filter(|r| reaches(&reach, r)) {
        for rel in relations
            .iter()
            .filter(|r| r.name == format!("Rel_{}", ring.record))
        {
            let Some(byte) = ring_byte(&rel.text) else {
                continue;
            };
            for p in struct_args(&st.text, &rel.name) {
                slots.push(format!("({p}, {byte})"));
                hyps.push((
                    format!("(h_{p}_ask : Equiv.RingAsk v_{p}.{}.val)", ring.ask),
                    format!(
                        "`v_{p}.{}` is at least 0 and at most 16 MiB: the ring it asks \
                         for is then below the 64 MiB the C model can allocate",
                        ring.ask
                    ),
                ));
            }
        }
    }
    // The frame and the parent it names, if it allocates: `Rebuffered`
    // allows the blocks it allocates, which `ta_alloc_size` and
    // `ta_realloc_size` make without a destructor.
    let frame = if st.text.contains(FRAME) {
        FRAME.to_owned()
    } else if let Some((_, rest)) = st.text.split_once(GROWN_FRAME) {
        let parent = rest.split_whitespace().next().unwrap_or_default();
        format!("{GROWN_FRAME}{parent} ")
    } else {
        return;
    };
    if slots.is_empty() {
        return;
    }
    for n in int_args(&st.text) {
        hyps.push((
            format!("(h_{n}_ask : (Equiv.i32 {n}).val ≤ Equiv.ringBound)"),
            format!(
                "`{n}` is at most 16 MiB: a ring it asks for is then below the 64 MiB \
                 the C model can allocate"
            ),
        ));
    }
    let rebuffered = format!("{REBUFFERED}[{}] ", slots.join(", "));
    st.text = st.text.replacen(&frame, &rebuffered, 1);
    let mut binders = String::new();
    for (binder, why) in hyps {
        let _ = write!(binders, " {binder}");
        st.preconditions.push(why);
    }
    st.text = st
        .text
        .replacen(BINDERS_END, &format!("{binders}{BINDERS_END}"), 1);
}

/// Whether the definitions `reach` include the ring's replacer.
fn reaches(reach: &BTreeSet<String>, ring: &Ring) -> bool {
    reach
        .iter()
        .any(|n| n.rsplit('.').next() == Some(ring.replacer))
}

/// The byte of the ring member in the relation's text.
fn ring_byte(text: &str) -> Option<u64> {
    let rest = text.split_once(&format!("{FIELD} m p "))?.1;
    rest.split_whitespace().next()?.parse().ok()
}

/// The pointer arguments the statement's own binders relate by `rel`.
fn struct_args(text: &str, rel: &str) -> Vec<String> {
    let head = text.split_once(BINDERS_END).map_or(text, |(h, _)| h);
    head.match_indices(&format!(".{rel} m "))
        .filter_map(|(i, pat)| Some(head[i + pat.len()..].split_whitespace().next()?.to_owned()))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// The C side's `int` arguments the statement's own binders take.
fn int_args(text: &str) -> Vec<String> {
    let head = text.split_once(BINDERS_END).map_or(text, |(h, _)| h);
    head.match_indices(" : Achates.I32)")
        .filter_map(|(i, _)| {
            let name = head[..i].rsplit('(').next()?;
            (!name.contains(' ')).then(|| name.to_owned())
        })
        .collect()
}

#[cfg(test)]
#[path = "rebuffer_tests.rs"]
mod tests;
