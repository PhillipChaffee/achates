//! The template of a function that splits its `struct bstr` argument at
//! the end of its first character (`misc/bstr.c`'s `bstr_split_utf8`):
//! it decodes the character into a local, stores the rest through a
//! pointer of its caller's, and returns the character's bytes as a view;
//! or returns `(bstr){0}` and stores nothing where the bytes decode to no
//! character. The store changes the caller's memory
//! (`Equiv/SimSplit.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimSplit";

/// What the C side does: the decoder's call with a local for the rest,
/// `(bstr){0}` built and returned where it found no character, the store
/// of the rest, and the cut at the two lengths' difference.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca do Mem.storeAgg let Mem.undefine \
    Mem.loadAgg call let if< Mem.undefine Mem.store Ptr.add Mem.zero Mem.loadAgg return if!= \
    Mem.loadAgg Mem.storeAgg Mem.loadAgg Ptr.add Mem.load Ptr.add Mem.load call return \
    Mem.popFrame pure";

/// The end of the script. The callees are the decoder and the cut.
pub(super) fn split(s: &Site<'_>) -> Option<String> {
    let (arg, out) = (s.param(0)?, s.param(1)?);
    if s.callees.len() != 2 {
        return None;
    }
    Some(format!(
        "sim_split h_{arg} s_{arg} out h_{out} other h_{out}_{arg} decode {} cut {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}
