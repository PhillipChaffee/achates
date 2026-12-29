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

/// The module of the facts and the tactic of a function that splits its
/// `struct bstr` argument past the first of a character, or past its end
/// where it has none (`misc/bstr.c`'s `bstr_splitchar`): it stores the
/// bytes past it through a pointer of its caller's and returns those up to
/// it.
pub(crate) const CHAR_MODULE: &str = "Equiv.SimSplitChar";

/// What the C side does: the search, the length for the place where it
/// found nothing, the cut past that place and its store, and the splice up
/// to it.
pub(super) const CHAR_OPS: &str = "Mem.alloca do Mem.storeAgg let let Mem.loadAgg call let if< \
    Ptr.add Mem.load let set if!= Mem.loadAgg SInt.add call Mem.storeAgg Mem.loadAgg SInt.add \
    call return Mem.popFrame pure";

/// The end of the script. The callees are the search, the cut and the
/// splice.
pub(super) fn split_char(s: &Site<'_>) -> Option<String> {
    let (arg, out) = (s.param(0)?, s.param(1)?);
    if s.callees.len() != 3 {
        return None;
    }
    Some(format!(
        "sim_split_char h_{arg} s_{arg} out h_{out} other h_{out}_{arg} find {} cut {} splice {} \
         port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.rust
    ))
}
