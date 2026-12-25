//! The template of an escape taken off the start of a `struct bstr` and
//! appended to a talloc buffer (`common/common.c`'s `mp_parse_escape`).
//! The C side moves the `struct bstr` through its pointer and grows the
//! buffer of another, so the caller's memory changes twice on one path
//! (`Equiv/SimRegrow.lean`); the port has a function for each kind of
//! escape, which the script opens where the C side gets there.

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimEscape";

/// What the C side does: a `switch` on the first byte that sets a local
/// `char`, which it appends where one was set; then the two escapes with
/// a number, each a splice, the number read off it, and an append; and
/// for a high surrogate the low one after it.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca \
    Mem.alloca do let let let Ptr.add Mem.load if< return Mem.store Mem.load Ptr.add Mem.load let \
    let once if≤ let Mem.store break if≤ let Mem.store break if≤ let Mem.store break if≤ let \
    Mem.store break if≤ let Mem.store break if≤ let Mem.store break if≤ let Mem.store break if≤ \
    let Mem.store break if≤ let Mem.store break if≤ let Mem.store break Mem.load if!= \
    Mem.undefine Mem.store Ptr.add Mem.store Mem.loadAgg call Mem.loadAgg call Mem.storeAgg \
    return Mem.load Ptr.add Mem.load let if== Ptr.add Mem.load set≥ if Mem.loadAgg call \
    Mem.storeAgg Mem.loadAgg call Mem.store Ptr.add Mem.load if!= return Mem.undefine Mem.store \
    Ptr.add Mem.store Mem.loadAgg call Mem.loadAgg call Mem.storeAgg return Mem.load Ptr.add \
    Mem.load let if== Ptr.add Mem.load set≥ if Mem.loadAgg call Mem.storeAgg Mem.loadAgg call let \
    Ptr.add Mem.load if!= return if≤ Ptr.add Mem.load SInt.add let if< Mem.load Ptr.add Mem.load \
    set!= let if Mem.load Ptr.add Mem.load set!= if return Mem.loadAgg SInt.add call Mem.storeAgg \
    Mem.loadAgg call Mem.storeAgg Mem.loadAgg call let Ptr.add Mem.load if!= return UInt.shl let \
    set call Mem.loadAgg call Mem.storeAgg return return Mem.popFrame pure";

/// The end of the script. The callees are, in the order of their first
/// call: the append of a `bstr`, the cut, the splice, the number, and the
/// append of a code point.
pub(super) fn escape(s: &Site<'_>) -> Option<String> {
    let (ctx, buf, code) = (s.param(0)?, s.param(1)?, s.param(2)?);
    if s.callees.len() != 5 {
        return None;
    }
    Some(format!(
        "sim_escape h_{buf} fits h_{buf}_fits short h_{buf}_short room h_{buf}_room heap \
         h_{buf}_heap code h_{code} s_{code} apart h_{buf}_{code} moved h_{code}_heap parent \
         h_{ctx} statics h_statics xappend {} cut {} splice {} toll {} put {}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.callee(3)?,
        s.callee(4)?
    ))
}
