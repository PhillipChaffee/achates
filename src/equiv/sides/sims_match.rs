//! The template of a string's parts compared with those of each string of
//! a list (`misc/language.c`'s `mp_match_lang`, `Equiv/SimMatch.lean`): the
//! C side keeps the parts in an array of its own, which grows in a talloc
//! context it frees at the end, and the port in a vector. The module's
//! lemmas are about the port's loop functions, so they name its functions.

use super::Site;
use crate::equiv::blocks::with_block;
use crate::equiv::calls::Summary;

/// The module of the template's script.
pub(crate) const MODULE: &str = "Equiv.SimMatch";

/// What the C side does: the loop that takes the string apart, with the
/// array's growth, and the loop over the list, whose inner loop takes a
/// string of the list apart and compares each part with the one at its
/// place in the array.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let once \
    if!= return Talloc.ta_new_context call Mem.store Mem.store Mem.store call Mem.storeAgg loop \
    Ptr.add Mem.load break-if!= Mem.loadAgg call Mem.storeAgg loop once loop once Mem.load let \
    Mem.load Talloc.ta_get_size UInt.div if≥ loop once Mem.load Mem.load \
    Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
    Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Mem.load Mem.load Ptr.add Mem.loadAgg \
    Mem.storeAgg Mem.load SInt.add Mem.store break-if!= Mem.store Mem.load if!= break let loop \
    let if!= Ptr.add Mem.load set!= break-if once Ptr.add Mem.load call Mem.storeAgg let let \
    loop Ptr.add Mem.load break-if!= Mem.loadAgg call Mem.storeAgg if!= Mem.load Ptr.add \
    Mem.loadAgg call Mem.loadAgg call call if!= break SInt.sub set let SInt.add set continue \
    Mem.load if≥ break Mem.load Ptr.add Mem.loadAgg Mem.loadAgg call if!= SInt.sub set let \
    SInt.add set Mem.load SInt.sub SInt.mul SInt.sub set Mem.load let if> Mem.load set else set \
    Mem.store let SInt.add set Mem.load Talloc.ta_free Mem.load return Mem.popFrame pure";

/// The callee's theorem `h` as the script takes it: with where the view it
/// returns lies, unless the callee reads a static object. Such a view may
/// be of the static object's bytes (`canonicalize`), and the script does
/// not ask where it lies.
pub(super) fn as_stated(h: &Summary) -> Summary {
    if h.binders.contains("(h_statics : Equiv.StaticsReady ") {
        h.clone()
    } else {
        with_block(h)
    }
}

/// The end of the script. The callees are, in the order of their first
/// call: the view of a C string, the split at a separator, the lookup of a
/// language's usual name, and the comparison. None for another function of
/// the port than the one the module's lemmas are about.
pub(super) fn matched(s: &Site<'_>) -> Option<String> {
    let (list, string) = (s.param(0)?, s.param(1)?);
    let ([view, split, lookup, compare], [oom]) = (s.callees, s.unfolded) else {
        return None;
    };
    s.rust.ends_with(".language.mp_match_lang").then(|| {
        format!(
            "sim_match_parts h_{list} s_{list} string h_{string} s_{string} short \
             h_{string}_small separator h_static_0 mem m parents h_parents context {oom} view \
             h_{} split h_{} lookup h_{} compare h_{} port {}",
            view.name, split.name, lookup.name, compare.name, s.rust
        )
    })
}
