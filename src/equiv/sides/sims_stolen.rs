//! The template of a function that moves what a callee allocated under its
//! own talloc parent (`Equiv/SimStolen.lean`): a first callee gives a C
//! string for its `struct bstr` argument, a second one returns that
//! argument as it is or an allocation, and the function moves the
//! allocation, which it knows by its pointer (`network.c`'s
//! `header_to_utf8`). A struct argument is read for the logger alone.

use super::Site;
use super::hand_on::ALLOCATED;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimStolen";

pub(super) const OPS: &str = "Mem.alloca Mem.alloca do let let Mem.storeAgg let Ptr.add Mem.load \
    Mem.loadAgg call let Ptr.add Mem.load Mem.loadAgg call Mem.storeAgg Mem.load Mem.load Ptr.ne \
    if Mem.load Talloc.ta_steal_ pure Mem.loadAgg return Mem.popFrame pure";

/// The end of the script; none where the second callee's theorem does not
/// say that it returns the argument or an allocation.
pub(super) fn steal(s: &Site<'_>) -> Option<String> {
    let (ctx, text) = (s.param(0)?, s.param(2)?);
    let [names, converts] = s.callees else {
        return None;
    };
    if !converts.statement.contains(ALLOCATED) {
        return None;
    }
    Some(format!(
        "sim_stolen h_{text} s_{text} parent {ctx} h_{ctx} parents h_parents log h_{}_log names h_{} \
         converts h_{} port {}",
        s.param(1)?,
        names.name,
        converts.name,
        s.rust
    ))
}
