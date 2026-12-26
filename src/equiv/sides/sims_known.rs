//! The step template of a number the outside world gives that is looked
//! up in a local array (`Equiv/SimKnown.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimKnown";

/// A `struct` a call fills, and a loop over a local array up to its 0 that
/// compares each number with the `struct`'s first member.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca do let Mem.undefine Mem.storeList \
    Ext.fstatfs.call if== let loop Ptr.add Mem.load break-if!= once Ptr.add Mem.load Mem.load \
    if== return let SInt.add set return Mem.popFrame pure";

/// The port searches a constant without the 0 in a function of its own.
pub(super) fn known(s: &Site<'_>) -> Option<String> {
    let (call, _) = s.host.iter().find(|(_, of)| of == "Equiv.Host.fstatfs")?;
    let names = s.names(s.rust);
    let test = names
        .iter()
        .find(|n| s.r_defs.contains_key(&format!("{n}_loop")))?;
    let r_loop = format!("{test}_loop");
    let list = s.constant(&r_loop, "Array Std.U32 ")?;
    Some(format!(
        "sim_known call {call} list {list} test {test} loop {r_loop} port {}",
        s.rust
    ))
}
