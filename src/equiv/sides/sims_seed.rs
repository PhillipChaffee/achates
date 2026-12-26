//! The template of a function that makes a `struct` of four 64-bit
//! integers and returns it by value (`misc/random.c`'s `mp_rand_seed`):
//! the system's random bytes where its argument is 0, else the argument
//! and three integers that a callee makes, one from another, through a
//! pointer to a local (`Equiv/SimSeed.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimSeed";

/// What the C side does: the call for random bytes and the value it
/// returns then, the seed made of the clock and two addresses where the
/// system has none (the theorem assumes it has some), the array's first
/// integer, the loop for the others, and the array read whole.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca do Mem.store Mem.undefine Mem.load if== \
    Ext.av_random_bytes.call if== Mem.loadAgg return Ext.mp_raw_time_ns.call Mem.store Mem.load \
    Ptr.toNat let Mem.store Mem.load Ptr.toNat let Mem.store Ptr.add Mem.load Mem.store let loop \
    break-if< once Ptr.add call Mem.store let SInt.add set Mem.loadAgg return Mem.popFrame pure";

/// The end of the script. The callee makes the next integer.
pub(super) fn seed(s: &Site<'_>) -> Option<String> {
    let [next] = s.callees else {
        return None;
    };
    let (bytes, _) = s
        .host
        .iter()
        .find(|(_, of)| of == "Equiv.Host.randomBytes")?;
    Some(format!(
        "sim_seed m {} random h_random bytes {bytes} next h_{} port {}",
        s.param(0)?,
        next.name,
        s.rust
    ))
}
