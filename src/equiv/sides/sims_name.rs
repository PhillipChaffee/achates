//! The template of a function that makes a file under a name that is not
//! taken (`misc/io_utils.c`'s `mp_mkostemps`): six characters of the
//! caller's string printed from a random number, again until `open` makes
//! the file or fails for another reason (`Equiv/SimTempName.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimTempName";

/// The function the script unfolds: the state of the generator, which the
/// system's random bytes make for the seed 0. Asking for them may set
/// `errno`, which the callee's own theorem says nothing of.
pub(super) const SEED: &str = "mp_rand_seed";

/// What the C side does: the test of the string's end, the state made, the
/// loop over the tries, and `errno` set where none is left.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca do let let let Libc.strlen let SInt.add let \
    if≥ SInt.add Ptr.add set else set let let if!= Libc.strncmp set!= if \
    Ext.«__errno_location».call let Mem.store return call Mem.storeAgg let loop break-if< once \
    call let Mem.zero Ext.mp_tprintf_buf.call Libc.memcpy Ext.«open».call let let if≥ \
    Ext.«__errno_location».call Mem.load set!= if return let let set Ext.«__errno_location».call \
    let Mem.store return Mem.popFrame pure";

/// The end of the script. The callee draws the next random number.
pub(super) fn name(s: &Site<'_>) -> Option<String> {
    let ([next], [seed], [xs, format]) = (s.callees, s.unfolded, s.statics) else {
        return None;
    };
    let host = |of: &str| {
        let full = format!("Equiv.Host.{of}");
        s.host.iter().find(|(_, o)| *o == full).map(|(n, _)| n)
    };
    // The callee that prints, by the port's function it is stated against.
    let r_loop = s.names(&format!("{}_loop", s.rust));
    let (print, _) = s.contracts.iter().find(|(_, of)| r_loop.contains(of))?;
    let text = s.param(0)?;
    Some(format!(
        "sim_mkostemps {text} {} {} text s_{text} h_{text} short h_{text}_short \
         apart h_errno_{text} end {xs} format {format} next h_{} seed {seed} bytes {} word {} \
         set {} print {print} open {}",
        s.param(1)?,
        s.param(2)?,
        next.name,
        host("WithErrno.randomBytes")?,
        host("errnoLocation")?,
        host("errnoSet")?,
        host("WithErrno.«open»")?,
    ))
}
