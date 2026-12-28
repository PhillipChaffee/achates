//! The template of a function that hashes some bytes with one of `FFmpeg`'s
//! algorithms, by its name, and gives the digest as text
//! (`misc/hash.c`'s `mp_hash_to_bstr`): a context made, started, given the
//! bytes, asked for the digest and ended, then each byte of the digest
//! printed as two digits (`Equiv/SimHash.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimHash";

/// What the C side does: the context made and its algorithm's size asked, the
/// room for the digest cleared, the context started, given the bytes, asked
/// for the digest and ended, and a loop that prints each byte.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca do let let let let Mem.store \
    Ext.av_hash_alloc.call let if== set else Libc.«__assert_fail» set Mem.load \
    Ext.av_hash_get_size.call let Mem.storeList Ptr.add Mem.zero Mem.load Ext.av_hash_init.call \
    Mem.load Ext.av_hash_update.call Mem.load Ext.av_hash_final.call Ext.av_hash_freep.call \
    Mem.store Ptr.add Mem.zero let loop break-if< once Ptr.add Mem.load call pure let SInt.add \
    set Mem.loadAgg return Mem.popFrame pure";

/// The end of the script.
pub(super) fn hash(s: &Site<'_>) -> Option<String> {
    let ([print], [.., format]) = (s.callees, s.statics) else {
        return None;
    };
    let of = |what: &str| {
        let full = format!("Equiv.Contract.{what}");
        s.libc.iter().find(|(_, o)| *o == full).map(|(n, _)| n)
    };
    let (parent, data) = (s.param(0)?, s.param(1)?);
    let (count, name) = (s.param(2)?, s.param(3)?);
    Some(format!(
        "sim_hash parent {parent} h_{parent} bytes h_{data} count h_{count} algorithm h_{name} \
         known h_{name}_known parents h_parents statics {} format {format} print h_{} \
         blocks {}_blocks alloc {} size {} init {} update {} final {} free {}",
        s.init,
        print.name,
        of("vsnprintf")?,
        of("hashAlloc")?,
        of("hashGetSize")?,
        of("hashInit")?,
        of("hashUpdate")?,
        of("hashFinal")?,
        of("hashFreep")?,
    ))
}
