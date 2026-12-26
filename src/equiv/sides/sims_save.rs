//! The template of a function that writes a file under another name first
//! and then puts it in its place (`misc/io_utils.c`'s `mp_save_to_file`):
//! the name printed with six characters more, a file made under a name
//! like that, written as a stream and renamed, or removed again where a
//! call fails (`Equiv/SimTempFile.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimTempFile";

/// The function the script unfolds: talloc's test of what it allocated.
pub(super) const CHECKED: &str = "ta_oom_s";

/// What the C side does: the name printed, the file made, the stream made
/// from its descriptor, the bytes written where there are any, the stream
/// ended, and the file renamed or removed; then the name freed.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca \
    do let let let once let if!= set else Libc.«__assert_fail» set Mem.store \
    Ext.ta_asprintf.call call Mem.store Mem.load call Mem.store Mem.load if< break Mem.load \
    Ext.fdopen.call Mem.store Mem.load if!= Mem.load Ext.close.call Mem.load Ext.unlink.call \
    break let if!= Mem.load Ext.fwrite.call set else set Mem.store Mem.load Ext.fclose.call \
    Mem.store Mem.load let if> Mem.load set!= if Mem.load Ext.rename.call Mem.store Mem.load let \
    Mem.store else Mem.load Ext.unlink.call pure Mem.load Talloc.ta_free Mem.load return \
    Mem.popFrame pure";

/// The end of the script.
pub(super) fn save(s: &Site<'_>) -> Option<String> {
    let ([make], [oom], [.., format, mode]) = (s.callees, s.unfolded, s.statics) else {
        return None;
    };
    let host = |of: &str| {
        let full = format!("Equiv.Host.Files.{of}");
        s.host.iter().find(|(_, o)| *o == full).map(|(n, _)| n)
    };
    let mut prints = s.libc.iter();
    let (print, _) = prints.find(|(_, of)| of == "Equiv.Contract.taAsprintf")?;
    let (path, data, size) = (s.param(0)?, s.param(1)?, s.param(2)?);
    Some(format!(
        "sim_save {path} s_{path} h_{path} small h_{path}_small apart h_errno_{path} \
         bytes {data} s_{data} h_{data} count {size} h_{size} apart h_errno_{data} \
         format {format} mode {mode} checked {oom} make h_{} \
         print {print} open {} write {} end {} close {} \
         rename {} unlink {}",
        make.name,
        host("fdopen")?,
        host("fwrite")?,
        host("fclose")?,
        host("close")?,
        host("rename")?,
        host("unlink")?,
    ))
}
