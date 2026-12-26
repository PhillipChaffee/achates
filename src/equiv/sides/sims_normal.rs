//! The template of a function that takes a path apart and puts its parts
//! together again without the empty ones and the `.` ones
//! (`misc/path_utils.c`'s `mp_normalize_path`), in a talloc context of its own
//! (`Equiv/SimNormal.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimNormal";

/// The function the script unfolds: talloc's test of what it allocated.
pub(super) const CHECKED: &str = "ta_oom_p";

/// What the C side does: the paths it gives back as they are; the path of the
/// working directory put before a relative one; then a loop over the parts,
/// each appended after a `/`, or the whole path resolved at a `..`; and the
/// result taken out of the context, which is freed.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let once if!= return Ptr.add Mem.load let \
    if!= call call set!= let if Libc.strcmp set!= if Talloc.ta_xstrdup return \
    Talloc.ta_new_context call Mem.store Mem.undefine call call if Mem.load call let if!= \
    Talloc.ta_xstrdup Mem.store break Mem.load call set Mem.load Talloc.ta_xstrdup Mem.store \
    Mem.undefine Libc.strlen Ptr.add Mem.store let let loop Mem.load Ptr.lt break-if once \
    Mem.load Ptr.diff Libc.memchr Mem.store Mem.load Ptr.isNull if Mem.load Mem.store Mem.load \
    Ptr.diff let let let let once if≤ set break if≤ Ptr.add Mem.load if== set break break if≤ \
    Ptr.add Mem.load let if== Ptr.add Mem.load set== if Ext.realpath.call let Talloc.ta_xstrdup \
    Mem.store Libc.free set break break-if break-if break-if Mem.load \
    Ext.ta_talloc_strdup_append_buffer.call Mem.store Mem.load Mem.load Ptr.diff \
    Ext.ta_talloc_strndup_append_buffer.call Mem.store break-if Mem.load Ptr.add set break-if \
    Mem.load Ptr.add Mem.load if!= Mem.load Ext.ta_talloc_strdup_append_buffer.call Mem.store \
    Mem.load Talloc.ta_steal_ Mem.store Mem.load Talloc.ta_free Mem.load return Mem.popFrame \
    pure";

/// The end of the script.
pub(super) fn normal(s: &Site<'_>) -> Option<String> {
    let [oom] = s.unfolded else {
        return None;
    };
    eprintln!("OPSX {:?} {oom:?} {:?} {:?} {:?}", s.callees.iter().map(|c| &c.name).collect::<Vec<_>>(), s.statics, s.libc, s.host);
    Some("sim_normal".to_owned())
}
