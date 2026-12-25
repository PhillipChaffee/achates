//! The templates of a C string rewritten in place, and of the functions
//! that make a new C string and have it rewritten so (`stream/`'s
//! `mp_url_unescape_inplace` and its callers). The first is proved by the
//! loop's own rounds (`Equiv/SimText.lean`), the others by its theorem
//! (`Equiv/SimTextCopy.lean`).

use super::Site;

/// The module of the loop's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimText";

/// The module of the callers' facts and tactics.
pub(crate) const COPIES: &str = "Equiv.SimTextCopy";

/// A loop over a string and its NUL that copies a byte down, or puts one
/// byte for a mark and the two digits after it, where both are digits.
pub(super) const DECODE: &str = "let Libc.strlen let let let loop break-if≤ Ptr.add Mem.load let \
    if!= SInt.sub set> if let SInt.add set Ptr.add let SInt.add set Ptr.add Mem.load Mem.store \
    continue SInt.add Ptr.add Mem.load call let SInt.add Ptr.add Mem.load call let if≥ let \
    SInt.add set Ptr.add SInt.mul SInt.add let Mem.store SInt.add set else let SInt.add set \
    Ptr.add let SInt.add set Ptr.add Mem.load Mem.store let SInt.add set Ptr.add let SInt.add set \
    Ptr.add Mem.load Mem.store let SInt.add set Ptr.add let SInt.add set Ptr.add Mem.load \
    Mem.store pure";

/// A copy of a C string, given to a callee and returned.
pub(super) const COPIED: &str = "let let Talloc.ta_xstrdup let call return";

/// A URL split at its scheme, which is compared with a literal; NULL where
/// they differ, and else a copy of the rest, given to a callee.
pub(super) const REST: &str = "Mem.alloca Mem.alloca do let Mem.storeAgg Mem.loadAgg call \
    Mem.storeAgg Mem.loadAgg call if!= return Mem.loadAgg call let call return Mem.popFrame pure";

/// Whether the argument has a scheme: a callee's result where it has one,
/// and else another's.
pub(super) const EITHER: &str = "Mem.alloca Mem.alloca do let Mem.storeAgg Mem.loadAgg \
    Mem.undefine Mem.store Ptr.add Mem.zero call Agg.get if!= Mem.loadAgg call return else \
    Mem.loadAgg call return Mem.popFrame pure";

impl Site<'_> {
    /// The one function or constant that the definition `name` of the port
    /// names and whose own name ends in `last`.
    fn named(&self, name: &str, last: &str) -> Option<String> {
        let names = self.names(name);
        let mut found = names.iter().filter(|n| n.rsplit('.').next() == Some(last));
        match (found.next(), found.next()) {
            (Some(n), None) => Some(n.clone()),
            _ => None,
        }
    }
}

/// The loop's function. The port's loop writes a byte with a function of
/// its own, the only one it names besides the read and the callee's.
pub(super) fn decode(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let digit = s.callees.first()?;
    let get = s.named(&r_loop, "cstr_at")?;
    let names = s.names(&r_loop);
    let mut puts = names
        .iter()
        .filter(|n| **n != r_loop && **n != get && **n != digit.rust);
    let (Some(put), None) = (puts.next(), puts.next()) else {
        return None;
    };
    Some(format!(
        "sim_text_decode h_{p} s_{p} digit {} port {} loop {r_loop} length {} get {get} put {put}",
        s.callee(0)?,
        s.rust,
        s.named(s.rust, "strlen")?
    ))
}

/// A copy rewritten by the callee.
pub(super) fn copied(s: &Site<'_>) -> Option<String> {
    let (ctx, p) = (s.param(0)?, s.param(1)?);
    Some(format!(
        "sim_text_copied h_{p} s_{p} short h_{p}_small parent h_{ctx} rewrite {} port {} content \
         {} length {} cut {}",
        s.callee(0)?,
        s.rust,
        s.named(s.rust, "cstr")?,
        s.named(s.rust, "strlen")?,
        s.named(s.rust, "cstr_prefix")?
    ))
}

/// The rest of a URL, copied and rewritten by the last callee.
pub(super) fn rest(s: &Site<'_>) -> Option<String> {
    let (ctx, p) = (s.param(0)?, s.param(1)?);
    Some(format!(
        "sim_text_rest h_{p} s_{p} short h_{p}_small parent h_{ctx} statics h_statics split {} \
         compare {} copy {} rewrite {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.callee(3)?,
        s.rust
    ))
}

/// One callee's result or another's.
pub(super) fn either(s: &Site<'_>) -> Option<String> {
    let (ctx, p) = (s.param(0)?, s.param(1)?);
    Some(format!(
        "sim_text_either h_{p} s_{p} short h_{p}_small parent h_{ctx} statics h_statics split {} \
         rest {} copy {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.rust
    ))
}
