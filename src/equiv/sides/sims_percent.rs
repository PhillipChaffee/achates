//! The step template of a string copied with some of its bytes written as
//! `%XX` (`Equiv/SimPercent.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimPercent";

/// Memory for three bytes for each byte of the string, and a loop that
/// looks a byte up in the argument after its mark, or in a static string
/// and then the argument, and copies it or writes it as digits.
pub(super) const OPS: &str = "Mem.alloca do let let let Libc.strlen Talloc.ta_alloc_size \
    Talloc.ta_dbg_set_loc call let let let if!= Ptr.add Mem.load set== let Mem.undefine loop \
    Mem.load Mem.store break-if!= once let if!= Ptr.add Mem.load Libc.strchr set!= else Mem.load \
    Libc.strchr let if!= let if!= Mem.load Libc.strchr set!= set set let if let Ptr.add set \
    Mem.load Mem.store else Mem.load let let Ptr.add set let Mem.store let Ptr.add set SInt.div \
    Ptr.add Mem.load Mem.store let Ptr.add set SInt.rem Ptr.add Mem.load Mem.store let Ptr.add \
    set let Mem.store return Mem.popFrame pure";

/// The C side names the static string of the bytes copied and then that of
/// the digits; the port looks a byte up in a function of its own, which
/// names the first, and its loop names the second.
pub(super) fn percent(s: &Site<'_>) -> Option<String> {
    let (ctx, url, ok) = (s.param(0)?, s.param(1)?, s.param(2)?);
    let r_loop = format!("{}_loop", s.rust);
    let names = s.names(&r_loop);
    let test = names
        .iter()
        .find(|n| **n != r_loop && s.bytes_of(n).is_some())?;
    let [guard] = s.unfolded else { return None };
    let [copied, digits] = &s.statics()[..] else {
        return None;
    };
    Some(format!(
        "sim_percent h_{url} s_{url} short h_{url}_small given {ok} s_{ok} h_{ok} parent {ctx} \
         h_{ctx} statics h_statics mem m guard {guard} port {} loop {r_loop} test {test} set \
         {copied} {} digits {digits} {} content {} find {} byte {}",
        s.rust,
        s.bytes_of(test)?,
        s.bytes_of(&r_loop)?,
        s.named(s.rust, "cstr")?,
        s.named(test, "strchr")?,
        s.named(s.rust, "cstr_at")?
    ))
}
