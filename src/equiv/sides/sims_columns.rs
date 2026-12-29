//! The step template of a line cut into columns (`Equiv/SimColumns.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimColumns";

/// A loop over the columns, in it a loop that moves the cursor over one,
/// and after that the tests of the string's end and of the separator.
pub(super) const OPS: &str = "Mem.alloca do let let Mem.undefine Ptr.add Mem.load Mem.store let \
    Mem.store loop Mem.load break-if< once loop Mem.load Mem.load break-if> once pure Mem.load \
    Ptr.add Mem.store Mem.load Mem.load if== return Mem.load Ptr.add Mem.store Mem.load Ptr.add \
    Mem.load if!= return Mem.load Ptr.add Mem.load Mem.store Mem.load SInt.add Mem.store return \
    Mem.popFrame pure";

/// The port moves over one column in a function of its own, which tests a
/// byte in another.
pub(super) fn columns(s: &Site<'_>) -> Option<String> {
    let (p, c) = (s.param(0)?, s.param(1)?);
    let r_loop = format!("{}_loop", s.rust);
    let len = s
        .r_defs
        .get(&r_loop)?
        .params
        .iter()
        .find_map(|(_, t)| t.strip_prefix("Array Std.Usize ")?.strip_suffix("#usize"))?;
    let names = s.names(&r_loop);
    let skip = names
        .iter()
        .find(|n| s.r_defs.contains_key(&format!("{n}_loop")))?;
    let s_loop = format!("{skip}_loop");
    let byte = s.named(&s_loop, "cstr_at")?;
    let above = s
        .names(&s_loop)
        .into_iter()
        .find(|n| *n != byte && *n != s_loop)?;
    Some(format!(
        "sim_columns cursor b_{p} o_{p} s_{p} pos_{p} h_{p}_str h_{p}_pos h_{p}_fits h_{p} \
         columns {len} x_{c} h_{c} h_{c}_away h_{p}_{c} skip {skip} loop {s_loop} above {above} \
         byte {byte} port {} loop {r_loop}",
        s.rust
    ))
}
