//! The step template of a view searched for a literal, whose characters
//! before the literal are checked one by one (`Equiv/SimScan.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimScan";

/// The view kept in a local, the search, and a loop with an `int` index
/// that leaves at the first character of the wrong class.
pub(super) const OPS: &str = "Mem.alloca do Mem.storeAgg Mem.loadAgg call let if< return let loop \
                              break-if< once Mem.load Ptr.add Mem.load let let if== call set!= \
                              let if call set!= if return let SInt.add set return Mem.popFrame \
                              pure";

/// The callees are the search, the class of the first character and that
/// of the others.
pub(super) fn scan(s: &Site<'_>) -> Option<String> {
    let v = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let search = &s.callees.first()?.rust;
    let inner = s.named(search, "bstr_find")?;
    let inner_loop = format!("{inner}_loop");
    if !s.r_defs.contains_key(&r_loop) || !s.r_defs.contains_key(&inner_loop) {
        return None;
    }
    Some(format!(
        "sim_scan h_{v} {v} s_{v} find {} first {} then {} port {} loop {r_loop} search {search} \
         {inner} {inner_loop}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.rust
    ))
}
