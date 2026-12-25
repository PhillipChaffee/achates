//! The step template of a URL that is written another way where its scheme
//! is one of a static list's (`Equiv/SimListed.lean`).

use super::Site;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimListed";

/// The scheme kept in a local, and a loop over an array of C strings up to
/// its NULL that returns a callee's result at the first equal to it; the
/// argument itself where none is.
pub(super) const OPS: &str = "Mem.alloca do let let call call Mem.storeAgg let loop Ptr.add \
    Mem.load break-if!= once Mem.loadAgg Ptr.add Mem.load call if call return let SInt.add set \
    return Mem.popFrame pure";

/// The callees are the view of the whole URL, its split, the comparison
/// and the rewrite. The port searches its list, which a function of its
/// own builds, in another function.
pub(super) fn listed(s: &Site<'_>) -> Option<String> {
    let (ctx, url) = (s.param(0)?, s.param(1)?);
    let [whole, _, same, _] = s.callees else {
        return None;
    };
    let has_loop = |n: &&String| s.r_defs.contains_key(&format!("{n}_loop"));
    let names = s.names(s.rust);
    let test = names
        .iter()
        .filter(has_loop)
        .find(|n| s.names(&format!("{n}_loop")).contains(&same.rust))?;
    let r_loop = format!("{test}_loop");
    let search = s.names(test);
    let list = search.iter().find(|n| **n != r_loop)?;
    let [c_list] = &s.statics()[..] else {
        return None;
    };
    let compared = s.names(&same.rust);
    let inner = compared.iter().find(|n| **n != whole.rust)?;
    Some(format!(
        "sim_listed h_{url} {url} s_{url} short h_{url}_small parent {ctx} h_{ctx} statics \
         h_statics whole {} {} split {} same {} {} inner {inner} rewrite {} list {c_list} {list} test {test} \
         loop {r_loop} port {}",
        s.callee(0)?,
        whole.rust,
        s.callee(1)?,
        s.callee(2)?,
        same.rust,
        s.callee(3)?,
        s.rust
    ))
}
