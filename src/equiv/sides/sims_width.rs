//! The template of a function that adds up what the items of a string are
//! worth, up to a limit (`misc/codepoint_width.c`'s `term_disp_width`): an
//! escape sequence nothing, a character with all that combines with it its
//! width on a terminal. Where the sum passes the limit it stores a pointer
//! to the last item through a pointer of the caller's
//! (`Equiv/SimWidthItems.lean`).

use super::{Def, Site};

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimWidthItems";

/// What the C side does: the loop over the items, with the block that
/// takes one off in a `once`, the loop over an escape sequence's
/// parameters and the one over a character's parts in it, and after it the
/// sum, the assertion and the stores.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do Mem.storeAgg let let \
    let Mem.load let loop Ptr.add Mem.load break-if!= once Mem.store call if loop Ptr.add \
    Mem.load let if!= Mem.load Mem.load let if≥ Mem.load Mem.load set≤ let if Mem.load \
    Mem.load set== set break-if Mem.loadAgg call Mem.storeAgg Mem.loadAgg call Mem.storeAgg \
    break Mem.load set call Mem.store Mem.load if< Mem.store Mem.load Ptr.diff Ptr.add \
    Mem.store Mem.load let if== Mem.loadAgg call set!= if let Mem.store else Ptr.add Mem.load \
    let Mem.store break Mem.load if== let set break Mem.load if== SInt.rem SInt.sub Mem.store \
    break Mem.load if< break Mem.load if≤ let Mem.store break Mem.store loop break-if!= \
    Mem.load call let call let if== Mem.load set Mem.load if== let set Mem.load SInt.add \
    Mem.store Ptr.add Mem.load if!= break Mem.undefine Mem.loadAgg call Mem.store Mem.load if< \
    break Mem.load call let Mem.load call Mem.store Mem.load call if break Mem.loadAgg \
    Mem.storeAgg Mem.load let if> set else Mem.load set Mem.store Mem.load SInt.add if> \
    Mem.load Ptr.add Mem.load Ptr.add Ptr.lt let if set else Libc.«__assert_fail» set \
    Mem.store break Mem.load SInt.add set if== Ptr.add Mem.load if!= Mem.load Mem.store break \
    return Mem.popFrame pure";

/// The one of `names` that `is` says.
pub(super) fn only<'a>(
    s: &Site<'a>,
    names: impl IntoIterator<Item = String>,
    is: impl Fn(&Def) -> bool,
) -> Option<&'a Def> {
    let mut found = names
        .into_iter()
        .filter_map(|n| s.r_defs.get(&n))
        .filter(|d| is(d));
    match (found.next(), found.next()) {
        (Some(d), None) => Some(d),
        _ => None,
    }
}

/// The literal of a slice that the port's function `d` holds, as a script
/// writes it.
fn literal(d: &Def) -> Option<String> {
    let (_, after) = d.body.split_once("(Array.to_slice (Array.make ")?;
    let (made, _) = after.split_once("))")?;
    let made = made.split_whitespace().collect::<Vec<_>>().join(" ");
    Some(format!(
        "(Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make {made}))"
    ))
}

/// The end of the script. The port has the item in a function of its own,
/// and in that a function with a loop for each of the C side's two: one
/// takes what is left of the string, the other the character too.
pub(super) fn width(s: &Site<'_>) -> Option<String> {
    let (p, max, out) = (s.param(0)?, s.param(1)?, s.param(2)?);
    let [eat, cut, part, valid, look, cells, next, joins, done] = s.callees else {
        return None;
    };
    let callee = |d: &Def| s.callees.iter().any(|h| h.rust == d.name);
    let r_loop = s.r_defs.get(&format!("{}_loop", s.rust))?;
    let item = only(s, s.names(&r_loop.name), |d| {
        d.name != r_loop.name && !callee(d) && literal(d).is_some()
    })?;
    let looped = |params: usize| {
        let d = only(s, s.names(&item.name), |d| {
            !callee(d)
                && d.params.len() == params
                && s.r_defs.contains_key(&format!("{}_loop", d.name))
        })?;
        Some(d.name.as_str())
    };
    let (skip, cluster) = (looped(1)?, looped(2)?);
    let one = only(s, s.names(&format!("{cluster}_loop")), |d| {
        d.params.is_empty() && d.ret == "Std.I32"
    })?;
    // The assertion's strings are the C side's alone.
    let (strings, scalars): (Vec<&String>, Vec<&String>) = s
        .statics
        .iter()
        .partition(|n| n.rsplit('.').next().is_some_and(|n| n.starts_with("str_")));
    let ([escape, ..], [wide]) = (strings.as_slice(), scalars.as_slice()) else {
        return None;
    };
    Some(format!(
        "sim_width m h_{p} s_{p} max {max} out {out} h_{out} x_{out} statics h_statics init {} \
         escape {escape} {} wide {wide} {} eat h_{} cut h_{} part h_{} valid h_{} look h_{} \
         cells h_{} next h_{} joins h_{} done h_{} port {} loop {} item {} skip {skip} loop \
         {skip}_loop cluster {cluster} loop {cluster}_loop",
        s.init,
        literal(item)?,
        one.name,
        eat.name,
        cut.name,
        part.name,
        valid.name,
        look.name,
        cells.name,
        next.name,
        joins.name,
        done.name,
        s.rust,
        r_loop.name,
        item.name,
    ))
}
