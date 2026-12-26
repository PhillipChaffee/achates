//! The template of the language that a file's name ends in
//! (`misc/language.c`'s `mp_guess_lang_from_filename`): a loop from the
//! name's end back that takes a part of the name in each round, with one
//! loop over the part's letters and one over a static table of suffixes in
//! it. The C side stores what it found through two pointers to integers
//! that may be NULL (`Equiv/SimLangScan.lean`).

use std::collections::BTreeMap;

use super::{Def, Site, width::only};
use crate::equiv::sides::short_name;

/// The module of the template's tactic.
pub(crate) const MODULE: &str = "Equiv.SimLangScan";

/// What the C side does: the first stores, the byte the name ends in, the
/// loop over the parts, and what it returns.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do \
    Mem.storeAgg let let Mem.loadAgg call call Mem.storeAgg if!= let Mem.store if!= let \
    Mem.store Ptr.add Mem.load if< Mem.undefine Mem.store Ptr.add Mem.zero Mem.loadAgg return \
    let Ptr.add Mem.load let let let Mem.load Ptr.add Mem.load if== let set let SInt.sub set \
    Mem.load Ptr.add Mem.load if== let set let SInt.sub set let if!= set else Mem.undefine \
    Mem.store set let loop break-if!= loop let if≥ Mem.load Ptr.add Mem.load call set!= \
    break-if let SInt.add set let SInt.sub set let if≥ Mem.load Ptr.add Mem.load set== if let \
    Mem.load Ptr.add Ptr.add Mem.store Ptr.add Mem.store let loop UInt.div break-if< let once \
    Mem.loadAgg Ptr.add Mem.load call if!= Mem.load let Mem.store let set set break break-if \
    let SInt.add set Mem.loadAgg call if!= Mem.load let Mem.store let set Mem.loadAgg call \
    if!= Mem.load let Mem.store let set if let set SInt.sub set continue SInt.add let if< \
    SInt.add set> if Mem.undefine Mem.store Ptr.add Mem.zero Mem.loadAgg return let if≥ \
    Mem.load Ptr.add Mem.load set== if let SInt.add set let SInt.sub set set else break \
    SInt.add let if< SInt.add set> let if≤ Mem.load Ptr.add Mem.load set!= if Mem.undefine \
    Mem.store Ptr.add Mem.zero Mem.loadAgg return if!= Mem.store Mem.undefine Mem.load Ptr.add \
    Ptr.add Mem.store Ptr.add Mem.store Mem.loadAgg return Mem.popFrame pure";

/// The static objects `c` names, in the order it does, each table of
/// strings with the strings in it after it: the function that builds the
/// table stores them as one list. `statics` are the objects' names.
pub(super) fn with_elements(statics: &mut Vec<String>, c: &Def, c_defs: &BTreeMap<String, Def>) {
    statics.sort_by_key(|n| c.body.find(short_name(n)));
    let mut all = Vec::new();
    for n in statics.drain(..) {
        let (Some((module, _)), store) = (
            n.rsplit_once(".Statics."),
            format!("Mem.storeList Statics.{} [", short_name(&n)),
        ) else {
            continue;
        };
        let elements = c_defs
            .values()
            .filter(|d| d.name.starts_with(&format!("{module}.Statics.init")))
            .find_map(|d| d.body.split_once(&store)?.1.split_once(']'))
            .map(|(elements, _)| {
                elements
                    .split(", ")
                    .map(|e| format!("{module}.{e}"))
                    .collect::<Vec<_>>()
            });
        all.push(n);
        all.extend(elements.into_iter().flatten());
    }
    *statics = all;
}

/// The end of the script. The port looks at the last byte of the name in a
/// function of its own, which returns a byte and a position, and has one
/// with a loop for a part's letters.
pub(super) fn lang(s: &Site<'_>) -> Option<String> {
    let (name, start, flags) = (s.param(0)?, s.param(1)?, s.param(2)?);
    let [ext, strip, alpha, same] = s.callees else {
        return None;
    };
    let [table, a, b, c, forced, default] = s.statics else {
        return None;
    };
    let r_loop = format!("{}_loop", s.rust);
    let bracket = only(s, s.names(s.rust), |d| d.ret == "Result (Std.U8 × Std.I32)")?;
    let letters = only(s, s.names(&r_loop), |d| {
        s.r_defs.contains_key(&format!("{}_loop", d.name))
    })?;
    Some(format!(
        "sim_lang m {name} {start} {flags} init {} table {table} [{a}, {b}, {c}] forced {forced} \
         default {default} ext h_{} strip h_{} alpha h_{} same h_{} port {} loop {r_loop} \
         bracket {} letters {}_loop",
        s.init, ext.name, strip.name, alpha.name, same.name, s.rust, bracket.name, letters.name
    ))
}
