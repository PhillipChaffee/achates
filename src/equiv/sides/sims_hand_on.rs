//! The template of a function that hands on what a callee allocated
//! (`Equiv/SimHandOn.lean`): it returns its `struct bstr` argument as it
//! came where a flag is set, and otherwise what one callee returns for
//! that argument, the argument again or an allocation
//! (`misc/charset_conv.c`'s `mp_iconv_to_utf8` in a build without iconv).
//! The other arguments may be scalars, C strings and pointers the C side
//! never reads, in any number and order.

use super::Site;
use crate::equiv::calls::Summary;
use crate::equiv::shape::Passed;

/// The module of the template's facts and tactic.
pub(crate) const MODULE: &str = "Equiv.SimHandOn";

/// What the C side does once its arguments are in its locals: the test of
/// the flag, the argument returned, and the callee's result returned.
const BODY: &str = "if!= Mem.loadAgg return else Mem.loadAgg call return Mem.popFrame pure";

/// An allocated `struct bstr` result that may be the argument instead, as
/// a statement ends, and the same with the block it lies in.
const ALLOCATED: &str = "(fun r v => Equiv.IsBstr m' r v.slice) r y)";
const FRESH: &str = "(fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y)";

/// Whether the template takes a function whose arguments pass as `passed`
/// and whose C side does `ops`: one `struct bstr` by value, which gets a
/// local, among arguments that get none, and then [`BODY`].
pub(super) fn takes(passed: &[Passed], ops: &[String]) -> bool {
    let plain = |k: &Passed| matches!(k, Passed::Scalar | Passed::CStr | Passed::Dropped);
    if passed.iter().filter(|k| **k == Passed::Bstr).count() != 1
        || !passed.iter().all(|k| *k == Passed::Bstr || plain(k))
    {
        return false;
    }
    let copies = passed.iter().map(|k| match k {
        Passed::Bstr => "Mem.storeAgg",
        _ => "let",
    });
    let all = ["Mem.alloca", "do"]
        .into_iter()
        .chain(copies)
        .chain(BODY.split_whitespace());
    all.eq(ops.iter().map(String::as_str))
}

/// The callee's theorem `h` with where an allocated result lies: in a
/// block made after the call. The callee's own script proves it, which
/// for another selection's theorem is that selection's script.
pub(super) fn with_fresh(mut h: Summary) -> Summary {
    let stated = h.statement.replacen(ALLOCATED, FRESH, 1);
    if stated != h.statement {
        h.statement = stated;
        if let Some(script) = h.restated.take() {
            h.tactic = script;
        }
    }
    h
}

/// The end of the script: the one callee's theorem, with the parent it
/// allocates under, NULL, and the port's function with the constants it
/// names, which the script unfolds. None where the callee's theorem does
/// not say where its result lies.
pub(super) fn hand_on(s: &Site<'_>) -> Option<String> {
    let (buf, _) = s.passed.iter().find(|(_, k)| *k == Passed::Bstr)?;
    let [callee] = s.callees else {
        return None;
    };
    if !callee.statement.contains(ALLOCATED) {
        return None;
    }
    let constants: Vec<String> = s
        .names(s.rust)
        .into_iter()
        .filter(|n| s.r_defs.get(n).is_some_and(|d| d.params.is_empty()))
        .collect();
    let mut opened = vec![s.rust.to_owned()];
    opened.extend(constants);
    Some(format!(
        "sim_hand_on h_{buf} parents h_parents mem m parent Achates.Ptr.null call h_{} port [{}]",
        callee.name,
        opened.join(", ")
    ))
}

#[cfg(test)]
#[path = "sims_hand_on_tests.rs"]
mod tests;
