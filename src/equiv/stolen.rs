//! The frame of a function that moves an allocation under the talloc parent
//! it is given (`talloc_steal`, `ta_steal_` in the C model), as
//! `network.c`'s `header_to_utf8` moves what `mp_iconv_to_utf8` returns.
//!
//! The callee that made the allocation did so without a parent, and its
//! theorem does not say that it made one alone. So the caller's says of
//! every live block it leaves that it is a talloc allocation under its
//! parent, or without one, and has no destructor (`Equiv.GrownOrLoose`): an
//! allocation the function forgot to move is not ruled out.
//!
//! Such a function knows an allocation from its argument by their pointers
//! (`if (conv.start != text.start)`), so its result may be that argument
//! as it came, which the port returns as `None`.

use super::{Arg, Param};
use crate::equiv::lean::Def;

/// The call.
const STEAL: &str = "Talloc.ta_steal_ ";

/// The relation of the memory before and after, up to the parent.
pub(crate) const FRAME: &str = "Equiv.GrownOrLoose m m' ";

/// The module that defines it, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Loose", "Equiv/Loose.lean");

/// Whether the C side moves an allocation itself.
pub(super) fn steals(c: &Def) -> bool {
    c.body.contains(STEAL)
}

/// The frame, for the talloc parent `p`.
pub(super) fn frame(p: &Param<'_>) -> String {
    format!("{FRAME}{}", p.name)
}

/// The `struct bstr` argument that the C side compares its result with
/// where it moves an allocation: it returns that argument, or what it
/// moved.
pub(super) fn compared<'a>(c: &Def, params: &[Param<'a>]) -> Option<&'a str> {
    if !steals(c) {
        return None;
    }
    // What the variable `var` is loaded from: `let t9 : Ptr ← Mem.load Ptr conv_2`.
    let loaded = |var: &str, load: &str| {
        c.body.lines().find_map(|l| {
            let (v, value) = l.trim().strip_prefix("let ")?.split_once(" ← ")?;
            let slot = value.strip_prefix(load)?.split(' ').next()?;
            (v.split(" :").next()? == var).then(|| slot.to_owned())
        })
    };
    let returned = c
        .body
        .lines()
        .find_map(|l| l.trim().strip_prefix("return "))?;
    let result = loaded(returned, "Mem.loadAgg ")?;
    let (left, right) = c
        .body
        .split_once("Ptr.ne ")?
        .1
        .lines()
        .next()?
        .split_once(' ')?;
    if loaded(left, "Mem.load Ptr ")? != result {
        return None;
    }
    let other = loaded(right, "Mem.load Ptr ")?;
    let mut bstrs = params.iter().filter(|p| p.arg == Arg::Bstr);
    bstrs
        .find(|p| other == format!("{}_p", p.name))
        .map(|p| p.name)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(body: &str) -> Def {
        Def {
            name: "C.f".to_owned(),
            params: Vec::new(),
            ret: "M Agg".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    /// The end of `header_to_utf8`.
    const MOVES: &str = "    let t9 : Ptr ← Mem.load Ptr conv_2\n    \
        let t10 : Ptr ← Mem.load Ptr text_p\n    \
        let t11 : Bool ← Ptr.ne t9 t10\n    \
        if t11 then\n      \
        let t12 : Ptr ← Mem.load Ptr conv_2\n      \
        let t13 : Ptr ← Talloc.ta_steal_ tmp t12\n    \
        let t14 : Agg ← Mem.loadAgg conv_2 16 8\n    \
        return t14\n";

    fn bstr(name: &str) -> Param<'_> {
        Param {
            name,
            lean: "Agg",
            ir: "struct bstr",
            rust: "Slice Std.U8",
            arg: Arg::Bstr,
            backend: None,
        }
    }

    #[test]
    fn the_result_is_known_from_the_argument_c_compares_it_with() {
        let params = [bstr("other"), bstr("text")];
        assert_eq!(compared(&def(MOVES), &params), Some("text"));
        // Compared with something else than an argument.
        let local = MOVES.replace("Ptr text_p", "Ptr buf_1");
        assert_eq!(compared(&def(&local), &params), None);
        // Something else returned.
        let other = MOVES.replace("loadAgg conv_2", "loadAgg buf_1");
        assert_eq!(compared(&def(&other), &params), None);
        // Nothing moved.
        let kept = MOVES.replace("Talloc.ta_steal_ tmp", "Talloc.ta_get_ptrtype");
        assert_eq!(compared(&def(&kept), &params), None);
    }
}
