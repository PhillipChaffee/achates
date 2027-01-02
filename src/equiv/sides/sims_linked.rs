//! A template for a C side that calls a function of the first selection
//! through an instance binder given its emitted definition
//! (`common/common.c`'s `mp_parse_escape` calls `bstrtoll` so): the same C
//! as the template's own, where that call is one by name.

use super::Site;
use crate::equiv::blocks;
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::links::LIBC;
use crate::equiv::shape::Passed;
use crate::equiv::sides::{Sides, short_name};

/// The tactic that two translations of one function of the port are equal
/// where one it calls returns a type each crate has its own of, and its
/// module.
pub(super) const SAME: &str = "same_port";
pub(super) const SAME_PORT: (&str, &str) =
    ("CommonEquiv.SamePort", "common/CommonEquiv/SamePort.lean");

/// Whether the function `f` of the port returns a type of its own crate:
/// the contract that names it names that type.
pub(super) fn has_own_type(s: &Site<'_>, f: &str) -> bool {
    let named = s.contracts.iter().filter(|(_, rust)| rust == f);
    let defs = named.filter_map(|(hyp, _)| s.libc.iter().find(|(h, _)| h == hyp));
    defs.into_iter().any(|(_, def)| {
        LIBC.iter()
            .any(|l| l.contract == def && l.args.contains("{misc}"))
    })
}

/// The proof that two translations are equal, in the theorem of `s`.
pub(super) fn same_by(s: &Site<'_>) -> &'static str {
    if s.contracts.iter().any(|(_, f)| has_own_type(s, f)) {
        SAME
    } else {
        "with_unfolding_all rfl"
    }
}

/// The hypotheses of `s` that name what the port's function returns, the
/// room in each buffer it is given, where they name the other translation
/// by more than unfolding.
pub(super) fn rooms(s: &Site<'_>) -> Vec<String> {
    let buffers = s.passed.iter().filter(|(_, k)| *k == Passed::TaBstr);
    let rooms = buffers.map(|(n, _)| format!("h_{n}_room"));
    rooms.filter(|_| same_by(s) == SAME).collect()
}

/// `c` with each call through a binder that `emitted` gives a definition
/// written as the call of that definition.
pub(super) fn by_name(c: &Def, emitted: &[String]) -> Def {
    let mut c = c.clone();
    for n in emitted {
        let through = format!("Ext.{}.call ", short_name(n));
        c.body = c.body.replace(&through, &format!("{n} fuel "));
    }
    c
}

/// The place of the first call of `n` in `body`, by the longest name the
/// body calls it by.
fn first_call(body: &str, n: &str) -> Option<usize> {
    let mut name = n;
    loop {
        if let Some(at) = body.find(&format!("{name} fuel")) {
            return Some(at);
        }
        name = name.split_once('.')?.1;
    }
}

impl Sides {
    /// The theorems `own` of the functions `c_def` calls and those of the
    /// first selection's functions `emitted` it calls through binders
    /// ([`Sides::linked_summary`]), in the order of their first call in
    /// `named` ([`by_name`]). None where one of the latter has no theorem.
    pub(super) fn with_linked_steps(
        &self,
        own: Vec<Summary>,
        (c_def, named): (&Def, &Def),
        emitted: &[String],
    ) -> Option<Vec<Summary>> {
        let mut steps = own;
        for n in emitted {
            let d = self.other.as_ref()?.defs.get(n)?;
            steps.push(blocks::at_linked_calls(self.linked_summary(n)?, c_def, d)?);
        }
        let mut called: Vec<String> = crate::equiv::calls::callees(c_def, &self.c_defs);
        called.extend(emitted.iter().cloned());
        let place = |h: &Summary| {
            let n = called.iter().find(|n| h.is_of(n))?;
            first_call(&named.body, n)
        };
        steps.sort_by_key(|h| place(h).unwrap_or(usize::MAX));
        Some(steps)
    }
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn a_call_through_a_binder_is_one_by_name() {
        let text = "def f [Ext.g] (fuel : Nat) (p : Ptr) : M I64 := do\n  \
                    let t1 : Unit ← A.h fuel p\n  let t2 : I64 ← Ext.g.call p p\n  return t2\n";
        let c = crate::equiv::lean::parse(text);
        let c = c.first().expect("a definition");
        let named = by_name(c, &["M.U.g".to_owned()]);
        assert!(named.body.contains("let t2 : I64 ← M.U.g fuel p p"));
        // The places of the two calls, by the longest name the body has.
        let (h, g) = (
            first_call(&named.body, "B.A.h"),
            first_call(&named.body, "M.U.g"),
        );
        assert!(h.is_some() && h < g);
        assert_eq!(first_call(&named.body, "M.U.other"), None);
        // A binder left a variable stays a call through it.
        assert_eq!(by_name(c, &[]).body, c.body);
    }
}
