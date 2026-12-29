//! The loop rule of a search by calls ([`super::count()`],
//! [`crate::equiv::strloop::script`]), with its invariant.

use std::fmt::Write as _;

use super::start_memory;
use crate::equiv::loops::bstr_local;

/// The loop of a search by calls: an `int` counts from 0 by 1 up to
/// `len`, the locals are the copies of the `bstr` arguments `bstrs`
/// (never written), and the Rust loop is `r_loop` on `args` and the
/// count.
pub(crate) struct Count<'a> {
    /// The lines that name what the arguments' hypotheses hold.
    pub(crate) cases: &'a str,
    pub(crate) bstrs: &'a [&'a str],
    pub(crate) len: &'a str,
    pub(crate) args: &'a str,
    pub(crate) r_loop: &'a str,
}

impl Count<'_> {
    /// The script from the start: the cases, both sides run to the loop,
    /// the loop rule, and the rest.
    pub(crate) fn rule(&self) -> String {
        let Self {
            cases,
            bstrs,
            len,
            args,
            r_loop,
        } = self;
        let mut s = (*cases).to_owned();
        let _ = writeln!(s, "loop_intro [UNFOLD] ({len} + 1)\nloop_run");
        let data: Vec<String> = (0..bstrs.len()).map(|i| format!("d{i}")).collect();
        let sizes: Vec<String> = data.iter().map(|d| format!("{d}.size = 16")).collect();
        let locals: Vec<String> = bstrs
            .iter()
            .zip(&data)
            .map(|(n, d)| bstr_local(d, n, &format!("h_{n}_o"), &format!("s_{n}.val.length")))
            .collect();
        let state = "(b : Option Achates.I32 × Achates.I32) m'";
        let start = format!("Equiv.Unchanged {} m'", start_memory(bstrs.len()));
        let _ = write!(
            s,
            "loop_rule (rf := fun (i : Aeneas.Std.I32) => {r_loop} {args} i)\n  \
             (inv := fun {state} (i : Aeneas.Std.I32) => ∃ {}, {start} ∧ {} ∧ {} ∧ \
             b = (none, Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ {len})\n  \
             (post := fun {state} (y : Aeneas.Std.I32) => ∃ ({} : Array Achates.MByte) \
             (r : Option Achates.I32) (i : Aeneas.Std.I32), {start} ∧ b = (r, Equiv.Loop.cI32 i) ∧ \
             (r = some (Equiv.Loop.cI32 y) ∨ (r = none ∧ y = (-1)#i32)))\n  \
             (measure := fun i => {len} - i.val.toNat) (start := 0#i32)\n  \
             (eq := {r_loop}.eq_1) (out := y) [UNFOLD]\nloop_run",
            data.join(" "),
            sizes.join(" ∧ "),
            locals.join(" ∧ "),
            data.join(" "),
        );
        s
    }
}
