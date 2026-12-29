//! A theorem proved by another selection's theorem of the same function:
//! both sides' definitions are rewritten to that selection's, which they
//! equal by unfolding, and its theorem then closes the goal.

use std::fmt::Write as _;

use super::{Linked, Sides};
use crate::equiv::project::Proof;

impl Sides {
    /// The first selection's theorem of the C function `c` paired with
    /// `rust`, if it has one, with the script that proves this
    /// selection's theorem by it.
    pub(super) fn transport(
        &self,
        c: &str,
        rust: &str,
        linked: &Linked,
        args: &str,
    ) -> Option<(String, &Proof)> {
        let p = self.project.counterpart(&self.proofs, c, rust)?;
        let script = if linked.head == c && linked.rust.is_empty() {
            transport_script(c, rust, p)
        } else {
            transport_linked(rust, p, args, linked, &self.project.r_root)
        };
        Some((script, p))
    }
}

/// The proof of a theorem by another selection's theorem of the same
/// function (`p`): both sides' definitions are rewritten to that
/// selection's, which they equal by unfolding (the same C emitted twice,
/// and Aeneas's two translations of the same Rust function), and its
/// theorem then closes the goal.
fn transport_script(c: &str, rust: &str, p: &Proof) -> String {
    format!(
        "rw [show @{c} = @{} by with_unfolding_all rfl,\n  \
         show @{rust} = @{} by with_unfolding_all rfl]\napply {} <;> assumption",
        p.c, p.rust, p.theorem
    )
}

/// [`transport_script`] for a statement whose C side gives values to
/// instance binders (`linked`): the C side is equal to the other
/// selection's applied to the same arguments (`args`) by unfolding, and
/// the contracts that name this selection's copy of a Rust function are
/// rewritten to name the other's, as its theorem states them.
fn transport_linked(rust: &str, p: &Proof, args: &str, linked: &Linked, r_root: &str) -> String {
    let mut s = format!(
        "rw [show @{rust} = @{} by with_unfolding_all rfl]\n",
        p.rust
    );
    for (h, f) in &linked.rust {
        if let Some(other) = f.strip_prefix(&format!("{r_root}.")) {
            let _ = writeln!(
                s,
                "rw [show @{f} = @{other} by with_unfolding_all rfl] at {h}"
            );
        }
    }
    let _ = write!(
        s,
        "refine Equiv.equal_c_congr (c' := fun fuel => {} fuel{args}) (by with_unfolding_all rfl) ?_\n\
         apply {} <;> assumption",
        p.c, p.theorem
    );
    s
}
