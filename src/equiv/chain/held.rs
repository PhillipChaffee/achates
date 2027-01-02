//! The end of a chain that holds an object of the outside world.
//!
//! `stream_lavf.c`'s `priv` is an `AVIOContext`, a struct in the program's
//! memory that libavformat keeps its state in: a call on it may change its
//! bytes. The struct whose member is such a backend's function wraps none,
//! and the calls may write the object's bytes beside the struct's own. So
//! the chain has a constructor of its own for it, which lists both, and a
//! step that takes the world's contract where a link's step takes the
//! inner call.

use std::fmt::Write as _;

use super::{Chain, Cycle};
use crate::equiv::structs::{self, Port, Record};
use crate::equiv::world::Handle;

/// Where a host struct keeps the object of the outside world a backend
/// holds, and the port its handle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Holder {
    /// The stem of the backend's file (`stream_lavf`).
    pub(crate) stem: String,
    /// The port's variant that keeps the handle, by its full name, and the
    /// Rust field of the host that holds it.
    pub(crate) ctor: String,
    pub(crate) field: String,
    /// The Rust type of the handle, by its full name.
    pub(crate) handle: String,
    /// The byte of the host's member that points to the object, and the
    /// object's size, as the library names it.
    pub(crate) slot: u64,
    pub(crate) size: String,
}

/// The holder the backend `h` is of the struct `host`, whose Rust struct is
/// `host_ty`; none where the port keeps no handle.
pub(crate) fn holder(h: &Handle, host: &Record, host_ty: &str, port: &Port<'_>) -> Option<Holder> {
    let (en, var, slot, field) = structs::slot(host, h.member, host_ty, h.ty, port).ok()?;
    Some(Holder {
        stem: h.stem.to_owned(),
        ctor: format!("{}.{en}.{var}", port.root),
        field,
        handle: format!("{}.{}", port.root, h.ty),
        slot,
        size: h.size.to_owned(),
    })
}

/// A variant of a member whose C function asks one function of the outside
/// world about the object its struct holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Held {
    /// The variant of the member's enum (`LavfGetSize`).
    pub(crate) variant: String,
    /// The C function and its Rust one, by their full names.
    pub(crate) c: String,
    pub(crate) rust: String,
    /// The hypothesis that states the contract of the world's function.
    pub(crate) contract: String,
    pub(crate) holder: Holder,
}

/// The hypothesis of the one function of the outside world a C function
/// whose instance binders are `classes` calls; none where it is not one.
pub(crate) fn contract(classes: &[String]) -> Option<String> {
    match classes {
        [one] => Some(format!("contract_{}", one.strip_prefix("Ext.")?)),
        _ => None,
    }
}

impl Cycle {
    /// What the predicate's documentation says of the structs that hold an
    /// object of the outside world.
    pub(super) fn held_words(&self) -> String {
        let mut s = String::new();
        for h in &self.held {
            let _ = write!(
                s,
                " One whose\n`{}` is `{}.c`'s holds an object of the outside world, whose bytes\n\
                 (`{}`) the calls may write too: they are apart from the struct and what\n\
                 that points to.",
                self.member.field, h.holder.stem, h.holder.size
            );
        }
        s
    }

    /// The predicate's constructors for the structs that hold an object of
    /// the outside world; `name` applies the predicate to the names and the
    /// memory.
    pub(super) fn held_constructors(&self, name: &str) -> String {
        let mut s = String::new();
        for h in &self.held {
            let (o, rt) = (&h.holder, &self.host.rust);
            let _ = write!(
                s,
                "  | {} {{p : Achates.Ptr}} {{v : {rt}}} {{q : Achates.Ptr}} {{k : {}}} :\n      \
                 v.{} = .{} →\n      v.{} = {} k →\n      \
                 Equiv.FieldIs m p {} Achates.Ptr q →\n      names q k.id →\n      \
                 (∀ r ∈ [(q, {size})], {} m p v r.1 r.2) →\n      \
                 {name} p v [(p, {}), (q, {size})]\n",
                o.stem,
                o.handle,
                self.member.field,
                h.variant,
                o.field,
                o.ctor,
                o.slot,
                self.host.apart,
                self.host.size,
                size = o.size,
            );
        }
        s
    }
}

impl Chain {
    /// The step at a struct that holds an object of the outside world.
    pub(super) fn held_step(&self, prefix: &str, budget: &str, h: &Held) -> String {
        let (a, c, o) = (&self.parts.arg, &self.cycle, &h.holder);
        let mut hyps = format!(
            "({a} : Achates.Ptr) (v_{a} : {}) (q : Achates.Ptr) (k : {}) \
             (hg : v_{a}.{} = .{}) (hpriv : v_{a}.{} = {} k) \
             (hq : Equiv.FieldIs m {a} {} Achates.Ptr q) (hk : names q k.id) \
             (ha : ∀ r ∈ [(q, {})], {} m {a} v_{a} r.1 r.2) (h_{a} : {} m {a} v_{a})",
            c.host.rust,
            o.handle,
            c.member.field,
            h.variant,
            o.field,
            o.ctor,
            o.slot,
            o.size,
            c.host.apart,
            c.host.rel
        );
        if let Some(own) = &c.host.own {
            let _ = write!(hyps, " (h_{a}_own : {own} m {a} v_{a})");
        }
        let mut script = format!(
            "have h_inner := fun ⟪(⟫h : H⟪) (h_sees : sees m.world h)⟫ => {} m h q k⟪ h_sees⟫ hk\n  \
             keep_rels\n  keep_apart",
            h.contract
        );
        script.push_str(&self.opened(&h.rust));
        let mut unfold = vec![h.c.clone(), c.host.rel.clone(), c.host.apart.clone()];
        unfold.extend(c.host.unfold.iter().cloned());
        let _ = write!(
            script,
            "\n  equiv_struct [{prefix}.cyc, {}]",
            unfold.join(", ")
        );
        format!(
            "{budget}/-- The step of `{prefix}.chain` at a {named} whose `{f}` is `{stem}.c`'s, which\n\
             holds the object of the outside world at `q`: what the world's function does is\n\
             `h_inner`. -/\n\
             theorem {prefix}.chain_{stem} {} {hyps} (fuel : Nat){} :\n    \
             Equiv.Equal {}\n      (fun _ => {}) m\n      ({}) := by\n  {script}\n",
            self.binders(),
            self.state().0,
            self.post(&format!("[({a}, {}), (q, {})]", c.host.size, o.size), a),
            self.disp(prefix, "fuel", a),
            self.rust_on(&format!("v_{a}")),
            named = c.host.named,
            f = c.member.field,
            stem = o.stem,
        )
    }

    /// The induction's cases of the structs that hold an object of the
    /// outside world.
    pub(super) fn held_cases(&self, prefix: &str) -> String {
        let a = &self.parts.arg;
        let own = self.own_arg();
        let h = self.state().1;
        let mut s = String::new();
        for x in &self.cycle.held {
            let _ = write!(
                s,
                "  | {stem} hg hpriv hq hk ha =>\n    \
                 intro h_{a}{own} fuel hf{h}\n    \
                 exact {prefix}.chain_{stem} {} _ _ _ _ hg hpriv hq hk ha h_{a}{own} fuel{h}\n",
                self.args(),
                stem = x.holder.stem,
            );
        }
        s
    }
}

/// What the hypotheses in words say of the structs that hold an object of
/// the outside world.
pub(super) fn words(cycle: &Cycle) -> String {
    let mut s = String::new();
    for h in &cycle.held {
        let _ = write!(
            s,
            "; one of a backend of `{}.c` holds an object of the outside world, whose bytes \
             (`{}`) share none with the struct or what its members point to, and the call may \
             write them too",
            h.holder.stem, h.holder.size
        );
    }
    s
}

#[cfg(test)]
#[path = "held_tests.rs"]
mod tests;
