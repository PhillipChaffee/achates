//! The theorems of other functions that a goal written out whole calls
//! ([`Whole`]), as its text names them ([`Marks`](super::Marks)).

use std::collections::BTreeSet;

use super::super::{Def, Linked, Sides, calls, fill};
use super::{NEW_BLOCK_MODULE, RULES_MODULE, Whole, own_rules, rules_without};
use crate::equiv::blocks;
use crate::equiv::calls::Summary;
use crate::equiv::tree_map_add;

/// The theorems a proof calls, before its text names them.
pub(super) struct Steps {
    /// Those of this selection's functions, and of the first one's that
    /// stand under the same names.
    pub(super) own: Vec<Summary>,
    /// The names of those in `own` that the C side calls through a pointer, in
    /// the order of their first call (`@L0@`).
    pub(super) pointed: Vec<String>,
    /// The names of those in `own` that say where the view they return lies
    /// in the one they are given (`@V0.0@`).
    pub(super) tails: Vec<String>,
    /// Those of the functions of the first selection, each with its mark,
    /// where the text names one (`@E0@`, `@E0.0@`).
    pub(super) first: Vec<(String, Summary)>,
}

impl Sides {
    /// The theorems of the first selection's functions that `c_def` calls by
    /// their emitted definitions (`linked`), as this selection states them
    /// ([`Sides::linked_summary`]), in the order of their first call.
    fn first_selections(&self, c_def: &Def, linked: &Linked) -> Result<Vec<Summary>, String> {
        let other = self.other.as_ref().ok_or("no first selection")?;
        let mut called: Vec<(usize, &String)> = Vec::new();
        for n in &linked.emitted {
            let short = n.rsplit('.').next().unwrap_or(n);
            called.extend(
                c_def
                    .body
                    .find(&format!("Ext.{short}.call "))
                    .map(|i| (i, n)),
            );
        }
        called.sort_unstable();
        let summary = |n: &String| {
            let h = blocks::with_block(&self.linked_summary(n)?);
            blocks::at_linked_calls(h, c_def, other.defs.get(n)?)
        };
        called
            .into_iter()
            .map(|(_, n)| summary(n).ok_or_else(|| format!("no theorem of `{n}` to call")))
            .collect()
    }

    /// The theorems of the functions that `c_def` calls, for the goal `w`.
    pub(super) fn whole_steps(
        &self,
        w: &Whole,
        c_def: &Def,
        linked: &Linked,
    ) -> Result<Steps, String> {
        let mut own = if w.named_only {
            self.named_steps(w, c_def, linked)
        } else {
            self.all_steps(w, c_def, linked)
        };
        // The theorem of a copied string says which block the copy is in.
        if w.modules.iter().any(|(m, _)| *m == NEW_BLOCK_MODULE) {
            for n in &calls::callees(c_def, &self.c_defs) {
                let summary = self.summary(n, false);
                if let Some(new) = summary.and_then(|h| tree_map_add::with_new_block(&h)) {
                    own.iter_mut()
                        .filter(|h| h.is_of(n))
                        .for_each(|h| *h = new.clone());
                }
            }
        }
        // The script of a loop that fills an allocation, or of a callee that
        // writes a view through a pointer, stands here with the steps it was
        // made with.
        let brings = |h: &Summary| {
            ["\nfill_start", "\nslot_run"]
                .iter()
                .any(|s| h.tactic.contains(s))
        };
        let mut others = w.modules.to_vec();
        others.retain(|m| *m != fill::MODULE);
        let mut own: Vec<Summary> = own
            .into_iter()
            .map(|h| if brings(&h) { own_rules(h, &others) } else { h })
            .collect();
        let through = self.through_pointers(w, c_def, linked);
        let pointed = through.iter().map(|h| h.name.clone()).collect();
        own.extend(through);
        Ok(Steps {
            own,
            pointed,
            tails: Vec::new(),
            first: self.first_steps(w, c_def, linked)?,
        })
    }

    /// The theorems of the first selection's functions that the text of `w`
    /// names: those `c_def` calls, and those a function it calls does.
    fn first_steps(
        &self,
        w: &Whole,
        c_def: &Def,
        linked: &Linked,
    ) -> Result<Vec<(String, Summary)>, String> {
        let mut first = Vec::new();
        let mut take = |of: &str, d: &Def| -> Result<(), String> {
            if w.tactic.contains(&format!("@{of}0@")) {
                let steps = self.first_selections(d, linked)?;
                let marked = |(j, h)| (format!("{of}{j}"), h);
                first.extend(steps.into_iter().enumerate().map(marked));
            }
            Ok(())
        };
        for (i, n) in calls::callees(c_def, &self.c_defs).iter().enumerate() {
            if let Some(d) = self.c_defs.get(n) {
                take(&format!("E{i}."), d)?;
            }
        }
        take("E", c_def)?;
        Ok(first)
    }

    /// The theorems of all the functions `c_def` calls, and of those their
    /// proofs rest on.
    fn all_steps(&self, w: &Whole, c_def: &Def, linked: &Linked) -> Vec<Summary> {
        let mut summaries = self.imported_steps(c_def, w.adjacency);
        // A callee with instance arguments of its own, where the function's
        // are given the same definitions.
        let mut given = self.steps_of(c_def, w.adjacency, &linked.emitted);
        given.retain(|h| !summaries.iter().any(|s| s.name == h.name));
        self.by_module(c_def, w.adjacency, &mut given);
        summaries.extend(given);
        // The theorems those rest on too: made again here, they would all
        // be in memory at once.
        let deeper: Vec<String> = summaries
            .iter()
            .filter(|h| !h.tactic.starts_with("apply "))
            .flat_map(|h| self.emitted.keys().filter(|n| h.is_of(n)).cloned())
            .collect();
        self.named_by_module(&deeper, w.adjacency, &mut summaries);
        summaries
    }

    /// The theorems of the functions `c_def` calls, and of those they call,
    /// that the text of `w` names ([`super::Marks`]): of the first, as their own
    /// theorems state them.
    fn named_steps(&self, w: &Whole, c_def: &Def, linked: &Linked) -> Vec<Summary> {
        let named = |marks: &[String]| marks.iter().any(|m| w.tactic.contains(m));
        let mut summaries = Vec::new();
        // A callee's theorem may name the definition of a function that this
        // statement gives a term: the text says why the two are one.
        let mut known = linked.emitted.clone();
        known.extend(
            w.given
                .iter()
                .copied()
                .flatten()
                .map(|(c, _)| format!("{}.{c}", self.own.root)),
        );
        for (i, n) in calls::callees(c_def, &self.c_defs).iter().enumerate() {
            if named(&[format!("@S{i}@"), format!("@B{i}@")]) {
                summaries.extend(self.callee(n, w.adjacency, &known));
            }
            if named(&[format!("@S{i}."), format!("@V{i}.")])
                && let Some(d) = self.c_defs.get(n)
            {
                summaries.extend(self.named_below(w, (i, d), linked));
            }
        }
        self.by_module(c_def, w.adjacency, &mut summaries);
        summaries
    }

    /// Of the theorems of the functions that `d`, the `i`-th callee, calls,
    /// those that the text of `w` names.
    fn named_below(&self, w: &Whole, (i, d): (usize, &Def), linked: &Linked) -> Vec<Summary> {
        let named = |mark: String| w.tactic.contains(&mark);
        let mut steps = self.imported_steps(d, w.adjacency);
        let mut given = self.steps_of(d, w.adjacency, &linked.emitted);
        given.retain(|h| !steps.iter().any(|s| s.name == h.name));
        steps.extend(given);
        let mut below = Vec::new();
        for (j, n) in calls::callees(d, &self.c_defs).iter().enumerate() {
            let h = steps.iter().find(|h| h.is_of(n));
            if named(format!("@V{i}.{j}@")) {
                below.extend(h.map(blocks::with_block));
            } else if named(format!("@S{i}.{j}@")) {
                below.extend(h.cloned());
            }
        }
        below
    }

    /// The theorems of this selection's functions that `c_def` calls through a
    /// pointer, by their emitted definitions (`linked`), where the text of `w`
    /// names them, in the order of their first call.
    fn through_pointers(&self, w: &Whole, c_def: &Def, linked: &Linked) -> Vec<Summary> {
        if !w.tactic.contains("@L0@") {
            return Vec::new();
        }
        let root = format!("{}.", self.own.root);
        let mut called: Vec<(usize, &String)> = Vec::new();
        for n in &linked.emitted {
            let class = n.strip_prefix(&root).unwrap_or(n).replace('.', "_");
            called.extend(
                c_def
                    .body
                    .find(&format!("Ext.{class}.call"))
                    .map(|i| (i, n)),
            );
        }
        called.sort_unstable();
        let names: Vec<String> = called.into_iter().map(|(_, n)| n.clone()).collect();
        let step = |n: &String| self.callee(n, w.adjacency, &linked.emitted);
        let mut steps: Vec<Summary> = names.iter().filter_map(step).collect();
        self.named_by_module(&names, w.adjacency, &mut steps);
        steps
    }
}

impl Steps {
    /// The lines that state the theorems before the proof, with the modules
    /// they need in `imports`.
    pub(super) fn haves(self, imports: &mut BTreeSet<String>) -> String {
        let Self {
            mut own,
            tails,
            first,
            ..
        } = self;
        let mut first: Vec<Summary> = first.into_iter().map(|(_, h)| h).collect();
        for h in &mut first {
            let mut uses = BTreeSet::new();
            blocks::imports(&h.tactic, &mut uses);
            h.imports.extend(uses);
        }
        for h in own.iter().chain(&first) {
            imports.extend(h.imports.iter().cloned());
        }
        // The first selection proved these with none of the modules above.
        for h in first {
            let mut others: Vec<&str> = imports.iter().map(String::as_str).collect();
            others.retain(|m| h.imports.iter().all(|own| own != m));
            own.push(rules_without(h, &others));
        }
        let ruled = |h: &Summary| h.imports.iter().any(|m| m == RULES_MODULE.0);
        if own.iter().any(ruled) {
            imports.insert(RULES_MODULE.0.to_owned());
        }
        let have = |h: &Summary| match h.have(&[]) {
            text if tails.contains(&h.name) => fill::with_tail(&text),
            text => text,
        };
        own.iter().map(have).collect()
    }
}
