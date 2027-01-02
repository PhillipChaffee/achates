//! A function of the first selection that this selection's C calls through
//! an instance binder given its emitted definition (`bstr_getline` calls
//! `bstr_splitchar` that way), as a step of the caller: the first
//! selection's theorem, stated again over this selection's copy of the
//! Rust function and proved by the first selection's own script after a
//! rewrite to its copy (the two are Aeneas's translations of the same
//! Rust function, equal by unfolding). Stated again, rather than applied,
//! it says where its views lie (`blocks::with_block`), which the first
//! selection's theorem does not.

use std::collections::BTreeSet;

use serde_json::Value;

use super::{Reach, Reached, Scripted, Sides, modules, short_name};
use crate::equiv::blocks;
use crate::equiv::calls::{self, Summary};
use crate::equiv::carry;
use crate::equiv::lean;
use crate::equiv::links::{LIBC, Linked};
use crate::equiv::project::Proof;
use crate::equiv::prove::Goal;
use crate::equiv::search::CLoop;
use crate::equiv::shape::Passed;
use crate::equiv::views;

/// The script of the first selection's theorem `name` in its module's
/// `text`: the lines of its proof, without their indent.
fn proof_script(text: &str, name: &str) -> Option<String> {
    let (_, after) = text.split_once(&format!("\ntheorem {name} "))?;
    let (_, proof) = after.split_once(" := by\n")?;
    let lines: Vec<&str> = proof
        .lines()
        .take_while(|l| l.starts_with("  "))
        .map(|l| l.get(2..).unwrap_or(l))
        .collect();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

/// The script of the first selection's theorem `p`, with the theorems it
/// hoisted named in full (they are in its module, under its namespace).
fn script_in_full(p: &Proof) -> Option<String> {
    let name = short_name(&p.theorem);
    let ns = p.theorem.strip_suffix(&format!(".{name}"))?;
    Some(proof_script(&p.text, name)?.replace(
        &format!("@{name}.callee_"),
        &format!("@{ns}.{name}.callee_"),
    ))
}

/// The tactic that proves the first selection's theorem `p` stated over
/// `ours`, this selection's copy of its Rust function: the rewrite to the
/// first selection's copy, then its script.
fn transported_tactic(p: &Proof, ours: &str) -> Option<String> {
    let script = script_in_full(p)?;
    Some(format!(
        "rw [show @{ours} = @{} by with_unfolding_all rfl]\n{script}",
        p.rust
    ))
}

/// The first selection's theorem `p` of a function with a libc callee
/// whose contract names types of the port's crate (`strtoll`'s struct):
/// the two translations of such a function are not equal by unfolding,
/// each has the type of its own crate. The theorem's text over this
/// selection's crate (`misc`), and its own script over it, given the
/// theorems it hoisted, whose functions are equal by unfolding.
fn over_here(p: &Proof, misc: &str) -> Option<(String, String)> {
    let root = p.rust.split('.').next()?;
    let here = |s: &str| {
        s.replace(&format!("{root}."), "\u{0}")
            .replace(
                &format!("{}\u{0}", misc.strip_suffix(root).unwrap_or_default()),
                "\u{0}",
            )
            .replace('\u{0}', &format!("{misc}."))
    };
    let name = short_name(&p.theorem);
    let hoisted = |l: &str| {
        let (h, of) = l.split_once(" := @")?;
        let (_, after) = p.text.split_once(&format!(
            "\ntheorem {} ",
            of.strip_prefix(&format!(
                "{}.",
                p.theorem.strip_suffix(name)?.trim_end_matches('.')
            ))?
        ))?;
        let (binders, statement) = after
            .split_once(" := by\n")?
            .0
            .split_once(" : Equiv.Equal ")?;
        Some(format!(
            "{h} : ∀ {}, Equiv.Equal {} := by\n  with_unfolding_all exact @{of}",
            here(binders),
            here(statement)
        ))
    };
    let script: Vec<String> = script_in_full(p)?
        .lines()
        .map(|l| hoisted(l).unwrap_or_else(|| here(l)))
        .collect();
    Some((here(&p.text), script.join("\n")))
}

/// Whether the theorem `p` takes a contract that names types of the port's
/// crate.
fn names_types(p: &Proof) -> bool {
    LIBC.iter()
        .any(|l| l.args.contains("{misc}") && p.text.contains(&format!(" : {} ", l.contract)))
}

/// For this selection's theorem that `transport` proves by applying the
/// first selection's theorem `p` of the same function: the tactic that
/// proves it stated again with more facts than `p` has
/// (`blocks::with_block`), the same rewrites then `p`'s own script; and
/// whether that script merges the branches (`equiv_tier2m`).
pub(super) fn restated(transport: &str, p: &Proof) -> Option<(String, bool)> {
    let rewrites = transport.strip_suffix(&format!("apply {} <;> assumption", p.theorem))?;
    let script = script_in_full(p)?;
    let merged = script.starts_with("equiv_tier2m ");
    Some((format!("{rewrites}{script}"), merged))
}

impl Sides {
    /// The parameters of the first selection's C function `lean_name`
    /// whose length its proved theorem bounds: the theorem a call through
    /// an instance binder takes as a step ([`Sides::linked_summary`]).
    pub(super) fn linked_bounds(&self, lean_name: &str) -> Vec<String> {
        self.proofs
            .iter()
            .find(|p| p.c == lean_name)
            .and_then(|p| {
                let start = format!("\ntheorem {} ", short_name(&p.theorem));
                let (_, after) = p.text.split_once(&start)?;
                let (binders, _) = after.split_once(" :\n    Equiv.Equal")?;
                Some(carry::bounded(binders))
            })
            .unwrap_or_default()
    }

    /// The Rust function to pair the C function `c_name` of `file` with,
    /// whose `status.json` entry is `e`: the naming rule's, the one that
    /// logs for it ([`crate::equiv::logged`]), or the one of its name in
    /// another module that ports the file ([`Self::elsewhere`]).
    pub(super) fn rust_of(&self, e: &Value, file: &str, c_name: &str) -> String {
        let rust = self.project.rust(file, c_name);
        let logs = e
            .get("lean")
            .and_then(Value::as_str)
            .and_then(|n| self.c_defs.get(n))
            .and_then(|c| crate::equiv::logged::partner(c, c_name, &rust, &self.r_defs));
        logs.map(str::to_owned)
            .or_else(|| self.elsewhere(file, c_name).map(|(f, _)| f))
            .unwrap_or(rust)
    }

    /// The Rust function of the C function `c_name` of `file` where the
    /// naming rule names none, with the rule that finds it
    /// ([`super::project::Project::rust_elsewhere`]).
    pub(super) fn elsewhere(&self, file: &str, c_name: &str) -> Option<(String, &'static str)> {
        if self.r_defs.contains_key(&self.project.rust(file, c_name)) {
            return None;
        }
        self.project.rust_elsewhere(file, c_name, &self.r_defs)
    }

    /// The rule that paired `rust` with the C function `c_name` of `file`,
    /// where the naming rule alone does not.
    pub(super) fn rule_of(&self, file: &str, c_name: &str, rust: &str) -> Option<&'static str> {
        self.elsewhere(file, c_name)
            .filter(|(f, _)| f == rust)
            .map(|(_, rule)| rule)
    }

    /// The theorem of `lean_name`, paired with `rust`, that the other
    /// selection's proof gives (`goal.transport`), as a step of a caller:
    /// stated again with more facts, it is proved by that selection's own
    /// script after the same rewrites. None for a goal without a
    /// transport.
    pub(super) fn transported(&self, lean_name: &str, rust: &str, goal: Goal) -> Option<Summary> {
        let t = goal.transport?;
        let Reached { c, r, .. } = self.reached(lean_name, rust);
        let restated = self
            .project
            .counterpart(&self.proofs, lean_name, rust)
            .and_then(|p| restated(&t, p));
        let mut s = Summary::of(&goal.name, &goal.text, t, self.unfold(&c, &r), rust)?;
        s.imports = goal.imports;
        if let Some((tactic, merged)) = restated {
            s.restated = Some(tactic);
            s.merged = merged;
        }
        Some(s)
    }

    /// The theorem of the emitted C function `lean_name`, to use as a
    /// step where a caller calls it ([`Sides::step_of`]), for a
    /// callee that gives its instance binders no value.
    pub(super) fn summary(&self, lean_name: &str, adjacency: bool) -> Option<Summary> {
        self.step_of(lean_name, adjacency, false)
    }

    /// [`Sides::summary`] for a callee whose C side gives instance binders
    /// values, emitted definitions of the other selection, where its
    /// theorem is this selection's own: the caller's theorem gives its
    /// binders the definitions `given`, those of the callee among them, so
    /// the caller's call names the values that the callee's theorem does.
    /// For a script that takes a callee by its theorem as stated
    /// (`Equiv/Sim.lean`).
    pub(super) fn given_summary(
        &self,
        lean_name: &str,
        adjacency: bool,
        given: &[String],
    ) -> Option<Summary> {
        let (row, _) = self.pair(self.emitted.get(lean_name)?);
        if row.linked.is_empty() || !row.linked.iter().all(|n| given.contains(n)) {
            return None;
        }
        self.step_of(lean_name, adjacency, true)
    }

    /// [`Sides::summary`] for a callee whose C side gives an instance
    /// binder a value, where its theorem is the other selection's: the
    /// rewrite to that selection's C side takes the binder's value with
    /// it, and the caller's call names the same value. For a script that
    /// takes a callee by its theorem as stated (`Equiv/Sim.lean`). With
    /// `adjacency`, the caller takes the layout's answers, and so may the
    /// callee.
    pub(super) fn linked_summary_of(&self, lean_name: &str, adjacency: bool) -> Option<Summary> {
        let (row, goal) = self.pair(self.emitted.get(lean_name)?);
        let (goal, reach) = goal?;
        let fits = reach.axioms.is_empty() && (adjacency || !row.adjacency) && !row.stated;
        if !fits || row.linked.is_empty() {
            return None;
        }
        self.transported(lean_name, &row.rust?, goal)
    }

    /// The step of the first selection's function `c`, its emitted C as
    /// a value of an instance binder: its proved theorem, stated over this
    /// selection's copy of the Rust function (see the module). None where
    /// it has no such theorem, or one that assumes the static objects,
    /// which are the first selection's.
    pub(super) fn linked_summary(&self, c: &str) -> Option<Summary> {
        let p = self
            .proofs
            .iter()
            .find(|p| p.c == c && !p.text.contains("StaticsReady"))?;
        let ours = format!("{}.{}", self.project.r_root, p.rust);
        if !self.r_defs.contains_key(&ours) {
            return None;
        }
        let (text, tactic) = if names_types(p) {
            over_here(p, &self.project.misc_crate())?
        } else {
            let text = p
                .text
                .replace(&format!("({} ", p.rust), &format!("({ours} "));
            (text, transported_tactic(p, &ours)?)
        };
        // What it reaches stays folded in the caller: the first
        // selection's C, and this selection's copy of the Rust side.
        let other = self.other.as_ref()?;
        let mut unfold: BTreeSet<String> = lean::reach(&other.defs, c, &[]);
        unfold.extend(lean::reach(
            &self.r_defs,
            &ours,
            &[self.project.r_root.as_str()],
        ));
        let mut s = Summary::of(
            short_name(&p.theorem),
            &text,
            tactic,
            unfold.into_iter().collect(),
            &ours,
        )?;
        // Its module, for the theorems it hoisted, and the modules of
        // steps its script uses.
        s.imports.push(p.module.clone());
        s.imports.extend(
            p.text
                .lines()
                .filter_map(|l| l.strip_prefix("import "))
                .filter(|m| modules::SHAPE_MODULES.contains(m))
                .map(str::to_owned),
        );
        Some(s)
    }

    /// The script of a theorem whose C side calls functions of the first
    /// selection through instance binders given their emitted definitions,
    /// and no libc callee or callee left a variable: each such callee's
    /// theorem ([`Sides::linked_summary`]) and each of this selection's
    /// callees' are steps ([`calls::run`]).
    pub(super) fn linked_script(
        &self,
        c_def: &lean::Def,
        rust: &str,
        passed: &[(String, Passed)],
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let only_emitted = linked.binders.is_empty()
            && linked.libc.is_empty()
            && linked.host.is_empty()
            && !linked.stated
            && !linked.adjacency
            && !linked.emitted.is_empty();
        // A loop in a callee is behind the callee's theorem, a step here
        // as in the first selection (`mp_split_proto` calls `mp_is_url`
        // and `bstr_split_tok`); the C function's own loop is not.
        let own_loop = c_def.recursive() || c_def.body.contains("Fuel.mk");
        if !only_emitted || !reach.axioms.is_empty() || own_loop {
            return None;
        }
        let mut summaries = self.summaries(c_def);
        calls::all_have_theorems(c_def, &summaries, &self.c_defs, None).ok()?;
        for name in &linked.emitted {
            let d = self.other.as_ref()?.defs.get(name)?;
            summaries.push(blocks::at_linked_calls(
                self.linked_summary(name)?,
                c_def,
                d,
            )?);
        }
        let statics = self.statics(c_def);
        let script = calls::run(&summaries, passed, &statics, rust);
        let loops = self.linked_loops(&linked.emitted);
        let script = views::adjust_linked(script, c_def, passed, &self.c_defs, &loops);
        let mut s = Scripted::of(script, &summaries);
        s.folded.extend(statics);
        reach.c_loop = CLoop::Template;
        Some(s)
    }

    /// The short names of the first selection's functions `emitted` that
    /// reach a loop there: the C side calls them as `Ext.<name>.call`.
    fn linked_loops<'a>(&self, emitted: &'a [String]) -> Vec<&'a str> {
        let Some(other) = self.other.as_ref() else {
            return Vec::new();
        };
        emitted
            .iter()
            .filter(|n| {
                lean::reach(&other.defs, n, &[])
                    .iter()
                    .filter_map(|r| other.defs.get(r))
                    .any(|d| d.recursive() || d.body.contains("Fuel.mk"))
            })
            .map(|n| short_name(n))
            .collect()
    }

    /// The first selection's proof modules among `imports`: their text
    /// enters the theorem's key, as a transported theorem's does.
    pub(super) fn add_proofs(&self, imports: &BTreeSet<String>, sources: &mut String) {
        for p in self.proofs.iter().filter(|p| imports.contains(&p.module)) {
            *sources = crate::equiv::sha256::hex(format!("{sources}\n{}", p.text).as_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "namespace Equiv.Gen\n\n\
        theorem f.callee_g (m : M) : Equiv.Equal (fun r m' y => Q) (fun fuel => C.g fuel) m \
        (r.g) := by\n  tier_g\n\n\
        /-- `C.f` and `rmpv_misc.m.f`. Shape: x. -/\n\
        theorem f (m : M) (s : S) :\n    Equiv.Equal (fun r m' y => P)\n      \
        (fun fuel => C.f fuel s) m\n      (rmpv_misc.m.f s) := by\n  \
        have h_g := @f.callee_g\n  step_one\n  all_goals step_two\n\n\
        /-- info: axioms -/\n#print axioms Equiv.Gen.f\n";

    fn proof() -> Proof {
        Proof {
            theorem: "Equiv.Gen.f".to_owned(),
            c: "C.f".to_owned(),
            rust: "rmpv_misc.m.f".to_owned(),
            module: "Equiv.Proved.f".to_owned(),
            text: TEXT.to_owned(),
        }
    }

    #[test]
    fn the_script_is_the_main_theorems_and_stops_at_its_end() {
        assert_eq!(
            proof_script(TEXT, "f").as_deref(),
            Some("have h_g := @f.callee_g\nstep_one\nall_goals step_two")
        );
        assert_eq!(proof_script(TEXT, "f.callee_g").as_deref(), Some("tier_g"));
        assert!(proof_script(TEXT, "h").is_none());
    }

    #[test]
    fn the_tactic_rewrites_to_the_first_selections_copy_and_names_its_hoisted_theorems() {
        let t = transported_tactic(&proof(), "rmpv_stream.rmpv_misc.m.f").unwrap_or_default();
        assert_eq!(
            t,
            "rw [show @rmpv_stream.rmpv_misc.m.f = @rmpv_misc.m.f by with_unfolding_all rfl]\n\
             have h_g := @Equiv.Gen.f.callee_g\nstep_one\nall_goals step_two"
        );
        // Restated over the copy, the statement names it.
        let text = TEXT.replace("(rmpv_misc.m.f ", "(rmpv_stream.rmpv_misc.m.f ");
        let s = Summary::of("f", &text, t, Vec::new(), "rmpv_stream.rmpv_misc.m.f");
        assert!(s.is_some_and(|s| s.statement.contains("(rmpv_stream.rmpv_misc.m.f s)")));
    }

    #[test]
    fn a_theorem_stated_again_keeps_the_rewrites_and_takes_the_first_selections_script() {
        let transport = "rw [show @S.f = @C.f by with_unfolding_all rfl,\n  \
                         show @rmpv_stream.rmpv_misc.m.f = @rmpv_misc.m.f by with_unfolding_all rfl]\n\
                         apply Equiv.Gen.f <;> assumption";
        let (t, merged) = restated(transport, &proof()).unwrap_or_default();
        assert_eq!(
            t,
            "rw [show @S.f = @C.f by with_unfolding_all rfl,\n  \
             show @rmpv_stream.rmpv_misc.m.f = @rmpv_misc.m.f by with_unfolding_all rfl]\n\
             have h_g := @Equiv.Gen.f.callee_g\nstep_one\nall_goals step_two"
        );
        assert!(!merged);
        let p = Proof {
            text: TEXT.replace("  have h_g", "  equiv_tier2m [g]\n  have h_g"),
            ..proof()
        };
        assert!(restated(transport, &p).is_some_and(|(_, merged)| merged));
        // A script that does not end by applying `p` is not this one.
        assert!(restated("rw [h]\napply Equiv.Gen.g <;> assumption", &p).is_none());
    }
}
