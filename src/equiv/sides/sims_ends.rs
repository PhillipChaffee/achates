//! A callee's theorem with where the view it leaves ends, for a caller
//! that keeps a pointer into its argument's bytes and tells from what is
//! left how far a callee moved on (`Equiv/SimEnds.lean`).
//!
//! `bstr_cut` returns a view that ends where its argument ended
//! (`Equiv.SameEnd`), and `bstr_eatstart` and `bstr_eatstart0` leave such a
//! view in the `struct bstr` at a pointer (`Equiv.ViewStays`). The scripts
//! that prove their theorems do not say so, and cannot; each has a
//! template here that proves the theorem with it, by steps. The templates
//! take a callee by its arguments and its operations, as those of `sims`
//! take a function. A callee of the loop template of `slotloop` proves the
//! fact with its own script.

use super::{Def, Passed, Sides, Site, Summary, Takes, Template, ops, script, with_end};
use crate::equiv::blocks::with_block;
use crate::equiv::calls;
use crate::equiv::sides::slotloop;

/// The module of the scripts' facts and tactics.
const MODULE: &str = "Equiv.SimEnds";

/// The templates: one drops bytes at the start of a view, one cuts a
/// prefix off the `struct bstr` at a pointer, and one hands a C string on
/// to that as a view.
pub(super) const TEMPLATES: [Template; 3] = [
    Template {
        module: MODULE,
        takes: Takes::Exact(
            &[Passed::Bstr, Passed::Scalar],
            "Mem.alloca Mem.alloca do Mem.storeAgg let if< Ptr.add Mem.load let set if< let set \
              Ptr.add Mem.load if> Ptr.add Mem.load let set Mem.undefine Mem.load Ptr.add \
              Mem.store Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg return Mem.popFrame pure",
        ),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[],
        tactic: cut,
    },
    Template {
        module: MODULE,
        takes: Takes::Exact(&[Passed::BstrRef, Passed::Bstr], EAT),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[],
        tactic: eat,
    },
    Template {
        module: MODULE,
        takes: Takes::Exact(&[Passed::BstrRef, Passed::CStr], "let let call call return"),
        layout: false,
        tails: false,
        texts: false,
        facts: with_block,
        unfolded: &[],
        tactic: hand_on,
    },
];

/// What the C side does that cuts a prefix off.
const EAT: &str = "Mem.alloca do let Mem.storeAgg Mem.loadAgg Mem.loadAgg call if return Mem.loadAgg Ptr.add \
    Mem.load call Mem.storeAgg return Mem.popFrame pure";

fn cut(s: &Site<'_>) -> Option<String> {
    let (p, n) = (s.param(0)?, s.param(1)?);
    let [] = s.callees else {
        return None;
    };
    Some(format!("sim_cut h_{p} s_{p} {n} port {}", s.rust))
}

fn eat(s: &Site<'_>) -> Option<String> {
    let (p, prefix) = (s.param(0)?, s.param(1)?);
    let [test, cut] = s.callees else {
        return None;
    };
    Some(format!(
        "sim_eat h_{p} prefix h_{prefix} test h_{} cut h_{} port {}",
        test.name, cut.name, s.rust
    ))
}

fn hand_on(s: &Site<'_>) -> Option<String> {
    let (p, prefix) = (s.param(0)?, s.param(1)?);
    let [view, eat] = s.callees else {
        return None;
    };
    Some(format!(
        "sim_eat0 h_{p} other h_{p}_{prefix} view h_{} eat h_{} port {}",
        view.name, eat.name, s.rust
    ))
}

/// How the parameters of `c` pass, as the binders of its theorem `h` say
/// it.
pub(super) fn passed(c: &Def, h: &Summary) -> Vec<(String, Passed)> {
    let relations = [
        ("IsBstr", Passed::Bstr),
        ("IsCStr", Passed::CStr),
        ("BstrIn", Passed::BstrRef),
        ("BstrSlot", Passed::BstrOut),
    ];
    let of = |p: &str| {
        relations
            .iter()
            .find(|(r, _)| {
                h.binders.contains(&format!("(h_{p} : Equiv.{r} m {p} "))
                    || h.binders.contains(&format!("(h_{p} : Equiv.{r} m {p})"))
            })
            .map_or(Passed::Scalar, |(_, k)| *k)
    };
    // The first parameter is the fuel.
    c.params
        .iter()
        .skip(1)
        .map(|(p, _)| (p.clone(), of(p)))
        .collect()
}

/// `h` with where its view ends, where its statement has such a view and
/// the fact is not there yet.
pub(super) fn ends(mut h: Summary, passed: &[(String, Passed)]) -> Option<Summary> {
    let (p, kind) = passed.first()?;
    let (view, end) = if *kind == Passed::Bstr {
        h = with_block(&h);
        (
            format!("Equiv.SameBlock [{p}] r)"),
            format!("Equiv.SameEnd {p} r)"),
        )
    } else {
        (
            format!("Equiv.BstrIn m' {p} y.2)"),
            format!("Equiv.ViewStays m m' {p})"),
        )
    };
    let whole = format!("{} ∧ {end}", view.strip_suffix(')')?);
    h.statement
        .contains(&view)
        .then(|| h.statement = h.statement.replacen(&view, &whole, 1))?;
    Some(h)
}

impl Sides {
    /// [`Sides::with_ends`] for each of `steps`, the theorems of functions
    /// `c` calls.
    pub(super) fn all_with_ends(
        &self,
        c: &Def,
        steps: &[Summary],
        given: &[String],
    ) -> Vec<Summary> {
        let called = calls::callees(c, &self.c_defs);
        steps
            .iter()
            .map(|h| {
                let short = format!(".{}", h.name);
                called
                    .iter()
                    .find(|n| n.ends_with(&short))
                    .map_or_else(|| h.clone(), |n| self.with_ends(n, h, given))
            })
            .collect()
    }

    /// The theorem `h` of the C function `n` with where the view it leaves
    /// ends, or `h` with where its views lie where it leaves none that
    /// this module knows. `given` is what the instance arguments of the
    /// caller's theorem are.
    fn with_ends(&self, n: &str, h: &Summary, given: &[String]) -> Summary {
        self.with_view_end(n, h, given)
            .unwrap_or_else(|| with_end(&slotloop::stays(h)))
    }

    /// `h` proved by one of [`TEMPLATES`]; none where no template takes
    /// it.
    fn with_view_end(&self, n: &str, h: &Summary, given: &[String]) -> Option<Summary> {
        let c = self.c_defs.get(n)?;
        let passed = passed(c, h);
        let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
        let ops = ops(&c.body);
        let t = TEMPLATES.iter().find(|t| t.takes.takes(&kinds, &ops))?;
        let steps: Vec<Summary> = calls::callees(c, &self.c_defs)
            .iter()
            .filter_map(|n| Some(self.with_ends(n, &self.callee(n, false, given)?, given)))
            .collect();
        calls::all_have_theorems(c, &steps, &self.c_defs, None).ok()?;
        let site = Site {
            passed: &passed,
            callees: &steps,
            unfolded: &[],
            rust: &h.rust,
            r_defs: &self.r_defs,
            tables: &self.structs.tables,
            init: &self.project.statics_init(),
            host: &[],
            contracts: &[],
            libc: &[],
            statics: &[],
            moved: self.moved(&h.rust),
            c_def: c,
            texts: &[],
            guess: None,
        };
        let mut out = ends(h.clone(), &passed)?;
        out.tactic = script(t, &site)?;
        out.merged = false;
        out.restated = None;
        out.imports = steps.iter().flat_map(|s| s.imports.clone()).collect();
        out.imports.push(t.module.to_owned());
        out.unfold
            .extend(steps.iter().flat_map(|s| s.unfold.clone()));
        Some(out)
    }
}
