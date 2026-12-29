//! The theorems of a function that frees a struct and each struct its
//! backend keeps, and of the closing functions that call it back
//! ([`closing`]): which the selection has, their definitions among the
//! relations, their statements and their goals.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use super::chains::params;
use super::{Def, Linked, Reached, Row, Sides, cache, lean, links, sha256};
use crate::equiv::callbacks;
use crate::equiv::chain::{self, Cycle, Host, Link, Wrapper};
use crate::equiv::closing::proof::{self, Steps};
use crate::equiv::closing::{self, Arm, Closing, Keeps, Leaf};
use crate::equiv::dispatch::{self, Member, Target};
use crate::equiv::prove::{Goal, STEP_BUDGET};
use crate::equiv::search::{CLoop, Given, Reach};
use crate::equiv::shape::StructArg;
use crate::equiv::structs::{Port, Record, Relation};

/// A struct a member of which holds functions the port names by variants,
/// with what relates it to the port's.
pub(super) struct Dispatching<'a> {
    pub(super) record: &'a Record,
    /// Its relation, as a module states it and as a statement takes it, and
    /// its Rust type as the port's text names it.
    pub(super) rel: Relation,
    pub(super) arg: StructArg,
    pub(super) rust: String,
    /// What its member stands for.
    pub(super) member: Member,
}

/// What the selection's structs are related by: their layouts, the emitted
/// functions a pointer may name, and the port.
pub(super) struct Around<'a> {
    pub(super) records: &'a BTreeMap<String, Record>,
    pub(super) targets: &'a BTreeMap<String, Target>,
    pub(super) port: &'a Port<'a>,
}

impl Sides {
    /// The cycles of calls through each struct of `hosts`, and the
    /// functions that free one with each its backend keeps.
    pub(super) fn close_cycles(
        &self,
        hosts: &[Dispatching<'_>],
        around: &Around<'_>,
    ) -> (Vec<Cycle>, Vec<Closing>) {
        let (mut cycles, mut closings) = (Vec::new(), Vec::new());
        for s in hosts {
            let wrappers = self.wrappers(around.records, s.record, &s.rust, around.port);
            let host = self.host(&s.rel, &s.arg, &s.record.tag);
            let holders = Self::holders(s.record, &s.rust, around.port);
            cycles.extend(self.cycles(&s.member, &host, &wrappers, &holders, around.targets));
            closings.extend(self.closings(s, around, &host));
        }
        (cycles, closings)
    }

    /// The freeing functions of the struct `s`, whose host in a chain is
    /// `host`: each paired C function of the struct alone that calls the
    /// function its member holds and frees the struct, whose Rust
    /// counterpart takes an `Option` of the Rust struct and does the same,
    /// where each function the member may hold frees no struct and runs on a
    /// backend with a predicate, or calls the freeing function back on those
    /// its own record keeps.
    fn closings(&self, s: &Dispatching<'_>, around: &Around<'_>, host: &Host) -> Vec<Closing> {
        let one = std::slice::from_ref(&s.member);
        self.c_defs
            .values()
            .filter(|d| closing::frees(&d.body) && params(d) == ["Ptr"])
            .filter(|d| !dispatch::dispatched(one, &[d.body.as_str()]).is_empty())
            .filter_map(|d| self.closing(d, s, around, host))
            .collect()
    }

    /// The closing the C function `d` is, if it is one.
    fn closing(
        &self,
        d: &Def,
        s: &Dispatching<'_>,
        around: &Around<'_>,
        host: &Host,
    ) -> Option<Closing> {
        let theorem = self.theorems.get(&d.name)?;
        let m = &s.member;
        let arms: Vec<Arm> = m
            .variants
            .iter()
            .map(|(variant, key)| self.arm(d, s, around, (variant, key)))
            .collect::<Option<_>>()?;
        let links: Vec<Link> = arms
            .iter()
            .filter_map(|a| match a {
                Arm::Keeper(l, _) => Some(l.as_ref().clone()),
                Arm::Leaf(_) => None,
            })
            .collect();
        let slot = links.first()?.wrapper.slot;
        let (_, _, rust) = self.names_of(self.emitted.get(&d.name)?)?;
        let theirs: Vec<&str> = arms
            .iter()
            .map(|a| match a {
                Arm::Keeper(l, _) => l.rust.as_str(),
                Arm::Leaf(l) => l.rust.as_str(),
            })
            .collect();
        let port = closing::port_side(self.r_defs.get(&rust)?, &s.rust, &theirs, around.port)?;
        let (map, byte) = dispatch::map_at(&s.rel, &m.field)?;
        let ns = self.project.namespace();
        Some(Closing {
            cycle: Cycle {
                dispatcher: d.name.clone(),
                theorem: theorem.clone(),
                member: m.clone(),
                host: host.clone(),
                chain: format!("{ns}.Chain_{theorem}"),
                links,
                held: Vec::new(),
            },
            rust,
            arms,
            map: format!("{ns}.{map}"),
            byte,
            slot,
            port,
        })
    }

    /// What the function the variant `variant` stands for (`key`, as
    /// `Ptr.fn` names it) does, where `d` is the freeing function; none for
    /// one of neither kind.
    fn arm(
        &self,
        d: &Def,
        s: &Dispatching<'_>,
        around: &Around<'_>,
        (variant, key): (&str, &str),
    ) -> Option<Arm> {
        let t = around.targets.get(key)?;
        let w = self.c_defs.get(&t.lean)?;
        let (_, _, rust) = self.names_of(self.emitted.get(&t.lean)?)?;
        let ps = params(w);
        if ps != ["Ptr"] {
            return None;
        }
        if !lean::reach(&self.c_defs, &w.name, &[]).contains(&d.name) {
            return Some(Arm::Leaf(Leaf {
                variant: variant.to_owned(),
                c: t.lean.clone(),
                rust,
                backend: s.arg.backends.get(&t.stem)?.clone(),
                ends: w.body.contains(closing::ENDS),
            }));
        }
        let (wrapper, keeps) = kept(s, around, &t.stem, &rust)?;
        let class = links::binders(d)
            .into_iter()
            .find(|c| self.own.classes.get(c).is_some_and(|k| k == key))?;
        let link = Link {
            variant: variant.to_owned(),
            class,
            c: t.lean.clone(),
            rust,
            ty: format!("{} → {}", ps.join(" → "), w.ret),
            arity: ps.len(),
            wrapper,
        };
        Some(Arm::Keeper(Box::new(link), keeps))
    }

    /// The module of the closings' definitions, if there are any.
    fn closings_text(&self) -> Option<String> {
        (!self.closings.is_empty()).then(|| {
            let imports = [
                self.project.structs_module(),
                closing::FREES_WORLD.to_owned(),
                closing::CONTEXT.0.to_owned(),
                closing::WRAPS.to_owned(),
            ];
            closing::module(&imports, &self.project.namespace(), &self.closings)
        })
    }

    /// Writes the module of the closings' definitions, or removes one a run
    /// before wrote when there are none now.
    pub(in crate::equiv) fn write_closings(&self) -> Result<()> {
        let file = self.project.closing_file();
        match self.closings_text() {
            Some(text) => {
                if let Some(dir) = file.parent() {
                    std::fs::create_dir_all(dir)?;
                }
                std::fs::write(&file, text)?;
            }
            None if file.exists() => std::fs::remove_file(&file)?,
            None => {}
        }
        Ok(())
    }

    /// The module of the closings' definitions, imported where the text
    /// `text` of a statement names one, and what it depends on, in the
    /// theorem's sources.
    pub(super) fn add_closings(
        &self,
        text: &str,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        if self.closings.iter().any(|c| c.named_in(text)) {
            imports.insert(self.project.closing_module());
            let own = self.closing_modules(&[]);
            *sources = sha256::hex(format!("{sources}\n{own}").as_bytes());
        }
    }

    /// The text of the closings' definitions and of the library's modules
    /// they and their proofs use, with the callees' proofs `imports` names.
    fn closing_modules(&self, imports: &[String]) -> String {
        let read = |f: &std::path::Path| crate::fsx::read_to_string(f).unwrap_or_default();
        let mut text = self.structs_text().unwrap_or_default();
        text.push_str(&self.closings_text().unwrap_or_default());
        for f in closing::FILES {
            text.push_str(&read(&self.project.lake_dir.join(f)));
        }
        for name in imports.iter().filter_map(|m| self.proved_name(m)) {
            let path = self.project.proved_dir().join(format!("{name}.lean"));
            text.push_str(&read(&path));
        }
        text
    }

    /// The closing the C function `lean_name` is part of, and its own link
    /// where it is one that calls the freeing function back.
    fn closing_of(&self, lean_name: &str) -> Option<(&Closing, Option<(&Link, &Keeps)>)> {
        self.closings.iter().find_map(|c| {
            if c.cycle.dispatcher == lean_name {
                Some((c, None))
            } else {
                c.keeper(lean_name).map(|k| (c, Some(k)))
            }
        })
    }

    /// The statement of the C function `lean_name`'s theorem, named `thm`,
    /// when it is part of a closing, before the binders of its contracts.
    fn closing_text(&self, lean_name: &str, thm: &str) -> Option<String> {
        let (c, link) = self.closing_of(lean_name)?;
        let arg = self.struct_arg(lean_name)?;
        Some(match link {
            None => c.free_text(thm, &arg),
            Some((l, _)) => c.keeper_text(thm, l, &arg),
        })
    }

    /// The statement [`Self::closing_text`] gives for a caller's contract,
    /// with the relation it is about.
    pub(super) fn closing_stated(
        &self,
        lean_name: &str,
        name: &str,
    ) -> Option<(String, Vec<String>)> {
        let (c, _) = self.closing_of(lean_name)?;
        Some((
            self.closing_text(lean_name, name)?,
            vec![c.cycle.host.rel.clone()],
        ))
    }

    /// The one parameter of the C function `lean_name` past the fuel.
    fn struct_arg(&self, lean_name: &str) -> Option<String> {
        let d = self.c_defs.get(lean_name)?;
        let mut own = d.params.iter().filter(|(n, _)| n != "fuel");
        match (own.next(), own.next()) {
            (Some((n, _)), None) => Some(n.clone()),
            _ => None,
        }
    }

    /// The C function `lean_name` is part of a closing.
    pub(super) fn closes(&self, lean_name: &str) -> bool {
        self.closing_of(lean_name).is_some()
    }

    /// The goal of the C function `c_def` of a closing ([`Self::closes`]),
    /// whose values are `linked`, and what its row says.
    pub(super) fn closing_pair(
        &self,
        thm: &str,
        c_def: &Def,
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Option<(Goal, Reach)> {
        let (c, link) = self.closing_of(&c_def.name)?;
        match self.closing_goal(thm, c, link, c_def, linked) {
            Ok((goal, closed)) => {
                let arg = self.struct_arg(&c_def.name).unwrap_or_default();
                "generated".clone_into(&mut row.status);
                row.theorem = Some(thm.to_owned());
                row.shape = Some(closing::shape(link.is_none()));
                row.preconditions = c.preconditions(&arg, link.map(|(l, _)| l));
                row.contracts = closed.contracts;
                row.linked = closed.emitted;
                row.stated = closed.stated;
                let reach = Reach {
                    given: Given::Chain,
                    c_loop: match reached.reach.c_loop {
                        CLoop::None => CLoop::None,
                        _ => CLoop::Template,
                    },
                    ..reached.reach.clone()
                };
                Some((goal, reach))
            }
            Err(why) => {
                row.status = format!("no template yet: {why}");
                None
            }
        }
    }

    /// The goal of the C function `c_def` of the closing `c`, named `thm`,
    /// with its values closed; or why it has none.
    fn closing_goal(
        &self,
        thm: &str,
        c: &Closing,
        link: Option<(&Link, &Keeps)>,
        c_def: &Def,
        linked: &Linked,
    ) -> Result<(Goal, Linked), String> {
        let (steps, imports) = self.closing_steps(c)?;
        let arg = self
            .struct_arg(&c_def.name)
            .filter(|a| proof::takes(a))
            .ok_or("the closing steps do not take its parameter")?;
        let text = self
            .closing_text(&c_def.name, thm)
            .ok_or("no closing statement")?;
        let mut linked = linked.clone();
        callbacks::settle(&mut linked, c.takes_callbacks())?;
        let closed = chain::close(&linked, &links::binders(c_def), &c.cycle, thm)
            .ok_or("its values do not close the cycle")?;
        let script = match link {
            None => steps.free_script(thm, &arg),
            Some((l, k)) => steps.keeper_script(thm, l, k, &arg),
        };
        let mut goal = Goal {
            name: thm.to_owned(),
            text: links::apply(&text, &c_def.name, &closed),
            unfold: Vec::new(),
            sources: String::new(),
            script: Some(script),
            transport: None,
            imports,
            prelude: None,
            aux: Some(steps.aux(thm, STEP_BUDGET)),
        };
        if let Some(missing) = steps.unbound(&goal.text) {
            return Err(format!(
                "the closing steps take `{missing}`, which it does not"
            ));
        }
        goal.sources = self.closing_sources(c, &goal);
        Ok((goal, closed))
    }

    /// The steps of the closing `c`, and the modules its proofs import; or
    /// why there are none: a closing function that keeps no struct has no
    /// theorem proved as it is stated now.
    fn closing_steps(&self, c: &Closing) -> Result<(Steps, Vec<String>), String> {
        let d = self
            .c_defs
            .get(&c.cycle.dispatcher)
            .ok_or("no freeing function")?;
        let (linked, classes) = self
            .linked_as(&d.name, c.takes_callbacks())
            .ok_or("the freeing function's callees have no values")?;
        let heads = chain::link_heads(&c.cycle, &|w| self.linked_as(w, c.takes_callbacks()))
            .ok_or("a closing function's callees have no values")?;
        let mut imports = BTreeSet::from([
            closing::MODULE.to_owned(),
            dispatch::MODULE.to_owned(),
            self.project.structs_module(),
            self.project.closing_module(),
        ]);
        let mut leaves = BTreeMap::new();
        for l in c.leaves() {
            let (goal, _) = self
                .emitted
                .get(&l.c)
                .and_then(|e| self.pair(e).1)
                .ok_or_else(|| format!("`{}` has no theorem", l.c))?;
            let module = self
                .proved_module(&goal)
                .ok_or_else(|| format!("the theorem of `{}` is not proved", l.c))?;
            imports.insert(module);
            let arg = self.struct_arg(&l.c).unwrap_or_default();
            leaves.insert(l.c.clone(), (goal.text, arg));
        }
        let steps = Steps::new(c, &linked, &classes, &heads, &leaves)
            .ok_or("the closing steps do not take a callee's theorem")?;
        Ok((steps, imports.into_iter().collect()))
    }

    /// The digest of what the proof of `goal` depends on: the relations, the
    /// modules of the steps, the callees' proofs, and what each function of
    /// the closing `c` reaches on both sides.
    fn closing_sources(&self, c: &Closing, goal: &Goal) -> String {
        let mut text = self.closing_modules(&goal.imports);
        let mut c_side = vec![c.cycle.dispatcher.as_str()];
        let mut r_side = vec![c.rust.as_str()];
        for a in &c.arms {
            let (c_fn, rust) = match a {
                Arm::Keeper(l, _) => (&l.c, &l.rust),
                Arm::Leaf(l) => (&l.c, &l.rust),
            };
            c_side.push(c_fn);
            r_side.push(rust);
        }
        let dtor = format!("{}.{}", self.project.c_root, closing::DTOR);
        c_side.push(&dtor);
        for (defs, names) in [(&self.c_defs, c_side), (&self.r_defs, r_side)] {
            let all: BTreeSet<String> = names
                .iter()
                .flat_map(|n| lean::reach(defs, n, &[self.project.r_root.as_str()]))
                .collect();
            text.push_str(&cache::defs_digest(defs, &all));
        }
        sha256::hex(text.as_bytes())
    }
}

/// How a record of the file `stem` keeps structs of the kind of `s`, whose
/// closing function's Rust one is `rust`.
fn kept(
    s: &Dispatching<'_>,
    around: &Around<'_>,
    stem: &str,
    rust: &str,
) -> Option<(Wrapper, Keeps)> {
    around
        .records
        .values()
        .filter(|r| r.owner.as_deref() == Some(stem))
        .find_map(|own| {
            chain::wrapper(own, s.record, &s.rust, around.port, None)
                .map(|w| (w, Keeps::One))
                .or_else(|| closing::array(own, s.record, &s.rust, around.port, rust))
        })
}
