//! The theorems of a cycle a struct's wrapping backends make ([`chain`]):
//! which cycles the selection has, and the goals of their dispatcher and
//! wrapping backends.

use std::collections::BTreeMap;

use super::{Def, Linked, Row, Sides, cache, lean, search, sha256, shape, short_name};
use crate::equiv::chain::held::{self, Held, Holder};
use crate::equiv::chain::{self, Chain, Cycle, Host, Link, Wrapper};
use crate::equiv::dispatch::{Member, Target};
use crate::equiv::prove::{Goal, STEP_BUDGET};
use crate::equiv::search::{Given, Reach};
use crate::equiv::structs::{Port, Record, Relation};
use crate::equiv::{links, ring};

impl Sides {
    /// The wrappers among the backends of the struct `host`, whose Rust
    /// struct is `rt`, by the stem of their file.
    pub(super) fn wrappers(
        &self,
        records: &BTreeMap<String, Record>,
        host: &Record,
        rt: &str,
        port: &Port<'_>,
    ) -> BTreeMap<String, Wrapper> {
        let ns = self.project.namespace();
        records
            .values()
            .filter(|r| r.owner.is_some())
            .filter_map(|own| {
                let name = format!("Rel_{}", own.key());
                let rel = self
                    .relations
                    .iter()
                    .find(|r| r.name == name)
                    .map(|r| (format!("{ns}.{}", r.name), format!("{ns}.{}", r.apart)));
                let w = chain::wrapper(own, host, rt, port, rel)?;
                Some((w.stem.clone(), w))
            })
            .collect()
    }

    /// The backends that hold an object of the outside world, of the struct
    /// `host`, whose Rust struct is `rt`, by the stem of their file.
    pub(super) fn holders(host: &Record, rt: &str, port: &Port<'_>) -> BTreeMap<String, Holder> {
        crate::equiv::world::HANDLES
            .iter()
            .filter_map(|h| held::holder(h, host, rt, port))
            .map(|h| (h.stem.clone(), h))
            .collect()
    }

    /// The variants of the member `m` whose C function asks one function of
    /// the outside world about the object its struct holds (one of
    /// `holders`).
    fn held(
        &self,
        m: &Member,
        holders: &BTreeMap<String, Holder>,
        targets: &BTreeMap<String, Target>,
    ) -> Vec<Held> {
        m.variants
            .iter()
            .filter_map(|(variant, key)| {
                let t = targets.get(key)?;
                let (_, _, rust) = self.names_of(self.emitted.get(&t.lean)?)?;
                Some(Held {
                    variant: variant.clone(),
                    c: t.lean.clone(),
                    rust,
                    contract: held::contract(&links::binders(self.c_defs.get(&t.lean)?))?,
                    holder: holders.get(&t.stem)?.clone(),
                })
            })
            .collect()
    }

    /// The cycles the member `m` of the struct `host` makes: for each
    /// paired C function of the struct alone that calls through the
    /// member, the variants whose C function wraps (one of `wrappers`) and
    /// calls that function back, on the inner struct alone. Each function
    /// of a cycle takes the struct as its Rust counterpart takes the Rust
    /// struct (not an `Option` of it).
    pub(super) fn cycles(
        &self,
        m: &Member,
        host: &Host,
        wrappers: &BTreeMap<String, Wrapper>,
        holders: &BTreeMap<String, Holder>,
        targets: &BTreeMap<String, Target>,
    ) -> Vec<Cycle> {
        let ns = self.project.namespace();
        let mut out = Vec::new();
        let one = std::slice::from_ref(m);
        for d in self.c_defs.values() {
            let Some(theorem) = self.theorems.get(&d.name) else {
                continue;
            };
            if crate::equiv::dispatch::dispatched(one, &[d.body.as_str()]).is_empty()
                || params(d).len() != 1
                || !self.takes_host(&d.name, host)
            {
                continue;
            }
            let classes = links::binders(d);
            let links: Vec<Link> = m
                .variants
                .iter()
                .filter_map(|(variant, key)| {
                    let t = targets.get(key)?;
                    let wrapper = wrappers.get(&t.stem)?.clone();
                    let w = self.c_defs.get(&t.lean)?;
                    let ps = params(w);
                    let calls = lean::reach(&self.c_defs, &w.name, &[]).contains(&d.name);
                    if ps.len() != 1 || !calls || !self.takes_host(&w.name, host) {
                        return None;
                    }
                    let class = classes
                        .iter()
                        .find(|c| self.own.classes.get(*c) == Some(key))?
                        .clone();
                    let (_, _, rust) = self.names_of(self.emitted.get(&t.lean)?)?;
                    Some(Link {
                        variant: variant.clone(),
                        class,
                        c: t.lean.clone(),
                        rust,
                        ty: format!("{} → {}", ps.join(" → "), w.ret),
                        arity: ps.len(),
                        wrapper,
                    })
                })
                .collect();
            if links.is_empty() {
                continue;
            }
            out.push(Cycle {
                dispatcher: d.name.clone(),
                chain: format!("{ns}.Chain_{theorem}"),
                theorem: theorem.clone(),
                member: m.clone(),
                host: host.clone(),
                links,
                held: self.held(m, holders, targets),
            });
        }
        out
    }

    /// The Rust counterpart of the C function `lean_name` takes the Rust
    /// struct of `host` itself.
    fn takes_host(&self, lean_name: &str, host: &Host) -> bool {
        let root = &self.project.r_root;
        self.emitted
            .get(lean_name)
            .and_then(|e| self.names_of(e))
            .and_then(|(_, _, rust)| self.r_defs.get(&rust))
            .is_some_and(|r| {
                r.params
                    .iter()
                    .any(|(_, t)| format!("{root}.{t}") == host.rust)
            })
    }

    /// The host of a chain: the `struct tag` whose relation is `rel`, as a
    /// statement takes it (`arg`).
    pub(super) fn host(&self, rel: &Relation, arg: &shape::StructArg, tag: &str) -> Host {
        let ns = self.project.namespace();
        Host {
            rel: arg.rel.clone(),
            apart: arg.apart.clone(),
            own: arg.own.clone(),
            rust: arg.rust.clone(),
            size: arg.size,
            unfold: rel
                .maps
                .keys()
                .map(|k| format!("{ns}.{k}"))
                .chain(ring::unfold(&rel.text))
                .collect(),
            named: format!("`struct {tag}`"),
        }
    }

    /// The predicate of each cycle, as a relation of the module of the
    /// relations.
    pub(super) fn chain_relations(&self) -> Vec<Relation> {
        self.cycles
            .iter()
            .map(|c| Relation {
                name: short_name(&c.chain).to_owned(),
                apart: String::new(),
                own: None,
                text: c.predicate(),
                maps: BTreeMap::new(),
                size: 0,
            })
            .collect()
    }

    /// The goal of `c_def` (`goal`, made as for any theorem from the
    /// statement `st` and the values `linked`), or, when `c_def` is the
    /// dispatcher or a wrapping backend of a cycle, the goal about the
    /// chain instead, whose proof is the chain's. A goal made for another
    /// theorem's proof stays as it is.
    pub(super) fn chained(
        &self,
        c_def: &Def,
        st: &shape::Statement,
        linked: &Linked,
        goal: (Goal, Reach),
        row: &mut Row,
    ) -> (Goal, Reach) {
        let (g, mut reach) = goal;
        if self.in_callee.get() {
            return (g, reach);
        }
        let made = self
            .cycles
            .iter()
            .find(|c| c.dispatcher == c_def.name)
            .map_or_else(
                || {
                    self.cycles
                        .iter()
                        .find_map(|c| Some((c, c.link(&c_def.name)?)))
                        .and_then(|(c, l)| self.link_goal(c, l, c_def, st, linked, &g))
                },
                |c| self.dispatcher_goal(c, c_def, st, linked, &g),
            );
        let Some((goal, closed, preconditions)) = made else {
            return (g, reach);
        };
        reach.given = Given::Chain;
        row.contracts.clone_from(&closed.contracts);
        row.linked.clone_from(&closed.emitted);
        row.stated = closed.stated;
        row.preconditions = preconditions;
        (goal, reach)
    }

    /// The values of the instance binders of the C function `lean_name`,
    /// as its own theorem links them, and their classes; `callbacks`: its
    /// statement takes the clients' callbacks.
    pub(super) fn linked_as(&self, lean_name: &str, callbacks: bool) -> Option<chain::LinkedOf> {
        let def = self.c_defs.get(lean_name)?;
        let (_, _, rust) = self.names_of(self.emitted.get(lean_name)?)?;
        let r_def = self.r_defs.get(&rust)?;
        let reached = self.reached(lean_name, &rust);
        let world = self.methods(r_def, &reached.r);
        let mut linked = self.link(def, world).ok()?;
        super::super::callbacks::settle(&mut linked, callbacks).ok()?;
        Some((linked, links::binders(def)))
    }

    /// The dispatcher's chain, from its own goal `g` (the plain one), its
    /// statement `st` and values `linked`.
    fn chain_of(
        &self,
        c: &Cycle,
        c_def: &Def,
        st: &shape::Statement,
        linked: &Linked,
        g: &Goal,
    ) -> Option<Chain> {
        let prelude = g.prelude.clone().unwrap_or_default();
        let once: Vec<String> = prelude
            .lines()
            .filter_map(|l| l.strip_prefix("try unfold "))
            .map(str::to_owned)
            .collect();
        let gone: Vec<&str> = c
            .links
            .iter()
            .flat_map(|l| [l.c.as_str(), l.rust.as_str()])
            .collect();
        let unfold: Vec<&str> = g
            .unfold
            .iter()
            .map(String::as_str)
            .filter(|n| !gone.contains(n))
            .collect();
        let tactic = search::tiers()
            .get(search::STRUCT)?
            .tactic
            .replace("UNFOLD", &unfold.join(", "));
        let leaf = if prelude.is_empty() {
            tactic
        } else {
            format!("{prelude}\n{tactic}")
        };
        let heads = chain::link_heads(c, &|w| self.linked_as(w, false))?;
        let classes = links::binders(c_def);
        let mut ch = Chain::new(c, &st.text, linked, &classes, &heads, leaf, once)?;
        ch.imports.clone_from(&g.imports);
        ch.sources.clone_from(&g.sources);
        Some(ch)
    }

    /// The dispatcher's goal about the chain, with its values closed, its
    /// hypotheses in words and its cycle; none for a shape the chain does
    /// not take.
    fn dispatcher_goal(
        &self,
        c: &Cycle,
        c_def: &Def,
        st: &shape::Statement,
        linked: &Linked,
        g: &Goal,
    ) -> Option<(Goal, Linked, Vec<String>)> {
        let ch = self.chain_of(c, c_def, st, linked, g)?;
        self.chains
            .borrow_mut()
            .insert(c.dispatcher.clone(), ch.clone());
        let arg = ch.parts.arg.clone();
        let text = chain::dispatcher_text(&st.text, c, &arg)?;
        let closed = chain::close(linked, &links::binders(c_def), c, &g.name)?;
        let mut pre: Vec<String> = st
            .preconditions
            .iter()
            .filter(|p| !p.contains(&format!("`{}`", c.member.pred)))
            .cloned()
            .collect();
        pre.extend(chain::preconditions(c, &arg, None));
        let script = ch.dispatcher_script(&g.name);
        let goal = self.chain_goal(&ch, g, &text, c_def, &closed, script);
        Some((goal, closed, pre))
    }

    /// A wrapping backend's goal about the chain at its struct, whose
    /// member holds the link `l`'s C function.
    fn link_goal(
        &self,
        c: &Cycle,
        l: &Link,
        c_def: &Def,
        st: &shape::Statement,
        linked: &Linked,
        g: &Goal,
    ) -> Option<(Goal, Linked, Vec<String>)> {
        let ch = self.dispatcher_chain(c)?;
        let arg = ch.parts.arg.clone();
        let text = chain::link_text(&st.text, c, l, &arg)?;
        let closed = chain::close(linked, &links::binders(c_def), c, &g.name)?;
        let mut pre: Vec<String> = st
            .preconditions
            .iter()
            .map(|p| {
                p.split_once(shape::RUNS_ON)
                    .map_or_else(|| p.clone(), |(head, _)| head.to_owned())
            })
            .collect();
        pre.extend(chain::preconditions(c, &arg, Some(l)));
        let script = ch.link_script(&g.name, l)?;
        let mut goal = self.chain_goal(&ch, g, &text, c_def, &closed, script);
        if !ch.takes(&goal.text) {
            return None;
        }
        for i in &ch.imports {
            if !goal.imports.contains(i) {
                goal.imports.push(i.clone());
            }
        }
        goal.sources = sha256::hex(format!("{}\n{}", goal.sources, ch.sources).as_bytes());
        Some((goal, closed, pre))
    }

    /// The dispatcher's chain of `c`, as the dispatcher's own goal makes
    /// it: made once, for the first theorem that asks.
    fn dispatcher_chain(&self, c: &Cycle) -> Option<Chain> {
        if let Some(ch) = self.chains.borrow().get(&c.dispatcher) {
            return Some(ch.clone());
        }
        let _ = self.pair(self.emitted.get(&c.dispatcher)?);
        self.chains.borrow().get(&c.dispatcher).cloned()
    }

    /// The goal of a theorem of the chain `ch`, from its plain goal `g`:
    /// the statement `text` with the values `closed`, proved by `script`
    /// after the chain's steps under its own name. Its sources take in the
    /// steps' module and what each link's two functions reach.
    fn chain_goal(
        &self,
        ch: &Chain,
        g: &Goal,
        text: &str,
        c_def: &Def,
        closed: &Linked,
        script: String,
    ) -> Goal {
        let path = self.project.lake_dir.join(chain::MODULE_FILE);
        let mut module = crate::fsx::read_to_string(&path).unwrap_or_default();
        for l in &ch.cycle.links {
            for (defs, name) in [(&self.c_defs, &l.c), (&self.r_defs, &l.rust)] {
                module.push_str(&cache::defs_digest(defs, &lean::reach(defs, name, &[])));
            }
        }
        let mut imports = g.imports.clone();
        if !imports.iter().any(|i| i == chain::MODULE) {
            imports.push(chain::MODULE.to_owned());
        }
        Goal {
            name: g.name.clone(),
            text: links::apply(text, &c_def.name, closed),
            unfold: g.unfold.clone(),
            sources: sha256::hex(format!("{}\n{module}", g.sources).as_bytes()),
            script: Some(script),
            transport: None,
            imports,
            prelude: None,
            aux: Some(ch.aux(&g.name, STEP_BUDGET)),
        }
    }
}

/// The types of a C definition's parameters past the fuel.
pub(super) fn params(d: &Def) -> Vec<String> {
    d.params
        .iter()
        .filter(|(n, _)| n != "fuel")
        .map(|(_, t)| t.clone())
        .collect()
}
