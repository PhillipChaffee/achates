//! The parts of a theorem whose C side calls through a struct's function
//! pointer ([`dispatch`]): the hypothesis of the backends its statement
//! takes, and the steps its proof starts with.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde_json::Value;

use super::{
    Def, Goal, Linked, Port, Record, Relation, Sides, lean, search, sha256, shape, structs, world,
};
use crate::equiv::dispatch::{self, Member, Target};
use crate::equiv::shape::BackendArg;
use crate::equiv::world::Takes;
use crate::equiv::{callbacks, stated};

/// The steps a proof through a function pointer starts with, and what
/// goes with them.
pub(super) struct Plan {
    pub(super) prelude: String,
    /// What the proof leaves folded: what only the callees with a theorem
    /// reach, and the backends' relations, which those theorems take
    /// folded.
    pub(super) folded: BTreeSet<String>,
    /// The modules the callees' proofs import, and the steps' own.
    pub(super) imports: BTreeSet<String>,
    /// The theorem's sources, with the steps' module.
    pub(super) sources: String,
}

impl Sides {
    /// The C function each of the names `addressed` (`Ptr.fn "<name>"`)
    /// stands for, as a variant of a map of function pointers does.
    pub(super) fn targets(&self, addressed: &BTreeSet<String>) -> BTreeMap<String, Target> {
        let mut out = BTreeMap::new();
        for key in addressed {
            let full = format!("{}.{key}", self.project.c_root);
            let dotted = format!(".{key}");
            let found = self.c_defs.keys().find(|n| **n == full);
            let Some(lean) = found.or_else(|| self.c_defs.keys().find(|n| n.ends_with(&dotted)))
            else {
                continue;
            };
            let file = self.emitted.get(lean).and_then(|e| e.get("file"));
            let Some(file) = file.and_then(Value::as_str) else {
                continue;
            };
            let base = file.rsplit('/').next().unwrap_or(file);
            // Its own body: what it reaches includes every backend's
            // function a map of function pointers names.
            let unknown = self
                .c_defs
                .get(lean)
                .is_some_and(|d| dispatch::calls_unknown(&d.body));
            let stem = base.strip_suffix(".c").unwrap_or(base).to_owned();
            let lean = lean.clone();
            out.insert(
                key.clone(),
                Target {
                    lean,
                    stem,
                    unknown,
                },
            );
        }
        out
    }

    /// Adds to `st` the backends of each struct argument whose function
    /// `c_def`, or a function of its own file it calls (which its proof
    /// unfolds), calls through the pointer ([`dispatch::require`]).
    /// Without them the statement is false where it reaches the call: the
    /// member may hold a client's callback, which the C model cannot run,
    /// and each backend reads its own record. Its proof takes its callees'
    /// theorems only for a call in its own body ([`Self::plan`]).
    pub(super) fn require_backends(&self, st: &mut shape::Statement, c_def: &Def) {
        let reached = lean::reach(&self.c_defs, &c_def.name, &[]);
        let bodies: Vec<&str> = reached
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .map(|d| d.body.as_str())
            .chain([c_def.body.as_str()])
            .collect();
        let used = dispatch::dispatched(&self.dispatch, &bodies);
        for (pred, why) in dispatch::require(&mut st.text, &used) {
            if !st.relations.contains(&pred) {
                st.relations.push(pred);
            }
            st.preconditions.push(why);
        }
    }

    /// The steps the proof of `c_def`'s theorem starts with, where its
    /// statement takes the backends of a member (in `relations`) that its
    /// own body or a linked callee's statement calls through: the
    /// theorems of the callees that have one (proved in the last search),
    /// and the recursive definitions the port `rust` reaches before any
    /// callee. A member only a callee it unfolds calls through gives
    /// none: the port may hand that call another stream than its own
    /// (`stream_read_more` takes the ring out of it), which the callees'
    /// theorems do not relate. `linked` gives the callees' values;
    /// `sources` is the theorem's digest so far.
    pub(super) fn plan(
        &self,
        c_def: &Def,
        rust: &str,
        linked: &Linked,
        relations: &[String],
        sources: &str,
    ) -> Option<Plan> {
        let own = dispatch::dispatched(&self.dispatch, &[c_def.body.as_str()]);
        let used: Vec<&Member> = self
            .dispatch
            .iter()
            .filter(|d| relations.contains(&d.pred))
            .filter(|d| own.contains(d) || linked.relations.contains(&d.pred))
            .collect();
        if used.is_empty() {
            return None;
        }
        let mut haves = Vec::new();
        let mut imports = BTreeSet::from([dispatch::MODULE.to_owned()]);
        let (mut stop_c, mut stop_r, mut theirs) =
            (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
        // A callee's own goal states no theorem of its callees in turn.
        let nested = self.in_callee.replace(true);
        let callees: BTreeSet<&String> = used.iter().flat_map(|d| &d.callees).collect();
        // A function it calls by name is a step too where its theorem is
        // proved as stated (`stream_drop_buffers` under
        // `stream_seek_unbuffered`): imported, its proof is not run again.
        let direct = crate::equiv::calls::callees(c_def, &self.c_defs);
        let direct = direct
            .iter()
            .filter(|c| !callees.contains(c))
            .map(|c| (c, true));
        let steps = callees.iter().map(|c| (*c, false)).chain(direct);
        for (c, imported_only) in steps.filter(|_| !nested) {
            let Some((have, more, r)) = self.callee_have(c, imported_only) else {
                continue;
            };
            haves.push(have);
            imports.extend(more);
            let reached = self.reached(c, &r);
            theirs.extend(self.unfold(&reached.c, &reached.r));
            stop_c.insert(c.clone());
            stop_r.insert(r);
        }
        self.in_callee.set(nested);
        // What the theorem reaches itself, through no callee with a
        // theorem: the port's own, and every callee given its definition.
        let stated: BTreeSet<&str> = linked.rust.iter().map(|(_, f)| f.as_str()).collect();
        let stop = |n: &str| stop_r.contains(n) || stated.contains(n);
        let prefixes = [self.project.r_root.as_str()];
        let own_r = lean::reach_until(&self.r_defs, rust, &prefixes, &stop);
        let mut own = lean::reach_until(&self.c_defs, &c_def.name, &[], &|n| stop_c.contains(n));
        for e in linked.emitted.iter().filter(|e| !stop_c.contains(*e)) {
            own.extend(self.linked_reach(e));
        }
        own.extend(own_r.iter().cloned());
        own.retain(|n| !stop_c.contains(n) && !stop(n));
        let mut folded: BTreeSet<String> = theirs.difference(&own).cloned().collect();
        folded.extend(used.iter().flat_map(|d| d.folded.iter().cloned()));
        let once = self.unfold_once(rust, &own_r, &stop);
        let path = self.project.lake_dir.join(dispatch::MODULE_FILE);
        let mut text = crate::fsx::read_to_string(&path).unwrap_or_default();
        for name in imports.iter().filter_map(|m| self.proved_name(m)) {
            let path = self.project.proved_dir().join(format!("{name}.lean"));
            text.push_str(&crate::fsx::read_to_string(&path).unwrap_or_default());
        }
        Some(Plan {
            prelude: dispatch::prelude(&haves, &once),
            folded,
            imports,
            sources: sha256::hex(format!("{sources}\n{text}").as_bytes()),
        })
    }

    /// The theorem of the emitted C function `c`, proved in the last
    /// search, as its caller's script states and proves it, with the
    /// modules its proof imports and its Rust function; with
    /// `imported_only`, only where its module states it as now.
    pub(super) fn callee_have(
        &self,
        c: &str,
        imported_only: bool,
    ) -> Option<(String, Vec<String>, String)> {
        let (row, goal) = self.pair(self.emitted.get(c)?);
        let ((g, _), rust) = (goal?, row.rust?);
        let tier = search::tiers()
            .into_iter()
            .nth(*self.proved.get(&g.name)?)?;
        // Proved as it is stated now: its module, not its proof again.
        if let Some(module) = self.proved_module(&g) {
            let ns = self.project.namespace();
            let have = format!("have h_{} := @{ns}.{}\n", g.name, g.name);
            return Some((have, vec![module], rust));
        }
        if imported_only {
            return None;
        }
        let own_script = ["SCRIPT", "TRANSPORT"]
            .iter()
            .any(|s| tier.tactic.contains(s));
        if g.prelude.is_some() || own_script {
            return None;
        }
        let tactic = tier.tactic.replace("UNFOLD", &g.unfold.join(", "));
        Some((dispatch::have(&g.name, &g.text, &tactic)?, g.imports, rust))
    }

    /// The module the last search wrote of this selection's proof of
    /// `g`, if that proof states `g` as `g` is stated now: a caller that
    /// imports it uses the theorem without proving it again. The module
    /// states the contracts `g` states as its callees' theorems by their
    /// definitions ([`stated`]).
    pub(super) fn proved_module(&self, g: &Goal) -> Option<String> {
        let path = self.project.proved_dir().join(format!("{}.lean", g.name));
        let proved = std::fs::read_to_string(path).ok()?;
        let text = stated::split(&g.name, &g.text).map_or_else(|| g.text.clone(), |s| s.0);
        stated_alike(&g.name, &proved, &text).then(|| self.project.module(&g.name))
    }

    /// The theorem whose module `module` is, if it is one of this
    /// selection's proved modules.
    pub(super) fn proved_name<'a>(&self, module: &'a str) -> Option<&'a str> {
        module.strip_prefix(&format!("{}.Proved.", self.project.proved_lib()))
    }

    /// What the emitted C function `name` of either selection reaches.
    fn linked_reach(&self, name: &str) -> BTreeSet<String> {
        [Some(&self.own), self.other.as_ref()]
            .into_iter()
            .flatten()
            .find(|l| l.defs.contains_key(name))
            .map(|l| lean::reach(&l.defs, name, &[]))
            .unwrap_or_default()
    }

    /// The recursive definitions of `own_r`, which the port `rust` reaches
    /// through no `stop`, in the order the port reaches them: `rust` first
    /// where it is one. The struct tier unfolds none of them by itself.
    fn unfold_once(
        &self,
        rust: &str,
        own_r: &BTreeSet<String>,
        stop: &dyn Fn(&str) -> bool,
    ) -> Vec<String> {
        let rec = |n: &str| {
            self.r_defs
                .get(n)
                .is_some_and(|d| d.recursive() && !d.axiom)
        };
        let wanted: BTreeSet<&str> = own_r
            .iter()
            .map(String::as_str)
            .filter(|n| *n != rust && !stop(n) && rec(n))
            .collect();
        let mut out: Vec<String> = Vec::new();
        if rec(rust) {
            out.push(rust.to_owned());
        }
        let prefixes = [self.project.r_root.as_str()];
        let mut queue = VecDeque::from([rust.to_owned()]);
        while let Some(x) = queue.pop_front() {
            let next = lean::reach_until(&self.r_defs, &x, &prefixes, &|n| {
                wanted.contains(n) || stop(n)
            });
            for n in next {
                if wanted.contains(n.as_str()) && !out.contains(&n) {
                    out.push(n.clone());
                    queue.push_back(n);
                }
            }
        }
        out
    }
}

/// The backends the struct `rt` at `host` can run on, by the port's
/// module of each: each file's own record that a variant of the port holds
/// (`records`), each object of the world a backend keeps
/// (`world::HANDLES`), and each client's registration a backend keeps
/// (`callbacks::CLIENTS`). The relations they need are added to `relations`,
/// once each; `ns` is the namespace they are written in.
pub(super) fn backends(
    records: &BTreeMap<String, Record>,
    host: &Record,
    rt: &str,
    port: &Port<'_>,
    ns: &str,
    relations: &mut Vec<Relation>,
) -> BTreeMap<String, BackendArg> {
    let mut add = |rel: Relation| {
        if !relations.iter().any(|r| r.name == rel.name) {
            relations.push(rel);
        }
    };
    let mut out = BTreeMap::new();
    for own in records.values().filter(|r| r.owner.is_some()) {
        let Some(payload) = structs::payload(own) else {
            continue;
        };
        let Ok(mut rel) = structs::relation(own, &payload, port) else {
            continue;
        };
        let Ok(b) = structs::backend(own, &rel, host, rt, port) else {
            continue;
        };
        let stem = own.owner.clone().unwrap_or_default();
        let matchers = matchers(port, &stem, rt, &b.field);
        let (pred, field) = (format!("{ns}.{}", b.name), b.field);
        let rel_name = Some(format!("{ns}.{}", rel.name));
        out.insert(
            stem,
            BackendArg {
                pred,
                rel: rel_name,
                takes: None,
                field,
                variant: b.variant,
                matchers,
            },
        );
        rel.text.push('\n');
        rel.text.push_str(&b.text);
        add(rel);
    }
    for h in world::HANDLES {
        let Ok(b) = structs::handle_backend(h, host, rt, port) else {
            continue;
        };
        let matchers = matchers(port, h.stem, rt, &b.field);
        let (pred, field) = (format!("{ns}.{}", b.name), b.field);
        out.insert(
            h.stem.to_owned(),
            BackendArg {
                pred,
                rel: None,
                takes: Some(Takes::Names),
                field,
                variant: b.variant,
                matchers,
            },
        );
        let (name, text, maps) = (b.name, b.text, BTreeMap::new());
        add(Relation {
            name,
            apart: String::new(),
            own: None,
            text,
            maps,
            size: 0,
        });
    }
    for c in callbacks::CLIENTS {
        let Ok(b) = callbacks::client_backend(c, host, rt, port) else {
            continue;
        };
        let matchers = matchers(port, c.stem, rt, &b.field);
        let (pred, field) = (format!("{ns}.{}", b.name), b.field);
        out.insert(
            c.stem.to_owned(),
            BackendArg {
                pred,
                rel: Some(callbacks::CB_INFO_AT.to_owned()),
                takes: Some(Takes::Callbacks),
                field,
                variant: b.variant,
                matchers,
            },
        );
        let (name, text, maps) = (b.name, b.text, BTreeMap::new());
        add(Relation {
            name,
            apart: String::new(),
            own: None,
            text,
            maps,
            size: 0,
        });
    }
    out
}

/// The functions of the port's module `stem` that take the struct `rt`
/// first and match on its `field`, as the port names them in a call.
fn matchers(port: &Port<'_>, stem: &str, rt: &str, field: &str) -> Vec<String> {
    let root = format!("{}.", port.root);
    port.defs
        .values()
        .filter(|d| d.name.rsplit('.').nth(1) == Some(stem))
        .filter(|d| {
            d.params.first().is_some_and(|(name, ty)| {
                ty == rt && d.body.contains(&format!("match {name}.{field} with"))
            })
        })
        .filter_map(|d| d.name.strip_prefix(&root).map(str::to_owned))
        .collect()
}

/// Whether the module text `proved` states the theorem `name` as the
/// generated text `text` does: the same binders and statement.
fn stated_alike(name: &str, proved: &str, text: &str) -> bool {
    fn header<'a>(name: &str, t: &'a str) -> Option<&'a str> {
        let rest = t.get(t.find(&format!("theorem {name} "))?..)?;
        rest.get(..rest.find(" := by\n")?)
    }
    header(name, proved).is_some_and(|h| header(name, text) == Some(h))
}

#[cfg(test)]
mod tests {
    use super::stated_alike;

    const TEXT: &str = "theorem f (m : Achates.Mem) (h_s : R m s) :\n    Equiv.Equal P C m (r s) := by\n  TACTIC\n";

    #[test]
    fn a_proof_of_the_same_statement_is_alike() {
        let proved = format!(
            "import Equiv.Struct\n\nnamespace Equiv.StreamGen\n\nset_option maxHeartbeats 4000000 in\n/-- `f`. -/\n{}\nend Equiv.StreamGen\n",
            TEXT.replace("TACTIC", "equiv_struct [f]")
        );
        assert!(stated_alike("f", &proved, TEXT));
    }

    #[test]
    fn a_changed_hypothesis_or_another_theorem_is_not() {
        let other = TEXT.replace("(h_s : R m s)", "(h_s : R m s) (h_t : T m)");
        assert!(!stated_alike("f", &other.replace("TACTIC", "rfl"), TEXT));
        assert!(!stated_alike("g", &TEXT.replace("TACTIC", "rfl"), TEXT));
        assert!(!stated_alike("f", "", TEXT));
    }
}
