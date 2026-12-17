//! Both sides of a selection, loaded once, and what the generator makes of
//! each C function: the Rust function the naming rule pairs it with, the
//! statement a template gives, and the scripts it may be proved with.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::Result;
use serde_json::Value;

use super::lean::{self, Def};
use super::links::{self, Library, Linked, Linker, Stated};
use super::project::{self, Project, Proof};
use super::prove::Goal;
use super::search::{self, Args, CLoop, Given, Reach};
use super::shape::{self, Proto, StructArg, StructArgs};
use super::structs::{self, Port, Record, Relation};
use super::world;
use super::{
    Options, Row, blocks, cache, calls, chain, cstr_views, defs_of, dispatch, lean_files, loops,
    sha256, taloop, views, walks,
};

mod chains;
mod cursor_loop;
pub(super) mod globals;
mod handles;
mod linked;
mod modules;
mod pointers;
mod slotloop;
mod trees;

/// Why a loop is left without a template in a theorem whose callees get
/// values: the loop templates take none, and the contract steps take libc
/// contracts alone.
const LINKED_LOOP: &str = "not tried: the loop templates take no callee given its emitted \
    definition or a contract, and the contract steps (libc contracts alone) do not fit";

/// The module of the contracts with the port's outside world, and its
/// file in the Lake directory. The theorems that take them import it; the
/// others do not, so it is no part of every theorem's key.
const HOST_MODULE: (&str, &str) = ("Equiv.Host", "Equiv/Host.lean");

/// The module of the steps for a local the C side hands to a callee of
/// the world (`fstat (fd, &st)`), and its file. Only the theorems whose C
/// side does so import it.
const LOCALS_MODULE: (&str, &str) = ("Equiv.Locals", "Equiv/Locals.lean");

/// What a pair reaches on each side, and what follows from it.
struct Reached {
    c: BTreeSet<String>,
    r: BTreeSet<String>,
    reach: Reach,
    /// The digest of every definition reached, for the cache key.
    sources: String,
}

/// A script and what goes with it: the definitions it leaves folded, and
/// the modules of other selections' proofs it uses.
struct Scripted {
    script: String,
    folded: BTreeSet<String>,
    imports: BTreeSet<String>,
}

/// Both sides, loaded once.
pub(super) struct Sides {
    c_defs: BTreeMap<String, Def>,
    r_defs: BTreeMap<String, Def>,
    protos: BTreeMap<(String, String), Proto>,
    pub(super) project: Project,
    /// The first selection's proved theorems, for the functions this one
    /// has too.
    proofs: Vec<Proof>,
    /// The theorem each C function gets, by its Lean name.
    theorems: BTreeMap<String, String>,
    /// The `status.json` entry of each C function, by its Lean name.
    emitted: BTreeMap<String, Value>,
    /// The tier that proved each theorem in the last search, by the
    /// theorem's name, as the cache records it.
    proved: BTreeMap<String, usize>,
    /// The relation of each C struct a paired C function takes a pointer
    /// to and the Rust struct its counterpart takes there, or why there is
    /// none.
    structs: StructArgs,
    /// The relations made, in the order of their structs.
    relations: Vec<Relation>,
    /// The predicates of the members that point to an object of the
    /// outside world (`handles`), by the full name of their struct's
    /// relation.
    handles: BTreeMap<String, Vec<super::handles::HandleArg>>,
    /// The tagged trees related to Rust enums ([`super::tree`]).
    trees: Vec<super::tree::Tree>,
    /// The members of the structs that hold pointers to backends'
    /// functions.
    dispatch: Vec<dispatch::Member>,
    /// The members whose record depends on the backend
    /// ([`super::special`]), by their struct's relation.
    specials: Vec<super::special::SpecialArg>,
    /// The cycles of calls the wrapping backends of those members make,
    /// and the chain of each dispatcher once its goal made it, by the
    /// dispatcher's Lean name.
    cycles: Vec<chain::Cycle>,
    chains: RefCell<BTreeMap<String, chain::Chain>>,
    /// A callee's goal is being made for its caller's script.
    in_callee: Cell<bool>,
    /// The selection's emitted C as theorems link it, and the first
    /// selection's, whose functions this one's may call.
    own: Library,
    other: Option<Library>,
    /// The C side's file-scope objects ([`globals::of_unit`]).
    c_objects: BTreeMap<String, globals::CObject>,
}

/// The last part of a dotted name.
pub(super) fn short_name(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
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

/// The names the emitted C gives the functions whose address it takes:
/// each `Ptr.fn "<name>"` in a definition.
fn addressed(c_defs: &BTreeMap<String, Def>) -> BTreeSet<String> {
    const HEAD: &str = "Ptr.fn \"";
    c_defs
        .values()
        .flat_map(|d| {
            d.body
                .match_indices(HEAD)
                .map(|(i, _)| &d.body[i + HEAD.len()..])
        })
        .filter_map(|rest| rest.split_once('"').map(|(name, _)| name.to_owned()))
        .collect()
}

impl Sides {
    pub(super) fn load(
        protos: BTreeMap<(String, String), Proto>,
        records: &BTreeMap<String, Record>,
        trees: &BTreeMap<String, super::tree::CTree>,
        c_objects: BTreeMap<String, globals::CObject>,
        opts: &Options,
        status: &[Value],
    ) -> Result<Self> {
        let r_defs = defs_of(std::slice::from_ref(&opts.rust_lean))?;
        let project = Project::derive(status, &r_defs, &opts.rust_lean, &opts.lake_dir, &opts.out)?;
        let mut c_files = Vec::new();
        lean_files(&project.c_dir(&opts.c_project), &mut c_files)?;
        let proved = if opts.no_cache {
            BTreeMap::new()
        } else {
            cache::load(&project.out.join("tiers.json"))
                .theorems
                .into_iter()
                .filter_map(|(name, e)| Some((name, e.proved?)))
                .collect()
        };
        let c_defs = defs_of(&c_files)?;
        let externals = project.c_dir(&opts.c_project).join("Externals.lean");
        let own = Library::new(
            &project.c_root,
            c_defs.clone(),
            &std::fs::read_to_string(&externals).unwrap_or_default(),
        );
        let other = match project.first_c() {
            Some((root, dir)) => Library::load(root, &dir)?,
            None => None,
        };
        let mut sides = Self {
            proved,
            c_defs,
            own,
            other,
            r_defs,
            protos,
            proofs: project.first_proofs()?,
            project,
            theorems: project::theorem_names(status),
            emitted: status
                .iter()
                .filter_map(|e| Some((e.get("lean")?.as_str()?.to_owned(), e.clone())))
                .collect(),
            structs: StructArgs::new(),
            relations: Vec::new(),
            handles: BTreeMap::new(),
            trees: Vec::new(),
            dispatch: Vec::new(),
            specials: Vec::new(),
            cycles: Vec::new(),
            chains: RefCell::new(BTreeMap::new()),
            in_callee: Cell::new(false),
            c_objects,
        };
        let text = crate::fsx::read_to_string(&opts.rust_lean)?;
        sides.relate(records, &text);
        sides.add_trees(trees, &text);
        Ok(sides)
    }

    /// The C file, function name and Rust function of a `status.json`
    /// entry.
    fn names_of(&self, e: &Value) -> Option<(String, String, String)> {
        let file = e.get("file")?.as_str()?;
        let function = e.get("function")?.as_str()?;
        Some((
            file.to_owned(),
            function.to_owned(),
            self.project.rust(file, function),
        ))
    }

    /// Relates each C struct a paired C function takes a pointer to and
    /// the Rust struct its counterpart takes there, from the layouts of
    /// `records` and the Aeneas file `text`.
    fn relate(&mut self, records: &BTreeMap<String, Record>, text: &str) {
        let c_of: BTreeMap<String, String> = self
            .emitted
            .iter()
            .filter_map(|(lean, e)| Some((self.names_of(e)?.2, lean.clone())))
            .collect();
        let mut wanted = BTreeSet::new();
        for e in self.emitted.values() {
            let Some((file, function, rust)) = self.names_of(e) else {
                continue;
            };
            let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
            let (Some(proto), Some(r_def)) =
                (self.protos.get(&(base, function)), self.r_defs.get(&rust))
            else {
                continue;
            };
            for (ir, (_, rt)) in proto.params.iter().zip(&r_def.params) {
                if let Some(tag) = structs::pointee_tag(ir) {
                    wanted.insert((tag.to_owned(), rt.clone()));
                }
            }
        }
        let addressed = addressed(&self.c_defs);
        let targets = self.targets(&addressed);
        let port = Port {
            text,
            root: &self.project.r_root,
            defs: &self.r_defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        let ns = self.project.namespace();
        let mut hosts = Vec::new();
        for (tag, rt) in wanted {
            let host = records
                .get(&tag)
                .ok_or_else(|| format!("no layout of `struct {tag}` from clang"));
            let made = host.and_then(|r| Ok((r, structs::relation(r, &rt, &port)?)));
            let arg = made.map(|(host, rel)| {
                let arg = StructArg {
                    rel: format!("{ns}.{}", rel.name),
                    rust: format!("{}.{rt}", self.project.r_root),
                    size: rel.size,
                    apart: format!("{ns}.{}", rel.apart),
                    own: rel.own.as_ref().map(|o| format!("{ns}.{o}")),
                    backends: BTreeMap::new(),
                };
                self.relations.push(rel.clone());
                let (relations, found) = (&mut self.relations, &mut self.handles);
                handles::relate(relations, found, host, &rt, &port, &arg.rel, &ns);
                let backends = pointers::backends(records, host, &rt, &port, &ns, relations);
                let target = |k: &str| targets.get(k).cloned();
                for (m, text) in dispatch::members(&rel, &arg.rust, &backends, &ns, &target) {
                    let name = short_name(&m.pred).to_owned();
                    let maps = BTreeMap::new();
                    let (apart, own, size) = (String::new(), None, 0);
                    self.relations.push(Relation {
                        name,
                        apart,
                        own,
                        text,
                        maps,
                        size,
                    });
                    self.dispatch.push(m.clone());
                    hosts.push((host, rel.clone(), arg.clone(), tag.clone(), rt.clone(), m));
                }
                StructArg { backends, ..arg }
            });
            self.structs.insert((tag, rt), arg);
        }
        let mut cycles = Vec::new();
        for (host, rel, arg, tag, rt, m) in hosts {
            let wrappers = self.wrappers(records, host, &rt, &port);
            let h = self.host(&rel, &arg, &tag);
            cycles.extend(self.cycles(&m, &h, &wrappers, &targets));
        }
        self.cycles = cycles;
        let chains = self.chain_relations();
        self.relations.extend(chains);
        for ((tag, rt), arg) in &self.structs {
            let Some(host) = records.get(tag).filter(|_| arg.is_ok()) else {
                continue;
            };
            let made = super::special::relate(host, rt, &port, &self.relations, &ns);
            if let Some((relation, sp)) = made {
                self.relations.extend(relation);
                self.specials.push(sp);
            }
        }
    }

    /// The module of the relations, if there are any.
    fn structs_text(&self) -> Option<String> {
        if self.relations.is_empty() {
            return None;
        }
        let mut imports = super::ring::imports(&self.relations, self.project.rust_library());
        if self
            .relations
            .iter()
            .any(|r| r.text.contains("Equiv.Host."))
        {
            imports.push(super::handles::MODULE.to_owned());
        }
        if self
            .relations
            .iter()
            .any(|r| r.text.contains(super::special::ARRAY))
        {
            imports.push(super::special::MODULE.0.to_owned());
        }
        Some(structs::module(
            &imports,
            &self.project.namespace(),
            self.relations.iter(),
        ))
    }

    /// Writes the module of the relations, or removes one a run before
    /// wrote when there are none now.
    pub(super) fn write_structs(&self) -> Result<()> {
        let file = self.project.structs_file();
        match self.structs_text() {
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

    /// Why `rust` is not a Rust function to pair with, if it is not.
    fn unmatched(&self, rust: &str, c_name: &str) -> Option<String> {
        if self.r_defs.get(rust).is_some_and(|d| !d.axiom) {
            return None;
        }
        Some(if self.r_defs.get(rust).is_some_and(|d| d.axiom) {
            format!("not generated: `{rust}` is an Aeneas declaration without a body")
        } else if let Some(other) = self
            .r_defs
            .keys()
            .find(|k| k.ends_with(&format!(".{}", project::snake(c_name))))
        {
            format!("not matched: naming rule gives `{rust}`, but `{other}` exists")
        } else {
            format!("not matched: no `{rust}` in the Aeneas output")
        })
    }

    /// What the C definition `c` and the Rust one `rust` reach.
    fn reached(&self, c: &str, rust: &str) -> Reached {
        let c_reach = lean::reach(&self.c_defs, c, &[]);
        let r_reach = lean::reach(&self.r_defs, rust, &[self.project.r_root.as_str()]);
        let c_bodies = || c_reach.iter().filter_map(|n| self.c_defs.get(n));
        let r_bodies = || r_reach.iter().filter_map(|n| self.r_defs.get(n));
        let reach = Reach {
            // Whether a template takes the loop is known with the
            // statement.
            c_loop: if c_bodies().any(|d| d.recursive() || d.body.contains("Fuel.mk")) {
                CLoop::Untried
            } else {
                CLoop::None
            },
            c_scans: c_bodies().any(|d| search::SCANS.iter().any(|s| d.body.contains(s))),
            reads_statics: c_bodies().any(|d| d.body.contains("Statics.")),
            axioms: r_reach
                .iter()
                .filter(|n| self.r_defs.get(*n).is_some_and(|d| d.axiom))
                .cloned()
                .collect(),
            branches: c_bodies().chain(r_bodies()).any(Def::branches),
            args: Args::Scalars,
            merges: self.c_defs.get(c).map_or(0, Def::merges),
            ..Reach::default()
        };
        // What the result depends on, of the two generated sides: every
        // definition either side reaches and, for a theorem that assumes
        // `StaticsReady`, what `Statics.init` builds.
        let mut c_deps = c_reach.clone();
        if reach.reads_statics {
            c_deps.extend(lean::reach(&self.c_defs, &self.project.statics_init(), &[]));
        }
        let sources = sha256::hex(
            format!(
                "{}\n{}",
                cache::defs_digest(&self.c_defs, &c_deps),
                cache::defs_digest(&self.r_defs, &r_reach)
            )
            .as_bytes(),
        );
        Reached {
            c: c_reach,
            r: r_reach,
            reach,
            sources,
        }
    }

    /// The definitions a proof unfolds: every one either side reaches but
    /// the recursive ones, whose unfolding does not terminate.
    fn unfold(&self, c_reach: &BTreeSet<String>, r_reach: &BTreeSet<String>) -> Vec<String> {
        let c_unfold = c_reach
            .iter()
            .filter(|n| self.c_defs.get(*n).is_some_and(|d| !d.recursive()));
        let r_unfold = r_reach.iter().filter(|n| {
            self.r_defs
                .get(*n)
                .is_some_and(|d| !d.recursive() && !d.axiom)
        });
        let unfold: BTreeSet<String> = c_unfold.chain(r_unfold).cloned().collect();
        unfold.into_iter().collect()
    }

    /// The first selection's theorem of the C function `c` paired with
    /// `rust`, if it has one, with the script that proves this
    /// selection's theorem by it.
    fn transport(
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

    /// The theorem of the emitted C function `lean_name`, to use as a
    /// step where a caller calls it, with the tactic that proves it: the
    /// one its own search would start with. None for a function without
    /// a theorem, or with one that takes more than its arguments (static
    /// objects, the layout's answers unless `adjacency`, axioms of the
    /// Rust side), or whose loop no template takes. With `adjacency`, the
    /// caller takes the layout's answers (`[Achates.Adjacency]`) too, and
    /// gives them on.
    fn summary(&self, lean_name: &str, adjacency: bool) -> Option<calls::Summary> {
        let (row, goal) = self.pair(self.emitted.get(lean_name)?);
        let (goal, reach) = goal?;
        // A callee that reads the static objects is a step too: its
        // caller reads them through it, so its theorem assumes them, and
        // `Equiv/SlotView.lean` frames them to the call.
        let plain = reach.axioms.is_empty()
            && (adjacency || !row.adjacency)
            && !row.stated
            && row.linked.is_empty();
        if !plain || matches!(reach.c_loop, CLoop::NoTemplate(_) | CLoop::Untried) {
            return None;
        }
        let rust = row.rust?;
        let Reached { c, r, .. } = self.reached(lean_name, &rust);
        if let Some(t) = goal.transport {
            // The other selection's proof, not this one's search.
            let restated = self
                .project
                .counterpart(&self.proofs, lean_name, &rust)
                .and_then(|p| linked::restated(&t, p));
            let mut s = calls::Summary::of(&goal.name, &goal.text, t, self.unfold(&c, &r), &rust)?;
            s.imports = goal.imports;
            if let Some((tactic, merged)) = restated {
                s.restated = Some(tactic);
                s.merged = merged;
            }
            return Some(s);
        }
        let tiers = search::tiers();
        // The tier that proved it last time, if the cache has one: a
        // theorem can be proved above the tier its search starts at.
        let known = self
            .proved
            .get(&goal.name)
            .copied()
            .filter(|&t| t < tiers.len() && (t != search::LOOP || goal.script.is_some()));
        let first = known.unwrap_or_else(|| search::predict(&reach));
        let list = goal.unfold.join(", ");
        let tactic = |t: usize| {
            let script = goal.script.as_deref().unwrap_or("skip");
            let tier = tiers.get(t)?;
            Some(
                tier.tactic
                    .replace("SCRIPT", script)
                    .replace("UNFOLD", &list),
            )
        };
        // A scalar tier's script, and the next one's where it stops.
        let tactic = match (tactic(first)?, first) {
            (t, 0 | 1) => {
                let tiers = format!("{t} | {}", tactic(first + 1)?);
                self.steps(lean_name, &goal.unfold).map_or_else(
                    || format!("first | {tiers}"),
                    |(stated, run)| {
                        // The callees' theorems do not say all a branch
                        // may need (`mp_tolower`: that an upper-case
                        // letter is one `- 'A' + 'a'` does not overflow
                        // on), so the tiers come after.
                        let run = run.join("\n     ");
                        format!("{stated}first\n  | ({run}\n     done)\n  | {tiers}")
                    },
                )
            }
            (t, _) => t,
        };
        // Everything the callee reaches stays folded in the caller, which
        // imports the steps the callee's script uses, and the first
        // selection's proofs its callees' theorems apply (`mp_is_url`'s of
        // `bstr_find0`, under `match_proto`).
        let mut s = calls::Summary::of(&goal.name, &goal.text, tactic, self.unfold(&c, &r), &rust)?;
        s.imports.extend(goal.imports.into_iter().filter(|i| {
            modules::SHAPE_MODULES.contains(&i.as_str())
                || self.proofs.iter().any(|p| p.module == *i)
        }));
        Some(s)
    }

    /// The theorems of the functions `c_def` calls that have one.
    fn summaries(&self, c_def: &Def) -> Vec<calls::Summary> {
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| {
                let h = self.summary(n, false)?;
                blocks::at_calls(h, c_def, n, &self.c_defs)
            })
            .collect()
    }

    /// The script of a theorem without a loop whose callees stay folded
    /// ([`calls::steps`]), with the definitions it leaves folded: what the
    /// callees reach and the static objects.
    fn steps_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if row.adjacency || !reach.axioms.is_empty() {
            return None;
        }
        let summaries = self.summaries(c_def);
        let statics = self.statics(c_def);
        let script = calls::steps(c_def, rust, passed, &summaries, &statics, &self.c_defs).ok()?;
        let mut s = self.adjusted(script, c_def, passed, &summaries);
        s.folded.extend(statics);
        reach.c_loop = CLoop::Template;
        Some(s)
    }

    /// The static objects `c_def` names itself: the string literals it
    /// passes, which `static_strings` relates to the Rust side's.
    fn statics(&self, c_def: &Def) -> Vec<String> {
        lean::reach(&self.c_defs, &c_def.name, &[])
            .into_iter()
            .filter(|n| n.contains(".Statics.") && c_def.body.contains(short_name(n)))
            .collect()
    }

    /// The script of a theorem whose instance binders are all libc
    /// callees with contracts ([`calls::contract_steps`]), with the
    /// definitions it leaves folded: what the callees reach and the
    /// string literals it passes them.
    fn contract_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if linked.libc.is_empty()
            || linked.stated
            || !linked.emitted.is_empty()
            || !reach.axioms.is_empty()
        {
            return None;
        }
        let summaries = self.summaries(c_def);
        let statics = self.statics(c_def);
        let script = calls::contract_steps(
            c_def,
            rust,
            passed,
            &summaries,
            &statics,
            &linked.libc,
            &self.c_defs,
        )
        .ok()?;
        reach.c_loop = CLoop::Template;
        let mut s = self.adjusted(script, c_def, passed, &summaries);
        s.folded.extend(statics);
        Some(s)
    }

    /// The proof of a scalar function's theorem by the theorems of the
    /// functions it calls, if it calls any and each has one: far fewer
    /// cases than unfolding them all (`mp_isalnum`: 59 thousand heartbeats
    /// for 3 million). `unfold` is what the theorem's own proof unfolds.
    /// Returns the callees' theorems as the script states them, and the
    /// steps after them.
    fn steps(&self, lean_name: &str, unfold: &[String]) -> Option<(String, Vec<String>)> {
        let c_def = self.c_defs.get(lean_name)?;
        let summaries = self.summaries(c_def);
        let script = calls::chain(c_def, &[], &summaries, &self.c_defs).ok()?;
        let own: Vec<&str> = unfold
            .iter()
            .filter(|n| !summaries.iter().any(|h| h.unfold.contains(n)))
            .map(String::as_str)
            .collect();
        let script = script.replace("UNFOLD", &own.join(", "));
        // The callees' theorems, and the steps that use them.
        let mut stated = String::new();
        let mut run = Vec::new();
        for l in script.lines() {
            if run.is_empty() && (l.starts_with("have h_") || l.starts_with(' ')) {
                let _ = writeln!(stated, "{l}");
            } else {
                run.push(l.to_owned());
            }
        }
        Some((stated, run))
    }

    /// The script of a theorem that takes a talloc parent and whose C
    /// side loops before it allocates: the loop rule, then the allocation
    /// tier's steps (`loops::alloc_count`). No other template allocates.
    /// `special` is what the template was checked without.
    fn alloc_loop_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        special: Option<&str>,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let misc = self.project.misc_crate();
        let t = special.map_or_else(
            || loops::alloc_count(c_def, rust, passed, &misc, &self.r_defs),
            |what| Err(what.to_owned()),
        );
        match t {
            Ok((script, folded)) => {
                reach.c_loop = CLoop::Template;
                let mut s = Scripted::of(script, &[]);
                s.folded.extend(folded);
                Some(s)
            }
            Err(why) => {
                reach.c_loop = CLoop::NoTemplate(why);
                None
            }
        }
    }

    /// The loop script of a theorem whose C side has a loop, if a
    /// template fits; `reach` then says so, or why none does.
    fn loop_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if reach.c_loop == CLoop::None {
            return self.steps_script(c_def, rust, passed, row, reach);
        }
        // The templates were checked without these.
        let special = if reach.reads_statics {
            Some("the C side also reads static objects")
        } else if row.adjacency {
            Some("the C side also compares pointers the layout may make equal")
        } else {
            None
        };
        if passed.iter().any(|(_, k)| *k == shape::Passed::Parent) {
            return self.alloc_loop_script(c_def, rust, passed, special, reach);
        }
        let why = match loops::script(c_def, rust, passed, special, &self.c_defs, &self.r_defs) {
            Ok(s) => {
                reach.c_loop = CLoop::Template;
                return Some(Scripted::of(s, &[]));
            }
            Err(why) => why,
        };
        if row.adjacency {
            reach.c_loop = CLoop::NoTemplate(why);
            return None;
        }
        // The functions it calls stay folded and their theorems are steps.
        let summaries = self.summaries(c_def);
        if reach.reads_statics {
            let why = match self.grow_loop(c_def, rust, passed, &summaries) {
                Ok(s) => {
                    reach.c_loop = CLoop::Template;
                    return Some(s);
                }
                Err(grows) => format!("{why}; growing a talloc buffer by calls: {grows}"),
            };
            return self.statics_loop(c_def, rust, passed, &summaries, &why, reach);
        }
        if let Ok(s) = calls::chain(c_def, passed, &summaries, &self.c_defs) {
            reach.c_loop = CLoop::Template;
            return Some(Scripted::of(s, &summaries));
        }
        let nested = match walks::script(c_def, rust, passed, &summaries, &self.r_defs) {
            Ok(s) => {
                reach.c_loop = CLoop::Template;
                let mut s = Scripted::of(s, &summaries);
                s.folded
                    .insert(format!("{}.clib.cstr_at", self.project.misc_crate()));
                return Some(s);
            }
            Err(nested) => nested,
        };
        match calls::count(c_def, rust, passed, &summaries, &self.c_defs, &self.r_defs) {
            Ok(s) => {
                reach.c_loop = CLoop::Template;
                Some(Scripted::of(s, &summaries))
            }
            Err(called) => {
                reach.c_loop = CLoop::NoTemplate(format!(
                    "{why}; with loops inside: {nested}; with calls as steps: {called}"
                ));
                None
            }
        }
    }

    /// The script of a loop that grows a talloc buffer by calls
    /// ([`taloop::script`]): it imports the tactics' module and keeps the
    /// static objects the C side names folded, for the callees' steps.
    fn grow_loop(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, shape::Passed)],
        summaries: &[calls::Summary],
    ) -> Result<Scripted, String> {
        let init = self.project.statics_init();
        let statics = self.statics(c_def);
        let script = taloop::script(
            c_def,
            rust,
            passed,
            summaries,
            (&init, &statics),
            &self.c_defs,
            &self.r_defs,
        )?;
        let mut s = Scripted::of(script, summaries);
        s.folded.extend(statics);
        s.imports.insert(taloop::MODULE.0.to_owned());
        Ok(s)
    }

    /// What a theorem with struct arguments needs: their `relations`, and
    /// the maps of function pointers the relations use, unfolded by the
    /// struct tier; the module of the relations imported; and its text in
    /// the theorem's sources.
    fn add_relations(
        &self,
        relations: &[String],
        unfold: &mut Vec<String>,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        let Some(text) = self.structs_text() else {
            return;
        };
        let ns = self.project.namespace();
        let maps: BTreeSet<String> = self
            .relations
            .iter()
            .flat_map(|r| r.maps.keys())
            .map(|m| format!("{ns}.{m}"))
            .collect();
        unfold.extend(relations.iter().cloned());
        unfold.extend(maps);
        imports.insert(self.project.structs_module());
        *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
        self.add_ring(&text, unfold, imports, sources);
    }

    /// The script of a statement without a struct taken apart: the loop
    /// and callee scripts take no value of an instance binder, a libc
    /// callee's contract is a step, and a `struct bstr` through a pointer
    /// has the steps of its own (`Equiv.BstrRef`).
    fn script_of(
        &self,
        c_def: &Def,
        rust: &str,
        st: &shape::Statement,
        linked: &Linked,
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let plain = linked.binders.is_empty() && linked.emitted.is_empty();
        if plain && st.bstr_slots() {
            return self
                .steps_script(c_def, rust, &st.passed, row, reach)
                .map(slotloop::restated)
                .or_else(|| self.slot_loop_script(c_def, rust, &st.passed, row, reach));
        }
        if plain {
            return self.loop_script(c_def, rust, &st.passed, row, reach);
        }
        if let Some(s) = self.linked_script(c_def, rust, &st.passed, linked, reach) {
            return Some(s);
        }
        let s = self.contract_script(c_def, rust, &st.passed, linked, reach);
        if s.is_none() && reach.c_loop == CLoop::Untried {
            reach.c_loop = CLoop::NoTemplate(LINKED_LOOP.to_owned());
        }
        s
    }

    /// What the contracts with the port's outside world add to a goal
    /// whose C side reaches `c_reach`: their module, and the one of the
    /// steps for locals where a body it reaches hands a local to a callee
    /// ([`world::hands_local`]), imported, and their text, in the
    /// theorem's sources.
    fn add_host(
        &self,
        c_reach: &BTreeSet<String>,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        let locals = c_reach
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .any(|d| world::hands_local(&d.body));
        let modules = [Some(HOST_MODULE), locals.then_some(LOCALS_MODULE)];
        for (module, file) in modules.into_iter().flatten() {
            let path = self.project.lake_dir.join(file);
            let text = crate::fsx::read_to_string(&path).unwrap_or_default();
            imports.insert(module.to_owned());
            *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
        }
    }

    /// The row of one `status.json` entry, and its goal if a template applies.
    pub(super) fn pair(&self, e: &Value) -> (Row, Option<(Goal, Reach)>) {
        let get = |k: &str| e.get(k).and_then(Value::as_str).unwrap_or("").to_owned();
        let (c_name, file, lean_name) = (get("function"), get("file"), get("lean"));
        let rust = self.project.rust(&file, &c_name);
        let mut row = Row::new(&c_name, &file, e);
        if let Some(why) = self.unmatched(&rust, &c_name) {
            row.status = why;
            return (row, None);
        }
        row.rust = Some(rust.clone());
        let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
        let found = (
            self.c_defs.get(&lean_name),
            self.protos.get(&(base, c_name)),
            self.r_defs.get(&rust),
        );
        let (Some(c_def), Some(proto), Some(r_def)) = found else {
            row.status = if get("status") == "emitted" {
                "not generated: C definition or prototype not found".to_owned()
            } else {
                "not generated: the C side is not emitted".to_owned()
            };
            return (row, None);
        };
        let reached = self.reached(&lean_name, &rust);
        let world = world::takes_world(r_def)
            .then(|| world::world_methods(reached.r.iter().filter_map(|n| self.r_defs.get(n))));
        let mut linked = match self.link(c_def, world) {
            Ok(l) => l,
            Err(why) => {
                row.status = format!("not generated: {why}");
                return (row, None);
            }
        };
        row.adjacency |= linked.adjacency;
        row.rust_axioms.clone_from(&reached.reach.axioms);
        let thm = self
            .theorems
            .get(&lean_name)
            .map_or_else(|| short_name(&lean_name).to_owned(), Clone::clone);
        let init = self.project.statics_init();
        let mut st = match self.statement(
            &thm,
            (c_def, proto, r_def),
            reached.reach.reads_statics.then_some(init.as_str()),
            row.adjacency,
        ) {
            Err(why) => return self.tree_pair(&thm, c_def, r_def, &reached, row, why),
            Ok(st) => st,
        };
        self.require_backends(&mut st, c_def);
        self.require_handles(&mut st, c_def);
        if let Err(why) =
            super::special::admit(&mut st, (c_def, &self.c_defs), r_def, &self.specials)
        {
            row.status = format!("no template yet: {why}");
            return (row, None);
        }
        super::nullbstr::admit_null(&mut st, c_def, &self.c_defs);
        super::carry::carry_short(&mut st, c_def, &self.c_defs, &|n| self.bounds_of(n));
        super::rebuffer::rebuffer(&mut st, c_def, &self.c_defs, &self.relations);
        super::opened::open(
            &mut st,
            (c_def, &self.c_defs),
            r_def,
            &self.structs,
            &self.project.r_root,
        );
        let takes_cbs = st.text.contains(super::callbacks::CALLBACKS_BINDER);
        if let Err(why) = super::callbacks::settle(&mut linked, takes_cbs) {
            row.status = format!("not generated: {why}");
            return (row, None);
        }
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.clone());
        row.contracts.clone_from(&linked.contracts);
        row.linked.clone_from(&linked.emitted);
        row.stated = linked.stated;
        let goal = self.goal(thm, c_def, &rust, &st, &linked, reached, &mut row);
        let goal = self.chained(c_def, &st, &linked, goal, &mut row);
        (row, Some(goal))
    }

    /// The goal of a statement `st` of the C definition `c_def` and
    /// `rust`, whose instance binders get the values `linked`: the
    /// statement with them, the scripts that may prove it, and what the
    /// proof unfolds, imports and depends on.
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of one pair, which `pair` computed in turn"
    )]
    fn goal(
        &self,
        thm: String,
        c_def: &Def,
        rust: &str,
        st: &shape::Statement,
        linked: &Linked,
        reached: Reached,
        row: &mut Row,
    ) -> (Goal, Reach) {
        let Reached {
            c: c_reach,
            r: r_reach,
            mut reach,
            sources,
        } = reached;
        let with_struct = st.struct_tier();
        reach.args = args_of(st);
        row.shape = Some(st.shape.clone());
        row.preconditions.clone_from(&st.preconditions);
        let scripted = if with_struct {
            self.cursor_loop_script(st, rust, (&c_reach, &r_reach), &mut reach)
        } else {
            self.script_of(c_def, rust, st, linked, row, &mut reach)
        };
        let mut unfold = self.unfold(&c_reach, &r_reach);
        let folded = scripted
            .as_ref()
            .map(|s| s.folded.clone())
            .unwrap_or_default();
        let (script, mut imports, mut sources) = match scripted {
            Some(s) => {
                unfold.retain(|n| !s.folded.contains(n));
                let script = if cstr_views::takes(&st.text) {
                    cstr_views::adjust(&s.script)
                } else {
                    s.script
                };
                (Some(script), s.imports, sources)
            }
            None => (None, BTreeSet::new(), sources),
        };
        self.add_shape_modules(st, &mut unfold, &mut imports, &mut sources);
        self.add_global_module(&mut imports, &mut sources);
        self.add_linked(linked, &mut unfold, &mut sources);
        // A callee given its emitted definition that is a step stays folded.
        unfold.retain(|n| !folded.contains(n));
        if super::round::replace(&mut unfold) {
            self.add_module(super::round::MODULE, &mut imports, &mut sources);
        }
        self.add_proofs(&imports, &mut sources);
        if !linked.host.is_empty() {
            self.add_host(&c_reach, &mut imports, &mut sources);
        }
        let relations: Vec<String> = st
            .relations
            .iter()
            .chain(&linked.relations)
            .cloned()
            .collect();
        if !relations.is_empty() {
            self.add_relations(&relations, &mut unfold, &mut imports, &mut sources);
        }
        let steps = self.plan(c_def, rust, linked, &relations, &sources);
        let prelude = steps.map(|p| {
            unfold.retain(|n| !p.folded.contains(n));
            imports.extend(p.imports);
            sources = p.sources;
            p.prelude
        });
        let args = st.passed.iter().fold(String::new(), |mut a, (n, _)| {
            let _ = write!(a, " {n}");
            a
        });
        let transport = self
            .transport(&c_def.name, rust, linked, &args)
            .map(|(t, p)| {
                imports.insert(p.module.clone());
                sources = sha256::hex(format!("{sources}\n{}", p.text).as_bytes());
                reach.given = Given::Transport;
                t
            });
        let goal = Goal {
            name: thm,
            text: links::apply(&st.text, &c_def.name, linked),
            unfold,
            sources,
            script,
            transport,
            imports: imports.into_iter().collect(),
            prelude,
            aux: None,
        };
        (goal, reach)
    }

    /// The values of the instance binders of `c_def`, whose Rust side
    /// takes the port's outside world and reaches the methods `world` of
    /// it, if it takes it; or why one has none.
    fn link(&self, c_def: &Def, world: Option<BTreeSet<String>>) -> Result<Linked, String> {
        let stated = |name: &str| self.stated(name);
        let rust = |name: &str| self.r_defs.contains_key(name);
        Linker::new(
            &self.own,
            self.other.as_ref(),
            self.project.misc_crate(),
            &stated,
        )
        .in_world(world)
        .with_rust(&rust, &self.project.r_root)
        .link(c_def)
    }

    /// The template's statement of `c_def` and the port's `r_def`; where
    /// the port returns values next to the status that the C side writes
    /// into its backend's record, the statement of the status with that
    /// record's members ([`super::privout`]). Or why there is none.
    fn statement(
        &self,
        thm: &str,
        (c_def, proto, r_def): (&Def, &Proto, &Def),
        statics: Option<&str>,
        adjacency: bool,
    ) -> Result<shape::Statement, String> {
        let state =
            |r: &Def| shape::statement(thm, c_def, proto, r, statics, adjacency, &self.structs);
        state(r_def).or_else(|why| {
            let Some((cut, outs)) = super::privout::split(r_def) else {
                return Err(why);
            };
            let mut st = state(&cut).map_err(|_| why)?;
            let sides = (&self.structs, &self.relations[..]);
            let root = &self.project.r_root;
            super::privout::outputs(&mut st, (c_def, r_def), &outs, sides, root)?;
            Ok(st)
        })
    }

    /// The statement of the theorem of the selection's C function
    /// `lean_name`, for the contract of a caller that takes it as a
    /// parameter; or why there is none.
    fn stated(&self, lean_name: &str) -> Result<Stated, String> {
        let e = self
            .emitted
            .get(lean_name)
            .ok_or_else(|| "the C side is not emitted".to_owned())?;
        let (file, c_name, rust) = self
            .names_of(e)
            .ok_or_else(|| "no file or name".to_owned())?;
        if let Some(why) = self.unmatched(&rust, &c_name) {
            return Err(why);
        }
        let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
        let found = (
            self.c_defs.get(lean_name),
            self.protos.get(&(base.clone(), c_name.clone())),
            self.r_defs.get(&rust),
        );
        let (Some(c_def), Some(proto), Some(r_def)) = found else {
            return Err("C definition or prototype not found".to_owned());
        };
        let reached = self.reached(lean_name, &rust);
        let statics = reached.reach.reads_statics;
        let init = self.project.statics_init();
        let adjacency = e.get("adjacency").and_then(Value::as_bool) == Some(true);
        let name = short_name(lean_name);
        let mut st = self
            .statement(
                name,
                (c_def, proto, r_def),
                statics.then_some(init.as_str()),
                adjacency,
            )
            .map_err(|why| format!("no template yet: {why}"))?;
        self.require_backends(&mut st, c_def);
        self.require_handles(&mut st, c_def);
        super::special::admit(&mut st, (c_def, &self.c_defs), r_def, &self.specials)
            .map_err(|why| format!("no template yet: {why}"))?;
        super::nullbstr::admit_null(&mut st, c_def, &self.c_defs);
        super::carry::carry_short(&mut st, c_def, &self.c_defs, &|n| self.bounds_of(n));
        super::rebuffer::rebuffer(&mut st, c_def, &self.c_defs, &self.relations);
        super::opened::open(
            &mut st,
            (c_def, &self.c_defs),
            r_def,
            &self.structs,
            &self.project.r_root,
        );
        let s = calls::Summary::of(name, &st.text, String::new(), Vec::new(), &rust)
            .ok_or_else(|| "the statement is not read back".to_owned())?;
        Ok(Stated {
            binders: s.binders,
            statement: s.statement,
            c: lean_name.to_owned(),
            rust,
            label: format!("`{c_name}` ({base})"),
            relations: st.relations,
        })
    }

    /// The parameters of the selection's C function `lean_name` whose
    /// length its theorem bounds ([`super::carry`]).
    fn bounds_of(&self, lean_name: &str) -> Vec<String> {
        self.stated(lean_name)
            .map(|s| super::carry::bounded(&s.binders))
            .unwrap_or_default()
    }

    /// What the emitted definitions `linked` gives as values add to a
    /// goal: the ones without a loop are unfolded with the C side, every
    /// one is in its sources; the Rust functions its contracts name stay
    /// folded.
    fn add_linked(&self, linked: &Linked, unfold: &mut Vec<String>, sources: &mut String) {
        unfold.retain(|n| !linked.rust.iter().any(|(_, f)| f == n));
        let mut digest = String::new();
        for name in &linked.emitted {
            let lib = [Some(&self.own), self.other.as_ref()]
                .into_iter()
                .flatten()
                .find(|l| l.defs.contains_key(name));
            let Some(lib) = lib else {
                continue;
            };
            let reach = lean::reach(&lib.defs, name, &[]);
            for n in &reach {
                if lib.defs.get(n).is_some_and(|d| !d.recursive()) && !unfold.contains(n) {
                    unfold.push(n.clone());
                }
            }
            digest.push_str(&cache::defs_digest(&lib.defs, &reach));
        }
        if !digest.is_empty() {
            *sources = sha256::hex(format!("{sources}\n{digest}").as_bytes());
        }
    }
}

/// The kind of arguments a theorem takes, which the tier it starts at
/// depends on.
fn args_of(st: &shape::Statement) -> Args {
    // The first kind that holds, in this order.
    [
        (st.struct_tier(), Args::Struct),
        (st.alloc(), Args::Alloc),
        (st.bstr_arg, Args::Bstrs),
        (st.cstr_arg, Args::CStrings),
        (st.byte_arg, Args::Byte),
    ]
    .into_iter()
    .find_map(|(holds, args)| holds.then_some(args))
    .unwrap_or(Args::Scalars)
}

impl Scripted {
    /// `script`, which uses the theorems `summaries`: what they reach
    /// stays folded, and their modules are imported.
    fn of(script: String, summaries: &[calls::Summary]) -> Self {
        let mut imports = views::imports(&script, summaries);
        blocks::imports(&script, &mut imports);
        Self {
            script,
            folded: summaries.iter().flat_map(|h| h.unfold.clone()).collect(),
            imports,
        }
    }
}
