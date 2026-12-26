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
use super::shape::{self, Proto, StructArgs};
use super::structs::{self, Port, Record, Relation};
use super::world;
use super::{
    Options, Row, blocks, cache, calls, chain, cstr_views, defs_of, dispatch, errno, lean_files,
    loops, sha256, taloop, views, walks,
};

mod asprintf;
mod chains;
mod closings;
mod cstr_world;
mod cursor_loop;
mod fill;
mod frames;
pub(super) mod globals;
mod handles;
mod in_range;
mod inplace;
mod linked;
mod modules;
mod passes;
mod pointers;
mod printf;
mod regrow;
mod relations;
mod sims;
mod slotloop;
mod strlist;
mod tokens;
mod transport;
mod tree_adds;
mod trees;
mod utf8;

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
    /// The functions that free such a struct with each struct its backend
    /// keeps ([`super::closing`]).
    closings: Vec<super::closing::Closing>,
    chains: RefCell<BTreeMap<String, chain::Chain>>,
    /// The module of each theorem's stated contracts ([`stated`](super::stated)), by the
    /// theorem's name, once its goal made it.
    stated_modules: RefCell<BTreeMap<String, String>>,
    /// The contract of each callee, by its Lean name, once a caller took it.
    contracts: RefCell<BTreeMap<String, Result<Stated, String>>>,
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
            closings: Vec::new(),
            chains: RefCell::new(BTreeMap::new()),
            stated_modules: RefCell::new(BTreeMap::new()),
            contracts: RefCell::new(BTreeMap::new()),
            in_callee: Cell::new(false),
            c_objects,
        };
        let text = crate::fsx::read_to_string(&opts.rust_lean)?;
        sides.relate(records, &text);
        sides.structs.tables = sides.row_tables(records, &text);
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
            self.rust_of(e, file, function),
        ))
    }

    /// The Rust function to pair the C function `c_name` of `file` with,
    /// whose `status.json` entry is `e`: the naming rule's, or the one that
    /// logs for it ([`super::logged`]).
    fn rust_of(&self, e: &Value, file: &str, c_name: &str) -> String {
        let rust = self.project.rust(file, c_name);
        let logs = e
            .get("lean")
            .and_then(Value::as_str)
            .and_then(|n| self.c_defs.get(n))
            .and_then(|c| super::logged::partner(c, c_name, &rust, &self.r_defs));
        logs.map_or(rust, str::to_owned)
    }

    /// Whether the C function of the Lean name `c` takes a pointer to an
    /// entry of a static array ([`shape::entry`]): it reads the array
    /// though its body does not name it.
    fn takes_entry(&self, c: &str) -> bool {
        let Some((file, function, _)) = self.emitted.get(c).and_then(|e| self.names_of(e)) else {
            return false;
        };
        let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
        self.protos.get(&(base, function)).is_some_and(|p| {
            p.params
                .iter()
                .filter_map(|ir| structs::pointee_tag(ir))
                .any(|tag| self.structs.tables.contains_key(tag))
        })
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
            reads_statics: c_bodies().any(|d| d.body.contains("Statics.")) || self.takes_entry(c),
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

    /// The theorem of the emitted C function `lean_name`, to use as a
    /// step where a caller calls it, with the tactic that proves it: the
    /// one its own search would start with. None for a function without
    /// a theorem, or with one that takes more than its arguments (static
    /// objects, the layout's answers unless `adjacency`, axioms of the
    /// Rust side), or whose loop no template takes. With `adjacency`, the
    /// caller takes the layout's answers (`[Achates.Adjacency]`) too, and
    /// gives them on; with `linked`, the callee may give instance binders
    /// values, which its theorem then names ([`Sides::given_summary`]).
    fn step_of(&self, lean_name: &str, adjacency: bool, linked: bool) -> Option<calls::Summary> {
        let (row, goal) = self.pair(self.emitted.get(lean_name)?);
        let (goal, reach) = goal?;
        // A callee that reads the static objects is a step too: its
        // caller reads them through it, so its theorem assumes them, and
        // `Equiv/SlotView.lean` frames them to the call.
        let plain = reach.axioms.is_empty()
            && (adjacency || !row.adjacency)
            && !row.stated
            && (linked || row.linked.is_empty());
        if !plain || matches!(reach.c_loop, CLoop::NoTemplate(_) | CLoop::Untried) {
            return None;
        }
        let rust = row.rust?;
        let Reached { c, r, .. } = self.reached(lean_name, &rust);
        if goal.transport.is_some() {
            return self.transported(lean_name, &rust, goal);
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

    /// The script of a scan of the function's own before calls of
    /// functions that have theorems ([`loops::scan_steps`]): the steps for
    /// a `bstr` through a pointer and for the caller's blocks below its
    /// locals (`Equiv.LocalCStr`) imported, and what the port's loop
    /// reaches unfolded for its passes, though a callee's proof unfolds
    /// it too.
    fn scan_steps_script(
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
        let script =
            loops::scan_steps(c_def, rust, passed, &summaries, &self.c_defs, &self.r_defs).ok()?;
        let mut s = Scripted::of(script, &summaries);
        let pass = lean::reach(
            &self.r_defs,
            &format!("{rust}_loop"),
            &[self.project.r_root.as_str()],
        );
        s.folded.retain(|n| !pass.contains(n));
        s.imports.insert(modules::LOCAL_CSTR_MODULE.0.to_owned());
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
        // A `bstr` through a pointer and `strtoll`: the steps for the C
        // string `bstrtoll` builds in a local for it.
        let slots = passed
            .iter()
            .any(|(_, k)| matches!(k, shape::Passed::BstrRef | shape::Passed::BstrOut));
        if slots && linked.libc.iter().any(|(_, c)| c == modules::STRTOLL) {
            s.imports.insert(modules::LOCAL_CSTR_MODULE.0.to_owned());
        }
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
        if st.passed.iter().any(|(_, k)| *k == shape::Passed::StrList)
            && let Some(s) = self.strlist_script(c_def, rust, st, linked, reach)
        {
            return Some(s);
        }
        if let Some(s) = self.sim_script(c_def, rust, (st, linked), row, reach) {
            return Some(s);
        }
        if linked.binders.is_empty() && linked.emitted.is_empty() {
            return self.plain_script(c_def, rust, st, row, reach);
        }
        if printf::takes(&st.passed) {
            return match self.printf_script(c_def, rust, &st.passed, linked, reach) {
                Ok(s) => Some(s),
                Err(why) => {
                    reach.c_loop = CLoop::NoTemplate(why);
                    None
                }
            };
        }
        let s = self
            .passes_script(c_def, rust, reach)
            .or_else(|| self.asprintf_script(c_def, rust, linked, reach))
            .or_else(|| self.regrow_script(c_def, rust, st, linked, reach))
            .or_else(|| self.linked_script(c_def, rust, &st.passed, linked, reach))
            .or_else(|| self.utf8_script(c_def, rust, &st.passed, linked, reach))
            .or_else(|| self.contract_script(c_def, rust, &st.passed, linked, reach));
        if s.is_none() && reach.c_loop == CLoop::Untried {
            reach.c_loop = CLoop::NoTemplate(LINKED_LOOP.to_owned());
        }
        s
    }

    /// The script where no callee is left a variable or given its
    /// definition, by what the statement passes.
    fn plain_script(
        &self,
        c_def: &Def,
        rust: &str,
        st: &shape::Statement,
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if st.bstr_slots() {
            return self
                .steps_script(c_def, rust, &st.passed, row, reach)
                .map(slotloop::restated)
                .or_else(|| self.slot_loop_script(c_def, rust, &st.passed, row, reach))
                .or_else(|| self.fill_loop_script(c_def, rust, &st.passed, row, reach))
                .or_else(|| self.scan_steps_script(c_def, rust, &st.passed, row, reach));
        }
        if st.writes_bytes() {
            return self.inplace_script(c_def, rust, &st.passed, row, reach);
        }
        self.loop_script(c_def, rust, &st.passed, row, reach)
    }

    /// The methods of the port's outside world that the definitions
    /// `reach`, those `r_def` reaches, call, where `r_def` takes it.
    fn methods(&self, r_def: &Def, reach: &BTreeSet<String>) -> Option<BTreeSet<String>> {
        world::takes_world(r_def)
            .then(|| world::world_methods(reach.iter().filter_map(|n| self.r_defs.get(n))))
    }

    /// What the contracts with the port's outside world add to a goal
    /// whose C side reaches `c_reach`: their module, and the one of the
    /// steps for locals where a body it reaches hands a local to a callee
    /// ([`world::hands_local`]), imported, and their text, in the
    /// theorem's sources.
    fn add_host(
        &self,
        c_reach: &BTreeSet<String>,
        linked: &Linked,
        imports: &mut BTreeSet<String>,
        sources: &mut String,
    ) {
        let locals = c_reach
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .any(|d| world::hands_local(&d.body));
        let modules = [Some(HOST_MODULE), locals.then_some(LOCALS_MODULE)];
        for module in modules.into_iter().flatten() {
            self.add_module(module, imports, sources);
        }
        for (def, module) in modules::HOST_MODULES {
            if linked.host.iter().any(|(_, d)| d == def) {
                self.add_module(module, imports, sources);
            }
        }
    }

    /// The row of one `status.json` entry, and its goal if a template applies.
    pub(super) fn pair(&self, e: &Value) -> (Row, Option<(Goal, Reach)>) {
        let get = |k: &str| e.get(k).and_then(Value::as_str).unwrap_or("").to_owned();
        let (c_name, file, lean_name) = (get("function"), get("file"), get("lean"));
        let rust = self.rust_of(e, &file, &c_name);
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
        let world = self.methods(r_def, &reached.r);
        let errno = errno::kept(world.as_ref(), c_def);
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
        if self.closes(&lean_name) {
            let goal = self.closing_pair(&thm, c_def, &reached, &linked, &mut row);
            return (row, goal);
        }
        let init = self.project.statics_init();
        let mut st = match self.statement(
            &thm,
            (c_def, proto, r_def),
            shape::Reads {
                statics: reached.reach.reads_statics.then_some(init.as_str()),
                adjacency: row.adjacency,
                errno,
            },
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
        if let Some(other) = &self.other {
            let defs: Vec<&Def> = linked
                .emitted
                .iter()
                .filter_map(|n| other.defs.get(n))
                .collect();
            super::carry::carry_linked(&mut st, c_def, &defs, &|n| self.linked_bounds(n));
        }
        self.frame(&mut st, c_def, r_def);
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
                .or_else(|| self.in_range_script(c_def, rust, st, &mut reach))
                .or_else(|| self.sim_script(c_def, rust, (st, linked), row, &mut reach))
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
        self.add_shape_modules(st, &linked.binders, &mut unfold, &mut imports, &mut sources);
        self.add_global_module(&mut imports, &mut sources);
        self.add_linked(linked, &mut unfold, &mut sources);
        // A callee given its emitted definition that is a step stays folded.
        unfold.retain(|n| !folded.contains(n));
        if super::round::replace(&mut unfold) {
            self.add_module(super::round::MODULE, &mut imports, &mut sources);
        }
        self.add_proofs(&imports, &mut sources);
        if !linked.host.is_empty() {
            self.add_host(&c_reach, linked, &mut imports, &mut sources);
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
        self.add_asserts(&unfold, &mut imports, &mut sources);
        let text = links::apply(&st.text, &c_def.name, linked);
        if linked.stated {
            self.add_contract_modules(&text, &mut imports, &mut sources);
        }
        let goal = tokens::quoted(Goal {
            name: thm,
            text,
            unfold,
            sources,
            script,
            transport,
            imports: imports.into_iter().collect(),
            prelude,
            aux: None,
        });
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
        .with_errno(errno::kept(world.as_ref(), c_def))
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
        reads: shape::Reads<'_>,
    ) -> Result<shape::Statement, String> {
        let state = |r: &Def| shape::statement_of(thm, (c_def, proto, r), reads, &self.structs);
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
        if let Some(known) = self.contracts.borrow().get(lean_name) {
            return known.clone();
        }
        let made = self.stated_anew(lean_name);
        let mut contracts = self.contracts.borrow_mut();
        contracts.insert(lean_name.to_owned(), made.clone());
        made
    }

    /// [`Self::stated`], from the two sides.
    fn stated_anew(&self, lean_name: &str) -> Result<Stated, String> {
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
        let name = short_name(lean_name);
        let closing = self.closing_stated(lean_name, name);
        let (text, relations) = closing.map_or_else(
            || {
                let adjacency = e.get("adjacency").and_then(Value::as_bool) == Some(true);
                self.stated_text(name, (c_def, proto, r_def), adjacency)
            },
            Ok,
        )?;
        let s = calls::Summary::of(name, &text, String::new(), Vec::new(), &rust)
            .ok_or_else(|| "the statement is not read back".to_owned())?;
        Ok(Stated {
            binders: s.binders,
            statement: s.statement,
            c: lean_name.to_owned(),
            rust,
            label: format!("`{c_name}` ({base})"),
            relations,
        })
    }

    /// The parameters of the selection's C function `lean_name` whose
    /// length its theorem bounds ([`super::carry`]).
    fn bounds_of(&self, lean_name: &str) -> Vec<String> {
        self.stated(lean_name)
            .map(|s| super::carry::bounded(&s.binders))
            .unwrap_or_default()
    }

    /// The parameters of the first selection's C function `lean_name`
    /// whose length its proved theorem bounds: the theorem a call through
    /// an instance binder takes as a step ([`Sides::linked_summary`]).
    fn linked_bounds(&self, lean_name: &str) -> Vec<String> {
        self.proofs
            .iter()
            .find(|p| p.c == lean_name)
            .and_then(|p| {
                let start = format!("\ntheorem {} ", short_name(&p.theorem));
                let (_, after) = p.text.split_once(&start)?;
                let (binders, _) = after.split_once(" :\n    Equiv.Equal")?;
                Some(super::carry::bounded(binders))
            })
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
    // The first kind that holds, in this order. C strings handed to the
    // outside world start at the struct tier, which has the world's steps.
    [
        (st.struct_tier() || cstr_world::applies(st), Args::Struct),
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
