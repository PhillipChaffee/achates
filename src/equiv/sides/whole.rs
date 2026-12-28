//! Goals written out whole: a statement and a tactic for the functions
//! whose arguments no template of [`super::shape`] states, or whose
//! statement needs more than its arguments' types say (a member of the
//! struct that the outside world changes, a table behind a pointer).
//!
//! A [`Whole`] takes a function by the types of its parameters in C and in
//! the port and by the C side's operations ([`sims::ops`]), as the step
//! templates do; the names of the locals, the constants and the functions
//! called may be any. Its text has a mark for each name it takes from the
//! two sides ([`Marks`]).

use std::collections::BTreeSet;

use super::{Def, Linked, Reached, Row, Sides, cache, calls, fill, links, sha256, sims};
use crate::equiv::links::Terms;
use crate::equiv::blocks;
use crate::equiv::callbacks::{CALLBACKS_BINDER, settle};
use crate::equiv::calls::Summary;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree_map_add;

mod avio;
mod create;
mod ctr;
mod file;
mod given;
mod icy;
mod lavf;
mod made;
mod meta;
mod open;
mod tags;
mod wraps;

/// One such goal.
pub(super) struct Whole {
    /// The C side's operations, in order.
    ops: &'static str,
    /// The types of the parameters in C, without the fuel.
    c: &'static [&'static str],
    /// The types of the port's parameters.
    rust: &'static [&'static str],
    /// The library's modules the text names, each with its file. What they
    /// import enters the theorem's sources with them.
    modules: &'static [(&'static str, &'static str)],
    /// The text names the relations of the port's structs.
    structs: bool,
    /// The C side may compare two pointers, which the layout may answer.
    adjacency: bool,
    /// The library has its own theorems of functions the C side calls: only
    /// the callees' theorems the text names are made.
    named_only: bool,
    /// The C functions, by the names of their Lean definitions, that the
    /// statement gives terms of its own binders, each a function of the fuel.
    given: &'static [Terms],
    /// What the row says of the arguments and the result.
    shape: &'static str,
    /// What the theorem asks of its arguments, in words.
    preconditions: &'static [&'static str],
    /// The binders and the statement, from after the theorem's name.
    statement: &'static str,
    /// The proof.
    tactic: &'static str,
}

const WHOLES: [Whole; 27] = [
    avio::WRITE,
    create::INSTANCE,
    create::WITH_ARGS,
    ctr::APPLY,
    ctr::PARSE_URL,
    file::FILE,
    icy::ADD_HEADER,
    icy::PROCESS,
    lavf::CONTROL,
    lavf::READ_ICY,
    lavf::STREAM_CONTROL,
    made::CREATE,
    made::OUTPUT,
    made::MEMORY_OPEN,
    made::CONCAT_OPEN,
    made::READ_FILE2,
    made::READ_FILE,
    meta::GET,
    meta::PARSE,
    open::CLIENT,
    open::RANGE,
    open::MEMORY,
    open::ENVIRON,
    tags::SET,
    wraps::SLICE,
    wraps::AES_CTR,
    wraps::CONCAT,
];

/// The names a text takes from the two sides: `@C@` and `@R@` the two
/// functions, `@CR@` and `@RR@` their root namespaces, `@NS@` the namespace
/// of the generated theorems, `@P0@`, `@P1@` .. the C side's parameters,
/// `@<definition>@` the hypothesis of the contract that definition states,
/// `@S0@`, `@S1@` .. the theorems of the functions the C side calls, in
/// the order of their first call, `@U0@`, `@U1@` .. the definitions those
/// theorems' own proofs unfold, `@B0@`, `@B1@` .. the same with the block
/// of the view each returns ([`blocks::with_block`]), `@S0.0@` .. those of
/// the functions the first of them calls, `@V0.0@` .. the same with where the
/// view each returns lies in the one it is given ([`fill::with_tail`]), and `@E0@`, `@E1@` .. those of the
/// functions of the first selection it calls, in that order too (`@E0.0@` ..
/// those that the first function it calls calls), and
/// `@T0@`, `@T1@` .. the C side's string literals, in the order of their
/// first use, `@K0@` .. the facts that they are strings, and `@L0@`, `@L1@` .. the theorems of this selection's functions
/// that the C side calls through a pointer.
struct Marks(Vec<(String, String)>);

impl Marks {
    fn fill(&self, text: &str) -> Result<String, String> {
        let mut out = text.to_owned();
        for (mark, name) in &self.0 {
            out = out.replace(&format!("@{mark}@"), name);
        }
        // Lean's own `@` is before a name and has a space before the next.
        let word = |c: char| c.is_alphanumeric() || c == '.' || c == '_';
        let mut between = out.split('@').skip(1);
        let left = between.find(|m| !m.is_empty() && m.chars().all(word));
        left.map_or(Ok(out.clone()), |m| Err(format!("nothing for `{m}`")))
    }
}

/// The types of the parameters of `d`, but for the fuel.
fn types(d: &Def) -> impl Iterator<Item = &str> {
    let types = d.params.iter().map(|(_, ty)| ty.as_str());
    types.filter(|ty| *ty != "Nat")
}

/// The string literals `body` names (`Statics.str_<number>`), in the order of
/// their first use.
fn literals(body: &str) -> Vec<&str> {
    const NAME: &str = "Statics.str_";
    let mut found: Vec<&str> = Vec::new();
    for (at, _) in body.match_indices(NAME) {
        let number = at + NAME.len();
        let digits = body[number..].bytes().take_while(u8::is_ascii_digit);
        let name = &body[at..number + digits.count()];
        if !found.contains(&name) {
            found.push(name);
        }
    }
    found
}

/// The module of the tactic that proves where a copied string lies
/// ([`tree_map_add::with_new_block`]).
const NEW_BLOCK_MODULE: &str = "Equiv.TreeKey";

/// The module of `own_rules`, and its file.
const RULES_MODULE: (&str, &str) = ("Equiv.OwnRules", "Equiv/OwnRules.lean");

/// `h` with its script run without the tactic rules that only the goal's
/// own `modules` bring: the script was made where they were not.
fn own_rules(mut h: Summary, modules: &[(&str, &str)]) -> Summary {
    let names: Vec<&str> = modules.iter().map(|(m, _)| *m).collect();
    let script: Vec<String> = h.tactic.lines().map(|l| format!("  {l}")).collect();
    h.tactic = format!("own_rules [{}] =>\n{}", names.join(", "), script.join("\n"));
    h.imports.push(RULES_MODULE.0.to_owned());
    h
}

impl Whole {
    /// It takes the C side `c_def`.
    fn takes(&self, c_def: &Def) -> bool {
        let ops = sims::ops(&c_def.body);
        self.c.iter().copied().eq(types(c_def)) && self.ops.split_whitespace().eq(ops.iter())
    }
}

/// The terms the statement of the goal that may take the C side `c_def`
/// gives functions it calls ([`Whole::given`]), if one may take it.
pub(super) fn given(c_def: &Def) -> Option<&'static [Terms]> {
    WHOLES.iter().find(|w| w.takes(c_def)).map(|w| w.given)
}

/// The goal that takes the two functions, if one does.
fn whole(c_def: &Def, r_def: &Def) -> Option<&'static Whole> {
    let mut wholes = WHOLES.iter();
    wholes.find(|w| w.rust.iter().copied().eq(types(r_def)) && w.takes(c_def))
}

impl Sides {
    /// The goal of `c_def` and `r_def` where one is written out whole for
    /// them: `linked` is what the C side's instance arguments are. None
    /// where none takes them, and no goal where one does and a name it needs
    /// is not there, which `row` then says.
    pub(super) fn whole_goal(
        &self,
        thm: &str,
        (c_def, r_def): (&Def, &Def),
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Option<Option<(Goal, Reach)>> {
        let w = whole(c_def, r_def)?;
        // A statement for every client's callbacks takes the contracts of the
        // calls through a client's pointers.
        let mut linked = linked.clone();
        if w.statement.contains(CALLBACKS_BINDER) {
            settle(&mut linked, true).ok()?;
        }
        let made = self.write_whole(w, thm, (c_def, r_def), reached, &linked, row);
        if let Err(why) = &made {
            row.status = format!("no template yet: {why}");
        }
        Some(made.ok())
    }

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
        let callee = |n: &String| self.callee(n, w.adjacency, &linked.emitted);
        let mut steps: Vec<Summary> = names.iter().filter_map(callee).collect();
        self.named_by_module(&names, w.adjacency, &mut steps);
        steps
    }

    /// The files of the library's modules `named` and of all they import,
    /// those of the selection's own library too.
    fn library_files(&self, named: &[String]) -> Vec<std::path::PathBuf> {
        let ((dir, lib), own) = (self.project.library(), self.project.proved_lib());
        let mut files = Vec::new();
        let mut roots = named.to_vec();
        if own != lib {
            files = cache::imported(&self.project.out.join(&own), &own, named).unwrap_or_default();
            for file in &files {
                let text = crate::fsx::read_to_string(file).unwrap_or_default();
                let imports = text.lines().filter_map(|l| l.strip_prefix("import "));
                roots.extend(imports.map(|m| m.trim().to_owned()));
            }
        }
        files.extend(cache::imported(&dir, lib, &roots).unwrap_or_default());
        files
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
    /// that the text of `w` names ([`Marks`]): of the first, as their own
    /// theorems state them.
    fn named_steps(&self, w: &Whole, c_def: &Def, linked: &Linked) -> Vec<Summary> {
        let named = |marks: &[String]| marks.iter().any(|m| w.tactic.contains(m));
        let mut summaries = Vec::new();
        // A callee's theorem may name the definition of a function that this
        // statement gives a term: the text says why the two are one.
        let mut known = linked.emitted.clone();
        known.extend(w.given.iter().copied().flatten().map(|(c, _)| format!("{}.{c}", self.own.root)));
        for (i, n) in calls::callees(c_def, &self.c_defs).iter().enumerate() {
            if named(&[format!("@S{i}@"), format!("@B{i}@")]) {
                summaries.extend(self.callee(n, w.adjacency, &known));
            }
            if !named(&[format!("@S{i}."), format!("@V{i}.")]) {
                continue;
            }
            let Some(d) = self.c_defs.get(n) else {
                continue;
            };
            let mut steps = self.imported_steps(d, w.adjacency);
            let given = self.steps_of(d, w.adjacency, &linked.emitted);
            for h in given {
                if !steps.iter().any(|s| s.name == h.name) {
                    steps.push(h);
                }
            }
            for (j, n) in calls::callees(d, &self.c_defs).iter().enumerate() {
                let h = steps.iter().find(|h| h.is_of(n));
                if named(&[format!("@V{i}.{j}@")]) {
                    summaries.extend(h.map(blocks::with_block));
                } else if named(&[format!("@S{i}.{j}@")]) {
                    summaries.extend(h.cloned());
                }
            }
        }
        self.by_module(c_def, w.adjacency, &mut summaries);
        summaries
    }

    fn write_whole(
        &self,
        w: &Whole,
        thm: &str,
        (c_def, r_def): (&Def, &Def),
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let callees = calls::callees(c_def, &self.c_defs);
        let mut summaries = if w.named_only {
            self.named_steps(w, c_def, linked)
        } else {
            self.all_steps(w, c_def, linked)
        };
        let mut marks = vec![
            ("C".to_owned(), c_def.name.clone()),
            ("R".to_owned(), r_def.name.clone()),
            ("CR".to_owned(), self.own.root.clone()),
            ("RR".to_owned(), self.project.r_root.clone()),
            ("NS".to_owned(), self.project.namespace()),
        ];
        // The theorem of a copied string says which block the copy is in.
        if w.modules.iter().any(|(m, _)| *m == NEW_BLOCK_MODULE) {
            for n in &callees {
                let own = self.summary(n, false);
                if let Some(new) = own.and_then(|h| tree_map_add::with_new_block(&h)) {
                    summaries
                        .iter_mut()
                        .filter(|h| h.is_of(n))
                        .for_each(|h| *h = new.clone());
                }
            }
        }
        // The script of a loop that fills an allocation, or of a callee that
        // writes a view through a pointer, stands here with the steps it was
        // made with.
        let own = |h: &Summary| {
            ["\nfill_start", "\nslot_run"]
                .iter()
                .any(|s| h.tactic.contains(s))
        };
        let others: Vec<(&str, &str)> = w
            .modules
            .iter()
            .copied()
            .filter(|m| *m != fill::MODULE)
            .collect();
        summaries = summaries
            .into_iter()
            .map(|h| if own(&h) { own_rules(h, &others) } else { h })
            .collect();
        let params = c_def.params.iter().filter(|(_, ty)| ty != "Nat");
        marks.extend(
            params
                .enumerate()
                .map(|(i, (n, _))| (format!("P{i}"), n.clone())),
        );
        for (i, n) in literals(&c_def.body).iter().enumerate() {
            marks.push((format!("T{i}"), format!("{}.{n}", self.own.root)));
            let is_text = n.replace("str_", "cstr_");
            marks.push((format!("K{i}"), format!("{}.{is_text}", self.own.root)));
        }
        let contracts = linked.host.iter().chain(&linked.libc);
        marks.extend(contracts.map(|(hyp, def)| (def.clone(), hyp.clone())));
        let under = |d: &Def| calls::callees(d, &self.c_defs);
        let mut tails = Vec::new();
        for (i, n) in callees.iter().enumerate() {
            if let Some(h) = summaries.iter_mut().find(|h| h.is_of(n)) {
                if w.tactic.contains(&format!("@B{i}@")) {
                    *h = blocks::with_block(h);
                }
                marks.push((format!("S{i}"), format!("h_{}", h.name)));
                marks.push((format!("U{i}"), h.unfold.join(", ")));
                marks.push((format!("B{i}"), format!("h_{}", h.name)));
            }
            for (j, n) in self.c_defs.get(n).into_iter().flat_map(&under).enumerate() {
                if let Some(h) = summaries.iter().find(|h| h.is_of(&n)) {
                    marks.push((format!("S{i}.{j}"), format!("h_{}", h.name)));
                    marks.push((format!("V{i}.{j}"), format!("h_{}", h.name)));
                    if w.tactic.contains(&format!("@V{i}.{j}@")) {
                        tails.push(h.name.clone());
                    }
                }
            }
        }
        for (i, h) in self.through_pointers(w, c_def, linked).iter().enumerate() {
            marks.push((format!("L{i}"), format!("h_{}", h.name)));
            summaries.push(h.clone());
        }
        for (i, n) in callees.iter().enumerate() {
            let of = |j: usize| format!("E{i}.{j}");
            let Some(d) = self.c_defs.get(n) else {
                continue;
            };
            if !w.tactic.contains(&format!("@{}@", of(0))) {
                continue;
            }
            let steps = self.first_selections(d, linked)?;
            for (j, h) in steps.into_iter().enumerate() {
                marks.push((of(j), format!("h_{}", h.name)));
                summaries.push(own_rules(h, w.modules));
            }
        }
        if w.tactic.contains("@E0@") {
            for (i, h) in self
                .first_selections(c_def, linked)?
                .into_iter()
                .enumerate()
            {
                marks.push((format!("E{i}"), format!("h_{}", h.name)));
                summaries.push(own_rules(h, w.modules));
            }
        }
        let marks = Marks(marks);
        let tactic = marks.fill(w.tactic)?;
        let have = |h: &Summary| match h.have(&[]) {
            text if tails.contains(&h.name) => fill::with_tail(&text),
            text => text,
        };
        let haves: String = summaries.iter().map(have).collect();
        let text = format!(
            "/-- `{}` and `{}`. Shape: {}. -/\ntheorem {thm} {} := by\n  TACTIC\n",
            c_def.name,
            r_def.name,
            w.shape,
            marks.fill(w.statement)?,
        );
        let (mut imports, mut sources) = (BTreeSet::new(), reached.sources.clone());
        if !linked.host.is_empty() {
            self.add_host(&reached.c, linked, &mut imports, &mut sources);
        }
        let named: Vec<String> = w.modules.iter().map(|(m, _)| (*m).to_owned()).collect();
        for file in self.library_files(&named) {
            let text = crate::fsx::read_to_string(&file).unwrap_or_default();
            sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
        }
        imports.extend(named);
        if w.structs {
            let module = self.structs_text().unwrap_or_default();
            sources = sha256::hex(format!("{sources}\n{module}").as_bytes());
            imports.insert(self.project.structs_module());
        }
        for h in &summaries {
            imports.extend(h.imports.iter().cloned());
        }
        if imports.contains(RULES_MODULE.0) {
            self.add_module(RULES_MODULE, &mut imports, &mut sources);
        }
        self.add_imported_modules(&mut imports, &mut sources);
        self.add_proved_texts(&imports, &mut sources);
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(w.shape.to_owned());
        row.preconditions = w.preconditions.iter().map(|p| (*p).to_owned()).collect();
        row.contracts.clone_from(&linked.contracts);
        row.linked.clone_from(&linked.emitted);
        row.stated = linked.stated;
        let goal = Goal {
            name: thm.to_owned(),
            text: links::apply(&text, &c_def.name, linked),
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(haves + &tactic),
            transport: None,
            imports: imports.into_iter().collect(),
            prelude: None,
            aux: None,
        };
        Ok((goal, reach))
    }
}

#[cfg(test)]
#[path = "whole_tests.rs"]
mod tests;
