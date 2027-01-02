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

use super::{Def, Library, Linked, Reached, Row, Sides, cache, calls, links, sha256, sims};
use crate::equiv::blocks;
use crate::equiv::callbacks::{CALLBACKS_BINDER, settle};
use crate::equiv::calls::Summary;
use crate::equiv::lean;
use crate::equiv::links::Terms;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};

mod av;
mod avio;
mod codecs;
mod cookies;
mod create;
mod ctr;
mod file;
mod gcd;
mod given;
mod icy;
mod lavf;
mod made;
mod meta;
mod net;
mod open;
mod playlist;
mod rect;
mod steps;
mod strs;
mod tags;
mod wraps;

use steps::Steps;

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

static WHOLES: [Whole; 39] = [
    av::PRINT_UNSET,
    av::SET_AVDICT,
    avio::CLOSE,
    avio::WRITE,
    avio::SEEK,
    avio::SIZE,
    cookies::LOAD,
    cookies::LAVF,
    create::INSTANCE,
    create::WITH_ARGS,
    ctr::APPLY,
    ctr::PARSE_URL,
    file::FILE,
    icy::ADD_HEADER,
    icy::PROCESS,
    lavf::CONTROL,
    lavf::NETWORK_OPTIONS,
    lavf::OPEN_URL,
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
    net::DISPOSITION,
    open::CLIENT,
    open::NAMED,
    open::NOTHING,
    open::RANGE,
    open::MEMORY,
    open::ENVIRON,
    tags::SET,
    wraps::SLICE,
    wraps::AES_CTR,
    wraps::CONCAT,
];

/// The root of the C side of `common/`.
const COMMON_ROOT: &str = "Common";

/// Those of `common/`, whose port has types of its own.
static COMMON: [Whole; 43] = [
    strs::DUP,
    gcd::GCD,
    gcd::LCM,
    rect::INTERSECTION,
    rect::ROTATE,
    rect::SUBTRACT,
    codecs::ADD,
    codecs::ADD_NEW,
    codecs::APPEND,
    tags::DUP,
    tags::REPLACE,
    tags::CLEAR,
    tags::REMOVE,
    tags::REMOVE_STR,
    tags::GET,
    tags::GET_STR,
    tags::MERGE,
    tags::SET_COMMON,
    tags::SET_STR,
    playlist::FROM_INDEX,
    playlist::STREAM_FLAGS,
    playlist::ADD_PARAM,
    playlist::COUNT,
    playlist::TO_INDEX,
    playlist::FIRST,
    playlist::LAST,
    playlist::REL,
    playlist::NEXT,
    playlist::CMP,
    playlist::INDEXES,
    playlist::SET_CURRENT,
    playlist::PATH,
    playlist::ADD_PARAMS,
    playlist::SET_PARAMS,
    playlist::UNREF,
    playlist::REMOVE,
    playlist::CLEAR_LIST,
    playlist::CLEAR_OTHERS,
    playlist::TRANSFER_TO,
    playlist::TRANSFER_AT,
    playlist::APPEND_LIST,
    playlist::RANDOM_ORDER,
    playlist::ORIGINAL_ORDER,
];

/// The goals for the selection of the C side `c_def`.
fn wholes(c_def: &Def) -> std::slice::Iter<'static, Whole> {
    match c_def.name.split('.').next() {
        Some(COMMON_ROOT) => COMMON.iter(),
        _ => WHOLES.iter(),
    }
}

/// The names a text takes from the two sides: `@C@` and `@R@` the two
/// functions, `@CR@` and `@RR@` their root namespaces, `@NS@` the namespace
/// of the generated theorems, `@P0@`, `@P1@` .. the C side's parameters,
/// `@<definition>@` the hypothesis of the contract that definition states,
/// `@S0@`, `@S1@` .. the theorems of the functions the C side calls, in
/// the order of their first call, `@U0@`, `@U1@` .. the definitions those
/// theorems' own proofs unfold, `@B0@`, `@B1@` .. the same with the block
/// of the view each returns ([`blocks::with_block`]), `@S0.0@` .. those of
/// the functions the first of them calls, `@V0.0@` .. the same with where the
/// view each returns lies in the one it is given ([`super::fill::with_tail`]),
/// `@L0@`, `@L1@` .. the theorems of this selection's functions that the C
/// side calls through a pointer, `@E0@`, `@E1@` .. those of the functions of
/// the first selection it calls, in that order too (`@E0.0@` .. those that
/// the first function it calls calls), `@T0@`, `@T1@` .. the C side's string
/// literals, in the order of their first use, `@K0@` .. the facts that they
/// are strings, and `@I@` the C side's instance binders, for a hypothesis
/// about a function that takes them ([`left_free`]). `@TAGS@` is the namespace of
/// the relations with the port's `MpTags` ([`tags::relations`]).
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
        let left = left.map(|m| format!("nothing for `{m}`"));
        left.map_or(Ok(out), Err)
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
/// ([`crate::equiv::tree_map_add::with_new_block`]).
const NEW_BLOCK_MODULE: &str = "Equiv.TreeKey";

/// The tactic that reads each string literal once, and its file.
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");

/// The module of `own_rules`, and its file.
const RULES_MODULE: (&str, &str) = ("Equiv.OwnRules", "Equiv/OwnRules.lean");

/// `h` with its script run without the tactic rules that only the goal's
/// own `modules` bring: the script was made where they were not.
fn own_rules(h: Summary, modules: &[(&str, &str)]) -> Summary {
    let names: Vec<&str> = modules.iter().map(|(m, _)| *m).collect();
    rules_without(h, &names)
}

/// [`own_rules`] by the modules' names.
fn rules_without(mut h: Summary, names: &[&str]) -> Summary {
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
    wholes(c_def).find(|w| w.takes(c_def)).map(|w| w.given)
}

/// Whether those are the `open` functions, of which the statement says all
/// that the theorem asks: what the world does in them is then no contract of
/// the theorem's own.
pub(super) fn opens_given(c_def: &Def) -> bool {
    given(c_def).is_some_and(given::has_opens)
}

/// Whether the port's definition `n` calls the `open` of a stream.
pub(super) fn opens(n: &str) -> bool {
    n.ends_with(".backend.call_open") || n.ends_with(".backend.call_open2")
}

/// The binders of `c_def`, a definition of `lib`, that one of these goals
/// leaves free, where one may take it: those only the functions need that
/// its statement names, which has a hypothesis about each.
pub(super) fn left_free(c_def: &Def, lib: &Library) -> Option<BTreeSet<String>> {
    let w = wholes(c_def).find(|w| w.takes(c_def))?;
    let given: Vec<&str> = lib
        .defs
        .keys()
        .filter_map(|n| n.strip_prefix(&lib.root))
        .filter(|n| w.statement.contains(&format!("@CR@{n} ")))
        .collect();
    Some(needed_by(&given, c_def, lib))
}

/// The binders of `c_def`, a definition of `lib`, that only the functions
/// `given` need, or the ones it reaches through them.
fn needed_by(given: &[&str], c_def: &Def, lib: &Library) -> BTreeSet<String> {
    if given.is_empty() {
        return BTreeSet::new();
    }
    let mut free: BTreeSet<String> = links::binders(c_def).into_iter().collect();
    free.remove("Adjacency");
    let mut seen = BTreeSet::new();
    let mut todo = vec![c_def.name.clone()];
    while let Some(n) = todo.pop() {
        let is_given = n
            .strip_prefix(&lib.root)
            .is_some_and(|n| given.contains(&n));
        let Some(d) = lib.defs.get(&n).filter(|_| !is_given) else {
            continue;
        };
        if seen.insert(n) {
            free.retain(|b| !d.body.contains(&format!("{b}.call")));
            todo.extend(lean::named_in(
                &lib.defs,
                &d.name,
                &without_strings(&d.body),
            ));
        }
    }
    free
}

/// `body` without what its string literals hold: the address of a function
/// (`Ptr.fn "<name>"`) is no call of it.
fn without_strings(body: &str) -> String {
    body.split('"').step_by(2).collect::<Vec<_>>().join("\"\"")
}

/// The goal that takes the two functions, if one does.
fn whole(c_def: &Def, r_def: &Def) -> Option<&'static Whole> {
    let mut wholes = wholes(c_def);
    wholes.find(|w| w.rust.iter().copied().eq(types(r_def)) && w.takes(c_def))
}

/// A goal, or the name that is not there and the goal needs.
type Made = Result<(Goal, Reach), String>;

/// The row and the goal of a function that a [`Whole`] takes, where `row`
/// says why there is none.
pub(super) fn said(mut row: Row, made: Made) -> (Row, Option<(Goal, Reach)>) {
    if let Err(why) = &made {
        row.status = format!("no template yet: {why}");
    }
    (row, made.ok())
}

impl Sides {
    /// The goal of `c_def` and `r_def` where one is written out whole for
    /// them: `linked` is what the C side's instance arguments are. None
    /// where none takes them, and the reason where one does and a name it
    /// needs is not there.
    pub(super) fn whole_goal(
        &self,
        thm: &str,
        (c_def, r_def): (&Def, &Def),
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Option<Made> {
        let w = whole(c_def, r_def)?;
        // A statement for every client's callbacks takes the contracts of the
        // calls through a client's pointers.
        let mut linked = linked.clone();
        if w.statement.contains(CALLBACKS_BINDER)
            && let Err(why) = settle(&mut linked, true)
        {
            return Some(Err(why));
        }
        Some(self.write_whole(w, thm, (c_def, r_def), reached, &linked, row))
    }

    /// The names that the text of `w` takes from the two sides. A theorem of
    /// `steps` whose block the text asks for (`@B0@`) says it after.
    fn whole_marks(
        &self,
        w: &Whole,
        (c_def, r_def): (&Def, &Def),
        linked: &Linked,
        steps: &mut Steps,
    ) -> Marks {
        let mut marks = vec![
            ("C".to_owned(), c_def.name.clone()),
            ("R".to_owned(), r_def.name.clone()),
            ("CR".to_owned(), self.own.root.clone()),
            ("RR".to_owned(), self.project.r_root.clone()),
            ("NS".to_owned(), self.project.namespace()),
        ];
        let params = c_def.params.iter().filter(|(_, ty)| ty != "Nat");
        marks.extend(
            params
                .enumerate()
                .map(|(i, (n, _))| (format!("P{i}"), n.clone())),
        );
        let mut classes = links::binders(c_def);
        classes.retain(|b| b != "Adjacency");
        let binder = |b: &String| format!("[{}.{b}]", self.own.root);
        let classes: Vec<String> = classes.iter().map(binder).collect();
        marks.push(("I".to_owned(), classes.join(" ")));
        let tags = tags::relations(&self.own.root);
        marks.push(("TAGS".to_owned(), tags.to_owned()));
        for (i, n) in literals(&c_def.body).iter().enumerate() {
            marks.push((format!("T{i}"), format!("{}.{n}", self.own.root)));
            let is_text = n.replace("str_", "cstr_");
            marks.push((format!("K{i}"), format!("{}.{is_text}", self.own.root)));
        }
        let contracts = linked.host.iter().chain(&linked.libc);
        marks.extend(contracts.map(|(hyp, def)| (def.clone(), hyp.clone())));
        self.callee_marks(w, c_def, steps, &mut marks);
        for (i, name) in steps.pointed.iter().enumerate() {
            marks.push((format!("L{i}"), format!("h_{name}")));
        }
        for (mark, h) in &steps.first {
            marks.push((mark.clone(), format!("h_{}", h.name)));
        }
        Marks(marks)
    }

    /// The names of the theorems of the functions `c_def` calls, and of those
    /// they call.
    fn callee_marks(
        &self,
        w: &Whole,
        c_def: &Def,
        steps: &mut Steps,
        marks: &mut Vec<(String, String)>,
    ) {
        let under = |d: &Def| calls::callees(d, &self.c_defs);
        for (i, n) in under(c_def).iter().enumerate() {
            if let Some(h) = steps.own.iter_mut().find(|h| h.is_of(n)) {
                if w.tactic.contains(&format!("@B{i}@")) {
                    *h = blocks::with_block(h);
                }
                marks.push((format!("S{i}"), format!("h_{}", h.name)));
                marks.push((format!("U{i}"), h.unfold.join(", ")));
                marks.push((format!("B{i}"), format!("h_{}", h.name)));
            }
            for (j, n) in self.c_defs.get(n).into_iter().flat_map(&under).enumerate() {
                let Some(h) = steps.own.iter().find(|h| h.is_of(&n)) else {
                    continue;
                };
                marks.push((format!("S{i}.{j}"), format!("h_{}", h.name)));
                marks.push((format!("V{i}.{j}"), format!("h_{}", h.name)));
                if w.tactic.contains(&format!("@V{i}.{j}@")) {
                    steps.tails.push(h.name.clone());
                }
            }
        }
    }

    /// The modules that the goal of `w` imports beside those of `steps`, and
    /// the text the theorem stands on.
    fn whole_modules(
        &self,
        w: &Whole,
        reached: &Reached,
        linked: &Linked,
    ) -> (BTreeSet<String>, String) {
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
        (imports, sources)
    }

    /// The files of the library's modules `named` and of all they import,
    /// those of the selection's own library too.
    pub(super) fn library_files(&self, named: &[String]) -> Vec<std::path::PathBuf> {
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

    fn write_whole(
        &self,
        w: &Whole,
        thm: &str,
        (c_def, r_def): (&Def, &Def),
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Made {
        let mut steps = self.whole_steps(w, c_def, linked)?;
        let marks = self.whole_marks(w, (c_def, r_def), linked, &mut steps);
        let tactic = marks.fill(w.tactic)?;
        let text = format!(
            "/-- `{}` and `{}`. Shape: {}. -/\ntheorem {thm} {} := by\n  TACTIC\n",
            c_def.name,
            r_def.name,
            w.shape,
            marks.fill(w.statement)?,
        );
        let (mut imports, mut sources) = self.whole_modules(w, reached, linked);
        let haves = steps.haves(&mut imports);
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
