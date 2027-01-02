//! The functions a C definition takes as parameters, and the values a
//! theorem gives them.
//!
//! Achates makes a callee a parameter of its caller (an instance binder
//! `[Ext.<name>]`) when the caller's file cannot import the callee's
//! definition: a function of another selection or of libc, one of a later
//! file of the same selection, one of a recursion across files, and every
//! function a struct's function pointer may hold. A theorem about such a
//! definition gives each binder a value:
//!
//! * the callee's own emitted definition, at the caller's fuel, when it
//!   has one whose own binders get values in turn without going round a
//!   recursion: the theorem then assumes nothing about it;
//! * otherwise a variable, with a contract that relates the variable to
//!   the callee's Rust counterpart, as a hypothesis of the theorem: for a
//!   libc function the port models, the hand-written contract of
//!   `Equiv/Contracts.lean`; for a function of the selection, the
//!   statement of the callee's own theorem.
//!
//! A C callee that no call of the port stands for (`av_free`) gets a
//! contract about the C side alone ([`super::calleefn`]).
//!
//! A callee that gets none of these (a libc or `FFmpeg` function the port reaches
//! through a module Aeneas left opaque, a function of another selection
//! that is not emitted) leaves the caller without a theorem, and the row
//! says which.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::Result;

use super::callbacks::{self, Callback};
use super::lean::Def;
use super::{calleefn, errno, worldfn};
use crate::emit::project::{POINTER_DOC, is_pointer_class};

/// C functions, by the names of their Lean definitions, each with the term
/// a statement gives it.
pub(crate) type Terms = &'static [(&'static str, &'static str)];

/// A selection's emitted C as theorems link it.
#[derive(Debug, Clone, Default)]
pub(crate) struct Library {
    /// The root namespace (`Misc`, `Stream`).
    pub(crate) root: String,
    pub(crate) defs: BTreeMap<String, Def>,
    /// Each `Ext.` class of its `Externals.lean`, with the C function its
    /// documentation names.
    pub(crate) classes: BTreeMap<String, String>,
}

impl Library {
    /// The library whose emitted definitions are `defs`, with the classes
    /// of the `Externals.lean` text `externals`.
    pub(crate) fn new(root: &str, defs: BTreeMap<String, Def>, externals: &str) -> Self {
        Self {
            root: root.to_owned(),
            defs,
            classes: classes(externals),
        }
    }

    /// The library of the selection `root` emitted into `dir` (the
    /// directory that holds `<root>/Externals.lean`), if there is one.
    pub(crate) fn load(root: &str, dir: &Path) -> Result<Option<Self>> {
        let base = dir.join(root);
        let externals = base.join("Externals.lean");
        if !externals.is_file() {
            return Ok(None);
        }
        let mut files = Vec::new();
        super::lean_files(&base, &mut files)?;
        Ok(Some(Self::new(
            root,
            super::defs_of(&files)?,
            &crate::fsx::read_to_string(&externals)?,
        )))
    }
}

/// The classes of an `Externals.lean`, each with the C function its
/// documentation (`/-- C function `name`. -/`) names, or the C type of the
/// pointer whose calls it stands for (`void(*)(void*)`).
pub(crate) fn classes(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut named: Option<String> = None;
    let pointer = format!("/-- {POINTER_DOC}`");
    for l in text.lines() {
        if let Some(rest) = l
            .strip_prefix("/-- C function `")
            .or_else(|| l.strip_prefix(pointer.as_str()))
        {
            named = rest.split_once('`').map(|(n, _)| n.to_owned());
        } else if let Some(class) = l
            .strip_prefix("class ")
            .and_then(|r| r.strip_suffix(" where"))
            && let Some(n) = named.take()
        {
            out.insert(class.to_owned(), n);
        }
    }
    out
}

/// The instance binders of an emitted definition, in order: `Adjacency`
/// or an `Ext.` class.
pub(crate) fn binders(def: &Def) -> Vec<String> {
    let header = def
        .text
        .lines()
        .find(|l| l.starts_with("def "))
        .unwrap_or("");
    let before = header.split(" (fuel").next().unwrap_or("");
    before
        .split('[')
        .skip(1)
        .filter_map(|s| s.split_once(']').map(|(b, _)| b.trim().to_owned()))
        .collect()
}

#[path = "links_host.rs"]
mod host;

pub(crate) use host::{
    CANCEL_CHILD, CB_LOOKUP, CONFIG_MADE, GETENV, HOST, HostCall, HostContract, LOG_MADE,
    NAMES_BINDER, OPEN_PATH, RANDOM_BYTES, RAW_TIME, REFERENCES_MADE, STR_LIST,
};

/// A callee's own theorem, as a contract states it.
#[derive(Debug, Clone)]
pub(crate) struct Stated {
    /// The binders of the callee's statement, on one line.
    pub(crate) binders: String,
    /// The statement after the binders, on one line.
    pub(crate) statement: String,
    /// The C function the statement calls (its Lean name).
    pub(crate) c: String,
    pub(crate) rust: String,
    /// The callee in words: its C name and file.
    pub(crate) label: String,
    /// The relations of the struct arguments the statement names.
    pub(crate) relations: Vec<String>,
}

/// What the theorem of one definition gives its instance binders.
#[derive(Debug, Clone, Default)]
pub(crate) struct Linked {
    /// The C function as the statement applies it to `fuel`: its name, or
    /// `@name` with a value for each instance binder.
    pub(crate) head: String,
    /// What the theorem adds to its binders: for each callee left a
    /// variable, its instance binder and its contract.
    pub(crate) binders: Vec<String>,
    /// The contracts, in words, one per callee left a variable.
    pub(crate) contracts: Vec<String>,
    /// For each contract that names a Rust function: the hypothesis and
    /// the function, which a proof leaves folded.
    pub(crate) rust: Vec<(String, String)>,
    /// The emitted definitions given as values, by Lean name.
    pub(crate) emitted: Vec<String>,
    /// A value needs `Adjacency` from the theorem.
    pub(crate) adjacency: bool,
    /// The relations of struct arguments the contracts name.
    pub(crate) relations: Vec<String>,
    /// Which clauses of its contracts the theorem takes beside those
    /// every theorem takes.
    pub(crate) clauses: Vec<clause::When>,
    /// The hypotheses of the libc contracts, each with the definition of
    /// its contract, which a proof unfolds.
    pub(crate) libc: Vec<(String, String)>,
    /// A contract states a callee of the selection.
    pub(crate) stated: bool,
    /// The hypotheses of the contracts with the outside world, each with
    /// the definition of its contract, which a proof unfolds.
    pub(crate) host: Vec<(String, String)>,
    /// A contract takes the world's names for its objects: the theorem
    /// takes them, for every naming.
    pub(crate) names: bool,
    /// The contracts of calls through a pointer a client set, until the
    /// statement says whether they join the theorem's
    /// ([`callbacks::settle`]).
    pub(crate) callbacks: Vec<Callback>,
    /// The classes of calls through a pointer the theorem takes for every
    /// function, in words.
    pub(crate) free: Vec<String>,
    /// Why each callee that only the arms of a call through a pointer for
    /// functions of the selection reach has no value: the theorem takes it
    /// for every function where its statement rules those arms out.
    pub(crate) unreached: Vec<String>,
}

/// A callee left a variable: the class of the binder (with its library's
/// root) and where its contract comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Leaf {
    /// A libc function the port models (an index into [`LIBC`]).
    Libc {
        class: String,
        binder: String,
        root: String,
        libc: usize,
    },
    /// A function the port calls through its outside world (an index
    /// into [`Linker::host_calls`]).
    Host {
        class: String,
        binder: String,
        root: String,
        host: usize,
    },
    /// A function of the selection, with its own theorem's statement.
    Stated {
        class: String,
        binder: String,
        root: String,
        callee: String,
    },
    /// A function the port makes as one of its own that takes the world
    /// (an index into [`worldfn::WORLD_FNS`]).
    WorldFn {
        class: String,
        binder: String,
        root: String,
        idx: usize,
    },
    /// A function that no call of the port stands for (an index into
    /// [`calleefn::CALLEE_FNS`]).
    Callee {
        class: String,
        binder: String,
        root: String,
        idx: usize,
    },
    /// The class of calls through a pointer of the C type `key`.
    Pointer { class: String, key: String },
    /// A callee only a function reaches that the statement has a contract
    /// for: the theorem holds for every one.
    Free { class: String },
    /// A callee only the arms of a call through a pointer for functions of
    /// the selection reach, which has no value (`why`).
    Unreached { class: String, why: String },
}

/// The value of one instance binder, with what it needs from the theorem.
#[derive(Debug, Clone, Default)]
struct Value {
    /// `_` where the theorem has the instance, or `⟨..⟩`.
    term: String,
    leaves: Vec<Leaf>,
    linked: Vec<String>,
    adjacency: bool,
}

impl Value {
    fn hole() -> Self {
        Self {
            term: "_".to_owned(),
            ..Self::default()
        }
    }

    /// A variable with a contract on the C callee alone.
    fn is_callee(&self) -> bool {
        self.term == "_" && matches!(self.leaves.as_slice(), [Leaf::Callee { .. }])
    }

    fn add(&mut self, v: &Self) {
        for l in &v.leaves {
            if !self.leaves.contains(l) {
                self.leaves.push(l.clone());
            }
        }
        for n in &v.linked {
            if !self.linked.contains(n) {
                self.linked.push(n.clone());
            }
        }
        self.adjacency |= v.adjacency;
    }
}

/// Gives instance binders their values, for the definitions of one
/// selection (`own`), which may call into another's (`other`).
///
/// A callee gets its definition only if it is not on a recursion of
/// instance binders (a function that takes itself as a parameter, through
/// a struct's function pointer most often): the value would never end.
/// Each callee's value is computed once.
pub(crate) struct Linker<'a> {
    pub(crate) own: &'a Library,
    pub(crate) other: Option<&'a Library>,
    /// The namespace of the port's `misc/` crate on this selection's Rust
    /// side, where the models of libc functions are.
    pub(crate) misc_crate: String,
    /// The theorem statement of a definition of `own`, by its Lean name,
    /// or why it has none.
    pub(crate) stated: &'a dyn Fn(&str) -> Result<Stated, String>,
    /// The methods of the port's outside world that the theorem's Rust
    /// side reaches, when it takes the world: a callee the port calls
    /// through it takes its contracts with the world, for those methods.
    world: Option<BTreeSet<String>>,
    /// Whether a definition of this selection's Rust side has the name:
    /// a libc function's contract is offered only where the port's model
    /// of it is in the translation. None: every model is.
    rust: Option<&'a dyn Fn(&str) -> bool>,
    /// The port's root namespace, where its functions that take the world
    /// are: none where the theorem offers no such contract.
    port: Option<String>,
    /// The theorem relates the C side's `errno` to the world's, so the
    /// contracts with the world say what each callee does to it.
    errno: bool,
    /// The contracts of [`net::CALLS`] are offered: the theorem's frame
    /// says what they may change.
    net: bool,
    /// Whether the statement relates a cipher's states to the port's keys.
    ciphers: bool,
    /// The C functions the statement gives values of its own, each with its
    /// term.
    given: &'static [Terms],
    /// The binders the theorem holds for every value of.
    free: BTreeSet<String>,
    /// The body of the theorem's own C function, where its statement is
    /// written out whole.
    calls: String,
    /// The value of each callee given its definition, or why it gets none.
    memo: std::cell::RefCell<BTreeMap<String, Result<Value, String>>>,
}

impl<'a> Linker<'a> {
    /// The linker of the selection `own`, calling into `other`.
    pub(crate) fn new(
        own: &'a Library,
        other: Option<&'a Library>,
        misc_crate: String,
        stated: &'a dyn Fn(&str) -> Result<Stated, String>,
    ) -> Self {
        Self {
            own,
            other,
            misc_crate,
            stated,
            world: None,
            rust: None,
            port: None,
            errno: false,
            net: false,
            ciphers: false,
            given: &[],
            free: BTreeSet::new(),
            calls: String::new(),
            memo: std::cell::RefCell::new(BTreeMap::new()),
        }
    }

    /// The linker for a theorem whose Rust side takes the outside world
    /// and reaches the methods `world` of it.
    pub(crate) fn in_world(mut self, world: Option<BTreeSet<String>>) -> Self {
        self.world = world;
        self
    }

    /// The linker for a theorem that relates the two sides' `errno`, or
    /// not.
    pub(crate) const fn with_errno(mut self, errno: bool) -> Self {
        self.errno = errno;
        self
    }

    /// The linker for a theorem that relates a cipher's states to the
    /// port's keys, or not.
    pub(crate) const fn with_ciphers(mut self, ciphers: bool) -> Self {
        self.ciphers = ciphers;
        self
    }

    /// The linker for a theorem whose statement is written out whole, if it
    /// is: it takes the contracts of calls that change an object of the
    /// world's, and gives the C functions `given` names the terms there.
    /// It holds for every value of the binders `free`.
    pub(crate) fn with_whole(
        mut self,
        given: Option<&'static [Terms]>,
        free: BTreeSet<String>,
    ) -> Self {
        self.net = given.is_some();
        self.given = given.unwrap_or_default();
        self.free = free;
        self
    }

    /// The linker for the theorem of the C function whose body is `calls`,
    /// which names the callees it calls itself.
    pub(crate) fn of_body(mut self, calls: &str) -> Self {
        calls.clone_into(&mut self.calls);
        self
    }

    /// The contracts with the outside world a callee may take.
    fn host_calls(&self) -> impl Iterator<Item = &'static HostCall> {
        let own = if self.errno { errno::CALLS } else { HOST };
        let more: &[HostCall] = if self.net { net::CALLS } else { &[] };
        own.iter().chain(more)
    }

    /// The linker whose Rust side has the definitions `rust` names, under
    /// the port's root `port`.
    pub(crate) fn with_rust(mut self, rust: &'a dyn Fn(&str) -> bool, port: &str) -> Self {
        self.rust = Some(rust);
        self.port = Some(port.to_owned());
        self
    }

    /// The values of the instance binders of `def`, a definition of the
    /// selection, or why one has none.
    pub(crate) fn link(&self, def: &Def) -> Result<Linked, String> {
        let mut all = Value::default();
        let mut args = Vec::new();
        let mut arm_only = None;
        for b in binders(def) {
            if self.free.contains(&b) {
                let class = format!("{}.{b}", self.own.root);
                all.leaves.push(Leaf::Free { class });
                args.push("_".to_owned());
                continue;
            }
            let v = match (self.value(&b, self.own), &b) {
                (Ok(v), _) if !v.is_callee() => v,
                (got, b) => {
                    // Where the statement rules the arms out, the theorem
                    // assumes nothing of what only they call.
                    let arm_only =
                        arm_only.get_or_insert_with(|| callbacks::arm_only(def, self.own));
                    if arm_only.contains(b) {
                        self.unreached(b, got.err())
                    } else {
                        got?
                    }
                }
            };
            all.add(&v);
            args.push(v.term);
        }
        let mut out = Linked {
            head: if args.iter().all(|a| a == "_") {
                def.name.clone()
            } else {
                format!("@{} {}", def.name, args.join(" "))
            },
            emitted: all.linked,
            adjacency: all.adjacency,
            clauses: clause::taken(def),
            ..Linked::default()
        };
        for leaf in &all.leaves {
            self.assume(leaf, &mut out)?;
        }
        Ok(out)
    }

    /// The value of the binder `b` that only the arms of a call through a
    /// pointer reach, which has none for `why`, or needs none there.
    fn unreached(&self, b: &str, why: Option<String>) -> Value {
        let class = format!("{}.{b}", self.own.root);
        let why = why.unwrap_or_else(|| {
            format!("`{class}` is called where a pointer holds a function of the selection")
        });
        Value {
            leaves: vec![Leaf::Unreached { class, why }],
            ..Value::hole()
        }
    }

    /// The value of the binder `binder` of a definition of `lib`: `_`
    /// where the theorem has the instance (`Adjacency`, a variable with a
    /// contract), or the callee's definition.
    fn value(&self, binder: &str, lib: &Library) -> Result<Value, String> {
        if binder == "Adjacency" {
            return Ok(Value {
                adjacency: true,
                ..Value::hole()
            });
        }
        let c_name = lib
            .classes
            .get(binder)
            .ok_or_else(|| format!("no class `{binder}` among the externals"))?;
        if let Some(v) = self.given_term(binder, c_name, lib) {
            return Ok(v);
        }
        let class = format!("{}.{binder}", lib.root);
        let leaf = |v: Leaf| Value {
            leaves: vec![v],
            ..Value::hole()
        };
        if is_pointer_class(c_name) {
            return Ok(leaf(Leaf::Pointer {
                class,
                key: c_name.clone(),
            }));
        }
        // A function may have two contracts: by the port's model of it, and
        // by what it does alone, for a port that does the same without one.
        let of_name = || LIBC.iter().enumerate().filter(|(_, l)| l.c == c_name);
        let model = |l: &libc::Libc| l.model(&self.misc_crate);
        let here = |l: &libc::Libc| {
            let (model, rust) = (model(l), self.rust);
            model.is_none_or(|m| rust.is_none_or(|has| has(&m)))
        };
        if let Some((libc, _)) = of_name().find(|(_, l)| here(l)) {
            return Ok(leaf(Leaf::Libc {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                libc,
            }));
        }
        if let Some(model) = of_name().find_map(|(_, l)| model(l)) {
            return Err(format!(
                "`{c_name}`'s contract names the port's `{model}`, which this selection's \
                 translation does not have"
            ));
        }
        if let Some(idx) = self.world_fn(c_name) {
            return Ok(leaf(Leaf::WorldFn {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                idx,
            }));
        }
        if let Some(idx) = calleefn::find(
            c_name,
            self.net,
            !self.given.is_empty(),
            self.calls.contains(&format!("Ext.{c_name}.call")),
        ) {
            return Ok(leaf(Leaf::Callee {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                idx,
            }));
        }
        // The world's contract comes before an emitted definition: the
        // world keeps what that definition reads in the model's memory
        // (`mp_cancel_test`'s flag).
        let host = self.host_calls().position(|h| h.c == c_name);
        if let (Some(host), true) = (host, self.world.is_some()) {
            return Ok(leaf(Leaf::Host {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                host,
            }));
        }
        self.emitted_or_stated(binder, c_name, lib, host.is_some())
    }

    /// The value of `binder`, the C function `c_name`: its emitted definition,
    /// or the contract the theorem states for it. `host`: the port calls it
    /// through its outside world.
    fn emitted_or_stated(
        &self,
        binder: &str,
        c_name: &str,
        lib: &Library,
        host: bool,
    ) -> Result<Value, String> {
        let Some((callee, clib)) = self.find(c_name, lib) else {
            return Err(if host {
                format!(
                    "the port calls {c_name} through its outside world, which the Rust side does not take"
                )
            } else {
                format!("callees with neither a definition nor a contract ({c_name})")
            });
        };
        // A definition of another selection that reads that selection's
        // static objects is refused only where it is otherwise usable: a
        // callee whose own callees get no value says that instead.
        if !self.recursive(callee, clib)
            && let Ok(v) = self.instance(callee, clib)
        {
            if let Some(object) = self.foreign_statics(callee, clib) {
                return Err(format!(
                    "`{c_name}`, as the {} selection emits it, reads that selection's static \
                     object `{object}`, which is not in this selection's memory",
                    clib.root
                ));
            }
            return Ok(v);
        }
        if clib.root != self.own.root {
            return Err(format!(
                "callees with neither a definition nor a contract ({c_name})"
            ));
        }
        Ok(Value {
            leaves: vec![Leaf::Stated {
                class: format!("{}.{binder}", lib.root),
                binder: binder.to_owned(),
                root: lib.root.clone(),
                callee: callee.name.clone(),
            }],
            ..Value::hole()
        })
    }

    /// The value of `binder`, the C function `c_name`, where the statement
    /// gives it a term.
    fn given_term(&self, binder: &str, c_name: &str, lib: &Library) -> Option<Value> {
        let mut given = self.given.iter().copied().flatten();
        let (_, term) = given.find(|(c, _)| *c == c_name)?;
        // One the statement says nothing of: any function of its type.
        if *term == "_" {
            return Some(Value {
                leaves: vec![Leaf::Pointer {
                    class: format!("{}.{binder}", lib.root),
                    key: c_name.to_owned(),
                }],
                ..Value::hole()
            });
        }
        // A term of the library's stands for the emitted definition, so
        // the statement takes what that one's own callees need.
        let own = self
            .find(c_name, lib)
            .filter(|(d, l)| term.starts_with("Equiv.") && !self.recursive(d, l));
        let own = own.and_then(|(d, l)| self.instance(d, l).ok());
        Some(Value {
            term: format!("⟨{term} fuel⟩"),
            ..own.unwrap_or_default()
        })
    }

    /// `callee` with the values of its own binders, once per callee.
    fn instance(&self, callee: &Def, lib: &Library) -> Result<Value, String> {
        if let Some(v) = self.memo.borrow().get(&callee.name) {
            return v.clone();
        }
        let mut v = Value::default();
        let mut args = Vec::new();
        let mut failed = None;
        for b in binders(callee) {
            match self.value(&b, lib) {
                Ok(arg) => {
                    v.add(&arg);
                    args.push(arg.term);
                }
                Err(why) => {
                    failed = Some(why);
                    break;
                }
            }
        }
        let out = if let Some(why) = failed {
            Err(why)
        } else {
            v.term = format!("⟨{}⟩", applied(&callee.name, &args));
            v.linked.push(callee.name.clone());
            Ok(v)
        };
        self.memo
            .borrow_mut()
            .insert(callee.name.clone(), out.clone());
        out
    }

    /// The callee of each instance binder of `def`, a definition of `lib`.
    fn callees<'b>(&'b self, def: &Def, lib: &'b Library) -> Vec<(&'b Def, &'b Library)> {
        binders(def)
            .iter()
            .filter_map(|b| lib.classes.get(b))
            .filter_map(|n| self.find(n, lib))
            .collect()
    }

    /// A static object of another selection that `def`, a definition of
    /// that selection (`lib`), reads, or a function its body calls does.
    /// Each selection numbers its own static objects' blocks, so in this
    /// selection's memory that block holds something else (misc's
    /// `"://"` is stream's `"Icy-MetaInt"`). The functions `def` takes as
    /// binders get their values, and this check, in turn.
    fn foreign_statics(&self, def: &Def, lib: &Library) -> Option<String> {
        if lib.root == self.own.root {
            return None;
        }
        let statics = format!("{}.Statics.", lib.root);
        super::lean::reach(&lib.defs, &def.name, &[])
            .into_iter()
            .find(|n| n.starts_with(&statics))
    }

    /// `def` takes itself as a parameter, through the binders of the
    /// callees it takes.
    fn recursive(&self, def: &Def, lib: &Library) -> bool {
        let mut seen: Vec<String> = Vec::new();
        let mut todo = self.callees(def, lib);
        while let Some((d, l)) = todo.pop() {
            if d.name == def.name {
                return true;
            }
            if seen.contains(&d.name) {
                continue;
            }
            seen.push(d.name.clone());
            todo.extend(self.callees(d, l));
        }
        false
    }

    /// The emitted definition of the C function `c_name`, which a
    /// definition of `lib` calls: a name with a dot is one of `lib`'s own
    /// (`Stream_c.stream_read`); a plain one is an external function,
    /// defined by one `.c` file of `lib`, this selection or the other.
    fn find<'b>(&'b self, c_name: &str, lib: &'b Library) -> Option<(&'b Def, &'b Library)> {
        if c_name.contains('.') {
            return lib
                .defs
                .get(&format!("{}.{c_name}", lib.root))
                .map(|d| (d, lib));
        }
        let libs = [Some(lib), Some(self.own), self.other];
        libs.into_iter().flatten().find_map(|l| {
            let mut found = l.defs.values().filter(|d| {
                let mut parts = d.name.rsplit('.');
                parts.next() == Some(c_name) && parts.next().is_some_and(|ns| ns.ends_with("_c"))
            });
            match (found.next(), found.next()) {
                (Some(d), None) => Some((d, l)),
                _ => None,
            }
        })
    }

    /// The entry of [`worldfn::WORLD_FNS`] for the C callee `c`, where the
    /// Rust side takes the world and the port's translation has the
    /// entry's function.
    fn world_fn(&self, c: &str) -> Option<usize> {
        let idx = worldfn::find(c)?;
        let (w, port) = (worldfn::WORLD_FNS.get(idx)?, self.port.as_deref()?);
        let has = self
            .rust
            .is_none_or(|has| has(&worldfn::rust_name(w, port)));
        let related = if w.world {
            self.world.is_some()
        } else {
            self.net || self.ciphers
        };
        (related && has).then_some(idx)
    }

    /// The hypothesis name of the contract of `binder` of the library
    /// `root`.
    fn name(&self, binder: &str, root: &str) -> String {
        let ident = binder
            .trim_start_matches("Ext.")
            .trim_start_matches('«')
            .trim_end_matches('»');
        if root == self.own.root {
            format!("contract_{ident}")
        } else {
            format!("contract_{ident}_{}", root.to_lowercase())
        }
    }

    /// The instance binder and the contract of a callee left a variable.
    fn assume(&self, leaf: &Leaf, out: &mut Linked) -> Result<(), String> {
        match leaf {
            Leaf::Libc {
                class,
                binder,
                root,
                libc,
            } => {
                if let Some(l) = LIBC.get(*libc) {
                    let args = l.args_of(&self.calls, root)?;
                    let h = self.name(binder, root);
                    assume::libc((l, &args), class, &h, &self.misc_crate, out);
                }
            }
            Leaf::Host {
                class,
                binder,
                root,
                host,
            } => {
                if let Some(hc) = self.host_calls().nth(*host) {
                    let h = self.name(binder, root);
                    assume::host(hc, class, root, &h, self.world.as_ref(), out);
                }
            }
            Leaf::WorldFn {
                class,
                binder,
                root,
                idx,
            } => {
                if let (Some(w), Some(port)) = (worldfn::WORLD_FNS.get(*idx), &self.port) {
                    let h = self.name(binder, root);
                    worldfn::assume(w, class, root, port, &h, out);
                }
            }
            Leaf::Callee {
                class,
                binder,
                root,
                idx,
            } => {
                if let Some(w) = calleefn::CALLEE_FNS.get(*idx) {
                    calleefn::assume(w, class, &self.name(binder, root), out);
                }
            }
            Leaf::Pointer { class, key } => {
                out.binders.push(format!("[{class}]"));
                match callbacks::callback(class, key, self.world.as_ref()) {
                    Some(c) => out.callbacks.push(c),
                    None => out.free.push(callbacks::free_label(class, key)),
                }
            }
            Leaf::Free { class } => out.binders.push(format!("[{class}]")),
            Leaf::Unreached { class, why } => {
                out.binders.push(format!("[{class}]"));
                out.unreached.push(why.clone());
            }
            Leaf::Stated {
                class,
                binder,
                root,
                callee,
            } => {
                let s = (self.stated)(callee).map_err(|why| {
                    format!("a callee left a parameter has no contract ({callee}: {why})")
                })?;
                assume::stated(&s, class, &self.name(binder, root), out);
            }
        }
        Ok(())
    }
}

/// A definition applied to `fuel` with the values of its instance
/// binders: by name where every value comes from the theorem's own.
fn applied(name: &str, args: &[String]) -> String {
    if args.iter().all(|a| a == "_") {
        format!("{name} fuel")
    } else {
        format!("@{name} {} fuel", args.join(" "))
    }
}

#[path = "links_apply.rs"]
mod apply;
#[path = "links_assume.rs"]
mod assume;
pub(crate) use apply::apply;

#[path = "links_clause.rs"]
mod clause;
pub(crate) use clause::clause_name;

#[path = "links_config.rs"]
mod config;
pub(crate) use config::NET_MODULE;

#[path = "links_net.rs"]
mod net;
pub(crate) use net::{MODULE as AVIO, OPEN_MODULE};

#[path = "links_libc.rs"]
mod libc;
pub(crate) use libc::{AV_GCD, LIBC, STRSTR};

#[cfg(test)]
#[path = "links_tests.rs"]
mod tests;
