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
//! A callee that gets neither (a libc or `FFmpeg` function the port reaches
//! through a module Aeneas left opaque, a function of another selection
//! that is not emitted) leaves the caller without a theorem, and the row
//! says which.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use anyhow::Result;

use super::lean::Def;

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
/// documentation (`/-- C function `name`. -/`) names.
pub(crate) fn classes(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut named: Option<String> = None;
    for l in text.lines() {
        if let Some(rest) = l.strip_prefix("/-- C function `") {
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

/// A libc function the port models, with the contract that relates it to
/// the model.
pub(crate) struct Libc {
    pub(crate) c: &'static str,
    /// The contract's definition, applied to the C callee and the port's
    /// function.
    pub(crate) contract: &'static str,
    /// What the definition takes before them: terms that name the port's
    /// types, with `{misc}` for the crate the model is in.
    pub(crate) args: &'static str,
    /// The port's model, below the crate that ports `misc/`.
    pub(crate) rust: &'static str,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The libc functions (and one of `FFmpeg`'s) a theorem may take with a
/// contract. Each contract claims only what the function's documentation
/// fixes or what was checked against the compiled library
/// (`docs/research/contract-check/`).
pub(crate) const LIBC: &[Libc] = &[
    Libc {
        c: "strncasecmp",
        contract: "Equiv.Contract.strncasecmp",
        args: "",
        rust: "clib.strncasecmp",
        words: "returns what the port's `clib::strncasecmp` returns on the bytes it reads, and \
                writes nothing: the difference of the first two bytes that differ after \
                `tolower`, as glibc gives it, where `tolower` changes only `A` to `Z` (in the C \
                locale and C.UTF-8)",
    },
    Libc {
        c: "strcasecmp",
        contract: "Equiv.Contract.strcasecmp",
        args: "",
        rust: "clib.strcasecmp",
        words: "returns what the port's `clib::strcasecmp` returns on two C strings, and writes \
                nothing: the difference of the first two bytes that differ after `tolower`, as \
                glibc gives it, where `tolower` changes only `A` to `Z` (in the C locale and \
                C.UTF-8)",
    },
    Libc {
        c: "memrchr",
        contract: "Equiv.Contract.memrchr",
        args: "",
        rust: "clib.memrchr",
        words: "returns, for a count at most the length of the bytes it reads, the pointer to \
                the last of those bytes equal to `(unsigned char) c` or NULL, as the port's \
                `clib::memrchr` finds it, and writes nothing",
    },
    Libc {
        c: "strtoll",
        contract: "Equiv.Contract.strtoll",
        args: "{misc}.clib.Strtoll.value {misc}.clib.Strtoll.consumed",
        rust: "clib.strtoll",
        words: "on a C string and 8 writable bytes at `endptr`, returns the value the port's \
                `clib::strtoll` returns (glibc's `__isoc23_strtoll`, which mpv's build calls), \
                writes no byte but those 8, and for a base of 0 or 2 to 36 leaves there the \
                string's pointer moved by the bytes the number took",
    },
    Libc {
        c: "av_log2",
        contract: "Equiv.Contract.avLog2",
        args: "",
        rust: "common.mp_log2",
        words: "(`FFmpeg`'s, which libavutil's `PUT_UTF8` calls) returns the floor of the base-2 \
                logarithm, 0 for 0, what the port's `mp_log2` returns on any value with the same \
                floor, and writes nothing",
    },
];

/// A function outside the selection that the port calls through its
/// outside world (the trait `Host`, `host.Host` in Lean): the contracts
/// that relate the C callee to the world's methods, in
/// `Equiv/Host.lean`. A theorem takes them only when its Rust side takes
/// the world; each contract holds for every state of the world.
pub(crate) struct HostCall {
    pub(crate) c: &'static str,
    /// The contracts, one for each method of the world the port calls for
    /// the C callee: a C function the port splits by its arguments
    /// (`lseek` with `SEEK_SET` and with `SEEK_END`) has one for each.
    pub(crate) contracts: &'static [HostContract],
    /// The contract takes the world's names for its objects (`names`): a
    /// C pointer and the port's number name the same object.
    pub(crate) named: bool,
}

/// One contract of a [`HostCall`].
pub(crate) struct HostContract {
    /// Its definition.
    pub(crate) def: &'static str,
    /// The method of the world it relates the C callee to.
    pub(crate) method: &'static str,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The binder of the world's names for its objects, which a theorem
/// takes for every naming.
pub(crate) const NAMES_BINDER: &str = "(names : Achates.Ptr → Aeneas.Std.U64 → Prop)";

/// The callees a theorem whose Rust side takes the outside world may take
/// with a contract. Each claims, of the C callee's memory, only what its
/// documentation guarantees: the model has no `errno` and keeps no state
/// of the world (the kernel's, the logger's, `FFmpeg`'s), as the port's
/// world keeps it outside the port's values, so a callee writes no byte
/// of the model's memory but the buffers it is handed.
pub(crate) const HOST: &[HostCall] = &[
    HostCall {
        c: "mp_msg",
        contracts: &[HostContract {
            def: "Equiv.Host.mpMsg",
            method: "mp_msg",
            words: "returns whenever the world's `mp_msg` returns, given the same level, the bytes \
                    of the format and the same arguments (an integer of the same width and value, \
                    a `double`'s bits, a `%s` string's bytes or NULL, a pointer of any value), and \
                    writes no byte of the model's memory; the C logger and the port's are not \
                    related",
        }],
        named: false,
    },
    HostCall {
        c: "mp_cancel_test",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelTest",
            method: "mp_cancel_test",
            words: "answers as the world's `mp_cancel_test` does for the object the pointer and \
                    the port's handle name (both NULL, or `names` relates them), and writes no \
                    byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "fstat",
        contracts: &[HostContract {
            def: "Equiv.Host.fstat",
            method: "fstat",
            words: "returns 0 exactly where the world's `fstat` says it succeeded, writes no byte \
                    of the model's memory but the 144 bytes of the `struct stat` it is handed, \
                    and there, on success, leaves `st_mode` (byte 24) and `st_size` (byte 48) as \
                    the world's `fstat` returns them",
        }],
        named: false,
    },
    HostCall {
        c: "fstatfs",
        contracts: &[HostContract {
            def: "Equiv.Host.fstatfs",
            method: "fstatfs_type",
            words: "returns 0 exactly where the world's `fstatfs_type` says it succeeded, writes \
                    no byte of the model's memory but the 120 bytes of the `struct statfs` it is \
                    handed, and there, on success, leaves `f_type` (byte 0) as the world's \
                    `fstatfs_type` returns it",
        }],
        named: false,
    },
    HostCall {
        c: "mp_cancel_get_fd",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelGetFd",
            method: "mp_cancel_get_fd",
            words: "returns the descriptor the world's `mp_cancel_get_fd` returns for the object \
                    the pointer and the port's handle name (both NULL, or `names` relates them), \
                    and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "mp_cancel_wait",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelWait",
            method: "mp_cancel_wait",
            words: "with a timeout of 0.2 s, answers as the world's `mp_cancel_wait` does with \
                    200 ms for the object the pointer and the port's handle name (both NULL, or \
                    `names` relates them), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "getenv",
        contracts: &[HostContract {
            def: "Equiv.Host.getenv",
            method: "getenv",
            words: "given a name with no NUL byte, returns NULL exactly where the world's `getenv` \
                    finds no variable, and otherwise a pointer to the world's bytes followed by a \
                    NUL; it changes no block of the model's memory, and the string may be in a \
                    block the model did not hold (the environment)",
        }],
        named: false,
    },
    HostCall {
        c: "poll",
        contracts: &[HostContract {
            def: "Equiv.Host.poll",
            method: "poll_in",
            words: "on the two `struct pollfd` `{fd, POLLIN, 0}` and `{c, POLLIN, 0}` that \
                    `stream_file.c`'s `fill_buffer` hands it, with 2 entries where `c` is at \
                    least 0 and 1 otherwise, writes no byte of the model's memory but those 16 \
                    bytes, and sets `POLLIN` in the second one's `revents` exactly where the \
                    world's `poll_in` says `c` is readable",
        }],
        named: false,
    },
    HostCall {
        c: "read",
        contracts: &[HostContract {
            def: "Equiv.Host.read",
            method: "read",
            words: "for a `len` from 0 to the length of the port's buffer, returns what the \
                    world's `read` returns (the C `ssize_t` as the `int` the C side keeps), writes \
                    no byte of the model's memory but the `len` bytes of the buffer, and leaves \
                    there the buffer the world gives back (the two read into the same buffer from \
                    the same world)",
        }],
        named: false,
    },
    HostCall {
        c: "write",
        contracts: &[HostContract {
            def: "Equiv.Host.write",
            method: "write",
            words: "for a `len` from 0 to the length of the port's buffer, returns what the \
                    world's `write` returns (the C `ssize_t` as the `int` the C side keeps) on the \
                    same bytes, and writes no byte of the model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "lseek",
        contracts: &[
            HostContract {
                def: "Equiv.Host.lseekSet",
                method: "lseek_set",
                words: "with `SEEK_SET`, returns what the world's `lseek_set` returns, and writes \
                        no byte of the model's memory",
            },
            HostContract {
                def: "Equiv.Host.lseekEnd",
                method: "lseek_end",
                words: "with offset 0 and `SEEK_END`, returns what the world's `lseek_end` \
                        returns, and writes no byte of the model's memory",
            },
        ],
        named: false,
    },
    HostCall {
        c: "close",
        contracts: &[HostContract {
            def: "Equiv.Host.close",
            method: "close",
            words: "returns whenever the world's `close` returns, and writes no byte of the \
                    model's memory; its result, which the C side does not read, is not compared",
        }],
        named: false,
    },
    HostCall {
        c: "avio_size",
        contracts: &[HostContract {
            def: "Equiv.Host.avioSize",
            method: "avio_size",
            words: "returns what the world's `avio_size` returns for the context the pointer and \
                    the port's handle name (`names`), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_seek",
        contracts: &[HostContract {
            def: "Equiv.Host.avioSeek",
            method: "avio_seek",
            words: "with `SEEK_SET`, returns what the world's `avio_seek` returns for the context \
                    the pointer and the port's handle name (`names`), and writes no byte of the \
                    model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_close",
        contracts: &[HostContract {
            def: "Equiv.Host.avioClose",
            method: "avio_close",
            words: "returns what the world's `avio_close` returns for the context the pointer and \
                    the port's handle name (`names`), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_read_partial",
        contracts: &[HostContract {
            def: "Equiv.Host.avioReadPartial",
            method: "avio_read_partial",
            words: "for a `size` from 0 to the length of the port's buffer, returns what the \
                    world's `avio_read_partial` returns for the context the pointer and the port's \
                    handle name (`names`), writes no byte of the model's memory but the `size` \
                    bytes of the buffer, and leaves there the buffer the world gives back",
        }],
        named: true,
    },
];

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
}

/// A contract's hypothesis: the callee's statement with the callee's
/// call replaced by the variable's (`call`).
fn contract_text(h: &str, call: &str, s: &Stated) -> String {
    let statement = s.statement.replacen(
        &format!("(fun fuel => {} fuel", s.c),
        &format!("(fun _ => {call}"),
        1,
    );
    format!("({h} : ∀ {}, {statement})", s.binders)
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
    /// into [`HOST`]).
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
            memo: std::cell::RefCell::new(BTreeMap::new()),
        }
    }

    /// The linker for a theorem whose Rust side takes the outside world
    /// and reaches the methods `world` of it.
    pub(crate) fn in_world(mut self, world: Option<BTreeSet<String>>) -> Self {
        self.world = world;
        self
    }

    /// The values of the instance binders of `def`, a definition of the
    /// selection, or why one has none.
    pub(crate) fn link(&self, def: &Def) -> Result<Linked, String> {
        let mut all = Value::default();
        let mut args = Vec::new();
        for b in binders(def) {
            let v = self.value(&b, self.own)?;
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
            ..Linked::default()
        };
        for leaf in &all.leaves {
            self.assume(leaf, &mut out)?;
        }
        Ok(out)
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
        let class = format!("{}.{binder}", lib.root);
        let leaf = |v: Leaf| Value {
            leaves: vec![v],
            ..Value::hole()
        };
        if let Some(libc) = LIBC.iter().position(|l| l.c == c_name) {
            return Ok(leaf(Leaf::Libc {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                libc,
            }));
        }
        // The world's contract comes before an emitted definition: the
        // world keeps what that definition reads in the model's memory
        // (`mp_cancel_test`'s flag).
        let host = HOST.iter().position(|h| h.c == c_name);
        if let (Some(host), true) = (host, self.world.is_some()) {
            return Ok(leaf(Leaf::Host {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                host,
            }));
        }
        let Some((callee, clib)) = self.find(c_name, lib) else {
            return Err(if host.is_some() {
                format!(
                    "the port calls {c_name} through its outside world, which the Rust side does not take"
                )
            } else {
                format!("callees with neither a definition nor a contract ({c_name})")
            });
        };
        if !self.recursive(callee, clib)
            && let Ok(v) = self.instance(callee, clib)
        {
            return Ok(v);
        }
        if clib.root != self.own.root {
            return Err(format!(
                "callees with neither a definition nor a contract ({c_name})"
            ));
        }
        Ok(leaf(Leaf::Stated {
            class,
            binder: binder.to_owned(),
            root: lib.root.clone(),
            callee: callee.name.clone(),
        }))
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
                let Some(l) = LIBC.get(*libc) else {
                    return Ok(());
                };
                let h = self.name(binder, root);
                let rust = format!("{}.{}", self.misc_crate, l.rust);
                out.binders.push(format!("[{class}]"));
                let args = l.args.replace("{misc}", &self.misc_crate);
                let head = if args.is_empty() {
                    l.contract.to_owned()
                } else {
                    format!("{} {args}", l.contract)
                };
                out.binders
                    .push(format!("({h} : {head} {class}.call {rust})"));
                out.contracts.push(format!(
                    "`{}` (libc, `{h}`, `{}`) {}",
                    l.c, l.contract, l.words
                ));
                out.libc.push((h.clone(), l.contract.to_owned()));
                out.rust.push((h, rust));
            }
            Leaf::Host {
                class,
                binder,
                root,
                host,
            } => {
                if let Some(hc) = HOST.get(*host) {
                    let h = self.name(binder, root);
                    assume_host(hc, class, &h, self.world.as_ref(), out);
                }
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
                let h = self.name(binder, root);
                out.binders.push(format!("[{class}]"));
                out.binders
                    .push(contract_text(&h, &format!("{class}.call"), &s));
                out.contracts.push(format!(
                    "{} (`{h}`) agrees with `{}` as its own theorem would state",
                    s.label, s.rust
                ));
                out.rust.push((h, s.rust.clone()));
                out.stated = true;
                for r in &s.relations {
                    if !out.relations.contains(r) {
                        out.relations.push(r.clone());
                    }
                }
            }
        }
        Ok(())
    }
}

/// The instance binder and the contracts of a callee the port calls
/// through its outside world: one hypothesis `h` for each method of the
/// world the Rust side reaches (`reached`; every method when it reaches
/// none), named `h_<method>` where the callee has several, after the
/// world's names where the contract takes them.
fn assume_host(
    hc: &HostCall,
    class: &str,
    h: &str,
    reached: Option<&BTreeSet<String>>,
    out: &mut Linked,
) {
    out.binders.push(format!("[{class}]"));
    if hc.named && !out.names {
        out.binders.push(NAMES_BINDER.to_owned());
        out.names = true;
    }
    let names = if hc.named { " names" } else { "" };
    let used = |k: &HostContract| reached.is_some_and(|r| r.contains(k.method));
    let any = hc.contracts.iter().any(used);
    for k in hc.contracts.iter().filter(|k| !any || used(k)) {
        let hyp = if hc.contracts.len() > 1 {
            format!("{h}_{}", k.method)
        } else {
            h.to_owned()
        };
        out.binders.push(format!(
            "({hyp} : {}{names} {class}.call inst.{})",
            k.def, k.method
        ));
        out.host.push((hyp.clone(), k.def.to_owned()));
        out.contracts.push(format!(
            "`{}` (the outside world, `{hyp}`, `{}`) {}",
            hc.c, k.def, k.words
        ));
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

/// The generated statement `text` of `c` with the values `l` gives its
/// instance binders: the C side applies `l.head`, the binders end with
/// the contracts, and the documentation lists them and the callees
/// linked.
pub(crate) fn apply(text: &str, c: &str, l: &Linked) -> String {
    let mut text = text.replacen(
        &format!("(fun fuel => {c} fuel"),
        &format!("(fun fuel => {} fuel", l.head),
        1,
    );
    // The world's names, where the statement takes them already (for a
    // backend whose state is an object of the world), are bound once.
    let bound = text.contains(NAMES_BINDER);
    let binders: Vec<&str> = l
        .binders
        .iter()
        .map(String::as_str)
        .filter(|b| !(bound && *b == NAMES_BINDER))
        .collect();
    if !binders.is_empty() {
        text = text.replacen(
            " :\n    Equiv.Equal",
            &format!(" {} :\n    Equiv.Equal", binders.join(" ")),
            1,
        );
    }
    let mut doc = String::new();
    if !l.emitted.is_empty() {
        doc.push_str("\nCallees given their emitted definitions: `");
        doc.push_str(&l.emitted.join("`, `"));
        doc.push_str("`.");
    }
    if !l.contracts.is_empty() {
        doc.push_str("\nAssumed, each a hypothesis `contract_..`:");
        for c in &l.contracts {
            doc.push_str("\n* ");
            doc.push_str(c);
        }
    }
    text.replacen(". -/\ntheorem ", &format!(".{doc} -/\ntheorem "), 1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const EXTERNALS: &str = "namespace S\n\n/-- C function `S_x_c.cb`. -/\nclass Ext.S_x_c_cb where\n  \
        call : Ptr → M I64\n\n/-- C function `cmp`. -/\nclass Ext.cmp where\n  call : Agg → M I32\n\n\
        /-- C function `strncasecmp`. -/\nclass Ext.strncasecmp where\n  call : Ptr → Ptr → U64 → M I32\n\n\
        /-- C function `fstat`. -/\nclass Ext.fstat where\n  call : I32 → Ptr → M I32\n\n\
        /-- C function `secure_getenv`. -/\nclass Ext.secure_getenv where\n  call : Ptr → M Ptr\n";

    fn lib(root: &str, text: &str, externals: &str) -> Library {
        let defs = lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        Library::new(root, defs, externals)
    }

    fn own() -> Library {
        lib(
            "S",
            "namespace S.S_x_c\n\n\
             def cb (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def size [Ext.fstat] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def top [Adjacency] [Ext.S_x_c_cb] [Ext.cmp] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def self_ [Ext.S_x_c_self_] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def libc [Ext.strncasecmp] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def lost [Ext.fstat] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def env [Ext.secure_getenv] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             def uses_lost [Ext.S_x_c_lost] (fuel : Nat) (s : Ptr) : M I64 := do\n  pure 0\n\n\
             end S.S_x_c\n",
            &format!(
                "{EXTERNALS}/-- C function `S_x_c.self_`. -/\nclass Ext.S_x_c_self_ where\n  call : Ptr → M I64\n\n\
                 /-- C function `S_x_c.lost`. -/\nclass Ext.S_x_c_lost where\n  call : Ptr → M I64\n"
            ),
        )
    }

    fn other() -> Library {
        lib(
            "O",
            "namespace O.O.Bstr_c\n\n\
             def cmp [Ext.strncasecmp] (fuel : Nat) (a : Agg) : M I32 := do\n  pure 0\n\n\
             end O.O.Bstr_c\n",
            EXTERNALS,
        )
    }

    fn stated(name: &str) -> Result<Stated, String> {
        if name.rsplit('.').next() == Some("lost") {
            return Err("no template".to_owned());
        }
        Ok(Stated {
            binders: "(m : Achates.Mem) (s : Achates.Ptr)".to_owned(),
            statement: format!(
                "Equiv.Equal (fun r m' y => y = r) (fun fuel => {name} fuel s) m (r.f s)"
            ),
            c: name.to_owned(),
            rust: "r.f".to_owned(),
            label: format!("`{name}`"),
            relations: vec!["S.Rel_s".to_owned()],
        })
    }

    fn linker<'a>(own: &'a Library, other: &'a Library) -> Linker<'a> {
        Linker::new(own, Some(other), "r.misc".to_owned(), &stated)
    }

    #[test]
    fn the_classes_and_binders_are_read() {
        let own = own();
        assert_eq!(own.classes.get("Ext.cmp").map(String::as_str), Some("cmp"));
        assert_eq!(
            own.classes.get("Ext.S_x_c_cb").map(String::as_str),
            Some("S_x_c.cb")
        );
        let top = own.defs.get("S.S_x_c.top").expect("top");
        assert_eq!(binders(top), ["Adjacency", "Ext.S_x_c_cb", "Ext.cmp"]);
    }

    #[test]
    fn a_callee_with_a_definition_is_linked_and_its_libc_callee_assumed() {
        let (own, other) = (own(), other());
        let top = own.defs.get("S.S_x_c.top").expect("top");
        let l = linker(&own, &other).link(top).expect("linked");
        assert_eq!(
            l.head,
            "@S.S_x_c.top _ ⟨S.S_x_c.cb fuel⟩ ⟨O.O.Bstr_c.cmp fuel⟩"
        );
        assert!(l.adjacency);
        assert_eq!(l.emitted, ["S.S_x_c.cb", "O.O.Bstr_c.cmp"]);
        assert_eq!(
            l.binders,
            [
                "[O.Ext.strncasecmp]",
                "(contract_strncasecmp_o : Equiv.Contract.strncasecmp O.Ext.strncasecmp.call r.misc.clib.strncasecmp)"
            ]
        );
        assert_eq!(
            l.rust,
            [(
                "contract_strncasecmp_o".to_owned(),
                "r.misc.clib.strncasecmp".to_owned()
            )]
        );
        assert_eq!(
            l.libc,
            [(
                "contract_strncasecmp_o".to_owned(),
                "Equiv.Contract.strncasecmp".to_owned()
            )]
        );
        assert!(!l.stated);
    }

    #[test]
    fn a_contract_that_names_the_ports_types_takes_them_from_its_crate() {
        let (own, other) = (own(), other());
        let libc = LIBC.iter().position(|l| l.c == "strtoll").expect("strtoll");
        let mut out = Linked::default();
        let leaf = Leaf::Libc {
            class: "O.Ext.strtoll".to_owned(),
            binder: "Ext.strtoll".to_owned(),
            root: "O".to_owned(),
            libc,
        };
        linker(&own, &other).assume(&leaf, &mut out).expect("assumed");
        assert_eq!(
            out.binders[1],
            "(contract_strtoll_o : Equiv.Contract.strtoll r.misc.clib.Strtoll.value \
             r.misc.clib.Strtoll.consumed O.Ext.strtoll.call r.misc.clib.strtoll)"
        );
        assert_eq!(
            out.libc,
            [(
                "contract_strtoll_o".to_owned(),
                "Equiv.Contract.strtoll".to_owned()
            )]
        );
    }

    #[test]
    fn a_recursion_or_a_callee_without_values_gets_its_own_contract() {
        let (own, other) = (own(), other());
        let l = linker(&own, &other);
        let me = own.defs.get("S.S_x_c.self_").expect("self_");
        let linked = l.link(me).expect("linked");
        assert_eq!(linked.head, "S.S_x_c.self_");
        assert_eq!(
            linked.binders,
            [
                "[S.Ext.S_x_c_self_]",
                "(contract_S_x_c_self_ : ∀ (m : Achates.Mem) (s : Achates.Ptr), Equiv.Equal (fun r m' y => y = r) \
                 (fun _ => S.Ext.S_x_c_self_.call s) m (r.f s))"
            ]
        );
        assert_eq!(linked.contracts.len(), 1);
        assert!(linked.stated && linked.libc.is_empty());
        assert_eq!(linked.relations, ["S.Rel_s"]);
        let libc = own.defs.get("S.S_x_c.libc").expect("libc");
        assert!(l.link(libc).expect("libc").binders[1].starts_with("(contract_strncasecmp : "));
    }

    #[test]
    fn a_callee_left_a_parameter_without_a_statement_is_named() {
        let (own, other) = (own(), other());
        let uses = own.defs.get("S.S_x_c.uses_lost").expect("uses_lost");
        assert_eq!(
            linker(&own, &other).link(uses).map(|l| l.head),
            Err("a callee left a parameter has no contract (S.S_x_c.lost: no template)".to_owned())
        );
    }

    #[test]
    fn a_callee_with_neither_is_named() {
        let (own, other) = (own(), other());
        let env = own.defs.get("S.S_x_c.env").expect("env");
        assert_eq!(
            linker(&own, &other).link(env).map(|l| l.head),
            Err("callees with neither a definition nor a contract (secure_getenv)".to_owned())
        );
        // A callee of the outside world, for a Rust side without it.
        let size = own.defs.get("S.S_x_c.size").expect("size");
        assert_eq!(
            linker(&own, &other).link(size).map(|l| l.head),
            Err(
                "the port calls fstat through its outside world, which the Rust side does not take"
                    .to_owned()
            )
        );
    }

    #[test]
    fn a_callee_of_the_outside_world_takes_its_contract() {
        let (own, other) = (own(), other());
        let size = own.defs.get("S.S_x_c.size").expect("size");
        let reached = BTreeSet::from(["fstat".to_owned()]);
        let l = linker(&own, &other)
            .in_world(Some(reached))
            .link(size)
            .expect("linked");
        assert_eq!(l.head, "S.S_x_c.size");
        assert_eq!(
            l.binders,
            [
                "[S.Ext.fstat]",
                "(contract_fstat : Equiv.Host.fstat S.Ext.fstat.call inst.fstat)"
            ]
        );
        assert_eq!(
            l.host,
            [("contract_fstat".to_owned(), "Equiv.Host.fstat".to_owned())]
        );
        assert!(!l.names);
        assert!(l.contracts[0].starts_with(
            "`fstat` (the outside world, `contract_fstat`, `Equiv.Host.fstat`) returns 0"
        ));
    }

    #[test]
    fn a_callee_the_port_splits_takes_the_contracts_of_the_methods_reached() {
        let host = |c: &str| HOST.iter().find(|h| h.c == c).expect(c);
        let set = BTreeSet::from(["lseek_set".to_owned()]);
        let mut one = Linked::default();
        assume_host(
            host("lseek"),
            "S.Ext.lseek",
            "contract_lseek",
            Some(&set),
            &mut one,
        );
        assert_eq!(
            one.binders,
            [
                "[S.Ext.lseek]",
                "(contract_lseek_lseek_set : Equiv.Host.lseekSet S.Ext.lseek.call inst.lseek_set)"
            ]
        );
        assert_eq!(one.contracts.len(), 1);
        // No method of the callee reached: every contract.
        let mut all = Linked::default();
        let none = BTreeSet::new();
        assume_host(
            host("lseek"),
            "S.Ext.lseek",
            "contract_lseek",
            Some(&none),
            &mut all,
        );
        assert_eq!(all.host.len(), 2);
        // Contracts that take the world's names share one binder.
        let mut named = Linked::default();
        for c in ["avio_seek", "avio_size"] {
            assume_host(
                host(c),
                &format!("S.Ext.{c}"),
                &format!("contract_{c}"),
                None,
                &mut named,
            );
        }
        assert!(named.names);
        assert_eq!(
            named.binders.iter().filter(|b| *b == NAMES_BINDER).count(),
            1
        );
        assert!(named.binders.contains(
            &"(contract_avio_seek : Equiv.Host.avioSeek names S.Ext.avio_seek.call inst.avio_seek)"
                .to_owned()
        ));
    }

    #[test]
    fn every_contract_with_the_world_is_defined() {
        const HOST_LEAN: &str = include_str!("../../equiv/Equiv/Host.lean");
        for k in HOST.iter().flat_map(|h| h.contracts) {
            let short = k.def.strip_prefix("Equiv.Host.").expect(k.def);
            assert!(
                HOST_LEAN.contains(&format!("\ndef {short} ")),
                "no `{}` in Equiv/Host.lean",
                k.def
            );
        }
    }

    #[test]
    fn the_statement_takes_the_values_and_lists_the_contracts() {
        let text = "/-- `S.f` and `r.f`. Shape: x. -/\ntheorem f (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => y = r)\n      \
                    (fun fuel => S.f fuel s) m\n      (r.f) := by\n  TACTIC\n";
        let l = Linked {
            head: "@S.f ⟨g fuel⟩".to_owned(),
            binders: vec!["[S.Ext.h]".to_owned(), "(contract_h : P)".to_owned()],
            contracts: vec!["`h` holds".to_owned()],
            rust: vec![],
            emitted: vec!["g".to_owned()],
            ..Linked::default()
        };
        let out = apply(text, "S.f", &l);
        assert!(out.contains("(fun fuel => @S.f ⟨g fuel⟩ fuel s) m"));
        assert!(out.contains("theorem f (m : Achates.Mem) [S.Ext.h] (contract_h : P) :\n"));
        assert!(out.starts_with(
            "/-- `S.f` and `r.f`. Shape: x.\nCallees given their emitted definitions: `g`.\n\
             Assumed, each a hypothesis `contract_..`:\n* `h` holds -/\ntheorem"
        ));
        // A statement that binds the world's names (a handle's backend)
        // keeps them, and the contracts that take them share them.
        let named = text.replace(
            "(m : Achates.Mem)",
            &format!("{NAMES_BINDER} (m : Achates.Mem)"),
        );
        let l = Linked {
            binders: vec![
                "[S.Ext.h]".to_owned(),
                NAMES_BINDER.to_owned(),
                "(contract_h : P names)".to_owned(),
            ],
            ..l
        };
        let out = apply(&named, "S.f", &l);
        assert_eq!(out.matches(NAMES_BINDER).count(), 1, "{out}");
        assert!(out.contains("(m : Achates.Mem) [S.Ext.h] (contract_h : P names) :\n"));
    }
}
