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
use super::{calleefn, worldfn};
use crate::emit::project::{POINTER_DOC, is_pointer_class};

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
                writes no byte but those 8, for a base of 0 or 2 to 36 leaves there the \
                string's pointer moved by the bytes the number took, and for any other base \
                writes nothing",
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
    Libc {
        c: "vsnprintf",
        contract: "Equiv.Contract.vsnprintf",
        args: "⟨{misc}.cprintf.PrintfArg.Int, {misc}.cprintf.PrintfArg.UInt, \
               {misc}.cprintf.PrintfArg.Long, {misc}.cprintf.PrintfArg.ULong, \
               {misc}.cprintf.PrintfArg.Double, {misc}.cprintf.PrintfArg.Str⟩ \
               {misc}.cprintf.PrintfError.Failed",
        rust: "cprintf.vsnprintf",
        words: "given a format C string, a `va_list` whose next arguments are the port's \
                arguments one by one (an `int` or `long` as an integer of its width and value, a \
                `double` as its bits, a C string as its bytes, NULL as none) and `size` \
                writable bytes, does what the port's `cprintf::vsnprintf` says: where the port \
                gives the text, returns its length and writes only its first `size - 1` bytes \
                at most and a NUL; where the port fails as glibc does, returns -1 and writes \
                nothing past the `size` bytes; where the port refuses the call, nothing is \
                claimed",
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
    /// What the definition takes before the world's names: terms of the
    /// emitted C, with `{c_root}` for its namespace (the option group's
    /// static object, `{c_root}.Statics.g_stream_conf`).
    pub(crate) args: &'static str,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The contract of `getenv` (`Equiv/Env.lean`), which a theorem that
/// takes it imports.
pub(crate) const GETENV: &str = "Equiv.Host.getenvWorld";

/// The contract of a list of names the world gives
/// (`Equiv/StrList.lean`), which a theorem that takes it imports.
pub(crate) const STR_LIST: &str = "Equiv.Host.strList";

/// What [`STR_LIST`] claims, in words.
const STR_LIST_WORDS: &str = "returns a new talloc array under NULL that holds the names the \
                              world's method of the same name returns, in its order, as C \
                              strings with no NUL byte inside, and then NULL, and changes no \
                              block of the model's memory it did not make";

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
            args: "",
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
            args: "",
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
            args: "",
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
            args: "",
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
            args: "",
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
            args: "",
            words: "with a timeout of 0.2 s, answers as the world's `mp_cancel_wait` does with \
                    200 ms for the object the pointer and the port's handle name (both NULL, or \
                    `names` relates them), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "getenv",
        contracts: &[HostContract {
            def: GETENV,
            method: "getenv",
            args: "",
            words: "given a name with no NUL byte, returns NULL exactly where the world's `getenv` \
                    finds no variable, and otherwise a pointer to the world's bytes followed by a \
                    NUL; it changes no block of the model's memory, and the string may be in a \
                    block the model did not hold (the environment), which is then the world's: \
                    no allocation of the program, read-only, with no destructor and no parent",
        }],
        named: false,
    },
    HostCall {
        c: "stat",
        contracts: &[HostContract {
            def: "Equiv.Host.stat",
            method: "stat",
            args: "",
            words: "given a path with no NUL byte, returns 0 exactly where the world's `stat` says \
                    it succeeded, writes no byte of the model's memory but the 144 bytes of the \
                    `struct stat` it is handed, and there, on success, leaves `st_dev` (byte 0), \
                    `st_ino` (byte 8) and `st_mode` (byte 24) as the world's `stat` returns them",
        }],
        named: false,
    },
    HostCall {
        c: "mkdir",
        contracts: &[HostContract {
            def: "Equiv.Host.mkdir",
            method: "mkdir",
            args: "",
            words: "given a path with no NUL byte, returns what the world's `mkdir` returns for the \
                    same mode, and writes no byte of the model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "poll",
        contracts: &[HostContract {
            def: "Equiv.Host.poll",
            method: "poll_in",
            args: "",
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
            args: "",
            words: "for a `len` from 0 to the length of the port's buffer, with the `len` bytes \
                    at the pointer writable, returns what the world's `read` returns (the C \
                    `ssize_t` as the `int` the C side keeps), at most `len`; writes no byte of \
                    the model's memory but that many bytes at the pointer, and leaves there the \
                    first that many of the buffer the world gives back, which past them is the \
                    port's buffer as handed (the two read the same bytes from the same world; \
                    of the bytes at the pointer before the call it says nothing)",
        }],
        named: false,
    },
    HostCall {
        c: "write",
        contracts: &[HostContract {
            def: "Equiv.Host.write",
            method: "write",
            args: "",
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
                args: "",
                words: "with `SEEK_SET`, returns what the world's `lseek_set` returns, and writes \
                        no byte of the model's memory",
            },
            HostContract {
                def: "Equiv.Host.lseekEnd",
                method: "lseek_end",
                args: "",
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
            args: "",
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
            args: "",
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
            args: "",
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
            args: "",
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
            args: "",
            words: "for a `size` from 0 to the length of the port's buffer, with the `size` \
                    bytes at the pointer writable, returns what the world's `avio_read_partial` \
                    returns for the context the pointer and the port's handle name (`names`), at \
                    most `size`; writes no byte of the model's memory but that many bytes at the \
                    pointer, and leaves there the first that many of the buffer the world gives \
                    back, which past them is the port's buffer as handed",
        }],
        named: true,
    },
    HostCall {
        c: "mp_get_config_group",
        contracts: &[
            HostContract {
                def: "Equiv.Host.configStream",
                method: "get_stream_opts",
                args: "{c_root}.Statics.g_stream_conf",
                words: "for `stream_conf` and the global the pointer and the port's `MpvGlobal` \
                        name (`names`), keeps every block of the model's memory and returns a new \
                        talloc allocation under `ta_parent` that holds the world's \
                        `buffer_size` (64 bits at byte 0) and `load_unsafe_playlists` (a `bool` \
                        at byte 8)",
            },
            HostContract {
                def: "Equiv.Host.configAccessReferences",
                method: "get_access_references",
                args: "{c_root}.Statics.x_demux_conf",
                words: "for `demux_conf` and the global the pointer and the port's `MpvGlobal` \
                        name (`names`), keeps every block of the model's memory and returns a new \
                        talloc allocation under `ta_parent` that holds the world's \
                        `access_references` (a `bool` at byte 72)",
            },
            HostContract {
                def: "Equiv.Host.configMetaCp",
                method: "get_meta_cp",
                args: "{c_root}.Statics.x_demux_conf",
                words: "for `demux_conf` and the global the pointer and the port's `MpvGlobal` \
                        name (`names`), keeps every block of the model's memory and returns a new \
                        talloc allocation under `ta_parent` whose `meta_cp` (a `char *` at byte \
                        152) points to the world's bytes and a NUL",
            },
        ],
        named: true,
    },
    HostCall {
        c: "mp_log_new",
        contracts: &[HostContract {
            def: "Equiv.Host.logNew",
            method: "mp_log_new",
            args: "",
            words: "returns whenever the world's `mp_log_new` returns, given the bytes of the \
                    name, and writes no byte of the model's memory; the C logger and the port's \
                    are not related",
        }],
        named: false,
    },
    HostCall {
        c: "mp_get_lavf_protocols",
        contracts: &[HostContract {
            def: STR_LIST,
            method: "mp_get_lavf_protocols",
            args: "",
            words: STR_LIST_WORDS,
        }],
        named: false,
    },
    HostCall {
        c: "mp_get_lavf_demuxers",
        contracts: &[HostContract {
            def: STR_LIST,
            method: "mp_get_lavf_demuxers",
            args: "",
            words: STR_LIST_WORDS,
        }],
        named: false,
    },
    HostCall {
        c: "mp_msg_set_max_level",
        contracts: &[HostContract {
            def: "Equiv.Host.msgSetMaxLevel",
            method: "mp_msg_set_max_level",
            args: "",
            words: "returns whenever the world's `mp_msg_set_max_level` returns, given the same \
                    level, and writes no byte of the model's memory; the C logger and the port's \
                    are not related",
        }],
        named: false,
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
            memo: std::cell::RefCell::new(BTreeMap::new()),
        }
    }

    /// The linker for a theorem whose Rust side takes the outside world
    /// and reaches the methods `world` of it.
    pub(crate) fn in_world(mut self, world: Option<BTreeSet<String>>) -> Self {
        self.world = world;
        self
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
        if let Some((libc, l)) = LIBC.iter().enumerate().find(|(_, l)| l.c == c_name) {
            let model = format!("{}.{}", self.misc_crate, l.rust);
            if self.rust.is_some_and(|has| !has(&model)) {
                return Err(format!(
                    "`{c_name}`'s contract names the port's `{model}`, which this \
                     selection's translation does not have"
                ));
            }
            return Ok(leaf(Leaf::Libc {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                libc,
            }));
        }
        if let Some(idx) = self.world_fn(c_name) {
            return Ok(leaf(Leaf::WorldFn {
                class,
                binder: binder.to_owned(),
                root: lib.root.clone(),
                idx,
            }));
        }
        if let Some(idx) = calleefn::find(c_name) {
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
        (self.world.is_some() && has).then_some(idx)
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
                clause::assume(l.c, &h, class, out);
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
                    assume_host(hc, class, root, &h, self.world.as_ref(), out);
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
    root: &str,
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
        let args = k.args.replace("{c_root}", root);
        let args = if args.is_empty() {
            args
        } else {
            format!(" {args}")
        };
        out.binders.push(format!(
            "({hyp} : {}{args}{names} {class}.call inst.{})",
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

#[path = "links_apply.rs"]
mod apply;
pub(crate) use apply::apply;

#[path = "links_clause.rs"]
mod clause;
pub(crate) use clause::clause_name;

#[cfg(test)]
#[path = "links_tests.rs"]
mod tests;
