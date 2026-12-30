//! `errno` in a statement whose Rust side keeps it in the outside world.
//!
//! C keeps `errno` in a word of the thread's memory, whose address
//! `__errno_location ()` returns; the port asks its world for it. A theorem
//! about a C function that reaches `__errno_location` takes the word's
//! address ([`WORD`]) and assumes that the program may write the word
//! (`Equiv/Errno.lean`). The contracts of its callees then say what each
//! does to the word ([`CALLS`]): those a theorem takes otherwise say that a
//! callee writes nothing but the buffers it is handed. After a call that
//! fails, the word holds the number the world's `errno` gives
//! (`Equiv.Host.ErrnoIs`), and so it does after the C function where its
//! result says that it failed ([`after`]).

use std::collections::BTreeSet;

use super::lean::Def;
use super::links::{self, HostCall, HostContract, binders};

/// The address of `errno`'s word, as a statement binds it.
pub(crate) const WORD: &str = "p_errno";

/// The relation of the word and the world.
pub(crate) const RELATION: &str = "Equiv.Host.ErrnoIs ";

/// What a statement assumes of the word, which it calls this.
const WRITABLE: &str = "Equiv.Host.Writable";
const HELD: &str = "h_errno";

/// The contracts of the calls that write a file, and their module.
pub(crate) const FILES: &str = "Equiv.Host.Files.";
pub(crate) const FILES_MODULE: (&str, &str) = ("Equiv.Files", "Equiv/Files.lean");

/// The module of the relation and of [`CALLS`], and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Errno", "Equiv/Errno.lean");

/// The frame of a call that allocates under a talloc parent and is given
/// strings in the world's memory, and its module.
pub(crate) const GROWN_WORLD: &str = "Equiv.GrownWorld ";
pub(crate) const GROWN_WORLD_MODULE: (&str, &str) = ("Equiv.GrownWorld", "Equiv/GrownWorld.lean");

/// The binder of the callee that returns the word's address, and of the
/// one that returns strings of the world's.
const LOCATION: &str = "Ext.«__errno_location»";
const GETENV: &str = "Ext.getenv";

/// The world's methods for `errno`: the one that gives it, and the one
/// that sets it.
const METHOD: &str = "errno";
const SET: &str = "set_errno";

/// What a contract of [`CALLS`] that says what `errno` is after the call
/// takes first: the word, and the world's method for it.
const ARGS: &str = "p_errno inst.errno";

/// How the words of such a contract end.
macro_rules! or_errno {
    ($what:literal) => {
        concat!(
            $what,
            " and `errno`, where, after a call that fails, it leaves the number the world's \
             `errno` gives"
        )
    };
}

/// The contracts of the callees with the outside world where the C side
/// reaches `errno`, in place of those of [`super::links::HOST`].
pub(crate) const CALLS: &[HostCall] = &[
    HostCall {
        c: "__errno_location",
        contracts: &[
            HostContract {
                def: "Equiv.Host.errnoLocation",
                method: METHOD,
                args: WORD,
                words: "returns the same address every time, the one of the word that holds the C \
                        side's `errno`, and writes nothing; the world's `errno` always answers, \
                        and leaves the world as it was",
            },
            HostContract {
                def: "Equiv.Host.errnoSet",
                method: SET,
                args: ARGS,
                words: "returns the address of the word that holds the C side's `errno`, and \
                        writes nothing; after the world's `set_errno (v)` its `errno` gives `v`",
            },
        ],
        named: false,
    },
    HostCall {
        c: "getcwd",
        contracts: &[HostContract {
            def: "Equiv.Host.WithErrno.getcwd",
            method: "getcwd",
            args: ARGS,
            words: or_errno!(
                "handed `n` writable bytes, at least one, returns NULL exactly where the world's \
                 `getcwd` gives no path for the size `n`, and otherwise the pointer it was \
                 handed, where it leaves the world's path, of fewer than `n` bytes, and a NUL; \
                 writes no byte of the model's memory but those `n`"
            ),
        }],
        named: false,
    },
    HostCall {
        c: "getenv",
        contracts: &[HostContract {
            def: "Equiv.Host.WithErrno.getenv",
            method: "getenv",
            args: WORD,
            words: "given a name with no NUL byte, returns NULL exactly where the world's `getenv` \
                    finds no variable, and otherwise a pointer to the world's bytes followed by a \
                    NUL, apart from `errno`; it changes no block of the model's memory, `errno`'s \
                    word among them, and the string may be in a block the model did not hold (the \
                    environment), which is then the world's: no allocation of the program, \
                    read-only, with no destructor and no parent",
        }],
        named: false,
    },
    HostCall {
        c: "stat",
        contracts: &[HostContract {
            def: "Equiv.Host.WithErrno.stat",
            method: "stat",
            args: ARGS,
            words: or_errno!(
                "given a path with no NUL byte in it, returns 0 exactly where the world's `stat` \
                 succeeds, and on success leaves in its `struct stat` the world's `st_dev`, \
                 `st_ino` and `st_mode`; writes no byte of the model's memory but the 144 of the \
                 `struct stat`"
            ),
        }],
        named: false,
    },
    HostCall {
        c: "open",
        contracts: &[HostContract {
            def: "Equiv.Host.WithErrno.«open»",
            method: "«open»",
            args: ARGS,
            words: or_errno!(
                "given a path with no NUL byte in it and a mode of the nine permission bits, \
                 returns what the world's `open` returns for the same flags and mode; writes no \
                 byte of the model's memory but those of its own"
            ),
        }],
        named: false,
    },
    HostCall {
        c: "av_random_bytes",
        contracts: &[HostContract {
            def: "Equiv.Host.WithErrno.randomBytes",
            method: "av_random_bytes",
            args: WORD,
            words: "asked for 32 bytes, returns 0 exactly where the world's `av_random_bytes` \
                    gives four words, and then leaves them there, each as the 64-bit integer at \
                    its place; writes no byte of the model's memory but the 32 it is handed and \
                    `errno`",
        }],
        named: false,
    },
    HostCall {
        c: "mp_raw_time_ns",
        contracts: &[HostContract {
            def: links::RAW_TIME,
            method: "mp_raw_time_ns",
            args: "",
            words: "returns what the world's `mp_raw_time_ns` returns, and writes no byte of the \
                    model's memory, `errno`'s word among them",
        }],
        named: false,
    },
    HostCall {
        c: "fdopen",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.fdopen",
            method: "fdopen",
            args: WORD,
            words: "given a mode with no NUL byte in it, returns NULL exactly where the world's \
                    `fdopen` gives no stream, and otherwise a pointer that is not NULL and that \
                    names the world's stream (`names`); what it returns reads back from memory \
                    as it was stored; it writes no byte of the model's memory but `errno`",
        }],
        named: true,
    },
    HostCall {
        c: "fwrite",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.fwrite",
            method: "fwrite",
            args: WORD,
            words: "handed `n` readable bytes, at least one, and the count 1, returns what the \
                    world's `fwrite` returns for those bytes and the stream the pointer names \
                    (`names`), and writes no byte of the model's memory but `errno`",
        }],
        named: true,
    },
    HostCall {
        c: "fclose",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.fclose",
            method: "fclose",
            args: WORD,
            words: "returns what the world's `fclose` returns for the stream the pointer names \
                    (`names`), and writes no byte of the model's memory but `errno`",
        }],
        named: true,
    },
    HostCall {
        c: "close",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.close",
            method: "close",
            args: WORD,
            words: "returns what the world's `close` returns for the same descriptor, and writes \
                    no byte of the model's memory but `errno`",
        }],
        named: false,
    },
    HostCall {
        c: "rename",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.rename",
            method: "rename",
            args: WORD,
            words: "given two paths with no NUL byte in them, returns what the world's `rename` \
                    returns, and writes no byte of the model's memory but `errno`",
        }],
        named: false,
    },
    HostCall {
        c: "unlink",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.unlink",
            method: "unlink",
            args: WORD,
            words: "given a path with no NUL byte in it, returns what the world's `unlink` \
                    returns, and writes no byte of the model's memory but `errno`",
        }],
        named: false,
    },
    HostCall {
        c: "realpath",
        contracts: &[HostContract {
            def: "Equiv.Host.Files.realpath",
            method: "realpath",
            args: WORD,
            words: "given a path with no NUL byte in it and NULL, returns NULL exactly where the \
                    world's `realpath` gives no path, and otherwise the start of a new block of \
                    `malloc`'s that holds just the world's path, with no NUL byte in it, and a \
                    NUL; writes no byte of the model's memory but `errno`",
        }],
        named: false,
    },
];

/// Whether the statement of the C definition `c` relates the two sides'
/// `errno`: `c` reaches the word, and the port reaches a method of its
/// world (`world`, the methods it reaches) that gives `errno` or sets it.
/// The port of `stream/` does neither: its world's `open` returns the
/// number with the descriptor.
pub(crate) fn kept(world: Option<&BTreeSet<String>>, c: &Def) -> bool {
    world.is_some_and(|w| w.contains(METHOD) || w.contains(SET))
        && binders(c).iter().any(|b| b == LOCATION)
}

/// Whether the C definition `c` reaches `getenv`, which leaves strings of
/// the world's in the model's memory.
pub(crate) fn given_strings(c: &Def) -> bool {
    binders(c).iter().any(|b| b == GETENV)
}

/// The binders of the word and what a statement assumes of it, each in
/// words, for the C side `c`. `statics` is the definition that builds the
/// static objects, where the C side reads any; `apart` are the regions of
/// the other pointer arguments, each with its argument's name, and `root`
/// is the port's root namespace.
pub(crate) fn held(
    (c, root): (&Def, &str),
    statics: Option<&str>,
    apart: &[(String, String)],
) -> Vec<(String, String)> {
    let mut out = vec![(
        format!("({WORD} : Achates.Ptr) ({HELD} : {WRITABLE} m {WORD} 4 4)"),
        format!("`{WORD}` is the address of the C side's `errno`, which the program may write"),
    )];
    if let Some(init) = statics {
        out.push((
            format!("({HELD}_static : Equiv.NotStatic {init} {WORD})"),
            "`errno` is none of the static objects of the translation".to_owned(),
        ));
    }
    for (name, region) in apart {
        out.push((
            format!("({HELD}_{name} : Equiv.ApartAt {WORD} 4 {region})"),
            format!("`errno` and the bytes of `{name}` are apart"),
        ));
    }
    // The model refuses an allocation of 2^26 bytes or more, so a loop
    // that doubles the buffer until the path fits must end before that.
    // So must one that calls the function with that loop.
    let asks = c.body.contains(CWD);
    let grows =
        c.body.contains(" ← Ext.getcwd.call ") && c.body.contains(" ← Talloc.ta_xrealloc_size ");
    if asks || grows {
        out.push((
            format!("({HELD}_cwd : Equiv.Host.CwdFits inst.{METHOD} inst.getcwd Equiv.allocBound)"),
            "the path of the working directory fits in 1 MiB: the world's `getcwd` does not fail \
             with `ERANGE` for a buffer of that size or more"
                .to_owned(),
        ));
    }
    // It refuses the copy of a longer string too.
    let copies = c.body.contains(" ← Ext.getenv.call ") && c.body.contains(" ← Talloc.ta_xstrdup ");
    if asks || copies {
        out.push((
            "(h_getenv_small : Equiv.Host.EnvFits inst.getenv Equiv.allocBound)".to_owned(),
            "a string of the environment is shorter than 1 MiB: the C model refuses to allocate \
             64 MiB or more"
                .to_owned(),
        ));
    }
    if asks {
        out.push((
            format!(
                "(h_cwd_small : Equiv.Host.Files.CwdSmall ({root}.path_utils.mp_getcwd inst) \
                 Equiv.allocBound)"
            ),
            "the path of the working directory is shorter than 1 MiB".to_owned(),
        ));
    }
    if c.body.contains(" ← Ext.realpath.call ") && c.body.contains(" ← Talloc.ta_xstrdup ") {
        out.push((
            "(h_realpath_small : Equiv.Host.Files.PathsFit inst.realpath Equiv.allocBound)"
                .to_owned(),
            "a path that `realpath` gives is shorter than 1 MiB: the C model refuses to allocate \
             64 MiB or more"
                .to_owned(),
        ));
    }
    out
}

/// The call of the function that finds the working directory.
const CWD: &str = ".mp_getcwd fuel ";

/// The word's region, which the callees may write, for the frame.
pub(crate) fn region() -> String {
    format!("({WORD}, 4)")
}

/// What the statement says of `errno` after the call, where the C side's
/// result says that it `failed` and the port leaves the world `world`: the
/// two sides' numbers agree. After a call that did not fail, C leaves the
/// number unspecified, so the statement says nothing of it.
pub(crate) fn after(failed: &str, world: &str) -> String {
    format!("({failed} → {RELATION}inst.{METHOD} {WORD} m' {world})")
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(classes: &[&str], body: &str) -> Def {
        Def {
            name: "M.P_c.f".to_owned(),
            params: Vec::new(),
            ret: "M Ptr".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: format!(
                "def f [{}] (fuel : Nat) : M Ptr := do\n",
                classes.join("] [")
            ),
        }
    }

    #[test]
    fn errno_is_related_where_the_port_asks_its_world_for_it() {
        let c = def(&[LOCATION, GETENV], "");
        let world = |ms: &[&str]| -> BTreeSet<String> { ms.iter().map(|m| (*m).into()).collect() };
        assert!(kept(Some(&world(&["errno", "stat"])), &c));
        assert!(kept(Some(&world(&["set_errno"])), &c));
        // The port's world returns the number with the descriptor, or the
        // port takes no world.
        assert!(!kept(Some(&world(&["«open»"])), &c));
        assert!(!kept(None, &c));
        // The C side does not reach the word.
        assert!(!kept(Some(&world(&["errno"])), &def(&["Ext.stat"], "")));
        assert!(given_strings(&c));
        assert!(!given_strings(&def(&[LOCATION], "")));
    }

    #[test]
    fn the_word_is_apart_from_the_other_objects() {
        let path = ("path".to_owned(), "path (s_path.length + 1)".to_owned());
        let got = held(
            (&def(&[LOCATION], ""), "rmpv_misc"),
            Some("M.Statics.init"),
            &[path],
        );
        let binders: Vec<&str> = got.iter().map(|(b, _)| b.as_str()).collect();
        assert_eq!(
            binders,
            [
                "(p_errno : Achates.Ptr) (h_errno : Equiv.Host.Writable m p_errno 4 4)",
                "(h_errno_static : Equiv.NotStatic M.Statics.init p_errno)",
                "(h_errno_path : Equiv.ApartAt p_errno 4 path (s_path.length + 1))",
            ]
        );
    }

    #[test]
    fn a_buffer_grown_until_the_path_fits_stays_below_the_models_bound() {
        let grows = "  let t23 : Ptr ← Ext.getcwd.call wd_4 t22\n  \
                     let t29 : Ptr ← Talloc.ta_xrealloc_size ctx wd_4 t28\n";
        let got = held((&def(&[LOCATION], grows), "rmpv_misc"), None, &[]);
        assert_eq!(
            got.last().map(|(b, _)| b.as_str()),
            Some("(h_errno_cwd : Equiv.Host.CwdFits inst.errno inst.getcwd Equiv.allocBound)")
        );
        let once = "  let t23 : Ptr ← Ext.getcwd.call wd_4 t22\n";
        assert_eq!(
            held((&def(&[LOCATION], once), "rmpv_misc"), None, &[]).len(),
            1
        );
    }

    #[test]
    fn a_string_of_the_environment_the_c_side_copies_is_short() {
        let asks = "  let t1 : Ptr ← Ext.getenv.call Statics.str_139\n";
        let copies = format!("{asks}  let t17 : Ptr ← Talloc.ta_xstrdup ctx e_wd_1\n");
        let got = held((&def(&[LOCATION, GETENV], &copies), "rmpv_misc"), None, &[]);
        assert_eq!(
            got.last().map(|(b, _)| b.as_str()),
            Some("(h_getenv_small : Equiv.Host.EnvFits inst.getenv Equiv.allocBound)")
        );
        assert_eq!(
            held((&def(&[LOCATION, GETENV], asks), "rmpv_misc"), None, &[]).len(),
            1
        );
    }

    #[test]
    fn every_contract_is_defined_in_a_module_the_statement_imports() {
        let modules = [
            include_str!("../../equiv/Equiv/Errno.lean"),
            include_str!("../../equiv/Equiv/Env.lean"),
            include_str!("../../equiv/Equiv/Entropy.lean"),
            include_str!("../../equiv/Equiv/Files.lean"),
        ];
        let defined = |full: &str| {
            let head = format!("\ndef {} ", full.rsplit('.').next().unwrap());
            modules.iter().any(|m| m.contains(&head))
        };
        for k in CALLS.iter().flat_map(|h| h.contracts) {
            assert!(defined(k.def), "no `{}`", k.def);
        }
        assert!(defined(RELATION.trim()) && defined("Equiv.Host.CwdFits"));
        assert!(defined("Equiv.Host.EnvFits"));
    }

    #[test]
    fn only_a_result_that_says_the_call_failed_leaves_errno() {
        assert_eq!(
            after("r = Achates.Ptr.null", "y.2"),
            "(r = Achates.Ptr.null → Equiv.Host.ErrnoIs inst.errno p_errno m' y.2)"
        );
        assert_eq!(region(), "(p_errno, 4)");
    }
}
