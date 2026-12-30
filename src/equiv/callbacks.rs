//! Calls through a pointer that a libmpv client set (`stream_cb.c`'s calls
//! of `read_fn`, `seek_fn`, `size_fn` and `close_fn`).
//!
//! Achates emits a call through a pointer as a `match` on it: an arm for
//! each function of the selection of a compatible C type, NULL undefined,
//! and any other pointer a call of the class of the pointer's C type
//! (`Ext.«long(*)(void*,char*,unsigned_long)»`), a parameter of the
//! definition that takes the pointer and then the call's arguments. A
//! theorem gives that class a value as it gives an external function one
//! ([`super::links`]). Where its statement relates a stream to a client's
//! registration (`Backend_stream_cb`, over the registrations' callbacks
//! `cbs`) and its Rust side calls the port's outside world for the call,
//! the value is a variable with a contract (`Equiv/Host.lean`): a call
//! through the pointer a registration set, with its cookie, agrees with the
//! world's method for that registration. Elsewhere it is a variable with no
//! contract, and the theorem holds for every function such a pointer may
//! hold.
//!
//! A theorem that relates the pointer to a client's function also holds
//! for every value of a callee that only the other arms of such a call
//! reach (`stream_cb.c`'s `s_close`, whose `close_fn` has the C type of
//! `stream_aes_ctr.c`'s `priv_destructor`, which calls `av_free`): a
//! client's function is none of the selection's, so those arms never run.
//! A theorem whose call can reach that destructor (`free_stream`'s) takes
//! the contract of `av_free` ([`super::calleefn`]).

use std::collections::BTreeSet;

use super::lean::{self, Def};
use super::links::{HostContract, Library, Linked, binders};
use super::structs::{Backend, Port, Record, slot};

/// The binder of the callbacks of every client registration, which a
/// theorem takes for all of them: `cbs k` is the `mpv_stream_cb_info` the
/// client's `open_fn` filled for the registration the port numbers `k`.
pub(crate) const CALLBACKS_BINDER: &str = "(cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks)";

/// A call through a pointer that a client set which the port makes as a
/// call of its outside world.
pub(crate) struct PointerCall {
    /// The pointer's C type, as the class's key spells it.
    pub(crate) key: &'static str,
    pub(crate) contract: HostContract,
}

/// The calls through a pointer of `mpv_stream_cb_info` that `stream_cb.c`
/// makes, each with its contract. `close_fn` and `cancel_fn` have one C
/// type; only `close_fn` is called through a pointer (`mp_cancel` calls
/// `cancel_fn`), so the contract states the call of the pointer at
/// `close_fn`, which the C side reads at byte 32 of the info.
/// `docs/research/contract-check/client_cb_check.c` checks them against
/// mpv's compiled C with a scripted client.
pub(crate) const POINTER: &[PointerCall] = &[
    PointerCall {
        key: "long(*)(void*,char*,unsigned_long)",
        contract: HostContract {
            def: "Equiv.Host.readFn",
            method: "read_fn",
            args: "",
            words: "called with the `read_fn` and the cookie of a client's registration (`cbs`), \
                    a buffer of writable bytes and their number, which is the length of the \
                    port's slice, returns what the world's `read_fn` returns for that \
                    registration, from -1 to that number; writes no byte of the model's memory \
                    but that many bytes at the buffer, and leaves there the first that many of \
                    the slice the world gives back, which past them is the port's slice as handed",
        },
    },
    PointerCall {
        key: "long(*)(void*,long)",
        contract: HostContract {
            def: "Equiv.Host.seekFn",
            method: "seek_fn",
            args: "",
            words: "called with the `seek_fn` and the cookie of a client's registration (`cbs`) \
                    and an offset, returns what the world's `seek_fn` returns for that \
                    registration and offset, and writes no byte of the model's memory",
        },
    },
    PointerCall {
        key: "long(*)(void*)",
        contract: HostContract {
            def: "Equiv.Host.sizeFn",
            method: "size_fn",
            args: "",
            words: "called with the `size_fn` and the cookie of a client's registration (`cbs`), \
                    returns what the world's `size_fn` returns for that registration, and \
                    writes no byte of the model's memory",
        },
    },
    PointerCall {
        key: "void(*)(void*)",
        contract: HostContract {
            def: "Equiv.Host.closeFn",
            method: "close_fn",
            args: "",
            words: "called with the `close_fn` and the cookie of a client's registration \
                    (`cbs`), returns where the world's `close_fn` returns for that \
                    registration, and writes no byte of the model's memory",
        },
    },
];

/// A backend whose state holds a client's registration: `stream_cb.c`
/// keeps the client's `mpv_stream_cb_info` at the start of its `priv`,
/// where the port keeps a `StreamCbInfo` (`Equiv.Host.CbInfoAt`).
pub(crate) struct Client {
    /// The C file's stem, which is also the port's module of its
    /// functions.
    pub(crate) stem: &'static str,
    /// The host struct's member that points to the backend's record.
    pub(crate) member: &'static str,
    /// The port's type of the record, as the Aeneas output names it.
    pub(crate) ty: &'static str,
    /// The record's field (in C, its first member) that holds the info.
    pub(crate) info: &'static str,
}

/// The backends whose record holds a client's registration.
pub(crate) const CLIENTS: &[Client] = &[Client {
    stem: "stream_cb",
    member: "priv",
    ty: "stream_cb.Priv",
    info: "info",
}];

/// The relation of a client's `mpv_stream_cb_info` to the port's
/// `StreamCbInfo` (`Equiv/Host.lean`).
pub(crate) const CB_INFO_AT: &str = "Equiv.Host.CbInfoAt";

/// The predicate that the host struct `host` (the Rust `host_ty`) runs on
/// the backend `c`, whose record holds a client's registration: the
/// host's `void *` member points to the record, whose first member is the
/// client's `mpv_stream_cb_info`, which holds the callbacks `cbs` gives
/// the registration of the `StreamCbInfo` the port keeps in the variant.
/// The record's other members are left out, as a relation leaves out a
/// handle. Or why there is none.
pub(crate) fn client_backend(
    c: &Client,
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
) -> Result<Backend, String> {
    let (en, var, o, field) = slot(host, c.member, host_ty, c.ty, port)?;
    let name = format!("Backend_{}", c.stem);
    let text = format!(
        "/-- The {host} at `p` runs on `{stem}.c`'s backend: its member `{tag}`\n\
         points to a record whose first member, the client's `mpv_stream_cb_info`,\n\
         holds the callbacks `cbs` gives the registration of the `{info}` of the\n\
         record `w` the port keeps as `{en}.{var} w` in `{field}`\n\
         (`{CB_INFO_AT}`). -/\n\
         def {name} (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (m : Achates.Mem)\n    \
         (p : Achates.Ptr) (v : {root}.{host_ty}) : Prop :=\n  \
         ∃ q w, v.{field} = {root}.{en}.{var} w ∧ Equiv.FieldIs m p {o} Achates.Ptr q ∧\n    \
         {CB_INFO_AT} cbs m q w.{info}\n",
        host = host.named(),
        stem = c.stem,
        tag = c.member,
        info = c.info,
        root = port.root
    );
    let variant = format!("{en}.{var}");
    Ok(Backend {
        name,
        field,
        variant,
        text,
    })
}

/// The contract of one class of calls through a pointer, as the linker
/// found it, kept apart until the statement says whether it relates a
/// stream to a client's registration ([`settle`]).
#[derive(Debug, Clone)]
pub(crate) struct Callback {
    /// The hypothesis, as a binder.
    pub(crate) binder: String,
    /// The hypothesis and the definition of its contract.
    pub(crate) host: (String, String),
    /// What it claims, in words.
    pub(crate) words: String,
    /// The class and its C type, for the documentation where no contract
    /// is taken.
    pub(crate) free: String,
}

/// The contract of a call of the class `class` (C type `key`) that the
/// Rust side, which reaches the methods `world` of the outside world,
/// makes as a call of the world, if it has one.
pub(crate) fn callback(
    class: &str,
    key: &str,
    world: Option<&BTreeSet<String>>,
) -> Option<Callback> {
    let p = POINTER.iter().find(|p| p.key == key)?;
    let k = &p.contract;
    if !world.is_some_and(|w| w.contains(k.method)) {
        return None;
    }
    let hyp = format!("contract_{}", k.method);
    Some(Callback {
        binder: format!("({hyp} : {} cbs {class}.call inst.{})", k.def, k.method),
        host: (hyp.clone(), k.def.to_owned()),
        words: format!(
            "the call through a pointer of C type `{key}` (a client's callback, `{hyp}`, `{}`) {}",
            k.def, k.words
        ),
        free: free_label(class, key),
    })
}

/// How the documentation names a class taken for every function.
pub(crate) fn free_label(class: &str, key: &str) -> String {
    format!("`{key}` (`{class}`)")
}

/// The binders `def`, a definition of `lib`, needs only in the arms of its
/// calls through a pointer that name a function of the selection
/// (`| Ptr.fn "<name>" => ..`): the classes it calls there, and the
/// binders of the definitions it calls there, that no other line needs.
pub(crate) fn arm_only(def: &Def, lib: &Library) -> BTreeSet<String> {
    let (arms, rest): (Vec<&str>, Vec<&str>) = def
        .body
        .lines()
        .partition(|l| l.trim_start().starts_with("| Ptr.fn \""));
    let needs = |lines: &[&str]| {
        let body = lines.join("\n");
        let mut out: BTreeSet<String> = binders(def)
            .into_iter()
            .filter(|b| body.contains(&format!("{b}.call")))
            .collect();
        for callee in lean::named_in(&lib.defs, &def.name, &body) {
            if let Some(d) = lib.defs.get(&callee) {
                out.extend(binders(d));
            }
        }
        out
    };
    let outside = needs(&rest);
    needs(&arms).difference(&outside).cloned().collect()
}

/// Settles the contracts of calls through a pointer once the statement is
/// known: where it relates a stream to a client's registration (it takes
/// `cbs`), each contract joins the theorem's; elsewhere none does, the
/// classes are taken for every function, and a callee only the other arms
/// reach leaves the theorem without one, as before.
pub(crate) fn settle(l: &mut Linked, takes_cbs: bool) -> Result<(), String> {
    if !takes_cbs {
        if let Some(why) = l.unreached.first() {
            return Err(why.clone());
        }
        let free: Vec<String> = l.callbacks.drain(..).map(|c| c.free).collect();
        l.free.extend(free);
        return Ok(());
    }
    for c in l.callbacks.drain(..) {
        l.binders.push(c.binder);
        l.contracts.push(c.words);
        l.host.push(c.host);
    }
    Ok(())
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::*;
    use crate::equiv::links::{Linker, Stated, apply};
    use crate::equiv::structs::Member;

    const EXTERNALS: &str = "namespace S\n\n\
        /-- C function `lib_free`. -/\nclass Ext.lib_free where\n  call : Ptr → M Unit\n\n\
        /-- Calls through a pointer of C type `void(*)(void*)` to a function the selection does \
        not define: the pointer, then the call's arguments. -/\n\
        class Ext.«void(*)(void*)» where\n  call : Ptr → Ptr → M Unit\n\n\
        /-- Calls through a pointer of C type `long(*)(void*)` to a function the selection does \
        not define: the pointer, then the call's arguments. -/\n\
        class Ext.«long(*)(void*)» where\n  call : Ptr → Ptr → M I64\n";

    fn own() -> Library {
        let text = "namespace S.S_d_c\n\n\
            def dtor [Ext.lib_free] (fuel : Nat) (p : Ptr) : M Unit := do\n  \
            Ext.lib_free.call p\n\n\
            end S.S_d_c\n\nnamespace S.S_cb_c\n\n\
            def s_close [Ext.lib_free] [Ext.«void(*)(void*)»] (fuel : Nat) (s : Ptr) : M Unit := do\n  \
            let t4 : Ptr ← Mem.load Ptr s\n  \
            (match t4 with\n    \
            | Ptr.fn \"S.S_d_c.dtor\" => S.S_d_c.dtor fuel s\n    \
            | Ptr.null => ub \"call through a null pointer\"\n    \
            | _ => Ext.«void(*)(void*)».call t4 s)\n  pure ()\n\n\
            def get_size [Ext.«long(*)(void*)»] (fuel : Nat) (s : Ptr) : M I64 := do\n  \
            let t4 : Ptr ← Mem.load Ptr s\n  \
            (match t4 with\n    \
            | Ptr.null => ub \"call through a null pointer\"\n    \
            | _ => Ext.«long(*)(void*)».call t4 s)\n\n\
            def frees [Ext.lib_free] [Ext.«void(*)(void*)»] (fuel : Nat) (s : Ptr) : M Unit := do\n  \
            S.S_d_c.dtor fuel s\n\n\
            end S.S_cb_c\n";
        let defs = lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        Library::new("S", defs, EXTERNALS)
    }

    fn stated(_: &str) -> Result<Stated, String> {
        Err("no template".to_owned())
    }

    fn link(own: &Library, name: &str, world: &[&str]) -> Result<Linked, String> {
        let world: BTreeSet<String> = world.iter().map(|m| (*m).to_owned()).collect();
        Linker::new(own, None, "r.misc".to_owned(), &stated)
            .in_world(Some(world))
            .link(own.defs.get(name).expect("defined"))
    }

    #[test]
    fn a_pointer_class_is_read_with_its_c_type() {
        let own = own();
        assert_eq!(
            own.classes.get("Ext.«void(*)(void*)»").map(String::as_str),
            Some("void(*)(void*)")
        );
    }

    #[test]
    fn a_call_the_world_makes_takes_its_contract_where_the_statement_takes_cbs() {
        let own = own();
        let mut l = link(&own, "S.S_cb_c.get_size", &["size_fn"]).expect("linked");
        assert_eq!(l.binders, ["[S.Ext.«long(*)(void*)»]"]);
        settle(&mut l, true).expect("settled");
        assert_eq!(
            l.binders[1],
            "(contract_size_fn : Equiv.Host.sizeFn cbs S.Ext.«long(*)(void*)».call inst.size_fn)"
        );
        assert_eq!(
            l.host,
            [(
                "contract_size_fn".to_owned(),
                "Equiv.Host.sizeFn".to_owned()
            )]
        );
        let text = format!(
            "/-- `f`. -/\ntheorem f {CALLBACKS_BINDER} (m : Achates.Mem) :\n    Equiv.Equal (fun fuel => S.S_cb_c.get_size fuel s)"
        );
        let applied = apply(&text, "S.S_cb_c.get_size", &l);
        assert_eq!(applied.matches(CALLBACKS_BINDER).count(), 1, "{applied}");
        assert!(applied.contains("(contract_size_fn : "), "{applied}");
        // Without `cbs` in the statement, the class is taken for every
        // function.
        let mut l = link(&own, "S.S_cb_c.get_size", &["size_fn"]).expect("linked");
        settle(&mut l, false).expect("settled");
        assert_eq!(l.binders, ["[S.Ext.«long(*)(void*)»]"]);
        assert_eq!(l.free, ["`long(*)(void*)` (`S.Ext.«long(*)(void*)»`)"]);
        assert!(apply(&text, "S.S_cb_c.get_size", &l).contains(
            "For every function the selection does not define, called through a pointer of: \
             `long(*)(void*)`"
        ));
    }

    #[test]
    fn a_callee_only_the_selections_arms_reach_waits_for_the_statement() {
        let own = own();
        let mut l = link(&own, "S.S_cb_c.s_close", &["close_fn"]).expect("linked");
        assert_eq!(l.binders, ["[S.Ext.lib_free]", "[S.Ext.«void(*)(void*)»]"]);
        assert_eq!(l.unreached.len(), 1);
        settle(&mut l, true).expect("the statement rules the arm out");
        let mut l = link(&own, "S.S_cb_c.s_close", &["close_fn"]).expect("linked");
        let why = settle(&mut l, false).expect_err("nothing rules the arm out");
        assert!(why.contains("lib_free"), "{why}");
        // Called outside an arm, the callee leaves the theorem without one.
        let why = link(&own, "S.S_cb_c.frees", &[]).expect_err("no value");
        assert!(why.contains("lib_free"), "{why}");
    }

    #[test]
    fn a_stream_on_a_client_backend_holds_the_registrations_callbacks() {
        let text = "namespace k\n\n\
            structure client.StreamCbInfo where\n  id : Std.U64\n\n\
            structure cb.Priv where\n  info : client.StreamCbInfo\n\n\
            inductive m.Priv where\n| Null : m.Priv\n| Cb : cb.Priv → m.Priv\n\n\
            structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\nend k\n";
        let (defs, c_of, addressed) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
        let port = Port {
            text,
            root: "k",
            defs: &defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        let member = |name: &str, ty: &str, byte| Member {
            name: name.to_owned(),
            ty: ty.to_owned(),
            byte,
            bits: None,
        };
        let host = Record {
            tag: "host".to_owned(),
            size: 16,
            align: 8,
            members: vec![member("pos", "long:i64", 0), member("priv", "ptr<void>", 8)],
            owner: None,
        };
        let c = Client {
            stem: "cb",
            member: "priv",
            ty: "cb.Priv",
            info: "info",
        };
        let b = client_backend(&c, &host, "m.Host", &port).expect("a variant holds it");
        assert_eq!((b.name.as_str(), b.field.as_str()), ("Backend_cb", "priv_"));
        assert_eq!(b.variant, "m.Priv.Cb");
        assert!(
            b.text.contains(
                "def Backend_cb (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (m : Achates.Mem)\n"
            ),
            "{}",
            b.text
        );
        assert!(
            b.text.contains(
                "∃ q w, v.priv_ = k.m.Priv.Cb w ∧ Equiv.FieldIs m p 8 Achates.Ptr q ∧\n    \
                 Equiv.Host.CbInfoAt cbs m q w.info\n"
            ),
            "{}",
            b.text
        );
        let gone = Client { ty: "cb.Gone", ..c };
        let e = client_backend(&gone, &host, "m.Host", &port).err();
        assert_eq!(e.as_deref(), Some("no variant holds `cb.Gone`"));
    }

    #[test]
    fn every_contract_of_a_call_through_a_pointer_is_defined() {
        const HOST_LEAN: &str = include_str!("../../equiv/Equiv/Host.lean");
        assert!(HOST_LEAN.contains("\ndef CbInfoAt "), "no `{CB_INFO_AT}`");
        for p in POINTER {
            let short = p
                .contract
                .def
                .strip_prefix("Equiv.Host.")
                .expect("in Equiv.Host");
            assert!(
                HOST_LEAN.contains(&format!("\ndef {short} ")),
                "no `{}` in Equiv/Host.lean",
                p.contract.def
            );
        }
    }
}
