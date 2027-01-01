//! The port's outside world: a Rust function that takes it, as Aeneas
//! translates one generic in the trait `Host` (`(hostHostInst :
//! host.Host H) (h : H)` first), the methods of it that functions call, and
//! the binders a theorem gives it.

use std::collections::BTreeSet;

use crate::equiv::lean::Def;
use crate::equiv::links::NAMES_BINDER;

/// A backend whose state is an object of the outside world: its C file
/// keeps a pointer to the object in the host struct's `void *` member,
/// and the port keeps the world's handle of it in a variant of its enum of
/// backend states. The world's `names` relate the two.
pub(crate) struct Handle {
    /// The C file's stem, which is also the port's module of its
    /// functions.
    pub(crate) stem: &'static str,
    /// The host struct's member that points to the object.
    pub(crate) member: &'static str,
    /// The port's type of the handle, as the Aeneas output names its
    /// structure; the world names the object by its `id`.
    pub(crate) ty: &'static str,
    /// The object's size in the program's memory, as `Equiv/Host.lean`
    /// names it: the bytes a call on it may change.
    pub(crate) size: &'static str,
}

/// The backends whose state is an object of the outside world, each read
/// from the C: `stream_lavf.c`'s `open_f` keeps the `AVIOContext *` that
/// `avio_open2` gave (never NULL there: it then reads `avio->av_class`) in
/// `stream->priv`, and each of its functions reads it back as
/// `AVIOContext *avio = s->priv`; the port keeps the world's `AvioContext`
/// in `Priv::Lavf`.
pub(crate) const HANDLES: &[Handle] = &[Handle {
    stem: "stream_lavf",
    member: "priv",
    ty: "avio.AvioContext",
    size: "Equiv.Host.avioSizeof",
}];

/// The port's outside world, when the Rust function takes it first: the
/// full name of the structure and the parameters after the world's.
pub(super) fn host_params(rust: &Def) -> (Option<String>, &[(String, String)]) {
    match rust.params.as_slice() {
        [(_, inst), (_, w), after @ ..] if w == "H" => inst
            .strip_suffix(" H")
            .filter(|s| s.ends_with("host.Host"))
            .map_or((None, &rust.params[..]), |s| {
                let root = rust.name.split('.').next().unwrap_or_default();
                (Some(format!("{root}.{s}")), after)
            }),
        _ => (None, &rust.params),
    }
}

/// The Rust function takes the port's outside world.
pub(crate) fn takes_world(rust: &Def) -> bool {
    host_params(rust).0.is_some()
}

/// The methods of the port's outside world that the definitions `defs`
/// call: `inst.m` for the instance `inst` each one takes first.
pub(crate) fn world_methods<'a>(defs: impl IntoIterator<Item = &'a Def>) -> BTreeSet<String> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = BTreeSet::new();
    for d in defs {
        let (Some(_), Some((inst, _))) = (host_params(d).0, d.params.first()) else {
            continue;
        };
        let head = format!("{inst}.");
        for (i, _) in d.body.match_indices(&head) {
            let before = d.body.get(..i).and_then(|b| b.chars().next_back());
            if before.is_some_and(|c| ident(c) || c == '.') {
                continue;
            }
            // A name that is a word of Lean's is quoted («open»).
            let rest = d.body.get(i + head.len()..).unwrap_or_default();
            let rest = rest.trim_start_matches('«');
            let name: String = rest.chars().take_while(|c| ident(*c)).collect();
            if !name.is_empty() {
                out.insert(name);
            }
        }
    }
    out
}

/// `body` calls `f` with `arg` first: `f arg` and then no more of a name.
pub(super) fn calls_with(body: &str, f: &str, arg: &str) -> bool {
    let call = format!("{f} {arg}");
    body.match_indices(&call).any(|(i, _)| {
        body.get(i + call.len()..)
            .and_then(|r| r.chars().next())
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'))
    })
}

/// The emitted C `body` hands one of its locals to a callee left a
/// parameter: a block it makes (`let x ← Mem.alloca ..`) is an argument
/// of an `Ext.<name>.call` (`fstat (fd, &st)`).
pub(super) fn hands_local(body: &str) -> bool {
    let locals: Vec<&str> = body
        .lines()
        .filter_map(|l| l.trim().strip_prefix("let ")?.split_once(" ← Mem.alloca "))
        .filter_map(|(x, _)| x.split_whitespace().next())
        .collect();
    let word = |c: char| !(c.is_alphanumeric() || c == '_');
    body.lines()
        .filter_map(|l| l.split_once(".call "))
        .filter(|(f, _)| f.contains("Ext."))
        .any(|(_, args)| args.split(word).any(|w| locals.contains(&w)))
}

/// What a backend's predicate takes before the memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Takes {
    /// The world's `names`: the backend keeps an object of the world.
    Names,
    /// The client's callbacks `cbs`: the backend keeps a client's
    /// registration.
    Callbacks,
}

impl Takes {
    /// The argument, as the predicate's application names it.
    pub(crate) const fn arg(self) -> &'static str {
        match self {
            Self::Names => "names",
            Self::Callbacks => "cbs",
        }
    }

    /// The theorem's binder of the argument.
    const fn binder(self) -> &'static str {
        match self {
            Self::Names => NAMES_BINDER,
            Self::Callbacks => super::callbacks::CALLBACKS_BINDER,
        }
    }
}

/// The binders a theorem starts with. Where the Rust side takes the
/// port's outside world (the structure `host`): every type of state, every
/// instance and every state, so the theorem holds for every world. Where a
/// backend keeps an object of the world or a client's registration (in
/// `takes`): every naming of the world's objects by C pointers, every
/// client's callbacks.
pub(super) fn head_binders(host: Option<&str>, takes: &[Takes]) -> String {
    let mut out = host
        .map(|h| format!("(H : Type) (inst : {h} H) (h : H) "))
        .unwrap_or_default();
    for t in [Takes::Names, Takes::Callbacks] {
        if takes.contains(&t) {
            out.push_str(t.binder());
            out.push(' ');
        }
    }
    out
}

/// `binders` without the world's type and instance, which a callee's
/// statement then shares with its caller's: a contract or a step stated
/// by a callee's theorem is about the caller's world, in every state.
pub(crate) fn shared_world(binders: &str) -> &str {
    binders
        .strip_prefix("(H : Type) (inst : ")
        .and_then(|r| r.split_once(" H) "))
        .map_or(binders, |(_, rest)| rest)
}

/// The binders of the world's type and instance that the theorem `text`
/// starts with, where it takes the world.
pub(crate) fn world_binders(text: &str) -> Option<&str> {
    let (_, from) = text.split_at(text.find("(H : Type) (inst : ")?);
    from.get(..from.find(" H) ")? + " H)".len())
}

/// Whether `statement` names the world's type or its instance and binds
/// neither ([`shared_world`]).
pub(crate) fn in_callers_world(statement: &str) -> bool {
    world_binders(statement).is_none()
        && statement
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .any(|w| w == "H" || w == "inst")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(name: &str, params: &[(&str, &str)], body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
                .collect(),
            ret: "Result H".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    #[test]
    fn a_theorem_binds_every_world_and_every_naming() {
        assert_eq!(head_binders(None, &[]), "");
        assert_eq!(
            head_binders(Some("k.host.Host"), &[]),
            "(H : Type) (inst : k.host.Host H) (h : H) "
        );
        assert_eq!(
            head_binders(None, &[Takes::Names]),
            format!("{NAMES_BINDER} ")
        );
        // Each once, the names first.
        let both = [Takes::Callbacks, Takes::Names, Takes::Callbacks];
        assert_eq!(
            head_binders(None, &both),
            format!(
                "{NAMES_BINDER} {} ",
                super::super::callbacks::CALLBACKS_BINDER
            )
        );
    }

    #[test]
    fn the_world_of_a_callee_is_its_callers() {
        assert_eq!(
            shared_world("(H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem)"),
            "(h : H) (m : Achates.Mem)"
        );
        assert_eq!(shared_world("(m : Achates.Mem)"), "(m : Achates.Mem)");
        // The caller's binders, and the statements that need them.
        let caller = "theorem f (H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem) :";
        assert_eq!(
            world_binders(caller),
            Some("(H : Type) (inst : k.host.Host H)")
        );
        assert_eq!(world_binders("theorem f (m : Achates.Mem) :"), None);
        assert!(in_callers_world("(h : H) (m : Achates.Mem) : P m"));
        assert!(in_callers_world("(m : Achates.Mem) : P (k.f inst.stat m)"));
        assert!(!in_callers_world(
            "(m : Achates.Mem) (inst_stat : k.stat) : P m"
        ));
        assert!(!in_callers_world(caller));
        // Methods of the instance each definition takes, and no other.
        let d = def(
            "k.m.f",
            &[("hostHostInst", "host.Host H"), ("h", "H")],
            "let a ← hostHostInst.read h\n  let b ← x.hostHostInst.write h\n  \
             let c ← hostHostInst.«open» h\n  myhostHostInst.close h",
        );
        let plain = def("k.m.g", &[("hostHostInst", "m.T")], "hostHostInst.fstat");
        assert!(takes_world(&d));
        assert!(!takes_world(&plain));
        assert_eq!(
            world_methods([&d, &plain]),
            BTreeSet::from(["open".to_owned(), "read".to_owned()])
        );
        assert!(calls_with("bk.priv_fd s\n", "bk.priv_fd", "s"));
        assert!(calls_with("bk.priv_fd s", "bk.priv_fd", "s"));
        assert!(!calls_with("bk.priv_fd s1", "bk.priv_fd", "s"));
    }

    #[test]
    fn a_local_handed_to_a_callee_of_the_world() {
        let get_size = "  let st_2 ← Mem.alloca 144 8\n  Mem.undefine st_2 144\n  \
            let t4 : I32 ← Ext.fstat.call t3 st_2\n";
        assert!(hands_local(get_size));
        // A local the callee does not get, and a call that is no callee's.
        let kept = "  let st_2 ← Mem.alloca 144 8\n  let t4 : I32 ← Ext.fstat.call t3 st_20\n  \
            let t5 ← S.f.call st_2\n";
        assert!(!hands_local(kept));
        assert!(!hands_local("  let t4 : I32 ← Ext.close.call t3\n"));
    }

    #[test]
    fn the_world_is_a_host_and_its_value() {
        let of = |params: &[(&str, &str)]| {
            let d = def("k.f", params, "");
            let (root, after) = host_params(&d);
            (root, after.len())
        };
        let own = ("x", "Std.U8");
        assert_eq!(
            of(&[("i", "host.Host H"), ("h", "H"), own]),
            (Some("k.host.Host".to_owned()), 1)
        );
        assert_eq!(of(&[("i", "host.Host H"), own]), (None, 2));
        assert_eq!(of(&[("i", "other.Other H"), ("h", "H"), own]), (None, 3));
        assert_eq!(of(&[own]), (None, 1));
    }
}
