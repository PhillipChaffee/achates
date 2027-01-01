//! The members of a struct that point to an object of the outside world
//! of which the port keeps a handle (`struct stream`'s `cancel`): the
//! predicate that the world's `names` relate the two, and where a
//! statement takes it.
//!
//! The struct's relation leaves such a member out: a handle's number has
//! no meaning as a C address. A function that hands the member to a
//! callee whose contract takes `names` (`mp_cancel_test (s->cancel)`) is
//! true only of a struct whose member and the port's handle name the same
//! object, which the predicate says. Both sides copy into a stream the
//! handle it is opened with (`stream_create_instance`'s `s->cancel =
//! args->cancel`, the port's `cancel_share(&args.cancel)` in
//! `instance_new`), so every stream mpv makes has it
//! (`docs/research/struct-check/cancel_check.c`).
//!
//! A logger (`struct stream`'s `log`) is such a member too, but the world's
//! `mp_msg` takes any logger, and the port's `MpLog` is a value, not a
//! handle: the predicate says only that the member's bytes are one
//! pointer's. The model refuses to read a pointer from the parts of
//! different pointers, and the relation leaves the member out, so a
//! function that reads it (`MP_DBG (s, ...)`) is true only of a struct
//! whose member holds one. `stream_create_instance` stores `mp_log_new`'s
//! result there, so every stream mpv makes has one.

use super::links::NAMES_BINDER;
use super::structs::{Record, Relation, fields};

/// A member that points to an object of the outside world.
pub(crate) struct MemberHandle {
    /// The struct's tag.
    pub(crate) record: &'static str,
    /// The member, and the port's field of the same name.
    pub(crate) member: &'static str,
    /// The Rust field's type, inside the port's namespace.
    pub(crate) rust: &'static str,
    /// What relates the member's pointer `{c}` and the field `{v}` through
    /// the world's `names`; `None` where the contracts take any pointer
    /// and the predicate says only that the member holds one.
    pub(crate) named: Option<&'static str>,
    /// The callees the C side hands the member to, whose contracts take
    /// `names` (`links::HOST`).
    pub(crate) calls: &'static [&'static str],
}

/// The members that point to an object of the outside world, which a
/// contract with it takes.
pub(crate) const MEMBER_HANDLES: &[MemberHandle] = &[
    MemberHandle {
        record: "stream",
        member: "cancel",
        rust: "cancel.Cancel",
        named: Some("Equiv.Host.Named names {c} {v}.ptr"),
        calls: &["mp_cancel_test", "mp_cancel_get_fd", "mp_cancel_wait"],
    },
    MemberHandle {
        record: "stream",
        member: "log",
        rust: "msg.MpLog",
        named: None,
        calls: &["mp_msg"],
    },
];

/// The module the predicates use (`Equiv.Host.Named`).
pub(crate) const MODULE: &str = "Equiv.Host";

/// A predicate a struct argument takes, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct HandleArg {
    /// Its full name.
    pub(crate) pred: String,
    /// The member.
    pub(crate) member: &'static str,
    /// The callees whose call makes a statement take it.
    pub(crate) calls: &'static [&'static str],
    /// Whether it takes the world's `names`.
    pub(crate) names: bool,
}

/// The predicates of `record`'s members that point to an object of the
/// outside world, whose Rust struct is `ty` (named as the Aeneas file
/// `text` names it, inside `root`): each as a relation of the module, and
/// as an argument takes it, by full name in the namespace `ns`.
pub(crate) fn relations(
    record: &Record,
    ty: &str,
    text: &str,
    root: &str,
    ns: &str,
) -> Vec<(Relation, HandleArg)> {
    let Some(fs) = fields(text, ty) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for h in MEMBER_HANDLES
        .iter()
        .filter(|h| h.record == record.tag && record.owner.is_none())
    {
        let member = record.members.iter().find(|m| m.name == h.member);
        let field = fs.iter().find(|(n, t)| n == h.member && t == h.rust);
        let (Some(member), Some(_)) = (member, field) else {
            continue;
        };
        if !member.ty.starts_with("ptr<") {
            continue;
        }
        let name = format!("Handle_{}_{}", record.tag, h.member);
        let text = h.named.map_or_else(
            || format!(
                "/-- The member `{member}` of the `struct {tag}` at `p` holds one pointer's\n\
                 bytes, whatever it points to: the world's contracts that take the member\n\
                 take any pointer, and the port's `v.{member}` is not related to it. The\n\
                 model refuses to read a pointer from the parts of different pointers. -/\n\
                 def {name} (m : Achates.Mem)\n    \
                 (p : Achates.Ptr) (_v : {root}.{ty}) : Prop :=\n  \
                 ∃ c, Equiv.FieldIs m p {o} Achates.Ptr c\n",
                member = h.member,
                tag = record.tag,
                o = member.byte,
            ),
            |named| format!(
                "/-- The member `{member}` of the `struct {tag}` at `p` points to the object of\n\
                 the outside world that the port's handle `v.{member}` names, as `names`\n\
                 relates them: what a contract with the world that takes the member\n\
                 needs. -/\n\
                 def {name} {NAMES_BINDER} (m : Achates.Mem)\n    \
                 (p : Achates.Ptr) (v : {root}.{ty}) : Prop :=\n  \
                 ∃ c, Equiv.FieldIs m p {o} Achates.Ptr c ∧ {fact}\n",
                member = h.member,
                tag = record.tag,
                o = member.byte,
                fact = named
                    .replace("{c}", "c")
                    .replace("{v}", &format!("v.{}", h.member)),
            ),
        );
        let rel = Relation {
            name: name.clone(),
            apart: String::new(),
            own: None,
            text,
            maps: std::collections::BTreeMap::new(),
            size: 0,
        };
        let arg = HandleArg {
            pred: format!("{ns}.{name}"),
            member: h.member,
            calls: h.calls,
            names: h.named.is_some(),
        };
        out.push((rel, arg));
    }
    out
}

/// The emitted C `bodies` call one of `calls`, which the emitted C names
/// `Ext.<name>.call`.
pub(crate) fn calls_any(bodies: &[&str], calls: &[&str]) -> bool {
    calls.iter().any(|c| {
        let call = format!("Ext.{c}.call");
        bodies.iter().any(|b| b.contains(&call))
    })
}

/// Adds to the statement `text`, after the relation `rel` of each struct
/// argument, the hypothesis `h_<n>_<member>` that the predicate `h`
/// holds of it, and the world's names before the memory where the
/// predicate takes them and the statement does not yet. Returns what it
/// said in words, if it added one.
pub(crate) fn require(text: &mut String, rel: &str, h: &HandleArg) -> Option<String> {
    let head = format!(" : {rel} m ");
    let mut from = 0;
    let mut added = false;
    while let Some(i) = text
        .get(from..)
        .and_then(|t| t.find(&head))
        .map(|i| i + from)
    {
        from = i + head.len();
        let Some(start) = text.get(..i).and_then(|t| t.rfind("(h_")) else {
            continue;
        };
        let Some(n) = text.get(start + 3..i).map(str::to_owned) else {
            continue;
        };
        let binder = format!("(h_{n} : {rel} m {n} v_{n})");
        if text.get(start..start + binder.len()) != Some(binder.as_str()) {
            continue;
        }
        let names = if h.names { " names" } else { "" };
        let hyp = format!(" (h_{n}_{} : {}{names} m {n} v_{n})", h.member, h.pred);
        if text.contains(&hyp) {
            continue;
        }
        text.insert_str(start + binder.len(), &hyp);
        from = start + binder.len() + hyp.len();
        added = true;
    }
    if !added {
        return None;
    }
    if !h.names {
        return Some(format!(
            "the member `{}` of each struct holds one pointer's bytes, which the C side \
             hands to the world, as `{}` says",
            h.member, h.pred
        ));
    }
    if !text.contains(NAMES_BINDER) {
        let named = format!("{NAMES_BINDER} (m : Achates.Mem)");
        *text = text.replacen("(m : Achates.Mem)", &named, 1);
    }
    Some(format!(
        "the member `{}` of each struct points to the object of the outside world the \
         port's handle names, as `{}` says",
        h.member, h.pred
    ))
}

#[cfg(test)]
#[expect(
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::structs::Member;

    fn record() -> Record {
        let member = |name: &str, ty: &str, byte| Member {
            name: name.to_owned(),
            ty: ty.to_owned(),
            byte,
            bits: None,
        };
        Record {
            tag: "stream".to_owned(),
            size: 224,
            align: 8,
            members: vec![
                member("pos", "long:i64", 56),
                member("log", "ptr<struct mp_log>", 152),
                member("cancel", "ptr<struct mp_cancel>", 168),
            ],
            owner: None,
        }
    }

    const PORT: &str = "namespace k\n\n\
        structure stream_h.Stream where\n  pos : Std.I64\n  log : msg.MpLog\n  \
        cancel : cancel.Cancel\n\n";

    #[test]
    fn a_member_that_points_to_the_world_gets_a_predicate_through_names() {
        let made = relations(&record(), "stream_h.Stream", PORT, "k", "N");
        let [(rel, arg), (log, log_arg)] = made.as_slice() else {
            panic!("two predicates: {made:?}");
        };
        assert_eq!(rel.name, "Handle_stream_cancel");
        assert_eq!(arg.pred, "N.Handle_stream_cancel");
        assert!(rel.text.contains(&format!(
            "def Handle_stream_cancel {NAMES_BINDER} (m : Achates.Mem)\n    \
             (p : Achates.Ptr) (v : k.stream_h.Stream) : Prop :=\n  \
             ∃ c, Equiv.FieldIs m p 168 Achates.Ptr c ∧ Equiv.Host.Named names c v.cancel.ptr\n"
        )));
        assert!(arg.names);
        // The logger: one pointer's bytes, and no names.
        assert_eq!(log_arg.pred, "N.Handle_stream_log");
        assert!(!log_arg.names);
        assert!(log.text.contains(
            "def Handle_stream_log (m : Achates.Mem)\n    \
             (p : Achates.Ptr) (_v : k.stream_h.Stream) : Prop :=\n  \
             ∃ c, Equiv.FieldIs m p 152 Achates.Ptr c\n"
        ));
        // A port whose fields are no handles, or a record of a file: none.
        let other = PORT
            .replace("cancel.Cancel", "Std.U64")
            .replace("msg.MpLog", "Std.U64");
        assert!(relations(&record(), "stream_h.Stream", &other, "k", "N").is_empty());
        let mut own = record();
        own.owner = Some("stream_file".to_owned());
        assert!(relations(&own, "stream_h.Stream", PORT, "k", "N").is_empty());
    }

    #[test]
    fn a_statement_that_hands_the_member_on_takes_the_predicate() {
        let arg = HandleArg {
            pred: "N.Handle_stream_cancel".to_owned(),
            member: "cancel",
            calls: &["mp_cancel_test"],
            names: true,
        };
        assert!(calls_any(
            &["  let t6 : Bool ← Ext.mp_cancel_test.call t5"],
            arg.calls
        ));
        assert!(!calls_any(&["  Ext.mp_cancel_testx.call t5"], arg.calls));
        let mut text =
            "theorem f (m : Achates.Mem) (s : Achates.Ptr) (v_s : k.S) (h_s : N.Rel_s m s v_s) \
            (h_s_own : N.Own_s m s v_s) :\n"
                .to_owned();
        let why = require(&mut text, "N.Rel_s", &arg);
        assert!(why.is_some(), "{text}");
        assert!(text.starts_with(&format!("theorem f {NAMES_BINDER} (m : Achates.Mem)")));
        assert!(text.contains(
            "(h_s : N.Rel_s m s v_s) (h_s_cancel : N.Handle_stream_cancel names m s v_s) (h_s_own"
        ));
        // Once only, and the names once.
        let again = text.clone();
        assert!(require(&mut text, "N.Rel_s", &arg).is_none());
        assert_eq!(text, again);
        assert_eq!(text.matches(NAMES_BINDER).count(), 1);
    }

    #[test]
    fn a_statement_that_logs_takes_the_logger_without_names() {
        let arg = HandleArg {
            pred: "N.Handle_stream_log".to_owned(),
            member: "log",
            calls: &["mp_msg"],
            names: false,
        };
        assert!(calls_any(&["  Ext.mp_msg.call t1 t2 t3 t4"], arg.calls));
        let mut text =
            "theorem f (m : Achates.Mem) (s : Achates.Ptr) (v_s : k.S) (h_s : N.Rel_s m s v_s) :\n"
                .to_owned();
        let why = require(&mut text, "N.Rel_s", &arg);
        assert!(
            why.is_some_and(|w| w.contains("one pointer's bytes")),
            "{text}"
        );
        assert_eq!(
            text,
            "theorem f (m : Achates.Mem) (s : Achates.Ptr) (v_s : k.S) (h_s : N.Rel_s m s v_s) \
             (h_s_log : N.Handle_stream_log m s v_s) :\n"
        );
        assert!(!text.contains(NAMES_BINDER));
    }

    #[test]
    fn every_struct_argument_gets_the_predicate() {
        let arg = HandleArg {
            pred: "N.Handle_stream_log".to_owned(),
            member: "log",
            calls: &["mp_msg"],
            names: false,
        };
        let mut text = "theorem f (m : Achates.Mem) (h_s : N.Rel_s m s v_s) \
                        (h_t : N.Rel_s m t v_t) (h_u : N.Rel_r m u v_u) :\n"
            .to_owned();
        assert!(require(&mut text, "N.Rel_s", &arg).is_some());
        assert_eq!(
            text,
            "theorem f (m : Achates.Mem) (h_s : N.Rel_s m s v_s) \
             (h_s_log : N.Handle_stream_log m s v_s) (h_t : N.Rel_s m t v_t) \
             (h_t_log : N.Handle_stream_log m t v_t) (h_u : N.Rel_r m u v_u) :\n"
        );
    }
}
