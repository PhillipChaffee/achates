//! A `void *` member whose record depends on the backend the struct names:
//! `struct stream_open_args`'s `special_arg`, which mpv sets only together
//! with `sinfo` (`stream_memory_open` points it to a `struct bstr`,
//! `stream_concat_open` to `stream_concat.c`'s own `struct priv` holding
//! the streams to join), against the port's enum `backend.SpecialArg`,
//! whose variants hold those values (`Bstr`, `Concat`) or none (`Null`).
//!
//! The struct's relation leaves the member out, so the port may change its
//! field (`stream_concat.c`'s `open2` moves the list out) while the C side
//! only reads it. A theorem whose C side reads the member takes it as a
//! hypothesis of its own (`Special_<tag>`, generated with the relations):
//! what the C member points to for each variant. Where the port's own body
//! panics on a variant (`| backend.SpecialArg.Concat _ => fail panic`), the
//! theorem also takes that the field is not that variant: mpv passes each
//! value only to the backend that `sinfo` names, which
//! `docs/research/special-check/special_check.py` checks on mpv's sources.

use std::fmt::Write as _;

use std::collections::BTreeMap;

use super::lean::{self, Def};
use super::shape::{Passed, Statement};
use super::structs::{Port, Record, Relation};

/// What the member points to for one variant of the port's enum.
pub(crate) enum Case {
    /// No value: the member is NULL.
    Null,
    /// A `struct bstr` that holds the variant's bytes
    /// (`alloc.vec.Vec Std.U8`).
    Bstr,
    /// A record whose `struct <record> **` member at byte `list` and `int`
    /// member at byte `count` hold, in order, the structs that the
    /// record's relation relates to the variant's vector of them, and how
    /// many.
    Structs {
        record: &'static str,
        list: u64,
        count: u64,
    },
}

/// A member whose record depends on the backend.
pub(crate) struct Special {
    /// The key of the record that holds it (`stream_open_args`).
    pub(crate) record: &'static str,
    /// The member (`special_arg`).
    pub(crate) member: &'static str,
    /// What it points to for each variant of the port's enum, by the
    /// variant's name.
    pub(crate) cases: [(&'static str, Case); 3],
}

/// The members of the selections whose record depends on the backend, as
/// mpv's C names them. `stream_concat.c`'s `struct priv` holds its
/// `struct stream **streams` at byte 0 and its `int num_streams` at 8.
pub(crate) const SPECIALS: [Special; 1] = [Special {
    record: "stream_open_args",
    member: "special_arg",
    cases: [
        ("Null", Case::Null),
        ("Bstr", Case::Bstr),
        (
            "Concat",
            Case::Structs {
                record: "stream",
                list: 0,
                count: 8,
            },
        ),
    ],
}];

/// The module that defines `PtrArray`, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.PtrArray", "Equiv/PtrArray.lean");

/// The predicate a `Structs` case says of its record.
pub(crate) const ARRAY: &str = "Equiv.PtrArray";

/// What a theorem needs of a struct argument whose record has such a
/// member.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SpecialArg {
    /// The full name of the struct's relation.
    pub(crate) rel: String,
    /// The member's byte.
    pub(crate) byte: u64,
    /// The member's predicate and what a theorem needs to use it, or why
    /// there is none.
    pub(crate) pred: Result<Pred, String>,
}

/// The predicate of such a member, as a theorem names it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Pred {
    /// Its full name (`Special_<tag>`).
    pub(crate) name: String,
    /// The port's field that holds the enum.
    pub(crate) field: String,
    /// The enum's full name.
    pub(crate) en: String,
    /// The variants whose case is a record of structs.
    pub(crate) lists: Vec<String>,
}

/// The member of `host` (the Rust `host_ty`) whose record depends on the
/// backend, if it has one: its predicate, as a relation to write with the
/// others, and what a theorem needs of it, or why there is none.
/// `relations` are those made so far; `ns` is the namespace of the
/// relations.
pub(crate) fn relate(
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
    relations: &[Relation],
    ns: &str,
) -> Option<(Option<Relation>, SpecialArg)> {
    let sp = SPECIALS.iter().find(|s| s.record == host.tag)?;
    let byte = host
        .members
        .iter()
        .find(|m| m.name == sp.member && m.ty.ends_with("ptr<void>"))?
        .byte;
    let made = made(sp, (host, byte), host_ty, port, relations, ns);
    let (relation, pred) = match made {
        Ok((r, p)) => (Some(r), Ok(p)),
        Err(why) => (None, Err(why)),
    };
    let arg = SpecialArg {
        rel: format!("{ns}.Rel_{}", host.tag),
        byte,
        pred,
    };
    Some((relation, arg))
}

/// [`relate`] for the member `sp` of `host`, at byte `byte`.
fn made(
    sp: &Special,
    (host, byte): (&Record, u64),
    host_ty: &str,
    port: &Port<'_>,
    relations: &[Relation],
    ns: &str,
) -> Result<(Relation, Pred), String> {
    let fields = super::structs::fields(port.text, host_ty)
        .ok_or_else(|| format!("no fields of `{host_ty}` in the Aeneas output"))?;
    let (field, en) = fields
        .iter()
        .find(|(n, _)| n == sp.member)
        .ok_or_else(|| format!("`{host_ty}` has no field `{}`", sp.member))?;
    let variants = variants(port.text, en).ok_or_else(|| format!("no enum `{en}`"))?;
    let root = port.root;
    let mut arms = String::new();
    for (v, payload) in &variants {
        let (_, case) = sp
            .cases
            .iter()
            .find(|(n, _)| n == v)
            .ok_or_else(|| format!("no case for `{en}.{v}`"))?;
        let arm = arm(case, payload.as_deref(), byte, relations, ns)
            .ok_or_else(|| format!("`{en}.{v}` holds what its case does not relate"))?;
        let _ = write!(arms, "\n  | .{v}{arm}");
    }
    let name = format!("Special_{}", host.tag);
    let text = format!(
        "/-- The member `{member}` of the {host} at `p` (its `void *` at byte {byte})\n\
         and the port's `v`: NULL for no value, a `struct bstr` that holds the bytes\n\
         of a `Vec U8`, and for a vector of structs a record whose pointer at its\n\
         first byte and `int` after hold, in order, structs related to the\n\
         vector's, and how many. -/\n\
         def {name} (m : Achates.Mem) (p : Achates.Ptr) (v : {root}.{en}) : Prop :=\n  \
         match v with{arms}\n",
        member = sp.member,
        host = host.named(),
    );
    let relation = Relation {
        name: name.clone(),
        apart: String::new(),
        own: None,
        text,
        maps: BTreeMap::new(),
        size: 0,
    };
    let lists = sp
        .cases
        .iter()
        .filter(|(_, c)| matches!(c, Case::Structs { .. }))
        .map(|(v, _)| (*v).to_owned())
        .collect();
    let pred = Pred {
        name: format!("{ns}.{name}"),
        field: field.clone(),
        en: format!("{root}.{en}"),
        lists,
    };
    Ok((relation, pred))
}

/// The arm of the predicate for one variant, after its name: the binder of
/// its payload and what it says of the member. None where the payload is
/// not what the case relates.
fn arm(
    case: &Case,
    payload: Option<&str>,
    byte: u64,
    relations: &[Relation],
    ns: &str,
) -> Option<String> {
    let at = format!("Equiv.FieldIs m p {byte} Achates.Ptr");
    match (case, payload) {
        (Case::Null, None) => Some(format!(" => {at} .null")),
        (Case::Bstr, Some("alloc.vec.Vec Std.U8")) => {
            Some(format!(" b => ∃ q, {at} q ∧ Equiv.BstrField m q 0 b.val"))
        }
        (
            Case::Structs {
                record,
                list,
                count,
            },
            Some(p),
        ) if p.starts_with("alloc.vec.Vec ") => {
            let rel = format!("Rel_{record}");
            relations
                .iter()
                .any(|r| r.name == rel)
                .then(|| format!(" l => ∃ q, {at} q ∧ {ARRAY} {ns}.{rel} m q {list} {count} l.val"))
        }
        _ => None,
    }
}

/// The variants of the enum `en` in the Aeneas file `text`, each with the
/// type of its one argument, if it has one.
fn variants(text: &str, en: &str) -> Option<Vec<(String, Option<String>)>> {
    let lines = super::structs::block_after(text, &format!("inductive {en} where\n"))?;
    lines
        .iter()
        .map(|l| {
            let (v, t) = l.trim().strip_prefix("| ")?.split_once(" : ")?;
            let payload = t
                .trim()
                .strip_suffix(en)?
                .trim()
                .strip_suffix('→')
                .map(|p| p.trim().to_owned());
            Some((v.to_owned(), payload))
        })
        .collect()
}

/// `st`, the statement of `c` and the port's `rust`, with what it needs of
/// each struct argument whose member `specials` names and whose C side
/// reads that member: the member's predicate, and for each variant the
/// port's own body panics on, that the field is not that variant. Or why
/// it cannot have that.
pub(crate) fn admit(
    st: &mut Statement,
    (c, c_defs): (&Def, &BTreeMap<String, Def>),
    rust: &Def,
    specials: &[SpecialArg],
) -> Result<(), String> {
    let structs: Vec<String> = st
        .passed
        .iter()
        .filter(|(_, how)| *how == Passed::Struct)
        .map(|(n, _)| n.clone())
        .collect();
    for p in structs {
        for sp in specials {
            let takes = st
                .text
                .contains(&format!("(h_{p} : {} m {p} v_{p})", sp.rel));
            if !takes || !reads(c, &p, sp.byte) {
                continue;
            }
            let pred = sp
                .pred
                .as_ref()
                .map_err(|why| format!("`{p}`'s member at byte {}: {why}", sp.byte))?;
            let panics = panics_on(&rust.body, &pred.en);
            let called = pred.lists.iter().find(|v| !panics.contains(v));
            if let Some(v) = called.filter(|_| through(c, c_defs)) {
                return Err(format!(
                    "`{p}`'s member `{}` may hold `{v}`'s structs, and the C side \
                     calls functions through pointers: the relation of that record \
                     relates the structs' members, not the backends their function \
                     pointers run",
                    pred.field
                ));
            }
            take(st, &p, sp.byte, pred, &panics);
        }
    }
    Ok(())
}

/// Adds to `st` the hypotheses of the member at `byte` of its struct
/// argument `p`: the member's predicate `pred`, and for each variant of
/// `panics`, that the port's field is not that variant.
fn take(st: &mut Statement, p: &str, byte: u64, pred: &Pred, panics: &[String]) {
    let field = &pred.field;
    let mut binders = format!(" (h_{p}_special : {} m {p} v_{p}.{field})", pred.name);
    st.preconditions.push(format!(
        "`{p}`'s member `{field}` (byte {byte}) holds what `v_{p}.{field}` stands for: \
         NULL for `Null`, a `struct bstr` of the same bytes for `Bstr`, and for \
         `Concat` a record of streams related to the vector's, and their count"
    ));
    for v in panics {
        let _ = write!(
            binders,
            " (h_{p}_not_{} : ∀ x, v_{p}.{field} ≠ {}.{v} x)",
            v.to_lowercase(),
            pred.en
        );
        st.preconditions.push(format!(
            "`v_{p}.{field}` is not `{v}`: the port panics on it here, and mpv \
             passes such a value only to the backend its `sinfo` names, never to \
             this one (`{CHECK}`)"
        ));
    }
    if !st.relations.contains(&pred.name) {
        st.relations.push(pred.name.clone());
    }
    st.text = st
        .text
        .replacen(BINDERS_END, &format!("{binders}{BINDERS_END}"), 1);
}

/// What a C definition that calls through a function pointer names: the
/// class of the pointer's type, for the functions the selection does not
/// define (`[Ext.«long(*)(struct_stream*)»]`).
const THROUGH: &str = "Ext.«";

/// Whether `c`, or a definition of `defs` it reaches, calls through a
/// function pointer.
fn through(c: &Def, defs: &BTreeMap<String, Def>) -> bool {
    c.text.contains(THROUGH)
        || lean::named_in(defs, &c.name, &c.body)
            .iter()
            .flat_map(|n| lean::reach(defs, n, &[]))
            .filter_map(|n| defs.get(&n))
            .any(|d| d.text.contains(THROUGH))
}

/// The program that checks, on mpv's sources, that each backend sees only
/// what it reads its member as.
const CHECK: &str = "docs/research/special-check/special_check.py";

/// Where the statement's binders end.
const BINDERS_END: &str = " :\n    Equiv.Equal";

/// Whether the C body of `c` reads the member at byte `byte` of its
/// parameter `p`, or of its local copy (`p_v`).
fn reads(c: &Def, p: &str, byte: u64) -> bool {
    [
        format!("Ptr.add {p} 1 {byte}\n"),
        format!("Ptr.add {p}_v 1 {byte}\n"),
    ]
    .iter()
    .any(|at| c.body.contains(at.as_str()))
}

/// The variants of the enum `en` on which the port's body `body` panics
/// (`| backend.SpecialArg.Concat _ => fail panic`).
fn panics_on(body: &str, en: &str) -> Vec<String> {
    let short = en.split_once('.').map_or(en, |(_, rest)| rest);
    body.lines()
        .filter_map(|l| {
            let rest = l
                .trim()
                .strip_prefix("| ")?
                .strip_suffix(" _ => fail panic")?;
            let v = rest
                .strip_prefix(&format!("{en}."))
                .or_else(|| rest.strip_prefix(&format!("{short}.")))?;
            Some(v.to_owned())
        })
        .collect()
}

#[cfg(test)]
#[path = "special_tests.rs"]
mod tests;
