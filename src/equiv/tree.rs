//! Tagged trees: a C struct whose enum member (the tag) says which member
//! of its union holds the value, where some members point to a list of
//! such structs, against a Rust enum with one constructor for each tag
//! (`struct mpv_node` and `MpvNode`). The relation between the two
//! (`Rel_<tag>`) is written from clang's layout of the C records and
//! Aeneas's definition of the enum, and is recursive through the lists,
//! to a depth (`Equiv.Tree.Holds` says it holds to some depth).
//!
//! Each constructor is paired with the enum constant of the same name
//! (once the constants' common prefix is cut, ignoring case and `_`), and
//! with the union member its payload's type fits; when several fit, the
//! one of the same name, or whose struct's tag ends in it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::Result;
use serde::{Deserialize, Serialize};

use super::lean::Def;
use super::structs::{self, Record};
use crate::compdb::Entry;
use crate::ir::TranslationUnit;
use crate::types::RecordKind;

/// The C side of a tagged tree, from clang.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct CTree {
    /// The struct: its tag member and its union member.
    pub(crate) record: Record,
    /// The tag member's name.
    pub(crate) kind: String,
    /// The union member's name.
    pub(crate) union: String,
    /// The members of the union, by name and type as the IR prints it, all
    /// at the union's offset.
    pub(crate) members: Vec<(String, String)>,
    /// The constants of the tag's enum, by name and value.
    pub(crate) constants: Vec<(String, i128)>,
    /// The width and sign of the tag's enum: `U32`.
    pub(crate) kind_ty: String,
    /// The structs the members of the union point to, by tag.
    #[serde(default)]
    pub(crate) pointees: BTreeMap<String, Record>,
}

/// The tagged trees among `records` that `tu` defines, with what their
/// relations need, added to `out` by tag; `e` gives the layouts.
pub(crate) fn add(
    e: &Entry,
    tu: &TranslationUnit,
    records: &BTreeMap<String, Record>,
    out: &mut BTreeMap<String, CTree>,
) -> Result<()> {
    for r in records.values() {
        if r.owner.is_some() || out.contains_key(&r.tag) {
            continue;
        }
        let Some(mut c) = tagged(tu, r) else {
            continue;
        };
        let tags: BTreeSet<String> = c
            .members
            .iter()
            .filter_map(|(_, t)| structs::pointee_tag(t))
            .map(str::to_owned)
            .collect();
        c.pointees = structs::records(e, tu, &tags)?
            .into_iter()
            .map(|p| (p.tag.clone(), p))
            .collect();
        out.insert(r.tag.clone(), c);
    }
    Ok(())
}

/// `r` as a tagged tree, when it has one enum member and one union member
/// and `tu` defines both types.
fn tagged(tu: &TranslationUnit, r: &Record) -> Option<CTree> {
    let only = |prefix: &str| {
        let mut it = r.members.iter().filter(|m| m.ty.starts_with(prefix));
        match (it.next(), it.next()) {
            (Some(m), None) => Some(m),
            _ => None,
        }
    };
    let (kind, union) = (only("enum ")?, only("union ")?);
    let def = tu
        .records
        .values()
        .find(|d| d.kind == RecordKind::Union && format!("union {}", d.name) == union.ty)?;
    let members = def
        .fields
        .as_ref()?
        .iter()
        .map(|f| (f.name.clone(), f.ty.to_string()))
        .collect();
    let en = tu
        .enums
        .values()
        .find(|d| format!("enum {}", d.name) == kind.ty)?;
    let int = en.underlying.as_ref().ok()?;
    let kind_ty = format!("{}{}", if int.signed { "I" } else { "U" }, int.bits);
    Some(CTree {
        record: r.clone(),
        kind: kind.name.clone(),
        union: union.name.clone(),
        members,
        constants: en.constants.clone(),
        kind_ty,
        pointees: BTreeMap::new(),
    })
}

/// What one constructor's payload is in C.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Payload {
    /// No payload.
    Unit,
    /// A `char *` to a C string, against the bytes before its NUL.
    CStr,
    /// An integer held in the union, read as this C model type (`I32`).
    Scalar(String),
    /// A `double` held in the union, against its bits (`U64`).
    Bits(String),
    /// A pointer to the list struct.
    List,
    /// A pointer to a struct of a data pointer and a size, against the
    /// bytes.
    Bytes,
}

/// One constructor of the Rust enum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Variant {
    /// The constructor: `NodeArray`.
    pub(crate) name: String,
    /// The enum constant it is paired with: `MPV_FORMAT_NODE_ARRAY`.
    pub(crate) constant: String,
    /// That constant's value.
    pub(crate) tag: i128,
    pub(crate) payload: Payload,
}

/// The list struct the union points to (`struct mpv_node_list`), against
/// the Rust struct the list constructors hold.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct List {
    /// The C struct's tag.
    pub(crate) tag: String,
    /// The Rust struct, by its full name.
    pub(crate) rust: String,
    /// Where the count is, an `int`.
    pub(crate) count_at: u64,
    /// The Rust field of the elements, and where the pointer to them is.
    pub(crate) values: (String, u64),
    /// The Rust field of the keys (C strings), and where the pointer to
    /// them is, when the list has keys.
    pub(crate) keys: Option<(String, u64)>,
}

/// A tagged tree and the Rust enum it is related to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Tree {
    /// The C struct's tag: `mpv_node`.
    pub(crate) tag: String,
    /// The Rust enum, by its full name.
    pub(crate) rust: String,
    /// The C struct's size: the stride of an array of them.
    pub(crate) size: u64,
    /// The C struct's alignment.
    pub(crate) align: u64,
    /// Where the tag member is, and its C model type.
    pub(crate) kind_at: u64,
    pub(crate) kind_ty: String,
    pub(crate) variants: Vec<Variant>,
    pub(crate) list: Option<List>,
    /// The enum constant no constructor has that names the tree itself
    /// (`MPV_FORMAT_NODE`), and its value.
    pub(crate) whole: Option<(String, i128)>,
    /// The Rust definitions of the enum's constants, by full name.
    pub(crate) consts: Vec<String>,
}

/// `s` lower-cased, without `_`.
fn norm(s: &str) -> String {
    s.chars()
        .filter(|c| *c != '_')
        .flat_map(char::to_lowercase)
        .collect()
}

/// The longest prefix of all `names` that ends in `_`.
fn common_prefix(names: &[&str]) -> String {
    let Some(first) = names.first() else {
        return String::new();
    };
    let mut n = first.len();
    for s in names {
        n = n.min(
            first
                .bytes()
                .zip(s.bytes())
                .take_while(|(a, b)| a == b)
                .count(),
        );
    }
    first
        .get(..n)
        .and_then(|p| p.rfind('_').map(|i| &p[..=i]))
        .unwrap_or("")
        .to_owned()
}

/// The constructors of the Rust enum `ty`, each with the type of its one
/// field, if it has one.
pub(crate) fn constructors(text: &str, ty: &str) -> Option<Vec<(String, Option<String>)>> {
    let head = format!("inductive {ty} where\n");
    let start = text.find(&head)? + head.len();
    let lines = text
        .get(start..)?
        .lines()
        .take_while(|l| l.starts_with('|'));
    let out: Option<Vec<_>> = lines
        .map(|l| {
            let (name, t) = l.strip_prefix("| ")?.split_once(" : ")?;
            let t = t.trim();
            if t == ty {
                return Some((name.to_owned(), None));
            }
            let field = t.strip_suffix(&format!(" → {ty}"))?;
            (!field.contains('→')).then(|| (name.to_owned(), Some(field.to_owned())))
        })
        .collect();
    out.filter(|v| !v.is_empty())
}

/// The record of the struct `ty` points to, when `c` has it.
fn pointee<'a>(c: &'a CTree, ty: &str) -> Option<&'a Record> {
    c.pointees.get(structs::pointee_tag(ty)?)
}

/// Whether `r` is a pointer to bytes and then their count.
fn byte_buffer(r: &Record) -> bool {
    matches!(r.members.as_slice(), [d, n]
        if d.ty.starts_with("ptr<") && d.byte == 0
            && n.ty.ends_with(":u64") && n.byte == 8)
}

/// The payload the union member of type `cty` gives a field of Rust type
/// `rty`, if it fits; `list` is the Rust list struct, by its name in the
/// Aeneas file.
fn fits(c: &CTree, cty: &str, rty: &str, list: Option<&str>) -> Option<Payload> {
    match rty {
        "alloc.vec.Vec Std.U8" if cty == "ptr<char:i8>" => Some(Payload::CStr),
        "alloc.vec.Vec Std.U8" => pointee(c, cty)
            .filter(|r| byte_buffer(r))
            .map(|_| Payload::Bytes),
        "Std.U64" if cty == "double:f64" => Some(Payload::Bits("U64".to_owned())),
        _ if Some(rty) == list => {
            let tag = structs::pointee_tag(cty)?;
            let short = rty.rsplit('.').next().unwrap_or(rty);
            (norm(tag) == norm(short)).then_some(Payload::List)
        }
        _ => {
            let lean = rty.strip_prefix("Std.")?;
            let (_, bits) = cty.rsplit_once(':')?;
            let c_lean = format!("{}{}", bits.get(..1)?.to_uppercase(), bits.get(1..)?);
            (c_lean == lean && !cty.starts_with("_Bool")).then(|| Payload::Scalar(lean.to_owned()))
        }
    }
}

/// The payload of the constructor `name` whose field has Rust type `rty`:
/// the union member that fits, or of those that fit, the one of the same
/// name or whose struct's tag ends in it.
fn payload(c: &CTree, name: &str, rty: &str, list: Option<&str>) -> Result<Payload, String> {
    let fit: Vec<(&str, &str, Payload)> = c
        .members
        .iter()
        .filter_map(|(m, t)| Some((m.as_str(), t.as_str(), fits(c, t, rty, list)?)))
        .collect();
    let n = norm(name);
    let named = |(m, t, _): &&(&str, &str, Payload)| {
        norm(m) == n || structs::pointee_tag(t).is_some_and(|g| norm(g).ends_with(&n))
    };
    match fit.as_slice() {
        [(_, _, p)] => Ok(p.clone()),
        [] => Err(format!(
            "no member of the union of `struct {}` holds `{name}`'s `{rty}`",
            c.record.tag
        )),
        _ => fit
            .iter()
            .find(named)
            .map(|(_, _, p)| p.clone())
            .ok_or_else(|| format!("several members of the union hold `{name}`'s `{rty}`")),
    }
}

/// The list struct `rust` (by its name in the Aeneas file `text`, under
/// `root`) against the C struct the union points to there.
fn list(c: &CTree, rust: &str, text: &str, root: &str, elem: &str) -> Result<List, String> {
    let rec = c
        .members
        .iter()
        .find_map(|(_, t)| {
            let r = pointee(c, t)?;
            let short = rust.rsplit('.').next().unwrap_or(rust);
            (norm(&r.tag) == norm(short)).then_some(r)
        })
        .ok_or_else(|| format!("no layout of the C struct of `{rust}`"))?;
    let fields = structs::fields(text, rust).ok_or_else(|| format!("no fields of `{rust}`"))?;
    let at = |field: &str, ty: &str| {
        rec.members
            .iter()
            .find(|m| m.name == field && m.ty == ty && m.bits.is_none())
            .map(|m| m.byte)
    };
    let mut values = None;
    let mut keys = None;
    for (f, t) in &fields {
        if *t == format!("alloc.vec.Vec {elem}") {
            values = at(f, &format!("ptr<struct {}>", c.record.tag)).map(|b| (f.clone(), b));
        } else if t == "alloc.vec.Vec (alloc.vec.Vec Std.U8)" {
            keys = at(f, "ptr<ptr<char:i8>>").map(|b| (f.clone(), b));
        }
    }
    let values =
        values.ok_or_else(|| format!("no array of `struct {}` in `{rust}`", c.record.tag))?;
    let named: BTreeSet<&str> = fields.iter().map(|(f, _)| f.as_str()).collect();
    let count = rec
        .members
        .iter()
        .filter(|m| !named.contains(m.name.as_str()) && m.ty == "int:i32")
        .map(|m| m.byte)
        .collect::<Vec<_>>();
    let [count_at] = count.as_slice() else {
        return Err(format!("no one `int` count in `struct {}`", rec.tag));
    };
    let has_keys = fields.len() == 2 && keys.is_some();
    if fields.len() != 1 && !has_keys {
        return Err(format!("`{rust}` has fields the relation does not know"));
    }
    Ok(List {
        tag: rec.tag.clone(),
        rust: format!("{root}.{rust}"),
        count_at: *count_at,
        values,
        keys,
    })
}

/// The tree `c` against the Rust enum `rust` (by its name in the Aeneas
/// file `text`, whose namespace is `root` and whose definitions are
/// `defs`), or why the two are not one.
pub(crate) fn derive(
    c: &CTree,
    rust: &str,
    text: &str,
    root: &str,
    defs: &BTreeMap<String, Def>,
) -> Result<Tree, String> {
    let ctors = constructors(text, rust).ok_or_else(|| format!("`{rust}` is not an enum"))?;
    let names: Vec<&str> = c.constants.iter().map(|(n, _)| n.as_str()).collect();
    let prefix = common_prefix(&names);
    let short = |n: &str| norm(n.strip_prefix(prefix.as_str()).unwrap_or(n));
    let list_ty = ctors.iter().find_map(|(_, t)| {
        let t = t.as_deref()?;
        structs::fields(text, t)
            .is_some_and(|f| {
                f.iter()
                    .any(|(_, ft)| *ft == format!("alloc.vec.Vec {rust}"))
            })
            .then_some(t)
    });
    let mut variants = Vec::new();
    for (name, field) in &ctors {
        let (constant, tag) = c
            .constants
            .iter()
            .find(|(k, _)| short(k) == norm(name))
            .ok_or_else(|| format!("no constant of the tag's enum for `{name}`"))?;
        let payload = match field {
            None => Payload::Unit,
            Some(t) => payload(c, name, t, list_ty)?,
        };
        variants.push(Variant {
            name: name.clone(),
            constant: constant.clone(),
            tag: *tag,
            payload,
        });
    }
    let list = list_ty.map(|t| list(c, t, text, root, rust)).transpose()?;
    let used: BTreeSet<&str> = variants.iter().map(|v| v.constant.as_str()).collect();
    let whole = c
        .constants
        .iter()
        .find(|(k, _)| {
            let k_short = short(k);
            !used.contains(k.as_str())
                && !k_short.is_empty()
                && norm(&c.record.tag).ends_with(&k_short)
        })
        .cloned();
    let module = rust.rsplit_once('.').map_or("", |(m, _)| m);
    let consts = c
        .constants
        .iter()
        .map(|(k, _)| format!("{root}.{module}.{k}"))
        .filter(|k| defs.contains_key(k))
        .collect();
    let at = |name: &str| {
        c.record
            .members
            .iter()
            .find(|m| m.name == name)
            .map(|m| m.byte)
    };
    if at(&c.union) != Some(0) {
        return Err(format!(
            "the union of `struct {}` is not at its start",
            c.record.tag
        ));
    }
    Ok(Tree {
        tag: c.record.tag.clone(),
        rust: format!("{root}.{rust}"),
        size: c.record.size,
        align: c.record.align,
        kind_at: at(&c.kind).unwrap_or_default(),
        kind_ty: c.kind_ty.clone(),
        variants,
        list,
        whole,
        consts,
    })
}

impl Tree {
    /// The relation's name, without the namespace.
    pub(crate) fn rel(&self) -> String {
        format!("Rel_{}", self.tag)
    }

    /// The predicate of the constructors the comparison template follows.
    pub(crate) fn cmp(&self) -> String {
        format!("Cmp_{}", self.tag)
    }

    /// The tag function's name.
    pub(crate) fn tag_fn(&self) -> String {
        format!("Tag_{}", self.tag)
    }

    /// Whether the comparison template follows a constructor: not a
    /// `double`, which the C model compares with Lean's `Float`, which no
    /// proof can evaluate; not bytes behind a pointer, which `node.c`
    /// reads through the address of the union, not the pointer it holds.
    pub(crate) const fn compared(v: &Variant) -> bool {
        !matches!(v.payload, Payload::Bits(_) | Payload::Bytes)
    }

    /// The C type of the union member of a payload, for the documentation.
    fn fact(&self, v: &Variant) -> String {
        let at = "m p 0";
        match &v.payload {
            Payload::Unit => "True".to_owned(),
            Payload::CStr => format!("CStrField {at} x.val"),
            Payload::Scalar(t) | Payload::Bits(t) => format!("FieldIs {at} {t} ⟨x.bv⟩"),
            Payload::List => self.list.as_ref().map_or_else(String::new, |l| {
                format!(
                    "∃ q, FieldIs {at} Ptr q ∧ Rel_{} ({} P d) m q x",
                    l.tag,
                    self.rel()
                )
            }),
            Payload::Bytes => format!("∃ q, FieldIs {at} Ptr q ∧ BstrField m q 0 x.val"),
        }
    }

    /// The Lean definitions of the relation: the tag of each constructor,
    /// the list struct's relation, the tree's, which constructors the
    /// comparison template follows, and the facts the proofs use of them.
    pub(crate) fn text(&self) -> String {
        let (t, rel, tag) = (&self.rust, self.rel(), self.tag_fn());
        let mut s = format!(
            "/-- The value of the tag of `struct {}` for each constructor of `{t}`. -/\n\
             def {tag} : {t} → Int\n",
            self.tag
        );
        for v in &self.variants {
            let arg = if v.payload == Payload::Unit { "" } else { " _" };
            let _ = writeln!(s, "  | .{}{arg} => {}", v.name, v.tag);
        }
        if let Some(l) = &self.list {
            s.push_str(&self.list_text(l));
        }
        let _ = write!(
            s,
            "\n/-- `struct {}` against `{t}`, to depth `d`: each node one `P` admits,\n\
             its tag, and the member of its union the constructor says. -/\n\
             def {rel} (P : {t} → Prop) : Nat → Mem → Ptr → {t} → Prop\n  \
             | 0, _, _, _ => False\n  \
             | d + 1, m, p, v => P v ∧ FieldIs m p {} {} ({}.ofInt {} ({tag} v)) ∧\n    \
             match v with\n",
            self.tag,
            self.kind_at,
            self.kind_ty,
            if self.kind_ty.starts_with('U') {
                "UInt"
            } else {
                "SInt"
            },
            self.kind_ty.get(1..).unwrap_or("32"),
        );
        for v in &self.variants {
            let arg = if v.payload == Payload::Unit { "" } else { " x" };
            let _ = writeln!(s, "    | .{}{arg} => {}", v.name, self.fact(v));
        }
        let _ = write!(
            s,
            "\n/-- The constructors the comparison template follows. -/\n\
             def {} : {t} → Prop\n",
            self.cmp()
        );
        for v in self.variants.iter().filter(|v| !Self::compared(v)) {
            let arg = if v.payload == Payload::Unit { "" } else { " _" };
            let _ = writeln!(s, "  | .{}{arg} => False", v.name);
        }
        s.push_str("  | _ => True\n");
        s.push_str(&self.facts_text());
        s.push_str(&self.kept_text());
        s
    }

    /// The relation holds in a memory that keeps every block of the one it
    /// held in (`Equiv.Tree.kept_*` for each fact): one case for each
    /// constructor, by its payload, and the elements of a list by
    /// induction over the depth.
    fn kept_text(&self) -> String {
        let (t, rel) = (&self.rust, self.rel());
        let unfold = self
            .list
            .as_ref()
            .map_or_else(String::new, |l| format!(", Rel_{}", l.tag));
        let keys = self.list.as_ref().is_some_and(|l| l.keys.is_some());
        let (pattern, built) = if keys {
            (
                "⟨h1, h2, q, h3, h4, h5, ⟨q1, h6, h7⟩, ⟨q2, h8, h9⟩⟩",
                "⟨h1, kept_fieldIs hk h2, q, kept_fieldIs hk h3, kept_fieldIs hk h4, h5,\n        \
                 ⟨q1, kept_fieldIs hk h6, kept_arrayAt hk (fun e x hx => ih e x hx) h7⟩,\n        \
                 ⟨q2, kept_fieldIs hk h8, kept_arrayAt hk (fun e x hx => kept_cStrField hk hx) h9⟩⟩",
            )
        } else {
            (
                "⟨h1, h2, q, h3, h4, h5, ⟨q1, h6, h7⟩⟩",
                "⟨h1, kept_fieldIs hk h2, q, kept_fieldIs hk h3, kept_fieldIs hk h4, h5,\n        \
                 ⟨q1, kept_fieldIs hk h6, kept_arrayAt hk (fun e x hx => ih e x hx) h7⟩⟩",
            )
        };
        let mut s = format!(
            "\n/-- The relation holds in a memory that keeps every block of the one it held in. -/\n\
             theorem {rel}.kept (P : {t} → Prop) {{m m' : Mem}} (hk : CStr.Kept m.blocks m'.blocks) :\n    \
             ∀ d p v, {rel} P d m p v → {rel} P d m' p v := by\n  \
             intro d\n  \
             induction d with\n  \
             | zero => intro p v h; simp [{rel}] at h\n  \
             | succ d ih =>\n    \
             intro p v h\n    \
             cases v with\n"
        );
        for v in &self.variants {
            let arg = if v.payload == Payload::Unit { "" } else { " x" };
            let payload = match v.payload {
                Payload::Unit => Some("h.2.2"),
                Payload::CStr => Some("kept_cStrField hk h.2.2"),
                Payload::Scalar(_) | Payload::Bits(_) => Some("kept_fieldIs hk h.2.2"),
                Payload::List | Payload::Bytes => None,
            };
            let case = match (payload, &v.payload) {
                (Some(p), _) => format!(
                    "simp only [{rel}] at h ⊢\n      \
                     exact ⟨h.1, kept_fieldIs hk h.2.1, {p}⟩"
                ),
                (None, Payload::List) => format!(
                    "simp only [{rel}{unfold}] at h ⊢\n      \
                     obtain {pattern} := h\n      \
                     exact {built}"
                ),
                (None, _) => format!(
                    "simp only [{rel}] at h ⊢\n      \
                     obtain ⟨h1, h2, q, h3, h4⟩ := h\n      \
                     exact ⟨h1, kept_fieldIs hk h2, q, kept_fieldIs hk h3, kept_bstrField hk h4⟩"
                ),
            };
            let _ = writeln!(s, "    | {}{arg} =>\n      {case}", v.name);
        }
        s
    }

    /// The list struct's relation, each element by `elem`.
    fn list_text(&self, l: &List) -> String {
        let (vals, vat) = &l.values;
        let len = format!("x.{vals}.val.length");
        let mut s = format!(
            "\n/-- `struct {}` against `{}`: the count, the elements by `elem`, and\n\
             the keys, each array a null pointer when it is empty. -/\n\
             def Rel_{} (elem : Mem → Ptr → {} → Prop) (m : Mem) (p : Ptr)\n    \
             (x : {}) : Prop :=\n  \
             FieldIs m p {} I32 (SInt.ofInt 32 {len}) ∧ {len} < 2 ^ 31 ∧\n  \
             (∃ q, FieldIs m p {vat} Ptr q ∧ ArrayAt elem m q {} {len} x.{vals}.val)",
            l.tag, l.rust, l.tag, self.rust, l.rust, l.count_at, self.size,
        );
        if let Some((keys, kat)) = &l.keys {
            let _ = write!(
                s,
                " ∧\n  (∃ q, FieldIs m p {kat} Ptr q ∧ ArrayAt (fun m e \
                 (k : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) =>\n    \
                 CStrField m e 0 k.val) m q 8 {len} x.{keys}.val)"
            );
        }
        s.push('\n');
        s
    }

    /// The facts of the relation the proofs use: it holds at any greater
    /// depth, and each tag is a small positive number.
    fn facts_text(&self) -> String {
        let (t, rel, tag) = (&self.rust, self.rel(), self.tag_fn());
        let pattern = if self.list.as_ref().is_some_and(|l| l.keys.is_some()) {
            "⟨h1, h2, q, h3, h4, h5, ⟨q1, h6, h7⟩, h8⟩"
        } else {
            "⟨h1, h2, q, h3, h4, h5, ⟨q1, h6, h7⟩⟩"
        };
        let built = pattern.replace("h7", "ArrayAt.mono h7 (fun e x hx => ih m e x hx)");
        let lists = if self.list.is_some() {
            format!(" <;>\n      (obtain {pattern} := h\n       exact {built})")
        } else {
            String::new()
        };
        let unfold = self
            .list
            .as_ref()
            .map_or_else(String::new, |l| format!(", Rel_{}", l.tag));
        format!(
            "\n/-- The relation at a depth holds at the next. -/\n\
             theorem {rel}.succ (P : {t} → Prop) :\n    \
             ∀ d m p v, {rel} P d m p v → {rel} P (d + 1) m p v := by\n  \
             intro d\n  \
             induction d with\n  \
             | zero => intro m p v h; simp [{rel}] at h\n  \
             | succ d ih =>\n    \
             intro m p v h\n    \
             cases v <;> simp only [{rel}{unfold}] at h ⊢ <;>\n      \
             (try exact h){lists}\n\n\
             /-- The relation at a depth holds at any greater one. -/\n\
             theorem {rel}.mono (P : {t} → Prop) {{d d' : Nat}} (hd : d ≤ d') {{m : Mem}}\n    \
             {{p : Ptr}} {{v : {t}}} (h : {rel} P d m p v) : {rel} P d' m p v := by\n  \
             induction hd with\n  \
             | refl => exact h\n  \
             | step _ ih => exact {rel}.succ P _ m p _ ih\n\n\
             /-- Each tag is a small positive number. -/\n\
             theorem {tag}.bound (v : {t}) : 0 ≤ {tag} v ∧ {tag} v < 2 ^ 31 := by\n  \
             cases v <;> simp [{tag}]\n"
        )
    }
}

/// The module of the relations of `trees`, in the namespace `ns`, after
/// `imports`.
pub(crate) fn module(imports: &[String], ns: &str, trees: &[Tree]) -> String {
    let mut s = String::new();
    for i in imports {
        let _ = writeln!(s, "import {i}");
    }
    let _ = write!(
        s,
        "\n/-! Generated by `achates equiv`; do not edit. -/\n\n\
         set_option linter.unusedVariables false\n\n\
         namespace {ns}\nopen Achates Equiv Equiv.Tree\n\n"
    );
    for t in trees {
        s.push_str(&t.text());
        s.push('\n');
        if let Some(own) = super::tree_own::text(t) {
            s.push_str(&own);
            s.push('\n');
        }
    }
    let _ = writeln!(s, "end {ns}");
    s
}

#[cfg(test)]
#[path = "tree_tests.rs"]
mod tests;
