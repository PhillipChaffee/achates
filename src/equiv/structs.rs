//! The relation between a C record in memory and a Rust struct, for the
//! theorems of functions that take a pointer to a record where the port
//! takes the struct: one Lean predicate for each such pair (`Rel_<tag>`),
//! written from clang's layout of the record and Aeneas's definition of
//! the struct.
//!
//! The predicate is a conjunction of one fact for each member it relates:
//! reading the member where clang put it, as the C side reads it, gives
//! the C value of the Rust field of the same name. A member it cannot
//! relate is left out, and named in the predicate's documentation.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::Result;
use serde::{Deserialize, Serialize};

use super::lean::Def;
use super::ring;
use super::world::Handle;
use crate::compdb::Entry;
use crate::emit::layout::{self, FieldAt, Layouts};
use crate::emit::order::for_each_expr;
use crate::ir::{CastKind, Expr, ExprKind, Function, RecordDef, TranslationUnit, VarRef};
use crate::types::{QualType, RecordKind, TagName, Type};

/// A C struct, as clang lays it out.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Record {
    /// The tag: `stream` for `struct stream`.
    pub(crate) tag: String,
    pub(crate) size: u64,
    pub(crate) align: u64,
    pub(crate) members: Vec<Member>,
    /// For a record each file defines for itself (`struct priv`), that
    /// file's stem (`stream_bstr`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) owner: Option<String>,
}

impl Record {
    /// The name its relation goes by: the tag, and for a record a file
    /// defines for itself, then that file's stem (`priv_stream_bstr`).
    pub(crate) fn key(&self) -> String {
        self.owner
            .as_ref()
            .map_or_else(|| self.tag.clone(), |o| format!("{}_{o}", self.tag))
    }

    /// The record in words: `struct stream`, or `struct priv` of
    /// `stream_bstr.c`.
    pub(crate) fn named(&self) -> String {
        self.owner.as_ref().map_or_else(
            || format!("`struct {}`", self.tag),
            |o| format!("`struct {}` of `{o}.c`", self.tag),
        )
    }
}

/// The tag of the record each backend's file defines for itself, which
/// `struct stream`'s `void *priv` points to while that backend runs it.
pub(crate) const BACKEND_TAG: &str = "priv";

/// One member of a record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Member {
    pub(crate) name: String,
    /// Its type as the IR prints it (`long:i64`, `ptr<char:i8>`).
    pub(crate) ty: String,
    /// Its first byte, from the start of the record.
    pub(crate) byte: u64,
    /// For a bit-field: where it starts in that byte, in bits, and its
    /// width.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) bits: Option<(u64, u64)>,
}

/// The tag of the struct a C type points to (`ptr<struct stream>`).
pub(crate) fn pointee_tag(ir: &str) -> Option<&str> {
    let inner = ir.strip_prefix("ptr<")?.strip_suffix('>')?;
    let inner = inner.strip_prefix("const ").unwrap_or(inner);
    inner
        .strip_prefix("struct ")
        .filter(|t| !t.contains(['<', ' ']))
}

/// The type of the pointer to a struct that `f` converts its `i`th
/// parameter to, where that is a `const void *` it uses in no other way:
/// what the function reads there. `bsearch` calls `lang_compare(const void
/// *key, const void *lang)`, which reads a `struct bstr` and a `struct
/// lang`.
pub(crate) fn read_as(f: &Function, i: usize) -> Option<String> {
    fn names(e: &Expr, i: usize) -> bool {
        match &e.kind {
            ExprKind::Cast {
                kind: CastKind::LValueToRValue,
                operand,
                ..
            } => names(operand, i),
            ExprKind::Var(VarRef::Param { index, .. }) => *index == i,
            _ => false,
        }
    }
    f.params
        .get(i)
        .filter(|p| p.ty.to_string() == "ptr<const void>")?;
    let (mut uses, mut read) = (0, Vec::new());
    for_each_expr(&f.body, &mut |e| match &e.kind {
        ExprKind::Var(VarRef::Param { index, .. }) if *index == i => uses += 1,
        ExprKind::Cast {
            kind: CastKind::BitCast,
            operand,
            ..
        } if names(operand, i) => read.push(e.ty.to_string()),
        _ => {}
    });
    let ty = read.first().filter(|t| pointee_tag(t).is_some())?;
    (read.len() == uses && read.iter().all(|t| t == ty)).then(|| ty.clone())
}

/// The structs of `tu` named in `tags`, as clang lays them out when it
/// compiles `entry`.
pub(crate) fn records(
    entry: &Entry,
    tu: &TranslationUnit,
    tags: &BTreeSet<String>,
) -> Result<Vec<Record>> {
    let wanted: Vec<&RecordDef> = tu
        .records
        .values()
        .filter(|d| {
            d.kind == RecordKind::Struct
                && d.fields.is_some()
                && matches!(&d.name, TagName::Tag(t) if tags.contains(t))
        })
        .collect();
    if wanted.is_empty() {
        return Ok(Vec::new());
    }
    let lay = layout::probe(entry, &crate::compdb::clang_args(entry)?, tu)?;
    Ok(wanted.into_iter().filter_map(|d| record(&lay, d)).collect())
}

/// Whether `tu` defines a struct of tag `tag`, with its members.
pub(crate) fn defines(tu: &TranslationUnit, tag: &str) -> bool {
    tu.records.values().any(|d| {
        d.kind == RecordKind::Struct
            && d.fields.is_some()
            && matches!(&d.name, TagName::Tag(t) if t == tag)
    })
}

/// One struct, when clang gave the place of each of its members.
fn record(lay: &Layouts, def: &RecordDef) -> Option<Record> {
    let TagName::Tag(tag) = &def.name else {
        return None;
    };
    let ty = QualType::plain(Type::Record {
        kind: def.kind,
        name: def.name.clone(),
    });
    let (size, align) = lay.size_align(&ty).ok()?;
    let members = def
        .fields
        .as_ref()?
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let (byte, bits) = match lay.field_at(def, i).ok()? {
                FieldAt::Bytes(b) => (b, None),
                FieldAt::Bits { byte, shift, width } => (byte, Some((shift, width))),
            };
            Some(Member {
                name: f.name.clone(),
                ty: f.ty.to_string(),
                byte,
                bits,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Record {
        tag: tag.clone(),
        size,
        align,
        members,
        owner: None,
    })
}

/// What a relation needs of the Rust side.
pub(crate) struct Port<'a> {
    /// The Aeneas file.
    pub(crate) text: &'a str,
    /// Its namespace (`rmpv_stream`), which its names are relative to.
    pub(crate) root: &'a str,
    pub(crate) defs: &'a BTreeMap<String, Def>,
    /// The C function, by its Lean name, that the naming rule pairs with
    /// each Rust function, by the Rust function's full name.
    pub(crate) c_of: &'a BTreeMap<String, String>,
    /// The names the emitted C gives the functions whose address it takes
    /// (`Ptr.fn "<name>"`).
    pub(crate) addressed: &'a BTreeSet<String>,
}

/// The name the emitted C gives the address of the C function `lean`:
/// its module and name for a `static` function, its bare name otherwise;
/// none when the C side never takes its address.
fn fn_pointer<'a>(lean: &'a str, addressed: &BTreeSet<String>) -> Option<&'a str> {
    let in_module = lean.split_once('.').map(|(_, rest)| rest)?;
    let bare = lean.rsplit('.').next()?;
    [in_module, bare]
        .into_iter()
        .find(|k| addressed.contains(*k))
}

/// The relation of one record and one Rust struct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Relation {
    /// Its name, inside the selection's namespace.
    pub(crate) name: String,
    /// The name of the predicate that says a region shares no byte with
    /// the struct and the regions its members point to, as the relation
    /// relates them (`Apart_<tag>`).
    pub(crate) apart: String,
    /// The name of the predicate that says the regions its members point
    /// to share no byte with the struct itself (`Own_<tag>`); none when
    /// no member points to memory.
    pub(crate) own: Option<String>,
    /// The text of both definitions.
    pub(crate) text: String,
    /// The maps of function pointers it uses, by name, with their text.
    pub(crate) maps: BTreeMap<String, String>,
    /// The record's size in bytes.
    pub(crate) size: u64,
}

/// The arguments of a constructor or function type, split at its arrows
/// outside parentheses: `A → (B → C) → D` gives `A`, `B → C`, `D`.
fn arrows(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut cur = String::new();
    for c in s.chars() {
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            '→' if depth == 0 => {
                out.push(bare(cur.trim()).to_owned());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(c);
    }
    out.push(bare(cur.trim()).to_owned());
    out
}

/// `t` without the parentheses around the whole of it, if it has them.
fn bare(t: &str) -> &str {
    let Some(inner) = t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return t;
    };
    let mut depth = 0usize;
    for c in inner.chars() {
        match c {
            '(' => depth += 1,
            ')' if depth == 0 => return t,
            ')' => depth -= 1,
            _ => {}
        }
    }
    inner
}

/// The text after `head` up to the first line that is not indented, with
/// its lines joined.
pub(crate) fn block_after<'a>(text: &'a str, head: &str) -> Option<Vec<&'a str>> {
    let start = text.find(head)? + head.len();
    Some(
        text.get(start..)?
            .lines()
            .take_while(|l| l.starts_with(' ') || l.starts_with('|'))
            .collect(),
    )
}

/// The fields of the Rust struct `ty` (named as the Aeneas file names
/// it), by name and type, in order: from its `structure`, or from its
/// `inductive` of one constructor `mk` and the projections Aeneas defines
/// for it.
pub(crate) fn fields(text: &str, ty: &str) -> Option<Vec<(String, String)>> {
    if let Some(lines) = block_after(text, &format!("structure {ty} where\n")) {
        return lines
            .iter()
            .map(|l| {
                let (n, t) = l.trim().split_once(" : ")?;
                Some((n.trim_matches(['«', '»']).to_owned(), t.trim().to_owned()))
            })
            .collect();
    }
    let lines = block_after(text, &format!("inductive {ty} where\n"))?;
    let ctor = lines.join(" ");
    let ctor = ctor.trim().strip_prefix("| mk :")?;
    let mut types = arrows(ctor);
    if types.pop().as_deref() != Some(ty) {
        return None;
    }
    let mut names = vec![None; types.len()];
    let head = format!("def {ty}.");
    for (i, _) in text.match_indices(&head) {
        if let Some((name, k)) = text.get(i + head.len()..).and_then(|r| projection(r, ty))
            && let Some(slot) = names.get_mut(k)
        {
            *slot = Some(name.to_owned());
        }
    }
    names
        .into_iter()
        .zip(types)
        .map(|(n, t)| Some((n?, t)))
        .collect()
}

/// The name of the projection whose definition `rest` follows `def <ty>.`
/// with, and the position of the field it returns: Aeneas writes
/// `def <ty>.f (x : <ty>) := match x with | <ty>.mk _ x1 _ => x1`.
fn projection<'a>(rest: &'a str, ty: &str) -> Option<(&'a str, usize)> {
    let (name, rest) = rest.split_once(' ')?;
    let pattern = rest
        .strip_prefix(&format!("(x : {ty}) :="))?
        .split_once(&format!("| {ty}.mk "))?
        .1
        .split_once("=> x1")?
        .0;
    Some((name, pattern.split_whitespace().position(|p| p == "x1")?))
}

/// The variants of `ty` when it is an enum whose variants have no fields.
fn variants(text: &str, ty: &str) -> Option<Vec<String>> {
    let lines = block_after(text, &format!("inductive {ty} where\n"))?;
    lines
        .iter()
        .map(|l| {
            let (v, t) = l.strip_prefix("| ")?.split_once(" : ")?;
            (t.trim() == ty).then(|| v.to_owned())
        })
        .collect()
}

/// The Rust function the port calls for the variant `v` of `ty`: the one
/// every arm `| ty.v => f ...` (or `| ty.v => let x ← f ...`) calls, when
/// every such arm that calls a function of the port calls the same one.
/// A function that matches on `ty` itself is no such function: it
/// dispatches again (Aeneas writes a `_` arm out once for each variant,
/// so a caller's arm for `v` can call the dispatcher).
fn dispatched(port: &Port<'_>, ty: &str, v: &str) -> Option<String> {
    let arm = format!("| {ty}.{v} =>");
    let matches = format!("| {ty}.");
    let called: BTreeSet<String> = port
        .defs
        .values()
        .flat_map(|d| {
            d.body.match_indices(&arm).filter_map(|(i, _)| {
                let mut words = d.body.get(i + arm.len()..)?.split_whitespace();
                let first = words.next()?;
                if first == "let" {
                    words.find(|w| *w == "←")?;
                    words.next()
                } else {
                    Some(first)
                }
            })
        })
        .map(|callee| format!("{}.{callee}", port.root))
        .filter(|f| {
            port.defs
                .get(f)
                .is_some_and(|d| !d.axiom && !d.body.contains(&matches))
        })
        .collect();
    let mut it = called.into_iter();
    match (it.next(), it.next()) {
        (Some(f), None) => Some(f),
        _ => None,
    }
}

/// The definition that maps each variant of the function enum `ty` to the
/// C function pointer that stands for it, and its name; or why there is
/// none.
fn fn_map(port: &Port<'_>, ty: &str) -> Result<(String, String), String> {
    let vs = variants(port.text, ty).ok_or_else(|| format!("`{ty}` is not an enum of names"))?;
    let name = format!("fn_{}", ty.replace('.', "_"));
    let mut arms = String::new();
    for v in &vs {
        let target = if v == "Null" {
            ".null".to_owned()
        } else {
            let c = dispatched(port, ty, v)
                .and_then(|f| port.c_of.get(&f))
                .ok_or_else(|| format!("no C function for `{ty}.{v}`"))?;
            let key = fn_pointer(c, port.addressed)
                .ok_or_else(|| format!("the C side never takes the address of `{c}`"))?;
            format!(".fn \"{key}\"")
        };
        let _ = write!(arms, "\n  | .{v} => {target}");
    }
    let text = format!(
        "/-- The C function pointer that stands for each `{ty}`: null for\n\
         `Null`, and for each other variant the C function paired with the Rust\n\
         function the port calls for it. -/\n\
         def {name} : {}.{ty} → Achates.Ptr{arms}\n",
        port.root
    );
    Ok((name, text))
}

/// The Lean name of the integer type the IR prints as `ty` (`long:i64`
/// gives `I64`); not `_Bool`, which the C side reads as a `Bool`.
fn int_type(ty: &str) -> Option<String> {
    let (kind, bits) = ty.rsplit_once(':')?;
    if kind == "_Bool" {
        return None;
    }
    let (sign, width) = bits.split_at_checked(1)?;
    let lean = match sign {
        "i" => "I",
        "u" => "U",
        _ => return None,
    };
    matches!(width, "8" | "16" | "32" | "64").then(|| format!("{lean}{width}"))
}

/// `ty` without its outer qualifiers.
fn unqualified(ty: &str) -> &str {
    let mut t = ty;
    for q in ["const ", "volatile "] {
        t = t.strip_prefix(q).unwrap_or(t);
    }
    t
}

/// A pointer to `char` (a C string) or to `unsigned char` (bytes).
fn char_ptr(ty: &str) -> Option<bool> {
    let inner = ty.strip_prefix("ptr<")?.strip_suffix('>')?;
    match unqualified(inner) {
        "char:i8" => Some(true),
        "unsigned char:u8" => Some(false),
        _ => None,
    }
}

/// What the relation says of one member.
struct Fact {
    text: String,
    /// The map of function pointers it uses, by name, with its text.
    map: Option<(String, String)>,
    /// For a pointer to memory: the member's byte and the length of the
    /// region it points to, as Lean text.
    region: Option<(u64, String)>,
}

impl Fact {
    fn plain(text: String) -> Self {
        Self {
            text,
            map: None,
            region: None,
        }
    }
}

/// The fact for one member, at the field `field` of type `rty`; or why
/// the member is left out.
fn fact(member: &Member, field: &str, rty: &str, port: &Port<'_>) -> Result<Fact, String> {
    let (ty, o, v) = (unqualified(&member.ty), member.byte, format!("v.{field}"));
    let mismatch = || format!("`{}` ↔ `{rty}`", member.ty);
    if let Some((shift, width)) = member.bits {
        return match (ty, rty) {
            ("_Bool:u8", "Bool") => Ok(Fact::plain(format!(
                "Equiv.BitsAre m p {o} {shift} {width} {v}.toNat"
            ))),
            _ => Err(format!("bit-field {}", mismatch())),
        };
    }
    if let Some(lean) = int_type(ty).filter(|l| rty == format!("Std.{l}")) {
        return Ok(Fact::plain(format!(
            "Equiv.FieldIs m p {o} Achates.{lean} ⟨{v}.bv⟩"
        )));
    }
    let (text, len) = match (ty, char_ptr(ty), rty) {
        ("_Bool:u8", _, "Bool") => {
            return Ok(Fact::plain(format!("Equiv.FieldIs m p {o} Bool {v}")));
        }
        (_, Some(true), "alloc.vec.Vec Std.U8") => (
            format!("Equiv.CStrField m p {o} {v}.val"),
            format!("({v}.val.length + 1)"),
        ),
        (_, Some(true), "Option (alloc.vec.Vec Std.U8)") => (
            format!("Equiv.OptCStrField m p {o} ({v}.map (·.val))"),
            format!("(Equiv.optLen ({v}.map (·.val)))"),
        ),
        (_, Some(false), "alloc.vec.Vec Std.U8") => (
            format!("Equiv.BytesField m p {o} {v}.val"),
            format!("{v}.val.length"),
        ),
        ("struct bstr", _, "alloc.vec.Vec Std.U8") => (
            format!("Equiv.BstrField m p {o} {v}.val"),
            format!("{v}.val.length"),
        ),
        (t, _, e) if t.starts_with("ptr<fn(") => {
            let (name, map) = fn_map(port, e)?;
            return Ok(Fact {
                text: format!("Equiv.FieldIs m p {o} Achates.Ptr ({name} {v})"),
                map: Some((name, map)),
                region: None,
            });
        }
        _ => return Err(mismatch()),
    };
    Ok(Fact {
        text,
        map: None,
        region: Some((o, len)),
    })
}

/// The relation of `record` and the Rust struct `ty`, or why there is
/// none: a struct without fields Aeneas's way relates nothing.
pub(crate) fn relation(record: &Record, ty: &str, port: &Port<'_>) -> Result<Relation, String> {
    let fields =
        fields(port.text, ty).ok_or_else(|| format!("no fields of `{ty}` in the Aeneas output"))?;
    let mut facts = Vec::new();
    let mut regions = Vec::new();
    let mut left = Vec::new();
    let mut maps = BTreeMap::new();
    for m in &record.members {
        let field = fields
            .iter()
            .find(|(n, _)| *n == m.name || *n == format!("{}_", m.name));
        let got = field
            .ok_or_else(|| "no Rust field of that name".to_owned())
            .and_then(|(f, rty)| {
                ring::of(&record.key(), &m.name).map_or_else(
                    || fact(m, f, rty, port),
                    |r| {
                        let (text, region) = ring::fact(r, m, f, rty, &fields)?;
                        Ok(Fact {
                            text,
                            map: None,
                            region: Some(region),
                        })
                    },
                )
            });
        match got {
            Ok(f) => {
                facts.push(f.text);
                maps.extend(f.map);
                regions.extend(f.region);
            }
            Err(why) => left.push(format!("`{}` ({why})", m.name)),
        }
    }
    if facts.is_empty() && !left.is_empty() {
        // A theorem would then hold for any C struct and any Rust value:
        // false whenever the function reads the struct.
        return Err(format!("no member relates: {}", left.join(", ")));
    }
    let name = format!("Rel_{}", record.key());
    let apart = format!("Apart_{}", record.key());
    let own = (!regions.is_empty()).then(|| format!("Own_{}", record.key()));
    let aparts: Vec<String> = std::iter::once(format!("Equiv.ApartAt p {} q k", record.size))
        .chain(
            regions
                .iter()
                .map(|(o, len)| format!("Equiv.FieldApart m p {o} {len} q k")),
        )
        .collect();
    let left = if left.is_empty() {
        "It leaves out no member.".to_owned()
    } else {
        format!(
            "It leaves out {}: the theorems hold whatever the C side keeps there.",
            left.join(", ")
        )
    };
    let body = if facts.is_empty() {
        "True".to_owned()
    } else {
        facts.join(" ∧\n  ")
    };
    let text = format!(
        "/-- {} at `p` in `m` and the Rust `{ty}` `v`: each member below,\n\
         read where clang puts it ({} bytes, aligned to {}), holds the C value of\n\
         the Rust field of the same name. {left} -/\n\
         def {name} (m : Achates.Mem) (p : Achates.Ptr) (v : {root}.{ty}) : Prop :=\n  {body}\n\n\
         /-- The `k` bytes at `q` share no byte with the {} at `p`, nor\n\
         with any region a member of it points to as `{name}` relates them: what\n\
         Rust's borrow rules give a `&mut` next to the struct. -/\n\
         def {apart} (m : Achates.Mem) (p : Achates.Ptr) (v : {root}.{ty}) (q : Achates.Ptr)\n    \
         (k : Nat) : Prop :=\n  {}\n{}",
        record.named(),
        record.size,
        record.align,
        record.named(),
        aparts.join(" ∧\n  "),
        own_text(
            record,
            &format!("{}.{ty}", port.root),
            &name,
            own.as_deref(),
            &regions
        ),
        root = port.root
    );
    Ok(Relation {
        name,
        apart,
        own,
        text,
        maps,
        size: record.size,
    })
}

/// The definition of `own`, when the record has members that point to
/// memory: each region they point to (at its byte, of its length) shares
/// no byte with the record's own bytes. Empty otherwise.
fn own_text(
    record: &Record,
    ty: &str,
    rel: &str,
    own: Option<&str>,
    regions: &[(u64, String)],
) -> String {
    let Some(own) = own else {
        return String::new();
    };
    let size = record.size;
    let facts: Vec<String> = regions
        .iter()
        .map(|(o, len)| format!("Equiv.FieldApart m p {o} {len} p {size}"))
        .chain(ring::aparts(record, regions))
        .collect();
    format!(
        "\n/-- No region a member of the {} at `p` points to, as `{rel}`\n\
         relates them, shares a byte with the struct itself: Rust keeps a\n\
         member's bytes in an allocation of their own. -/\n\
         def {own} (m : Achates.Mem) (p : Achates.Ptr) (v : {ty}) : Prop :=\n  {}\n",
        record.named(),
        facts.join(" ∧\n  ")
    )
}

/// A backend of a host struct: a file whose own record the host's
/// `void *` member points to while that file's functions run the host.
pub(crate) struct Backend {
    /// The predicate, `Backend_<stem>`.
    pub(crate) name: String,
    /// The host's Rust field that holds the variant (`priv_`).
    pub(crate) field: String,
    /// The variant, as the port's text names it under its root
    /// (`backend.Priv.Bstr`).
    pub(crate) variant: String,
    /// The predicate's text.
    pub(crate) text: String,
}

/// The Rust struct the port keeps a file's own record as: the record's
/// tag in camel case, in the module of the file's stem (`stream_bstr.Priv`
/// for `stream_bstr.c`'s `struct priv`).
pub(crate) fn payload(own: &Record) -> Option<String> {
    let stem = own.owner.as_deref()?;
    let camel: String = own
        .tag
        .split('_')
        .map(|w| {
            let mut c = w.chars();
            c.next()
                .map(|f| f.to_uppercase().chain(c).collect::<String>())
                .unwrap_or_default()
        })
        .collect();
    Some(format!("{stem}.{camel}"))
}

/// The enum of the port and its variant whose one argument is `payload`,
/// from a constructor line `| V : <payload> → E`.
fn holder<'a>(text: &'a str, payload: &str) -> Option<(&'a str, &'a str)> {
    text.lines().find_map(|l| {
        let (v, t) = l.strip_prefix("| ")?.split_once(" : ")?;
        let e = t.trim().strip_prefix(payload)?.strip_prefix(" → ")?;
        Some((e.trim(), v))
    })
}

/// The predicate that the host struct `host` (the Rust `host_ty`) runs on
/// the backend of `own`'s file: the host's `void *` member of `own`'s tag
/// points to a record related by `rel` to the argument of the variant the
/// port keeps in the host's field of that enum. Or why there is none.
pub(crate) fn backend(
    own: &Record,
    rel: &Relation,
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
) -> Result<Backend, String> {
    let (Some(stem), Some(payload)) = (own.owner.as_deref(), payload(own)) else {
        return Err(format!("{} is not a record of one file", own.named()));
    };
    let (en, var, o, field) = slot(host, &own.tag, host_ty, &payload, port)?;
    let name = format!("Backend_{stem}");
    let text = format!(
        "/-- The {host} at `p` runs on `{stem}.c`'s backend: its member `{tag}`\n\
         points to a {own_named} that `{rel}` relates to `w`, and the port keeps\n\
         `w` as `{en}.{var} w` in `{field}`. -/\n\
         def {name} (m : Achates.Mem) (p : Achates.Ptr) (v : {root}.{host_ty}) : Prop :=\n  \
         ∃ q w, v.{field} = {root}.{en}.{var} w ∧ Equiv.FieldIs m p {o} Achates.Ptr q ∧ {rel} m q w\n",
        host = host.named(),
        tag = own.tag,
        own_named = own.named(),
        rel = rel.name,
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

/// Where the host struct `host` (the Rust `host_ty`) keeps a backend's
/// state, whose Rust type is `payload`: the enum and its variant that hold
/// `payload`, the byte of the host's `void *` member `member`, and the
/// host's Rust field of that enum. Or why there is none.
pub(crate) fn slot<'a>(
    host: &Record,
    member: &str,
    host_ty: &str,
    payload: &str,
    port: &Port<'a>,
) -> Result<(&'a str, &'a str, u64, String), String> {
    let (en, var) =
        holder(port.text, payload).ok_or_else(|| format!("no variant holds `{payload}`"))?;
    let byte = host
        .members
        .iter()
        .find(|m| m.name == member && unqualified(&m.ty) == "ptr<void>")
        .ok_or_else(|| format!("{} has no `void *{member}`", host.named()))?
        .byte;
    let fields = fields(port.text, host_ty)
        .ok_or_else(|| format!("no fields of `{host_ty}` in the Aeneas output"))?;
    let (field, _) = fields
        .iter()
        .find(|(_, t)| t == en)
        .ok_or_else(|| format!("no field of `{host_ty}` holds `{en}`"))?;
    Ok((en, var, byte, field.clone()))
}

/// The predicate that the host struct `host` (the Rust `host_ty`) runs on
/// the backend `h`, whose state is an object of the outside world: the
/// host's `void *` member points to it, not NULL, and the world's `names`
/// relate that pointer to the `id` of the handle the port keeps in the
/// variant that holds one. Or why there is none.
pub(crate) fn handle_backend(
    h: &Handle,
    host: &Record,
    host_ty: &str,
    port: &Port<'_>,
) -> Result<Backend, String> {
    let (en, var, o, field) = slot(host, h.member, host_ty, h.ty, port)?;
    let name = format!("Backend_{}", h.stem);
    let text = format!(
        "/-- The {host} at `p` runs on `{stem}.c`'s backend: its member `{tag}`\n\
         points to an object of the outside world, not NULL, which `names`\n\
         relates to the handle `k` the port keeps as `{en}.{var} k` in `{field}`. -/\n\
         def {name} (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (m : Achates.Mem)\n    \
         (p : Achates.Ptr) (v : {root}.{host_ty}) : Prop :=\n  \
         ∃ q k, v.{field} = {root}.{en}.{var} k ∧ Equiv.FieldIs m p {o} Achates.Ptr q ∧\n    \
         q ≠ Achates.Ptr.null ∧ names q k.id\n",
        host = host.named(),
        stem = h.stem,
        tag = h.member,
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

/// The module of the relations: their maps of function pointers once
/// each, then the relations, in the namespace `ns`.
pub(crate) fn module<'a>(
    imports: &[String],
    ns: &str,
    relations: impl Iterator<Item = &'a Relation> + Clone,
) -> String {
    let mut out = String::new();
    for i in imports {
        let _ = writeln!(out, "import {i}");
    }
    let _ = write!(
        out,
        "\n/-! Generated by `achates equiv`; do not edit. The relation between\n\
         each C struct a theorem takes by pointer and its Rust struct. -/\n\n\
         namespace {ns}\n"
    );
    let maps: BTreeMap<&String, &String> = relations.clone().flat_map(|r| &r.maps).collect();
    for text in maps.values() {
        let _ = write!(out, "\n{text}");
    }
    for r in relations {
        let _ = write!(out, "\n{}", r.text);
    }
    let _ = write!(out, "\nend {ns}\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const PORT: &str = "namespace k\n\n\
        inductive m.HookFn where\n| Null : m.HookFn\n| Add : m.HookFn\n\n\
        inductive m.OddFn where\n| Null : m.OddFn\n| Lost : m.OddFn\n\n\
        inductive m.Rec where\n| mk :\n  Std.I64 →\n  Bool →\n  Bool →\n  alloc.vec.Vec Std.U8 →\n  \
        Option (alloc.vec.Vec Std.U8) →\n  alloc.vec.Vec Std.U8 →\n  m.HookFn →\n  m.OddFn →\n  \
        Std.U32 →\n  Bool →\n  Std.U8 →\n  m.Rec\n\n\
        def m.Rec.total (x : m.Rec) :=\n  match x with | m.Rec.mk x1 _ _ _ _ _ _ _ _ _ _ => x1\n\n\
        def m.Rec.on (x : m.Rec) :=\n  match x with | m.Rec.mk _ x1 _ _ _ _ _ _ _ _ _ => x1\n\n\
        def m.Rec.wide (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ x1 _ _ _ _ _ _ _ _ => x1\n\n\
        def m.Rec.name (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ x1 _ _ _ _ _ _ _ => x1\n\n\
        def m.Rec.label (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ x1 _ _ _ _ _ _ => x1\n\n\
        def m.Rec.data (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ x1 _ _ _ _ _ => x1\n\n\
        def m.Rec.hook (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ x1 _ _ _ _ => x1\n\n\
        def m.Rec.odd (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ x1 _ _ _ => x1\n\n\
        def m.Rec.priv_ (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ x1 _ _ => x1\n\n\
        def m.Rec.flag (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ _ x1 _ => x1\n\n\
        def m.Rec.small (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ _ _ x1 => x1\n\n\
        def m.Rec.helper (y : m.Rec) : Result Std.I32 := do\n  ok 0#i32\n\n\
        structure m.Pair where\n  «fst» : Std.I32\n  snd : Std.I32\n\n\
        def m.call (r : m.Rec) (x : Std.I32) : Result Std.I32 := do\n  match r.hook with\n  \
        | m.HookFn.Null => fail panic\n  | m.HookFn.Add =>\n    m.add x\n\n\
        def m.call_odd (r : m.Rec) : Result Std.I32 := do\n  match r.odd with\n  \
        | m.OddFn.Null => fail panic\n  | m.OddFn.Lost =>\n    ok 1#i32\n\n\
        def m.add (x : Std.I32) : Result Std.I32 := do\n  x + 1#i32\n\nend k\n";

    #[test]
    fn a_const_void_pointer_is_what_the_function_reads_through_it() {
        let src = "struct key { int n; };\nstruct row { int a, b; };\n\
            int cmp(const void *k, const void *r) {\n  const struct row *row = r;\n  \
            return ((const struct key *)k)->n - row->a;\n}\n\
            int two(const void *p) {\n  \
            return ((const struct key *)p)->n + ((const struct row *)p)->b;\n}\n\
            const void *back(const void *p) { return ((const struct key *)p)->n ? p : 0; }\n\
            int byte(const void *p) { return *(const char *)p; }\n\
            int out(void *p) { return ((struct key *)p)->n; }\n";
        let (_dir, entries) = crate::tests::fixture(&[("main.c", src)]);
        let picked = crate::compdb::select(&entries, "main.c").expect("the file");
        let first = picked.first().expect("one entry");
        let tu = crate::frontend::load(first, true).expect("parsed").tu;
        let read = |name: &str, i: usize| {
            let f = tu.functions.iter().find(|f| f.name == name);
            read_as(f.expect("the function"), i)
        };
        assert_eq!(read("cmp", 0).as_deref(), Some("ptr<const struct key>"));
        assert_eq!(read("cmp", 1).as_deref(), Some("ptr<const struct row>"));
        // Read as two structs, handed on as it came, read as no struct, and
        // through a pointer it may write through.
        for name in ["two", "back", "byte", "out"] {
            assert_eq!(read(name, 0), None, "{name}");
        }
    }

    fn member(name: &str, ty: &str, byte: u64, bits: Option<(u64, u64)>) -> Member {
        Member {
            name: name.to_owned(),
            ty: ty.to_owned(),
            byte,
            bits,
        }
    }

    fn record() -> Record {
        Record {
            owner: None,
            tag: "rec".to_owned(),
            size: 64,
            align: 8,
            members: vec![
                member("total", "long:i64", 0, None),
                member("on", "_Bool:u8", 8, Some((0, 1))),
                member("wide", "int:i32", 8, Some((1, 3))),
                member("name", "ptr<char:i8>", 16, None),
                member("label", "const ptr<const char:i8>", 24, None),
                member("data", "ptr<unsigned char:u8>", 32, None),
                member("hook", "ptr<fn(int:i32) -> int:i32>", 40, None),
                member("odd", "ptr<fn() -> int:i32>", 48, None),
                member("priv", "ptr<void>", 56, None),
                member("flag", "_Bool:u8", 60, None),
                member("small", "unsigned char:u8", 61, None),
                member("gone", "int:i32", 62, None),
            ],
        }
    }

    fn with_port<T>(f: impl FnOnce(&Port<'_>) -> T) -> T {
        let defs: BTreeMap<String, Def> = crate::equiv::lean::parse(PORT)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let c_of = BTreeMap::from([("k.m.add".to_owned(), "C.M_c.add".to_owned())]);
        let addressed = BTreeSet::from(["M_c.add".to_owned()]);
        f(&Port {
            text: PORT,
            root: "k",
            defs: &defs,
            c_of: &c_of,
            addressed: &addressed,
        })
    }

    #[test]
    fn the_pointee_of_a_struct_pointer() {
        assert_eq!(pointee_tag("ptr<struct stream>"), Some("stream"));
        assert_eq!(pointee_tag("ptr<const struct bstr>"), Some("bstr"));
        assert_eq!(pointee_tag("ptr<char:i8>"), None);
        assert_eq!(pointee_tag("struct bstr"), None);
    }

    #[test]
    fn the_fields_of_an_inductive_and_of_a_structure() {
        let f = fields(PORT, "m.Rec").unwrap();
        assert_eq!(f.len(), 11);
        assert_eq!(f[0], ("total".to_owned(), "Std.I64".to_owned()));
        assert_eq!(
            f[4],
            (
                "label".to_owned(),
                "Option (alloc.vec.Vec Std.U8)".to_owned()
            )
        );
        assert_eq!(f[8].0, "priv_");
        let p = fields(PORT, "m.Pair").unwrap();
        assert_eq!(p[0], ("fst".to_owned(), "Std.I32".to_owned()));
        assert_eq!(fields(PORT, "m.None"), None);
        assert_eq!(arrows("A → (B → C) → D"), ["A", "B → C", "D"]);
        assert_eq!(arrows("(A) (B) → C"), ["(A) (B)", "C"]);
    }

    #[test]
    fn each_member_relates_by_its_c_type_and_its_field() {
        let r = with_port(|p| relation(&record(), "m.Rec", p)).unwrap();
        assert_eq!(r.name, "Rel_rec");
        assert_eq!(r.size, 64);
        for fact in [
            "Equiv.FieldIs m p 0 Achates.I64 ⟨v.total.bv⟩ ∧",
            "Equiv.BitsAre m p 8 0 1 v.on.toNat ∧",
            "Equiv.CStrField m p 16 v.name.val ∧",
            "Equiv.OptCStrField m p 24 (v.label.map (·.val)) ∧",
            "Equiv.BytesField m p 32 v.data.val ∧",
            "Equiv.FieldIs m p 40 Achates.Ptr (fn_m_HookFn v.hook) ∧",
            "Equiv.FieldIs m p 60 Bool v.flag ∧",
            "Equiv.FieldIs m p 61 Achates.U8 ⟨v.small.bv⟩\n",
            "def Rel_rec (m : Achates.Mem) (p : Achates.Ptr) (v : k.m.Rec) : Prop :=",
        ] {
            assert!(r.text.contains(fact), "missing `{fact}` in:\n{}", r.text);
        }
        for left in [
            "`wide` (bit-field `int:i32` ↔ `Bool`)",
            "`odd` (no C function for `m.OddFn.Lost`)",
            "`priv` (`ptr<void>` ↔ `Std.U32`)",
            "`gone` (no Rust field of that name)",
        ] {
            assert!(r.text.contains(left), "missing `{left}` in:\n{}", r.text);
        }
        // What the members point to lies outside the record's 64 bytes.
        assert_eq!(r.own.as_deref(), Some("Own_rec"));
        for own in [
            "def Own_rec (m : Achates.Mem) (p : Achates.Ptr) (v : k.m.Rec) : Prop :=",
            "Equiv.FieldApart m p 16 (v.name.val.length + 1) p 64 ∧",
            "Equiv.FieldApart m p 24 (Equiv.optLen (v.label.map (·.val))) p 64 ∧",
            "Equiv.FieldApart m p 32 v.data.val.length p 64\n",
            "Equiv.FieldApart m p 32 v.data.val.length q k\n",
        ] {
            assert!(r.text.contains(own), "missing `{own}` in:\n{}", r.text);
        }
        let map = &r.maps["fn_m_HookFn"];
        assert!(map.contains("def fn_m_HookFn : k.m.HookFn → Achates.Ptr"));
        assert!(map.contains("| .Null => .null\n  | .Add => .fn \"M_c.add\""));
    }

    #[test]
    fn a_function_pointer_by_the_name_the_emitted_c_gives_it() {
        let addressed = BTreeSet::from(["S.S_c.fill".to_owned(), "read".to_owned()]);
        assert_eq!(fn_pointer("S.S.S_c.fill", &addressed), Some("S.S_c.fill"));
        assert_eq!(fn_pointer("S.S.S_c.read", &addressed), Some("read"));
        assert_eq!(fn_pointer("S.S.S_c.seek", &addressed), None);
    }

    #[test]
    fn a_record_with_nothing_to_relate_and_a_struct_without_fields() {
        let empty = Record {
            members: vec![member("gone", "int:i32", 0, None)],
            ..record()
        };
        let e = with_port(|p| relation(&empty, "m.Rec", p)).unwrap_err();
        assert_eq!(e, "no member relates: `gone` (no Rust field of that name)");
        let none = Record {
            members: vec![],
            ..record()
        };
        let r = with_port(|p| relation(&none, "m.Rec", p)).unwrap();
        assert!(r.text.contains("It leaves out no member."));
        assert!(r.text.contains(":=\n  True\n"), "{}", r.text);
        assert_eq!(r.own, None);
        assert!(!r.text.contains("Own_"), "{}", r.text);
        let e = with_port(|p| relation(&record(), "m.Missing", p)).unwrap_err();
        assert_eq!(e, "no fields of `m.Missing` in the Aeneas output");
        let e = with_port(|p| fn_map(p, "m.Rec")).unwrap_err();
        assert_eq!(e, "`m.Rec` is not an enum of names");
    }

    #[test]
    fn a_backend_by_the_variant_that_holds_its_record() {
        let text = "namespace k\n\n\
            structure bk.Priv where\n  data : alloc.vec.Vec Std.U8\n\n\
            structure w.Hd where\n  id : Std.U64\n\n\
            inductive m.Priv where\n| Null : m.Priv\n| Bk : bk.Priv → m.Priv\n| Hd : w.Hd → m.Priv\n\n\
            structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\nend k\n";
        let (defs, c_of, addressed) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
        let port = Port {
            text,
            root: "k",
            defs: &defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        let own = Record {
            tag: "priv".to_owned(),
            size: 16,
            align: 8,
            members: vec![member("data", "struct bstr", 0, None)],
            owner: Some("bk".to_owned()),
        };
        let host = Record {
            tag: "host".to_owned(),
            size: 16,
            align: 8,
            members: vec![
                member("pos", "long:i64", 0, None),
                member("priv", "ptr<void>", 8, None),
            ],
            owner: None,
        };
        assert_eq!(payload(&own).as_deref(), Some("bk.Priv"));
        let rel = relation(&own, "bk.Priv", &port).unwrap();
        assert_eq!(rel.name, "Rel_priv_bk");
        assert!(
            rel.text.contains("Equiv.BstrField m p 0 v.data.val\n"),
            "{}",
            rel.text
        );
        assert!(
            rel.text.contains("`struct priv` of `bk.c` at `p`"),
            "{}",
            rel.text
        );
        let b = backend(&own, &rel, &host, "m.Host", &port).unwrap();
        assert_eq!((b.name.as_str(), b.field.as_str()), ("Backend_bk", "priv_"));
        assert!(b.text.contains(
            "∃ q w, v.priv_ = k.m.Priv.Bk w ∧ Equiv.FieldIs m p 8 Achates.Ptr q ∧ Rel_priv_bk m q w"
        ));
        let bare = Record {
            members: vec![member("pos", "long:i64", 0, None)],
            ..host.clone()
        };
        let e = backend(&own, &rel, &bare, "m.Host", &port).err().unwrap();
        assert_eq!(e, "`struct host` has no `void *priv`");
        // A backend whose state is an object of the world: a handle.
        let hd = Handle {
            stem: "hd",
            member: "priv",
            ty: "w.Hd",
        };
        let b = handle_backend(&hd, &host, "m.Host", &port).unwrap();
        assert_eq!((b.name.as_str(), b.field.as_str()), ("Backend_hd", "priv_"));
        assert!(
            b.text.contains(
                "∃ q k, v.priv_ = k.m.Priv.Hd k ∧ Equiv.FieldIs m p 8 Achates.Ptr q ∧\n    \
                 q ≠ Achates.Ptr.null ∧ names q k.id\n"
            ),
            "{}",
            b.text
        );
        let e = handle_backend(&hd, &bare, "m.Host", &port).err().unwrap();
        assert_eq!(e, "`struct host` has no `void *priv`");
        let gone = Handle { ty: "w.Gone", ..hd };
        let e = handle_backend(&gone, &host, "m.Host", &port).err().unwrap();
        assert_eq!(e, "no variant holds `w.Gone`");
        let lost = Record {
            owner: Some("gone".to_owned()),
            ..own
        };
        let e = backend(&lost, &rel, &host, "m.Host", &port).err().unwrap();
        assert_eq!(e, "no variant holds `gone.Priv`");
    }

    #[test]
    fn a_dispatcher_is_no_function_of_its_variant() {
        // `call_get` matches on the enum and calls each variant's function,
        // one through a bind; `get` calls the dispatcher in each arm that
        // Aeneas writes out for its `_`.
        let text = "namespace k\n\n\
            inductive m.GetFn where\n| Null : m.GetFn\n| A : m.GetFn\n| B : m.GetFn\n\n\
            def m.call_get (s : m.S) : Result Std.I32 := do\n  match s.get with\n  \
            | m.GetFn.Null => fail panic\n  | m.GetFn.A =>\n    let (i, s1) ←\n      \
            a.get s\n    ok i\n  | m.GetFn.B =>\n    b.get s\n\n\
            def m.get (s : m.S) : Result Std.I32 := do\n  match s.get with\n  \
            | m.GetFn.Null => ok 0#i32\n  | m.GetFn.A =>\n    m.call_get s\n  \
            | m.GetFn.B =>\n    m.call_get s\n\n\
            def a.get (s : m.S) : Result Std.I32 := do\n  ok 1#i32\n\n\
            def b.get (s : m.S) : Result Std.I32 := do\n  ok 2#i32\n\nend k\n";
        let defs: BTreeMap<String, Def> = crate::equiv::lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect();
        let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
        let port = Port {
            text,
            root: "k",
            defs: &defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        assert_eq!(
            dispatched(&port, "m.GetFn", "A").as_deref(),
            Some("k.a.get")
        );
        assert_eq!(
            dispatched(&port, "m.GetFn", "B").as_deref(),
            Some("k.b.get")
        );
        assert_eq!(dispatched(&port, "m.GetFn", "Null"), None);
    }

    #[test]
    fn the_module_holds_each_map_once() {
        let r = with_port(|p| relation(&record(), "m.Rec", p)).unwrap();
        let text = module(
            &["Equiv.Struct".to_owned()],
            "Equiv.KGen",
            [&r, &r].into_iter(),
        );
        assert!(text.starts_with("import Equiv.Struct\n"));
        assert!(text.contains("namespace Equiv.KGen\n"));
        assert!(text.ends_with("end Equiv.KGen\n"));
        assert_eq!(text.matches("def fn_m_HookFn").count(), 1);
        assert_eq!(text.matches("def Rel_rec").count(), 2);
    }

    #[test]
    fn integer_types_by_their_ir_names() {
        assert_eq!(int_type("long:i64").as_deref(), Some("I64"));
        assert_eq!(int_type("unsigned int:u32").as_deref(), Some("U32"));
        assert_eq!(int_type("_Bool:u8"), None);
        assert_eq!(int_type("double:f64"), None);
        assert_eq!(int_type("__int128:i128"), None);
        assert_eq!(int_type("ptr<char:i8>>"), None);
        assert_eq!(char_ptr("ptr<int:i32>"), None);
    }
}
