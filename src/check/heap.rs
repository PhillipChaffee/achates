//! Graphs of records as test inputs: a playlist and its entries, a log and
//! its root.
//!
//! A [`Heap`] is a table of the records a function's parameters reach, each
//! a list of members with a [`Role`]. The Lean driver
//! (`lean/AchatesCheck/Heap.lean`) and the C harness both read and print
//! objects by walking this one table, so neither needs code for a record of
//! its own. A record is a zeroed talloc object that owns what it points to.
//! Pointers to records are printed by the record's number, and after the
//! call every record of the input is printed with its members, or as freed.
//!
//! A member no function of the selection names is left zero and not
//! printed: nothing in the selection can read or write it by itself.

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::emit::Analysis;
use crate::emit::layout::{FieldAt, Layouts};
use crate::emit::order::for_each_expr;
use crate::ir::{ExprKind, Field, RecordDef, TranslationUnit};
use crate::types::{FloatKind, IntKind, IntType, QualType, RecordKind, TagName, Type};

/// The elements of an array a member points to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Elem {
    /// Pointers to this record of the heap.
    Obj(usize),
    Str,
    /// Records of this kind, one after the other.
    Value(usize),
    Byte,
}

/// What the check does with a member.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    Bool,
    Int(IntType),
    /// The length of a list, which reading the list stores.
    Count(IntType),
    Float(FloatKind),
    Bits {
        shift: u64,
        width: u64,
    },
    /// A fixed array of characters.
    Bytes(u64),
    Bstr,
    Str,
    /// An array of strings that a null pointer ends.
    Words,
    /// A pointer to one record of the heap.
    Obj(usize),
    List {
        elem: Elem,
        /// Offset and width of the integer that holds the length.
        count: u64,
        bits: u32,
        /// For a list that shares the count of the one before it.
        beside: bool,
        /// Offsets of the index of the first element in use and of how many
        /// are, for a ring buffer.
        ring: Option<(u64, u64)>,
    },
    /// A `pthread_mutex_t`, unlocked before the call.
    Lock,
    /// A pointer the check has no value for: null before the call.
    Null,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Member {
    /// Its path in the record, for the generator's choice of values.
    pub(crate) name: String,
    offset: u64,
    pub(crate) role: Role,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Record {
    name: TagName,
    size: u64,
    pub(crate) members: Vec<Member>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Heap {
    pub(crate) records: Vec<Record>,
}

/// The members the functions of the selection name.
pub(crate) type Named = HashSet<(TagName, String)>;

fn record_of(t: &Type) -> Option<&TagName> {
    match t {
        Type::Record { name, .. } => Some(name),
        Type::Pointer(p) => match &p.ty {
            Type::Record { name, .. } => Some(name),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn named(a: &Analysis) -> Named {
    let mut out = Named::new();
    for r in &a.rows {
        let Some((f, _, _)) = a.function(&r.key) else {
            continue;
        };
        for_each_expr(&f.body, &mut |e| {
            if let ExprKind::Member { base, field, .. } = &e.kind
                && let Some(n) = record_of(&base.ty.ty)
            {
                out.insert((n.clone(), field.clone()));
            }
        });
    }
    out
}

/// Records of the C library and of mpv whose objects only their own library
/// can make.
const FOREIGN: &[&str] = &["_IO_FILE", "stream"];

/// Arrays of records or pointers up to this length are taken apart into
/// their elements.
const ELEMENTS: u64 = 16;

/// The role of a member that is looked at in one piece and points to no
/// record.
fn role_of(cx: &Reading<'_>, t: &QualType) -> Option<Role> {
    match &t.ty {
        Type::Bool { .. } => Some(Role::Bool),
        Type::Float { kind, .. } => Some(Role::Float(*kind)),
        Type::Atomic(t) if matches!(t.ty, Type::Bool { .. }) => Some(Role::Bool),
        Type::Array {
            elem,
            len: Some(len),
        } if is_char(elem) => Some(Role::Bytes(*len)),
        Type::Pointer(p) => Some(if is_char(p) { Role::Str } else { Role::Null }),
        Type::Record { name, .. } if is_lock(name) => Some(Role::Lock),
        Type::Record { .. } => Some(Role::Bstr),
        t => cx.int(t).map(Role::Int),
    }
}

const fn is_char(t: &QualType) -> bool {
    matches!(
        &t.ty,
        Type::Int(IntType {
            kind: IntKind::Char,
            ..
        })
    )
}

fn is_lock(name: &TagName) -> bool {
    matches!(name, TagName::Tag(n) | TagName::Typedef(n) if n == "pthread_mutex_t")
}

/// `sizeof (pthread_mutex_t)` on x86-64 Linux.
const LOCK_SIZE: u64 = 40;

/// The names the length of the list `list` may have.
fn count_names(list: &str) -> [String; 5] {
    [
        format!("num_{list}"),
        format!("nb_{list}"),
        format!("{list}_size"),
        format!("{list}_len"),
        if list == "buffer" { "len" } else { "" }.to_owned(),
    ]
}

/// A record being read, with what describes it.
struct Reading<'a> {
    a: &'a Analysis,
    named: &'a Named,
    unit: usize,
    tu: &'a TranslationUnit,
    lay: &'a Layouts,
}

/// Where a member is, in the record that is read.
struct Place {
    at: FieldAt,
    name: String,
}

impl Reading<'_> {
    fn int(&self, t: &Type) -> Option<IntType> {
        match t {
            Type::Int(i) if i.bits <= 64 => Some(*i),
            Type::Enum(n) => self
                .lay
                .enums
                .get(n)
                .copied()
                .or_else(|| self.tu.enums.get(n).and_then(|e| e.underlying.clone().ok())),
            Type::Atomic(t) => self.int(&t.ty),
            _ => None,
        }
    }

    /// The offset in `def` of the integer member `name`, and its type.
    fn int_member(&self, def: &RecordDef, name: &str) -> Option<(u64, IntType)> {
        let fields = def.fields.as_ref()?;
        let i = fields
            .iter()
            .position(|f| f.name == name && !name.is_empty())?;
        let ty = self.int(&fields.get(i)?.ty.ty)?;
        match self.lay.field_at(def, i).ok()? {
            FieldAt::Bytes(off) => Some((off, ty)),
            FieldAt::Bits { .. } => None,
        }
    }

    /// The ring buffer that the list `list` of `def` is: the offsets of its
    /// capacity (with its type), its first element in use, and their number.
    fn ring(&self, def: &RecordDef, list: &str) -> Option<(u64, IntType, (u64, u64))> {
        let (cap, ty) = self.int_member(def, "capacity")?;
        let (first, _) = self.int_member(def, "entry0")?;
        let (used, _) = self.int_member(def, &format!("num_{list}"))?;
        Some((cap, ty, (first, used)))
    }
}

/// Whether the member `name` of `def` holds the length of a list of it.
fn counts(cx: &Reading<'_>, def: &RecordDef, name: &str) -> bool {
    let list = |f: &Field| matches!(f.ty.ty, Type::Pointer(_));
    def.fields.iter().flatten().filter(|f| list(f)).any(|f| {
        if cx.ring(def, &f.name).is_some() {
            name == "capacity"
        } else {
            count_names(&f.name)
                .iter()
                .find(|n| cx.int_member(def, n).is_some())
                .is_some_and(|n| n == name)
        }
    })
}

impl Heap {
    /// The number of the record `name` as the unit `unit` or else another
    /// of the selection defines it, added with what it reaches when it is
    /// new; `None` when none does.
    pub(crate) fn add(
        &mut self,
        a: &Analysis,
        named: &Named,
        unit: usize,
        kind: RecordKind,
        name: &TagName,
    ) -> Option<usize> {
        if is_lock(name) {
            return Some(self.lock(name));
        }
        if kind != RecordKind::Struct
            || matches!(name, TagName::Tag(n) if FOREIGN.contains(&n.as_str()))
        {
            return None;
        }
        let (unit, tu, lay, def) = a.record(unit, &(kind, name.clone()))?;
        let size = lay.records.get(&(kind, name.clone()))?.size?;
        if let Some(i) = self
            .records
            .iter()
            .position(|r| r.name == *name && r.size == size)
        {
            return Some(i);
        }
        let i = self.records.len();
        self.records.push(Record {
            name: name.clone(),
            size,
            members: Vec::new(),
        });
        let cx = Reading {
            a,
            named,
            unit,
            tu,
            lay,
        };
        let mut members = Vec::new();
        self.members(&cx, def, 0, "", &mut members);
        if let Some(r) = self.records.get_mut(i) {
            r.members = members;
        }
        Some(i)
    }

    /// A mutex by itself: only whether it is locked can be seen.
    fn lock(&mut self, name: &TagName) -> usize {
        let lock = Record {
            name: name.clone(),
            size: LOCK_SIZE,
            members: vec![Member {
                name: "lock".into(),
                offset: 0,
                role: Role::Lock,
            }],
        };
        if let Some(i) = self.records.iter().position(|r| *r == lock) {
            return i;
        }
        self.records.push(lock);
        self.records.len() - 1
    }

    fn members(
        &mut self,
        cx: &Reading<'_>,
        def: &RecordDef,
        base: u64,
        prefix: &str,
        out: &mut Vec<Member>,
    ) {
        for (i, f) in def.fields.iter().flatten().enumerate() {
            let counts = counts(cx, def, &f.name);
            let seen = f.name.is_empty() || cx.named.contains(&(def.name.clone(), f.name.clone()));
            let Ok(at) = cx.lay.field_at(def, i) else {
                continue;
            };
            if !seen && !counts {
                continue;
            }
            let at = match at {
                FieldAt::Bytes(off) => FieldAt::Bytes(base + off),
                FieldAt::Bits { byte, shift, width } => FieldAt::Bits {
                    byte: base + byte,
                    shift,
                    width,
                },
            };
            let place = Place {
                at,
                name: if f.name.is_empty() {
                    prefix.to_owned()
                } else {
                    format!("{prefix}{}", f.name)
                },
            };
            match (&f.ty.ty, counts.then(|| cx.int(&f.ty.ty)).flatten(), at) {
                (_, Some(ty), FieldAt::Bytes(offset)) => out.push(Member {
                    name: place.name,
                    offset,
                    role: Role::Count(ty),
                }),
                (Type::Pointer(p), _, FieldAt::Bytes(offset)) => {
                    let role = self.pointer(cx, def, base, f, p, out.last());
                    out.push(Member {
                        name: place.name,
                        offset,
                        role,
                    });
                }
                _ => self.member(cx, &f.ty, &place, out),
            }
        }
    }

    /// Adds a member that is no pointer, and the parts of one that has any.
    fn member(&mut self, cx: &Reading<'_>, t: &QualType, place: &Place, out: &mut Vec<Member>) {
        let (offset, role) = match place.at {
            FieldAt::Bytes(off) => {
                if self.parts(cx, t, off, &place.name, out) {
                    return;
                }
                (off, role_of(cx, t))
            }
            FieldAt::Bits { byte, shift, width } => {
                let whole = matches!(
                    t.ty,
                    Type::Bool { .. } | Type::Int(IntType { signed: false, .. })
                );
                (byte, whole.then_some(Role::Bits { shift, width }))
            }
        };
        out.extend(role.map(|role| Member {
            name: place.name.clone(),
            offset,
            role,
        }));
    }

    /// Adds the elements of a short array and the members of a struct;
    /// false for a member that is looked at in one piece.
    fn parts(
        &mut self,
        cx: &Reading<'_>,
        t: &QualType,
        offset: u64,
        name: &str,
        out: &mut Vec<Member>,
    ) -> bool {
        match &t.ty {
            Type::Array {
                elem,
                len: Some(len),
            } if !is_char(elem) && *len <= ELEMENTS => {
                if let Ok((size, _)) = cx.lay.size_align(elem) {
                    for i in 0..*len {
                        let at = Place {
                            at: FieldAt::Bytes(offset + i * size),
                            name: format!("{name}[{i}]"),
                        };
                        self.member(cx, elem, &at, out);
                    }
                }
                true
            }
            Type::Record { kind, name: tag }
                if !is_lock(tag) && !crate::check::shape::is_bstr(cx.tu, *kind, tag) =>
            {
                let prefix = if name.is_empty() {
                    String::new()
                } else {
                    format!("{name}.")
                };
                if let Some(def) = cx.tu.records.get(&(*kind, tag.clone()))
                    && *kind == RecordKind::Struct
                {
                    self.members(cx, def, offset, &prefix, out);
                }
                true
            }
            _ => false,
        }
    }

    /// The role of the member `f` of `def`, which points to `p`; `before`
    /// is the member before it.
    fn pointer(
        &mut self,
        cx: &Reading<'_>,
        def: &RecordDef,
        base: u64,
        f: &Field,
        p: &QualType,
        before: Option<&Member>,
    ) -> Role {
        let mut obj = |t: &QualType| match &t.ty {
            Type::Record { kind, name } => self.add(cx.a, cx.named, cx.unit, *kind, name),
            _ => None,
        };
        let elem = match &p.ty {
            Type::Pointer(t) if is_char(t) => Some(Elem::Str),
            Type::Pointer(t) => obj(t).map(Elem::Obj),
            Type::Int(IntType {
                kind: IntKind::UChar,
                ..
            }) => Some(Elem::Byte),
            _ => obj(p).map(Elem::Value),
        };
        let ring = cx.ring(def, &f.name);
        let count = match ring {
            Some((off, ty, _)) => Some((off, ty)),
            None => count_names(&f.name)
                .iter()
                .find_map(|n| cx.int_member(def, n)),
        };
        match (elem, count, before.map(|m| m.role)) {
            (Some(elem), Some((count, ty)), _) => Role::List {
                elem,
                count: base + count,
                bits: ty.bits,
                beside: false,
                ring: ring.map(|(_, _, (a, b))| (base + a, base + b)),
            },
            // `char **keys; char **values; int num_keys;`
            (
                Some(Elem::Str),
                None,
                Some(Role::List {
                    elem: Elem::Str,
                    count,
                    bits,
                    ring: None,
                    ..
                }),
            ) => Role::List {
                elem: Elem::Str,
                count,
                bits,
                beside: true,
                ring: None,
            },
            (Some(Elem::Str), None, _) => Role::Words,
            (Some(Elem::Value(r)), None, _) => Role::Obj(r),
            _ if is_char(p) => Role::Str,
            _ => Role::Null,
        }
    }

    /// Whether a record holds a floating-point number.
    pub(crate) fn has_floats(&self) -> bool {
        self.records
            .iter()
            .flat_map(|r| &r.members)
            .any(|m| matches!(m.role, Role::Float(_)))
    }

    /// The table as the term of type `AchatesCheck.Heap`.
    pub(crate) fn lean(&self) -> String {
        let mut s = String::from("def heap : Heap := #[\n");
        for (i, r) in self.records.iter().enumerate() {
            let _ = writeln!(s, "  -- {i}: {}\n  ⟨{}, #[", r.name, r.size);
            let ms: Vec<String> = r
                .members
                .iter()
                .map(|m| format!("    ⟨{}, {}⟩", m.offset, m.role.lean()))
                .collect();
            let end = if i + 1 == self.records.len() { "" } else { "," };
            let _ = writeln!(s, "{}]⟩{end}", ms.join(",\n"));
        }
        s.push_str("]\n\n");
        s
    }

    /// The table in C.
    pub(crate) fn c(&self) -> String {
        let mut s = String::new();
        for (i, r) in self.records.iter().enumerate() {
            let _ = writeln!(
                s,
                "/* {} */\nstatic const struct ck_member ck_members{i}[] = {{",
                r.name
            );
            for m in &r.members {
                let _ = writeln!(s, "    {{{}, {}}}, /* {} */", m.offset, m.role.c(), m.name);
            }
            s.push_str("    {0, CKR_END, 0, 0, 0, 0, 0, 0}\n};\n");
        }
        s.push_str("static const struct ck_rec ck_recs[] = {\n");
        for (i, r) in self.records.iter().enumerate() {
            let _ = writeln!(s, "    {{{}, ck_members{i}}},", r.size);
        }
        s.push_str("};\n");
        s
    }
}

impl Elem {
    pub(crate) fn lean(self) -> String {
        match self {
            Self::Obj(r) => format!("(.obj {r})"),
            Self::Str => ".str".into(),
            Self::Value(r) => format!("(.value {r})"),
            Self::Byte => ".byte".into(),
        }
    }

    pub(crate) fn c(self) -> String {
        match self {
            Self::Obj(r) => format!("CKR_OBJ, {r}"),
            Self::Str => "CKR_STR, 0".into(),
            Self::Value(r) => format!("CKR_VALUE, {r}"),
            Self::Byte => "CKR_BYTES, 0".into(),
        }
    }
}

impl Role {
    fn lean(&self) -> String {
        match self {
            Self::Bool => ".bool".into(),
            Self::Int(t) => format!(".int {} {}", t.signed, t.bits),
            Self::Count(t) => format!(".count {} {}", t.signed, t.bits),
            Self::Float(FloatKind::Float) => ".f32".into(),
            Self::Float(FloatKind::Double) => ".f64".into(),
            Self::Bits { shift, width } => format!(".bits {shift} {width}"),
            Self::Bytes(n) => format!(".bytes {n}"),
            Self::Bstr => ".bstr".into(),
            Self::Str => ".str".into(),
            Self::Words => ".words".into(),
            Self::Obj(r) => format!(".obj {r}"),
            Self::List {
                elem,
                count,
                bits,
                ring,
                ..
            } => {
                let ring = ring.map_or_else(
                    || "none".to_owned(),
                    |(first, used)| format!("(some ({first}, {used}))"),
                );
                format!(".list {} {count} {bits} {ring}", elem.lean())
            }
            Self::Lock => ".lock".into(),
            Self::Null => ".null".into(),
        }
    }

    fn c(&self) -> String {
        match self {
            Self::Bool => "CKR_BOOL, 0, 0, 0, 0, -1, -1".into(),
            Self::Int(t) => format!("CKR_INT, {}, {}, 0, 0, -1, -1", u8::from(t.signed), t.bits),
            Self::Count(t) => {
                format!(
                    "CKR_COUNT, {}, {}, 0, 0, -1, -1",
                    u8::from(t.signed),
                    t.bits
                )
            }
            Self::Float(FloatKind::Float) => "CKR_F32, 0, 0, 0, 0, -1, -1".into(),
            Self::Float(FloatKind::Double) => "CKR_F64, 0, 0, 0, 0, -1, -1".into(),
            Self::Bits { shift, width } => format!("CKR_BITS, {shift}, {width}, 0, 0, -1, -1"),
            Self::Bytes(n) => format!("CKR_BYTES, {n}, 0, 0, 0, -1, -1"),
            Self::Bstr => "CKR_BSTR, 0, 0, 0, 0, -1, -1".into(),
            Self::Str => "CKR_STR, 0, 0, 0, 0, -1, -1".into(),
            Self::Words => "CKR_WORDS, 0, 0, 0, 0, -1, -1".into(),
            Self::Obj(r) => format!("CKR_OBJ, {r}, 0, 0, 0, -1, -1"),
            Self::List {
                elem,
                count,
                bits,
                ring,
                ..
            } => {
                let ring = ring.map_or_else(
                    || "-1, -1".to_owned(),
                    |(first, used)| format!("{first}, {used}"),
                );
                format!("CKR_LIST, {}, {count}, {bits}, {ring}", elem.c())
            }
            Self::Lock => "CKR_LOCK, 0, 0, 0, 0, -1, -1".into(),
            Self::Null => "CKR_NULL, 0, 0, 0, 0, -1, -1".into(),
        }
    }
}

/// What the table [`Heap::c`] writes is made of.
pub(crate) const C_TYPES: &str = r"
enum {
    CKR_END, CKR_BOOL, CKR_INT, CKR_COUNT, CKR_F32, CKR_F64, CKR_BITS,
    CKR_BYTES, CKR_BSTR, CKR_STR, CKR_WORDS, CKR_OBJ, CKR_LIST, CKR_VALUE,
    CKR_LOCK, CKR_NULL,
};
/* x and y say more about the role; for a list they are the kind of its
   elements and their record, z and w the offset and the width of its
   length, first and used the offsets a ring buffer has, or -1. */
struct ck_member { size_t off; int role; int x, y, z, w, first, used; };
struct ck_rec { size_t size; const struct ck_member *members; };
";

/// The part of the C harness that makes and prints records from the table
/// [`Heap::c`] writes, in the order and form of `AchatesCheck/Heap.lean`.
///
/// While a case runs, `free` keeps what it is given: the memory of a freed
/// record is then not handed out again, so an address still says which
/// record it was, and a record is known to be freed.
pub(crate) const C_RUNTIME: &str = r#"
enum { CK_MAX_OBJS = 64, CK_MAX_SEEN = 1024 };
static struct { unsigned char *p; int rec; int gone; } ck_objs[CK_MAX_OBJS];
static int ck_nobjs;
static const void *ck_seen[CK_MAX_SEEN];
static int ck_nseen;

static volatile int ck_hold;
static void **ck_held;
static size_t ck_nheld, ck_cap_held;

extern void __libc_free(void *p);
extern void *__libc_realloc(void *p, size_t size);
extern size_t malloc_usable_size(void *p);

void free(void *p)
{
    if (!p || !ck_hold) {
        __libc_free(p);
        return;
    }
    unsigned char *q = p;
    size_t size = malloc_usable_size(p);
    for (int i = 0; i < ck_nobjs; i++) {
        if (ck_objs[i].p >= q && ck_objs[i].p <= q + size)
            ck_objs[i].gone = 1;
    }
    if (ck_nheld == ck_cap_held) {
        ck_cap_held = ck_cap_held * 2 + 64;
        ck_held = __libc_realloc(ck_held, ck_cap_held * sizeof *ck_held);
        if (!ck_held)
            ck_die("out of memory");
    }
    ck_held[ck_nheld++] = p;
}

/* Always moves, as the model's does, so that what still points to the old
   place is known to point to freed memory. */
void *realloc(void *p, size_t size)
{
    if (!p || !ck_hold)
        return __libc_realloc(p, size);
    void *q = malloc(size);
    if (!q)
        ck_die("out of memory");
    size_t old = malloc_usable_size(p);
    memcpy(q, p, old < size ? old : size);
    free(p);
    return q;
}

/* Whether `p` points into memory the call freed, which it then prints. */
static int ck_freed(const void *p)
{
    for (size_t i = 0; i < ck_nheld; i++) {
        unsigned char *q = ck_held[i];
        if ((unsigned char *)p >= q && (unsigned char *)p < q + malloc_usable_size(q)) {
            fputs("freed", stdout);
            return 1;
        }
    }
    return 0;
}

static int ck_obj_number(const void *p)
{
    for (int i = 0; i < ck_nobjs; i++) {
        if (ck_objs[i].p == p)
            return i;
    }
    return -1;
}

/* A talloc child of `owner` with the bytes of the next token. */
static void *ck_heap_bytes(void *owner, int nul, size_t *len)
{
    const char *t = ck_tok();
    *len = 0;
    if (t[0] == 'N')
        return NULL;
    size_t n = strlen(t + 1) / 2;
    unsigned char *p = ta_alloc_size(owner, n + (nul ? 1 : 0));
    if (!p)
        ck_die("out of memory");
    for (size_t i = 0; i < n; i++)
        p[i] = (unsigned char)(ck_hex(t[1 + 2 * i]) * 16 + ck_hex(t[2 + 2 * i]));
    if (nul)
        p[n] = 0;
    *len = n;
    return p;
}

/* The number after the letter `c` in the next token, or -1 for `N`. */
static long ck_count_tok(char c)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return -1;
    if (t[0] != c)
        ck_die("not a count");
    return strtol(t + 1, NULL, 10);
}

static void ck_put(unsigned char *p, unsigned long long v, int bits)
{
    memcpy(p, &v, bits / 8);
}

static unsigned long long ck_get(const unsigned char *p, int bits)
{
    unsigned long long v = 0;
    memcpy(&v, p, bits / 8);
    return v;
}

static void *ck_read_obj(int r, void *parent);
static void ck_read_rec(int r, unsigned char *p, void *owner);

static size_t ck_elem_size(int kind, int r)
{
    return kind == CKR_VALUE ? ck_recs[r].size : kind == CKR_BYTES ? 1 : sizeof(void *);
}

static void ck_read_elem(int kind, int r, unsigned char *p, void *owner)
{
    size_t n;
    if (kind == CKR_VALUE) {
        ck_read_rec(r, p, owner);
    } else if (kind == CKR_BYTES) {
        *p = (unsigned char)ck_uint();
    } else {
        void *v = kind == CKR_OBJ ? ck_read_obj(r, owner) : ck_heap_bytes(owner, 1, &n);
        memcpy(p, &v, sizeof v);
    }
}

/* An array an argument points to, which is an object of its own. */
static void *ck_read_items(int kind, int r)
{
    long k = ck_count_tok('L');
    if (k < 0)
        return NULL;
    size_t size = ck_elem_size(kind, r);
    unsigned char *a = ta_zalloc_size(NULL, k * size);
    if (!a)
        ck_die("out of memory");
    ck_reg(a, k * size, CK_STREAM);
    for (long i = 0; i < k; i++)
        ck_read_elem(kind, r, a + i * size, a);
    return a;
}

static void ck_read_rec(int r, unsigned char *p, void *owner)
{
    for (const struct ck_member *m = ck_recs[r].members; m->role != CKR_END; m++) {
        unsigned char *q = p + m->off;
        size_t n;
        void *v;
        switch (m->role) {
        case CKR_BOOL: ck_put(q, ck_uint() != 0, 8); break;
        case CKR_INT: ck_put(q, m->x ? (unsigned long long)ck_sint() : ck_uint(), m->y); break;
        case CKR_F32: { float f = ck_f32(); memcpy(q, &f, sizeof f); break; }
        case CKR_F64: { double f = ck_f64(); memcpy(q, &f, sizeof f); break; }
        case CKR_BITS: {
            int size = (m->x + m->y + 7) / 8 * 8;
            unsigned long long mask = ((1ULL << m->y) - 1) << m->x;
            ck_put(q, (ck_get(q, size) & ~mask) | ((ck_uint() << m->x) & mask), size);
            break;
        }
        case CKR_BYTES:
            v = ck_heap_bytes(NULL, 0, &n);
            if (!v || n != (size_t)m->x)
                ck_die("bad byte array");
            memcpy(q, v, n);
            ta_free(v);
            break;
        case CKR_BSTR:
            v = ck_heap_bytes(owner, 0, &n);
            memcpy(q, &v, sizeof v);
            memcpy(q + sizeof v, &n, sizeof n);
            break;
        case CKR_STR:
            v = ck_heap_bytes(owner, 1, &n);
            memcpy(q, &v, sizeof v);
            break;
        case CKR_WORDS: {
            long k = ck_count_tok('L');
            if (k < 0)
                break;
            void **a = ta_zalloc_size(owner, (k + 1) * sizeof *a);
            memcpy(q, &a, sizeof a);
            for (long i = 0; i < k; i++)
                a[i] = ck_heap_bytes(owner, 1, &n);
            break;
        }
        case CKR_OBJ:
            v = ck_read_obj(m->x, owner);
            memcpy(q, &v, sizeof v);
            break;
        case CKR_LIST: {
            long k = ck_count_tok('L');
            if (k < 0)
                break;
            size_t size = ck_elem_size(m->x, m->y);
            unsigned char *a = ta_zalloc_size(owner, k * size);
            memcpy(q, &a, sizeof a);
            ck_put(p + m->z, k, m->w);
            for (long i = 0; i < k; i++)
                ck_read_elem(m->x, m->y, a + i * size, owner);
            break;
        }
        }
    }
}

static void *ck_read_obj(int r, void *parent)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    if (t[0] == 'V') {
        ck_read_obj((int)strtol(t + 1, NULL, 10), NULL);
        return ck_read_obj(r, parent);
    }
    if (t[0] == '@') {
        long k = strtol(t + 1, NULL, 10);
        if (k < 0 || k >= ck_nobjs)
            ck_die("no such object");
        return ck_objs[k].p;
    }
    if (t[0] != 'P' || ck_nobjs == CK_MAX_OBJS)
        ck_die("not a pointer to a record");
    unsigned char *p = ta_zalloc_size(parent, ck_recs[r].size);
    if (!p)
        ck_die("out of memory");
    ck_objs[ck_nobjs].p = p;
    ck_objs[ck_nobjs].gone = 0;
    ck_objs[ck_nobjs++].rec = r;
    ck_reg(p, ck_recs[r].size, CK_STREAM);
    ck_read_rec(r, p, p);
    return p;
}

static void ck_obs_rec(int r, const unsigned char *p);

static void ck_obs_obj(int r, const void *p)
{
    if (!p) {
        fputs("null", stdout);
        return;
    }
    if (ck_freed(p))
        return;
    int k = ck_obj_number(p);
    if (k >= 0) {
        printf("o%d", k);
        return;
    }
    for (k = 0; k < ck_nseen; k++) {
        if (ck_seen[k] == p) {
            printf("n%d", k);
            return;
        }
    }
    if (ck_nseen == CK_MAX_SEEN)
        ck_die("too many new records");
    ck_seen[ck_nseen++] = p;
    printf("n%d", k);
    ck_obs_rec(r, p);
}

static void ck_obs_elem(const struct ck_member *m, const unsigned char *a, size_t i)
{
    void *v;
    if (m->x == CKR_VALUE) {
        ck_obs_rec(m->y, a + i * ck_recs[m->y].size);
    } else if (m->x == CKR_BYTES) {
        printf("%d", a[i]);
    } else {
        memcpy(&v, a + i * sizeof v, sizeof v);
        if (m->x == CKR_OBJ)
            ck_obs_obj(m->y, v);
        else if (!ck_freed(v))
            ck_obs_cstr(v);
    }
}

static void ck_obs_rec(int r, const unsigned char *p)
{
    putchar('{');
    for (const struct ck_member *m = ck_recs[r].members; m->role != CKR_END; m++) {
        const unsigned char *q = p + m->off;
        void *v;
        switch (m->role) {
        case CKR_BOOL:
            /* A byte that is no truth value is shown as it is. */
            printf(*q > 1 ? "bool:%d" : "%d", *q);
            break;
        case CKR_INT:
        case CKR_COUNT: {
            unsigned long long u = ck_get(q, m->y);
            if (m->x)
                printf("%lld", (long long)(u << (64 - m->y)) >> (64 - m->y));
            else
                printf("%llu", u);
            break;
        }
        case CKR_F32: { float f; memcpy(&f, q, sizeof f); ck_obs_f32(f); break; }
        case CKR_F64: { double f; memcpy(&f, q, sizeof f); ck_obs_f64(f); break; }
        case CKR_BITS:
            printf("%llu", (ck_get(q, (m->x + m->y + 7) / 8 * 8) >> m->x) & ((1ULL << m->y) - 1));
            break;
        case CKR_BYTES: ck_bytes(q, m->x); break;
        case CKR_BSTR: { struct bstr b; memcpy(&b, q, sizeof b); if (!ck_freed(b.start)) ck_obs_bstr(b); break; }
        case CKR_STR: memcpy(&v, q, sizeof v); if (!ck_freed(v)) ck_obs_cstr(v); break;
        case CKR_WORDS: {
            char **a;
            memcpy(&a, q, sizeof a);
            if (!a) {
                fputs("null", stdout);
                break;
            }
            if (ck_freed(a))
                break;
            putchar('[');
            for (; *a; a++) {
                if (!ck_freed(*a))
                    ck_obs_cstr(*a);
                putchar(',');
            }
            putchar(']');
            break;
        }
        case CKR_OBJ: memcpy(&v, q, sizeof v); ck_obs_obj(m->x, v); break;
        case CKR_LIST: {
            unsigned char *a;
            memcpy(&a, q, sizeof a);
            if (!a) {
                fputs("null", stdout);
                break;
            }
            if (ck_freed(a))
                break;
            size_t n = ck_get(p + m->z, m->w), first = 0, used = n, bits = m->w;
            if (m->first >= 0) {
                first = ck_get(p + m->first, 32);
                used = ck_get(p + m->used, 32);
                bits = 32;
            }
            /* A length below zero shows no elements. */
            if (used >> (bits - 1))
                used = 0;
            putchar('[');
            for (size_t i = 0; i < used; i++) {
                ck_obs_elem(m, a, m->first >= 0 ? (first + i) % n : i);
                putchar(',');
            }
            putchar(']');
            break;
        }
        case CKR_LOCK: fputs(ck_get(q, 32) ? "locked" : "unlocked", stdout); break;
        case CKR_NULL: memcpy(&v, q, sizeof v); if (!ck_freed(v)) ck_obs_ptr(v); break;
        }
        putchar(',');
    }
    putchar('}');
}

/* talloc keeps the parent in the header of an allocation's first child only,
   and ta_get_parent returns just that, so the parent of any other child is
   found as ta.c finds it, back over its siblings. The header lies before the
   allocation; how far is read off two allocations. */
struct ck_ta_header { size_t size; struct ck_ta_header *prev, *next, *child, *parent; };

static ptrdiff_t ck_ta_offset(void)
{
    static ptrdiff_t found;
    if (found)
        return found;
    char *a = ta_alloc_size(NULL, 1), *b = ta_alloc_size(a, 2);
    for (ptrdiff_t k = sizeof(struct ck_ta_header); !found && k <= 256; k += 8) {
        struct ck_ta_header *h = (void *)(b - k);
        if (h->size == 2 && h->parent == (void *)(a - k) && !h->prev)
            found = k;
    }
    if (!found)
        ck_die("no talloc header before an allocation");
    ta_free(a);
    return found;
}

static void *ck_ta_parent(void *p)
{
    struct ck_ta_header *h = (void *)((char *)p - ck_ta_offset());
    while (h->prev)
        h = h->prev;
    return h->parent ? (char *)h->parent + ck_ta_offset() : NULL;
}

static void ck_obs_heap(void)
{
    for (int i = 0; i < ck_nobjs; i++) {
        printf(" o%d=", i);
        if (ck_objs[i].gone) {
            fputs("freed", stdout);
            continue;
        }
        void *parent = ck_ta_parent(ck_objs[i].p);
        int k = parent ? ck_obj_number(parent) : -1;
        if (k >= 0)
            printf("o%d", k);
        else
            putchar(parent ? '+' : '-');
        ck_obs_rec(ck_objs[i].rec, ck_objs[i].p);
    }
}

static void ck_case(int expect_abort);

/* Runs the case in a process of its own, so that what the function leaves in
   static storage, which may point into the records, is gone with the next
   input, as it is in the model. Ends the harness as the child ended. */
static void ck_apart(int expect_abort)
{
    fflush(stdout);
    pid_t pid = fork();
    if (pid < 0)
        ck_die("fork failed");
    if (pid == 0) {
        alarm(CK_SECONDS);
        ck_hold = 1;
        ck_case(expect_abort);
        fflush(stdout);
        _exit(0);
    }
    int st = 0;
    while (waitpid(pid, &st, 0) < 0)
        ;
    if (WIFSIGNALED(st))
        kill(getpid(), WTERMSIG(st));
    if (!WIFEXITED(st) || WEXITSTATUS(st))
        _exit(1);
}
"#;
