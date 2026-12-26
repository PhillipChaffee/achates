//! The templates: from the C and Rust signatures of a pair, the Lean
//! statement of their equality, or the reason no template applies.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::byvalue;
use crate::equiv::cstr_views;
use crate::equiv::errno;
use crate::equiv::lean::Def;
use crate::equiv::structs::pointee_tag;
use crate::equiv::world::{Takes, calls_with, head_binders, host_params};

#[path = "apart.rs"]
mod apart;
#[path = "bstrref.rs"]
pub(crate) mod bstrref;
#[path = "byref.rs"]
mod byref;
#[path = "columns.rs"]
pub(crate) mod columns;
#[path = "cursor.rs"]
pub(crate) mod cursor;
#[path = "draws.rs"]
mod draws;
#[path = "dropped.rs"]
mod dropped;
#[path = "entry.rs"]
pub(crate) mod entry;
#[path = "inplace.rs"]
mod inplace;
#[path = "intout.rs"]
pub(crate) mod intout;
#[path = "lengths.rs"]
mod lengths;
#[path = "optstr.rs"]
mod optstr;
#[path = "parents.rs"]
pub(crate) mod parents;
#[path = "printf.rs"]
pub(crate) mod printf;
#[path = "products.rs"]
mod products;
#[path = "results.rs"]
mod results;
#[path = "short.rs"]
mod short;
#[path = "sized.rs"]
pub(crate) mod sized;
#[path = "stolen.rs"]
pub(crate) mod stolen;
#[path = "strlist.rs"]
pub(crate) mod strlist;
#[path = "tabuf.rs"]
mod tabuf;
#[path = "taroom.rs"]
pub(crate) mod taroom;
#[path = "truthout.rs"]
pub(crate) mod truthout;
#[path = "viewpos.rs"]
pub(crate) mod viewpos;
#[path = "voidarg.rs"]
mod voidarg;

use products::pair_type;
pub(crate) use products::{components, unparen};

/// How a C scalar becomes the Rust one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Conv {
    /// The same Lean type on both sides (`Bool`).
    Id,
    /// Through this function of `Equiv`.
    Fn(&'static str),
}

/// How one argument is passed on each side.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Arg<'a> {
    /// An integer or `_Bool`.
    Scalar(Conv),
    /// A `struct bstr` by value; Rust takes the bytes as a slice.
    Bstr,
    /// A pointer to a NUL-terminated string; Rust takes the bytes before
    /// the NUL as a slice.
    CStr,
    /// A pointer to bytes (`void *`); Rust takes them as a slice, whose
    /// length the next parameter bounds.
    Buffer,
    /// A pointer to a struct; Rust takes the struct, which the relation
    /// relates to the C struct in memory.
    Struct(&'a StructArg),
    /// The talloc parent of what the C side allocates; the port returns
    /// what it allocates as an owned value and takes nothing for it.
    Parent,
    /// A pointer to an integer of this Achates type, which the C side may
    /// read and write; Rust takes the integer and gives it back.
    ScalarRef(&'static str),
    /// A pointer to a `struct bstr` the C side may read and write; Rust
    /// takes the slice and gives it back (`bstrref`).
    BstrRef,
    /// A pointer to a `struct bstr` the C side only writes; Rust takes
    /// nothing for it and returns the slice (`bstrref`).
    BstrOut,
    /// A pointer to a `struct bstr` the C side only reads; Rust takes the
    /// slice (`bstrref`).
    BstrRead,
    /// A pointer to an entry of a static array of structs; Rust takes the
    /// index (`entry`).
    Entry(&'a entry::RowTable),
    /// A pointer to a `struct bstr` whose `start` is a talloc buffer the
    /// C side may grow; Rust takes a vector and gives it back (`tabuf`).
    TaBstr,
    /// A `struct bstr` whose bytes the C side writes; Rust takes the slice
    /// and gives it back (`inplace`).
    BstrBytes,
    /// A pointer to a `struct bstr` whose `start` is a talloc buffer the
    /// C side makes room in; Rust takes nothing for it (`taroom`).
    TaRoom,
    /// A `size_t`; Rust takes the same number as a `usize` (`taroom`).
    Size,
    /// Bytes, or NULL where there are none, whose number follows; Rust
    /// takes a slice (`sized`).
    Bytes,
    /// The number of the bytes at the parameter it names; Rust takes
    /// nothing for it (`sized`).
    Count(&'a str),
    /// A logger the C side never reads; Rust takes nothing for it
    /// (`dropped`).
    Dropped,
    /// A talloc parent the C side never reads; Rust takes nothing for it
    /// (`dropped`).
    NoParent,
    /// A logger; Rust takes its own, which nothing relates to it, of the
    /// crate it names (`dropped`).
    Logger(&'a str),
    /// A pointer, or NULL, to an integer of this Achates type the C side
    /// only writes; Rust takes nothing for it and returns the integer
    /// (`intout`).
    IntOut(&'static str),
    /// A pointer to a `char *` into a C string, which the C side may move;
    /// Rust takes the string and the position, and gives the position
    /// back (`cursor`).
    Cursor,
    /// A pointer to a `char *` that the C side may store a pointer into a
    /// `bstr` argument's bytes through; Rust takes a position, and gives
    /// back the stored pointer's or the same (`viewpos`).
    ViewPos,
    /// An array of pointers into a cursor's string that the C side writes;
    /// Rust takes offsets into it, and gives them back (`columns`).
    Columns,
    /// A C string that may be NULL; Rust takes an `Option` (`optstr`).
    OptStr,
    /// A NULL-terminated array of C strings the C side reads; Rust takes
    /// the strings' bytes as a slice of vectors (`strlist`).
    StrList,
    /// A pointer to a `va_list`; Rust takes the arguments it has not read
    /// yet as a slice of its printf arguments, of the crate it names
    /// (`printf`).
    VaList(&'a str),
    /// The variadic arguments; Rust takes them as a slice of its printf
    /// arguments, of the crate it names (`printf`).
    VaArgs(&'a str),
}

/// The relation of a struct argument, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct StructArg {
    /// The relation's full name.
    pub(crate) rel: String,
    /// The Rust struct's full name.
    pub(crate) rust: String,
    /// The C struct's size in bytes: what a function that gives the
    /// struct back may write.
    pub(crate) size: u64,
    /// The full name of the predicate that says a region shares no byte
    /// with the struct and what its members point to.
    pub(crate) apart: String,
    /// The full name of the predicate that says what its members point to
    /// shares no byte with the struct itself; none when no member points
    /// to memory.
    pub(crate) own: Option<String>,
    /// The backends the struct can run on, by the stem of their file and
    /// so by the port's module of their functions.
    pub(crate) backends: BTreeMap<String, BackendArg>,
}

/// A backend of a struct argument, as a statement uses it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BackendArg {
    /// The full name of the predicate that the struct runs on it.
    pub(crate) pred: String,
    /// The full name of the relation of the backend's own record (for a
    /// client's registration, `Equiv.Host.CbInfoAt`); none where the
    /// state is an object of the outside world.
    pub(crate) rel: Option<String>,
    /// What the predicate takes before the memory, if anything.
    pub(crate) takes: Option<Takes>,
    /// The Rust struct's field the port matches on to reach the state.
    pub(crate) field: String,
    /// The variant of that field's enum that holds the state, as the
    /// port's text names it under its root (`backend.Priv.Bstr`).
    pub(crate) variant: String,
    /// The functions of the backend's module that match on `field` of
    /// their first argument, as the port names them in a call: calling
    /// one with the struct reaches the state as a `match` of its own does.
    pub(crate) matchers: Vec<String>,
}

/// What the port takes for the C side's pointers to structs.
#[derive(Debug, Clone, Default)]
pub(crate) struct StructArgs {
    /// The relation of each C struct and Rust struct, by the C tag and the
    /// Rust type as the Aeneas file names it, or why there is none.
    pub(crate) relations: BTreeMap<(String, String), Result<StructArg, String>>,
    /// The static array of each C struct whose entries the port takes by
    /// index, by the C tag.
    pub(crate) tables: BTreeMap<String, entry::RowTable>,
}

impl StructArgs {
    /// None related yet.
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

/// How an argument passes, for the scripts that depend on it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Passed {
    Scalar,
    Bstr,
    CStr,
    Buffer,
    Struct,
    Parent,
    /// A `struct bstr` through a pointer the port gives back
    /// (`Equiv.BstrIn`).
    BstrRef,
    /// A `struct bstr` the C side only writes (`Equiv.BstrSlot`).
    BstrOut,
    /// A `struct bstr` the C side only reads (`Equiv.BstrIn`).
    BstrRead,
    /// An entry of a static array of structs (`Equiv.Entry`).
    Entry,
    /// A `struct bstr` whose talloc buffer the C side may grow
    /// (`Equiv.TaBstr`).
    TaBstr,
    /// A cursor into a C string (`Equiv.FieldIs` of its pointer).
    Cursor,
    /// A NULL-terminated array of C strings (`Equiv.StrList`).
    StrList,
    /// A C string that may be NULL (`Equiv.OptCStr`).
    OptStr,
    /// A `va_list` (`Equiv.Contract.VaHolds`).
    VaList,
    /// The variadic arguments (`Equiv.Contract.ArgsAre`).
    VaArgs,
    /// A `size_t` against a `usize` of the same number.
    Size,
    /// Bytes at a pointer that may be NULL (`Equiv.BytesAt`).
    Bytes,
    /// The number of the bytes before it.
    Count,
    /// A `struct bstr` whose bytes the C side writes.
    BstrBytes,
    /// A pointer the C side never reads.
    Dropped,
    /// A pointer to an integer the C side only writes (`Equiv.IntSlot`).
    IntOut,
    /// A pointer the C side may store another through (`Equiv.PtrSlot`).
    ViewPos,
    /// An array of pointers into a cursor's string (`Equiv.PtrSlots`).
    Columns,
}

/// How the result corresponds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Res<'a> {
    /// `y = conv r`.
    Scalar(Conv),
    /// A C truth value (0 or 1) and a Rust `bool`.
    Truth,
    /// A `struct bstr` view and a Rust slice, compared by bytes.
    Bstr,
    /// Nothing on either side.
    Unit,
    /// A `char *` and the port's vector of the bytes before its NUL.
    CStr,
    /// A `char *` that may be NULL and the port's `Option` of the bytes
    /// before its NUL.
    OptCStr,
    /// A `char *` into the one C string argument and the port's slice of
    /// the rest of that string (`Equiv.CTail`).
    CTail,
    /// A `char *` to a C string, an argument's or a literal, and the
    /// port's slice of the bytes before its NUL.
    CBytes,
    /// A `struct bstr` and the port's vector of its bytes, which the C
    /// side allocated.
    BstrOwned,
    /// A `struct bstr` and the port's `Option` of a vector: `None` where
    /// the C side returns `(bstr){NULL, 0}`, or its `struct bstr`
    /// argument as it came (that argument's name), and the vector of a
    /// `struct bstr` it allocated otherwise (`Equiv.OrNull`).
    OptBstr(Option<&'a str>),
    /// A pointer into the C string argument it names, moved by an offset,
    /// or NULL, and the port's `Option` of the offset (`Equiv.OrNull` of
    /// `Equiv.MovedBy`): `stream.c`'s `match_proto`.
    OptMoved(Option<&'a str>),
    /// A pointer to a struct the C side allocates under the talloc
    /// parent, and the struct the port returns by value: the relation
    /// relates them in the memory after.
    Struct(&'a StructArg),
    /// A struct the C side returns by value, its bytes, and the struct the
    /// port returns (`byvalue`).
    Value(&'a StructArg),
    /// A truth value, and the port's `Option` or pair that carries what
    /// the C side writes through a pointer (`truthout`).
    Carried,
    /// A NULL-terminated array of C strings the C side allocates, and the
    /// port's vector of the strings' bytes (`Equiv.NewNames`).
    StrList,
    /// A printf-style count of bytes, and the port's `Result` of it
    /// (`Equiv.PrintfRes`, `printf`).
    Printf,
}

/// A pair the templates cover.
#[derive(Debug, Clone)]
pub(crate) struct Statement {
    pub(crate) shape: String,
    pub(crate) text: String,
    /// The hypotheses of the statement, each in words, for the report.
    pub(crate) preconditions: Vec<String>,
    /// Some argument is a `bstr` (`IsBstr` hypothesis).
    pub(crate) bstr_arg: bool,
    /// Some argument is a C string (`IsCStr` hypothesis).
    pub(crate) cstr_arg: bool,
    /// The only argument is an 8-bit integer and the result is not a
    /// `bstr`.
    pub(crate) byte_arg: bool,
    /// The relations of the struct arguments and their apartness
    /// predicates, by their full names.
    pub(crate) relations: Vec<String>,
    /// The C parameters by their Lean names, in order, and how each
    /// passes.
    pub(crate) passed: Vec<(String, Passed)>,
    /// The relation of the result, when it is a struct the C side
    /// allocates (`Equiv.AllocStruct`).
    pub(crate) result_struct: Option<String>,
    /// The parameters given back, by their indices in `passed`.
    pub(crate) back: Vec<usize>,
}

impl Statement {
    /// The C side takes a talloc parent or a talloc buffer, or returns
    /// memory it allocates without a parent: it allocates.
    pub(crate) fn alloc(&self) -> bool {
        self.passed
            .iter()
            .any(|(_, k)| matches!(k, Passed::Parent | Passed::TaBstr))
            || self.text.contains(results::ORPHANS)
    }

    /// Some argument is a `struct bstr` with a talloc buffer (`tabuf`).
    pub(crate) fn ta_buffer(&self) -> bool {
        self.passed.iter().any(|(_, k)| *k == Passed::TaBstr)
    }

    /// Some argument is in memory as the struct tier takes it: a struct,
    /// or an integer through a pointer (`byref`).
    pub(crate) fn struct_tier(&self) -> bool {
        self.passed
            .iter()
            .any(|(_, k)| matches!(k, Passed::Struct | Passed::Cursor))
    }

    /// The theorem takes the outside world (the port's `Host`).
    pub(crate) fn world(&self) -> bool {
        self.shape.contains(WORLD)
    }

    /// Some argument is a cursor into a C string (`cursor`).
    pub(crate) fn cursor(&self) -> bool {
        self.passed.iter().any(|(_, k)| *k == Passed::Cursor)
    }

    /// Some C string argument is given back: the C side may write it in
    /// place (`IsCStr m'` in the relation).
    pub(crate) fn cstr_back(&self) -> bool {
        self.back.iter().any(|&k| {
            self.passed
                .get(k)
                .is_some_and(|(_, how)| *how == Passed::CStr)
        })
    }

    /// Whether an argument is a `struct bstr` whose bytes the C side
    /// writes, against a slice the port gives back.
    pub(crate) fn writes_bytes(&self) -> bool {
        self.passed.iter().any(|(_, k)| *k == Passed::BstrBytes)
    }

    /// Some argument is a `struct bstr` through a pointer (`bstrref`).
    pub(crate) fn bstr_slots(&self) -> bool {
        self.passed
            .iter()
            .any(|(_, k)| matches!(k, Passed::BstrRef | Passed::BstrOut | Passed::BstrRead))
    }
}

/// The C prototype as the front end reads it, for what the Lean types do
/// not say (which struct an `Agg` is, what a `Ptr` points to).
#[derive(Debug, Clone)]
pub(crate) struct Proto {
    pub(crate) params: Vec<String>,
    pub(crate) ret: String,
}

fn int_conv(c: &str, r: &str) -> Option<Conv> {
    Some(Conv::Fn(match (c, r) {
        ("U8", "Std.U8") => "Equiv.u8",
        ("U16", "Std.U16") => "Equiv.u16",
        ("U32", "Std.U32") => "Equiv.u32",
        ("U64", "Std.U64") => "Equiv.u64",
        ("I8", "Std.I8") => "Equiv.i8",
        ("I16", "Std.I16") => "Equiv.i16",
        ("I32", "Std.I32") => "Equiv.i32",
        ("I64", "Std.I64") => "Equiv.i64",
        ("I8", "Std.U8") => "Equiv.charU8",
        ("Bool", "Bool") => return Some(Conv::Id),
        _ => return None,
    }))
}

fn is_char_ptr(ir: &str) -> bool {
    ir.starts_with("ptr<") && (ir.contains("char:i8") || ir.contains("char:u8"))
}

fn arg<'a>(c_lean: &str, ir: &str, rust: &str, structs: &'a StructArgs) -> Result<Arg<'a>, String> {
    if let Some(conv) = int_conv(c_lean, rust) {
        return Ok(Arg::Scalar(conv));
    }
    if let Some(a) = byref::arg(c_lean, ir, rust)
        .or_else(|| bstrref::arg(c_lean, ir, rust))
        .or_else(|| tabuf::arg(c_lean, ir, rust))
        .or_else(|| strlist::arg(c_lean, ir, rust))
        .or_else(|| entry::arg(c_lean, ir, rust, structs))
        .or_else(|| taroom::arg(c_lean, ir, rust))
        .or_else(|| viewpos::arg(c_lean, ir, rust))
        .or_else(|| columns::arg(c_lean, ir, rust))
    {
        return Ok(a);
    }
    if let (Some(tag), "Ptr") = (pointee_tag(ir), c_lean)
        && let Some(found) = structs.relations.get(&(tag.to_owned(), rust.to_owned()))
    {
        return found
            .as_ref()
            .map(Arg::Struct)
            .map_err(|why| format!("argument `{ir}` ↔ `{rust}`: {why}"));
    }
    if let Some(a) = voidarg::arg(c_lean, ir, rust, structs) {
        return Ok(a);
    }
    match (c_lean, rust) {
        ("Agg", "Slice Std.U8" | "alloc.vec.Vec Std.U8") if ir == "struct bstr" => Ok(Arg::Bstr),
        ("Ptr", "Slice Std.U8") if is_char_ptr(ir) => Ok(Arg::CStr),
        _ if optstr::is(c_lean, ir, rust) => Ok(Arg::OptStr),
        ("Ptr", "Slice Std.U8") if matches!(ir, "ptr<void>" | "ptr<const void>") => Ok(Arg::Buffer),
        _ => Err(format!("argument `{ir}` ↔ `{rust}`")),
    }
}

/// A C pointer parameter the callee may write through: not to `const`.
fn writable(ir: &str) -> bool {
    ir.starts_with("ptr<") && !ir.starts_with("ptr<const ")
}

/// A struct the C side takes through a `const` pointer: it reads it and
/// never writes it. Where the port takes it as `&mut` and so returns it
/// (`stream_memory.c`'s `open2` and its `const struct stream_open_args *`,
/// against `&mut StreamOpenArgs`), the theorem claims that the port's
/// returned struct is related to the C struct as it was: the C side
/// leaves it unchanged, and every port function of that shape returns
/// what it took, or the same with a member it moved out.
fn read_only(p: &Param<'_>) -> bool {
    matches!(p.arg, Arg::Struct(_)) && !writable(p.ir)
}

fn res<'a>(c_lean: &str, ir: &str, rust: &str, structs: &'a StructArgs) -> Result<Res<'a>, String> {
    if let Some(conv) = int_conv(c_lean, rust) {
        return Ok(Res::Scalar(conv));
    }
    if let (Some(tag), "Ptr") = (pointee_tag(ir), c_lean)
        && let Some(found) = structs.relations.get(&(tag.to_owned(), rust.to_owned()))
    {
        return found
            .as_ref()
            .map(Res::Struct)
            .map_err(|why| format!("result `{ir}` ↔ `{rust}`: {why}"));
    }
    if let (Some(tag), "Agg") = (byvalue::tag(ir), c_lean)
        && let Some(found) = structs.relations.get(&(byvalue::key(tag), rust.to_owned()))
    {
        return found
            .as_ref()
            .map(Res::Value)
            .map_err(|why| format!("result `{ir}` ↔ `{rust}`: {why}"));
    }
    if printf::counts(c_lean, rust) {
        return Ok(Res::Printf);
    }
    match (c_lean, rust) {
        ("I32", "Bool") => Ok(Res::Truth),
        ("Agg", "Slice Std.U8") if ir == "struct bstr" => Ok(Res::Bstr),
        ("Agg", "alloc.vec.Vec Std.U8") if ir == "struct bstr" => Ok(Res::BstrOwned),
        ("Agg", "Option (alloc.vec.Vec Std.U8)") if ir == "struct bstr" => Ok(Res::OptBstr(None)),
        ("Ptr", "alloc.vec.Vec (alloc.vec.Vec Std.U8)") if ir == strlist::IR => Ok(Res::StrList),
        ("Ptr", "alloc.vec.Vec Std.U8") if is_char_ptr(ir) => Ok(Res::CStr),
        ("Ptr", "Option (alloc.vec.Vec Std.U8)" | "Option (Slice Std.U8)") if is_char_ptr(ir) => {
            Ok(Res::OptCStr)
        }
        ("Ptr", "Slice Std.U8") if is_char_ptr(ir) => Ok(Res::CTail),
        ("Ptr", "Option Std.Usize") if is_char_ptr(ir) => Ok(Res::OptMoved(None)),
        ("Unit", "Unit") => Ok(Res::Unit),
        _ => Err(format!("result `{ir}` ↔ `{rust}`")),
    }
}

fn apply(conv: Conv, x: &str) -> String {
    match conv {
        Conv::Id => x.to_owned(),
        Conv::Fn(c) => format!("({c} {x})"),
    }
}

/// The C parameters that name the talloc parent of what the function
/// allocates, which the port drops: it returns what it allocates.
pub(crate) const PARENTS: [&str; 3] = ["talloc_ctx", "ta_parent", "tmp"];

/// The words of a shape whose theorem takes the outside world.
const WORLD: &str = " and the outside world";

/// How the words of a struct argument's hypothesis go on when it runs on
/// the theorem's own backend.
pub(crate) const RUNS_ON: &str = ", and it runs on this function's backend";

/// One C parameter: its Lean name and type, its C type, the Rust type,
/// and how it passes.
struct Param<'a> {
    name: &'a str,
    lean: &'a str,
    ir: &'a str,
    rust: &'a str,
    arg: Arg<'a>,
    /// For a struct the Rust side reaches a backend's state through: that
    /// backend, the one of the Rust function's module.
    backend: Option<&'a BackendArg>,
}

/// The parameters and result of a pair, and the parameters the Rust side
/// gives back after its result, in the order it returns them.
struct Signature<'a> {
    params: Vec<Param<'a>>,
    result: Res<'a>,
    /// The Rust result is a tuple whose first part is the result; with a
    /// C `void` result, every part is a parameter given back.
    leading_result: bool,
    back: Vec<usize>,
    /// The port's outside world, when the Rust side takes it: the full
    /// name of its structure.
    host: Option<String>,
    /// Where the Rust result holds the world after the call, among its
    /// parts: no part of the C side's result.
    world: Option<usize>,
    /// An output the C side does not write in every call
    /// ([`bstrref::check_outputs`]).
    sometimes: Option<bstrref::Sometimes>,
    /// The parameter whose value the port returns in the first part of
    /// its result, with the C side's truth value, and how (`truthout`).
    carried: Carried,
    /// The C side reaches `errno`, which the port keeps in its outside
    /// world (`errno.rs`).
    errno: bool,
    leaves: Leaves,
}

/// What a function with a talloc parent leaves its caller, beside what it
/// allocates under that parent.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leaves {
    /// Nothing.
    Own,
    /// Strings in the world's memory, which it is given (`getenv`).
    GivenStrings,
    /// What it did not move under the parent of what a callee allocated
    /// without one (`stolen.rs`).
    Unmoved,
}

impl Leaves {
    /// What the C definition `c` leaves.
    fn of(c: &Def) -> Self {
        if errno::given_strings(c) {
            Self::GivenStrings
        } else if stolen::steals(c) {
            Self::Unmoved
        } else {
            Self::Own
        }
    }
}

/// The kind of the C parameter `(n, ir)` the Rust side takes nothing for
/// and the C side does not write: a talloc parent, or a logger the C side
/// never reads.
fn untaken(c: &Def, (n, ir): (&str, &str)) -> Option<Arg<'static>> {
    if PARENTS.contains(&n) {
        let unread = dropped::copied_only(c, n);
        return Some(if unread { Arg::NoParent } else { Arg::Parent });
    }
    dropped::unread(c, n, ir).then_some(Arg::Dropped)
}

/// The parameters `named` (names and C types) the Rust side takes nothing
/// for and the C side writes, by their indices, where the C side has
/// `extra` more than the port: a `struct bstr` or a talloc buffer through
/// a pointer, or integers; or the number of the bytes the port takes as a
/// slice.
fn outputs<'a>(c: &Def, named: &[(&'a str, &'a str)], extra: usize) -> Vec<(usize, Arg<'a>)> {
    let irs: Vec<&str> = named.iter().map(|(_, ir)| *ir).collect();
    let room = |k: usize| {
        named
            .get(k)
            .is_some_and(|(n, _)| taroom::makes_room(c, n))
            .then_some(Arg::TaRoom)
    };
    bstrref::outputs(&irs, extra)
        .map(|outs| {
            outs.into_iter()
                .map(|k| (k, room(k).unwrap_or(Arg::BstrOut)))
                .collect()
        })
        .or_else(|| intout::outputs(c, named, extra))
        .or_else(|| sized::outputs(named, extra))
        .unwrap_or_default()
}

/// The parameters and result of a pair, or why no template takes them.
fn signature<'a>(
    c: &'a Def,
    proto: &'a Proto,
    rust: &'a Def,
    structs: &'a StructArgs,
) -> Result<Signature<'a>, String> {
    let c_params = printf::c_params(&c.params, &proto.params);
    let named: Vec<(&str, &str)> = c_params
        .iter()
        .map(|((n, _), ir)| (n.as_str(), *ir))
        .collect();
    let parents = named.iter().filter(|(n, _)| PARENTS.contains(n)).count();
    let missing = named.iter().filter(|p| untaken(c, **p).is_some()).count();
    let (host, r_params) = host_params(rust);
    dropped::check(c, &named, r_params)?;
    let cursors = cursor::count(&c_params, r_params);
    let extra = (c_params.len() + cursors).saturating_sub(r_params.len() + missing);
    let outs = outputs(c, &named, extra);
    if c_params.len() + cursors != r_params.len() + missing + outs.len() {
        return Err(format!(
            "parameter lists differ: C has {}, Rust has {}",
            c_params.len() - missing,
            r_params.len()
        ));
    }
    let module = rust.name.rsplit('.').nth(1).unwrap_or_default();
    let root = rust.name.split('.').next().unwrap_or_default();
    let mut params = Vec::new();
    let mut r_iter = r_params.iter();
    for (k, ((n, ct), ir)) in c_params.iter().enumerate() {
        let out = outs.iter().find(|(o, _)| *o == k).map(|(_, arg)| *arg);
        let fixed = out.or_else(|| untaken(c, (n, ir)));
        if let Some(arg) = fixed {
            params.push(Param {
                name: n,
                lean: ct,
                ir,
                rust: "",
                arg,
                backend: None,
            });
            continue;
        }
        let Some((rn, rt)) = r_iter.next() else {
            break;
        };
        let (rt, arg) = rust_arg((ct, ir), (rt, root), &mut r_iter, structs)?;
        let arg = inplace::arg(c, n, arg);
        // The Rust side matches on the field that holds the backend's
        // state, itself or through a function of its module that does:
        // the C side then reads the backend's own record.
        let backend = match arg {
            Arg::Struct(s) => s.backends.get(module).filter(|b| {
                let (body, field) = (&rust.body, &b.field);
                body.contains(&format!("match {rn}.{field} with"))
                    || body.contains(&format!("core.mem.replace {rn}.{field} "))
                    || b.matchers.iter().any(|f| calls_with(body, f, rn))
            }),
            _ => None,
        };
        params.push(Param {
            name: printf::param_name(&arg, n),
            lean: ct,
            ir,
            rust: rt,
            arg,
            backend,
        });
    }
    sized::pair(&mut params);
    taroom::check(&params)?;
    let c_ret = c.ret.strip_prefix("M ").unwrap_or(&c.ret);
    let r_ret = unparen(rust.ret.strip_prefix("Result ").unwrap_or(&rust.ret));
    let parts = results((c_ret, &proto.ret), r_ret, host.is_some(), &params, structs)?;
    let back = given_back(&params, &parts.backs)?;
    let result = match parts.result {
        Res::OptBstr(_) => {
            Res::OptBstr(returned_argument(c, &params).or_else(|| stolen::compared(c, &params)))
        }
        Res::OptMoved(_) => Res::OptMoved(Some(cstr_views::moved_from(
            c,
            params.iter().filter(|p| p.arg == Arg::CStr).map(|p| p.name),
        )?)),
        // A string of the C side's own, too: no position in an argument.
        Res::CTail if cstr_views::returns_literal(c) => Res::CBytes,
        r => r,
    };
    if result == Res::CTail {
        cstr_views::one_string(params.iter().map(|p| p.arg == Arg::CStr))?;
    }
    let checked = check_back(c, &params, &back, parts.carried.map(|(k, _)| k))?;
    let sometimes = bstrref::sometimes(&checked, &params, result)?;
    check_alloc(result, parents > 0)
        .map_err(|why| why.replace("RESULT", &format!("`{}` ↔ `{r_ret}`", proto.ret)))?;
    Ok(Signature {
        params,
        result,
        leading_result: parts.leading,
        back,
        errno: false,
        leaves: Leaves::of(c),
        host,
        world: parts.world,
        sometimes,
        carried: parts.carried,
    })
}

/// The parts of the port's result against the C side's.
struct Results<'a> {
    /// The C side's result against the first part.
    result: Res<'a>,
    /// The port's result leads with a part for the C side's.
    leading: bool,
    /// The parts after it, each a parameter given back.
    backs: Vec<&'a str>,
    /// Where the world after the call is, among the parts: no part of the
    /// C side's result.
    world: Option<usize>,
    /// The parameter the port carries in its first part with the C side's
    /// truth value (`truthout`).
    carried: Carried,
}

/// The parts of the port's result `r_ret` against the C side's result
/// (its Lean type and its C type); `host` says that the port takes the
/// world, which it then returns among them.
fn results<'a>(
    (c_ret, ir): (&str, &str),
    r_ret: &'a str,
    host: bool,
    params: &[Param<'a>],
    structs: &'a StructArgs,
) -> Result<Results<'a>, String> {
    let mut parts = components(r_ret);
    let world = host.then(|| parts.iter().position(|p| *p == "H")).flatten();
    if let Some(w) = world {
        parts.remove(w);
    }
    let carried = parts
        .first()
        .and_then(|first| truthout::carried(c_ret, first, params));
    let (result, leading, backs) = match parts.split_first() {
        None if c_ret == "Unit" && world.is_some() => (Res::Unit, false, &parts[..]),
        Some(_) if c_ret == "Unit" && r_ret != "Unit" => (Res::Unit, false, &parts[..]),
        Some((_, later)) if carried.is_some() => (Res::Carried, true, later),
        Some((first, later)) => (res(c_ret, ir, first, structs)?, true, later),
        None => return Err(format!("result `{ir}` ↔ `{r_ret}`")),
    };
    Ok(Results {
        result,
        leading,
        backs: backs.to_vec(),
        world,
        carried,
    })
}

/// The parameter whose value the port returns with the C side's truth
/// value, by its index, and how (`truthout`).
type Carried = Option<(usize, truthout::Carry)>;

/// The `struct bstr` argument `c` returns as it came, if it returns one:
/// a load of the argument's stack slot, which `c` stores only once, when
/// it copies the argument there.
fn returned_argument<'a>(c: &Def, params: &[Param<'a>]) -> Option<&'a str> {
    let lines: Vec<&str> = c.body.lines().map(str::trim).collect();
    let returned: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("return "))
        .collect();
    params
        .iter()
        .filter(|p| p.arg == Arg::Bstr)
        .map(|p| p.name)
        .find(|n| {
            let slot = format!("{n}_p");
            let load = format!("Mem.loadAgg {slot} 16 8");
            let stores = lines
                .iter()
                .filter(|l| {
                    l.contains(&format!("Mem.storeAgg {slot} "))
                        || l.contains(&format!("Mem.store {slot} "))
                })
                .count();
            stores <= 1
                && lines.iter().any(|l| {
                    l.strip_prefix("let ")
                        .and_then(|r| r.split_once(" ← "))
                        .is_some_and(|(var, value)| {
                            let var = var.split(" :").next().unwrap_or(var).trim();
                            value.trim() == load && returned.contains(&var)
                        })
                })
        })
}

/// Fails where an allocation has no frame: a struct result the C side
/// does not allocate under a parent (`RESULT` stands for the two types).
/// A function that allocates under a parent and also writes through a
/// pointer has the frame `Equiv.GrownIn` of the regions it writes, and
/// one that may also replace a ring `Equiv.Rebuffered` (`rebuffer`).
fn check_alloc(result: Res<'_>, parent: bool) -> Result<(), String> {
    if !parent && matches!(result, Res::Struct(_)) {
        return Err(
            "result RESULT: a struct the C side does not allocate under a parent".to_owned(),
        );
    }
    Ok(())
}

/// The Rust type the C parameter `(ct, ir)` is held as, against the Rust
/// parameter of type `rt`, and its kind. A cursor is held as the position
/// after the bytes, which it takes from `rest`.
fn rust_arg<'a>(
    (ct, ir): (&'a str, &'a str),
    (rt, root): (&'a str, &'a str),
    rest: &mut std::slice::Iter<'a, (String, String)>,
    structs: &'a StructArgs,
) -> Result<(&'a str, Arg<'a>), String> {
    if let Some(a) = printf::arg(ct, ir, rt, root) {
        return Ok((rt, a));
    }
    if let Some(a) = dropped::logger(ct, ir, rt, root) {
        return Ok((rt, a));
    }
    match cursor::position(ct, ir, rt, rest) {
        Some(pos) => Ok((pos?, Arg::Cursor)),
        None => Ok((rt, arg(ct, ir, rt, structs)?)),
    }
}

/// What each template that writes through a pointer asks of the C body
/// and of the parameters the port gives back (`back`, their indices) or
/// carries in its result (`carried`).
fn check_back(
    c: &Def,
    params: &[Param<'_>],
    back: &[usize],
    carried: Option<usize>,
) -> Result<Vec<(usize, bstrref::When)>, String> {
    byref::check_given_back(params, back)?;
    let given: Vec<usize> = back.iter().copied().chain(carried).collect();
    bstrref::check_given_back(params, &given)?;
    cursor::check_given_back(params, back)?;
    tabuf::check_given_back(params, back)?;
    inplace::check_given_back(params, back)?;
    intout::check_given_back(params, back)?;
    viewpos::check_given_back(params, back)?;
    columns::check_given_back(params, back)?;
    if let Some(out) = carried
        .and_then(|k| params.get(k))
        .filter(|p| p.arg == Arg::BstrOut)
    {
        truthout::check_on_true(&c.body, out.name)?;
    }
    bstrref::check_outputs(&c.body, params, carried)
}

/// The parameters the Rust side gives back as `backs`: for each, in
/// order, the next parameter of its type that the C side may write
/// through, or a struct the C side takes through a `const` pointer
/// (`read_only`); or why they cannot be told apart.
fn given_back(params: &[Param<'_>], backs: &[&str]) -> Result<Vec<usize>, String> {
    let can = |p: &Param<'_>, ty: &str| {
        (matches!(p.arg, Arg::Struct(_) | Arg::Buffer | Arg::CStr)
            && writable(p.ir)
            && p.rust == ty)
            || byref::back_type(p) == Some(ty)
            || bstrref::back_type(p) == Some(ty)
            || cursor::back_type(p) == Some(ty)
            || tabuf::back_type(p) == Some(ty)
            || inplace::back_type(p) == Some(ty)
            || viewpos::back_type(p) == Some(ty)
            || columns::back_type(p) == Some(ty)
            || intout::comes_back_as(p, ty)
            || (read_only(p) && p.rust == ty)
    };
    let mut out = Vec::new();
    let mut from = 0;
    for b in backs {
        let candidates = params.iter().filter(|p| can(p, b)).count();
        if candidates > backs.iter().filter(|x| *x == b).count() {
            return Err(format!(
                "output through a pointer: which `{b}` parameter the port gives back is ambiguous"
            ));
        }
        let k = (from..params.len())
            .find(|&k| params.get(k).is_some_and(|p| can(p, b)))
            .ok_or_else(|| {
                format!(
                    "output through a pointer: Rust returns `{b}`, which no parameter gives back"
                )
            })?;
        out.push(k);
        from = k + 1;
    }
    Ok(out)
}

/// What the two sides read besides their arguments, of which the statement
/// assumes something.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct Reads<'a> {
    /// The definition that builds the static objects (the selection's
    /// `Statics.init`), when the C side reads objects with static storage:
    /// the memory must then hold them as it leaves them.
    pub(crate) statics: Option<&'a str>,
    /// The C side takes `[Adjacency]`: the theorem then takes one too, so
    /// it holds for every answer the layout may give.
    pub(crate) adjacency: bool,
    /// The C side reaches `errno`, which the port keeps in its outside
    /// world ([`errno::kept`]).
    pub(crate) errno: bool,
}

/// The statement for one pair that does not reach `errno`.
#[cfg(test)]
pub(crate) fn statement(
    thm: &str,
    c: &Def,
    proto: &Proto,
    rust: &Def,
    statics: Option<&str>,
    adjacency: bool,
    structs: &StructArgs,
) -> Result<Statement, String> {
    let reads = Reads {
        statics,
        adjacency,
        errno: false,
    };
    statement_of(thm, (c, proto, rust), reads, structs)
}

/// The statement for one pair, or why there is none. Its proof is
/// `TACTIC`, which the runner replaces.
///
/// `structs` relates the C structs the C side takes pointers to and the
/// Rust structs the Rust side takes.
pub(crate) fn statement_of(
    thm: &str,
    (c, proto, rust): (&Def, &Proto, &Def),
    reads: Reads<'_>,
    structs: &StructArgs,
) -> Result<Statement, String> {
    let Reads {
        statics, adjacency, ..
    } = reads;
    let mut sig = signature(c, proto, rust, structs)?;
    sig.errno = reads.errno;
    let params = &sig.params;
    let takes: Vec<Takes> = params.iter().filter_map(|p| p.backend?.takes).collect();
    let mut binders = head_binders(sig.host.as_deref(), &takes);
    binders.push_str(if adjacency {
        "[Achates.Adjacency] (m : Achates.Mem)"
    } else {
        "(m : Achates.Mem)"
    });
    let mut c_args = String::new();
    let mut r_args = String::from(sig.host.as_ref().map_or("", |_| " inst h"));
    let mut pre = Vec::new();
    let mut kinds = Vec::new();
    if let Some(init) = statics {
        let _ = write!(binders, " (h_statics : Equiv.StaticsReady {init} m)");
        pre.push(format!(
            "the memory holds the static objects as `{init}` leaves them"
        ));
    }
    for p in params {
        let (binder, r_arg, kind, why) = param_text(p);
        let _ = write!(c_args, " {}", p.name);
        let _ = write!(binders, " {binder}");
        if !r_arg.is_empty() {
            let _ = write!(r_args, " {r_arg}");
        }
        pre.extend(why);
        kinds.push(kind);
    }
    let call = format!("({}{r_args})", rust.name);
    let root = rust.name.split('.').next().unwrap_or_default();
    let carried = sig.carried.map(|(k, _)| k);
    for (binder, why) in lengths::lengths(params)?
        .into_iter()
        .chain(apart::apartness(params, &sig.back, carried)?)
        .chain(short::sizes(c, params, sig.result))
        .chain(parents::held(c))
        .chain(short::moved(c, sig.result))
        .chain(rooms(&sig, &call))
        .chain(draws::held(c, params, &call))
        .chain(sized::named(c, params))
        .chain(printf::modelled(params)?)
        .chain(heaps(params, statics))
        .chain(truthout::held(params, &sig.back, sig.carried))
        .chain(apart::errno_word((c, root), &sig, statics)?)
    {
        let _ = write!(binders, " {binder}");
        pre.push(why);
    }
    let (rel, res_kind) = results::text(&sig);
    kinds.sort_unstable();
    kinds.dedup();
    let arg_kinds = if kinds.is_empty() {
        "no".to_owned()
    } else {
        kinds.join(" and ")
    };
    let world = sig.host.as_ref().map_or("", |_| WORLD);
    let shape = format!("{arg_kinds} arguments{world}, {res_kind}");
    let text = format!(
        "/-- `{}` and `{}`. Shape: {shape}. -/\ntheorem {thm} {binders} :\n    \
         Equiv.Equal (fun r m' y => {rel})\n      \
         (fun fuel => {} fuel{c_args}) m\n      {call} := by\n  TACTIC\n",
        c.name, rust.name, c.name
    );
    Ok(Statement {
        shape,
        text,
        preconditions: pre,
        bstr_arg: params
            .iter()
            .any(|p| matches!(p.arg, Arg::Bstr | Arg::BstrBytes)),
        cstr_arg: params.iter().any(|p| p.arg == Arg::CStr),
        byte_arg: matches!(params.as_slice(), [p] if matches!(p.arg, Arg::Scalar(_))
            && matches!(p.lean, "I8" | "U8"))
            && !matches!(sig.result, Res::Bstr),
        relations: params
            .iter()
            .flat_map(|p| match p.arg {
                Arg::Struct(s) => {
                    let mut names = vec![s.rel.clone(), s.apart.clone()];
                    names.extend(
                        p.backend
                            .iter()
                            .flat_map(|b| std::iter::once(b.pred.clone()).chain(b.rel.clone())),
                    );
                    names
                }
                _ => vec![],
            })
            .chain(result_relations(sig.result))
            .collect(),
        result_struct: result_struct(sig.result),
        passed: params.iter().map(passed).collect(),
        back: sig.back.clone(),
    })
}

/// How the parameter `p` passes, by its name.
fn passed(p: &Param<'_>) -> (String, Passed) {
    let how = match p.arg {
        Arg::Scalar(_) => Passed::Scalar,
        Arg::Bstr => Passed::Bstr,
        Arg::BstrBytes => Passed::BstrBytes,
        Arg::CStr => Passed::CStr,
        Arg::Buffer => Passed::Buffer,
        Arg::Struct(_) | Arg::ScalarRef(_) => Passed::Struct,
        Arg::Parent => Passed::Parent,
        Arg::BstrRef => Passed::BstrRef,
        Arg::BstrOut => Passed::BstrOut,
        Arg::BstrRead => Passed::BstrRead,
        Arg::Entry(_) => Passed::Entry,
        Arg::Cursor => Passed::Cursor,
        Arg::TaBstr | Arg::TaRoom => Passed::TaBstr,
        Arg::Size => Passed::Size,
        Arg::Bytes => Passed::Bytes,
        Arg::Count(_) => Passed::Count,
        Arg::StrList => Passed::StrList,
        Arg::OptStr => Passed::OptStr,
        Arg::VaList(_) => Passed::VaList,
        Arg::VaArgs(_) => Passed::VaArgs,
        Arg::Dropped | Arg::NoParent | Arg::Logger(_) => Passed::Dropped,
        Arg::IntOut(_) => Passed::IntOut,
        Arg::ViewPos => Passed::ViewPos,
        Arg::Columns => Passed::Columns,
    };
    (p.name.to_owned(), how)
}

/// The relation of a struct result the C side allocates, if it is one.
fn result_struct(result: Res<'_>) -> Option<String> {
    match result {
        Res::Struct(s) => Some(s.rel.clone()),
        _ => None,
    }
}

/// The relations of a struct result: of one the C side allocates, its own
/// apartness among them, or of one it returns by value.
fn result_relations(result: Res<'_>) -> Vec<String> {
    match result {
        Res::Struct(s) => std::iter::once(s.rel.clone())
            .chain(s.own.clone())
            .collect(),
        Res::Value(s) => vec![s.rel.clone()],
        _ => Vec::new(),
    }
}

/// A parameter's binders, the Rust argument it gives, the kind of its
/// argument for the shape, and the hypothesis it adds, in words.
fn param_text(p: &Param<'_>) -> (String, String, &'static str, Option<String>) {
    let (n, ir) = (p.name, p.ir);
    match p.arg {
        // The C model's integers are Achates's; its `_Bool` is Lean's.
        Arg::Scalar(conv) => (
            if p.lean == "Bool" {
                format!("({n} : Bool)")
            } else {
                format!("({n} : Achates.{})", p.lean)
            },
            apply(conv, n),
            "scalar",
            None,
        ),
        Arg::Bstr => (
            bstr_binders(n, p.rust),
            format!("s_{n}"),
            "bstr",
            Some(format!(
                "`{n}` (`{ir}`) is a view of `s_{n}`: its start is an object pointer to live memory holding those bytes"
            )),
        ),
        Arg::CStr => (
            format!(
                "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.IsCStr m {n} s_{n})"
            ),
            format!("s_{n}"),
            "C string",
            Some(format!(
                "`{n}` (`{ir}`) points to live memory holding the bytes of `s_{n}` and then a NUL"
            )),
        ),
        Arg::Buffer => (
            format!(
                "({n} : Achates.Ptr) (s_{n} : Aeneas.Std.Slice Aeneas.Std.U8) (h_{n} : Equiv.Region m {n} s_{n}.val)"
            ),
            format!("s_{n}"),
            "buffer",
            Some(format!(
                "`{n}` (`{ir}`) points to live memory holding the bytes of `s_{n}`, each of them written"
            )),
        ),
        Arg::Struct(s) => {
            let mut binder = format!(
                "({n} : Achates.Ptr) (v_{n} : {}) (h_{n} : {} m {n} v_{n})",
                s.rust, s.rel
            );
            let mut why = format!(
                "`{n}` (`{ir}`) points to a struct whose members hold the fields of `v_{n}`, as `{}` relates them",
                s.rel
            );
            if let Some(b) = p.backend {
                let arg = b.takes.map(|t| format!(" {}", t.arg())).unwrap_or_default();
                let _ = write!(binder, " (h_{n}_backend : {}{arg} m {n} v_{n})", b.pred);
                let _ = write!(
                    why,
                    "{RUNS_ON}: its state is related to the port's as `{}` says",
                    b.pred
                );
            }
            (binder, format!("v_{n}"), "struct pointer", Some(why))
        }
        Arg::Parent => (
            format!("({n} : Achates.Ptr) (h_{n} : Equiv.TallocParent m {n})"),
            String::new(),
            "talloc parent",
            Some(format!(
                "`{n}` is NULL or the start of a live talloc allocation: the parents talloc accepts"
            )),
        ),
        Arg::ScalarRef(ty) => byref::param_text(p, ty),
        Arg::BstrRef | Arg::BstrOut | Arg::BstrRead => bstrref::param_text(p),
        Arg::Entry(t) => entry::param_text(p, t),
        Arg::Cursor => cursor::param_text(p),
        Arg::TaBstr => tabuf::param_text(p),
        Arg::BstrBytes => inplace::param_text(p),
        Arg::TaRoom | Arg::Size => taroom::param_text(p),
        Arg::Bytes | Arg::Count(_) => sized::param_text(p),
        Arg::Dropped | Arg::NoParent | Arg::Logger(_) => dropped::param_text(p),
        Arg::IntOut(ty) => intout::param_text(p, ty),
        Arg::ViewPos => viewpos::param_text(p),
        Arg::Columns => columns::param_text(p),
        Arg::StrList => strlist::param_text(p),
        Arg::OptStr => optstr::param_text(p),
        Arg::VaList(_) | Arg::VaArgs(_) => printf::param_text(p),
    }
}

/// For a function that allocates, that each slice is shorter than
/// `Equiv.allocBound`: the C model refuses an allocation of 64 MiB or
/// more, which no Rust result agrees with. Where only its result says that
/// it does (`results::owned`), a slice the C side never reads has no
/// bound. Nor have bytes with their count (`Arg::Bytes`), which the C side
/// hands to a library and copies nowhere.
fn small(c: &Def, params: &[Param<'_>], result: Res<'_>) -> Vec<(String, String)> {
    let allocates = params
        .iter()
        .any(|p| matches!(p.arg, Arg::Parent | Arg::TaBstr));
    if !allocates && !results::owned(result) {
        return Vec::new();
    }
    params
        .iter()
        .filter(|p| allocates || !dropped::copied_only(c, p.name))
        .filter_map(|p| match p.arg {
            Arg::TaBstr => Some(tabuf::small(p)),
            Arg::TaRoom | Arg::Size => Some(taroom::small(p)),
            Arg::Bstr | Arg::CStr | Arg::Buffer => Some((
                format!("(h_{0}_small : s_{0}.length < Equiv.allocBound)", p.name),
                format!(
                    "`s_{}` is shorter than 1 MiB: the C model refuses to allocate 64 MiB or more",
                    p.name
                ),
            )),
            _ => None,
        })
        .collect()
}

/// For each talloc buffer, where the C side reads static objects, that
/// the buffer's `struct bstr` is not one of them (`tabuf::heap`); and the
/// same for a `struct bstr` the C side writes through a pointer beside
/// one, which it may write before it grows the buffer
/// (`Equiv.St.regrow_store`). The same for an integer the C side writes
/// through a pointer (`intout::heap`).
fn heaps(params: &[Param<'_>], statics: Option<&str>) -> Vec<(String, String)> {
    let Some(init) = statics else {
        return Vec::new();
    };
    let buffer = |p: &Param<'_>| matches!(p.arg, Arg::TaBstr | Arg::TaRoom);
    let beside = params.iter().any(buffer);
    params
        .iter()
        .filter_map(|p| match p.arg {
            Arg::IntOut(_) => Some(intout::heap(p, init)),
            Arg::BstrRef if beside => Some(tabuf::heap(p, init)),
            _ => buffer(p).then(|| tabuf::heap(p, init)),
        })
        .collect()
}

/// For each talloc buffer given back, that the vector the port gives
/// back for it is short (`tabuf::room`): `call` is the Rust call.
fn rooms(sig: &Signature<'_>, call: &str) -> Vec<(String, String)> {
    sig.back
        .iter()
        .enumerate()
        .filter_map(|(j, &k)| {
            let p = sig.params.get(k).filter(|p| p.arg == Arg::TaBstr)?;
            Some(tabuf::room(p, call, &results::back_part(sig, j)))
        })
        .collect()
}

/// The binders of a `bstr` argument `n`: the bytes it is a view of, as
/// the port takes them, and `IsBstr` of their slice (a `Vec` wraps one).
fn bstr_binders(n: &str, rust: &str) -> String {
    let (ty, slice) = if rust.starts_with("alloc.vec.Vec") {
        ("(Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)", ".slice")
    } else {
        ("(Aeneas.Std.Slice Aeneas.Std.U8)", "")
    };
    format!("({n} : Achates.Agg) (s_{n} : {ty}) (h_{n} : Equiv.IsBstr m {n} s_{n}{slice})")
}

#[cfg(test)]
#[path = "shape_tests.rs"]
mod tests;
