//! Theorems by block ownership, for the functions over a struct that owns a
//! ring buffer ([`ring`](super::ring)) and a backend: `struct stream`'s
//! reads and seeks.
//!
//! The other templates relate a struct at one address and frame what the C
//! side writes by byte ranges. A read through the ring may replace the ring,
//! and its backend may read streams it wraps, each with a ring of its own.
//! Here the relation (`Tree`, hand-written in the selection's proofs
//! library) lists the blocks a stream and all it wraps own, the memory
//! after is framed by those blocks (`After`), a caller's buffer is outside
//! them, and the contracts of the backends' functions (`AllFill` and its
//! like) have the form of these theorems themselves.
//!
//! [`Shape::of`] says which functions take this form and by which script,
//! from the two definitions; [`Form::statement`] writes the statement and
//! [`Form::script`] the proof. The proof engine (`tree_run`) runs both
//! sides at once.

use std::fmt::Write as _;

use super::lean::Def;
use super::ring::Ring;
use super::seen;

/// The hand-written modules of the relation and of the proof engine, in the
/// selection's proofs library, each importing those before it.
pub(crate) const MODULES: [&str; 21] = [
    "Tree",
    "TreeSteps",
    "TreeCalls",
    "TreeFill",
    "TreeFuel",
    "TreeRead",
    "TreeCallee",
    "TreeSeek",
    "TreeReads",
    "TreeLocals",
    "TreeRun",
    "TreeSize",
    "TreeInner",
    "TreeConcat",
    "TreeWrap",
    "TreeLeaf",
    "TreeFile",
    "TreeTable",
    "TreeWhole",
    "TreeGather",
    "TreeChange",
];

/// The files of `equiv/Equiv/` those modules use and no other template does.
pub(crate) const FILES: [&str; 11] = [
    "Equiv/AllocRoom.lean",
    "Equiv/HostSeen.lean",
    "Equiv/HostSeenMore.lean",
    "Equiv/Image.lean",
    "Equiv/ImageOmega.lean",
    "Equiv/ImageWide.lean",
    "Equiv/Inward.lean",
    "Equiv/KeepsSeen.lean",
    "Equiv/Owned.lean",
    "Equiv/ReadBuf.lean",
    "Equiv/SimSeen.lean",
];

/// The module of the proof engine, which imports those before it.
const ENGINE: &str = "TreeSize";

/// The module that runs the functions of a backend on the streams it wraps.
const WRAPPER: &str = "TreeWrap";

/// The one that runs such a function which changes the bytes it read.
const CHANGER: &str = "TreeChange";

/// The module of the proof engine of a backend's function that reads from
/// outside.
const LEAF: &str = "TreeLeaf";

/// The module of the proof engine of a backend's function that reads again
/// and has a local of its own.
const RETRY: &str = "TreeFile";

/// The one a proof imports whose function looks its first bytes up in a
/// static table.
const TABLE: &str = "TreeTable";

/// The one a proof imports whose function reads into an allocation of its
/// own and returns it.
const WHOLE: &str = "TreeGather";

/// What the theorem's file opens before the theorem.
pub(crate) const OPEN: &str = "open Achates Equiv Equiv.TreeTactic Equiv.SimTactic\n";

/// The members of the struct that point to a backend's functions, by the
/// name the contracts use: the type of its functions, the hypothesis, its
/// predicate, and how a function of the variant `V` is written.
const CONTRACTS: [(&str, &str, &str, &str); 4] = [
    ("fill_buffer", "FillFns", "h_fill", "AllFill"),
    ("seek", "SeekFns", "h_seek", "AllSeek"),
    ("get_size", "SizeFns", "h_size", "AllSize"),
    ("write_buffer", "WriteFns", "h_write", "AllWrite"),
];

/// The bound a theorem puts on the size a caller asks the ring for, so that
/// the C model can allocate it (`Equiv.RingAsk`).
const ASK: &str = "2 ^ 24";

/// How the proof goes, by what the C function does.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Shape {
    /// Copies out of the ring into a caller's buffer, and calls nothing.
    Copy,
    /// Frees the ring and allocates another.
    Replace,
    /// Calls the backend's `fill_buffer` on a caller's buffer. The port
    /// hands it the stream without its ring.
    Fill,
    /// Replaces the ring if need be and fills it.
    Grow,
    /// No loop: any number of tests, member accesses and calls.
    Steps,
    /// One loop whose rounds make the ring fuller.
    Fuller,
    /// One loop that counts a parameter down as it takes bytes out of the
    /// ring.
    Skips,
    /// One loop that reads into a caller's buffer, piece by piece.
    Reads,
    /// One loop that writes a caller's bytes, piece by piece.
    Writes,
    /// No loop, and a local of one byte that a callee fills.
    Byte,
    /// A backend's function that hands the call on to the stream it wraps.
    Passes,
    /// Such a read, whose bytes another function then changes where the
    /// caller has them.
    Changes,
    /// A backend's read of streams strung together: one loop that goes on to
    /// the next stream where one has ended.
    Strung,
    /// A backend's seek in streams strung together: one loop that finds the
    /// stream.
    Finds,
    /// A backend's read that hands the caller's buffer to a function outside.
    Leaf,
    /// Such a read, tried a number of times: one loop.
    Retries,
    /// A look at the stream's first bytes, in a local, and one loop over a
    /// static table of strings for one that they start with.
    Looks,
    /// One loop that reads into a talloc allocation, which it grows, and
    /// which the function returns.
    Gathers,
}

/// The member of the struct that points to a backend's function, and the
/// variant of that member's type that stands for the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Backend {
    pub(crate) member: String,
    pub(crate) variant: String,
    /// Its stream wraps others, and the function calls theirs.
    pub(crate) wraps: bool,
}

/// One C function as this form takes it.
pub(crate) struct Form<'a> {
    pub(crate) thm: &'a str,
    pub(crate) c: &'a Def,
    pub(crate) r: &'a Def,
    pub(crate) shape: Shape,
    /// The Lean namespace of the port, and the full name of the port's struct.
    pub(crate) root: &'a str,
    /// The initial memory of the C side's statics.
    pub(crate) init: String,
    /// The values of the C definition's instance binders, in order.
    pub(crate) values: Vec<Value>,
    /// The parameter whose value the ring is asked for, if a caller's is.
    pub(crate) ask: Option<String>,
    /// Of which backend it is, if a stream's member points to it.
    pub(crate) backend: Option<Backend>,
    /// The theorem is about a world that goes on between calls ([`seen`]).
    pub(crate) seen: bool,
}

/// The value of one instance binder.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Value {
    /// The function a backend's member of that name points to for the
    /// variant.
    Backend(String, String),
    /// An emitted definition, as the statement writes it.
    Given(String),
    /// Left to the theorem's own binder: the class, and its contract.
    Taken(String, Option<String>),
}

/// What the choice of a [`Shape`] looks at besides the C definition.
pub(crate) struct Around<'a> {
    pub(crate) ring: &'a Ring,
    /// The struct's members of backends' functions the C function calls
    /// through itself.
    pub(crate) members: &'a [&'a str],
    /// It calls a function of the shape [`Shape::Fill`].
    pub(crate) fills: bool,
    /// The backend's function it is, if it is one.
    pub(crate) backend: Option<&'a Backend>,
}

impl Backend {
    /// The shape of its function `c`, which has a loop if `loops`.
    fn shape(&self, c: &Def, loops: bool) -> Shape {
        match (self.wraps, loops) {
            (true, false) if handings(c) > 1 => Shape::Changes,
            (true, false) => Shape::Passes,
            (true, true) if self.member == "seek" => Shape::Finds,
            (true, true) => Shape::Strung,
            (false, false) => Shape::Leaf,
            (false, true) => Shape::Retries,
        }
    }
}

/// The first shape whose test holds.
fn first(tests: &[(bool, Shape)]) -> Option<Shape> {
    tests.iter().find(|(holds, _)| *holds).map(|(_, s)| *s)
}

impl Shape {
    pub(crate) fn of(c: &Def, around: &Around<'_>) -> Self {
        let loops = c.body.contains("Fuel.mk fuel");
        if let Some(b) = around.backend {
            return b.shape(c, loops);
        }
        Self::by_act(c, around, loops).unwrap_or_else(|| {
            if loops {
                Self::looped(c)
            } else if c.body.contains("Mem.alloca 1 1\n") {
                Self::Byte
            } else {
                Self::Steps
            }
        })
    }

    /// The shape of a function that works on the ring's bytes itself, calls
    /// a backend's function, or fills the ring.
    fn by_act(c: &Def, around: &Around<'_>, loops: bool) -> Option<Self> {
        let replacer = around.ring.replacer;
        let through = |m: &str| around.members.contains(&m);
        let acts = [
            (c.name.ends_with(&format!(".{replacer}")), Self::Replace),
            (c.body.contains("Libc.memcpy"), Self::Copy),
            (through("write_buffer") && loops, Self::Writes),
            (through("fill_buffer"), Self::Fill),
            (around.fills && calls(c, replacer), Self::Grow),
        ];
        first(&acts)
    }

    /// The shape of any other function with a loop, by what the loop is
    /// over.
    fn looped(c: &Def) -> Self {
        let pointers = c.params.iter().filter(|(_, t)| t == "Ptr").count();
        let counted = |(n, _): &(String, String)| c.body.contains(&format!("{n}_v := "));
        let has = |text: &str| c.body.contains(text);
        let loops = [
            (
                has("Talloc.ta_xrealloc_size ") && c.ret.trim() == "M Agg",
                Self::Gathers,
            ),
            (has("Mem.alloca ") && has("Ptr.add Statics."), Self::Looks),
            (pointers >= 2, Self::Reads),
            (c.params.iter().any(counted), Self::Skips),
        ];
        first(&loops).unwrap_or(Self::Fuller)
    }

    /// The proof after the numbers are written as images, with the names a
    /// theorem's own take: `PORT` the Rust function, `INIT` the statics'
    /// initial memory, `ROOT` the port's namespace, `BUF` the caller's buffer, `NUM1` and
    /// `NUM2` the first two numbers. None for the proof that runs both sides from end
    /// to end. What only the proof for a world that goes on has is marked
    /// ([`seen::resolve`]).
    const fn text(self) -> Option<&'static str> {
        match self {
            Self::Copy => Some(include_str!("owned/copy.lean")),
            Self::Replace => Some(include_str!("owned/replace.lean")),
            Self::Fill => Some(include_str!("owned/fill.lean")),
            Self::Grow => Some(include_str!("owned/grow.lean")),
            Self::Fuller => Some(include_str!("owned/fuller.lean")),
            Self::Skips => Some(include_str!("owned/skip.lean")),
            Self::Reads => Some(include_str!("owned/read.lean")),
            Self::Byte => Some(include_str!("owned/byte.lean")),
            Self::Writes => Some(include_str!("owned/write.lean")),
            Self::Passes => Some(include_str!("owned/pass.lean")),
            Self::Changes => Some(include_str!("owned/change.lean")),
            Self::Strung => Some(include_str!("owned/strung.lean")),
            Self::Finds => Some(include_str!("owned/find.lean")),
            Self::Leaf => Some(include_str!("owned/leaf.lean")),
            Self::Retries => Some(include_str!("owned/retry.lean")),
            Self::Looks => Some(include_str!("owned/look.lean")),
            Self::Gathers => Some(include_str!("owned/gather.lean")),
            Self::Steps => None,
        }
    }

    /// Whether a proof of this shape is the run of both sides, whose steps go
    /// by what is known of the world, so that its text marks nothing.
    const fn runs(self) -> bool {
        matches!(self, Self::Steps | Self::Passes | Self::Leaf)
    }

    /// In words, for the report.
    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::Copy => "stream by its blocks, bytes out of the ring",
            Self::Replace => "stream by its blocks, a new ring",
            Self::Fill => "stream by its blocks without the ring, a backend's read",
            Self::Grow => "stream by its blocks, the ring filled",
            Self::Steps => "stream by its blocks",
            Self::Fuller => "stream by its blocks, a loop that fills the ring",
            Self::Skips => "stream by its blocks, a loop that empties the ring",
            Self::Reads => "stream by its blocks, a loop into a caller's buffer",
            Self::Writes => "stream by its blocks, a loop over a caller's bytes",
            Self::Byte => "stream by its blocks, a local of one byte",
            Self::Passes => "stream by its blocks, a call on the stream it wraps",
            Self::Changes => "stream by its blocks, a read of the stream it wraps, then changed",
            Self::Strung => "stream by its blocks, a read of the streams it wraps",
            Self::Finds => "stream by its blocks, a seek in the streams it wraps",
            Self::Leaf => "stream by its blocks, a read from outside",
            Self::Retries => "stream by its blocks, a loop that reads from outside",
            Self::Looks => "stream by its blocks, a loop over a static table",
            Self::Gathers => "stream by its blocks, a loop into an allocation it returns",
        }
    }
}

impl Shape {
    /// The module of the proof engine that a proof of this shape imports.
    pub(crate) const fn engine(self) -> &'static str {
        match self {
            Self::Changes => CHANGER,
            Self::Passes | Self::Strung | Self::Finds => WRAPPER,
            Self::Leaf => LEAF,
            Self::Retries => RETRY,
            Self::Looks => TABLE,
            Self::Gathers => WHOLE,
            _ => ENGINE,
        }
    }
}

/// How many calls the C definition `c` hands the caller's buffer to.
fn handings(c: &Def) -> usize {
    let Some((buffer, _)) = c.params.iter().filter(|(_, t)| t == "Ptr").nth(1) else {
        return 0;
    };
    let arg = format!(" {buffer}_v ");
    c.body
        .lines()
        .filter(|l| l.contains(" fuel ") && l.contains(&arg))
        .count()
}

/// Whether the C definition `c` hands a caller's buffer to a function
/// outside the selection, whose contract says what it reads into it.
pub(crate) fn reads_outside(c: &Def) -> bool {
    let Some((buffer, _)) = c.params.iter().filter(|(_, t)| t == "Ptr").nth(1) else {
        return false;
    };
    c.body
        .lines()
        .any(|l| l.contains("Ext.") && l.contains(".call ") && l.contains(&format!(" {buffer}_v ")))
}

/// Whether the C definition `c` calls the emitted function whose own name is
/// `f`.
pub(crate) fn calls(c: &Def, f: &str) -> bool {
    c.body.contains(&format!(".{f} fuel "))
}

/// Whether the form has a value for each parameter of the port's function
/// `r`: the world, the struct, a slice of bytes or a number.
pub(crate) fn takes_only_streams(r: &Def) -> bool {
    r.params.iter().all(|(_, t)| {
        t.contains("host.Host H")
            || matches!(
                t.as_str(),
                "H" | "stream_h.Stream" | "Slice Std.U8" | "Std.I32" | "Std.I64"
            )
    })
}

/// The parameter of `c` that it hands on, as it is, as the first number of
/// the call of `f`.
pub(crate) fn handed<'a>(c: &'a Def, f: &str) -> Option<&'a str> {
    let (_, after) = c.body.split_once(&format!(".{f} fuel "))?;
    let arg = after.lines().next()?.split(' ').nth(1)?;
    let name = arg.strip_suffix("_v")?;
    c.params
        .iter()
        .find(|(n, t)| n == name && t == "I32")
        .map(|(n, _)| n.as_str())
}

/// The image of a C number of type `t` in the port, and the lemmas that
/// write it as the image of a number and take the image back.
fn image(t: &str) -> Option<(&'static str, &'static str, &'static str)> {
    match t {
        "I32" => Some(("Equiv.i32", "ex_i32", "i32_imI32")),
        "I64" => Some(("Equiv.i64", "Equiv.ex_i64", "i64_imI64")),
        _ => None,
    }
}

/// `ty` without the one pair of parentheses that is around all of it.
fn bare(ty: &str) -> &str {
    let ty = ty.trim();
    let inner = ty.strip_prefix('(').and_then(|t| t.strip_suffix(')'));
    inner
        .filter(|t| tuple(t).iter().all(|part| balanced(part)))
        .unwrap_or(ty)
}

/// Whether each parenthesis of `text` is closed after it is opened.
fn balanced(text: &str) -> bool {
    let mut open = 0_i32;
    text.chars().all(|c| {
        open += i32::from(c == '(') - i32::from(c == ')');
        open >= 0
    }) && open == 0
}

/// The members of the tuple type `ty`. One that is a tuple itself is one.
fn tuple(ty: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for part in ty.split(" × ") {
        match out.last_mut() {
            Some(open) if !balanced(open) => {
                open.push_str(" × ");
                open.push_str(part);
            }
            _ => out.push(part.to_owned()),
        }
    }
    out
}

/// The parts of the tuple a Rust function returns, each with the projection
/// that takes it from the result `y`.
pub(super) fn parts(ret: &str) -> Vec<(String, String)> {
    let ret = ret.trim();
    let inner = bare(ret.strip_prefix("Result ").unwrap_or(ret));
    let all = tuple(inner);
    let last = all.len().saturating_sub(1);
    all.iter()
        .enumerate()
        .map(|(i, t)| {
            let mut y = "y".to_owned();
            y.push_str(&".2".repeat(i));
            if i < last {
                y.push_str(".1");
            }
            (bare(t).to_owned(), y)
        })
        .collect()
}

/// A caller's buffer: its parameter, the length's, and whether the port
/// gives its bytes back.
struct Buffer<'a> {
    ptr: &'a str,
    len: &'a str,
    written: bool,
}

impl Form<'_> {
    fn numbers(&self) -> impl Iterator<Item = (&str, &str)> {
        self.c
            .params
            .iter()
            .filter(|(n, t)| n != "fuel" && image(t).is_some())
            .map(|(n, t)| (n.as_str(), t.as_str()))
    }

    /// The struct's parameter: the first.
    fn owner(&self) -> &str {
        self.c
            .params
            .iter()
            .find(|(n, _)| n != "fuel")
            .map_or("s", |(n, _)| n)
    }

    /// The talloc context the function allocates under.
    fn context(&self) -> Option<&str> {
        let mut at = self.c.params.iter().filter(|(_, t)| t == "Ptr");
        let ctx = at.nth(1).filter(|_| self.shape == Shape::Gathers)?;
        Some(&ctx.0)
    }

    fn buffer(&self) -> Option<Buffer<'_>> {
        if self.shape == Shape::Gathers {
            return None;
        }
        let at = self
            .c
            .params
            .iter()
            .skip_while(|(n, _)| n == "fuel")
            .skip(1);
        let mut at = at.skip_while(|(_, t)| t != "Ptr");
        let ptr = &at.next()?.0;
        let len = &at.next().filter(|(_, t)| t == "I32")?.0;
        let written = parts(&self.r.ret).iter().any(|(t, _)| t == "Slice Std.U8");
        Some(Buffer { ptr, len, written })
    }

    /// The hypotheses of the parameters past the struct.
    fn parameters(&self) -> String {
        let mut out = String::new();
        let own = self.owner().to_owned();
        for (n, t) in self
            .c
            .params
            .iter()
            .filter(|(n, _)| n != "fuel" && *n != own)
        {
            let ty = if t == "Ptr" {
                "Achates.Ptr".to_owned()
            } else {
                format!("Achates.{t}")
            };
            let _ = write!(out, " ({n} : {ty})");
        }
        if let Some(b) = self.buffer() {
            let (p, l) = (b.ptr, b.len);
            let _ = write!(out, " (s_buf : Aeneas.Std.Slice Aeneas.Std.U8)");
            if b.written {
                let _ = write!(
                    out,
                    " (h_buf : Host.Writable m {p} (SInt.toInt {l}).toNat 1) (h_buf_off : Outside K N {p})"
                );
            } else {
                let _ = write!(
                    out,
                    " (h_buf : Region m {p} (s_buf.val.take (SInt.toInt {l}).toNat)) \
                     (h_buf_off : ∀ b o, {p} = .obj b o → b ∉ N) (h_len : 0 ≤ SInt.toInt {l})"
                );
            }
            let _ = write!(out, " (h_buf_room : SInt.toInt {l} ≤ s_buf.length)");
            if self.backend.is_some() {
                let _ = write!(out, " (h_buf_pos : 0 < SInt.toInt {l})");
            }
        }
        if let Some(x) = self.context() {
            let _ = write!(
                out,
                " (h_parents : ParentsIn m) (h_ctx : TallocParent m {x}) \
                 (h_ctx_off : Outside K N {x}) (h_left : LeftOver inst h v_s)"
            );
        }
        if let Some(a) = &self.ask {
            let _ = write!(out, " (h_ask : SInt.toInt {a} ≤ {ASK})");
        }
        if self.shape == Shape::Replace
            && let Some((new, _)) = self.numbers().last()
        {
            let _ = write!(
                out,
                " (h_ask : SInt.toInt {new} ≤ 2 ^ 25 ∨ SInt.toInt {new} = v_s.buffer_mask.val + 1)"
            );
        }
        out
    }

    /// The binders of the callees left variables, with their contracts, and
    /// of the backends' functions.
    fn callees(&self) -> String {
        let mut out = String::new();
        for v in &self.values {
            if let Value::Taken(class, contract) = v {
                let _ = write!(out, " [{class}]");
                let own = contract.as_ref().filter(|_| !self.seen).cloned();
                let on = || contract.as_deref().and_then(seen::contract);
                if let Some(c) = own.or_else(on) {
                    let _ = write!(out, " {c}");
                }
            }
        }
        for (member, ty, h, pred) in CONTRACTS {
            if self.takes(member) {
                let _ = write!(
                    out,
                    " (c_{member} : {ty}) ({h} : {pred}{} {} wd K d inst c_{member})",
                    if self.seen { "Seen sees" } else { "" },
                    self.init
                );
            }
        }
        if self.shape == Shape::Gathers {
            let (head, most) = (self.head(), self.most());
            let _ = write!(
                out,
                " (h_alloc : v_s.allow_partial_read = true ∨ 2 ^ 26 ≤ Achates.SInt.toInt {most} + 2 → \
                 AsksRoom (fun fuel => {head}) m)"
            );
        }
        out
    }

    /// The most bytes a function that reads all of a stream may return.
    fn most(&self) -> &str {
        let most = self.c.params.iter().find(|(_, t)| t == "I32");
        most.map_or("", |(n, _)| n.as_str())
    }

    /// How deep the stream wraps others: the contracts are of those at most
    /// `d` deep, and the stream of a backend that wraps them is one more.
    fn depth(&self) -> &'static str {
        if self.backend.as_ref().is_some_and(|b| b.wraps) {
            "(d + 1)"
        } else {
            "d"
        }
    }

    /// Whether the stream comes without its ring: it is read into a caller's
    /// buffer, past the ring.
    fn bare(&self) -> bool {
        self.shape == Shape::Fill || self.backend.is_some() && self.buffer().is_some()
    }

    fn takes(&self, member: &str) -> bool {
        self.values
            .iter()
            .any(|v| matches!(v, Value::Backend(m, _) if m == member))
    }

    /// The C function applied to its values and `fuel`.
    fn head(&self) -> String {
        let mut out = format!("@{}", self.c.name);
        for v in &self.values {
            match v {
                Value::Backend(m, variant) if m == "fill_buffer" => {
                    let _ = write!(out, " ⟨c_fill_buffer.{} fuel⟩", field(variant));
                }
                Value::Backend(member, variant) => {
                    let _ = write!(out, " ⟨c_{member} .{variant} fuel⟩");
                }
                Value::Given(v) => {
                    let _ = write!(out, " {v}");
                }
                Value::Taken(..) => out.push_str(" _"),
            }
        }
        out.push_str(" fuel");
        for (n, _) in self.c.params.iter().filter(|(n, _)| n != "fuel") {
            let _ = write!(out, " {n}");
        }
        out
    }

    /// The Rust function applied to the values its parameters stand for; or
    /// the type of one that stands for nothing of the C side's.
    fn port(&self) -> Result<String, String> {
        let mut out = self.r.name.clone();
        let mut numbers = self.numbers();
        for (n, t) in &self.r.params {
            let arg = match t.as_str() {
                t if t.contains("host.Host H") => Some("inst".to_owned()),
                "H" => Some("h".to_owned()),
                "stream_h.Stream" => Some("v_s".to_owned()),
                "Slice Std.U8" => self.buffer().map(|_| "s_buf".to_owned()),
                "Std.I32" | "Std.I64" => numbers
                    .next()
                    .and_then(|(c, ct)| image(ct).map(|(f, ..)| format!("({f} {c})"))),
                _ => None,
            };
            let arg = arg.ok_or_else(|| {
                format!("the port's `{n} : {t}` stands for nothing of the C side's")
            })?;
            out.push(' ');
            out.push_str(&arg);
        }
        Ok(out)
    }

    /// Whether the function has a theorem for a world that goes on between
    /// calls: its proof has the parts for one, and `Equiv/HostSeen.lean` has
    /// each contract it takes.
    pub(crate) fn goes_on(&self) -> bool {
        self.hosted()
            && (self.shape.runs() || self.shape.text().is_some_and(seen::has_marks))
            && self.values.iter().all(|v| match v {
                Value::Taken(_, Some(c)) => seen::contract(c).is_some(),
                Value::Taken(_, None) | Value::Given(_) | Value::Backend(..) => true,
            })
    }

    /// Whether the port's function takes the world.
    pub(crate) fn hosted(&self) -> bool {
        let world = |t: &str| t.contains("host.Host H");
        self.r.params.iter().any(|(_, t)| world(t))
    }

    /// What both sides return, and what the theorem says of the memory and
    /// the stream after.
    fn result(&self) -> Result<String, String> {
        let own = self.owner();
        let depth = self.depth();
        let rets = parts(&self.r.ret);
        let at = |t: &str| rets.iter().find(|(p, _)| p == t).map(|(_, y)| y.clone());
        let after = at("stream_h.Stream").unwrap_or_else(|| "v_s".to_owned());
        let state = self.seen.then(|| at("H").unwrap_or_else(|| "h".to_owned()));
        if let Some(x) = self.context() {
            let said = format!(
                "Handed wd K {depth} m {own} N Nowhere {x} r y.1 m' {after} ∧ ShortOf (Equiv.i32 {}) y.1",
                self.most()
            );
            return Ok(seen::result(&said, None, state.as_deref()));
        }
        let conv = match self.c.ret.trim() {
            "M Unit" => None,
            "M Bool" => Some("r".to_owned()),
            "M I32" => Some("Equiv.i32 r".to_owned()),
            "M I64" => Some("Equiv.i64 r".to_owned()),
            t => return Err(format!("the C side returns `{t}`")),
        };
        let mut span = "Nowhere".to_owned();
        let mut said = conv.map_or_else(|| "True".to_owned(), |c| format!("y.1 = {c}"));
        if let Some(b) = self.buffer().filter(|b| b.written) {
            let (p, l) = (b.ptr, b.len);
            // A C function that asserts nothing of the length may be handed
            // one below 0, for which it reads nothing.
            let len = if self.shape == Shape::Reads {
                format!("(max (SInt.toInt {l}) 0)")
            } else {
                format!("(SInt.toInt {l})")
            };
            let bytes = at("Slice Std.U8").ok_or("no bytes of the buffer's")?;
            if self.backend.is_some() {
                let said = format!(
                    "ReadOf wd K {depth} m {own} q N {p} {l} s_buf.val r m' y.1 {after} {bytes}.val \
                     ∧ {after} = withPriv v_s {after}.priv_"
                );
                return Ok(seen::result(&said, None, state.as_deref()));
            }
            said = format!("Got {p} {len} s_buf.val r m' y.1 {bytes}.val");
            span = format!("(Span {p} (SInt.toInt r).toNat)");
        }
        let number = |i: usize| {
            self.numbers()
                .nth(i)
                .map(|(n, _)| n.to_owned())
                .ok_or("no size")
        };
        let (said, end) = match self.shape {
            Shape::Fill => (
                format!("({said} ∧ SameRing v_s {after})"),
                format!("AfterBare wd K d m {own} q N {span} m' {after}"),
            ),
            Shape::Replace => (
                format!(
                    "({said} ∧ SInt.toInt {} ≤ {after}.buffer_mask.val + 1 ∧ avail {after} = avail v_s)",
                    number(1)?
                ),
                format!("After wd K d m {own} N {span} m' {after}"),
            ),
            Shape::Grow => (
                format!("({said} ∧ (r = true → (avail v_s).val < (avail {after}).val))"),
                format!("After wd K d m {own} N {span} m' {after}"),
            ),
            _ => (
                said,
                format!("After wd K {depth} m {own} N {span} m' {after}"),
            ),
        };
        Ok(seen::result(&said, Some(&end), state.as_deref()))
    }

    /// The statement, with `TACTIC` where the proof goes.
    pub(crate) fn statement(&self) -> Result<String, String> {
        let own = self.owner();
        let root = self.root;
        let (sees, start) = if self.seen {
            (seen::RELATION, seen::START)
        } else {
            ("", "")
        };
        let world = if self.hosted() {
            format!(" (H : Type) (inst : {root}.host.Host H) (h : H){sees}")
        } else {
            String::new()
        };
        let depth = self.depth();
        let (more, rel) = if self.bare() {
            (
                " (q : Achates.Ptr)",
                format!("Bare wd K {depth} m {own} q v_s N"),
            )
        } else {
            ("", format!("Tree wd K {depth} m {own} v_s N"))
        };
        let backend = self.backend.as_ref().map_or_else(String::new, |b| {
            format!(" (h_fn : v_s.{} = .{})", b.member, b.variant)
        });
        Ok(format!(
            "theorem {}{world} (m : Achates.Mem){start} (wd : World) (K : Nat → Prop) (d : Nat) \
             (h_statics : KeptIn {} K m) ({own} : Achates.Ptr){more} (v_s : {root}.stream_h.Stream) \
             (N : List Nat) (h_s : {rel}){backend}{}{} :\n    \
             Equiv.Equal (fun r m' y => {})\n      (fun fuel => {}) m\n      ({}) := by\n  TACTIC\n",
            self.thm,
            self.init,
            self.parameters(),
            self.callees(),
            self.result()?,
            self.head(),
            self.port()?,
        ))
    }

    /// What the statement asks, in words.
    pub(crate) fn preconditions(&self) -> Vec<String> {
        let own = self.owner();
        let mut out = vec![
            format!(
                "`{own}` points to a stream that `{}` relates to `v_s`, with {}its \
                 backend's `priv` and every stream that keeps, at most `{}` deep: each is a talloc \
                 allocation of its own, `N` lists them, each once, and none is a block of `K`",
                if self.bare() { "Bare" } else { "Tree" },
                if self.bare() { "" } else { "its ring, " },
                self.depth().trim_matches(['(', ')']),
            ),
            "`K` holds the C side's statics, as its initializers leave them, and the strings the \
             streams point to"
                .to_owned(),
            "`v_s.requested_buffer_size` is one the C model can allocate a ring for \
             (`Equiv.RingAsk`)"
                .to_owned(),
        ];
        if let Some(b) = &self.backend {
            out.push(format!(
                "`{own}->{}` points to this function, as `v_s.{}` says",
                b.member, b.member
            ));
        }
        if let Some(b) = self.buffer() {
            let (p, l) = (b.ptr, b.len);
            if self.backend.is_some() {
                out.push(format!("`{l}` is above 0"));
            }
            out.push(if b.written {
                format!("the caller may write `{l}` bytes at `{p}`, in none of those blocks, and the port's slice has as many")
            } else {
                format!("`{p}` holds the `{l}` bytes the port's slice has, in none of those blocks, and `{l}` is not negative")
            });
        }
        let keyed = |v: &Value| matches!(v, Value::Taken(_, Some(c)) if c.contains("(h_keyed : "));
        if self.values.iter().any(keyed) {
            out.push(
                "a cipher's state in one of those streams has a key (`h_keyed`): the backend's open \
                 makes the key first and the stream it wraps after it, and ends where it has no key"
                    .to_owned(),
            );
        }
        if let Some(x) = self.context() {
            out.push(format!(
                "`{x}` is NULL or a talloc allocation, in none of those blocks, and the parent of \
                 each block of `m` is a block of `m` (`ParentsIn`)"
            ));
            out.push(
                "a stream opened for partial reads has not a multiple of 2^32 bytes left, nor one \
                 byte less (`LeftOver`): the C would then ask for a buffer of 1 byte or none, never \
                 grow it, and not return"
                    .to_owned(),
            );
            out.push(
                "where the stream allows partial reads or `max_size` is 64 MiB or more, the C's own \
                 run asks for no allocation of 2^26 bytes or more, which the C model refuses \
                 (`AsksRoom`)"
                    .to_owned(),
            );
        }
        if let Some(a) = &self.ask {
            out.push(format!(
                "`{a}` is at most 2^24: the C model refuses an allocation of 2^26 bytes"
            ));
        }
        out
    }

    /// The contracts it assumes, in words.
    pub(crate) fn contracts(&self) -> Vec<String> {
        let mut out: Vec<String> = self
            .values
            .iter()
            .filter_map(|v| match v {
                Value::Taken(class, Some(_)) => {
                    Some(format!("`{class}` does what the port's outside world does"))
                }
                _ => None,
            })
            .collect();
        for (member, _, _, pred) in CONTRACTS {
            if self.takes(member) {
                out.push(format!(
                    "each backend's `{member}` and the port's do the same to a stream of that \
                     backend that wraps others at most `d` deep (`{pred}`)"
                ));
            }
        }
        out
    }

    /// The static table the C function reads and the one the port does, by
    /// their full names.
    fn tables(&self) -> Option<(String, String)> {
        let after = |body: &str, op: &str| {
            let (_, rest) = body.split_once(op)?;
            rest.split_whitespace().next().map(str::to_owned)
        };
        let statics = self.init.strip_suffix("Statics.init")?;
        Some((
            format!(
                "{statics}Statics.{}",
                after(&self.c.body, "Ptr.add Statics.")?
            ),
            format!(
                "{}.{}",
                self.root,
                after(&self.r.body, "Array.index_usize ")?
            ),
        ))
    }

    /// The proof.
    pub(crate) fn script(&self) -> String {
        let mut out = String::new();
        let mut back = String::new();
        for (n, t) in self.numbers() {
            if let Some((_, ex, undo)) = image(t) {
                let _ = writeln!(out, "obtain ⟨{n}, rfl⟩ := {ex} {n}");
                let _ = writeln!(back, "rw [{undo}]");
            }
        }
        let buffer = self.buffer().map_or("BUF", |b| b.ptr);
        let numbers: Vec<&str> = self.numbers().map(|(n, _)| n).collect();
        let tables = self.tables().unwrap_or_default();
        let text = self.shape.text().unwrap_or(RUN);
        let text = seen::resolve(text, self.seen).replace("BACK\n", &back);
        for word in words(&text) {
            let word = word.strip_prefix("PORT_").map_or(word, |helper| {
                let _ = write!(out, "{}_", self.r.name);
                helper
            });
            out.push_str(match word {
                "PORT" => &self.r.name,
                "INIT" => &self.init,
                "ROOT" => self.root,
                "BUF" => buffer,
                "CTX" => self.context().unwrap_or(word),
                "CTABLE" => &tables.0,
                "RTABLE" => &tables.1,
                "NUM1" => numbers.first().copied().unwrap_or(word),
                "NUM2" => numbers.get(1).copied().unwrap_or(word),
                _ => word,
            });
        }
        out.trim_end().to_owned()
    }
}

/// The proof that runs both sides from end to end.
const RUN: &str = "\
obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_run
";

/// `text` in runs of letters, digits and `_`, and what is between them.
fn words(text: &str) -> impl Iterator<Item = &str> {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    let mut rest = text;
    std::iter::from_fn(move || {
        let first = rest.chars().next()?;
        let end = rest.find(|c| part(c) != part(first)).unwrap_or(rest.len());
        let (word, after) = rest.split_at(end);
        rest = after;
        Some(word)
    })
}

/// The field of `FillFns` for the variant `V` (`BsFillBuffer` is `bs`).
fn field(variant: &str) -> String {
    let stem = variant.strip_suffix("FillBuffer").unwrap_or(variant);
    let mut c = stem.chars();
    c.next()
        .map(|f| f.to_lowercase().chain(c).collect())
        .unwrap_or_default()
}

#[cfg(test)]
#[path = "owned_tests.rs"]
mod tests;
