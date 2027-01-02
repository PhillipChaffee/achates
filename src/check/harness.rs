//! The two programs that run one function on the generated inputs: a Lean
//! module that calls the emitted definition, and a C file that calls the
//! compiled function. Both are written from the same [`Plan`], read the
//! same tokens and print results in the same form, so that agreement is
//! equality of lines.

use std::fmt::Write as _;

use crate::check::alone;
use crate::check::format;
use crate::check::shape::{Field, Plan, Shape};
use crate::check::terminal::{self, Stream};
use crate::emit::names::int_ty;
use crate::types::FloatKind;

/// Rounds each loop of the model may run. An input that needs more ends
/// as `fuel`, which counts as a failed check: it is a limit of the check,
/// and says nothing about the C. A million rounds made one function of
/// `misc/` take hours on inputs that ask for billions of rounds.
pub(crate) const FUEL: u64 = 100_000;

/// Seconds one call may take in the C harness before it counts as looping
/// for ever.
pub(crate) const CK_SECONDS: u64 = 10;

fn lean_ty(s: &Shape) -> String {
    match s {
        Shape::Bool => "Bool".into(),
        Shape::Int { ty, .. } => int_ty(*ty),
        Shape::Float(FloatKind::Float) => "F32".into(),
        Shape::Float(FloatKind::Double) => "F64".into(),
        Shape::Bstr | Shape::Struct { .. } | Shape::Array { .. } => "Agg".into(),
        Shape::CStr
        | Shape::TallocCtx
        | Shape::Slot { .. }
        | Shape::Ptr { .. }
        | Shape::Format(_)
        | Shape::VaList
        | Shape::StrList { .. }
        | Shape::Bytes
        | Shape::Null
        | Shape::List { .. }
        | Shape::Obj { .. }
        | Shape::Items { .. }
        | Shape::Stream(_) => "Ptr".into(),
    }
}

/// The body of a reader that picks one of `kind`'s formats by index and
/// sets up the arguments it asks for.
fn format_reader(kind: format::Kind) -> String {
    let mut b = String::from("  match ← fmtIndex with\n");
    for (k, f) in kind.formats().iter().enumerate() {
        format_case(&mut b, kind, k, f);
    }
    b.push_str("  | _ => bad \"format index\"");
    b
}

/// The arm `k` of [`format_reader`], for the format `f`.
fn format_case(b: &mut String, kind: format::Kind, k: usize, f: &str) {
    let bytes: Vec<String> = f.bytes().map(|x| x.to_string()).collect();
    let _ = writeln!(
        b,
        "  | {k} => do\n    let p ← fmtString [{}]",
        bytes.join(", ")
    );
    let mut vargs = Vec::new();
    if kind == format::Kind::Printf {
        for (i, a) in format::printf_args(f).into_iter().enumerate() {
            let (rd, v) = lean_format_arg(a, &format!("x{i}"));
            let _ = writeln!(b, "    let x{i} ← {rd}");
            vargs.push(format!("({v})"));
        }
    }
    for (i, t) in format::scanf_targets(f).into_iter().enumerate() {
        if kind == format::Kind::Scanf {
            let _ = writeln!(b, "    let x{i} ← slot \"{}\" {}", t.pointee, t.size);
            vargs.push(format!("x{i}"));
        }
    }
    let _ = writeln!(b, "    setVargs [{}]\n    pure p", vargs.join(", "));
}

/// The Lean term that reads one format argument and the `VArg` it is.
fn lean_format_arg(a: format::Arg, x: &str) -> (String, String) {
    match a {
        format::Arg::Double => ("f64".into(), format!("VArg.f64 {x}")),
        format::Arg::Str => ("cstr".into(), format!("VArg.ptr \"char\" {x}")),
        _ => {
            let (bits, signed) = a.int().unwrap_or((32, true));
            let (rd, con) = if signed {
                ("sint", "sint")
            } else {
                ("uint", "uint")
            };
            (
                format!("{rd} {bits}"),
                format!("VArg.{con} \"{}\" {x}", a.rank()),
            )
        }
    }
}

const fn is_agg(s: &Shape) -> bool {
    matches!(s, Shape::Bstr | Shape::Struct { .. } | Shape::Array { .. })
}

#[derive(Debug, Default)]
struct Lean {
    /// Root namespace of the emitted Lean.
    root: String,
    defs: String,
    n: usize,
}

impl Lean {
    fn def(&mut self, prefix: &str, sig: &str, body: &str) -> String {
        let name = format!("{prefix}{}", self.n);
        self.n += 1;
        let _ = writeln!(self.defs, "def {name} {sig} := do\n{body}\n");
        name
    }

    /// `owned` says the value sits in an object the function may write
    /// through, so a buffer in it comes from talloc, as mpv's own do.
    fn reader(&mut self, s: &Shape, owned: bool) -> String {
        let ty = lean_ty(s);
        let body = match s {
            Shape::Bool => "  bool".to_owned(),
            Shape::Int { ty, .. } => {
                format!("  {} {}", if ty.signed { "sint" } else { "uint" }, ty.bits)
            }
            Shape::Float(FloatKind::Float) => "  f32".to_owned(),
            Shape::Float(FloatKind::Double) => "  f64".to_owned(),
            Shape::Bstr => format!("  bstr {owned}"),
            Shape::CStr => "  cstr".to_owned(),
            Shape::TallocCtx => "  tallocCtx".to_owned(),
            Shape::Slot { .. } | Shape::Null => "  pure Ptr.null".to_owned(),
            Shape::Bytes => "  pure (← buffer false false).1".to_owned(),
            Shape::Stream(st) => {
                let own = st.priv_shape().map(|p| self.reader(p, true));
                st.lean_reader(&self.root, FUEL, own.as_deref())
            }
            Shape::List { elem } => format!("  ptrList {}", self.reader(elem, owned)),
            Shape::VaList => "  vaList".to_owned(),
            Shape::Obj { rec, .. } => format!("  readObj heap {rec} .null"),
            Shape::Items { elem, .. } => format!("  readItems heap {}", elem.lean()),
            Shape::StrList { .. } => "  strList".to_owned(),
            Shape::Format(kind) => format_reader(*kind),
            Shape::Struct { size, fields, .. } => {
                let mut b = format!("  let mut a := Agg'.zero {size}\n");
                for f in fields {
                    let r = self.reader(&f.shape, owned);
                    let put = if is_agg(&f.shape) { "putAgg" } else { "put" };
                    let _ = writeln!(b, "  a := Agg'.{put} a {} (← {r})", f.offset);
                }
                b.push_str("  pure a");
                b
            }
            Shape::Array {
                elem,
                len,
                elem_size,
            } => {
                let r = self.reader(elem, owned);
                format!(
                    "  let mut a := Agg'.zero {}\n  for i in List.range {len} do\n    a := Agg'.put a (i * {elem_size}) (← {r})\n  pure a",
                    len * elem_size
                )
            }
            Shape::Ptr {
                pointee,
                size,
                align,
            } => {
                let r = self.reader(pointee, true);
                let bytes = if is_agg(pointee) {
                    format!("(← {r}).bytes")
                } else {
                    format!("CVal.encode (← {r})")
                };
                format!("  pointee {size} {align} (do pure ({bytes}))")
            }
        };
        self.def("rd", &format!(": H {ty}"), &body)
    }

    fn observer(&mut self, s: &Shape) -> String {
        let ty = lean_ty(s);
        let body = match s {
            Shape::Bool => "  pure (if v then \"1\" else \"0\")".to_owned(),
            Shape::Int { .. } => "  pure (toString v)".to_owned(),
            Shape::Float(FloatKind::Float) => "  pure (obsFloat32 v)".to_owned(),
            Shape::Float(FloatKind::Double) => "  pure (obsFloat v)".to_owned(),
            Shape::Bstr => "  obsBstr v".to_owned(),
            Shape::CStr => "  obsCStr v".to_owned(),
            Shape::TallocCtx
            | Shape::Slot { .. }
            | Shape::Format(_)
            | Shape::VaList
            | Shape::Bytes
            | Shape::Null
            | Shape::Items { .. }
            | Shape::StrList { .. } => "  obsPtr v".to_owned(),
            Shape::Obj { rec, .. } => format!("  obsObj heap {rec} v"),
            Shape::Stream(st) => {
                let own = st.priv_shape().map(|p| self.observer(p));
                st.lean_observer(own.as_deref())
            }
            Shape::List { elem } => format!("  obsList v {}", self.observer(elem)),
            Shape::Struct { fields, .. } => {
                let mut b = String::from("  observe do\n    let mut out := \"{\"\n");
                for (i, f) in fields.iter().enumerate() {
                    let o = self.observer(&f.shape);
                    let sep = if i == 0 { "" } else { "\",\" ++ " };
                    let val = if is_agg(&f.shape) {
                        format!("(Agg.sub v {} {})", f.offset, f.size)
                    } else {
                        let t = lean_ty(&f.shape);
                        format!("(← (liftExcept (Agg.get {t} v {}) : M {t}))", f.offset)
                    };
                    let _ = writeln!(b, "    out := out ++ {sep}(← {o} {val})");
                }
                b.push_str("    pure (out ++ \"}\")");
                b
            }
            Shape::Array {
                elem,
                len,
                elem_size,
            } => {
                let o = self.observer(elem);
                let t = lean_ty(elem);
                format!(
                    "  observe do\n    let mut out := \"[\"\n    for i in List.range {len} do\n      out := out ++ (← {o} (← (liftExcept (Agg.get {t} v (i * {elem_size})) : M {t}))) ++ \",\"\n    pure (out ++ \"]\")"
                )
            }
            Shape::Ptr {
                pointee,
                size,
                align,
            } => {
                let o = self.observer(pointee);
                let load = if is_agg(pointee) {
                    format!("(Mem.loadAgg v {size} {align} : M Agg)")
                } else {
                    let t = lean_ty(pointee);
                    format!("(Mem.load {t} v : M {t})")
                };
                format!(
                    "  observe do\n    if v == .null then pure \"null\"\n    else\n      let x ← {load}\n      pure (\"*\" ++ (← {o} x))"
                )
            }
        };
        self.def("ob", &format!("(v : {ty}) : H String"), &body)
    }
}

/// The Lean module that runs `lean_name` on one input line.
pub(crate) fn lean_module(
    root: &str,
    module: &str,
    lean_name: &str,
    plan: &Plan,
    instances: bool,
    adjacency: bool,
) -> String {
    let mut g = Lean {
        root: root.to_owned(),
        ..Lean::default()
    };
    let mut run = String::from(if adjacency {
        "def run [Adjacency] : H String := do\n"
    } else {
        "def run : H String := do\n"
    });
    let mut args = String::new();
    let mut after = String::new();
    for (i, (_, s)) in plan.params.iter().enumerate() {
        let r = g.reader(s, plan.owned.contains(&i));
        let _ = writeln!(run, "  let a{i} ← {r}");
        let _ = write!(args, " a{i}");
        if matches!(s, Shape::Ptr { .. } | Shape::Stream(_)) {
            let o = g.observer(s);
            let _ = writeln!(after, "    out := out ++ \" a{i}=\" ++ (← {o} a{i})");
        }
    }
    if plan.variadic {
        run.push_str("  let va := (← get).vargs\n");
        args.push_str(" va");
    }
    let ret = plan.ret.as_ref().map(|s| g.observer(s));
    let _ = writeln!(
        run,
        "  match ← call ({lean_name} {FUEL}{args}) with\n  | .error e => pure (renderErr e)\n  | .ok r =>\n    let mut out := \"ok\""
    );
    if let Some(o) = ret {
        let _ = writeln!(run, "    out := out ++ \" ret=\" ++ (← {o} r)");
    }
    run.push_str(&after);
    if !plan.heap.records.is_empty() {
        run.push_str("    out := out ++ (← obsHeap heap)\n");
    }
    if !plan.streams.is_empty() {
        let streams = terminal::lean(root, &plan.streams);
        let _ = writeln!(run, "    out := out ++ (← Terminal.written {streams})");
    }
    run.push_str("    out := out ++ (← obsInputs)\n    out := out ++ (← obsSlots)\n    pure out\n");
    let inst = if instances {
        "import Check.Instances\n"
    } else {
        ""
    };
    format!(
        "import {root}\nimport AchatesCheck\n{inst}\n/-! Written by `achates check`; do not edit. -/\n\nset_option linter.unusedVariables false\n\nopen Achates AchatesCheck\n\nnamespace Check.{module}\n\n{}{}{run}\nend Check.{module}\n",
        plan.heap.lean(),
        g.defs
    )
}

/// A module of the driver, and how often its function runs on an input.
#[derive(Debug, Clone)]
pub(crate) struct Driven {
    pub(crate) module: String,
    /// The function takes `Adjacency`.
    pub(crate) adjacency: bool,
    /// The function takes a floating-point number, and its unit is
    /// compiled with `-fno-signed-zeros`.
    pub(crate) either_zero: bool,
}

/// `Main.lean` of the driver: picks the function by its module name and
/// prints one result line per input line. A module whose function takes
/// `Adjacency` (`true` beside it) is run once with each answer, and its
/// line holds each different result once, separated by `‖`. So is one whose
/// C may take a zero of either sign for the other, with each of them.
pub(crate) fn lean_main(root: &str, modules: &[Driven], streams: &[Stream]) -> String {
    let init = if streams.is_empty() {
        format!("{root}.Statics.init")
    } else {
        let streams = terminal::lean(root, streams);
        format!("(do {root}.Statics.init; AchatesCheck.Terminal.open {streams})")
    };
    let mut s = format!("import {root}\nimport AchatesCheck\n");
    for m in modules {
        let _ = writeln!(s, "import Check.{}", m.module);
    }
    s.push_str("\n/-! Written by `achates check`; do not edit. -/\n\nopen Achates AchatesCheck\n\ndef pick (name : String) : Option (List (H String)) :=\n  match name with\n");
    for d in modules {
        let m = &d.module;
        let bodies = if d.adjacency {
            format!("[@Check.{m}.run never, @Check.{m}.run always]")
        } else {
            format!("[Check.{m}.run]")
        };
        let bodies = if d.either_zero {
            format!("(eitherZero {bodies})")
        } else {
            bodies
        };
        let _ = writeln!(s, "  | \"{m}\" => some {bodies}");
    }
    let _ = write!(
        s,
        "  | _ => none\n\ndef main (args : List String) : IO UInt32 := do\n  let [name, path] := args | do\n    IO.eprintln \"usage: check FUNCTION INPUTS\"\n    return 2\n  let some body := pick name | do\n    IO.eprintln s!\"no function {{name}}\"\n    return 2\n  let m0 ← match ({init}.run {{}}) with\n    | .ok (_, m) => pure m\n    | .error e => do\n      IO.eprintln s!\"static initialisation failed: {{renderErr e}}\"\n      return 2\n  let out ← IO.getStdout\n  for line in ← IO.FS.lines path do\n    let toks := (line.splitOn \" \").filter (· != \"\")\n    match toks with\n    | idx :: rest =>\n      out.putStrLn s!\"{{idx}} {{runAnswers m0 rest.toArray body}}\"\n      out.flush\n    | [] => pure ()\n  return 0\n"
    );
    s
}

/// Helpers every C harness has. `CK_BSTR` and `CK_TALLOC` add the parts
/// that need mpv's `bstr` and talloc headers.
const C_RUNTIME: &str = r#"
#include <inttypes.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { CK_BUF, CK_TALLOC_BUF, CK_OBJ, CK_CTX, CK_STREAM };
struct ck_in { const unsigned char *base; size_t size; int kind; };
static struct ck_in ck_ins[256];
static int ck_ninputs;
static char *ck_pos;
static long long ck_max_ms;
/* The format the input chose, for a function that takes printf arguments. */
static int ck_fmt;

static void ck_die(const char *msg)
{
    fprintf(stderr, "check harness: %s\n", msg);
    exit(3);
}

static const char *ck_tok(void)
{
    while (*ck_pos == ' ')
        ck_pos++;
    if (!*ck_pos)
        ck_die("input line is too short");
    char *t = ck_pos;
    while (*ck_pos && *ck_pos != ' ')
        ck_pos++;
    if (*ck_pos)
        *ck_pos++ = 0;
    return t;
}

static long long ck_sint(void) { return strtoll(ck_tok(), NULL, 10); }
static unsigned long long ck_uint(void) { return strtoull(ck_tok(), NULL, 10); }

static double ck_f64(void)
{
    uint64_t bits = strtoull(ck_tok(), NULL, 16);
    double d;
    memcpy(&d, &bits, sizeof d);
    return d;
}

static float ck_f32(void)
{
    uint32_t bits = (uint32_t)strtoul(ck_tok(), NULL, 16);
    float f;
    memcpy(&f, &bits, sizeof f);
    return f;
}

static void ck_reg(const void *p, size_t size, int kind)
{
    if (ck_ninputs == 256)
        ck_die("too many input objects");
    ck_ins[ck_ninputs++] = (struct ck_in){p, size, kind};
}

static int ck_hex(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }

/* The arrays of pointers the input made, and how many pointers each holds. */
static struct { const void *base; long n; } ck_lists[64];
static int ck_nlists;

static void ck_list(const void *p, size_t n)
{
    if (ck_nlists == 64)
        ck_die("too many lists");
    ck_lists[ck_nlists].base = p;
    ck_lists[ck_nlists++].n = (long)n;
}

static long ck_list_len(const void *p)
{
    for (int i = 0; p && i < ck_nlists; i++) {
        if (ck_lists[i].base == p)
            return ck_lists[i].n;
    }
    return -1;
}

#ifdef CK_TALLOC
#include "ta/ta.h"
#endif

/* `N` is the null pointer; `H<hex>` is a buffer of exactly those bytes,
   plus a terminator when `nul`, and `H<hex>:<k>` the same with k bytes of
   uninitialised room after them when it is a talloc buffer. */
static void *ck_buf(int talloc, int nul, size_t *len)
{
    const char *t = ck_tok();
    *len = 0;
    if (t[0] == 'N')
        return NULL;
    const char *colon = strchr(t, ':');
    size_t n = (colon ? (size_t)(colon - t - 1) : strlen(t + 1)) / 2;
    size_t size = n + (nul ? 1 : 0);
    unsigned char *p;
#ifdef CK_TALLOC
    /* `:<k>` gives a talloc buffer k bytes of room past its contents. */
    if (talloc && colon)
        size += strtoull(colon + 1, NULL, 10);
    if (talloc)
        p = ta_alloc_size(NULL, size);
    else
#endif
        p = malloc(size ? size : 1);
    if (!p)
        ck_die("out of memory");
    for (size_t i = 0; i < n; i++)
        p[i] = (unsigned char)(ck_hex(t[1 + 2 * i]) * 16 + ck_hex(t[2 + 2 * i]));
    if (nul)
        p[n] = 0;
    ck_reg(p, size, talloc ? CK_TALLOC_BUF : CK_BUF);
    *len = n;
    return p;
}

static char *ck_cstr(void)
{
    size_t n;
    return ck_buf(0, 1, &n);
}

#ifdef CK_TALLOC
static void *ck_ctx(void)
{
    const char *t = ck_tok();
    if (t[0] == 'N')
        return NULL;
    void *p = ta_alloc_size(NULL, 0);
    ck_reg(p, 0, CK_CTX);
    return p;
}
#endif

/* Prints where `p` points relative to the inputs and returns 1, or returns
   0 for a pointer to anything else. The start of a talloc buffer counts as
   anything else: realloc may or may not have moved it. */
static int ck_loc(const void *p)
{
    const unsigned char *q = p;
    if (!q) {
        fputs("null", stdout);
        return 1;
    }
    for (int i = 0; i < ck_ninputs; i++) {
        const struct ck_in *in = &ck_ins[i];
        if (q >= in->base && q <= in->base + in->size) {
            if (in->kind == CK_TALLOC_BUF && q == in->base)
                return 0;
            printf("in%d+%td", i, q - in->base);
            return 1;
        }
    }
    /* A number a write beside its member left where a pointer was. */
    if (msync((void *)((uintptr_t)q & ~(uintptr_t)4095), 4096, MS_ASYNC)) {
        printf("addr:%" PRIuPTR, (uintptr_t)q);
        return 1;
    }
    return 0;
}

static int ck_kind(const void *p)
{
    const unsigned char *q = p;
    for (int i = 0; q && i < ck_ninputs; i++) {
        if (q >= ck_ins[i].base && q <= ck_ins[i].base + ck_ins[i].size)
            return ck_ins[i].kind;
    }
    return -1;
}

static void ck_bytes(const unsigned char *p, size_t n)
{
    for (size_t i = 0; i < n; i++)
        printf("%02x", p[i]);
}

static void ck_obs_ptr(const void *p)
{
    if (!ck_loc(p))
        fputs("other", stdout);
}

static void ck_obs_cstr(const char *p)
{
    if (ck_loc(p))
        return;
    fputs("str:", stdout);
    ck_bytes((const unsigned char *)p, strlen(p));
}

static void ck_obs_f64(double d)
{
    uint64_t bits;
    memcpy(&bits, &d, sizeof bits);
    printf("D%" PRIu64, bits);
}

static void ck_obs_f32(float f)
{
    uint32_t bits;
    memcpy(&bits, &f, sizeof bits);
    printf("S%" PRIu32, bits);
}

#ifdef CK_BSTR
static struct bstr ck_bstr(int talloc)
{
    size_t n;
    unsigned char *p = ck_buf(talloc, 0, &n);
    return (struct bstr){p, n};
}

static void ck_obs_bstr(struct bstr b)
{
    fputs("bstr(", stdout);
    if (ck_loc(b.start)) {
        printf(",%zu", b.len);
        if (ck_kind(b.start) == CK_TALLOC_BUF) {
            putchar(',');
            ck_bytes(b.start, b.len);
        }
    } else {
        printf("new,%zu,", b.len);
        ck_bytes(b.start, b.len);
    }
    putchar(')');
}
#endif

/* The objects a scanf-like call stores into, reported after the call. */
static unsigned char *ck_slots[64];
static size_t ck_slot_sizes[64];
static int ck_nslots;

static unsigned char *ck_slot(size_t size)
{
    size_t n;
    unsigned char *b = ck_buf(0, 0, &n);
    if (!b || n != size || ck_nslots == 64)
        ck_die("bad target");
    /* An object, not a buffer whose bytes the inputs report. */
    ck_ins[ck_ninputs - 1].kind = CK_OBJ;
    ck_slots[ck_nslots] = b;
    ck_slot_sizes[ck_nslots++] = size;
    return b;
}

static void ck_obs_slots(void)
{
    for (int i = 0; i < ck_nslots; i++) {
        fputs(" s=", stdout);
        ck_bytes(ck_slots[i], ck_slot_sizes[i]);
    }
}

static void ck_obs_inputs(void)
{
    for (int i = 0; i < ck_ninputs; i++) {
        if (ck_ins[i].kind != CK_BUF)
            continue;
        printf(" in%d=", i);
        ck_bytes(ck_ins[i].base, ck_ins[i].size);
    }
}

"#;

/// The loop of every C harness, after the helpers.
const C_MAIN: &str = r#"
static void ck_case(int expect_abort);

/* Each input line is `INDEX MODE TOKENS`. Mode `R` runs the call and prints
   what it left; mode `A` runs it in a child process and prints whether the
   child died from abort(), for inputs on which the model stops at a failed
   assertion or an abort. The child leaves no core dump: a machine that pipes
   dumps to a crash reporter may handle one at a time, and the wait for it
   counts against the limit of the call. */
int main(int argc, char **argv)
{
    if (argc != 2)
        ck_die("usage: harness INPUTS");
    FILE *f = fopen(argv[1], "r");
    if (!f)
        ck_die("cannot open the input file");
    char *line = NULL;
    size_t cap = 0;
    while (getline(&line, &cap, f) >= 0) {
        size_t n = strlen(line);
        if (n && line[n - 1] == '\n')
            line[n - 1] = 0;
        ck_pos = line;
        ck_ninputs = 0;
        ck_nlists = 0;
        const char *idx = ck_tok();
        const char *mode = ck_tok();
        printf("%s ", idx);
        /* A call that runs this long is taken to loop for ever: SIGALRM
           ends the harness, and the input is reported as a crash. */
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC, &t0);
#ifdef CK_HEAP
        ck_apart(mode[0] == 'A');
#else
        alarm(CK_SECONDS);
        ck_case(mode[0] == 'A');
        alarm(0);
#endif
        clock_gettime(CLOCK_MONOTONIC, &t1);
        long long ms = (t1.tv_sec - t0.tv_sec) * 1000LL + (t1.tv_nsec - t0.tv_nsec) / 1000000;
        if (ms > ck_max_ms)
            ck_max_ms = ms;
        putchar('\n');
        /* One line per input reaches the pipe before the next call, so a
           crash is pinned to its input. */
        fflush(stdout);
#ifdef CK_STREAM_RUNTIME
        ck_streams_free();
#endif
        for (int i = 0; i < ck_ninputs; i++) {
            if (ck_ins[i].kind == CK_BUF || ck_ins[i].kind == CK_OBJ)
                free((void *)ck_ins[i].base);
#ifdef CK_TALLOC
            if (ck_ins[i].kind == CK_CTX)
                ta_free((void *)ck_ins[i].base);
#endif
        }
    }
    fprintf(stderr, "ck_max_ms=%lld\n", ck_max_ms);
    return 0;
}
"#;

#[derive(Debug, Default)]
struct C {
    defs: String,
    n: usize,
}

impl C {
    fn name(&mut self, prefix: &str) -> String {
        self.n += 1;
        format!("{prefix}{}", self.n - 1)
    }

    fn reader(&mut self, s: &Shape, owned: bool) -> String {
        let ty = s.c_type();
        let body = match s {
            Shape::Bool => "    return ck_uint() != 0;".to_owned(),
            Shape::Int { ty: i, c_type } => format!(
                "    return ({c_type}){}();",
                if i.signed { "ck_sint" } else { "ck_uint" }
            ),
            Shape::Float(FloatKind::Float) => "    return ck_f32();".to_owned(),
            Shape::Float(FloatKind::Double) => "    return ck_f64();".to_owned(),
            Shape::Bstr => format!("    return ck_bstr({});", u8::from(owned)),
            Shape::CStr => "    return ck_cstr();".to_owned(),
            Shape::TallocCtx => "    return ck_ctx();".to_owned(),
            Shape::Slot { .. } | Shape::VaList | Shape::Null => "    return NULL;".to_owned(),
            Shape::Obj { rec, .. } => format!("    return ck_read_obj({rec}, NULL);"),
            Shape::Items { elem, .. } => format!("    return ck_read_items({});", elem.c()),
            Shape::Bytes => "    size_t n;\n    return ck_buf(0, 0, &n);".to_owned(),
            Shape::Stream(st) => {
                let own = st.priv_shape().map(|p| self.reader(p, true));
                st.c_reader(own.as_deref())
            }
            Shape::List { elem } => {
                let r = self.reader(elem, owned);
                format!(
                    "    const char *t = ck_tok();\n    if (t[0] == 'N')\n        return NULL;\n    size_t n = strtoull(t + 1, NULL, 10);\n    {ty} v = malloc((n + 1) * sizeof *v);\n    if (!v)\n        ck_die(\"out of memory\");\n    for (size_t i = 0; i < n; i++)\n        v[i] = {r}();\n    ck_reg(v, n * sizeof *v, CK_OBJ);\n    ck_list(v, n);\n    return v;"
                )
            }
            Shape::StrList { c_type } => format!(
                "    const char *t = ck_tok();\n    if (t[0] == 'N')\n        return NULL;\n    size_t n = strtoull(t + 1, NULL, 10);\n    char **v = malloc((n + 1) * sizeof *v);\n    if (!v)\n        ck_die(\"out of memory\");\n    for (size_t i = 0; i < n; i++)\n        v[i] = ck_cstr();\n    v[n] = NULL;\n    ck_reg(v, (n + 1) * sizeof *v, CK_OBJ);\n    return ({c_type})v;"
            ),
            Shape::Format(kind) => {
                let mut b = String::from(
                    "    const char *t = ck_tok();\n    ck_fmt = (int)strtol(t + 1, NULL, 10);\n    switch (ck_fmt) {\n",
                );
                for (k, f) in kind.formats().iter().enumerate() {
                    let _ = writeln!(b, "    case {k}: return {};", format::c_literal(f));
                }
                b.push_str("    }\n    ck_die(\"bad format index\");\n    return NULL;");
                b
            }
            Shape::Struct { fields, .. } => {
                let mut b = format!("    {ty} v;\n    memset(&v, 0, sizeof v);\n");
                for f in fields {
                    if let Shape::Array { elem, len, .. } = &f.shape {
                        let r = self.reader(elem, owned);
                        let _ = writeln!(
                            b,
                            "    for (int i = 0; i < {len}; i++)\n        v.{}[i] = {r}();",
                            f.name
                        );
                    } else if f.shape != Shape::Null {
                        let r = self.reader(&f.shape, owned);
                        let _ = writeln!(b, "    v.{} = {r}();", f.name);
                    }
                }
                b.push_str("    return v;");
                b
            }
            // Reached only through the struct case above.
            Shape::Array { elem, .. } => return self.reader(elem, owned),
            Shape::Ptr { pointee, .. } => {
                let r = self.reader(pointee, true);
                let t = pointee.c_type();
                format!(
                    "    const char *t = ck_tok();\n    if (t[0] == 'N')\n        return NULL;\n    {t} *p = malloc(sizeof({t}));\n    if (!p)\n        ck_die(\"out of memory\");\n    *p = {r}();\n    ck_reg(p, sizeof({t}), CK_OBJ);\n    return p;"
                )
            }
        };
        let name = self.name("rd");
        let _ = writeln!(self.defs, "static {ty} {name}(void)\n{{\n{body}\n}}\n");
        name
    }

    /// The body of the observer of a structure with these members.
    fn observe_fields(&mut self, fields: &[Field]) -> String {
        let mut b = String::from("    putchar('{');\n");
        for (i, f) in fields.iter().enumerate() {
            if i > 0 {
                b.push_str("    putchar(',');\n");
            }
            if let Shape::Array { elem, len, .. } = &f.shape {
                let o = self.observer(elem);
                let _ = writeln!(
                    b,
                    "    putchar('[');\n    for (int i = 0; i < {len}; i++) {{\n        {o}(v.{}[i]);\n        putchar(',');\n    }}\n    putchar(']');",
                    f.name
                );
            } else {
                let o = self.observer(&f.shape);
                // A member that is a pointer to a function converts
                // to the observer's `void *` only when told to.
                let cast = if f.shape == Shape::Null {
                    "(void *)"
                } else {
                    ""
                };
                let _ = writeln!(b, "    {o}({cast}v.{});", f.name);
            }
        }
        b.push_str("    putchar('}');");
        b
    }

    fn observer(&mut self, s: &Shape) -> String {
        let ty = s.c_type();
        let body = match s {
            Shape::Bool => "    printf(\"%d\", (int)v);".to_owned(),
            Shape::Int { ty: i, .. } => {
                if i.signed {
                    "    printf(\"%lld\", (long long)v);".to_owned()
                } else {
                    "    printf(\"%llu\", (unsigned long long)v);".to_owned()
                }
            }
            Shape::Float(FloatKind::Float) => "    ck_obs_f32(v);".to_owned(),
            Shape::Float(FloatKind::Double) => "    ck_obs_f64(v);".to_owned(),
            Shape::Bstr => "    ck_obs_bstr(v);".to_owned(),
            Shape::CStr => "    ck_obs_cstr(v);".to_owned(),
            Shape::TallocCtx
            | Shape::Slot { .. }
            | Shape::Format(_)
            | Shape::VaList
            | Shape::Bytes
            | Shape::Null
            | Shape::Items { .. }
            | Shape::StrList { .. } => "    ck_obs_ptr(v);".to_owned(),
            Shape::Obj { rec, .. } => format!("    ck_obs_obj({rec}, v);"),
            Shape::Stream(st) => {
                let own = st.priv_shape().map(|p| self.observer(p));
                st.c_observer(own.as_deref())
            }
            Shape::List { elem } => {
                let o = self.observer(elem);
                format!(
                    "    long n = ck_list_len(v);\n    if (n < 0) {{\n        ck_obs_ptr(v);\n        return;\n    }}\n    putchar('[');\n    for (long i = 0; i < n; i++) {{\n        {o}(v[i]);\n        putchar(',');\n    }}\n    putchar(']');"
                )
            }
            Shape::Struct { fields, .. } => self.observe_fields(fields),
            Shape::Array { elem, .. } => return self.observer(elem),
            Shape::Ptr { pointee, .. } => {
                let o = self.observer(pointee);
                format!(
                    "    if (!v) {{\n        fputs(\"null\", stdout);\n        return;\n    }}\n    putchar('*');\n    {o}(*v);"
                )
            }
        };
        let name = self.name("ob");
        let _ = writeln!(self.defs, "static void {name}({ty} v)\n{{\n{body}\n}}\n");
        name
    }
}

/// The C file that calls `function`. `includes` are the files whose text
/// defines it, as absolute paths, in the order to include them.
pub(crate) fn c_harness(includes: &[String], function: &str, plan: &Plan) -> String {
    let mut g = C::default();
    let mut read = String::new();
    let mut args = Vec::new();
    let mut after = String::new();
    let mut decls = Vec::new();
    for (i, (_, s)) in plan.params.iter().enumerate() {
        if *s == Shape::VaList {
            continue;
        }
        let r = g.reader(s, plan.owned.contains(&i));
        let _ = writeln!(read, "    {} a{i} = {r}();", s.c_type());
        args.push(format!("a{i}"));
        decls.push(format!("{} a{i}", s.c_type()));
        if matches!(s, Shape::Ptr { .. } | Shape::Stream(_)) {
            let o = g.observer(s);
            let _ = writeln!(after, "    fputs(\" a{i}=\", stdout);\n    {o}(a{i});");
        }
    }
    let formatted = plan.params.iter().find_map(|p| match p.1 {
        Shape::Format(k) => Some(k),
        _ => None,
    });
    let call = if formatted.is_some() {
        format!("ck_call({})", args.join(", "))
    } else {
        format!("{function}({})", args.join(", "))
    };
    let (catch, release) = around_call(plan);
    let ret = plan.ret.as_ref().map(|s| (s.c_type(), g.observer(s)));
    let mut s = c_prelude(includes, plan);
    s.push('\n');
    s.push_str(&g.defs);
    if let Some(kind) = formatted {
        s.push_str(&c_format_call(function, plan, kind, &args, &decls));
    }
    let _ = write!(
        s,
        "static void ck_case(int expect_abort)\n{{\n    ck_nslots = 0;\n{read}    if (expect_abort) {{\n        fflush(stdout);\n        pid_t pid = fork();\n        if (pid < 0)\n            ck_die(\"fork failed\");\n        if (pid == 0) {{\n            alarm(CK_SECONDS - 1);\n            prctl(PR_SET_DUMPABLE, 0);\n            if (!freopen(\"/dev/null\", \"w\", stderr))\n                _exit(4);\n            {catch}(void){call};\n            _exit(0);\n        }}\n        int st = 0;\n        waitpid(pid, &st, 0);\n        if (WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT)\n            fputs(\"aborted\", stdout);\n        else if (WIFSIGNALED(st) && WTERMSIG(st) == SIGALRM)\n            fputs(\"timeout\", stdout);\n        else if (WIFSIGNALED(st))\n            printf(\"signal %d\", WTERMSIG(st));\n        else\n            fputs(\"returned\", stdout);\n        return;\n    }}\n"
    );
    s.push_str(&c_call(plan, &call, ret.as_ref(), &catch, &release));
    s.push_str(&after);
    for (on, observe) in [
        (!plan.heap.records.is_empty(), "ck_obs_heap"),
        (!plan.streams.is_empty(), "ck_obs_term"),
        (true, "ck_obs_inputs"),
        (true, "ck_obs_slots"),
    ] {
        if on {
            let _ = writeln!(s, "    {observe}();");
        }
    }
    s.push_str("}\n");
    s
}

/// The call, and its result printed: the C type of the result and the
/// function that prints one are `ret`.
fn c_call(
    plan: &Plan,
    call: &str,
    ret: Option<&(String, String)>,
    catch: &str,
    release: &str,
) -> String {
    let Some((ty, o)) = ret else {
        return format!("    {catch}{call};\n    {release}fputs(\"ok\", stdout);\n");
    };
    // The function may return `const char *`; the harness only reads it.
    let cast = if matches!(plan.ret, Some(Shape::CStr)) {
        "(char *)"
    } else {
        ""
    };
    format!(
        "    {catch}{ty} r = {cast}{call};\n    {release}fputs(\"ok ret=\", stdout);\n    {o}(r);\n"
    )
}

/// What goes before and after the call, so that the functions the harness
/// takes the place of know that the call is running.
fn around_call(plan: &Plan) -> (String, String) {
    let flags = [
        (!plan.streams.is_empty(), "ck_catch"),
        (plan.alone, "ck_alone"),
    ];
    let set = |to: u8| {
        let mut s = String::new();
        for (_, flag) in flags.iter().filter(|(on, _)| *on) {
            let _ = write!(s, "{flag} = {to};\n    ");
        }
        s
    };
    (set(1), set(0))
}

/// The top of the harness: what it includes and the runtime it shares.
fn c_prelude(includes: &[String], plan: &Plan) -> String {
    // The harness uses POSIX (fork, alarm, clock_gettime), and the first
    // header anything includes fixes what the C library declares.
    let mut s = String::from(
        "#if !defined(_POSIX_C_SOURCE) && !defined(_GNU_SOURCE)\n#define _POSIX_C_SOURCE 200809L\n#endif\n",
    );
    for inc in includes {
        let _ = writeln!(s, "#include \"{inc}\"");
    }
    let stream = plan.any(&|x| matches!(x, Shape::Stream(_)));
    let heap = !plan.heap.records.is_empty();
    if stream || heap || plan.any(&|x| matches!(x, Shape::Bstr)) {
        s.push_str("#include \"misc/bstr.h\"\n#define CK_BSTR 1\n");
    }
    if stream || heap || plan.any(&|x| matches!(x, Shape::Bstr | Shape::TallocCtx)) {
        s.push_str("#define CK_TALLOC 1\n");
    }
    let _ = writeln!(s, "#define CK_SECONDS {CK_SECONDS}");
    s.push_str(C_RUNTIME);
    if stream {
        s.push_str("#define CK_STREAM_RUNTIME 1\n");
        s.push_str(crate::check::stream::C_RUNTIME);
    }
    if heap {
        s.push_str("#define CK_HEAP 1\n");
        s.push_str(crate::check::heap::C_TYPES);
        s.push_str(&plan.heap.c());
        s.push_str(crate::check::heap::C_RUNTIME);
    }
    if !plan.streams.is_empty() {
        s.push_str(terminal::C_RUNTIME);
    }
    if plan.alone {
        s.push_str(alone::C_RUNTIME);
    }
    s.push_str(C_MAIN);
    s
}

/// `ck_call`: reads the arguments the chosen format asks for and calls
/// the function with them, through `...` or through a `va_list` made by
/// `ck_vcall`.
fn c_format_call(
    function: &str,
    plan: &Plan,
    kind: format::Kind,
    args: &[String],
    decls: &[String],
) -> String {
    let ret = plan
        .ret
        .as_ref()
        .map_or_else(|| "void".to_owned(), Shape::c_type);
    let ret_kw = if ret == "void" { "" } else { "return " };
    let (mut s, target) = if plan.variadic {
        (String::new(), function)
    } else {
        (c_vcall(function, &ret, args, decls), "ck_vcall")
    };
    let _ = write!(
        s,
        "static {ret} ck_call({})\n{{\n    switch (ck_fmt) {{\n",
        decls.join(", ")
    );
    for (k, f) in kind.formats().iter().enumerate() {
        let _ = writeln!(s, "    case {k}: {{");
        let extra = c_format_args(&mut s, kind, f);
        let all: Vec<String> = args.iter().cloned().chain(extra).collect();
        let _ = writeln!(s, "        {ret_kw}{target}({});", all.join(", "));
        if ret == "void" {
            s.push_str("        return;\n");
        }
        s.push_str("    }\n");
    }
    s.push_str("    }\n    ck_die(\"bad format index\");\n");
    if ret != "void" {
        let _ = writeln!(s, "    return ({ret}){{0}};");
    }
    s.push_str("}\n\n");
    s
}

/// `ck_vcall`: passes its `...` on to `function` as a `va_list`.
fn c_vcall(function: &str, ret: &str, args: &[String], decls: &[String]) -> String {
    let last = args.last().cloned().unwrap_or_default();
    format!(
        "static {ret} ck_vcall({}, ...)\n{{\n    va_list ap;\n    va_start(ap, {last});\n    {}{function}({}, ap);\n    va_end(ap);\n{}}}\n\n",
        decls.join(", "),
        if ret == "void" {
            String::new()
        } else {
            format!("{ret} r = ")
        },
        args.join(", "),
        if ret == "void" { "" } else { "    return r;\n" },
    )
}

/// Writes to `s` the reads of the arguments the format `f` asks for, and
/// returns how to pass them.
fn c_format_args(s: &mut String, kind: format::Kind, f: &str) -> Vec<String> {
    let mut extra = Vec::new();
    if kind == format::Kind::Scanf {
        for (i, t) in format::scanf_targets(f).into_iter().enumerate() {
            let _ = writeln!(s, "        unsigned char *x{i} = ck_slot({});", t.size);
            extra.push(format!("({} *)x{i}", t.pointee));
        }
    }
    let printf = if kind == format::Kind::Printf {
        format::printf_args(f)
    } else {
        Vec::new()
    };
    for (i, a) in printf.into_iter().enumerate() {
        let read = match a {
            format::Arg::Double => "ck_f64()".to_owned(),
            format::Arg::Str => "ck_cstr()".to_owned(),
            _ if a.int().is_some_and(|x| x.1) => format!("({})ck_sint()", a.c_type()),
            _ => format!("({})ck_uint()", a.c_type()),
        };
        let _ = writeln!(s, "        {} x{i} = {read};", a.c_type());
        extra.push(format!("x{i}"));
    }
    extra
}
