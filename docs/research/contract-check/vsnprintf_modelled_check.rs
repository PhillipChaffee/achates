//! The hypothesis `h_<args>_modelled` of the theorems of mpv's
//! `bstr_xappend_vasprintf` and `bstr_xappend_asprintf`
//! (src/equiv/printf.rs) at every call of the two in mpv's `misc/` and
//! `stream/`: the port's `cprintf::vsnprintf` formats the call's format
//! with its arguments, or fails where glibc fails (`Failed`); it refuses
//! no conversion as one it does not model (`Unsupported`) and no argument
//! as of another kind than its conversion reads (`BadArgument`).
//!
//! The theorems take it as a hypothesis because the port refuses what it
//! does not model, which C does not refuse, and the contract of
//! `vsnprintf` says nothing of those calls. This check shows the theorems
//! cover mpv's calls: for each, its format and random arguments of the C
//! types it passes, after the default argument promotions, as the
//! contract relates them (`ArgIs`: an `int` as `Int`, an `int64_t` as
//! `Long`, a `double` as its bits, a C string as its bytes). It reads
//! mpv's sources (its argument): it fails where a call it lists is not in
//! its file at its line, and where the two directories call either
//! function anywhere it does not list.
//!
//! Build and run (R is rmpv's checkout, T a target directory; the port
//! builds with R's toolchain, Rust 1.98.0):
//!   (cd $R && CARGO_TARGET_DIR=$T cargo build --release --locked -p rmpv-misc)
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     vsnprintf_modelled_check.rs
//!   ./vsnprintf_modelled_check $R/formal/.mpv
//! It prints:
//!   vsnprintf modelled: 7 calls, 700000 argument lists, 0 refused (0 failed as glibc fails)
//! Built with `--cfg plant`, it also lists a call that reads a wide
//! character (`%lc`), which the port does not model (a planted bug): it
//! reports that call's 100000 argument lists as refused, and exits 1:
//!   planted:0: the port refuses it: Unsupported(2)
//!   vsnprintf modelled: 8 calls, 800000 argument lists, 100000 refused (0 failed as glibc fails)
//! A call added to either directory, or a listed call that changes, also
//! makes it exit 1 (`stream/cookies.c:139 calls the printf pair and is not
//! listed`).

use std::path::Path;

use rmpv_misc::cprintf::{self, CArg, PrintfError};

/// One argument as the callee reads it, after the default promotions.
#[derive(Clone, Copy)]
enum Kind {
    /// An `unsigned char` or `uint8_t`, promoted to `int`.
    Byte,
    /// A `char`, promoted to `int`.
    Char,
    /// An `int`.
    Int,
    /// An `int64_t` (`long` on x86-64).
    Long,
    /// A `double`.
    Double,
    /// A C string.
    Str,
}

/// One call: its file under mpv's tree, its line, the text of the call
/// there, the format as the compiler sees it, and its arguments.
struct Call {
    file: &'static str,
    line: usize,
    text: &'static str,
    fmt: &'static [u8],
    args: &'static [Kind],
}

const CALLS: &[Call] = &[
    Call {
        file: "misc/hash.c",
        line: 39,
        text: "bstr_xappend_asprintf(talloc_ctx, &ret, \"%02X\", hash[n]);",
        fmt: b"%02X",
        args: &[Kind::Byte],
    },
    Call {
        file: "misc/json.c",
        line: 275,
        text: "bstr_xappend_asprintf(NULL, b, \"\\\\%c\", special_escape[cur[0]]);",
        fmt: b"\\%c",
        args: &[Kind::Char],
    },
    Call {
        file: "misc/json.c",
        line: 277,
        text: "bstr_xappend_asprintf(NULL, b, \"\\\\u%04x\", (unsigned char)cur[0]);",
        fmt: b"\\u%04x",
        args: &[Kind::Byte],
    },
    // `PRId64` is "ld" on x86-64 glibc (`__PRI64_PREFIX`).
    Call {
        file: "misc/json.c",
        line: 304,
        text: "bstr_xappend_asprintf(NULL, b, \"%\"PRId64, src->u.int64);",
        fmt: b"%ld",
        args: &[Kind::Long],
    },
    Call {
        file: "misc/json.c",
        line: 308,
        text: "bstr_xappend_asprintf(NULL, b, \"%s%f%s\", px, src->u.double_, px);",
        fmt: b"%s%f%s",
        args: &[Kind::Str, Kind::Double, Kind::Str],
    },
    // `BSTR_P(x)` is `(int)(x).len, (x).start ? (char *)(x).start : ""`.
    Call {
        file: "stream/network.c",
        line: 110,
        text: "bstr_xappend_asprintf(i, &i->headers, \"%.*s: %.*s\\n\", BSTR_P(name), BSTR_P(val));",
        fmt: b"%.*s: %.*s\n",
        args: &[Kind::Int, Kind::Str, Kind::Int, Kind::Str],
    },
    Call {
        file: "stream/network.c",
        line: 161,
        text: "bstr_xappend_asprintf(i, &i->packet, \"%s\\n\", i->meta_buf);",
        fmt: b"%s\n",
        args: &[Kind::Str],
    },
];

/// The planted call: a wide character, which the port does not model.
#[cfg(plant)]
const PLANTED: Call = Call {
    file: "planted",
    line: 0,
    text: "",
    fmt: b"\\u%04lc",
    args: &[Kind::Int],
};

/// The lines that name the two functions and are no call of them with a
/// format: their prototypes and definitions, and the variadic one's call
/// of the other, which hands on its caller's format and arguments.
const NOT_CALLS: &[(&str, usize)] = &[
    ("misc/bstr.h", 199),
    ("misc/bstr.h", 215),
    ("misc/bstr.c", 384),
    ("misc/bstr.c", 388),
    ("misc/bstr.c", 393),
];

/// A small deterministic generator (xorshift64*).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

/// An argument as the check owns it.
enum Arg {
    Int(i32),
    Long(i64),
    Double(f64),
    Str(Vec<u8>),
}

fn value(r: &mut Rng, k: Kind) -> Arg {
    match k {
        Kind::Byte => Arg::Int(r.below(256) as i32),
        Kind::Char => Arg::Int(r.below(256) as i32 - 128),
        Kind::Int => {
            let any = r.next() as i32;
            Arg::Int(*r.pick(&[0, 1, 5, -1, i32::MAX, i32::MIN, any]))
        }
        Kind::Long => {
            let any = r.next() as i64;
            Arg::Long(*r.pick(&[0, 1, -1, i64::MAX, i64::MIN, any]))
        }
        Kind::Double => {
            let any = f64::from_bits(r.next());
            Arg::Double(*r.pick(&[
                0.0,
                -0.0,
                1.5,
                -2.25,
                1e300,
                5e-324,
                f64::INFINITY,
                f64::NEG_INFINITY,
                f64::NAN,
                any,
            ]))
        }
        Kind::Str => {
            let n = r.below(20);
            Arg::Str(
                (0..n)
                    .map(|_| *r.pick(b"ab\"\\: \t\x01\x7f\xc3\xa9Z9"))
                    .collect(),
            )
        }
    }
}

/// Fails unless the line `c.line` of `c.file` under `root` holds the call.
fn listed(root: &Path, c: &Call) -> Result<(), String> {
    let text = std::fs::read_to_string(root.join(c.file)).map_err(|e| format!("{}: {e}", c.file))?;
    let line = text.lines().nth(c.line - 1).unwrap_or_default();
    if line.contains(c.text) {
        Ok(())
    } else {
        Err(format!("{}:{} is not `{}`", c.file, c.line, c.text))
    }
}

/// The lines (from 1) of `text` that call or declare one of the two
/// functions, outside comments.
fn naming_lines(text: &str) -> Vec<usize> {
    let names = ["bstr_xappend_asprintf(", "bstr_xappend_vasprintf("];
    text.lines()
        .enumerate()
        .filter(|(_, l)| {
            let t = l.trim_start();
            let comment = t.starts_with('*') || t.starts_with("//") || t.starts_with("/*");
            !comment && names.iter().any(|n| l.contains(n))
        })
        .map(|(k, _)| k + 1)
        .collect()
}

/// The `.c` and `.h` files of the directory `dir` under `root`, sorted.
fn sources(root: &Path, dir: &str) -> Vec<std::path::PathBuf> {
    let mut files: Vec<_> = std::fs::read_dir(root.join(dir))
        .map(|d| d.filter_map(|e| e.ok().map(|e| e.path())).collect())
        .unwrap_or_default();
    files.retain(|f| matches!(f.extension().and_then(|e| e.to_str()), Some("c" | "h")));
    files.sort();
    files
}

/// Every line of the `.c` and `.h` files under `misc/` and `stream/` that
/// calls or declares one of the two functions, outside comments.
fn naming(root: &Path) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    for dir in ["misc", "stream"] {
        for f in sources(root, dir) {
            let text = std::fs::read_to_string(&f).unwrap_or_default();
            let name = format!("{dir}/{}", f.file_name().and_then(|n| n.to_str()).unwrap_or_default());
            out.extend(naming_lines(&text).into_iter().map(|line| (name.clone(), line)));
        }
    }
    out
}

/// What is wrong with the list of calls against mpv's sources under
/// `root`: a listed call not at its line, or a call not listed.
fn unlisted(root: &Path) -> Vec<String> {
    let mut problems: Vec<String> = CALLS.iter().filter_map(|c| listed(root, c).err()).collect();
    for (f, line) in naming(root) {
        let known = CALLS.iter().any(|c| c.file == f && c.line == line)
            || NOT_CALLS.iter().any(|&(nf, nl)| nf == f && nl == line);
        if !known {
            problems.push(format!("{f}:{line} calls the printf pair and is not listed"));
        }
    }
    problems
}

/// The port's arguments for the check's own.
fn port_args(args: &[Arg]) -> Vec<CArg<'_>> {
    args.iter()
        .map(|a| match a {
            Arg::Int(v) => CArg::Int(*v),
            Arg::Long(v) => CArg::Long(*v),
            Arg::Double(v) => CArg::Double(v.to_bits()),
            Arg::Str(v) => CArg::Str(Some(v)),
        })
        .collect()
}

/// Runs the port's `vsnprintf` on the call `c` with 100,000 random
/// argument lists: how many it refused, how many failed as glibc fails,
/// and the first refusal.
fn run(r: &mut Rng, c: &Call) -> (u32, u32, Option<String>) {
    let (mut refused, mut failed, mut first) = (0, 0, None);
    for _ in 0..100_000 {
        let args: Vec<Arg> = c.args.iter().map(|&k| value(r, k)).collect();
        match cprintf::vsnprintf(c.fmt, &port_args(&args)) {
            Ok(_) => {}
            Err(PrintfError::Failed(_)) => failed += 1,
            Err(e) => {
                refused += 1;
                first.get_or_insert_with(|| format!("{}:{}: the port refuses it: {e:?}", c.file, c.line));
            }
        }
    }
    (refused, failed, first)
}

fn main() {
    let root = std::env::args().nth(1).expect("the path of mpv's tree");
    let mut problems = unlisted(Path::new(&root));
    #[cfg(plant)]
    let calls: Vec<&Call> = CALLS.iter().chain([&PLANTED]).collect();
    #[cfg(not(plant))]
    let calls: Vec<&Call> = CALLS.iter().collect();
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut refused, mut failed) = (0u32, 0u32);
    for c in &calls {
        let (n, f, first) = run(&mut r, c);
        refused += n;
        failed += f;
        problems.extend(first);
    }
    for p in &problems {
        println!("{p}");
    }
    println!(
        "vsnprintf modelled: {} calls, {} argument lists, {refused} refused ({failed} failed \
         as glibc fails)",
        calls.len(),
        calls.len() * 100_000
    );
    std::process::exit(i32::from(!problems.is_empty()));
}
