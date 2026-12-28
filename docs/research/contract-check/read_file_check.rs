//! The contract `Equiv.Contract.readFile` (equiv/Equiv/CookieFile.lean)
//! against mpv's compiled `stream_read_file2`: an assumption on a function
//! of mpv's own that `load_cookies_from` of cookies.c calls.
//!
//! The contract says of `stream_read_file2 (filename, ctx, flags, global,
//! max)`, for a `max` of 999 or more: where the port's function gives no
//! text, the C function returns a NULL `start` and leaves no new live
//! block; where the port gives a text, it returns the same bytes in a new
//! talloc block under `ctx`, with no destructor, aligned to 16 bytes, one
//! byte longer than the text and with a NUL there, no other new block is
//! live, and the text has `max` bytes or fewer. The blocks from before the
//! call are as they were.
//!
//! The check calls both sides on the same files: files of a known size,
//! `/proc` files and pipes (`fd://`), whose size `stream_get_size` does not
//! know, `memory://` and `hex://` URLs, `null://`, a directory, a missing
//! file and a URL of no protocol; each with 5 sets of flags, a `ctx` that is
//! NULL or not, and values of `max` from 0 to 1000000. For a `max` below
//! 999 it checks every claim but the last. It counts how often the last is
//! false there: that is why the contract has its premise (the first buffer
//! of `stream_read_complete` has 1000 bytes where the size is not known).
//!
//! Build and run (B the mpv build, R rmpv, whose `rmpv-stream` is built
//! first with `cargo +1.98.0 build --release -p rmpv-stream --locked` and
//! `CARGO_TARGET_DIR=$T`):
//!   cc -std=gnu11 -O1 @$B/harness.rsp -c -o read_file_check_c.o read_file_check.c
//!   ar rcs libread_file_check_c.a read_file_check_c.o
//!   rustc +1.98.0 --edition 2024 -O -L . -L $T/release/deps \
//!     --extern rmpv_stream=$(ls $T/release/deps/librmpv_stream-*.rlib) \
//!     -C link-arg=-Wl,--wrap=malloc,--wrap=calloc,--wrap=realloc,--wrap=free \
//!     -C link-arg=$B/libmpv.a -C link-arg=@$B/harness-link.rsp read_file_check.rs
//!   ./read_file_check
//! It exits 0 when nothing differs. Built with `--cfg plant` (and
//! `--check-cfg 'cfg(plant)'`), it checks the claim without the premise, as
//! the contract had it at first; with `--cfg plant_size` it expects a block
//! as long as the text. Each exits 1.
//!
//! Run on 2026-12-28 with mpv's build of formal/.mpv and rmpv 578f6b4:
//!   read_file: 6720 calls, 3850 with a text, 0 differ
//!   read_file: of 3360 calls with max below 999, 290 give more than max bytes
//! With `--cfg plant` 290 of the calls differ, and with `--cfg plant_size`
//! 3850.

use std::ffi::{CString, c_char, c_int};
use std::io::Write;
use std::os::fd::AsRawFd;

use rmpv_stream::real::RealHost;
use rmpv_stream::real::global::{mpv_global_with, options_default};
use rmpv_stream::stream::stream_read_file2;

/// `struct left` of read_file_check.c.
#[repr(C)]
#[derive(Default, Debug)]
struct Left {
    none: c_int,
    len: usize,
    others: c_int,
    old_same: c_int,
    is_new: c_int,
    parent: c_int,
    bare: c_int,
    aligned: c_int,
    size: c_int,
    nul: c_int,
}

#[link(name = "read_file_check_c", kind = "static")]
unsafe extern "C" {
    fn rf_init() -> c_int;
    fn rf_done();
    fn rf_read(
        filename: *const c_char,
        bare: c_int,
        flags: c_int,
        max: c_int,
        out: *mut u8,
        cap: usize,
        left: *mut Left,
    );
}

/// The largest text the check reads.
const CAP: usize = 1 << 21;

/// Where the bytes come from.
enum Source {
    /// A URL that gives the same bytes each time.
    Url(&'static str, String),
    /// A new pipe that holds these bytes, for each side.
    Pipe(Vec<u8>),
}

/// Bytes with every value among them, NUL and newline too.
fn bytes(n: usize) -> Vec<u8> {
    let mut x = 0x9e37_79b9_u32 ^ n as u32;
    (0..n)
        .map(|_| {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            (x >> 8) as u8
        })
        .collect()
}

const SIZES: [usize; 14] = [
    0, 1, 5, 124, 125, 998, 999, 1000, 1001, 1499, 1500, 1501, 4096, 60_000,
];

fn sources(dir: &str) -> Vec<Source> {
    let mut out = Vec::new();
    for n in SIZES.into_iter().chain([999_999, 1_000_000, 1_000_001]) {
        let path = format!("{dir}/f{n}");
        std::fs::write(&path, bytes(n)).unwrap();
        out.push(Source::Url("a file", path));
    }
    for n in SIZES {
        out.push(Source::Pipe(bytes(n)));
    }
    for p in [
        "version",
        "filesystems",
        "devices",
        "cmdline",
        "sys/kernel/ostype",
    ] {
        out.push(Source::Url("a /proc file", format!("/proc/{p}")));
    }
    for u in [
        "memory://",
        "memory://abc",
        "hex://",
        "hex://00ff41",
        "hex://0",
        "null://",
        "nosuch://x",
        "",
        "file://",
        "slice://0-2@memory://abc",
    ] {
        out.push(Source::Url("another URL", u.to_owned()));
    }
    out.push(Source::Url("a directory", dir.to_owned()));
    out.push(Source::Url("a missing file", format!("{dir}/none")));
    out
}

/// The URL for one side, and the end of the pipe it names.
fn url_of(s: &Source) -> (String, Option<std::io::PipeReader>) {
    match s {
        Source::Url(_, u) => (u.clone(), None),
        Source::Pipe(data) => {
            let (r, mut w) = std::io::pipe().unwrap();
            w.write_all(data).unwrap();
            (format!("fd://{}", r.as_raw_fd()), Some(r))
        }
    }
}

/// The claims of the contract that a call does not keep.
fn broken(left: &Left, c: Option<&[u8]>, port: Option<&[u8]>, max: i32) -> Vec<&'static str> {
    let mut out = Vec::new();
    let mut claim = |ok: bool, what: &'static str| {
        if !ok {
            out.push(what);
        }
    };
    claim(c == port, "the port's bytes");
    claim(left.others == 0, "no other new live block");
    claim(left.old_same != 0, "the old blocks as they were");
    if let Some(t) = c {
        claim(left.is_new != 0, "a new block");
        claim(left.parent != 0, "under ctx");
        claim(left.bare != 0, "no destructor");
        claim(left.aligned != 0, "aligned to 16");
        claim((left.size != 0) != cfg!(plant_size), "one byte longer");
        claim(left.nul != 0, "a NUL");
        claim(
            (max < 999 && !cfg!(plant)) || t.len() <= max as usize,
            "max bytes or fewer",
        );
    }
    out
}

fn main() {
    // SAFETY: the core is made once, before any call.
    if unsafe { rf_init() } != 0 {
        eprintln!("no mpv core, or another ta_header");
        std::process::exit(2);
    }
    let dir = std::env::temp_dir().join(format!("read-file-check-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let global = mpv_global_with(options_default(), true);
    let flags = [
        ("STREAM_ORIGIN_DIRECT", 1 << 2),
        ("load_cookies_from's", 68),
        ("STREAM_READ_FILE_FLAGS_DEFAULT", 1 << 2 | 1 << 5 | 1 << 6),
        ("and STREAM_ALLOW_PARTIAL_READ", 1 << 2 | 1 << 7),
        ("STREAM_ORIGIN_UNSAFE", 4 << 2),
    ];
    let maxes = [
        0, 1, 5, 124, 125, 126, 998, 999, 1000, 1001, 1500, 4096, 60_000, 1_000_000,
    ];
    let (mut calls, mut texts, mut differ, mut short, mut over) = (0, 0, 0, 0, 0);
    let mut buf = vec![0u8; CAP];
    for s in sources(dir.to_str().unwrap()) {
        for (_, flags) in flags {
            for max in maxes {
                for bare in [0, 1] {
                    let (url, _keep) = url_of(&s);
                    let c_url = CString::new(url.clone()).unwrap();
                    let mut left = Left::default();
                    // SAFETY: c_url is a C string, buf has CAP bytes, left
                    // is a `struct left`.
                    unsafe {
                        rf_read(
                            c_url.as_ptr(),
                            bare,
                            flags,
                            max,
                            buf.as_mut_ptr(),
                            CAP,
                            &raw mut left,
                        );
                    }
                    assert!(left.none != 0 || left.len <= CAP);
                    let c = (left.none == 0).then(|| &buf[..left.len]);
                    let (r_url, _keep) = url_of(&s);
                    let port =
                        stream_read_file2(&mut RealHost, r_url.as_bytes(), flags, &global, max);
                    calls += 1;
                    texts += usize::from(c.is_some());
                    short += usize::from(max < 999);
                    over += usize::from(max < 999 && c.is_some_and(|t| t.len() > max as usize));
                    let why = broken(&left, c, port.as_deref(), max);
                    if !why.is_empty() {
                        differ += 1;
                        if differ <= 8 {
                            let kind = match s {
                                Source::Url(k, _) => k,
                                Source::Pipe(_) => "a pipe",
                            };
                            println!(
                                "differs ({}): {kind} {url:?}, flags {flags}, max {max}: {} bytes, {left:?}",
                                why.join(", "),
                                left.len
                            );
                        }
                    }
                }
            }
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
    // SAFETY: no call follows.
    unsafe { rf_done() };
    println!("read_file: {calls} calls, {texts} with a text, {differ} differ");
    println!("read_file: of {short} calls with max below 999, {over} give more than max bytes");
    std::process::exit(i32::from(differ != 0));
}
