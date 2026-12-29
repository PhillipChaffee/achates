//! The contracts about `errno` (equiv/Equiv/Errno.lean) against glibc and
//! the port's own world (rmpv `crates/misc/src/real`, `RealHost`, which
//! this program links and calls).
//!
//! C keeps `errno` in a word of the thread's memory at
//! `__errno_location ()`; the port keeps a number in its world, which it
//! asks for it (`errno`) and tells it (`set_errno`). The contracts claim, in
//! words:
//! * `errnoLocation`, `errnoSet`: `__errno_location ()` returns the same
//!   address every time and does not change the word; `errno` gives back
//!   what `set_errno` set, and gives it again when asked again;
//! * `WithErrno.getcwd`, `.stat`, `.open`, `.randomBytes`: the C callee and
//!   the world's method of the same name agree as the contracts without
//!   `errno` say (`Equiv/Host.lean`, `Equiv/Entropy.lean`), the C callee
//!   writes only its buffer and the word, and after a `getcwd`, `stat` or
//!   `open` that fails the word and the world hold the same number;
//! * `WithErrno.getenv`, `rawTime` (`Equiv/Entropy.lean`): `getenv` and
//!   `clock_gettime` do not change the word, and the string `getenv` points
//!   to shares no byte with it;
//! * `EnvFits`: no string of the environment has 1 MiB or more.
//!
//! The check makes each call twice, once in C and once through the port's
//! world, with both numbers set to one of 0, `ENOENT`, `EEXIST`, `EINVAL`,
//! `ERANGE` and 77 before. The port's own calls go through the same libc and
//! change the thread's word, so the check keeps the C side's in a variable
//! of its own around each C call. It compares the results, the bytes
//! written, 64 guard bytes on each side of the buffers, and, as the
//! contract says, the two numbers.
//! * `getcwd` for a size above 0 (for 0 glibc says `EINVAL` and the port
//!   `ERANGE`, so the contract asks for a size above 0), in a directory, in
//!   one that was removed, and in one whose path is longer than 4096 bytes.
//! * `stat` on 11 paths, `open` on 5 paths with 13 sets of flags and 4
//!   modes, each `open` in a directory made anew.
//!
//! It also counts, for `CwdFits`, the calls of the world's `getcwd` with a
//! size of 1 MiB or more that fail with `ERANGE`. For `EnvFits` it starts a
//! program with a longer and longer string in its environment: Linux refuses
//! (`E2BIG`) one of `MAX_ARG_STRLEN` bytes, 128 KiB, name and NUL included.
//! A program may give itself a longer one with `setenv`; mpv sets only
//! `PATH`, in its macOS bundle (`osdep/mac/app_hub.swift`).
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, into the directory T):
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps -l avutil \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     errno_check.rs
//!   ./errno_check
//! It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) and Ubuntu's FFmpeg
//! 6.1 on x86-64:
//!   getcwd: 804 cases, 558 fail, 0 differ; 0 of the world's do not fit in 1 MiB
//!   getcwd, a path of 5042 bytes: 402 cases, 330 fail, 0 differ; 0 of the world's do not fit in 1 MiB
//!   stat: 66 cases, 42 fail, 0 differ
//!   open: 1560 cases, 1104 fail, 0 differ
//!   getenv: 30 cases, 0 differ
//!   a program starts with a string of at most 131067 bytes in its environment, below 1 MiB
//!   av_random_bytes: 1200 cases, 0 fail, 0 differ
//!   clock_gettime: 1200 cases, 0 differ
//!   __errno_location: moved 0 times; set_errno: lost 0
//! and exits 0 (the temporary directory's name sets the lengths of the
//! paths, and so the first two counts). It found a bug in the port: before
//! rmpv's `os::getcwd` took its path from the standard library, it said
//! `ERANGE` for every size where the path is longer than `PATH_MAX`, so 72
//! cases of the second line differed and 6 of the world's did not fit.
//!
//! With `--cfg plant` the C side's word keeps its number through every
//! call, as the contracts of `Equiv/Host.lean` would have it (a planted
//! bug: 465, 275, 39 and 1012 cases of the first four lines differ). With
//! `--cfg plant_size` the check also asks for a size of 0 (a planted bug in
//! the contract: 12 and 6 cases of the first two lines differ). With
//! `--cfg plant_env` it asks that no string of the environment has 64 KiB (a
//! planted bug in `EnvFits`: a program starts with a longer one). Each makes
//! it exit with 1. Add `--check-cfg 'cfg(plant, plant_size, plant_env)'` to
//! each.

use std::ffi::{CString, c_char, c_int, c_uint, c_void};
use std::os::unix::fs::PermissionsExt as _;
use std::path::Path;

use rmpv_misc::host::Host as _;
use rmpv_misc::real::RealHost;

unsafe extern "C" {
    fn __errno_location() -> *mut c_int;
    fn getcwd(buf: *mut c_char, size: usize) -> *mut c_char;
    fn getenv(name: *const c_char) -> *const c_char;
    fn stat(path: *const c_char, st: *mut c_void) -> c_int;
    fn open(path: *const c_char, flags: c_int, ...) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn umask(mask: c_uint) -> c_uint;
    fn chdir(path: *const c_char) -> c_int;
    fn strlen(s: *const c_char) -> usize;
    fn clock_gettime(clock: c_int, tp: *mut [i64; 2]) -> c_int;
    fn av_random_bytes(buf: *mut u8, len: usize) -> c_int;
}

const GUARD: usize = 64;
const CANARY: u8 = 0xAA;
/// `Equiv.allocBound`: the size from which the path must fit.
const BOUND: usize = 1 << 20;
/// The size from which no string of the environment is.
const ENV_BOUND: usize = if cfg!(plant_env) { 1 << 16 } else { BOUND };
const NUMBERS: [c_int; 6] = [0, 2, 17, 22, 34, 77];

/// `n` bytes the callee may write, between guard bytes.
struct Buffer(Vec<u8>, usize);

impl Buffer {
    fn new(n: usize) -> Self {
        Self(vec![CANARY; n + 2 * GUARD], n)
    }
    fn at(&mut self) -> *mut u8 {
        self.0[GUARD..].as_mut_ptr()
    }
    fn bytes(&self) -> &[u8] {
        &self.0[GUARD..GUARD + self.1]
    }
    fn guarded(&self) -> bool {
        self.0[..GUARD].iter().chain(&self.0[GUARD + self.1..]).all(|b| *b == CANARY)
    }
}

/// The two sides, each with its `errno`; how often the word's address
/// changed, and whether a case differed.
struct Sides {
    host: RealHost,
    word: c_int,
    at: *mut c_int,
    moved: u64,
    failed: bool,
}

impl Sides {
    /// Both sides hold `v`.
    fn start(&mut self, v: c_int) {
        self.word = v;
        self.host.set_errno(v);
    }

    /// The C call `f` on the C side's word.
    fn c<T>(&mut self, f: impl FnOnce() -> T) -> T {
        let before = self.word;
        unsafe {
            self.moved += u64::from(__errno_location() != self.at);
            *self.at = self.word;
            let out = f();
            self.word = *self.at;
            self.moved += u64::from(__errno_location() != self.at);
            if cfg!(plant) {
                self.word = before;
            }
            out
        }
    }

    /// Both sides hold the same number.
    fn agree(&mut self) -> bool {
        self.word == self.host.errno() && self.word == self.host.errno()
    }

    /// Counts a case, and says which it was where the sides differ: in
    /// what `same` compares, or in the number after a call that `failed`.
    fn count(&mut self, tally: &mut [u64; 3], failed: bool, same: bool, what: impl Fn() -> String) {
        let same = same && (!failed || self.agree());
        tally[0] += 1;
        tally[1] += u64::from(failed);
        if !same {
            if tally[2] < 3 {
                println!("  differ: {}: C {} port {}", what(), self.word, self.host.errno());
            }
            tally[2] += 1;
            self.failed = true;
        }
    }
}

fn c_string(s: &[u8]) -> CString {
    CString::new(s).unwrap()
}

/// `getcwd` in the current directory for the sizes `ns`, and the calls of
/// the world's that do not fit in 1 MiB or more.
fn check_getcwd(s: &mut Sides, ns: &[usize], tally: &mut [u64; 3], unfit: &mut u64) {
    for &n in ns {
        for v in NUMBERS {
            s.start(v);
            let mut buf = Buffer::new(n);
            let p = buf.at();
            let r = s.c(|| unsafe { getcwd(p.cast(), n) });
            let y = s.host.getcwd(n);
            let same = buf.guarded()
                && match &y {
                    None => r.is_null(),
                    Some(wd) => {
                        r == p.cast()
                            && wd.len() < n
                            && buf.bytes()[..wd.len()] == wd[..]
                            && buf.bytes()[wd.len()] == 0
                    }
                };
            *unfit += u64::from(n >= BOUND && y.is_none() && s.host.errno() == 34);
            s.count(tally, r.is_null(), same, || format!("getcwd({n}) from {v}"));
        }
    }
}

fn check_stat(s: &mut Sides, tally: &mut [u64; 3], paths: &[&[u8]]) {
    for path in paths {
        for v in NUMBERS {
            s.start(v);
            let (name, mut st) = (c_string(path), Buffer::new(144));
            let p = st.at();
            let r = s.c(|| unsafe { stat(name.as_ptr(), p.cast()) });
            let y = s.host.stat(path);
            let word = |o: usize| u64::from_ne_bytes(st.bytes()[o..o + 8].try_into().unwrap());
            let mode = u32::from_ne_bytes(st.bytes()[24..28].try_into().unwrap());
            let same = st.guarded()
                && y.0 == (r == 0)
                && (!y.0 || (y.1, y.2, y.3) == (mode, word(0), word(8)));
            s.count(tally, r != 0, same, || format!("stat({}) from {v}", path.escape_ascii()));
        }
    }
}

/// A directory with a file, a directory and a dangling link, as each
/// `open` finds it.
fn prepare(dir: &Path) {
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir(dir).unwrap();
    std::fs::write(dir.join("file"), b"bytes").unwrap();
    std::fs::create_dir(dir.join("sub")).unwrap();
    std::os::unix::fs::symlink("nowhere", dir.join("dangling")).unwrap();
}

/// What an `open` left: the modes and sizes of the entries.
fn left(dir: &Path) -> Vec<(String, u32, u64)> {
    let mut out: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| {
            let (e, m) = (e.as_ref().unwrap(), e.as_ref().unwrap().metadata().unwrap());
            (e.file_name().into_string().unwrap(), m.permissions().mode(), m.len())
        })
        .collect();
    out.sort();
    out
}

fn check_open(s: &mut Sides, tally: &mut [u64; 3], dir: &Path) {
    let (write_only, rdwr, creat, excl, trunc, append) = (1, 2, 0o100, 0o200, 0o1000, 0o2000);
    let (directory, nofollow, cloexec) = (0o200_000, 0o400_000, 0o2_000_000);
    let flags = [
        0,
        cloexec,
        write_only,
        rdwr | cloexec,
        rdwr | creat | excl | cloexec,
        rdwr | creat | excl,
        write_only | creat,
        write_only | creat | trunc | cloexec,
        write_only | append,
        directory,
        directory | rdwr,
        nofollow,
        write_only | trunc,
    ];
    for name in ["file", "new", "sub", "dangling", "file/under"] {
        for f in flags {
            for mode in [0o600, 0o644, 0o777, 0] {
                for v in NUMBERS {
                    s.start(v);
                    let path = dir.join(name).into_os_string().into_encoded_bytes();
                    let text = c_string(&path);
                    prepare(dir);
                    let r = s.c(|| unsafe { open(text.as_ptr(), f, mode as c_int) });
                    unsafe { close(r) };
                    let after = left(dir);
                    prepare(dir);
                    let y = s.host.open(&path, f, mode);
                    unsafe { close(y) };
                    let same = r == y && after == left(dir);
                    s.count(tally, r < 0, same, || format!("open({name}, {f:o}, {mode:o}) from {v}"));
                }
            }
        }
    }
}

fn check_rest(s: &mut Sides, env: &mut [u64; 3], random: &mut [u64; 3], clock: &mut [u64; 3]) {
    for v in NUMBERS {
        for name in ["PATH", "HOME", "NO_SUCH_VARIABLE", "", "A=B"] {
            s.start(v);
            let text = c_string(name.as_bytes());
            let r = s.c(|| unsafe { getenv(text.as_ptr()) });
            let y = s.host.getenv(name.as_bytes());
            let same = match &y {
                None => r.is_null(),
                Some(x) => unsafe {
                    let end = r.addr() + strlen(r) + 1;
                    !r.is_null()
                        && std::slice::from_raw_parts(r.cast::<u8>(), strlen(r)) == &x[..]
                        && (end <= s.at.addr() || s.at.addr() + 4 <= r.addr())
                },
            };
            let kept = s.word == v;
            s.count(env, false, same && kept, || format!("getenv({name}) from {v}"));
        }
        for _ in 0..200 {
            s.start(v);
            let mut buf = Buffer::new(32);
            let p = buf.at();
            let r = s.c(|| unsafe { av_random_bytes(p, 32) });
            let y = s.host.av_random_bytes();
            let same = buf.guarded() && (r == 0) == y.is_some();
            random[1] += u64::from(r != 0);
            s.count(random, false, same, || format!("av_random_bytes from {v}"));
            s.start(v);
            // mpv's mp_raw_time_ns: clock_gettime (CLOCK_MONOTONIC_RAW).
            let mut now = [0; 2];
            let r = s.c(|| unsafe { clock_gettime(4, &raw mut now) });
            let same = s.host.mp_raw_time_ns() != 0 && r == 0 && s.word == v;
            s.count(clock, false, same, || format!("the clock from {v}"));
        }
    }
}

/// Whether a program starts with a string of `n` bytes in its environment.
fn starts(n: usize) -> bool {
    match std::process::Command::new("true").env("PWD", "a".repeat(n)).status() {
        Ok(status) => {
            assert!(status.success());
            true
        }
        Err(e) => {
            assert_eq!(e.raw_os_error(), Some(7), "not E2BIG");
            false
        }
    }
}

/// The longest string of the environment a program starts with, below 16
/// MiB: a program that starts with one starts with every shorter one.
fn longest() -> usize {
    let (mut yes, mut no) = (1, 1 << 24);
    assert!(starts(yes) && !starts(no));
    while yes + 1 < no {
        let mid = usize::midpoint(yes, no);
        if starts(mid) { yes = mid } else { no = mid }
    }
    yes
}

fn main() {
    unsafe { umask(0o022) };
    let at = unsafe { __errno_location() };
    let mut s = Sides { host: RealHost::new(), word: 0, at, moved: 0, failed: false };
    let mut unset = 0_u64;
    for v in (-300..300).chain([c_int::MIN, c_int::MAX]) {
        unsafe { *at = v };
        s.host.set_errno(v);
        let kept = s.host.errno() == v && s.host.errno() == v;
        unset += u64::from(!kept || unsafe { *__errno_location() } != v);
    }

    let home = std::env::current_dir().unwrap();
    let base = std::env::temp_dir().join(format!("errno-check-{}", std::process::id()));
    std::fs::create_dir(&base).unwrap();
    let (mut cwd, mut unfit) = ([0; 3], 0);
    let sizes = |len: usize| -> Vec<usize> {
        (usize::from(!cfg!(plant_size))..=40)
            .chain(len.saturating_sub(2).max(1)..len + 4)
            .chain([512, 4095, 4096, 4097])
            .chain((0..17).map(|k| 20 << k))
            .collect()
    };
    let len = |p: &Path| p.as_os_str().len();
    std::env::set_current_dir(&base).unwrap();
    check_getcwd(&mut s, &sizes(len(&base)), &mut cwd, &mut unfit);
    // A directory that was removed: ENOENT.
    let gone = base.join("gone");
    std::fs::create_dir(&gone).unwrap();
    std::env::set_current_dir(&gone).unwrap();
    std::fs::remove_dir(&gone).unwrap();
    check_getcwd(&mut s, &sizes(len(&gone)), &mut cwd, &mut unfit);
    println!(
        "getcwd: {} cases, {} fail, {} differ; {unfit} of the world's do not fit in 1 MiB",
        cwd[0], cwd[1], cwd[2]
    );
    // One whose path is longer than PATH_MAX, made a level at a time.
    std::env::set_current_dir(&base).unwrap();
    let (level, mut deep, mut far) = ("d".repeat(250), len(&base), [0; 3]);
    let next = c_string(level.as_bytes());
    while deep < 5000 {
        std::fs::create_dir(&level).unwrap();
        assert_eq!(unsafe { chdir(next.as_ptr()) }, 0);
        deep += level.len() + 1;
    }
    let mut unfit_far = 0;
    check_getcwd(&mut s, &sizes(deep), &mut far, &mut unfit_far);
    println!(
        "getcwd, a path of {deep} bytes: {} cases, {} fail, {} differ; {unfit_far} of the \
         world's do not fit in 1 MiB",
        far[0], far[1], far[2]
    );

    std::env::set_current_dir(&base).unwrap();
    prepare(&base.join("d"));
    let (long, name) = ([b'a'; 5000], [b'n'; 300]);
    let paths: [&[u8]; 11] = [
        b"d/file", b"d", b"/", b".", b"d/missing", b"", b"d/dangling", b"d/file/under", b"d/file/",
        &long, &name,
    ];
    let mut tally = [0; 3];
    check_stat(&mut s, &mut tally, &paths);
    println!("stat: {} cases, {} fail, {} differ", tally[0], tally[1], tally[2]);
    let mut tally = [0; 3];
    check_open(&mut s, &mut tally, &base.join("d"));
    println!("open: {} cases, {} fail, {} differ", tally[0], tally[1], tally[2]);
    let (mut env, mut random, mut clock) = ([0; 3], [0; 3], [0; 3]);
    check_rest(&mut s, &mut env, &mut random, &mut clock);
    println!("getenv: {} cases, {} differ", env[0], env[2]);
    let longest = longest();
    let long = longest >= ENV_BOUND;
    println!(
        "a program starts with a string of at most {longest} bytes in its environment, {} {}",
        if long { "not below" } else { "below" },
        if cfg!(plant_env) { "64 KiB" } else { "1 MiB" },
    );
    println!("av_random_bytes: {} cases, {} fail, {} differ", random[0], random[1], random[2]);
    println!("clock_gettime: {} cases, {} differ", clock[0], clock[2]);
    println!("__errno_location: moved {} times; set_errno: lost {unset}", s.moved);

    std::env::set_current_dir(&home).unwrap();
    std::fs::remove_dir_all(&base).unwrap();
    if s.failed || s.moved != 0 || unset != 0 || unfit + unfit_far != 0 || long {
        std::process::exit(1);
    }
}
