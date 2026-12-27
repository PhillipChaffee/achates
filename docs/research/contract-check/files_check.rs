//! The contracts of the calls that write a file (equiv/Equiv/Files.lean)
//! against glibc and the port's own world (rmpv `crates/misc/src/real`,
//! `RealHost`, which this program links and calls).
//!
//! The contracts claim, in words:
//! * `fdopen (fd, "wb")`: NULL exactly where the world's `fdopen` gives no
//!   stream;
//! * `fwrite (p, n, 1, stream)`, for at least one byte, and
//!   `fclose (stream)`: the results of the world's methods for the stream of
//!   the same descriptor;
//! * `close (fd)`, `unlink (path)`, `rename (old, new)`: the results of the
//!   world's methods;
//! * none writes a byte of the strings and bytes it is handed.
//! They say nothing of `errno`, and nothing of a stream after its `fclose`.
//!
//! The check makes each call twice, in C and through the port's world, each
//! side in a directory of its own that holds the same files, and compares
//! the results and, after an `fclose`, `unlink` or `rename`, what is in the
//! two directories.
//! * `fdopen` on descriptors opened for reading, for writing and for both,
//!   on one that was closed and on -1.
//! * `fwrite` and `fclose` of 1 to 20000 bytes, one write of 11 sizes, two or
//!   three of 6 sizes each, to a file, to `/dev/full`, to a pipe nobody
//!   reads, and to a file that may not grow past 5000 bytes
//!   (`RLIMIT_FSIZE`): the small writes fail only at the `fclose`.
//! * `close` on the descriptors of the first line.
//! * `unlink` and `rename` on a file, a missing one, a directory, a full
//!   directory, a link, a path through a file, the empty path, a name of 300
//!   bytes, and to another file system.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, into the directory T):
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     files_check.rs
//!   ./files_check
//! It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
//!   fdopen: 5 cases, 3 fail, 0 differ
//!   close: 5 cases, 2 fail, 0 differ
//!   fwrite: 2924 cases, 1227 fail, 0 differ
//!   fclose: 1052 cases, 290 fail, 0 differ
//!   unlink: 10 cases, 7 fail, 0 differ
//!   rename: 110 cases, 89 fail, 0 differ
//! and exits 0. It found a bug in the port: its stream kept the bytes of a
//! write that failed and tried them again at the `fclose`, which then failed
//! where glibc's does not.
//!
//! With `--cfg plant_buffer` the C side's stream has no buffer, so that a
//! write that fails does so at once (a planted bug: 716 cases of `fwrite` and
//! 290 of `fclose` differ). With `--cfg plant_remove` it calls `remove` for
//! `unlink`, which takes an empty directory too (a planted bug: 1 case of
//! `unlink` differs). Each makes it exit with 1. Add
//! `--check-cfg 'cfg(plant_buffer, plant_remove)'` to each.

use std::collections::BTreeMap;
use std::ffi::{CString, c_char, c_int, c_void};
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};

use rmpv_misc::host::Host as _;
use rmpv_misc::real::RealHost;

unsafe extern "C" {
    fn fdopen(fd: c_int, mode: *const c_char) -> *mut c_void;
    fn fwrite(p: *const c_void, size: usize, n: usize, f: *mut c_void) -> usize;
    fn fclose(f: *mut c_void) -> c_int;
    fn setvbuf(f: *mut c_void, buf: *mut c_char, mode: c_int, size: usize) -> c_int;
    fn open(path: *const c_char, flags: c_int, mode: u32) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn unlink(path: *const c_char) -> c_int;
    fn remove(path: *const c_char) -> c_int;
    fn rename(from: *const c_char, to: *const c_char) -> c_int;
    fn pipe(fds: *mut c_int) -> c_int;
    fn signal(sig: c_int, handler: usize) -> usize;
    fn setrlimit(resource: c_int, limits: *const [u64; 2]) -> c_int;
}

const O_RDONLY: c_int = 0;
const O_WRONLY: c_int = 1;
const O_RDWR: c_int = 2;
const O_CREAT: c_int = 0o100;

fn cstr(bytes: &[u8]) -> CString {
    CString::new(bytes).unwrap()
}

fn of(path: &Path) -> CString {
    cstr(path.as_os_str().as_bytes())
}

/// What a call's cases came to.
#[derive(Default)]
struct Count {
    cases: u32,
    fail: u32,
    differ: u32,
}

impl Count {
    fn add(&mut self, failed: bool, same: bool) {
        self.cases += 1;
        self.fail += u32::from(failed);
        self.differ += u32::from(!same);
    }

    fn print(&self, name: &str) -> bool {
        println!("{name}: {} cases, {} fail, {} differ", self.cases, self.fail, self.differ);
        self.differ == 0
    }
}

/// The files under `dir`, by their names, each with its bytes.
fn listing(dir: &Path) -> BTreeMap<PathBuf, Option<Vec<u8>>> {
    let mut out = BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            let name = p.strip_prefix(dir).unwrap().to_path_buf();
            if p.is_dir() && !p.is_symlink() {
                todo.push(p);
                out.insert(name, None);
            } else {
                out.insert(name, std::fs::read(&p).ok());
            }
        }
    }
    out
}

/// A descriptor of each kind, made anew.
fn descriptor(kind: usize, dir: &Path) -> c_int {
    let path = of(&dir.join("d"));
    let flags = [O_RDONLY, O_WRONLY, O_RDWR, O_WRONLY, 0];
    if kind == 4 {
        return -1;
    }
    unsafe {
        let fd = open(path.as_ptr(), flags[kind] | O_CREAT, 0o600);
        if kind == 3 {
            close(fd);
        }
        fd
    }
}

/// Where a stream writes.
#[derive(Clone, Copy, PartialEq)]
enum To {
    File,
    Full,
    Pipe,
    Short,
}

fn target(to: To, dir: &Path) -> c_int {
    unsafe {
        match to {
            To::File | To::Short => {
                open(of(&dir.join("w")).as_ptr(), O_WRONLY | O_CREAT, 0o600)
            }
            To::Full => open(c"/dev/full".as_ptr(), O_WRONLY, 0),
            To::Pipe => {
                let mut fds = [0; 2];
                assert_eq!(pipe(fds.as_mut_ptr()), 0);
                close(fds[0]);
                fds[1]
            }
        }
    }
}

fn limit(bytes: u64) {
    unsafe { assert_eq!(setrlimit(1, &[bytes, u64::MAX]), 0) };
}

/// The directory of each side.
struct Dirs {
    root: PathBuf,
    a: PathBuf,
    b: PathBuf,
}

impl Dirs {
    /// The files that each case starts with, on both sides.
    fn anew(&self) {
        let _ = std::fs::remove_dir_all(&self.root);
        for d in [&self.a, &self.b] {
            std::fs::create_dir_all(d.join("dir")).unwrap();
            std::fs::create_dir_all(d.join("full/in")).unwrap();
            std::fs::write(d.join("file"), b"bytes").unwrap();
            std::fs::write(d.join("other"), b"more").unwrap();
            std::os::unix::fs::symlink("file", d.join("link")).unwrap();
        }
    }
}

fn descriptors(dirs: &Dirs, host: &mut RealHost) -> bool {
    // The two sides must not take each other's descriptors: each side opens,
    // calls and closes before the other.
    let (mut opened, mut closed) = (Count::default(), Count::default());
    for kind in 0..5 {
        dirs.anew();
        let c = unsafe {
            let f = fdopen(descriptor(kind, &dirs.a), c"wb".as_ptr());
            if !f.is_null() {
                fclose(f);
            }
            !f.is_null()
        };
        let p = host.fdopen(descriptor(kind, &dirs.b), b"wb");
        if let Some(fs) = p {
            host.fclose(fs);
        }
        opened.add(!c, c == p.is_some());
        let c = unsafe { close(descriptor(kind, &dirs.a)) };
        let p = host.close(descriptor(kind, &dirs.b));
        closed.add(c != 0, c == p);
    }
    opened.print("fdopen") & closed.print("close")
}

/// The sizes of the writes to one stream.
fn runs() -> Vec<Vec<usize>> {
    let few = [1, 100, 4096, 5000, 8193, 20000];
    let mut runs: Vec<Vec<usize>> = [4095, 4097, 5001, 8191, 8192].map(|n| vec![n]).to_vec();
    for x in few {
        runs.push(vec![x]);
        for y in few {
            runs.push(vec![x, y]);
            runs.extend(few.map(|z| vec![x, y, z]));
        }
    }
    runs
}

fn writes(dirs: &Dirs, host: &mut RealHost) -> bool {
    let (mut written, mut ended) = (Count::default(), Count::default());
    for to in [To::File, To::Full, To::Pipe, To::Short] {
        for run in runs() {
            dirs.anew();
            let data: Vec<u8> = (0..20000).map(|i| (i % 251) as u8).collect();
            let kept = data.clone();
            limit(if to == To::Short { 5000 } else { u64::MAX });
            unsafe {
                let f = fdopen(target(to, &dirs.a), c"wb".as_ptr());
                assert!(!f.is_null());
                if cfg!(plant_buffer) {
                    setvbuf(f, std::ptr::null_mut(), 2, 0);
                }
                let c: Vec<usize> =
                    run.iter().map(|n| fwrite(data.as_ptr().cast(), *n, 1, f)).collect();
                let end = fclose(f);
                let fs = host.fdopen(target(to, &dirs.b), b"wb").unwrap();
                let p: Vec<usize> = run.iter().map(|n| host.fwrite(&data[..*n], fs)).collect();
                let port_end = host.fclose(fs);
                limit(u64::MAX);
                for (x, y) in c.iter().zip(&p) {
                    written.add(*x == 0, x == y && data == kept);
                }
                ended.add(end != 0, end == port_end && listing(&dirs.a) == listing(&dirs.b));
            }
        }
    }
    written.print("fwrite") & ended.print("fclose")
}

/// The names in a side's directory; `LONG` stands for one of 300 bytes.
const NAMES: [&str; 10] =
    ["file", "missing", "dir", "full", "link", "file/x", "", "LONG", "other", "dir/new"];

/// The empty name is the empty path.
fn at(d: &Path, n: &str) -> PathBuf {
    match n {
        "" => PathBuf::new(),
        "LONG" => d.join("n".repeat(300)),
        _ => d.join(n),
    }
}

fn unlinks(dirs: &Dirs, host: &mut RealHost) -> bool {
    let mut unlinked = Count::default();
    for n in NAMES {
        dirs.anew();
        let (x, y) = (of(&at(&dirs.a, n)), of(&at(&dirs.b, n)));
        let kept = x.clone();
        let c = unsafe {
            if cfg!(plant_remove) { remove(x.as_ptr()) } else { unlink(x.as_ptr()) }
        };
        let p = host.unlink(y.to_bytes());
        unlinked.add(c != 0, c == p && x == kept && listing(&dirs.a) == listing(&dirs.b));
    }
    unlinked.print("unlink")
}

fn renames(dirs: &Dirs, host: &mut RealHost) -> bool {
    let elsewhere = PathBuf::from(format!("/dev/shm/files-check-{}", std::process::id()));
    let mut renamed = Count::default();
    for from in NAMES {
        for to in NAMES.iter().copied().chain(["ELSEWHERE"]) {
            dirs.anew();
            let target = |d: &Path, side: &str| {
                if to == "ELSEWHERE" { elsewhere.with_extension(side) } else { at(d, to) }
            };
            let (x, y) = (of(&at(&dirs.a, from)), of(&at(&dirs.b, from)));
            let (s, t) = (of(&target(&dirs.a, "c")), of(&target(&dirs.b, "p")));
            let c = unsafe { rename(x.as_ptr(), s.as_ptr()) };
            let p = host.rename(y.to_bytes(), t.to_bytes());
            renamed.add(c != 0, c == p && listing(&dirs.a) == listing(&dirs.b));
        }
    }
    renamed.print("rename")
}

fn main() {
    let root = std::env::temp_dir().join(format!("files-check-{}", std::process::id()));
    let dirs = Dirs { a: root.join("c"), b: root.join("p"), root };
    unsafe {
        signal(13, 1); // SIGPIPE ignored, as mpv does
        signal(25, 1); // SIGXFSZ ignored, so that a write past the limit fails
    }
    let mut host = RealHost::new();
    let ok = descriptors(&dirs, &mut host)
        & writes(&dirs, &mut host)
        & unlinks(&dirs, &mut host)
        & renames(&dirs, &mut host);
    let _ = std::fs::remove_dir_all(&dirs.root);
    std::process::exit(i32::from(!ok));
}
