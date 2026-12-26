//! The contract of `realpath` (equiv/Equiv/Files.lean, `realpath`,
//! `PathsFit` and `CwdSmall`) against glibc and the port's own world (rmpv
//! `crates/misc/src/real`, `RealHost`, which this program links and calls).
//!
//! The contract claims, in words:
//! * `realpath (path, NULL)` returns NULL exactly where the world's gives no
//!   path, and otherwise the start of an allocation of `malloc`'s that holds
//!   the world's path, with no NUL in it, and a NUL: `free` takes it, and no
//!   two calls return the same one;
//! * it writes no byte of the path it is handed.
//!
//! Two hypotheses bound what the world gives: a path the world resolves, and
//! the working directory as `mp_getcwd` finds it, is shorter than 2^20 bytes
//! (`Equiv.allocBound`). The kernel refuses a path of 4096 bytes, but a
//! directory made and entered one name at a time can have a longer one, and
//! glibc finds it. So the theorem says nothing of mpv started in a directory
//! whose path has about 2^20 bytes or more; it holds everywhere else.
//!
//! The check makes each call twice, in C and through the port's world, and
//! compares: on files, directories, links to each, a link to itself, a
//! chain of links, a missing file, a path through a file, the empty path,
//! `.` and `..` in each place, a name of 300 bytes, and in a directory whose
//! path grows to 12000 bytes.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, into the directory T):
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     realpath_check.rs
//!   ./realpath_check
//! It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
//!   realpath: 576 cases, 288 none, 0 differ, longest 11884 bytes
//!   mp_getcwd: 60 cases, longest 11884 bytes
//! and exits 0.
//!
//! With `--cfg plant_missing` the C side resolves a path whose last name is
//! missing too, as `realpath -m` does (a planted bug), and with
//! `--cfg plant_static` it returns one buffer of its own for every call (a
//! planted bug): 67 and 288 cases differ, and it exits with 1. Add
//! `--check-cfg 'cfg(plant_missing, plant_static)'` to each.

use std::ffi::{CStr, CString, c_char, c_void};
use std::os::unix::ffi::OsStrExt as _;

use rmpv_misc::host::Host as _;
use rmpv_misc::path_utils::mp_getcwd;
use rmpv_misc::real::RealHost;

const BOUND: usize = 1 << 20;

unsafe extern "C" {
    #[link_name = "realpath"]
    fn libc_realpath(path: *const c_char, out: *mut c_char) -> *mut c_char;
    fn free(p: *mut c_void);
}

/// The call checked.
#[cfg(not(any(plant_missing, plant_static)))]
unsafe fn realpath(path: *const c_char) -> *mut c_char {
    unsafe { libc_realpath(path, std::ptr::null_mut()) }
}

#[cfg(plant_missing)]
unsafe fn realpath(path: *const c_char) -> *mut c_char {
    let r = unsafe { libc_realpath(path, std::ptr::null_mut()) };
    if !r.is_null() {
        return r;
    }
    let bytes = unsafe { CStr::from_ptr(path) }.to_bytes();
    let Some(cut) = bytes.iter().rposition(|b| *b == b'/') else {
        return r;
    };
    let up = CString::new(&bytes[..cut]).unwrap();
    let up = unsafe { libc_realpath(up.as_ptr(), std::ptr::null_mut()) };
    if up.is_null() {
        return up;
    }
    let mut out = unsafe { CStr::from_ptr(up) }.to_bytes().to_vec();
    unsafe { free(up.cast()) };
    out.extend_from_slice(&bytes[cut..]);
    CString::new(out).unwrap().into_raw()
}

#[cfg(plant_static)]
unsafe fn realpath(path: *const c_char) -> *mut c_char {
    static BUF: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let buf = *BUF.get_or_init(|| CString::new(vec![b'x'; 70000]).unwrap().into_raw() as usize);
    let r = unsafe { libc_realpath(path, std::ptr::null_mut()) };
    if r.is_null() {
        return r;
    }
    let n = unsafe { CStr::from_ptr(r) }.to_bytes_with_nul().len();
    unsafe { std::ptr::copy_nonoverlapping(r, buf as *mut c_char, n) };
    buf as *mut c_char
}

/// What the check has seen.
#[derive(Default)]
struct Count {
    cases: u32,
    none: u32,
    differ: u32,
    longest: usize,
}

impl Count {
    fn add(&mut self, host: &mut RealHost, path: &[u8]) {
        let c_path = CString::new(path).unwrap();
        // Two calls, so that their results can be compared; the leak of a
        // planted buffer is no matter.
        let (r, again) = unsafe { (realpath(c_path.as_ptr()), realpath(c_path.as_ptr())) };
        let world = host.realpath(path);
        let same = if r.is_null() {
            again.is_null() && world.is_none()
        } else {
            let text = unsafe { CStr::from_ptr(r) }.to_bytes();
            r != again
                && world.as_deref() == Some(text)
                && unsafe { CStr::from_ptr(again) }.to_bytes() == text
        };
        let len = world.as_ref().map_or(0, Vec::len);
        self.cases += 1;
        self.none += u32::from(world.is_none());
        self.differ += u32::from(!same || c_path.as_bytes() != path || len >= BOUND);
        self.longest = self.longest.max(len);
        if !r.is_null() && r != again {
            unsafe {
                free(r.cast());
                free(again.cast());
            }
        }
    }
}

fn main() {
    let root = std::env::temp_dir().join(format!("realpath-check-{}", std::process::id()));
    std::fs::create_dir_all(root.join("dir/in")).unwrap();
    std::fs::write(root.join("file"), b"bytes").unwrap();
    let link = |to: &str, at: &str| std::os::unix::fs::symlink(to, root.join(at)).unwrap();
    link("file", "to-file");
    link("dir/in", "to-dir");
    link("loop", "loop");
    link("no-such", "to-none");
    link("to-file", "chain0");
    for i in 1..60 {
        link(&format!("chain{}", i - 1), &format!("chain{i}"));
    }
    std::env::set_current_dir(&root).unwrap();

    let mut host = RealHost::new();
    let mut seen = Count::default();
    let long = "n".repeat(300);
    let mut names: Vec<String> = [
        "", ".", "..", "/", "//", "file", "file/", "file/.", "file/..", "dir", "dir/", "dir/.",
        "dir/..",
        "dir/in/../../file", "dir//in", "./dir/./in", "to-file", "to-file/", "to-dir", "to-dir/..",
        "to-dir/../in", "loop", "loop/x", "to-none", "no-such", "no-such/..", "dir/no-such",
        "dir/no-such/..", "/no/such", "/etc/..", "\u{e9}",
    ]
    .map(str::to_owned)
    .to_vec();
    names.push(long);
    names.extend((0..60).map(|i| format!("chain{i}")));
    let at = root.as_os_str().as_bytes();
    for name in &names {
        seen.add(&mut host, name.as_bytes());
        seen.add(&mut host, &[at, b"/", name.as_bytes()].concat());
        seen.add(&mut host, &[at, b"/dir/../", name.as_bytes()].concat());
    }

    // The working directory, and paths in it, as it gets longer.
    let mut cwd = 0;
    let mut long_cwd = 0;
    let name = "d".repeat(200);
    let mut depth = 0;
    while depth < 60 {
        for p in ["", ".", "..", "x/..", &name] {
            seen.add(&mut host, p.as_bytes());
        }
        let wd = mp_getcwd(&mut host);
        cwd += 1;
        long_cwd = long_cwd.max(wd.map_or(0, |w| w.len()));
        std::fs::create_dir(&name).unwrap();
        std::env::set_current_dir(&name).unwrap();
        depth += 1;
    }
    for _ in 0..depth {
        std::env::set_current_dir("..").unwrap();
        std::fs::remove_dir(&name).unwrap();
    }
    std::env::set_current_dir("/").unwrap();
    std::fs::remove_dir_all(&root).unwrap();

    println!(
        "realpath: {} cases, {} none, {} differ, longest {} bytes",
        seen.cases, seen.none, seen.differ, seen.longest
    );
    println!("mp_getcwd: {cwd} cases, longest {long_cwd} bytes");
    if seen.differ != 0 || long_cwd >= BOUND {
        std::process::exit(1);
    }
}
