//! The contracts of FFmpeg's hash functions (equiv/Equiv/Hash.lean) against
//! the library and the port's own functions (rmpv `crates/misc/src/hash.rs`,
//! which this program links and calls), and the clause of `vsnprintf`'s
//! contract on the objects it leaves (equiv/Equiv/KinVa.lean).
//!
//! The contracts claim, in words:
//! * `av_hash_alloc (&ctx, "MD5")` and `(&ctx, "SHA256")` return 0 and store a
//!   pointer that is not NULL; `av_hash_get_size` gives 16 and 32;
//! * after `av_hash_init` and any `av_hash_update`s, `av_hash_final` writes
//!   the digest that the port's `md5` or `sha256` gives for all the bytes
//!   handed over, one after the other, and no byte past it, and a context
//!   may be started again;
//! * an update with no bytes takes NULL for their address;
//! * none writes a byte of the name or of the bytes it is handed;
//! * `av_hash_freep (&ctx)` stores NULL.
//!
//! The check hashes, with each algorithm, every length from 0 to 300 and
//! seven up to 1 MiB, each in one update, in two and in pieces of 1 to 97
//! bytes, twice with the same context, and compares the digests, 64 guard
//! bytes on each side of the room for them, and the bytes handed over.
//!
//! For the clause: `vsnprintf` must give back the memory it takes. The check
//! counts the bytes in use (`mallinfo2`) before and after 6 formats with 5
//! widths each, up to 100000 characters, which glibc prints with an
//! allocation of its own.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, into the directory T):
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps -l avutil \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     av_hash_check.rs
//!   ./av_hash_check
//! It prints, with Ubuntu's FFmpeg 6.1 and glibc 2.39 on x86-64:
//!   MD5: 924 digests of 16 bytes, 0 differ
//!   SHA256: 924 digests of 32 bytes, 0 differ
//!   vsnprintf: 30 calls, memory kept after 0 of the 5 widths
//! and exits 0. With `--cfg plant` the port's side forgets the last byte of a
//! digest's input of 64 bytes, a whole block (a planted bug: 3 digests of each
//! algorithm differ). It makes it exit with 1. Add `--check-cfg 'cfg(plant)'`.

use std::ffi::{CStr, c_char, c_int, c_void};

use rmpv_misc::hash::{md5, sha256};

unsafe extern "C" {
    fn av_hash_alloc(ctx: *mut *mut c_void, name: *const c_char) -> c_int;
    fn av_hash_get_size(ctx: *const c_void) -> c_int;
    fn av_hash_init(ctx: *mut c_void);
    fn av_hash_update(ctx: *mut c_void, src: *const u8, len: usize);
    fn av_hash_final(ctx: *mut c_void, dst: *mut u8);
    fn av_hash_freep(ctx: *mut *mut c_void);
    fn snprintf(buf: *mut c_char, size: usize, fmt: *const c_char, ...) -> c_int;
    fn mallinfo2() -> Mallinfo2;
}

#[repr(C)]
struct Mallinfo2 {
    fields: [usize; 10],
}

/// The bytes the program has allocated and not freed: `uordblks` and
/// `hblkhd`.
fn in_use() -> usize {
    let m = unsafe { mallinfo2() };
    m.fields[7] + m.fields[4]
}

const GUARD: usize = 64;

fn port(is_md5: bool, data: &[u8]) -> Vec<u8> {
    let n = if cfg!(plant) && data.len() == 64 { 63 } else { data.len() };
    if is_md5 { md5(&data[..n]).to_vec() } else { sha256(&data[..n]).to_vec() }
}

/// The digest of `data` by the library, in pieces that end where `cut` says,
/// with the guard bytes around it.
fn library(ctx: *mut c_void, size: usize, data: &[u8], cut: &dyn Fn(usize) -> usize) -> Vec<u8> {
    let mut room = vec![0xa5_u8; size + 2 * GUARD];
    unsafe {
        av_hash_init(ctx);
        if data.is_empty() {
            av_hash_update(ctx, std::ptr::null(), 0);
        }
        let mut at = 0;
        while at < data.len() {
            let end = cut(at).clamp(at + 1, data.len());
            av_hash_update(ctx, data[at..].as_ptr(), end - at);
            at = end;
        }
        av_hash_final(ctx, room[GUARD..].as_mut_ptr());
    }
    room
}

/// How many of the three digests of `n` bytes differ from the port's.
fn differ_at(ctx: *mut c_void, size: usize, is_md5: bool, n: usize) -> u32 {
    let data: Vec<u8> = (0..n).map(|i| (i * 7 + i / 251) as u8).collect();
    let kept = data.clone();
    let mut want = vec![0xa5_u8; GUARD];
    want.extend(port(is_md5, &data));
    want.resize(size + 2 * GUARD, 0xa5);
    let cuts: [&dyn Fn(usize) -> usize; 3] =
        [&|_| n, &|at| if at == 0 { n / 2 } else { n }, &|at| at + 1 + at % 97];
    let same = |cut| library(ctx, size, &data, cut) == want && data == kept;
    cuts.into_iter().map(|cut| u32::from(!same(cut))).sum()
}

fn digests(is_md5: bool, name: &CStr) -> bool {
    let kept_name = name.to_owned();
    let mut lengths: Vec<usize> = (0..=300).collect();
    lengths.extend([1000, 4096, 5001, 65535, 65536, 1_000_003, 1 << 20]);
    let mut ctx: *mut c_void = std::ptr::null_mut();
    let made = unsafe { av_hash_alloc(&raw mut ctx, name.as_ptr()) };
    assert!(made == 0 && !ctx.is_null());
    let size = unsafe { av_hash_get_size(ctx) } as usize;
    assert_eq!(size, if is_md5 { 16 } else { 32 });
    let differ: u32 = lengths.iter().map(|&n| differ_at(ctx, size, is_md5, n)).sum();
    unsafe { av_hash_freep(&raw mut ctx) };
    let cases = 3 * lengths.len();
    println!("{}: {cases} digests of {size} bytes, {differ} differ", name.to_str().unwrap());
    differ == 0 && ctx.is_null() && *name == *kept_name
}

fn memory() -> bool {
    let text = std::ffi::CString::new("t".repeat(3000)).unwrap();
    let mut buf = vec![0 as c_char; 200_000];
    let mut kept = 0;
    let mut calls = 0;
    // The first call may set up what the library keeps for good.
    for round in 0..2 {
        for width in [0, 2, 1000, 5000, 100_000] {
            let before = in_use();
            let b = buf.as_mut_ptr();
            let len = buf.len();
            unsafe {
                snprintf(b, len, c"%0*X".as_ptr(), width as c_int, 0xab_i32);
                snprintf(b, len, c"%-*d".as_ptr(), width as c_int, -5_i32);
                snprintf(b, len, c"%.*ld".as_ptr(), width as c_int, 77_i64);
                snprintf(b, len, c"%*s".as_ptr(), width as c_int, text.as_ptr());
                snprintf(b, len, c"%.*f".as_ptr(), width as c_int, 1.5_f64);
                snprintf(b, len, c"%0*g".as_ptr(), width as c_int, 1e300_f64);
            }
            if round == 1 {
                calls += 6;
                kept += u32::from(in_use() != before);
            }
        }
    }
    println!("vsnprintf: {calls} calls, memory kept after {kept} of the 5 widths");
    kept == 0
}

fn main() {
    let ok = digests(true, c"MD5") & digests(false, c"SHA256") & memory();
    std::process::exit(i32::from(!ok));
}
