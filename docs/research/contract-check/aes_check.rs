//! The contracts of `av_aes_alloc`, `av_aes_init` and `av_aes_crypt`
//! (FFmpeg's `libavutil/aes.h`, which `stream_aes_ctr.c` calls) against the
//! port's own AES (rmpv `crates/stream/src/aes.rs`), on the compiled
//! FFmpeg the system's mpv links (`libavutil.so`).
//!
//! The contracts, in words, for encryption (`decrypt` 0, as
//! `stream_aes_ctr.c` calls them):
//! * `av_aes_alloc()` returns NULL, or a new block of `av_aes_size` (288)
//!   bytes that no other pointer reaches.
//!   The theorem of `parse_url` takes that it does not return NULL
//!   (`Equiv.Host.aesAlloc`), as every allocation of the C model succeeds,
//!   and that the pointer, stored into a member and read back, is the same.
//! * `av_aes_init(a, key, key_bits, 0)`, with `a` such a block and
//!   `key_bits / 8` bytes at `key`, returns a negative value where the
//!   port's `av_aes_init(key, key_bits)` is `None`. Where it is
//!   `Some(s)`, it returns 0, and the block at `a` holds the port's round
//!   keys from the last to the first (FFmpeg keeps them in that order for
//!   encryption): its 16 bytes at `16 * i` are those of the port's round
//!   key `s.rounds - i`, for `i` from 0 to `s.rounds`; and the `int` at
//!   byte 272 holds `s.rounds`. It writes no byte outside the block.
//! * `av_aes_crypt(a, dst, src, count, NULL, 0)`, with `a` as `av_aes_init`
//!   left it for `s`, writes into the `16 * count` bytes at `dst` what the
//!   port's `av_aes_crypt(s, buf, count)` leaves in `buf` from the bytes
//!   at `src`. It writes no other byte but the 32 of the block's `state`
//!   (bytes 240 to 271), which the next call does not read first. The
//!   theorem of `apply_keystream` takes this with `dst` the same as `src`,
//!   as `stream_aes_ctr.c` calls it, `count` from 0, and `buf` longer than
//!   the `16 * count` bytes (`Equiv.Host.aesCrypt`): the call changes only
//!   those.
//!
//! The check runs both on random keys of each length, and on the lengths
//! FFmpeg refuses (0 and negative ones too), and encrypts random blocks with each key, with guard
//! bytes around `dst` and a copy of the block at `a` before each call.
//!
//! Build and run, from this directory, in an achates checkout next to the
//! rmpv one (the port's `aes.rs` is named by a path relative to this file):
//!   rustc --edition 2024 -O -l avutil aes_check.rs && ./aes_check
//! It prints, with Ubuntu's FFmpeg 6.1 (`libavutil.so.58`) on x86-64:
//!   av_aes_size 288
//!   keys: 3000 (1000 of each length), 0 differ; refused lengths: 9, 0 differ
//!   blocks: 60000 calls, 0 differ, 0 stray writes
//! and exits 0. Built with `--cfg plant` (and `--check-cfg 'cfg(plant)'`),
//! the check expects the round keys in the port's own order, first to last
//! (a planted bug): every key differs, 3000 of 3000, and it exits 1. Add
//! `--check-cfg 'cfg(aeneas)'` to quiet the port's own `cfg` for Aeneas.

#![allow(dead_code)]

#[path = "../../../../rmpv/crates/stream/src/aes.rs"]
mod aes;

use std::ffi::{c_int, c_void};

unsafe extern "C" {
    fn av_aes_alloc() -> *mut c_void;
    fn av_aes_init(a: *mut c_void, key: *const u8, key_bits: c_int, decrypt: c_int) -> c_int;
    fn av_aes_crypt(
        a: *mut c_void,
        dst: *mut u8,
        src: *const u8,
        count: c_int,
        iv: *mut u8,
        decrypt: c_int,
    );
    fn av_free(p: *mut c_void);
    static av_aes_size: c_int;
}

/// A generator of random bytes (xorshift64*), seeded the same each run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

/// The bytes of the block at `a`.
fn block(a: *mut c_void, size: usize) -> Vec<u8> {
    unsafe { std::slice::from_raw_parts(a as *const u8, size).to_vec() }
}

/// What the contract says the block holds after `av_aes_init` for `s`:
/// the round keys last to first, then `rounds` at byte 272.
fn expected(s: &aes::AvAes) -> (Vec<u8>, i32) {
    let n = s.rounds as usize;
    let mut out = Vec::new();
    for i in 0..=n {
        let k = if cfg!(plant) { i } else { n - i };
        out.extend_from_slice(&s.round_key[16 * k..16 * k + 16]);
    }
    (out, s.rounds)
}

/// What the check counts.
#[derive(Default)]
struct Counts {
    keys: u32,
    key_diffs: u32,
    refused_diffs: u32,
    calls: u32,
    block_diffs: u32,
    stray: u32,
}

/// The lengths FFmpeg refuses: `av_aes_init` must fail exactly where the
/// port's gives `None`.
fn refused(rng: &mut Rng, n: &mut Counts) {
    for bits in [64, 127, 129, 0, 512, -1, -128, c_int::MIN, c_int::MAX] {
        let a = unsafe { av_aes_alloc() };
        assert!(!a.is_null());
        let key = rng.bytes(64);
        let r = unsafe { av_aes_init(a, key.as_ptr(), bits, 0) };
        if (r < 0) != aes::av_aes_init(&key[..(bits as usize / 8).min(64)], bits).is_none() {
            n.refused_diffs += 1;
        }
        unsafe { av_free(a) };
    }
}

/// One call of `av_aes_crypt` in place on the first `count` blocks of a
/// longer buffer, against the port's on the same bytes: the blocks, and the
/// bytes after them, which neither may write.
fn crypt_in_place(rng: &mut Rng, n: &mut Counts, a: *mut c_void, s: &aes::AvAes) {
    let count = (rng.next() % 5) as usize;
    let mut buf = rng.bytes(16 * count + 48);
    let mut c = buf.clone();
    unsafe {
        let p = c.as_mut_ptr();
        av_aes_crypt(a, p, p, count as c_int, std::ptr::null_mut(), 0);
    }
    aes::av_aes_crypt(s, &mut buf, count as i32);
    n.calls += 1;
    if c != buf {
        n.block_diffs += 1;
    }
}

/// One call of `av_aes_crypt` on `count` random blocks against the
/// port's, with guard bytes around `dst` and the block compared before
/// and after outside its state.
fn crypt_once(rng: &mut Rng, n: &mut Counts, a: *mut c_void, s: &aes::AvAes, size: usize) {
    let count = 1 + (rng.next() % 4) as usize;
    let src = rng.bytes(16 * count);
    let mut dst = vec![0xa5_u8; 16 * count + 32];
    let before = block(a, size);
    unsafe {
        av_aes_crypt(
            a,
            dst.as_mut_ptr().add(16),
            src.as_ptr(),
            count as c_int,
            std::ptr::null_mut(),
            0,
        );
    }
    let mut buf = src.clone();
    aes::av_aes_crypt(s, &mut buf, count as i32);
    n.calls += 1;
    if dst[16..16 + 16 * count] != buf[..] {
        n.block_diffs += 1;
    }
    let after = block(a, size);
    let mut guards = dst[..16].iter().chain(&dst[16 + 16 * count..]);
    let mut outside_state = (0..size).filter(|i| !(240..272).contains(i));
    if guards.any(|b| *b != 0xa5) || outside_state.any(|i| before[i] != after[i]) {
        n.stray += 1;
    }
}

/// One random key of `bits`: the block `av_aes_init` leaves against the
/// port's key schedule, then ten calls of `av_aes_crypt` of each
/// kind.
fn key_once(rng: &mut Rng, n: &mut Counts, bits: c_int, size: usize) {
    let key = rng.bytes(bits as usize / 8);
    let a = unsafe { av_aes_alloc() };
    assert!(!a.is_null());
    let r = unsafe { av_aes_init(a, key.as_ptr(), bits, 0) };
    let s = aes::av_aes_init(&key, bits).expect("a length both take");
    n.keys += 1;
    let (round_keys, rounds) = expected(&s);
    let got = block(a, size);
    let rounds_at = i32::from_ne_bytes(got[272..276].try_into().unwrap());
    if r != 0 || got[..round_keys.len()] != round_keys[..] || rounds_at != rounds {
        n.key_diffs += 1;
    }
    for _ in 0..10 {
        crypt_once(rng, n, a, &s, size);
        crypt_in_place(rng, n, a, &s);
    }
    unsafe { av_free(a) };
}

fn main() {
    let size = unsafe { av_aes_size } as usize;
    println!("av_aes_size {size}");
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut n = Counts::default();
    refused(&mut rng, &mut n);
    for bits in [128, 192, 256] {
        for _ in 0..1000 {
            key_once(&mut rng, &mut n, bits, size);
        }
    }
    println!(
        "keys: {} (1000 of each length), {} differ; refused lengths: 9, {} differ",
        n.keys, n.key_diffs, n.refused_diffs
    );
    println!(
        "blocks: {} calls, {} differ, {} stray writes",
        n.calls, n.block_diffs, n.stray
    );
    let failed = n.key_diffs + n.refused_diffs + n.block_diffs + n.stray;
    std::process::exit(i32::from(failed != 0));
}
