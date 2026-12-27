//! The contract of `mp_tprintf_buf (buf, 7, "%06zx", v)`
//! (`Equiv.Contract.tprintfName`, equiv/Equiv/HexName.lean) against glibc
//! and the port's own function (rmpv `crates/misc`,
//! `io_utils::mkostemps_name`, which this program links and calls).
//!
//! mpv's `mp_tprintf_buf` (common/common.c) is `vsnprintf` of its
//! arguments, and returns `buf`. The contract claims, in words: handed seven
//! writable bytes, the callee leaves there the six characters the port's
//! function gives for the number, none of them a NUL, and then a NUL, and
//! writes no other byte.
//!
//! The check prints each number with glibc's `snprintf`, as `mp_tprintf_buf`
//! does, into seven bytes with 64 guard bytes on each side, and compares all
//! 135 bytes with the port's six characters and a NUL. The numbers are all
//! below 2^20, each number that differs by at most 2 from a power of 2, and
//! 4,000,000 drawn from a generator, cut to each length from 1 to 64 bits.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, into the directory T):
//!   rustc +1.98.0 --edition 2024 -O -L $T/release/deps -l avutil \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) \
//!     tprintf_name_check.rs
//!   ./tprintf_name_check
//! It prints, with glibc 2.39 on x86-64:
//!   5048960 numbers, 2437741 of more than six digits, 0 differ
//! and exits 0. With an argument it plants a bug: a name of the last six
//! digits, not the first. It then prints:
//!   5048960 numbers, 2437741 of more than six digits, 2437731 differ
//! and exits 1.

use std::ffi::{c_char, c_int};

unsafe extern "C" {
    fn snprintf(buf: *mut c_char, n: usize, format: *const c_char, ...) -> c_int;
}

const GUARD: usize = 64;

/// The bytes the contract says are there after the call.
fn expected(v: u64, planted: bool) -> [u8; 2 * GUARD + 7] {
    let v = if planted { v & 0xff_ffff } else { v };
    let mut out = [0xa5; 2 * GUARD + 7];
    out[GUARD..GUARD + 6].copy_from_slice(&rmpv_misc::io_utils::mkostemps_name(v));
    out[GUARD + 6] = 0;
    out
}

/// The bytes that are there.
fn printed(v: u64) -> [u8; 2 * GUARD + 7] {
    let mut out = [0xa5_u8; 2 * GUARD + 7];
    // SAFETY: seven bytes of `out` start at `GUARD`, and the format takes
    // one `size_t`.
    unsafe {
        snprintf(
            out.as_mut_ptr().add(GUARD).cast(),
            7,
            c"%06zx".as_ptr(),
            v as usize,
        );
    }
    out
}

fn main() {
    let planted = std::env::args().len() > 1;
    let mut cases = 0_u64;
    let mut cut = 0_u64;
    let mut differ = 0_u64;
    let mut check = |v: u64| {
        let want = expected(v, planted);
        cases += 1;
        cut += u64::from(v > 0xff_ffff);
        let nul = want[GUARD..GUARD + 6].contains(&0);
        if printed(v) != want || nul {
            differ += 1;
        }
    };
    (0..1 << 20).for_each(&mut check);
    for bit in 0..64 {
        let p = 1_u64 << bit;
        for d in 0..=2 {
            check(p.wrapping_add(d));
            check(p.wrapping_sub(d));
        }
    }
    // xorshift64*, any seed but 0.
    let mut s = 0x9e37_u64;
    for i in 0..4_000_000 {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        check(s.wrapping_mul(0x2545_f491_4f6c_dd1d) >> (i % 64));
    }
    println!("{cases} numbers, {cut} of more than six digits, {differ} differ");
    std::process::exit(i32::from(differ != 0));
}
