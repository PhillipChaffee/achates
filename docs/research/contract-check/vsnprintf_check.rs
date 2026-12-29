//! The contract `Equiv.Contract.vsnprintf` (equiv/Equiv/Contracts.lean)
//! against glibc. Given a format C string, a `va_list` whose next
//! arguments are those of a slice the port takes (`ArgsAre`: an `int` or
//! `unsigned` for `Int` or `UInt`, a `long` or `unsigned long` for `Long`
//! or `ULong`, a `double`'s bits for `Double`, a C string's bytes or NULL
//! for `Str`), and `size` writable bytes at `buf`
//! (or a `size` of 0), glibc's `vsnprintf (buf, size, fmt, ap)` does what
//! the port's `cprintf::vsnprintf` says (`Printed`):
//! * the port gives the text `t`: glibc returns its length, writes the
//!   first `size - 1` bytes of `t` at most and a NUL after them, and
//!   writes no other byte (none at all for a `size` of 0);
//! * the port fails with `Failed`: glibc returns -1 and writes no byte
//!   past the `size` bytes at `buf`;
//! * the port refuses the call (`Unsupported`, `BadArgument`): no claim,
//!   only counted.
//!
//! The calls are generated: every flag, widths and precisions inline and
//! with `*`, the length modifiers with the conversions that take them,
//! integers (of either signedness for the width the conversion reads) and
//! doubles biased to their limits, strings and NULL, text
//! around the conversions, and buffer sizes around the length of the
//! text. glibc is reached through a real `va_list` (vsnprintf_check.c).
//! The buffer has 64 bytes of 0xAA after the `size`, and every byte the
//! contract says is unchanged is checked.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, R, whose toolchain is
//! Rust 1.98.0):
//!   cc -O2 -c -o vsnprintf_check_c.o vsnprintf_check.c
//!   ar rcs libvsnprintf_check_c.a vsnprintf_check_c.o
//!   rustc +1.98.0 --edition 2024 -O -L . -L $R/target/release/deps \
//!     --extern rmpv_misc=$(ls $R/target/release/deps/librmpv_misc-*.rlib) \
//!     vsnprintf_check.rs
//!   ./vsnprintf_check
//! It prints, with glibc 2.39 (Ubuntu 2.39-0ubuntu8.12) on x86-64:
//!   vsnprintf: 400000 calls, 0 differ (8039 failed in both; refused by the port: 27556 unsupported, 0 bad arguments)
//! (the unsupported calls are `%c` with a length modifier, `%lc` and the
//! ones glibc reads as it, which the port refuses).
//! Built with `--cfg plant`, the check expects a truncated text to fill
//! all `size` bytes with no NUL (a planted bug): 224939 calls differ, the
//! ones whose text does not fit.

use std::ffi::{CString, c_char, c_double, c_int, c_long};

use rmpv_misc::cprintf::{self, CArg, PrintfError};

#[link(name = "vsnprintf_check_c", kind = "static")]
unsafe extern "C" {
    fn vs_slots(
        buf: *mut c_char,
        size: usize,
        fmt: *const c_char,
        ints: *const c_long,
        dbls: *const c_double,
    ) -> c_int;
}

const INTS: usize = 16;
const DOUBLES: usize = 8;
const CANARY: u8 = 0xAA;
const AFTER: usize = 64;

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
    UInt(u32),
    Long(i64),
    ULong(u64),
    Double(f64),
    Str(Option<Vec<u8>>),
}

fn int(r: &mut Rng) -> i64 {
    let (a, b) = ((r.next() >> 33) as i64, r.next() as i64);
    *r.pick(&[
        0,
        1,
        -1,
        7,
        -42,
        255,
        256,
        65535,
        i64::from(i32::MAX),
        i64::from(i32::MIN),
        i64::MAX,
        i64::MIN,
        a,
        b,
    ])
}

fn double(r: &mut Rng) -> f64 {
    let (a, b) = (f64::from_bits(r.next()), (r.next() % 100_000) as f64 / 64.0);
    *r.pick(&[
        0.0,
        -0.0,
        1.0,
        0.5,
        2.5,
        -1.5,
        0.125,
        1e-300,
        1e300,
        f64::MAX,
        f64::MIN_POSITIVE,
        5e-324,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        123_456.789,
        0.000_123_45,
        9.999_999_5,
        a,
        b,
    ])
}

fn text(r: &mut Rng) -> Vec<u8> {
    let n = r.below(12);
    (0..n)
        .map(|_| *r.pick(b"abc XYZ-09\t\x7f\xc3\xa9"))
        .collect()
}

/// One conversion and its arguments (`*` ones first).
fn conversion(r: &mut Rng, fmt: &mut Vec<u8>, args: &mut Vec<Arg>) {
    fmt.push(b'%');
    if r.below(20) == 0 {
        fmt.push(b'%');
        return;
    }
    for f in b"-+ #0" {
        if r.below(4) == 0 {
            fmt.push(*f);
        }
    }
    match r.below(5) {
        0 => {}
        1 => fmt.push(b'*'),
        _ => fmt.extend_from_slice(r.pick(&["1", "5", "12", "30", "0"]).as_bytes()),
    }
    if fmt.last() == Some(&b'*') {
        args.push(Arg::Int(*r.pick(&[0, 3, -4, 17, 40])));
    }
    match r.below(4) {
        0 => {
            fmt.extend_from_slice(b".*");
            args.push(Arg::Int(*r.pick(&[-1, 0, 2, 6, 25])));
        }
        1 => fmt.extend_from_slice(r.pick(&[".", ".0", ".1", ".3", ".17", ".40"]).as_bytes()),
        _ => {}
    }
    match r.below(5) {
        0 | 1 => {
            let long = *r.pick(&["", "", "hh", "h", "l", "ll", "z", "j", "t"]);
            let conv = *r.pick(b"diuoxXc");
            fmt.extend_from_slice(long.as_bytes());
            let v = int(r);
            let wide = !matches!(long, "" | "hh" | "h") && conv != b'c';
            // The port also takes an integer of the other signedness and
            // the same width, which `va_arg` reads with the same bits: one
            // in four calls passes that.
            let signed = matches!(conv, b'd' | b'i' | b'c') != (r.below(4) == 0);
            args.push(match (signed, wide) {
                (true, false) => Arg::Int(v as i32),
                (true, true) => Arg::Long(v),
                (false, false) => Arg::UInt(v as u32),
                (false, true) => Arg::ULong(v as u64),
            });
            fmt.push(conv);
        }
        2 | 3 => {
            fmt.extend_from_slice(r.pick(&["", "", "l"]).as_bytes());
            fmt.push(*r.pick(b"feEgGaA"));
            args.push(Arg::Double(double(r)));
        }
        _ => {
            fmt.push(b's');
            args.push(Arg::Str(if r.below(8) == 0 { None } else { Some(text(r)) }));
        }
    }
}

/// A generated call: some text and conversions, or one that fails.
fn call(r: &mut Rng) -> (Vec<u8>, Vec<Arg>) {
    let (mut fmt, mut args) = (Vec::new(), Vec::new());
    if r.below(50) == 0 {
        // glibc fails: a width above INT_MAX (EOVERFLOW), or a format that
        // ends inside a conversion (EINVAL).
        let s = *r.pick(&["%2147483648d", "ab%.2147483648s", "x%", "%-", "%5"]);
        fmt.extend_from_slice(s.as_bytes());
        args.push(Arg::Int(1));
        args.push(Arg::Str(Some(b"q".to_vec())));
        return (fmt, args);
    }
    for _ in 0..1 + r.below(3) {
        fmt.extend(text(r).into_iter().filter(|&b| b != b'%'));
        conversion(r, &mut fmt, &mut args);
    }
    fmt.extend(text(r).into_iter().filter(|&b| b != b'%'));
    (fmt, args)
}

/// glibc's answer on a buffer of `size` bytes and `AFTER` more: the
/// return value and the whole buffer.
fn glibc(fmt: &[u8], args: &[Arg], size: usize, null: bool) -> Option<(i32, Vec<u8>)> {
    let fmt = CString::new(fmt).ok()?;
    let strs: Vec<Option<CString>> = args
        .iter()
        .map(|a| match a {
            Arg::Str(Some(s)) => CString::new(s.clone()).ok(),
            _ => None,
        })
        .collect();
    let (mut ints, mut dbls) = (Vec::new(), Vec::new());
    for (a, s) in args.iter().zip(&strs) {
        match a {
            Arg::Int(v) => ints.push(c_long::from(*v)),
            Arg::UInt(v) => ints.push(c_long::from(*v)),
            Arg::Long(v) => ints.push(*v),
            Arg::ULong(v) => ints.push(*v as c_long),
            Arg::Double(v) => dbls.push(*v),
            Arg::Str(_) => ints.push(s.as_ref().map_or(0, |c| c.as_ptr() as c_long)),
        }
    }
    if ints.len() > INTS || dbls.len() > DOUBLES {
        return None;
    }
    ints.resize(INTS, 0);
    dbls.resize(DOUBLES, 0.0);
    let mut buf = vec![CANARY; size + AFTER];
    let p = if null {
        std::ptr::null_mut()
    } else {
        buf.as_mut_ptr().cast()
    };
    // SAFETY: `buf` has `size` writable bytes (NULL only for a size of 0),
    // `fmt` and the strings are NUL-terminated and outlive the call, and
    // the slots hold what the format reads (see vsnprintf_check.c).
    let r = unsafe { vs_slots(p, size, fmt.as_ptr(), ints.as_ptr(), dbls.as_ptr()) };
    Some((r, buf))
}

/// What the contract says the buffer holds after a call that printed `t`.
fn printed(t: &[u8], size: usize) -> Vec<u8> {
    let mut want = vec![CANARY; size + AFTER];
    if size > 0 {
        let k = t.len().min(size - 1);
        want[..k].copy_from_slice(&t[..k]);
        want[k] = 0;
        if cfg!(plant) && t.len() >= size {
            want[..size].copy_from_slice(&t[..size]);
        }
    }
    want
}

fn main() {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let (mut calls, mut differ, mut failed) = (0u32, 0u32, 0u32);
    let (mut unsupported, mut bad) = (0u32, 0u32);
    while calls < 400_000 {
        let (fmt, args) = call(&mut r);
        let port_args: Vec<CArg<'_>> = args
            .iter()
            .map(|a| match a {
                Arg::Int(v) => CArg::Int(*v),
                Arg::UInt(v) => CArg::UInt(*v),
                Arg::Long(v) => CArg::Long(*v),
                Arg::ULong(v) => CArg::ULong(*v),
                Arg::Double(v) => CArg::Double(v.to_bits()),
                Arg::Str(v) => CArg::Str(v.as_deref()),
            })
            .collect();
        let port = cprintf::vsnprintf(&fmt, &port_args);
        let len = port.as_ref().map_or(0, Vec::len);
        let size = *r.pick(&[0, 1, 2, 3, 8, 64, 4096, len, len + 1, len.saturating_sub(1)]);
        let null = size == 0 && r.below(2) == 0;
        let Some((ret, buf)) = glibc(&fmt, &args, size, null) else {
            continue;
        };
        calls += 1;
        let ok = match &port {
            Ok(t) => i64::from(ret) == t.len() as i64 && buf == printed(t, size),
            Err(PrintfError::Failed(_)) => {
                failed += 1;
                ret == -1 && buf[size..].iter().all(|&b| b == CANARY)
            }
            Err(PrintfError::Unsupported(_)) => {
                unsupported += 1;
                true
            }
            Err(PrintfError::BadArgument(_)) => {
                bad += 1;
                true
            }
        };
        if !ok {
            differ += 1;
            if differ <= 5 {
                println!(
                    "differs: {:?} size {size}: glibc {ret} {:?}, port {:?}",
                    String::from_utf8_lossy(&fmt),
                    String::from_utf8_lossy(&buf[..size.min(80)]),
                    port.as_ref()
                        .map(|t| String::from_utf8_lossy(t).into_owned())
                );
            }
        }
    }
    println!(
        "vsnprintf: {calls} calls, {differ} differ ({failed} failed in both; refused by the port: \
         {unsupported} unsupported, {bad} bad arguments)"
    );
}
