//! The contracts `Equiv.Contract.numberErrno` and `Equiv.Contract.errnoWord`
//! (equiv/Equiv/NumberErrno.lean) against glibc, for the two calls that
//! mpv's `json_parse` makes: `strtoll (p, &end, 0)` and `strtod (p, &end)`,
//! each with `errno` 0 before it and read after it.
//!
//! For a C string at `p`, 8 writable bytes at `end` and `errno` holding 0,
//! the three apart:
//! N1 the number is the one the port's `clib::strtoll` or `cfloat::strtod`
//!    gives (a `double` by its bits, but for a NaN, of which the C model
//!    has one);
//! N2 `end` holds `p` moved by the bytes the port says the number took;
//! N3 `errno` is 0 exactly where the port says that the number is in range
//!    (`erange` is false);
//! N4 no byte of the string's buffer, and none next to `end`, is written;
//! E1 `__errno_location ()` returns the same address each time, before and
//!    after the call.
//!
//! mpv's build calls `__isoc23_strtoll` (see strtoll_check.c), so that is
//! what is called here.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, R, whose toolchain is
//! Rust 1.98.0):
//!   rustc +1.98.0 --edition 2024 -O -L $R/target/release/deps \
//!     --extern rmpv_misc=$(ls $R/target/release/deps/librmpv_misc-*.rlib) \
//!     number_errno_check.rs
//!   ./number_errno_check
//! It prints, with glibc 2.39 on x86-64:
//!   strtoll: 432800 cases, 0 differ (50630 out of range)
//!   strtod: 432800 cases, 0 differ (21248 out of range)
//! Two planted bugs show the check can fail. Built with `--cfg plant`, the
//! check takes a `double` too small for a normal number to be in range, as
//! a libc that does not report an underflow would: 10511 cases of `strtod`
//! differ.
//! Built with `--cfg plant_keep`, `errno` is not set to 0 before the call,
//! which leaves out the contract's last hypothesis: 349401 cases of
//! `strtoll` and 378783 of `strtod` differ.

use std::ffi::{c_char, c_double, c_int, c_longlong};

unsafe extern "C" {
    fn __isoc23_strtoll(p: *const c_char, end: *mut *mut c_char, base: c_int) -> c_longlong;
    fn strtod(p: *const c_char, end: *mut *mut c_char) -> c_double;
    fn __errno_location() -> *mut c_int;
}

/// One call's result, on either side: the number's bits, the bytes it took
/// and whether it was out of range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Got {
    bits: u64,
    consumed: usize,
    erange: bool,
}

/// The bits of a `double`, all NaNs alike.
fn canon(bits: u64) -> u64 {
    if f64::from_bits(bits).is_nan() {
        f64::NAN.to_bits()
    } else {
        bits
    }
}

struct Check {
    cases: u64,
    differ: u64,
    erange: u64,
}

impl Check {
    /// Runs `call` on `text` between guard bytes; `port` is what it is to
    /// give.
    fn one(
        &mut self,
        text: &[u8],
        port: Got,
        call: impl Fn(*const c_char, *mut *mut c_char) -> u64,
    ) {
        let mut buf = vec![0xa5u8; 8];
        buf.extend_from_slice(text);
        buf.push(0);
        buf.extend_from_slice(&[0xa5; 8]);
        let before = buf.clone();
        let mut ends: [*mut c_char; 3] = [std::ptr::null_mut(); 3];
        let p = unsafe { buf.as_ptr().add(8) }.cast::<c_char>();
        let e = unsafe { __errno_location() };
        if !cfg!(plant_keep) {
            unsafe { *e = 0 };
        }
        let bits = call(p, unsafe { ends.as_mut_ptr().add(1) });
        let same = e == unsafe { __errno_location() };
        let errno = unsafe { *e };
        let got = Got {
            bits,
            consumed: (ends[1] as usize).wrapping_sub(p as usize),
            erange: errno != 0,
        };
        self.cases += 1;
        self.erange += u64::from(port.erange);
        if got != port || !same || buf != before || !ends[0].is_null() || !ends[2].is_null() {
            if self.differ < 5 {
                println!(
                    "  differ: {:?}: glibc {got:?}, port {port:?}",
                    String::from_utf8_lossy(text)
                );
            }
            self.differ += 1;
        }
    }
}

fn both(text: &[u8], ints: &mut Check, floats: &mut Check) {
    let i = rmpv_misc::clib::strtoll(text, 0);
    ints.one(
        text,
        Got {
            bits: i.value.cast_unsigned(),
            consumed: i.consumed,
            erange: i.erange,
        },
        |p, end| unsafe { __isoc23_strtoll(p, end, 0) }.cast_unsigned(),
    );
    let d = rmpv_misc::cfloat::strtod(text);
    let tiny = cfg!(plant) && f64::from_bits(d.bits).abs() < f64::MIN_POSITIVE;
    floats.one(
        text,
        Got {
            bits: canon(d.bits),
            consumed: d.consumed,
            erange: d.erange && !tiny,
        },
        |p, end| canon(unsafe { strtod(p, end) }.to_bits()),
    );
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 >> 33).unwrap() % n
    }

    fn digits(&mut self, max: usize, out: &mut Vec<u8>) {
        for _ in 0..self.below(max) {
            out.push(b"0123456789"[self.below(10)]);
        }
    }
}

/// The bytes that numbers are made of.
const ALPHABET: &[u8] = b"-+0179.eExXbBpPaAfFnNiItT( ,]\t\xff";

/// Every string of up to three bytes of [`ALPHABET`], and numbers at the
/// ends of the ranges.
fn listed() -> Vec<Vec<u8>> {
    let mut texts = vec![Vec::new()];
    for _ in 0..3 {
        for t in texts.clone() {
            for &b in ALPHABET {
                let mut t = t.clone();
                t.push(b);
                texts.push(t);
            }
        }
    }
    for t in [
        "9223372036854775807", "9223372036854775808", "-9223372036854775808",
        "-9223372036854775809", "0x7fffffffffffffff", "0x8000000000000000", "01777777777777777777777",
        "1e308", "1.8e308", "1e309", "-1e309", "4.9e-324", "2.4e-324", "2.5e-324", "1e-400",
        "2.2250738585072014e-308", "2.2250738585072011e-308", "0x1p-1074", "0x1p-1075",
        "0x1.8p-1075", "0x1p1024", "0x1.fffffffffffff8p1023", "inf", "-infinity", "infinite",
        "nan", "nan(12)", "nan(", "-nan(0x7)", "0e999999999999999999999", "1e-999999999999999999999",
        "0.0000000000000000000000000000000000000001e40",
    ] {
        texts.push(t.as_bytes().to_vec());
    }
    texts
}

/// Digits in base 16 with an exponent now and then.
fn hex(rng: &mut Rng, t: &mut Vec<u8>) {
    t.extend_from_slice(b"0x");
    for _ in 0..rng.below(20) {
        t.push(b"0123456789abcdefABCDEF."[rng.below(23)]);
    }
    if rng.below(2) == 0 {
        t.push(b'p');
        sign(rng, t);
        rng.digits(5, t);
    }
}

/// A minus sign, half the time.
fn sign(rng: &mut Rng, t: &mut Vec<u8>) {
    if rng.below(2) == 0 {
        t.push(b'-');
    }
}

/// Digits in base 10, with a fraction, an exponent and a byte after them
/// as `kind` has it.
fn decimal(kind: usize, rng: &mut Rng, t: &mut Vec<u8>) {
    rng.digits(24, t);
    if kind > 3 {
        t.push(b'.');
        rng.digits(24, t);
    }
    if kind > 5 {
        t.push(b'e');
        sign(rng, t);
        rng.digits(4, t);
    }
    t.extend_from_slice([&b""[..], b",", b"]", b" x"][rng.below(4)]);
}

fn random(rng: &mut Rng) -> Vec<u8> {
    let mut t = Vec::new();
    sign(rng, &mut t);
    match rng.below(8) {
        0 => hex(rng, &mut t),
        1 => {
            for _ in 0..rng.below(24) {
                t.push(ALPHABET[rng.below(ALPHABET.len())]);
            }
        }
        kind => decimal(kind, rng, &mut t),
    }
    t
}

fn main() {
    let mut ints = Check { cases: 0, differ: 0, erange: 0 };
    let mut floats = Check { cases: 0, differ: 0, erange: 0 };
    for t in listed() {
        both(&t, &mut ints, &mut floats);
    }
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for _ in 0..400_000 {
        both(&random(&mut rng), &mut ints, &mut floats);
    }
    for (name, c) in [("strtoll", &ints), ("strtod", &floats)] {
        println!("{name}: {} cases, {} differ ({} out of range)", c.cases, c.differ, c.erange);
    }
    std::process::exit(i32::from(ints.differ + floats.differ > 0));
}
