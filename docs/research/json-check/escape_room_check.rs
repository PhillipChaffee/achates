//! The hypothesis `Equiv.Read.EscapeRoom` (equiv/Equiv/ReadStr.lean) of the
//! theorems of `read_str`, `read_sub` and `json_parse`, against the port's
//! `common::mp_append_escaped_string`: for each string of at most `n` bytes
//! that has an escape before its closing quote, the port's function returns,
//! and what it appended to an empty vector, also where it stops at a broken
//! escape, is shorter than 2 MiB (`Equiv.TaRoom`).
//!
//! What is checked is more: it appended no more bytes than the string has.
//! So the hypothesis holds of every text a theorem speaks of, which is
//! shorter than 1 MiB. No escape gives more bytes than it takes: at most one
//! byte for the 2 of `\n` or the 4 of `\xHH`, at most 3 bytes for the 6 of
//! `\uHHHH`, and 4 for the 12 of a pair of them.
//!
//! The strings: every string of up to 7 bytes over the 9 bytes that lead the
//! function to its cases, every `\uHHHH`, every pair of them of a high and a
//! low half at the ends of their ranges, and 2,000,000 random strings of up
//! to 40 pieces, escapes whole and broken among them.
//!
//! Build and run (the port is rmpv's crates/misc, built first with
//! `cargo build --release -p rmpv-misc` in rmpv, R, whose toolchain is
//! Rust 1.98.0):
//!   rustc +1.98.0 --edition 2024 -O -L $R/target/release/deps \
//!     --extern rmpv_misc=$(ls $R/target/release/deps/librmpv_misc-*.rlib) \
//!     escape_room_check.rs
//!   ./escape_room_check
//! It prints:
//!   4177251 strings with an escape, 2103547 of them broken: 0 gave more bytes than they have
//! A planted bug shows that it can fail: built with `--cfg plant`, a broken
//! escape is taken to append U+FFFD four times over, as a reader that marks
//! what it cannot read might: 1442428 strings give more bytes than they have.

use rmpv_misc::common::mp_append_escaped_string;

/// The strings tried, those with a broken escape, and those that gave more
/// bytes than they have.
#[derive(Default)]
struct Count {
    tried: u64,
    broken: u64,
    longer: u64,
}

impl Count {
    fn check(&mut self, s: &[u8]) {
        // Only a string with an escape before a quote is in the hypothesis.
        let first = s.iter().find(|&&b| b == b'"' || b == b'\\');
        if first != Some(&b'\\') {
            return;
        }
        self.tried += 1;
        let mut out = Vec::new();
        let whole = mp_append_escaped_string(&mut out, s).is_some();
        if !whole {
            self.broken += 1;
            if cfg!(plant) {
                out.extend_from_slice("\u{fffd}\u{fffd}\u{fffd}\u{fffd}".as_bytes());
            }
        }
        if out.len() > s.len() {
            self.longer += 1;
            if self.longer <= 5 {
                println!("{:?}: {} bytes", String::from_utf8_lossy(s), out.len());
            }
        }
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }
}

/// Every string of up to seven of nine bytes that escapes are made of.
fn short(c: &mut Count) {
    let bytes = b"\\ux\"n0fD8";
    for len in 1..=7u32 {
        for mut k in 0..bytes.len().pow(len) {
            let mut s = Vec::with_capacity(7);
            for _ in 0..len {
                s.push(bytes[k % bytes.len()]);
                k /= bytes.len();
            }
            c.check(&s);
        }
    }
}

/// Every `\uXXXX`, and pairs around the ends of the surrogates' ranges.
fn code_points(c: &mut Count) {
    for u in 0..=0xffffu32 {
        c.check(format!("\\u{u:04x}").as_bytes());
    }
    for hi in [0xd800u32, 0xd801, 0xdbfe, 0xdbff] {
        for lo in 0xdbf0..=0xe010u32 {
            c.check(format!("\\u{hi:04x}\\u{lo:04x}").as_bytes());
        }
    }
}

/// A string of up to 40 random parts, escapes for the most part.
fn random(r: &mut Rng) -> Vec<u8> {
    let mut s = Vec::new();
    for _ in 0..1 + r.next(40) {
        match r.next(8) {
            0 => s.extend_from_slice(format!("\\u{:04X}", r.next(0x10000)).as_bytes()),
            1 => s.extend_from_slice(
                format!("\\ud{:03x}\\ud{:03x}", 0x800 + r.next(0x400), 0xc00 + r.next(0x400))
                    .as_bytes(),
            ),
            2 => s.extend_from_slice(format!("\\x{:02x}", r.next(256)).as_bytes()),
            3 => s.extend_from_slice(&[b'\\', b"\"\\/bfnrte'0"[r.next(11)]]),
            4 if r.next(4) == 0 => s.push(b'\\'),
            5 if r.next(8) == 0 => s.push(b'"'),
            _ => s.push(1 + r.next(255) as u8),
        }
    }
    s
}

fn main() {
    let mut c = Count::default();
    short(&mut c);
    code_points(&mut c);
    let mut r = Rng(88_172_645_463_325_252);
    for _ in 0..2_000_000 {
        c.check(&random(&mut r));
    }
    println!(
        "{} strings with an escape, {} of them broken: {} gave more bytes than they have",
        c.tried, c.broken, c.longer
    );
    std::process::exit(i32::from(c.longer != 0));
}
