//! The contract `Equiv.Host.optionParseByteSize` (equiv/Equiv/Host.lean)
//! against mpv's compiled C: the third kind of contract, a C function
//! outside both selections paired with a function of the port that takes
//! the world.
//!
//! The contract says: for an option whose `type` is
//! `&m_option_type_byte_size` (byte 8 of `struct m_option`) and whose
//! `flags` (byte 16), `validate` (byte 72) and `help` (byte 80) are 0 or
//! NULL, `m_option_parse (log, opt, name, param, dst)` returns what the
//! port's `m_option::parse_byte_size (h, log, name, param, dst)` returns,
//! writes no byte but the 8 of the `int64_t` at `dst`, and leaves there
//! the value the port returns (the value it had, where the parse fails).
//! The loggers are not related.
//!
//! The check calls both on generated texts: numbers of every form
//! `bstrtoll` reads (signs, leading spaces, hex and octal, the limits of
//! `int64_t` and past them), each suffix the port knows in either case and
//! a few it does not, empty texts and stray bytes, with `dst` holding a
//! random value before. The C side's `int64_t` sits between guard bytes,
//! which must stay as they were.
//!
//! Build and run (B the mpv build, R rmpv, whose `rmpv-stream` is built
//! first with `cargo +1.98.0 build --release -p rmpv-stream --locked` and
//! `CARGO_TARGET_DIR=$T`):
//!   cc -std=gnu11 -O1 @$B/harness.rsp -c -o option_parse_check_c.o option_parse_check.c
//!   ar rcs liboption_parse_check_c.a option_parse_check_c.o
//!   rustc +1.98.0 --edition 2024 -O -L . -L $T/release/deps \
//!     --extern rmpv_stream=$(ls $T/release/deps/librmpv_stream-*.rlib) \
//!     -C link-arg=$B/libmpv.a -C link-arg=@$B/harness-link.rsp option_parse_check.rs
//!   ./option_parse_check
//! It prints, with mpv's build of formal/.mpv on x86-64:
//!   layout: type 8, flags 16, validate 72, help 80, size 88
//!   option_parse: 200000 calls, 0 differ (111136 parsed, 88864 failed in both)
//! and exits 0. Built with `--cfg plant` (and `--check-cfg 'cfg(plant)'`),
//! the check expects a failed parse to leave 0 at `dst` (a planted bug):
//! every failure with a nonzero `dst` before differs, 88864 of the 200000
//! calls, and it exits 1.

use std::ffi::{c_char, c_int};

use rmpv_stream::m_option::parse_byte_size;
use rmpv_stream::msg::MpLog;
use rmpv_stream::real::RealHost;

#[link(name = "option_parse_check_c", kind = "static")]
unsafe extern "C" {
    fn oc_init() -> c_int;
    fn oc_parse(param: *const c_char, len: usize, dst: *mut i64) -> c_int;
    fn oc_layout(out: *mut usize);
    fn oc_done();
}

/// A generator of numbers, xorshift64*.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn pick<'a>(&mut self, items: &[&'a [u8]]) -> &'a [u8] {
        items[self.below(items.len() as u64) as usize]
    }
}

/// A text to parse: a number, then perhaps a suffix, then perhaps a stray
/// byte.
fn text(rng: &mut Rng) -> Vec<u8> {
    let mut out: Vec<u8> = match rng.below(6) {
        0 => Vec::new(),
        1 => rng
            .pick(&[
                b"9223372036854775807",
                b"9223372036854775808",
                b"-9223372036854775808",
                b"8388607T",
                b"8388608TiB",
                b"0x10",
                b"0X7fffffffffffffff",
                b"-5",
                b"+7",
                b" 5",
                b"\t12",
                b"010",
                b"0",
                b"-0",
                b"help",
            ])
            .to_vec(),
        2 => (rng.next() as i64).to_string().into_bytes(),
        _ => rng.below(5000).to_string().into_bytes(),
    };
    if rng.below(2) == 0 {
        out.extend_from_slice(rng.pick(&[
            b"b", b"B", b"k", b"K", b"KiB", b"kib", b"m", b"MiB", b"MIB", b"g", b"GiB", b"t",
            b"TiB", b"kb", b"x", b"KB", b" k", b"iB",
        ]));
    }
    if rng.below(8) == 0 {
        out.push(rng.pick(&[b"-", b" ", b"z", b"\0", b"\xff"])[0]);
    }
    out
}

/// The layout of `struct m_option` the contract names, as compiled; 1 if
/// it differs, 0 if not.
fn check_layout() -> usize {
    let mut layout = [0usize; 5];
    // SAFETY: oc_layout writes 5 values to the array it is given.
    unsafe { oc_layout(layout.as_mut_ptr()) };
    println!(
        "layout: type {}, flags {}, validate {}, help {}, size {}",
        layout[0], layout[1], layout[2], layout[3], layout[4]
    );
    if layout == [8, 16, 72, 80, 88] {
        0
    } else {
        println!("differs: the layout the contract names");
        1
    }
}

/// What one call of both sides gave: the port's result, and how the C
/// side differs from what the contract says, if it does.
struct Call {
    port: i32,
    differs: Option<String>,
}

/// Calls both sides on `param`, with `before` at `dst`.
fn compare(log: &MpLog, param: &[u8], before: i64) -> Call {
    // The `int64_t` between two guard values.
    let mut c = [0x5a5a_5a5a_5a5a_5a5a_i64, before, 0x5a5a_5a5a_5a5a_5a5a];
    // SAFETY: param is valid for its length; c[1] is a writable i64.
    let c_ret = unsafe { oc_parse(param.as_ptr().cast(), param.len(), &raw mut c[1]) };
    let (r_ret, r_dst) = parse_byte_size(&mut RealHost, log, b"size", param, before);
    let expected = if cfg!(plant) && r_ret < 0 { 0 } else { r_dst };
    let guards = c[0] == 0x5a5a_5a5a_5a5a_5a5a && c[2] == 0x5a5a_5a5a_5a5a_5a5a;
    let differs = (c_ret != r_ret || c[1] != expected || !guards).then(|| {
        format!(
            "differs: {:?}: C ({c_ret}, {}), port ({r_ret}, {r_dst}), guards {guards}",
            String::from_utf8_lossy(param),
            c[1]
        )
    });
    Call {
        port: r_ret,
        differs,
    }
}

fn main() {
    let mut differ = check_layout();
    // SAFETY: the core is made once, before any parse.
    if unsafe { oc_init() } != 0 {
        eprintln!("no mpv core");
        std::process::exit(2);
    }
    let log = MpLog {
        null: true,
        prefix: Vec::new(),
        verbose_prefix: Vec::new(),
        max_level: 0,
    };
    let mut rng = Rng(0x0907_1e5d_2c4b_a1f3);
    let (calls, mut failed) = (200_000usize, 0usize);
    for _ in 0..calls {
        let param = text(&mut rng);
        let before = rng.next() as i64;
        let call = compare(&log, &param, before);
        failed += usize::from(call.port < 0);
        if let Some(why) = call.differs {
            differ += 1;
            if differ <= 10 {
                println!("{why}");
            }
        }
    }
    // SAFETY: no parse follows.
    unsafe { oc_done() };
    println!(
        "option_parse: {calls} calls, {differ} differ ({} parsed, {failed} failed in both)",
        calls - failed
    );
    std::process::exit(i32::from(differ != 0));
}
