//! `mp_gcd` and `mp_lcm` of `common/common.c`, which call `FFmpeg`'s
//! `av_gcd` (`CommonEquiv/Gcd.lean`).

use super::{Whole, tags};

const STEPS: (&str, &str) = ("CommonEquiv.Gcd", "common/CommonEquiv/Gcd.lean");
const STRINGS: (&str, &str) = ("CommonEquiv.Strings", "common/CommonEquiv/Strings.lean");

/// The call alone.
pub(super) const GCD: Whole = Whole {
    ops: "let let Ext.av_gcd.call return",
    c: &["I64", "I64"],
    rust: &["Std.I64", "Std.I64"],
    modules: &[STEPS],
    shape: "scalar arguments, scalar result",
    preconditions: &["nothing: every two numbers"],
    statement: "(m : Achates.Mem) (@P0@ : Achates.I64) (@P1@ : Achates.I64) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = Equiv.i64 r)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ (Equiv.i64 @P0@) (Equiv.i64 @P1@))",
    tactic: include_str!("gcd_proof.txt"),
    ..tags::SET
};

/// An `assert` of both numbers, then the product by way of the divisor.
pub(super) const LCM: Whole = Whole {
    ops: "let let let if!= set else Libc.«__assert_fail» set Ext.av_gcd.call SInt.div SInt.mul \
          return",
    c: &["I32", "I32"],
    rust: &["Std.I32", "Std.I32"],
    modules: &[STEPS, STRINGS],
    preconditions: &["nothing: where a number is 0 both sides stop at their assertion"],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (@P0@ : Achates.I32) (@P1@ : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = Equiv.i32 r)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ (Equiv.i32 @P0@) (Equiv.i32 @P1@))",
    tactic: include_str!("gcd_lcm_proof.txt"),
    ..GCD
};
