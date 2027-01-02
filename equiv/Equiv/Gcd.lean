import Equiv.Contracts
/-!
# FFmpeg's `av_gcd`

`common/common.c` calls it in `mp_gcd` and `mp_lcm`. The port has its own
(`crates/common/src/avutil.rs`), written after `libavutil/mathematics.c`.
-/
namespace Equiv.Contract
open Achates

/-- The contract of FFmpeg's `av_gcd`, taken as the parameter `f`, against
the port's `avutil::av_gcd`, `g`: on any two numbers `f` returns what `g`
returns, and writes nothing. With one argument 0 both return the other, sign
and all; two arguments `INT64_MIN` give `INT64_MIN`.

Checked against libavutil at the edges and on random numbers by
`docs/research/contract-check/av_gcd_check.c`, which also sees that no step
of the port's leaves `i64`. -/
def avGcd (f : I64 → I64 → M I64)
    (g : Aeneas.Std.I64 → Aeneas.Std.I64 → Aeneas.Std.Result Aeneas.Std.I64) : Prop :=
  ∀ (m : Mem) (a b : I64),
    Equal (fun r m' y => Unchanged m m' ∧ y = i64 r) (fun _ => f a b) m (g (i64 a) (i64 b))

end Equiv.Contract
