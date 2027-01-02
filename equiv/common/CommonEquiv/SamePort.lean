import CommonRec
import MiscRec
import Equiv.Contracts
import Equiv.Sim
/-!
# Two translations of one function of the port

Aeneas translates the functions of `rmpv_misc` once for that crate and once
for `rmpv_common`, which holds it. The two are equal by unfolding, but for
those that go through a type of the crate's own: `clib::strtoll` returns a
`struct Strtoll`, and each translation has its own. So `bstrtoll` and what
calls it are equal by what is proved here, and by unfolding for the rest.
`same_port` closes either.
-/
namespace Equiv.SamePort
open Aeneas.Std

/-- The same three values in the other translation's `struct`. -/
def strtoll (r : rmpv_common.rmpv_misc.clib.Strtoll) : rmpv_misc.clib.Strtoll :=
  ⟨r.value, r.consumed, r.erange⟩

theorem strtoll_eq (s : Slice U8) (base : I32) :
    rmpv_misc.clib.strtoll s base =
      Aeneas.Std.bind (rmpv_common.rmpv_misc.clib.strtoll s base) fun r => .ok (strtoll r) := by
  have h : @rmpv_misc.clib.scan_integer = @rmpv_common.rmpv_misc.clib.scan_integer := by
    with_unfolding_all rfl
  unfold rmpv_misc.clib.strtoll rmpv_common.rmpv_misc.clib.strtoll
  rw [h]
  simp only [port_ite_bind, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, strtoll]
  refine congrArg (ite _ _) (congrArg (ite _ _) (congrArg (ite _ _)
    (congrArg (Aeneas.Std.bind _) (funext fun x => ?_))))
  obtain ⟨negative, acc, consumed, overflow⟩ := x
  simp only [Aeneas.Std.uncurry_apply_pair, port_ite_bind, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]

theorem bstrtoll_eq :
    @rmpv_common.rmpv_misc.bstr.bstrtoll = @rmpv_misc.bstr.bstrtoll := by
  funext s base
  unfold rmpv_misc.bstr.bstrtoll rmpv_common.rmpv_misc.bstr.bstrtoll
  simp only [strtoll_eq, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
  with_unfolding_all rfl

theorem parse_hex_escape_eq : @rmpv_common.rmpv_misc.common.parse_hex_escape =
    @rmpv_misc.common.parse_hex_escape := by
  unfold rmpv_misc.common.parse_hex_escape rmpv_common.rmpv_misc.common.parse_hex_escape
  rw [bstrtoll_eq]
  with_unfolding_all rfl

theorem parse_surrogate_pair_eq : @rmpv_common.rmpv_misc.common.parse_surrogate_pair =
    @rmpv_misc.common.parse_surrogate_pair := by
  unfold rmpv_misc.common.parse_surrogate_pair rmpv_common.rmpv_misc.common.parse_surrogate_pair
  rw [bstrtoll_eq]
  with_unfolding_all rfl

theorem parse_unicode_escape_eq : @rmpv_common.rmpv_misc.common.parse_unicode_escape =
    @rmpv_misc.common.parse_unicode_escape := by
  unfold rmpv_misc.common.parse_unicode_escape rmpv_common.rmpv_misc.common.parse_unicode_escape
  rw [bstrtoll_eq, parse_surrogate_pair_eq]
  with_unfolding_all rfl

theorem mp_parse_escape_eq : @rmpv_common.rmpv_misc.common.mp_parse_escape =
    @rmpv_misc.common.mp_parse_escape := by
  unfold rmpv_misc.common.mp_parse_escape rmpv_common.rmpv_misc.common.mp_parse_escape
  rw [parse_hex_escape_eq, parse_unicode_escape_eq]
  with_unfolding_all rfl

end Equiv.SamePort

/-- Closes `@f = @g`, where `f` and `g` are the two translations of one
function of `rmpv_misc`. -/
macro "same_port" : tactic => `(tactic| first
  | with_reducible exact Equiv.SamePort.bstrtoll_eq
  | with_reducible exact Equiv.SamePort.mp_parse_escape_eq
  | with_unfolding_all rfl)
