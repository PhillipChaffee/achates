import Equiv.AvioOpen
import Equiv.SimDict
import Equiv.LavfPort
import Equiv.CtrPort

/-!
# The port's `mp_avdict_print_unset`

`common/av_common.c` logs each entry of a dictionary that nothing took. The
port walks its list; `print_end` and `print_round` are one round of its loop.
-/

namespace Equiv.Avdict
open Aeneas.Std rmpv_stream.av_common

/-- The format of the message. -/
def kUnset : Slice Aeneas.Std.U8 := Array.to_slice (Array.make 31#usize [
  67#u8, 111#u8, 117#u8, 108#u8, 100#u8, 32#u8, 110#u8, 111#u8, 116#u8, 32#u8, 115#u8, 101#u8,
  116#u8, 32#u8, 65#u8, 86#u8, 79#u8, 112#u8, 116#u8, 105#u8, 111#u8, 110#u8, 32#u8, 37#u8, 115#u8,
  61#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8])

/-- The key that matches every entry. -/
def anyKey : Slice Aeneas.Std.U8 := Array.to_slice (Array.make 0#usize [])

/-- Its arguments, for the entry `e`. -/
def unsetArgs (e : AvDictionaryEntry) : Slice rmpv_stream.rmpv_misc.cprintf.CArg :=
  Array.to_slice (Array.make 2#usize [
    .Str (some (alloc.vec.Vec.deref e.key)), .Str (some (alloc.vec.Vec.deref e.value))])

theorem unset_args {m : Achates.Mem} {p q : Achates.Ptr} {e : AvDictionaryEntry}
    (h : IsCStr m p (alloc.vec.Vec.deref e.key)) (h' : IsCStr m q (alloc.vec.Vec.deref e.value)) :
    Host.ArgsAre m [Achates.VArg.ptr "char" p, Achates.VArg.ptr "char" q] (unsetArgs e).val :=
  ⟨h, h', trivial⟩

section
variable {H : Type} {inst : rmpv_stream.host.Host H} {h : H} {lg : rmpv_stream.msg.MpLog}
  {lv : Aeneas.Std.I32} {d : Dict} {n : Usize}

theorem print_end (hn : d.elems.val.length ≤ n.val) :
    mp_avdict_print_unset_loop inst h lg lv d n = .ok h := by
  rw [mp_avdict_print_unset_loop.eq_def]
  exact if_neg fun hc => by
    have : n.val < (alloc.vec.Vec.len d.elems).val := hc
    rw [alloc.vec.Vec.len_val] at this
    exact absurd this (Nat.not_lt.mpr hn)

theorem print_round (hn : n.val < d.elems.val.length) : ∃ n1 : Usize, n1.val = n.val + 1 ∧
    mp_avdict_print_unset_loop inst h lg lv d n =
      Aeneas.Std.bind (inst.mp_msg h lg lv kUnset (unsetArgs d.elems.val[n.val])) fun h' =>
        mp_avdict_print_unset_loop inst h' lg lv d n1 := by
  obtain ⟨n1, h1, h1v⟩ := spec_exists (Aeneas.Std.UScalar.add_spec (x := n) (y := 1#usize) (by
    have := d.elems.property
    scalar_tac))
  refine ⟨n1, by rw [h1v]; simp, ?_⟩
  have g : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice AvDictionaryEntry) d.elems n =
      .ok d.elems.val[n.val] := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    rw [alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem hn]
  rw [mp_avdict_print_unset_loop.eq_def]
  refine (if_pos ?_).trans ?_
  · show n.val < (alloc.vec.Vec.len d.elems).val
    rw [alloc.vec.Vec.len_val]
    exact hn
  · simp only [g, show (n + 1#usize : Result Usize) = .ok n1 from h1, lift, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
    rfl

/-- The port's walk only logs. -/
theorem print_live {Live : H → rmpv_stream.avio.AvioContext → Bool → Achates.I32 → Prop}
    (hL : Host.AvioAnswers inst Live) {k c s} : ∀ (j : Nat) {h h' : H} {n : Usize},
    d.elems.val.length - n.val = j → Live h k c s →
    mp_avdict_print_unset_loop inst h lg lv d n = .ok h' → Live h' k c s := by
  intro j
  induction j with
  | zero =>
    intro h h' n hj hl hr
    rw [print_end (by omega)] at hr
    exact Result.ok_injective hr ▸ hl
  | succ j ih =>
    intro h h' n hj hl hr
    obtain ⟨n1, hn1, he⟩ := print_round (inst := inst) (h := h) (lg := lg) (lv := lv) (d := d) (n := n) (by omega)
    rw [he] at hr
    obtain ⟨h1, hm, hr⟩ := Equiv.bind_eq_ok hr
    exact ih (by omega) (hL.msg hl hm) hr

end

end Equiv.Avdict
