import Equiv.MetaPort
import Equiv.NullRest
import Equiv.CtrPort
import Equiv.SimTextCopy
import Equiv.CStrBack
import Equiv.SanitizeLen
import Equiv.SimScratch
import Stream

/-!
# The port of `mp_parse_content_disposition`

Its steps in the order the C side has them. The port splits a header's part
in a function of its own, `disposition_param`, and calls `bstr_cut` where C
leaves its loop; `go`, `value`, `rest` and `take` are what is left of a round
at the places where C's ways meet, and `named`, `last` what is left of the
function.
-/

namespace Equiv.DispPort
open Aeneas Aeneas.Std Result
open rmpv_stream (host.Host stream_h.Stream)
open rmpv_stream

/-- `"filename*"` -/
def filenameStar : Slice U8 := Array.to_slice (Array.make 9#usize [
  102#u8, 105#u8, 108#u8, 101#u8, 110#u8, 97#u8, 109#u8, 101#u8, 42#u8])
/-- `"filename"` -/
def filename : Slice U8 := Array.to_slice (Array.make 8#usize [
  102#u8, 105#u8, 108#u8, 101#u8, 110#u8, 97#u8, 109#u8, 101#u8])
/-- `"\""` -/
def quote : Slice U8 := Array.to_slice (Array.make 1#usize [34#u8])
/-- `"'"` -/
def apostrophe : Slice U8 := Array.to_slice (Array.make 1#usize [39#u8])

abbrev Bytes := alloc.vec.Vec U8

section
variable {α : Type} (k : Bytes × Bytes → Result α)

/-- The loop from a round's start, then `k`. -/
def go (v : Slice U8) (p e : Bytes) : Result α :=
  Std.bind (network.disposition_filenames_loop v p e false) k

/-- A round once the value and the rest are known. -/
def take (p e : Bytes) (nm val v : Slice U8) : Result α :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 nm filenameStar) fun i =>
    if i = 0#i32 then go k v p ⟨val⟩
    else Std.bind (rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 nm filename) fun j =>
      if j = 0#i32 then go k v ⟨val⟩ e else go k v p e

/-- A round once the value and the place of the next `;` are known. -/
def rest (p e : Bytes) (nm val : Slice U8) (semi : I32) (v : Slice U8) : Result α :=
  if semi < 0#i32 then Std.bind (core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v { start := Slice.len v }) (take k p e nm val)
  else Std.bind (semi + 1#i32) fun i => Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) (take k p e nm val)

/-- A round once a quoted value is known. -/
def quoted (p e : Bytes) (nm v val : Slice U8) : Result α :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v (UScalar.hcast .I32 (Slice.len val))) fun v1 =>
    Std.bind (rmpv_stream.rmpv_misc.bstr.bstrchr v1 (UScalar.hcast .I32 59#u8)) fun semi =>
      rest k p e nm val semi v1

/-- A round once a value without quotes is known. -/
def plain (p e : Bytes) (nm v : Slice U8) (semi : I32) (val : Slice U8) : Result α :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_strip val) fun val => rest k p e nm val semi v

/-- A round from its value on. -/
def value (p e : Bytes) (nm : Slice U8) (q : Bool × Slice U8) : Result α :=
  if q.1 then
    Std.bind (rmpv_stream.rmpv_misc.bstr.bstrchr q.2 (UScalar.hcast .I32 34#u8)) fun i =>
      if i < 0#i32 then quoted k p e nm q.2 q.2
      else Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_splice q.2 0#i32 i) (quoted k p e nm q.2)
  else
    Std.bind (rmpv_stream.rmpv_misc.bstr.bstrchr q.2 (UScalar.hcast .I32 59#u8)) fun i =>
      if i < 0#i32 then plain k p e nm q.2 i q.2
      else Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_splice q.2 0#i32 i) (plain k p e nm q.2 i)

/-- A round with a `=`. -/
def param (p e : Bytes) (v : Slice U8) (eq : I32) : Result α :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_splice v 0#i32 eq) fun s =>
    Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_strip s) fun nm =>
      Std.bind (eq + 1#i32) fun i =>
        Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) fun s1 =>
          Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_lstrip s1) fun v1 =>
            Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 v1 quote) (value k p e nm)

variable {k}

theorem empty_eq (s : Slice U8) :
    Std.core.slice.Slice.is_empty s = .ok (decide (s.length = 0)) := MetaPort.empty_eq s

theorem go_done {v : Slice U8} {p e : Bytes} (h : v.length = 0) : go k v p e = k (p, e) := by
  unfold go
  rw [network.disposition_filenames_loop.eq_def, ite_eq_right Bool.false_ne_true, empty_eq,
    decide_eq_true h]
  exact (congrArg (Std.bind · k) (Std.bind_ok _ _)).trans (Std.bind_ok _ _)

theorem i32_succ {i : I32} (h : i < 0#i32) : ∃ j, (i + 1#i32 : Result I32) = .ok j := by
  refine ⟨_, (Loop.iadd_one i).trans (ite_eq_right ?_)⟩
  obtain ⟨b⟩ := i
  change BitVec 32 at b
  have h1 : b.toInt < 0 := h
  have h3 := BitVec.le_toInt b
  change ¬ BitVec.saddOverflow b 1#32 = true
  have h2 : (1#32 : BitVec 32).toInt = 1 := rfl
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, h2]
  omega

theorem cut_ok (v : Slice U8) (n : I32) : ∃ y, rmpv_stream.rmpv_misc.bstr.bstr_cut v n = .ok y := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_cut
  exact cut_total v n

/-- What the port does where C leaves its loop. -/
theorem go_break {v : Slice U8} {p e : Bytes} {semi : I32} (h : semi < 0#i32) :
    (Std.bind (semi + 1#i32) fun i => Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) fun v1 =>
      Std.bind (network.disposition_filenames_loop v1 p e (semi < 0#i32)) k) = k (p, e) := by
  obtain ⟨j, hj⟩ := i32_succ h
  obtain ⟨y, hy⟩ := cut_ok v j
  rw [hj, Std.bind_ok, hy, Std.bind_ok, network.disposition_filenames_loop.eq_def,
    ite_eq_left (decide_eq_true h)]
  exact Std.bind_ok _ _

theorem param_eq (v : Slice U8) (p e : Bytes) (eq : I32) :
    (Std.bind (network.disposition_param v eq) fun x => take k p e x.1 x.2.1 x.2.2) =
      param k p e v eq := by
  unfold network.disposition_param param value quoted plain rest
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok, Std.uncurry_apply_pair,
    Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun s => ?_)
  refine congrArg (Std.bind _) (funext fun nm => ?_)
  refine congrArg (Std.bind _) (funext fun i => ?_)
  refine congrArg (Std.bind _) (funext fun s1 => ?_)
  refine congrArg (Std.bind _) (funext fun v1 => ?_)
  refine congrArg (Std.bind _) (funext fun x => ?_)
  obtain ⟨q, v2⟩ := x
  cases q <;>
  · simp only [Std.uncurry_apply_pair, if_true, if_false, Bool.false_eq_true, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun j => ?_)
    by_cases hj : j < 0#i32 <;>
    · simp only [hj, if_true, if_false, Std.bind_ok, Std.bind_assoc, Equiv.result_bind_ok, Equiv.port_ite_bind,
        Std.uncurry_apply_pair]
      try rfl

/-- A round of the loop. -/
theorem go_round {v : Slice U8} {p e : Bytes} (h : ¬ v.length = 0) :
    go k v p e = Std.bind (rmpv_stream.rmpv_misc.bstr.bstrchr v (UScalar.hcast .I32 61#u8)) fun eq =>
      Std.bind (rmpv_stream.rmpv_misc.bstr.bstrchr v (UScalar.hcast .I32 59#u8)) fun semi =>
        if eq < 0#i32 ∨ semi ≥ 0#i32 ∧ semi < eq then
          if semi < 0#i32 then k (p, e)
          else Std.bind (semi + 1#i32) fun i =>
            Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) fun v1 => go k v1 p e
        else param k p e v eq := by
  have hskip : ∀ semi : I32, (Std.bind (semi + 1#i32) fun i =>
      Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) fun v1 =>
        Std.bind (network.disposition_filenames_loop v1 p e (semi < 0#i32)) k) =
      if semi < 0#i32 then k (p, e) else Std.bind (semi + 1#i32) fun i =>
        Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) fun v1 => go k v1 p e := fun semi => by
    by_cases hs : semi < 0#i32
    · rw [ite_eq_left hs, go_break hs]
    · rw [ite_eq_right hs, decide_eq_false hs]
      rfl
  unfold go
  rw [network.disposition_filenames_loop.eq_def, ite_eq_right Bool.false_ne_true, empty_eq,
    decide_eq_false h]
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok, Std.bind_assoc, Bool.false_eq_true, if_false]
  refine congrArg (Std.bind _) (funext fun eq => ?_)
  refine congrArg (Std.bind _) (funext fun semi => ?_)
  have hp := param_eq (k := k) v p e eq
  unfold take at hp
  by_cases h1 : eq < 0#i32
  · simp only [h1, true_or, if_true, Std.bind_assoc]
    exact hskip semi
  · by_cases h2 : semi ≥ 0#i32
    · by_cases h3 : semi < eq
      · simp only [h1, h2, h3, and_self, or_true, if_true, if_false, Std.bind_assoc]
        exact hskip semi
      · simp only [h1, h2, h3, and_false, or_false, if_true, if_false, Std.bind_assoc]
        rw [← hp]
        refine congrArg (Std.bind _) (funext fun x => ?_)
        obtain ⟨nm, val, rest⟩ := x
        simp only [to_vec_u8, Std.bind_ok, Equiv.result_bind_ok, Std.uncurry_apply_pair,
          Equiv.port_ite_bind, Std.bind_assoc]
        rfl
    · simp only [h1, h2, false_and, or_false, if_false, Std.bind_assoc]
      rw [← hp]
      refine congrArg (Std.bind _) (funext fun x => ?_)
      obtain ⟨nm, val, rest⟩ := x
      simp only [to_vec_u8, Std.bind_ok, Equiv.result_bind_ok, Std.uncurry_apply_pair,
        Equiv.port_ite_bind, Std.bind_assoc]
      rfl

end

/-! ## Lengths -/

theorem url_put_len {url y : Slice U8} {o o' : I32} {c : U8}
    (h : stream.url_put url o c = .ok (o', y)) : y.length = url.length := by
  unfold stream.url_put at h
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok] at h
  split at h
  · rename_i hlt
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Std.Result.ok_injective h
    cases Std.Result.ok_injective ((Loop.update_set url _ c hlt).symm.trans hu)
    show (Slice.set _ _ _).val.length = url.val.length
    simp
  · obtain ⟨_, hu, h⟩ := bind_eq_ok h
    cases Std.Result.ok_injective hu
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Std.Result.ok_injective h
    rfl

theorem inplace_loop_len (n : Nat) : ∀ {url y : Slice U8} {len i o : I32},
    (len.val + 1 - i.val).toNat ≤ n → stream.mp_url_unescape_inplace_loop url len i o = .ok y →
      y.length = url.length := by
  induction n with
  | zero =>
    intro url y len i o hn h
    rw [stream.mp_url_unescape_inplace_loop.eq_def, ite_eq_right (by
      show ¬ i.val ≤ len.val
      omega)] at h
    cases Std.Result.ok_injective h
    rfl
  | succ n ih =>
    intro url y len i o hn h
    rw [stream.mp_url_unescape_inplace_loop.eq_def] at h
    split at h
    · rename_i hle
      have hle : i.val ≤ len.val := hle
      have k1 : (1#i32 : I32).val = 1 := rfl
      have k3 : (3#i32 : I32).val = 3 := rfl
      simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o1, u1⟩, hp, h⟩ := bind_eq_ok h
        obtain ⟨j, hj, h⟩ := bind_eq_ok h
        have := MetaPort.i32_add_ok hj
        exact (ih (by omega) h).trans (url_put_len hp)
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o1, u1⟩, hp, h⟩ := bind_eq_ok h
        obtain ⟨j, hj, h⟩ := bind_eq_ok h
        have := MetaPort.i32_add_ok hj
        exact (ih (by omega) h).trans (url_put_len hp)
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨u1, o1⟩, hp, h⟩ := bind_eq_ok h
      obtain ⟨j, hj, h⟩ := bind_eq_ok h
      have := MetaPort.i32_add_ok hj
      refine (ih (by omega) h).trans ?_
      split at hp
      · split at hp
        · obtain ⟨_, -, hp⟩ := bind_eq_ok hp
          obtain ⟨_, -, hp⟩ := bind_eq_ok hp
          obtain ⟨⟨_, _⟩, h1, hp⟩ := bind_eq_ok hp
          cases Std.Result.ok_injective hp
          exact url_put_len h1
        · obtain ⟨_, -, hp⟩ := bind_eq_ok hp
          obtain ⟨⟨_, _⟩, h1, hp⟩ := bind_eq_ok hp
          obtain ⟨_, -, hp⟩ := bind_eq_ok hp
          obtain ⟨⟨_, _⟩, h2, hp⟩ := bind_eq_ok hp
          obtain ⟨_, -, hp⟩ := bind_eq_ok hp
          obtain ⟨⟨_, _⟩, h3, hp⟩ := bind_eq_ok hp
          cases Std.Result.ok_injective hp
          exact ((url_put_len h3).trans (url_put_len h2)).trans (url_put_len h1)
      · obtain ⟨_, -, hp⟩ := bind_eq_ok hp
        obtain ⟨⟨_, _⟩, h1, hp⟩ := bind_eq_ok hp
        obtain ⟨_, -, hp⟩ := bind_eq_ok hp
        obtain ⟨⟨_, _⟩, h2, hp⟩ := bind_eq_ok hp
        obtain ⟨_, -, hp⟩ := bind_eq_ok hp
        obtain ⟨⟨_, _⟩, h3, hp⟩ := bind_eq_ok hp
        cases Std.Result.ok_injective hp
        exact ((url_put_len h3).trans (url_put_len h2)).trans (url_put_len h1)
    · cases Std.Result.ok_injective h
      rfl

theorem unescape_len {url : Slice U8} {y : Bytes} (h : stream.mp_url_unescape url = .ok y) :
    y.slice.length ≤ url.length := by
  unfold stream.mp_url_unescape stream.cstr_prefix rmpv_stream.rmpv_misc.clib.cstr stream.mp_url_unescape_inplace at h
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok, to_vec_u8, Std.bind_assoc, alloc.vec.Vec.deref_mut,
    Std.uncurry_apply_pair, vec_deref] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, h1, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, h2, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, h3, h⟩ := bind_eq_ok h
  cases Std.Result.ok_injective h
  exact (port_to_len h3).trans ((inplace_loop_len _ (Nat.le_refl _) h2).le.trans (port_to_len h1))

theorem bstrto0_len {s : Slice U8} {y : Bytes} (h : rmpv_stream.rmpv_misc.bstr.bstrto0 s = .ok y) :
    y.slice.length ≤ s.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstrto0 rmpv_stream.rmpv_misc.bstr.bstrdup0 at h
  rw [show @rmpv_stream.rmpv_misc.clib.strndup = @rmpv_misc.clib.strndup by with_unfolding_all rfl, strndup_ok] at h
  cases Std.Result.ok_injective h
  show (Slice.from _ _).val.length ≤ _
  rw [Slice.from_val]
  exact cut_length_le _ _

theorem lstrip_len {s y : Slice U8} (h : rmpv_stream.rmpv_misc.bstr.bstr_lstrip s = .ok y) :
    y.length ≤ s.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_lstrip at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact port_from_len h

theorem eatstart0_len {s p : Slice U8} {y : Bool × Slice U8}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 s p = .ok y) : y.2.length ≤ s.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 rmpv_stream.rmpv_misc.bstr.bstr_eatstart at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  cases b
  · cases Std.Result.ok_injective h
    exact Nat.le_refl _
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, h1, h⟩ := bind_eq_ok h
    cases Std.Result.ok_injective h
    exact bstr_cut_len h1

/-! The lengths of `Equiv/PortLen.lean`, of this crate's copies. -/

theorem cut_len {s y : Slice U8} {n : I32} (h : rmpv_stream.rmpv_misc.bstr.bstr_cut s n = .ok y) :
    y.length ≤ s.length := bstr_cut_len ((show @rmpv_stream.rmpv_misc.bstr.bstr_cut =
  @rmpv_misc.bstr.bstr_cut by with_unfolding_all rfl) ▸ h)

theorem cut_lt {s y : Slice U8} {n : I32} (hn : 0 < n.val) (hs : 0 < s.length)
    (hs2 : s.length < 2 ^ 31) (h : rmpv_stream.rmpv_misc.bstr.bstr_cut s n = .ok y) :
    y.length < s.length := MetaPort.cut_lt hn hs hs2 ((show @rmpv_stream.rmpv_misc.bstr.bstr_cut =
  @rmpv_misc.bstr.bstr_cut by with_unfolding_all rfl) ▸ h)

theorem splice_le {s y : Slice U8} {a b : I32}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_splice s a b = .ok y) : y.length ≤ s.length :=
  splice_len ((show @rmpv_stream.rmpv_misc.bstr.bstr_splice =
    @rmpv_misc.bstr.bstr_splice by with_unfolding_all rfl) ▸ h)

theorem strip_le {s y : Slice U8} (h : rmpv_stream.rmpv_misc.bstr.bstr_strip s = .ok y) :
    y.length ≤ s.length := strip_len ((show @rmpv_stream.rmpv_misc.bstr.bstr_strip =
  @rmpv_misc.bstr.bstr_strip by with_unfolding_all rfl) ▸ h)

theorem bstr0_le {s y : Slice U8} (h : rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok y) :
    y.length ≤ s.length := bstr0_len ((show @rmpv_stream.rmpv_misc.bstr.bstr0 =
  @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl) ▸ h)

theorem split_le {s t : Slice U8} {y : Bool × Slice U8 × Slice U8}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_split_tok s t = .ok y) :
    y.2.1.length ≤ s.length ∧ y.2.2.length ≤ s.length := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr_split_tok =
    @rmpv_misc.bstr.bstr_split_tok by with_unfolding_all rfl] at h
  exact ⟨split_tok_left h, split_tok_right h⟩

/-- The rest where no `;` is left. -/
theorem rest_neg {α : Type} {k : Bytes × Bytes → Result α} {p e : Bytes} {nm val v : Slice U8}
    {semi : I32} (h : semi < 0#i32) : ∃ y : Slice U8, y.length = 0 ∧
      rest k p e nm val semi v = take k p e nm val y := by
  refine ⟨v.drop (Slice.len v), ?_, ?_⟩
  rotate_left
  have hy := index_from_ok v (Slice.len v) (Loop.slice_len_val v).le
  · unfold rest
    rw [ite_eq_left h, hy]
    exact Std.bind_ok _ _
  · show (Slice.drop _ _).val.length = 0
    simp

theorem rest_pos {α : Type} {k : Bytes × Bytes → Result α} {p e : Bytes} {nm val v : Slice U8}
    {semi : I32} (h : ¬ semi < 0#i32) : rest k p e nm val semi v =
      Std.bind (semi + 1#i32) fun i => Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut v i) (take k p e nm val) :=
  ite_eq_right h


/-! ## The rest of the function -/

section
variable {H : Type} (inst : host.Host H) (s : stream_h.Stream)

/-- The end: the name without a path. -/
def last (nm : Slice U8) (h : H) : Result (Option Bytes × H) :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstrrchr nm (UScalar.hcast .I32 47#u8)) fun i =>
    Std.bind (rmpv_stream.rmpv_misc.bstr.bstrrchr nm (UScalar.hcast .I32 92#u8)) fun j =>
      Std.bind ((if i > j then i else j) + 1#i32) fun n =>
        Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut nm n) fun s5 =>
          Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_strip s5) fun nm =>
            if nm.length = 0 then .ok (none, h)
            else Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 nm) fun v => .ok (some v, h)

/-- What `header_to_utf8` leaves: the text converted, or the text. -/
def converted (text : Slice U8) : Option Bytes → Slice U8
  | none => text
  | some v => v.deref

/-- The function once `filename*`'s name is known. -/
def named (p : Bytes) (nm : Slice U8) (h : H) : Result (Option Bytes × H) :=
  if nm.length = 0 ∧ ¬ p.deref.length = 0 then
    Std.bind (inst.get_meta_cp h s.global) fun m =>
      Std.bind (network.header_to_utf8 inst m.2 s p.deref m.1.deref) fun x =>
        last (converted p.deref x.1) x.2
  else last nm h

theorem named_neg {p : Bytes} {nm : Slice U8} {h : H} (hc : ¬ (nm.length = 0 ∧ ¬ p.slice.length = 0)) :
    named inst s p nm h = last nm h := by
  unfold named
  rw [vec_deref, ite_eq_right hc]

theorem named_pos {p : Bytes} {nm : Slice U8} {h : H} (hc : nm.length = 0 ∧ ¬ p.slice.length = 0) :
    named inst s p nm h = Std.bind (inst.get_meta_cp h s.global) fun m =>
      Std.bind (network.header_to_utf8 inst m.2 s p.slice m.1.slice) fun x =>
        last (converted p.slice x.1) x.2 := by
  unfold named
  simp only [vec_deref]
  rw [ite_eq_left hc]

/-- The function once `filename*`'s value is split. -/
def decoded (h : H) (p : Bytes) (charset text : Slice U8) : Result (Option Bytes × H) :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 text) fun v =>
    Std.bind (stream.mp_url_unescape v.deref) fun u =>
      Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 u.deref) fun d =>
        Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 charset) fun c =>
          Std.bind (network.header_to_utf8 inst h s d c.deref) fun x =>
            named inst s p (converted (alloc.vec.Vec.deref ⟨d⟩) x.1) x.2

/-- The empty name. -/
def noName : Slice U8 := (alloc.vec.Vec.new U8).deref

/-- The function after its loop. -/
def found (h : H) (x : Bytes × Bytes) : Result (Option Bytes × H) :=
  Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_split_tok x.2.deref apostrophe) fun t =>
    if t.1 then
      Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_split_tok t.2.2 apostrophe) fun t' =>
        if t'.1 then decoded inst s h x.1 t.2.1 t'.2.2 else named inst s x.1 noName h
    else named inst s x.1 noName h

variable {inst s}

theorem last_eq (nm : Bytes) (h : H) : (do
    let s2 := alloc.vec.Vec.deref nm
    let i ← lift (UScalar.hcast .I32 47#u8)
    let slash ← rmpv_stream.rmpv_misc.bstr.bstrrchr s2 i
    let s3 := alloc.vec.Vec.deref nm
    let i1 ← lift (UScalar.hcast .I32 92#u8)
    let backslash ← rmpv_stream.rmpv_misc.bstr.bstrrchr s3 i1
    let sep ← if slash > backslash then ok slash else ok backslash
    let s4 := alloc.vec.Vec.deref nm
    let i2 ← sep + 1#i32
    let s5 ← rmpv_stream.rmpv_misc.bstr.bstr_cut s4 i2
    let name2 ← rmpv_stream.rmpv_misc.bstr.bstr_strip s5
    let b1 ← core.slice.Slice.is_empty name2
    if b1 then ok (none, h)
    else let v ← rmpv_stream.rmpv_misc.bstr.bstrto0 name2
         ok (some v, h)) = last nm.deref h := by
  unfold last
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok, empty_eq, decide_eq_true_eq]
  refine congrArg (Std.bind _) (funext fun i => ?_)
  refine congrArg (Std.bind _) (funext fun j => ?_)
  by_cases h : i > j <;> simp only [h, if_true, if_false, Std.bind_ok, Equiv.result_bind_ok]

theorem port_eq (h : H) (v : Slice U8) : network.mp_parse_content_disposition inst h s v =
    go (found inst s h) v (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8) := by
  unfold network.mp_parse_content_disposition go
  refine congrArg (Std.bind _) (funext fun x => ?_)
  obtain ⟨p, e⟩ := x
  simp only [Std.uncurry_apply_pair, last_eq]
  have hv : ∀ x : Bytes, alloc.vec.Vec.is_empty x = .ok (decide (x.deref.length = 0)) := fun x => by
    unfold alloc.vec.Vec.is_empty
    rw [CtrPort.deref_len]
  simp only [hv, Std.bind_ok, Equiv.result_bind_ok, decide_eq_true_eq]
  have hnamed : ∀ (nm : Bytes) (h1 : H), (do
      let (h2, name1) ←
        if nm.deref.length = 0 then
          if p.deref.length = 0 then ok (h1, nm)
          else
            let (meta_cp, h3) ← inst.get_meta_cp h1 s.global
            let (o, h4) ← network.header_to_utf8 inst h3 s p.deref meta_cp.deref
            let v ← match o with
                    | none => ok p
                    | some conv => ok conv
            ok (h4, v)
        else ok (h1, nm)
      last name1.deref h2) = named inst s p nm.deref h1 := by
    intro nm h1
    unfold named
    by_cases a : nm.deref.length = 0 <;> by_cases b : p.deref.length = 0 <;>
      simp only [a, b, if_true, if_false, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and, false_and,
        Std.bind_ok, Equiv.result_bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun m => ?_)
    obtain ⟨cp, h3⟩ := m
    simp only [Std.uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun y => ?_)
    obtain ⟨o, h4⟩ := y
    cases o <;> simp only [Std.uncurry_apply_pair, Std.bind_ok, Equiv.result_bind_ok] <;> rfl
  have h2 : ∀ x : Bytes × H, _ := fun x => hnamed x.1 x.2
  refine (congrArg (Std.bind _) (funext fun x => ?_)).trans (b := Std.bind (network.disposition_ext_name inst h s e.deref) fun x => named inst s p x.1.deref x.2) ?_
  · obtain ⟨nm, h1⟩ := x
    exact h2 (nm, h1)
  unfold network.disposition_ext_name found decoded
  simp only [Aeneas.Std.lift, Std.bind_ok, Equiv.result_bind_ok, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun t => ?_)
  obtain ⟨q, cs, r⟩ := t
  cases q
  · simp only [Std.uncurry_apply_pair, if_false, Bool.false_eq_true, Std.bind_ok, Equiv.result_bind_ok]
    rfl
  simp only [Std.uncurry_apply_pair, if_true, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun t => ?_)
  obtain ⟨q, cs', r'⟩ := t
  cases q
  · simp only [Std.uncurry_apply_pair, if_false, Bool.false_eq_true, Std.bind_ok, Equiv.result_bind_ok]
    rfl
  simp only [Std.uncurry_apply_pair, if_true, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun v => ?_)
  refine congrArg (Std.bind _) (funext fun u => ?_)
  refine congrArg (Std.bind _) (funext fun d => ?_)
  refine congrArg (Std.bind _) (funext fun c => ?_)
  refine congrArg (Std.bind _) (funext fun y => ?_)
  obtain ⟨o, h4⟩ := y
  cases o <;> simp only [Std.uncurry_apply_pair, to_vec_u8, Std.bind_ok, Equiv.result_bind_ok] <;> rfl

end

/-! ## Lengths of the text -/

theorem converted_len {H : Type} {inst : host.Host H} {h : H} {s : stream_h.Stream} {text cp : Slice U8}
    {y : Option (alloc.vec.Vec U8) × H} (ht : text.length < 2 ^ 20)
    (hy : network.header_to_utf8 inst h s text cp = .ok y) :
    (converted text y.1).length ≤ 2 * text.length := by
  unfold network.header_to_utf8 at hy
  obtain ⟨⟨c, h1⟩, -, hy⟩ := bind_eq_ok hy
  simp only [Std.uncurry_apply_pair] at hy
  obtain ⟨o, ho, hy⟩ := bind_eq_ok hy
  cases Std.Result.ok_injective hy
  cases o with
  | none => show text.length ≤ _; omega
  | some v =>
    have := SanitizeLen.iconv_len ht ((show @rmpv_stream.rmpv_misc.charset_conv.mp_iconv_to_utf8 =
      @rmpv_misc.charset_conv.mp_iconv_to_utf8 by with_unfolding_all rfl) ▸ ho)
    show (alloc.vec.Vec.deref v).val.length ≤ _
    rw [vec_deref]
    exact this.1

/-! ## Where the C side's copies are -/

/-- Every run of `f` that returns gives NULL or the start of a new block. -/
def News (f : Achates.M Achates.Ptr) : Prop := ∀ M a M', f.run M = .ok (a, M') →
  a = .null ∨ ∃ b, a = .obj b 0 ∧ M.blocks.size ≤ b

theorem News.of_dups {f : Achates.M Achates.Ptr} (h : Dups f) : News f := fun M a M' hr =>
  (h M a M' hr).imp_right fun h => ⟨_, h.1, Nat.le_refl _⟩

theorem News.bind {β : Type} {f : Achates.M β} {g : β → Achates.M Achates.Ptr}
    (hf : KeepsKin none 0 f) (hg : ∀ a, News (g a)) : News (f >>= g) := by
  intro M b M2 h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    have hs := (hf.out nofun M a M1 (Nat.zero_le _) hfm).size
    exact (hg a M1 b M2 h).imp_right fun ⟨b, h1, h2⟩ => ⟨b, h1, Nat.le_trans hs h2⟩

/-- What comes after the copy and returns it. -/
theorem News.then {β : Type} {f : Achates.M Achates.Ptr} {g : Achates.Ptr → Achates.M β} (hf : News f) :
    News (f >>= fun a => g a >>= fun _ => Pure.pure a) := by
  intro M b M2 h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    simp only [except_bind_ok] at h
    cases hg : (g a).run M1 with
    | error e => rw [hg] at h; cases h
    | ok q =>
      rw [hg] at h
      cases h
      exact hf M _ M1 hfm

theorem News.done {f : Achates.M Achates.Ptr} (h : News f) : News (f >>= Pure.pure) := by
  rw [bind_pure]
  exact h

theorem News.ite {p : Prop} [Decidable p] {f g : Achates.M Achates.Ptr} (hf : News f) (hg : News g) :
    News (if p then f else g) := by
  split
  · exact hf
  · exact hg

theorem News.xstrdup (ctx p : Achates.Ptr) : News (Achates.Talloc.ta_xstrdup ctx p) := by
  refine .of_dups ?_
  unfold Achates.Talloc.ta_xstrdup
  split
  · intro M a M' h
    cases h
    exact .inl rfl
  · exact Dups.bind (Reads.cstr _) fun _ => Dups.ta_xstrndup _ _ _

theorem News.bstrdup0 (f : Nat) (ctx : Achates.Ptr) (str : Achates.Agg) :
    News (Stream.Misc.Bstr_h.bstrdup0 f ctx str) := by
  unfold Stream.Misc.Bstr_h.bstrdup0
  refine News.bind (by kin_run) fun p => News.then ?_
  refine News.bind (by kin_run) fun _ => ?_
  refine News.bind (by kin_run) fun _ => ?_
  refine News.bind (by kin_run) fun _ => ?_
  refine News.bind (by kin_run) fun _ => ?_
  exact .of_dups (Dups.ta_xstrndup _ _ _)

theorem News.bstrto0 (f : Nat) (ctx : Achates.Ptr) (str : Achates.Agg) :
    News (Stream.Misc.Bstr_h.bstrto0 f ctx str) := by
  unfold Stream.Misc.Bstr_h.bstrto0
  refine News.bind (by kin_run) fun p => News.then ?_
  refine News.bind (by kin_run) fun _ => ?_
  refine News.bind (by kin_run) fun _ => ?_
  refine News.ite ?_ ?_
  · refine News.bind (by kin_run) fun _ => ?_
    exact News.done (News.bstrdup0 _ _ _)
  · exact News.done (News.xstrdup _ _)

theorem News.mp_url_unescape (f : Nat) (ctx url : Achates.Ptr) :
    News (Stream.Stream.Stream_c.mp_url_unescape f ctx url) := by
  unfold Stream.Stream.Stream_c.mp_url_unescape
  exact News.then (News.xstrdup _ _)

/-! ## The parent of the C side's copies -/

section
variable {par : Option Nat} {k : Nat} {ctx : Achates.Ptr}

theorem kin_xstrdup (hc : parentOf ctx = par) (p : Achates.Ptr) :
    KeepsKin par k (Achates.Talloc.ta_xstrdup ctx p) := by
  unfold Achates.Talloc.ta_xstrdup
  split
  · exact .pure _
  · exact .bind (Reads.cstr _).keeps fun _ => .ta_xstrndup hc _ _

theorem kin_bstrdup0 (f : Nat) (hc : parentOf ctx = par) (str : Achates.Agg) :
    KeepsKin par k (Stream.Misc.Bstr_h.bstrdup0 f ctx str) := by
  unfold Stream.Misc.Bstr_h.bstrdup0
  refine .bind (by kin_run) fun p => .bind ?_ fun _ => .bind (by kin_run) fun _ => .pure _
  refine .bind (by kin_run) fun _ => .bind (by kin_run) fun _ => .bind (by kin_run) fun _ => .bind (by kin_run) fun _ => ?_
  exact .ta_xstrndup hc _ _

theorem kin_bstrto0 (f : Nat) (hc : parentOf ctx = par) (str : Achates.Agg) :
    KeepsKin par k (Stream.Misc.Bstr_h.bstrto0 f ctx str) := by
  unfold Stream.Misc.Bstr_h.bstrto0
  refine .bind (by kin_run) fun p => .bind ?_ fun _ => .bind (by kin_run) fun _ => .pure _
  refine .bind (by kin_run) fun _ => .bind (by kin_run) fun _ => .ite ?_ ?_
  · exact .bind (by kin_run) fun _ => .bind (kin_bstrdup0 f hc _) fun _ => .pure _
  · exact .bind (kin_xstrdup hc _) fun _ => .pure _

theorem kin_url_unescape (f : Nat) (hc : parentOf ctx = par) (url : Achates.Ptr) :
    KeepsKin par k (Stream.Stream.Stream_c.mp_url_unescape f ctx url) := by
  unfold Stream.Stream.Stream_c.mp_url_unescape
  refine .bind (kin_xstrdup hc _) fun _ => .bind ?_ fun _ => .pure _
  unfold Stream.Stream.Stream_c.mp_url_unescape_inplace Achates.Libc.strlen
  exact .bind (.bind (Reads.cstr _).keeps fun _ => .pure _) fun _ => by kin_run

end

end Equiv.DispPort
