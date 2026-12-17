import Equiv.Ring
import Equiv.RingSteps
import Equiv.Copy
import Equiv.Host
import Equiv.Round
/-!
# A function that may replace a ring buffer

`stream_resize_buffer` allocates a new ring under the stream with
`ta_alloc_size`, copies the bytes it keeps into it, frees the old ring
with `ta_free` and points the stream at the new one. A theorem whose C
side may call it states its memory after by `Rebuffered` (`Equiv.Ring`),
and imports this module.

The struct tier's closers here (each a `struct_close`):

* `rebuffered_frame` takes a path on which the function replaced no
  ring: there the memory after is `UnchangedIn` the regions written,
  which asks more than `Rebuffered` (`rebuffered_of_unchangedIn`).
* `rebuffered_replace` takes a path that replaced the ring, from the
  memory at the end back to the caller's: a write inside the regions
  written or to a block the function pushed, the end of the old ring (a
  block a member of `ds` points to) or of a pushed block, a block pushed
  that is a talloc allocation without a destructor (as `ta_alloc_size`
  pushes one), and a call that keeps the memory (`rebuffered_through`).
* `ring_new` takes the new ring: `RingAt` of the block pushed, its bytes
  up to the stream's `buf_end` the port's, through the writes after the
  push (`ringAt_push_new`).
* `ring_shrink` takes a ring the function kept with fewer bytes defined
  than before (`stream_drop_buffers` sets `buf_end` to 0): `ring_frame`
  to the ring before, at its own end (`ringAt_take`).

The steps of a path through `ta_alloc_size` and `ta_free` are in
`Equiv.RingSteps`.
-/

namespace Equiv
open Achates

/-! ## `Rebuffered` through what a function does -/

/-- A write keeps all of every block but its bytes. -/
theorem wr_block_meta (M : Mem) (b' : Nat) (o : Int) (bs : Array MByte) (i : Nat)
    (hi : i < M.blocks.size) (hi' : i < (wr M b' o bs).blocks.size) :
    { (wr M b' o bs).blocks[i] with data := M.blocks[i].data } = M.blocks[i] := by
  have h := wr_getElem? M b' o bs i
  rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi] at h
  by_cases hc : 0 ≤ o ∧ b' = i
  · rw [ite_eq_left hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [h]
  · rw [ite_eq_right hc] at h
    rw [Option.some.inj h]

theorem rebuffered_refl (m : Mem) (ds : List (Ptr × Int)) (rs : List (Ptr × Nat)) :
    Rebuffered m m ds rs :=
  ⟨Nat.le_refl _, fun i h _ => ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩,
    fun i h h' => absurd h (by omega)⟩

/-- A block pushed: a talloc allocation without a destructor where it is
live, as `ta_alloc_size` pushes one. -/
theorem rebuffered_push {m M : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)} (x : Block)
    (h : Rebuffered m M ds rs) (hx : x.live = true → x.kind = .talloc ∧ x.dtor = none) :
    Rebuffered m { M with blocks := M.blocks.push x } ds rs := by
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi hr => ?_, fun i hi hi' hl => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi hr
    exact ⟨blk', by rw [push_get_lt M x (by omega), hb'], he, hsz, hj⟩
  · simp only [Array.size_push] at hi
    by_cases hlt : i < M.blocks.size
    · simp only [Array.getElem_push, hlt, dite_true] at hl ⊢
      exact hn i hlt hi' hl
    · simp only [Array.getElem_push, hlt, dite_false] at hl ⊢
      exact hx hl

/-- The blocks after `m` keep what `Rebuffered` says of them through a
write. -/
theorem rebuffered_wr_after {m M : Mem} {b : Nat} {o : Int} {bs : Array MByte}
    (hn : ∀ i (h : i < M.blocks.size), m.blocks.size ≤ i → M.blocks[i].live = true →
      M.blocks[i].kind = .talloc ∧ M.blocks[i].dtor = none) :
    ∀ i (h : i < (wr M b o bs).blocks.size), m.blocks.size ≤ i →
      (wr M b o bs).blocks[i].live = true →
      (wr M b o bs).blocks[i].kind = .talloc ∧ (wr M b o bs).blocks[i].dtor = none := by
  intro i hi hi' hl
  have hi0 : i < M.blocks.size := by simpa using hi
  have hm := block_meta (wr_block_meta M b o bs i hi0 hi)
  rw [hm.1] at hl
  rw [hm.2.1, hm.2.2.2]
  exact hn i hi0 hi' hl

/-- A write inside the regions written. -/
theorem rebuffered_wr_in {m M : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)} {b : Nat}
    {o : Int} {bs : Array MByte} (h : Rebuffered m M ds rs) (hc : Covers rs b o bs.size) :
    Rebuffered m (wr M b o bs) ds rs := by
  obtain ⟨o0, k, hr, h0, h1⟩ := covers_mem hc
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simpa using hs, fun i hi hrb => ?_, rebuffered_wr_after hn⟩
  obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi hrb
  by_cases ho : 0 ≤ o
  · by_cases hbi : b = i
    · subst hbi
      refine ⟨{ blk' with data := write blk'.data o.toNat bs }, ?_, he, ?_, ?_⟩
      · rw [wr_getElem?]; simp [ho, hb']
      · simp only [Loop.size_write]; exact hsz
      · intro j hj'
        rw [Loop.write_get, if_neg ?_]
        · exact hj j hj'
        · have := hj' _ hr
          simp only [ApartAt] at this
          omega
    · refine ⟨blk', ?_, he, hsz, hj⟩
      rw [wr_getElem?]; simp [hbi, hb']
  · have : wr M b o bs = M := by simp [wr, ho]
    rw [this]; exact ⟨blk', hb', he, hsz, hj⟩

/-- A write to a block after `m`'s. -/
theorem rebuffered_wr_new {m M : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)} {b : Nat}
    {o : Int} {bs : Array MByte} (h : Rebuffered m M ds rs) (hb : m.blocks.size ≤ b) :
    Rebuffered m (wr M b o bs) ds rs := by
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simpa using hs, fun i hi hrb => ?_, rebuffered_wr_after hn⟩
  obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi hrb
  refine ⟨blk', ?_, he, hsz, hj⟩
  rw [wr_getElem?, if_neg (by omega), hb']

/-- The end of a ring of `m` the members `ds` point to, or of a block
after `m`'s. -/
theorem rebuffered_kill {m M : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)} {k : Nat}
    (h : Rebuffered m M ds rs) (hk : RingBlock m ds k ∨ m.blocks.size ≤ k) :
    Rebuffered m { M with blocks := M.blocks.modify k kill } ds rs := by
  obtain ⟨hs, hb, hn⟩ := h
  refine ⟨by simp only [Array.size_modify]; omega, fun i hi hr => ?_, fun i hi hi' hl => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hb i hi hr
    have hne : k ≠ i := by
      rintro rfl
      rcases hk with hk | hk
      · exact hr hk
      · omega
    exact ⟨blk', by rw [kill_get_ne M hne, hb'], he, hsz, hj⟩
  · simp only [Array.size_modify] at hi
    simp only [Array.getElem_modify] at hl ⊢
    by_cases hki : k = i
    · simp [hki, kill] at hl
    · simp only [hki, if_false] at hl ⊢
      exact hn i hi hi' hl

/-- Through a call that keeps the memory (`Unchanged`). -/
theorem rebuffered_unchanged {m M M' : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)}
    (hu : Unchanged M M') (h : Rebuffered m M ds rs) : Rebuffered m M' ds rs := by
  obtain ⟨hs, hb, hn⟩ := h
  obtain ⟨hu1, hu2, hu3⟩ := hu
  refine ⟨by omega, fun i hi hr => ?_, fun i hi hi' hl => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hb i hi hr
    have hiM : i < M.blocks.size := by omega
    refine ⟨blk', ?_, he, hsz, hj⟩
    rw [hu2 i hiM, ← hb', Array.getElem?_eq_getElem hiM]
  · by_cases hlt : i < M.blocks.size
    · have he : M'.blocks[i] = M.blocks[i] := by
        have := hu2 i hlt
        rw [Array.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      rw [he] at hl ⊢
      exact hn i hlt hi' hl
    · rw [hu3 i hi (by omega)] at hl
      cases hl

/-- Through a call that keeps every byte of the memory
(`UnchangedIn` of no regions). -/
theorem rebuffered_unchangedIn {m M M' : Mem} {ds : List (Ptr × Int)} {rs : List (Ptr × Nat)}
    (hu : UnchangedIn M M' []) (h : Rebuffered m M ds rs) : Rebuffered m M' ds rs := by
  refine rebuffered_unchanged ⟨hu.1, fun i hi => ?_, hu.2.2⟩ h
  obtain ⟨blk', hb', he, hsz, hj⟩ := hu.2.1 i hi
  have hd : blk'.data = M.blocks[i].data :=
    Array.ext_getElem? (fun j => hj j (fun r hr => absurd hr List.not_mem_nil))
  rw [hb']
  congr 1
  rw [← he, ← hd]

/-! ## A new ring -/

/-- The block a function pushed, as a ring of the bytes of `s` filled up
to byte 0: a live talloc allocation without a destructor, as long as `s`,
under a block of `M`, where every live talloc block's parent is a block
of `M`, as `TaLeaf` of any block says. -/
theorem ringAt_push_new {M : Mem} {b0 : Nat} {s : List Aeneas.Std.U8} {k : Nat} (x : Block)
    (h : TaLeaf M b0) (hl : x.live = true) (hk : x.kind = .talloc) (hd : x.dtor = none)
    (hq : ∀ q, x.parent = some q → q < M.blocks.size)
    (hs : x.data.size = s.length) (hm : s.length = k + 1)
    (hp : s.length.isPowerOfTwo ∧ s.length ≤ ringMax) :
    RingAt { M with blocks := M.blocks.push x } M.blocks.size s 0 k := by
  have hnew : blockOf { M with blocks := M.blocks.push x } M.blocks.size = x :=
    blockOf_eq (push_get_new M x)
  refine ⟨⟨M.blocks.size, 0, x, rfl, push_get_new M x, hl, le_refl _, by simp, fun i hi => ?_⟩,
    by rw [hnew]; exact hs, hm, hp, ⟨by rw [hnew]; exact hk, by rw [hnew]; exact hd,
    fun i hi hli hki q hqi => ?_⟩⟩
  · simp at hi
  · obtain ⟨-, -, hc⟩ := h
    simp only [Array.size_push] at hi ⊢
    by_cases hlt : i < M.blocks.size
    · simp only [Array.getElem_push, hlt, dite_true] at hli hki hqi
      have := hc i hlt hli hki q hqi
      omega
    · simp only [Array.getElem_push, hlt, dite_false] at hli hki hqi
      have := hq q hqi
      omega

/-- The first `k` bytes of a region are a region. -/
theorem region_prefix {m : Mem} {p : Ptr} {bs : List Aeneas.Std.U8}
    (hr : Region m p bs) (k : Nat) : Region m p (bs.take k) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := hr
  refine ⟨b, o, blk, rfl, hb, hl, h0, by simp only [List.length_take]; omega, fun i hi => ?_⟩
  simp only [List.length_take] at hi
  rw [hd i (by omega)]
  simp

/-- A ring with fewer of its bytes defined, as `stream_drop_buffers`
leaves the ring it keeps (`buf_end` 0). -/
theorem ringAt_take {m : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n n' k : Nat}
    (h : RingAt m b s n k) (hn : n' ≤ n) : RingAt m b s n' k := by
  obtain ⟨hr, hs, hl, hp, ht⟩ := h
  refine ⟨?_, hs, hl, hp, ht⟩
  have := region_prefix hr n'
  rwa [List.take_take, Nat.min_eq_left hn] at this

/-! ## The caller's regions through the end of the ring -/

/-- A region the struct's `RingApart` puts apart from its ring is not in
the ring's block: the ring is all of its block (`RingAt`). -/
theorem ring_ne_of_region {m : Mem} {w b : Nat} {o : Int} {s bs : List Aeneas.Std.U8}
    {n k K : Nat} (hr : RingAt m w s n k) (hreg : Region m (.obj b o) bs) (hne : bs ≠ [])
    (ha : ApartAt (.obj b o) K (.obj w 0) s.length) (hK : 0 < K) : w ≠ b := by
  intro hwb
  subst hwb
  obtain ⟨b', o', blk, he, hb, -, h0, hsz, -⟩ := hreg
  cases he
  have hs := hr.2.1
  rw [blockOf_eq hb] at hs
  have hl : 0 < bs.length := List.length_pos_of_ne_nil hne
  simp only [ApartAt, ne_eq, not_true_eq_false, false_or] at ha
  omega

/-- A region of the caller's memory through the end of a ring the
struct puts it apart from. -/
theorem region_kill_ring {m M : Mem} {w b : Nat} {o : Int} {s bs : List Aeneas.Std.U8}
    {n k K : Nat} (h : Region M (.obj b o) bs) (hr : RingAt m w s n k)
    (h0 : Region m (.obj b o) bs) (ha : ApartAt (.obj b o) K (.obj w 0) s.length)
    (hK : 0 < K) (hne : bs ≠ []) :
    Region { M with blocks := M.blocks.modify w kill } (.obj b o) bs :=
  region_kill h (ring_ne_of_region hr h0 hne ha hK)

/-- An optional C string of the caller's memory, likewise. -/
theorem optRegion_kill_ring {m M : Mem} {q : Ptr} {t : Option (List Aeneas.Std.U8)} {w : Nat}
    {s : List Aeneas.Std.U8} {n k : Nat} (h : OptRegion M q t) (hr : RingAt m w s n k)
    (h0 : OptRegion m q t) (ha : ApartAt q (optLen t) (.obj w 0) s.length) :
    OptRegion { M with blocks := M.blocks.modify w kill } q t := by
  cases t with
  | none => exact h
  | some bs =>
    obtain ⟨b, o, rfl⟩ := region_obj h0
    exact region_kill h (ring_ne_of_region hr h0 (by simp) ha (by simp [optLen]))

/-- A ring's block is a talloc leaf. -/
theorem taLeaf_of_ringAt {m : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (h : RingAt m b s n k) : TaLeaf m b :=
  h.2.2.2.2

/-! ## The numbers of a new ring -/

theorem signExtend_toNat_small {w : Nat} (x : BitVec 32) (hx : x.toNat < 2 ^ 31) (hw : 32 ≤ w) :
    (BitVec.signExtend w x).toNat = x.toNat := by
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, BitVec.toNat_setWidth]
  apply Nat.mod_eq_of_lt
  calc x.toNat < 2 ^ 32 := x.isLt
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw

theorem round_le_of_le {r : Nat} (h : r ≤ 2 ^ 24) :
    1 ≤ Round.round r ∧ Round.round r ≤ 2 ^ 25 := by
  rw [Round.round_bound]
  split
  · omega
  · split
    · have : min (Round.gap r) r ≤ r := Nat.min_le_right _ _
      omega
    · omega

/-- The numbers of a ring of `round r` bytes, `r` at most 16 MiB: its
length as the C model's block (`signExtend` at 64 bits) and the port's
vector (at the platform's bits) have it, its mask plus one, and that it
is a power of 2 at most `ringMax`. -/
theorem ring_round {r w : Nat} (h : r ≤ 2 ^ 24) (hw : 32 ≤ w) :
    (BitVec.signExtend w (BitVec.ofNat 32 (Round.round r))).toNat = Round.round r ∧
    (BitVec.ofNat 32 (Round.round r) - 1#32).toNat + 1 = Round.round r ∧
    ((Round.round r).isPowerOfTwo ∧ Round.round r ≤ ringMax) := by
  obtain ⟨h1, h2⟩ := round_le_of_le h
  have hx : (BitVec.ofNat 32 (Round.round r)).toNat = Round.round r := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  refine ⟨?_, ?_, Round.isPowerOfTwo_round (by omega), by unfold ringMax; omega⟩
  · rw [signExtend_toNat_small _ (by omega) hw, hx]
  · rw [BitVec.toNat_sub, hx]
    simp only [BitVec.toNat_ofNat]
    omega

theorem numBits_ge : 32 ≤ System.Platform.numBits := by
  rcases System.Platform.numBits_eq with h | h <;> omega

/-! ## The closers -/

section
open Lean Elab Tactic Meta

/-- Where the goal's memory is the one after a call whose contract the
context holds (`Unchanged M M'`, or `∀ rs, UnchangedIn M M' rs` as
`host_call` carries it), the goal of the memory before the call. -/
elab "rebuffered_through" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOfArity ``Equiv.Rebuffered 4 do throwError "rebuffered_through: not Rebuffered"
  let M' := t.getArg! 1
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Unchanged 2 then
      unless ← withReducible (isDefEq (ty.getArg! 1) M') do continue
      let hs ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| refine Equiv.rebuffered_unchanged $hs ?_))
      return
    let ends ← forallTelescope ty fun xs b => do
      unless xs.size == 1 && b.isAppOfArity ``Equiv.UnchangedIn 3 do return false
      withReducible (isDefEq (b.getArg! 1) M')
    if ends then
      let hs ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| refine Equiv.rebuffered_unchangedIn ($hs []) ?_))
      return
  throwError "rebuffered_through: no call's frame ends at the goal's memory"

end

/-- `Rebuffered m M ds rs` back from the memory at the end to the
caller's: a write to a block pushed since `m` or inside the regions
`rs`, the end of a block pushed since `m` or of a ring a member of `ds`
points to in `m` (that member's read is a hypothesis), a block pushed
that is a talloc allocation without a destructor (as `ta_alloc_size`
pushes one), and a call that keeps the memory. -/
macro "rebuffered_replace" : tactic => `(tactic| (
  goal_is [Equiv.Rebuffered]
  repeat (first
    | (mem_form kill; refine Equiv.rebuffered_kill ?_ (.inr (by omega_near)))
    | (mem_form kill; refine Equiv.rebuffered_kill ?_
        (.inl ⟨_, List.mem_singleton_self _, by first | assumption | (unfold Equiv.FieldIs; assumption)⟩))
    | (mem_form kill; refine Equiv.rebuffered_kill ?_
        (.inl ⟨_, List.mem_singleton_self _, by
          unfold Equiv.FieldIs; exact ⟨_, by assumption, by assumption⟩⟩))
    | (mem_form wr; refine Equiv.rebuffered_wr_new ?_ (by omega_near))
    | (mem_form wr; refine Equiv.rebuffered_wr_in ?_ (by covers_arith))
    | (mem_form push; refine Equiv.rebuffered_push _ ?_ (fun _ => ⟨rfl, rfl⟩))
    | rebuffered_through)
  exact Equiv.rebuffered_refl _ _ _))

/-- `RingAt` of the ring a function made: through the writes apart from it
and the blocks ended since, and the calls that keep it, back to its push
(`ringAt_push_new`), whose length is a power of 2 (`ring_pow2`). -/
syntax "ring_pow2" : tactic

macro "ring_new" : tactic => `(tactic| (
  goal_is [Equiv.RingAt]
  repeat (first
    | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
    | (mem_form wr; refine Equiv.ringAt_wr ?_ (by apart_arith))
    | ring_through)
  mem_form push
  refine Equiv.ringAt_push_new _ ‹_› rfl rfl rfl ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Option.some.injEq] at hq
    subst hq
    omega_near
  · simp only [Array.size_replicate, Aeneas.Std.alloc.vec.Vec.length] at *
    omega_near
  · simp only [Array.size_replicate, Aeneas.Std.alloc.vec.Vec.length] at *
    omega_near
  · ring_pow2))

section
open Lean Elab Tactic Meta

/-- `RingAt` of a ring the function kept, with fewer bytes defined than
a hypothesis of the same block says (`stream_drop_buffers` sets
`buf_end` to 0): `ring_frame` to that hypothesis, with the goal's end
put at most its end (`ringAt_take`). The hypothesis's end is named, as
`apply` would leave it to be found. -/
elab "ring_shrink" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Equiv.RingAt 5 do throwError "ring_shrink: not a ring"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAt 5 && ty.getArg! 1 == t.getArg! 1 do continue
    let n := ty.getArg! 3
    if n == t.getArg! 3 then continue
    let s ← saveState
    try
      let ns ← Term.exprToSyntax n
      evalTactic (← `(tactic| (refine Equiv.ringAt_take (n := $ns) ?_ (by omega); ring_frame)))
      return
    catch _ => s.restore
  throwError "ring_shrink: no ring of the block with more bytes defined"

end

/-- `Rebuffered m m' ds rs` where the function wrote the regions `rs`
and the blocks it pushed only, as `unchanged_wr` and `unchanged_frame`
show `UnchangedIn m m' rs`. -/
macro "rebuffered_frame" : tactic => `(tactic| (
  goal_is [Equiv.Rebuffered]
  refine Equiv.rebuffered_of_unchangedIn _ ?_
  first | unchanged_wr | unchanged_frame))

section
open Lean Elab Tactic Meta

/-- A region or an optional C string at the memory after a call of the
outside world (`Unchanged m0 m1` in the context): the same in `m0`
(`region_carry`, `optRegion_carry`). -/
elab "region_through" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let lem ← if t.isAppOfArity ``Equiv.Region 3 then pure ``Equiv.Host.region_carry
    else if t.isAppOfArity ``Equiv.OptRegion 3 then pure ``Equiv.Host.optRegion_carry
    else throwError "region_through: not a region"
  let M := t.getArg! 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.Unchanged 2 && ty.getArg! 1 == M do continue
    let hs ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| refine $(mkIdent lem) $hs ?_))
    return
  throwError "region_through: no call ends at the goal's memory"

/-- For the first `Round.round r` of the goal, `r` at most 16 MiB by a
struct's `RingAsk` (`ringAsk_val`): the numbers of a ring of that many
bytes (`ring_round`), at 64 bits and at the platform's. -/
elab "ring_round_facts" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? (·.isAppOfArity ``Round.round 1) | throwError "ring_round_facts: no rounding"
  let r := e.appArg!
  let rTy ← mkAppM ``LE.le #[r, mkNatLit (2 ^ 24)]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAsk 1 do continue
    let hs ← Term.exprToSyntax d.toExpr
    let s ← saveState
    try
      let hr ← Term.exprToSyntax (← Equiv.RingSteps.proveStrict rTy (← `(tactic|
        first
          | exact ((Equiv.ringAsk_val _).mp $hs).1
          | exact ((Equiv.ringAsk_val _).mp $hs).2)))
      evalTactic (← `(tactic| (
        have hround := Equiv.ring_round (w := 64) $hr (by decide)
        have hround' := Equiv.ring_round (w := System.Platform.numBits) $hr Equiv.numBits_ge)))
      return
    catch _ => s.restore
  throwError "ring_round_facts: no ask bounds the rounding"

/-- `RingAt` of the ring a function made, where it called the outside
world before it pushed the ring: through the writes apart from it, the
blocks ended since and the calls, back to its push (`ringAt_push_new`).
The talloc facts of the memory of the push are the old ring's, carried
there (`ring_frame`, `taLeaf_of_ringAt`); its length is the rounding of
the ask (`ring_round_facts`). -/
elab "ring_new_call" : tactic => withMainContext do
  evalTactic (← `(tactic| (
    goal_is [Equiv.RingAt]
    repeat (first
      | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
      | (mem_form wr; refine Equiv.ringAt_wr ?_ (by apart_arith))
      | ring_through)
    mem_form push
    ring_round_facts)))
  withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let bs := (t.getArg! 0).getArg! 0
  unless bs.isAppOfArity ``Array.push 3 do throwError "ring_new_call: not a push"
  let blocks := bs.getArg! 1
  let M ← if blocks.isAppOfArity ``Achates.Mem.blocks 1 then pure blocks.appArg!
    else match blocks with
      | .proj _ _ m => pure m
      | _ => throwError "ring_new_call: the memory before the push"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAt 5 do continue
    let s ← saveState
    try
      let ring ← mkAppM ``Equiv.RingAt #[M, ty.getArg! 1, ty.getArg! 2, ty.getArg! 3, ty.getArg! 4]
      let hR ← Equiv.RingSteps.proveStrict ring (← `(tactic| (ring_frame; done)))
      let hl ← Term.exprToSyntax (← mkAppM ``Equiv.taLeaf_of_ringAt #[hR])
      evalTactic (← `(tactic| (
        refine Equiv.ringAt_push_new _ $hl rfl rfl rfl ?_ ?_ ?_ ?_
        · intro q hq
          simp only [Option.some.injEq] at hq
          subst hq
          first | omega_near | (mem_facts; omega)
        · simp [Aeneas.Std.alloc.vec.Vec.val, Aeneas.Std.alloc.vec.Vec.from, hround.1, hround'.1]
        · simp [Aeneas.Std.alloc.vec.Vec.val, Aeneas.Std.alloc.vec.Vec.from, hround'.1, hround.2.1]
        · simp only [Aeneas.Std.alloc.vec.Vec.val, Aeneas.Std.alloc.vec.Vec.from,
            Aeneas.Std.Slice.from_val, List.length_replicate, hround'.1]
          exact hround.2.2)))
      return
    catch _ => s.restore
  throwError "ring_new_call: no ring whose talloc facts reach the push"

end

/-- A region of the caller's memory where the function called the outside
world and replaced the struct's ring: `region_frame`'s steps, the end of
the old ring (`region_kill_ring`, from the struct's `RingApart`), and the
call (`region_through`). -/
macro "region_call_frame" : tactic => `(tactic| (
  goal_is [Equiv.Region]
  own_facts
  repeat (first
    | (mem_form kill; refine Equiv.region_kill ?_ (by wr_arith))
    | (mem_form kill; refine Equiv.region_kill_ring ?_ (by assumption) (by assumption)
        (by assumption) (by omega) (by simp))
    | (mem_form wr; refine Equiv.region_wr_apart ?_ (by apart_arith))
    | (mem_form push; refine Equiv.region_push _ ?_)
    | region_through)
  assumption))

/-- An optional C string of the caller's memory, likewise
(`optRegion_kill_ring`). -/
macro "optregion_call_frame" : tactic => `(tactic| (
  goal_is [Equiv.OptRegion]
  own_facts
  repeat (first
    | (mem_form kill; refine Equiv.optRegion_kill ?_ ‹_› (by wr_arith))
    | (mem_form kill; refine Equiv.optRegion_kill_ring ?_ (by assumption) (by assumption)
        (by assumption))
    | (mem_form wr; refine Equiv.optRegion_wr ?_ ?_; rotate_left; first
        | exact Equiv.optRegion_apart_new ‹_› (by omega_near) _ _
        | exact Equiv.apartAt_mono ‹_› (by apart_arith))
    | (mem_form push; refine Equiv.optRegion_push _ ?_)
    | region_through)
  assumption))

end Equiv

macro_rules | `(tactic| struct_close) => `(tactic| ring_shrink)
macro_rules | `(tactic| struct_close) => `(tactic| ring_new_call)
macro_rules | `(tactic| struct_close) => `(tactic| optregion_call_frame)
macro_rules | `(tactic| struct_close) => `(tactic| region_call_frame)
macro_rules | `(tactic| struct_close) => `(tactic| rebuffered_frame)
macro_rules | `(tactic| struct_close) => `(tactic| rebuffered_replace)
macro_rules | `(tactic| struct_close) => `(tactic| ring_new)

/-! ## A closer on small goals -/

section
open Achates Equiv

/- `ring_shrink`: the ring of a hypothesis with more bytes defined, under
a write to another block, and with its mask written as the port's field
(`u.bv.toNat`) where the hypothesis has `u.val`. -/
example (m : Mem) (w : Nat) (s : List Aeneas.Std.U8) (n k : Nat) (h : RingAt m w s n k)
    (x : Array MByte) : RingAt (wr m (w + 1) 0 x) w s 0 k := by
  ring_shrink

example (m : Mem) (w : Nat) (s : List Aeneas.Std.U8) (n : Nat) (u : Aeneas.Std.U32)
    (h : RingAt m w s n u.val) (x : Array MByte) : RingAt (wr m (w + 1) 0 x) w s 0 u.bv.toNat := by
  ring_shrink

end
