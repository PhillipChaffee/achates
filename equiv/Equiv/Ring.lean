import Equiv.Struct
import Equiv.StructFrame
/-!
# A ring buffer member

`struct stream`'s `buffer` against the port's `Vec<u8>`. mpv allocates
the ring with `ta_alloc_size` (`stream_resize_buffer`), whose bytes are
undefined until written, and fills it from its start: `ring_copy` copies
the kept bytes to its front, and each read of the backend appends at
`buf_end & buffer_mask`. The port allocates a zero-filled vector of the
same length (`vec![0; new]`) and does the same to it. So the two hold
the same bytes before `buf_end`, and past it the C side's may be
undefined (`docs/research/struct-check/ring_frame_check.c` shows mpv
leaving them so). The relation (`RingField`, `RingAt`) gives the bytes
before `buf_end` only, and that the ring is as long as the vector, one
byte more than `buffer_mask`. Every byte mpv reads from the ring is before
`buf_end`: it reads at `i & buffer_mask` for an `i < buf_end`, and
`i & buffer_mask ≤ i`.

The ring is a talloc allocation of its own, with nothing under it
(`TaLeaf`): `ta_free` of it, when the ring is replaced, frees it alone and
runs no destructor. mpv allocates nothing under `s->buffer`.

The struct tier's closer (`ring_frame`, a `struct_close`) carries the
ring to the memory at the end through what the function did: writes
apart from it, blocks pushed (a local, or a talloc allocation under
another block) and ended, and the calls whose contract says the memory is
`Unchanged`, or `UnchangedIn` regions apart from the ring. A write to the
struct's own bytes is apart from the ring as the struct's `Own_<tag>`
fact says (`own_facts`, `apart_within`), as `own_close` takes it for the
other members.
-/

namespace Equiv
open Achates

/-- `ta_free` of the block `b` frees `b` alone and runs no destructor:
`b` is a talloc allocation without one, and the parent of every live talloc allocation is a block
of the memory other than `b`. The model's talloc only ever names a block
of the memory as a parent (`Talloc.ta_set_parent`). -/
def TaLeaf (m : Mem) (b : Nat) : Prop :=
  (blockOf m b).kind = .talloc ∧ (blockOf m b).dtor = none ∧
  ∀ i (h : i < m.blocks.size), m.blocks[i].live = true → m.blocks[i].kind = .talloc →
    ∀ q, m.blocks[i].parent = some q → q < m.blocks.size ∧ q ≠ b

/-- The longest ring mpv makes: 512 MiB (`STREAM_MAX_BUFFER_SIZE`).
`stream_resize_buffer` caps the length it is asked for at this before it
rounds it up to a power of 2, and 512 MiB is one. -/
def ringMax : Nat := 2 ^ 29

/-- The block `b` is a ring buffer of the bytes of `s` filled up to byte
`n`: its first `min n s.length` bytes are those of `s` (`Region` of
`s.take n`, which also says the block is live), it is as long as `s`,
which is one byte more than `mask`, a power of 2 and at most `ringMax`
(as `stream_resize_buffer` makes every ring), and `ta_free` frees it
alone (`TaLeaf`). -/
def RingAt (m : Mem) (b : Nat) (s : List Aeneas.Std.U8) (n mask : Nat) : Prop :=
  Region m (.obj b 0) (s.take n) ∧ (blockOf m b).data.size = s.length ∧
    s.length = mask + 1 ∧ (s.length.isPowerOfTwo ∧ s.length ≤ ringMax) ∧ TaLeaf m b

/-- The `unsigned char *` member at byte `o` of the struct at `p` points
to the start of a ring buffer of the bytes of `s` filled up to byte `n`,
with the mask `mask` (`RingAt`). -/
def RingField (m : Mem) (p : Ptr) (o : Int) (s : List Aeneas.Std.U8) (n mask : Nat) : Prop :=
  ∃ b, FieldIs m p o Ptr (.obj b 0) ∧ RingAt m b s n mask

/-- The `n` bytes the pointer member at byte `o` of the struct at `p`
points to share no byte with the `k` bytes of the ring the member at byte
`ro` points to: mpv allocates each member on its own, so `ta_free` of the
ring ends no other member's bytes. -/
def RingApart (m : Mem) (p : Ptr) (o : Int) (n : Nat) (ro : Int) (k : Nat) : Prop :=
  ∀ r q, FieldIs m p o Ptr r → FieldIs m p ro Ptr q → ApartAt r n q k

/-- The most bytes a theorem lets a caller ask a ring for: 16 MiB.
`stream_resize_buffer` takes the larger of the length it is given and
`requested_buffer_size`, at most 512 MiB, rounded up to a power of 2.
With both at most 16 MiB, a ring it makes is at most 16 MiB, below
64 MiB, the least allocation the C model refuses (`Mem.allocLimit`).
`stream_read_more` gives it the larger of the ring's own length and at
most 24 MiB: a ring it makes is then at most 32 MiB, and it keeps a ring
of 64 MiB up to 512 MiB, a power of 2 at most `ringMax` (`RingAt`). -/
def ringBound : Int := 2 ^ 24

/-- A length a struct asks its ring for (`requested_buffer_size`): at
least 0 and at most `ringBound`. -/
def RingAsk (n : Int) : Prop := 0 ≤ n ∧ n ≤ ringBound

theorem ringAsk_aux (b : BitVec 32) :
    (0 ≤ b.toInt ∧ b.toInt ≤ 2 ^ 24) ↔ b.toNat ≤ 2 ^ 24 ∧ b.toNat ≤ 2 ^ 24 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := b.isLt
  split <;> omega

/-- The ask of a C `int` member, as `bv_close` reads it: the member's bits
as a natural number of at most `ringBound`. A condition on the member
names that number, and `omega` does not know that the bits of the port's
`I32` (a `BitVec` of `IScalarTy.I32.numBits` bits) are below `2 ^ 32`, so
the integer that `RingAsk` bounds tells it nothing it can use. The number
is stated at both widths a goal writes it with, the literal 32 (as the
rounding equations of `Equiv.Round` give it) and `IScalarTy.I32.numBits`
(as the port's code does), since `omega` takes the two for two unknowns. -/
@[bitvec_to_nat] theorem ringAsk_val (v : Aeneas.Std.I32) :
    RingAsk (Aeneas.Std.IScalar.val v) ↔
      @BitVec.toNat 32 (Aeneas.Std.IScalar.bv v) ≤ 2 ^ 24 ∧
        @BitVec.toNat Aeneas.Std.IScalarTy.I32.numBits (Aeneas.Std.IScalar.bv v) ≤ 2 ^ 24 :=
  ringAsk_aux v.bv

/-- `ringBound` as a number, for `bv_close`. -/
@[bitvec_to_nat] theorem ringBound_eq : ringBound = 2 ^ 24 := rfl

/-- In `m`, the block `i` is the start of a ring one of the pointer
members `ds` (a struct and a byte of it) points to. -/
def RingBlock (m : Mem) (ds : List (Ptr × Int)) (i : Nat) : Prop :=
  ∃ d ∈ ds, FieldIs m d.1 d.2 Ptr (.obj i 0)

/-- `m'` is `m` after a function that wrote the bytes `rs` and may have
replaced the rings the members `ds` point to: every block of `m` but
those rings is in `m'`, the same but for its bytes in `rs`; and every
block after them that is live is a talloc allocation without a
destructor, as `ta_alloc_size` makes a new ring. Of the old rings it says
nothing: a function frees them, or writes them anywhere. -/
def Rebuffered (m m' : Mem) (ds : List (Ptr × Int)) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ¬ RingBlock m ds i → ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].dtor = none)

/-- A function that leaves the memory `UnchangedIn` regions replaces no
ring. -/
theorem rebuffered_of_unchangedIn {m m' : Mem} {rs : List (Ptr × Nat)} (ds : List (Ptr × Int))
    (h : UnchangedIn m m' rs) : Rebuffered m m' ds rs :=
  ⟨h.1, fun i hi _ => h.2.1 i hi, fun i hi hn hl => by rw [h.2.2 i hi hn] at hl; cases hl⟩

/-! ## `TaLeaf` through what a function does -/

theorem blockOf_wr_meta (m : Mem) (b : Nat) (o : Int) (bs : Array MByte) (b' : Nat) :
    (blockOf (wr m b o bs) b').kind = (blockOf m b').kind ∧
      (blockOf (wr m b o bs) b').dtor = (blockOf m b').dtor := by
  unfold blockOf
  rw [wr_getElem?]
  split
  · cases m.blocks[b']? <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- A write keeps every block's metadata. -/
theorem wr_meta (M : Mem) (b' : Nat) (o : Int) (bs : Array MByte) (i : Nat)
    (hi : i < M.blocks.size) (hi' : i < (wr M b' o bs).blocks.size) :
    (wr M b' o bs).blocks[i].live = M.blocks[i].live ∧
      (wr M b' o bs).blocks[i].kind = M.blocks[i].kind ∧
      (wr M b' o bs).blocks[i].parent = M.blocks[i].parent := by
  have h := wr_getElem? M b' o bs i
  rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi] at h
  by_cases hc : 0 ≤ o ∧ b' = i
  · rw [ite_eq_left hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [h]; exact ⟨rfl, rfl, rfl⟩
  · rw [ite_eq_right hc] at h
    rw [Option.some.inj h]; exact ⟨rfl, rfl, rfl⟩

theorem taLeaf_wr {M : Mem} {b b' : Nat} {o : Int} {bs : Array MByte} (h : TaLeaf M b) :
    TaLeaf (wr M b' o bs) b := by
  obtain ⟨hkd, hd, hc⟩ := h
  refine ⟨by rw [(blockOf_wr_meta ..).1]; exact hkd, by rw [(blockOf_wr_meta ..).2]; exact hd,
    fun i hi hl hk q hq => ?_⟩
  have hi' : i < M.blocks.size := by simpa using hi
  obtain ⟨h1, h2, h3⟩ := wr_meta M b' o bs i hi' hi
  rw [h1] at hl; rw [h2] at hk; rw [h3] at hq
  simp only [wr_size]
  exact hc i hi' hl hk q hq

theorem taLeaf_push {M : Mem} {b : Nat} (x : Block) (h : TaLeaf M b) (hb : b < M.blocks.size)
    (hx : x.live = true → x.kind = .talloc → ∀ q, x.parent = some q → q < M.blocks.size ∧ q ≠ b) :
    TaLeaf { M with blocks := M.blocks.push x } b := by
  obtain ⟨hkd, hd, hc⟩ := h
  refine ⟨by rw [blockOf_push M x hb]; exact hkd, by rw [blockOf_push M x hb]; exact hd,
    fun i hi hl hk q hq => ?_⟩
  simp only [Array.size_push] at hi ⊢
  by_cases hlt : i < M.blocks.size
  · simp only [Array.getElem_push, hlt, dite_true] at hl hk hq
    have := hc i hlt hl hk q hq; omega
  · simp only [Array.getElem_push, hlt, dite_false] at hl hk hq
    have := hx hl hk q hq; omega

theorem taLeaf_kill {M : Mem} {b k : Nat} (h : TaLeaf M b) (hk : k ≠ b) :
    TaLeaf { M with blocks := M.blocks.modify k kill } b := by
  obtain ⟨hkd', hd, hc⟩ := h
  refine ⟨by rw [blockOf_kill M hk]; exact hkd', by rw [blockOf_kill M hk]; exact hd,
    fun i hi hl hkd q hq => ?_⟩
  simp only [Array.size_modify] at hi ⊢
  by_cases hki : k = i
  · simp only [Array.getElem_modify, hki, ite_true, kill] at hl
    cases hl
  · simp only [Array.getElem_modify, hki, ite_false] at hl hkd hq
    exact hc i hi hl hkd q hq

/-- The metadata of a block a frame keeps: all but its bytes. -/
theorem block_meta {blk blk' : Block} {d : Array MByte} (he : { blk' with data := d } = blk) :
    blk'.live = blk.live ∧ blk'.kind = blk.kind ∧ blk'.parent = blk.parent ∧
      blk'.dtor = blk.dtor := by
  subst he; exact ⟨rfl, rfl, rfl, rfl⟩

theorem taLeaf_unchangedIn {M M' : Mem} {rs : List (Ptr × Nat)} {b : Nat}
    (hu : UnchangedIn M M' rs) (hb : b < M.blocks.size) (h : TaLeaf M b) : TaLeaf M' b := by
  obtain ⟨hs, hk, hn⟩ := hu
  obtain ⟨hkb, hd, hc⟩ := h
  refine ⟨?_, ?_, fun i hi hl hkd q hq => ?_⟩
  · obtain ⟨blk', hb', he, -⟩ := hk b hb
    rw [blockOf_eq hb', (block_meta he).2.1, ← hkb, blockOf_eq (Array.getElem?_eq_getElem hb)]
  · obtain ⟨blk', hb', he, -⟩ := hk b hb
    rw [blockOf_eq hb', (block_meta he).2.2.2, ← hd, blockOf_eq (Array.getElem?_eq_getElem hb)]
  · by_cases hlt : i < M.blocks.size
    · obtain ⟨blk', hb', he, -⟩ := hk i hlt
      have hm := block_meta he
      have h1 : M'.blocks[i] = blk' := by
        rw [Array.getElem?_eq_getElem hi] at hb'; exact Option.some.inj hb'
      rw [h1] at hl hkd hq
      have := hc i hlt (hm.1 ▸ hl) (hm.2.1 ▸ hkd) q (hm.2.2.1 ▸ hq)
      omega
    · have := hn i hi (by omega)
      rw [this] at hl; cases hl

theorem unchangedIn_of_unchanged' {m m' : Mem} (h : Unchanged m m') (rs : List (Ptr × Nat)) :
    UnchangedIn m m' rs := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, fun i hi => ⟨m.blocks[i], h2 i hi, rfl, rfl, fun _ _ => rfl⟩, h3⟩

/-! ## `RingAt` through what a function does -/

theorem ringAt_lt {m : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat} (h : RingAt m b s n k) :
    b < m.blocks.size := by
  obtain ⟨b', off, blk, he, hb, -⟩ := h.1
  simp only [Ptr.obj.injEq] at he
  obtain ⟨rfl, -⟩ := he
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem ringAt_wr {M : Mem} {b wb : Nat} {o : Int} {bs : Array MByte} {s : List Aeneas.Std.U8}
    {n k : Nat} (h : RingAt M b s n k) (ha : ApartAt (.obj b 0) s.length (.obj wb o) bs.size) :
    RingAt (wr M wb o bs) b s n k := by
  obtain ⟨hr, hs, hl, hp, ht⟩ := h
  refine ⟨region_wr_apart hr (apartAt_mono_left ha (by simp)), ?_, hl, hp, taLeaf_wr ht⟩
  rw [blockOf_wr_size]; exact hs

theorem ringAt_push {M : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat} (x : Block)
    (h : RingAt M b s n k)
    (hx : x.live = true → x.kind = .talloc → ∀ q, x.parent = some q → q < M.blocks.size ∧ q ≠ b) :
    RingAt { M with blocks := M.blocks.push x } b s n k := by
  have hb := ringAt_lt h
  obtain ⟨hr, hs, hl, hp, ht⟩ := h
  exact ⟨region_push x hr, by rw [blockOf_push M x hb]; exact hs, hl, hp, taLeaf_push x ht hb hx⟩

theorem ringAt_kill {M : Mem} {b k' : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (h : RingAt M b s n k) (hk : k' ≠ b) :
    RingAt { M with blocks := M.blocks.modify k' kill } b s n k := by
  obtain ⟨hr, hs, hl, hp, ht⟩ := h
  exact ⟨region_kill hr hk, by rw [blockOf_kill M hk]; exact hs, hl, hp, taLeaf_kill ht hk⟩

theorem ringAt_unchangedIn {M M' : Mem} {rs : List (Ptr × Nat)} {b : Nat}
    {s : List Aeneas.Std.U8} {n k : Nat} (hu : UnchangedIn M M' rs)
    (ha : ∀ r ∈ rs, ApartAt (.obj b 0) s.length r.1 r.2) (h : RingAt M b s n k) :
    RingAt M' b s n k := by
  have hb := ringAt_lt h
  obtain ⟨hr, hs, hl, hp, ht⟩ := h
  refine ⟨?_, ?_, hl, hp, taLeaf_unchangedIn hu hb ht⟩
  · obtain ⟨b', off, blk, he, hbk, hlv, h0, hsz, hd⟩ := hr
    cases he
    obtain ⟨blk', hb', he', hs', hdd⟩ := hu.2.1 b hb
    have hmb : M.blocks[b] = blk := by
      rw [Array.getElem?_eq_getElem hb] at hbk; exact Option.some.inj hbk
    rw [hmb] at he' hs' hdd
    refine ⟨b, 0, blk', rfl, hb', (block_meta he').1.trans hlv, h0, by omega, fun i hi => ?_⟩
    have hlen : (s.take n).length ≤ s.length := by simp
    rw [hdd _ (fun r hr' => by
      have := ha r hr'
      cases r with
      | mk q kq => cases q <;> simp only [ApartAt] at this ⊢; omega)]
    exact hd i hi
  · obtain ⟨blk', hb', he', hs', -⟩ := hu.2.1 b hb
    rw [blockOf_eq hb', hs', ← hs, blockOf_eq (Array.getElem?_eq_getElem hb)]

theorem ringAt_unchanged {M M' : Mem} {b : Nat} {s : List Aeneas.Std.U8} {n k : Nat}
    (hu : Unchanged M M') (h : RingAt M b s n k) : RingAt M' b s n k :=
  ringAt_unchangedIn (unchangedIn_of_unchanged' hu []) (fun _ hr => absurd hr List.not_mem_nil) h

/-! ## The closer -/

section
open Lean Elab Tactic Meta

/-- The memory of a goal `RingAt M ..`. -/
def ringMem? (t : Expr) : Option Expr :=
  if t.isAppOfArity ``Equiv.RingAt 5 then some (t.getArg! 0) else none

/-- Where the goal's memory is the one after a call whose contract the
context holds (`Unchanged M M'`, or `UnchangedIn M M' rs` of regions
apart from the ring), the goal of the memory before the call. -/
elab "ring_through" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some M' := ringMem? t.consumeMData | throwError "ring_through: not a ring"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    -- A frame for every list of regions (`∀ rs, UnchangedIn M M' rs`) at
    -- the empty one.
    let (ty, pf) ← forallTelescope ty fun xs b => do
      let lt ← if xs.size == 1 then inferType xs[0]! else pure b
      if xs.size == 1 && b.isAppOfArity ``Equiv.UnchangedIn 3 && lt.isAppOfArity ``List 1 then
        let nil ← mkAppOptM ``List.nil #[lt.appArg!]
        return (b.replaceFVar xs[0]! nil, mkApp d.toExpr nil)
      return (ty, d.toExpr)
    unless ty.isAppOfArity ``Equiv.Unchanged 2 || ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
    unless ← withReducible (isDefEq (ty.getArg! 1) M') do continue
    if ty.isAppOfArity ``Equiv.Unchanged 2 then
      let hs ← Term.exprToSyntax pf
      evalTactic (← `(tactic| refine Equiv.ringAt_unchanged $hs ?_))
      return
    if ty.isAppOfArity ``Equiv.UnchangedIn 3 then
      let s ← saveState
      try
        let hs ← Term.exprToSyntax pf
        evalTactic (← `(tactic| refine Equiv.ringAt_unchangedIn $hs ?_ ?_))
        evalTactic (← `(tactic| on_goal 1 => (
          simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
            and_true, forall_const]
          repeat' constructor
          all_goals first | assumption | apart_arith)))
        return
      catch _ => s.restore
  throwError "ring_through: no call's frame ends at the goal's memory"

/-- For each ring of the hypotheses (`RingAt M b ..`), that its block is
one of `M`'s (`ringAt_lt`): what the arithmetic of the steps below needs
to keep it apart from a block the function pushed. Fails when there is
none. -/
elab "ring_lts" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut found := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.RingAt 5 do continue
    let pf ← mkAppM ``Equiv.ringAt_lt #[d.toExpr]
    let (_, g') ← (← g.assert `hring_lt (← inferType pf) pf).intro1P
    g := g'
    found := true
  unless found do throwError "ring_lts: no ring"
  replaceMainGoal [g]

end

/-- What a function did to the memory, apart from a ring: the
block it pushed is a local, or a talloc allocation under a block of the
memory other than the ring. -/
macro "ring_push_ok" : tactic => `(tactic| (
  intro hl hk q hq
  first
    | (simp at hk; done)
    | (simp only [Option.some.injEq] at hq
       subst hq
       constructor
       all_goals first
         | assumption
         | (simp only [wr_size, Array.size_push, Array.size_modify] at *; omega)
         | (intro he; subst he; simp_all [ApartAt])
         | omega_near
         | omega)))

/-- `RingAt` of the memory at the end, from `RingAt` of a memory before:
through the writes apart from the ring, the blocks pushed and ended, and
the calls that keep it (`ring_through`). A write the arithmetic does not
keep apart from the ring is one to the struct's own bytes, apart from it
as the `Own_<tag>` fact says, unfolded only then (`own_facts`). -/
macro "ring_frame" : tactic => `(tactic| (
  goal_is [Equiv.RingAt]
  ring_lts
  first
    | (repeat (first
        | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
        | (mem_form wr; refine Equiv.ringAt_wr ?_ (by apart_arith))
        | (mem_form push; refine Equiv.ringAt_push _ ?_ (by ring_push_ok))
        | ring_through)
       assumption)
    | (own_facts
       repeat (first
        | (mem_form kill; refine Equiv.ringAt_kill ?_ (by wr_arith))
        | (mem_form wr; refine Equiv.ringAt_wr ?_ ?_; rotate_left; apart_within)
        | (mem_form push; refine Equiv.ringAt_push _ ?_ (by ring_push_ok))
        | ring_through)
       assumption)))

end Equiv

macro_rules | `(tactic| struct_close) => `(tactic| ring_frame)
