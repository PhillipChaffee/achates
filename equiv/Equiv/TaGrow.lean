import Equiv.TaBuf
import Equiv.AllocLoop
/-!
The steps and closers of a talloc buffer that grows (`Equiv/TaBuf.lean`).
They extend the allocation tier's (`Equiv/Alloc.lean`) in the files that
import this module alone: its steps are tried before tier 2's, and its
leaf before `Grown`'s.

* `tabuf_open`, the first step, once: each `TaBstr` hypothesis taken
  apart (`TaBstr.elim`) into the block of the `struct bstr`, its two
  members as the bytes they decode from, and its buffer, NULL with no
  bytes or a live talloc allocation (`tabstr_intro`); the facts of each
  region's block (`region_block_facts`); one name for a block that two
  hypotheses name (`block_dedupe`).
* `sym_step_tabuf`: `talloc_get_size`, `talloc_realloc_size` of NULL or
  of an allocation, `ta_dbg_set_loc`, `memmove`, the loads and stores of
  the `struct bstr`, C's and the port's unsigned division, the port's
  addition of two `usize`s, its `extend_from_slice` and its `assert`.
* `tabuf_leaf`: both sides returned. `TaGrown` in one pass over the final
  memory (`tabuf_grown`, `TaFr`), and the `struct bstr` of the final
  memory holds the port's vector (`tabuf_bstr`), in a buffer that fits
  its length (`TaFits`) and is the one before or a block the call made
  (`TaFresh`): what a next call on the same `struct bstr` assumes.

Each discharger here ends in `first | done | omega`, never in
`all_goals omega` or `<;> omega`. A simplifier's discharger runs with
error recovery on, and there those two log omega's failure, close the
goal with `sorry` and report success: the rewrite goes ahead on a
condition nobody proved, and the proof fails later, far from the cause.
-/
open Achates

namespace Equiv

/-! ## `TaBstr` taken apart -/

/-- A load that succeeded: the bytes it read decode to its value. -/
theorem decode_of_load {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o : Int} {x : α}
    (ha : AccessOk m b o (CVal.size α) (CVal.align α) false)
    (h : (Mem.load α (.obj b o)).run m = .ok (x, m')) :
    CVal.decode (α := α) ((blockOf m b).data.extract o.toNat (o.toNat + CVal.size α)) = .ok x := by
  rw [s_load ha] at h
  split at h
  · next v hv => cases h; exact hv
  · cases h

/-- `TaBstr` taken apart: the block and offset of the `struct bstr`, what a
load and a store there need, its two members as the bytes they decode
from, and its buffer. -/
theorem TaBstr.elim {m : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaBstr m p q v) :
    ∃ b o blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ b < m.blocks.size ∧
      blk.live = true ∧ 0 ≤ o ∧ o + 16 ≤ blk.data.size ∧ blk.readonly = false ∧
      o.toNat % 8 = 0 ∧ blk.align % 8 = 0 ∧
      CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = .ok q ∧
      CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
        .ok (UInt.ofNat 64 v.length) ∧
      TaBuf m q v ∧ OtherBlock p q := by
  obtain ⟨hslot, hf0, hf8, hbuf, hob⟩ := h
  obtain ⟨b, o, blk, rfl, hb, hlt, hl, h0, hn, hro, hal, hbal⟩ := hslot.elim
  refine ⟨b, o, blk, rfl, hb, hlt, hl, h0, hn, hro, hal, hbal, ?_, ?_, hbuf, hob⟩
  · obtain ⟨q', hq', hld⟩ := hf0
    obtain ⟨rfl, -⟩ := add_zero_run hq'
    have ha : AccessOk m b o (CVal.size Ptr) (CVal.align Ptr) false := by
      unfold AccessOk; rw [hb]
      exact ⟨hl, h0, by rw [size_ptr]; omega, (fun h => by cases h),
        .inr ⟨by rw [align_ptr]; exact hal, by rw [align_ptr]; exact hbal⟩⟩
    have := decode_of_load ha hld
    rwa [blockOf_eq hb, size_ptr] at this
  · obtain ⟨q', hq', hld⟩ := hf8
    rw [run_add hb hl (by omega) (by omega)] at hq'
    cases hq'
    have ha : AccessOk m b (o + 8 * ((1 : Nat) : Int)) (CVal.size U64) (CVal.align U64) false := by
      unfold AccessOk; rw [hb]
      exact ⟨hl, by omega, by rw [size_uint]; omega, (fun h => by cases h),
        .inr ⟨by rw [align_uint]; omega, by rw [align_uint]; omega⟩⟩
    have := decode_of_load ha hld
    rw [blockOf_eq hb, size_uint] at this
    simpa only [Nat.cast_one, Int.mul_one, Nat.reduceDiv] using this

/-- What a region of the caller's memory says of its block. -/
theorem Region.facts {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) :
    ∃ blk, m.blocks[b]? = some blk ∧ b < m.blocks.size ∧ blk.live = true ∧ 0 ≤ o ∧
      o + bs.length ≤ blk.data.size ∧
      blk.data.extract o.toNat (o.toNat + bs.length) = (bs.map byte).toArray := by
  have hx := bytesAt_all h
  obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := h
  cases he
  refine ⟨blk, hb, (Array.getElem?_eq_some_iff.mp hb).1, hl, h0, hsz, ?_⟩
  simpa only [bytesAt, blockOf_eq hb] using hx

/-- C's unsigned division by a number that is not 0. -/
theorem s_udiv {w : Nat} (a b : UInt w) (m : Mem) (h : b.bv.toNat ≠ 0) :
    (liftM (UInt.div a b) : M (UInt w)).run m =
      .ok (UInt.ofNat w (a.bv.toNat / b.bv.toNat), m) := by
  rw [s_lift]; unfold UInt.div; rw [if_neg (show ¬b.toNat = 0 from h)]; rfl

/-- The port's unsigned division by a number that is not 0. -/
theorem r_udiv {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty) (h : y.bv.toNat ≠ 0) :
    x / y = Aeneas.Std.Result.ok ⟨x.bv / y.bv⟩ := by
  have hy : (y.bv != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h'; apply h; rw [h']; rfl
  show Aeneas.Std.UScalar.div x y = _
  unfold Aeneas.Std.UScalar.div
  rw [if_pos hy]; rfl

/-- `usize::MAX` as a number. -/
theorem usize_max_toNat : Aeneas.Std.core.num.Usize.MAX.bv.toNat = Aeneas.Std.Usize.max :=
  Aeneas.Std.UScalar.ofNatCore_val_eq _

/-- `usize` has 32 bits or more. -/
theorem usize_max_ge : 4294967295 ≤ Aeneas.Std.Usize.max := by
  have h3 : Aeneas.Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by
    rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def]; rfl
  rcases System.Platform.numBits_eq with h | h <;> rw [h3, h] <;> decide

/-- The port's `extend_from_slice` of bytes: the vector, then the bytes. -/
theorem extend_from_slice_u8 (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (h : v.val.length + s.val.length ≤ 4294967295) :
    Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8 v s =
      .ok (Aeneas.Std.alloc.vec.Vec.from (v.val ++ s.val)
        (by have := usize_max_ge; simp only [List.length_append]; omega)) := by
  have := usize_max_ge
  unfold Aeneas.Std.alloc.vec.Vec.extend_from_slice
  rw [dif_pos (by simp only [Aeneas.Std.alloc.vec.Vec.length, Aeneas.Std.Slice.length]; omega)]
  simp only [list_clone_u8, result_bind_ok]

/-- The number of `usize` values, one more than `usize::MAX`. -/
theorem usize_pow : 2 ^ System.Platform.numBits = Aeneas.Std.Usize.max + 1 := by
  rw [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits_def]
  show 2 ^ System.Platform.numBits = 2 ^ System.Platform.numBits - 1 + 1
  have := Nat.one_le_two_pow (n := System.Platform.numBits)
  omega

/-- `usize_pow` with the width as the port's scalars name it. -/
theorem usize_pow' : 2 ^ Aeneas.Std.UScalarTy.Usize.numBits = Aeneas.Std.Usize.max + 1 := usize_pow

/-- The port's addition of two `usize`s that cannot overflow. -/
theorem r_usize_add (x y : Aeneas.Std.Usize) (h : x.bv.toNat + y.bv.toNat ≤ 4294967295) :
    x + y = Aeneas.Std.Result.ok (Aeneas.Std.UScalar.ofNatCore (x.bv.toNat + y.bv.toNat)
      (by have := usize_max_ge; have := usize_pow; have := usize_pow'; omega)) := by
  rw [r_uadd]
  have := usize_max_ge
  have := usize_pow
  have := usize_pow'
  have hlt : x.bv.toNat + y.bv.toNat < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by omega
  have hn : ¬x.bv.uaddOverflow y.bv = true := by
    simp only [BitVec.uaddOverflow, decide_eq_true_eq]; omega
  rw [if_neg hn]
  congr 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt hlt

/-- A `usize` made of a number that fits, as that number. -/
theorem ofNatCore_toNat {ty : Aeneas.Std.UScalarTy} (n : Nat) (h : n < 2 ^ ty.numBits) :
    (Aeneas.Std.UScalar.ofNatCore n h).bv.toNat = n := rfl

/-- A C unsigned value as an integer. -/
theorem c_utoInt' {w : Nat} (a : UInt w) : UInt.toInt a = ((a.bv.toNat : Nat) : Int) := rfl

attribute [equiv_nat] c_utoInt' Nat.reduceAdd Nat.reduceSub c_ulit c_uadd c_usub BitVec.toNat_add BitVec.toNat_sub Nat.reduceDiv
  BitVec.toNat_udiv usize_max_toNat List.length_nil ofNatCore_toNat

end Equiv

open Lean Elab Tactic Meta in
/-- Adds the proof `e` to the hypotheses, as `have := e` does, but without
the annotation `have` leaves on the goal, which the tier's steps do not
look through. -/
elab "tabuf_fact " n:ident " := " t:term : tactic => withMainContext do
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    pure e
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  liftMetaTactic fun g => do
    let g ← g.assert n.getId ty e
    let (_, g) ← g.intro1P
    return [g]

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Takes each `TaBstr` hypothesis apart: the block, offset and bytes of
the `struct bstr`, its two members as reads of them, and the buffer, NULL
with no bytes or a live talloc allocation whose first bytes are the
vector's (two cases); then the facts of every region of the caller's
memory, and that the blocks the hypotheses keep apart are different. -/
elab "tabstr_intro" : tactic => withMainContext do
  let mut found := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.TaBstr 4 && (ty.getArg! 1).isFVar then
      found := true
      let h := mkIdent d.userName
      evalTactic (← `(tactic| (
        obtain ⟨_, _, _, h_eq, _, h_lt, _, _, _, _, _, _, _, _, h_buf, h_other⟩ := Equiv.TaBstr.elim $h
        subst h_eq
        obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts h_lt
        rcases h_buf with ⟨rfl, h_vnil⟩ | ⟨⟨_, _, rfl, h_qget, _, _, _⟩, _⟩
        all_goals try (tabuf_fact h_vlen := congrArg List.length h_vnil)
        all_goals try (tabuf_fact h_ne := h_other _ _ _ _ rfl rfl)
        all_goals try (tabuf_fact h_ne' := Ne.symm h_ne)
        all_goals try (tabuf_fact h_qlt := (Array.getElem?_eq_some_iff.mp h_qget).1
                       obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts h_qlt)
        all_goals try (tabuf_fact h_qfits := Equiv.taFits_obj ‹Equiv.TaFits _ _ _› h_qget)
        all_goals clear h_other)))
      break
  unless found do throwError "tabstr_intro: no TaBstr"
  evalTactic (← `(tactic| all_goals tabuf_fact h_usize := Equiv.usize_max_ge))
  evalTactic (← `(tactic| all_goals try simp only [Equiv.allocBound, Equiv.TaRoom, Nat.reducePow] at *))
  evalTactic (← `(tactic| all_goals try simp only [Equiv.TaApart, Equiv.TaApartPtr] at *))
  evalTactic (← `(tactic| all_goals try casesm* _ ∧ _))
  evalTactic (← `(tactic| all_goals try other_facts))

open Lean Elab Tactic Meta in
/-- Two hypotheses that give the same block of the caller's memory two
names (`m.blocks[b]? = some x` and `m.blocks[b]? = some y`, from a region
and from the `struct bstr`'s buffer): one name, substituted. Fails when
there are none. -/
elab "block_dedupe" : tactic => withMainContext do
  let mut seen : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOfArity ``Option.some 2 && (rhs.getArg! 1).isFVar do continue
    unless lhs.isAppOf ``GetElem?.getElem? do continue
    match seen.find? (fun (l, _) => l == lhs) with
    | some (_, h0) =>
      let a ← Term.exprToSyntax h0
      let b ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| (have h_dd := Option.some.inj (($a).symm.trans $b); subst h_dd)))
      return
    | none => seen := seen.push (lhs, d.toExpr)
  throwError "block_dedupe: no block with two names"

open Lean Elab Tactic Meta in
/-- The facts of the block of each region of the caller's memory whose
pointer is an object (`Equiv.Region.facts`), and that the block is none
of the ones the call pushes. -/
elab "region_block_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 0).isFVar &&
        (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
      let hs ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| (
        obtain ⟨_, _, h_rlt, _, _, _, h_rx⟩ := Equiv.Region.facts $hs
        try simp only [Int.toNat_zero, Nat.zero_add] at h_rx
        obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts h_rlt)))

/-- A side condition of a talloc buffer's step: sizes as numbers. -/
macro "tabuf_omega" : tactic => `(tactic| (
  (try simp only [equiv_nat, Equiv.allocBound, Achates.Mem.allocLimit, Aeneas.Std.Slice.length,
    Int.toNat_natCast] at *)
  (try simp (disch := omega) only [Equiv.uofNat_toNat_lt])
  first | done | omega))

/-- A side condition of a step on the current memory: its blocks through
the pushes and stores that made it, then the numbers. -/
macro "tabuf_side" : tactic => `(tactic| (
  (try simp only [equiv_mem, Equiv.Loop.size_write, false_implies, and_true, true_and, false_or, *])
  first | done | tabuf_omega))

/-- One step of a talloc buffer's growth: `talloc_get_size`,
`talloc_realloc_size` of NULL or of an allocation, `ta_dbg_set_loc` of an
allocation, `memmove`, and C's unsigned division by a constant. -/
macro "sym_step_tabuf" : tactic => `(tactic| first
  | rw [Equiv.run_ta_get_size_null]
  | (rw [Equiv.s_add]; on_goal 2 => tabuf_side)
  | (rw [Equiv.s_storeBytes]; on_goal 2 => tabuf_side)
  | (rw [Equiv.r_usize_add _ _ ?ha]
     case ha => (have := Equiv.usize_max_ge; tabuf_omega))
  | (rw [Equiv.s_ta_get_size ?ht]
     case ht => simp only [equiv_mem, Equiv.TallocOk, *])
  | rw [Equiv.ta_xrealloc_eq]
  | (rw [Equiv.s_ta_realloc_null (Equiv.tallocParent_frame ?hc ?fc) _ ?h0 ?hs]
     case hc => assumption
     case fc => frame
     case h0 => tabuf_omega
     case hs => tabuf_omega)
  | (rw [Equiv.s_ta_realloc_obj ?ht _ ?h0 ?hs ?hne]
     case ht => simp only [equiv_mem, Equiv.TallocOk, *]
     case h0 => tabuf_side
     case hs => tabuf_side
     case hne => tabuf_side)
  | (rw [Equiv.s_ta_dbg_set_loc ?ht]
     case ht => simp only [equiv_mem, Equiv.TallocOk, *])
  | (rw [Equiv.s_memmove ?h1 ?h2]
     case h1 => tabuf_side
     case h2 => tabuf_side)
  | (rw [Equiv.s_udiv _ _ _ ?hd]
     case hd => (simp only [equiv_nat]; omega))
  | (rw [Equiv.r_udiv _ _ ?hd]
     case hd => (simp only [equiv_nat]; omega))
  | (rw [Equiv.extend_from_slice_u8 _ _ ?he]
     case he => (have := Equiv.usize_max_ge; tabuf_omega))
  | fail_if_no_progress simp only [Aeneas.Std.massert]
  | fail_if_no_progress simp (disch := ((try simp only [Equiv.CStr.size_encode_ptr,
        Equiv.CStr.size_encode_uint, Nat.reduceDiv, Equiv.Loop.size_write]); first | done | omega)) only
      [Equiv.Loop.extract_write_same, Equiv.Loop.extract_write_other, Equiv.Loop.decode_encode_obj,
       Equiv.Loop.decode_encode_uint])

namespace Equiv

/-! ## The `struct bstr` after a growth -/

/-- The first `n` bytes of a block after a store of `X` at `k`, which ends
at `n`: the bytes before it, then `X`. -/
theorem extract_write_after (W X : Array MByte) (k n : Nat) (hn : n = k + X.size) (h : n ≤ W.size) :
    (write W k X).extract 0 n = W.extract 0 k ++ X := by
  subst hn
  apply Array.ext_getElem?
  intro j
  have hm1 : min (k + X.size) (write W k X).size = k + X.size := by
    rw [Loop.size_write]; omega
  have hm2 : min k W.size = k := by omega
  rw [Array.getElem?_extract, hm1, Array.getElem?_append, Array.size_extract, hm2,
    Loop.write_get, Array.getElem?_extract, hm2]
  simp only [Nat.sub_zero, Nat.zero_add]
  split_ifs <;> first | rfl | omega | (rw [Array.getElem?_eq_none (by omega)])

/-- The first bytes of the block `talloc_realloc_size` moved a buffer to
are the buffer's. -/
theorem moved_extract (old : Block) (S k : Nat) (hk : k ≤ old.data.size) (hS : k ≤ S) :
    (moved old S).data.extract 0 k = old.data.extract 0 k := by
  apply Array.ext_getElem?
  intro j
  simp only [moved, Array.getElem?_extract, Loop.size_write, Array.size_replicate, Loop.write_get,
    Array.size_extract, Nat.zero_add, Nat.sub_zero]
  split_ifs <;> first | rfl | omega

/-- `TaBuf` of a live talloc block of the final memory whose first bytes
are those of `w`. -/
theorem taBuf_block {M : Mem} {b : Nat} {w : List Aeneas.Std.U8} (hb : b < M.blocks.size)
    (hl : (blockOf M b).live = true) (hk : (blockOf M b).kind = .talloc)
    (hr : (blockOf M b).readonly = false) (hs : w.length ≤ (blockOf M b).data.size)
    (hx : (blockOf M b).data.extract 0 w.length = (w.map byte).toArray) : TaBuf M (.obj b 0) w := by
  have hg : M.blocks[b]? = some (blockOf M b) := by
    rw [Array.getElem?_eq_getElem hb]; simp [blockOf, Array.getElem?_eq_getElem hb]
  refine .inr ⟨⟨b, blockOf M b, rfl, hg, hl, hk, hr⟩, b, 0, blockOf M b, rfl, hg, hl, le_refl _,
    by simp only [Int.zero_add]; exact_mod_cast hs, fun i hi => ?_⟩
  have := congrArg (·[i]?) hx
  simp only [Array.getElem?_extract, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi] at this
  rw [if_pos (by omega)] at this
  simpa only [Int.toNat_zero, Nat.zero_add, Option.map_some] using this

/-- `TaBstr` of the final memory, from its block facts. -/
theorem taBstr_of {M : Mem} {sb : Nat} {o : Int} {w : List Aeneas.Std.U8} {q : Ptr}
    (hslot : AccessOk M sb o 16 8 true)
    (hd0 : CVal.decode (α := Ptr) ((blockOf M sb).data.extract o.toNat (o.toNat + 8)) = .ok q)
    (hd8 : CVal.decode (α := U64) ((blockOf M sb).data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 w.length))
    (hbuf : TaBuf M q w) (hob : OtherBlock (.obj sb o) q) : TaBstr M (.obj sb o) q w := by
  have hs := hslot
  unfold AccessOk at hs
  split at hs
  · rename_i blk hb
    obtain ⟨hl, h0, hn, hro, hal⟩ := hs
    rcases hal with hal | ⟨hal, hbal⟩
    · simp at hal
    have ha0 : AccessOk M sb o (CVal.size Ptr) (CVal.align Ptr) false := by
      unfold AccessOk; rw [hb]
      exact ⟨hl, h0, by rw [size_ptr]; omega, (fun h => by cases h),
        .inr ⟨by rw [align_ptr]; omega, by rw [align_ptr]; omega⟩⟩
    have ha8 : AccessOk M sb (o + 8 * ((1 : Nat) : Int)) (CVal.size U64) (CVal.align U64) false := by
      unfold AccessOk; rw [hb]
      exact ⟨hl, by omega, by rw [size_uint]; omega, (fun h => by cases h),
        .inr ⟨by rw [align_uint]; omega, by rw [align_uint]; omega⟩⟩
    refine ⟨⟨sb, o, rfl, hslot⟩, ⟨.obj sb o, ?_, ?_⟩, ⟨.obj sb (o + 8 * ((1 : Nat) : Int)), ?_, ?_⟩,
      hbuf, hob⟩
    · rw [run_add hb hl (by omega) (by omega)]; simp
    · rw [s_load ha0, size_ptr, hd0]
    · exact run_add hb hl (by omega) (by omega)
    · rw [s_load ha8, size_uint]
      simp only [Nat.cast_one, Int.mul_one, Nat.reduceDiv]
      rw [hd8]
  · exact hs.elim

/-- `TaBstr` of the final memory, with the `start` member the C side
stored as the buffer, which fits the vector's length and is the buffer
before the call or a block the call made. -/
theorem taBstr_next {M m : Mem} {sb : Nat} {o : Int} {w : List Aeneas.Std.U8} {q0 : Ptr} (q : Ptr)
    (hd0 : CVal.decode (α := Ptr) ((blockOf M sb).data.extract o.toNat (o.toNat + 8)) = .ok q)
    (hslot : AccessOk M sb o 16 8 true)
    (hd8 : CVal.decode (α := U64) ((blockOf M sb).data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 w.length))
    (hbuf : TaBuf M q w) (hob : OtherBlock (.obj sb o) q) (hfits : TaFits M q w.length)
    (hfresh : TaFresh m q0 q) :
    ∃ q', TaBstr M (.obj sb o) q' w ∧ TaFits M q' w.length ∧ TaFresh m q0 q' :=
  ⟨q, taBstr_of hslot hd0 hd8 hbuf hob, hfits, hfresh⟩

/-- The buffer of the caller's memory: NULL, or a talloc allocation where
it is live. -/
theorem taOwned_null (bs : Array Block) :
    ∀ i, parentOf .null = some i → i < bs.size ∧ TaOwned bs i := fun _ h => by cases h

theorem taOwned_obj {bs : Array Block} {b : Nat} {blk : Block} (hb : bs[b]? = some blk)
    (hk : blk.kind = .talloc) : ∀ i, parentOf (.obj b 0) = some i → i < bs.size ∧ TaOwned bs i := by
  intro i hi
  cases hi
  refine ⟨(Array.getElem?_eq_some_iff.mp hb).1, fun blk' hb' _ => ?_⟩
  rw [hb] at hb'
  cases hb'
  exact hk

/-- Two objects in different blocks. -/
theorem otherBlock_obj {b b' : Nat} {o o' : Int} (h : b ≠ b') : OtherBlock (.obj b o) (.obj b' o') := by
  intro x y x' y' hx hy
  cases hx; cases hy; exact h

/-- Any pointer and NULL. -/
theorem otherBlock_null (p : Ptr) : OtherBlock p .null := by
  intro x y x' y' _ hy
  cases hy

end Equiv

/-- A side condition of a talloc buffer's closer: sizes, offsets and values
as numbers. -/
macro "tabuf_arith" : tactic => `(tactic| (
  (try simp only [Equiv.CStr.size_encode_ptr, Equiv.CStr.size_encode_uint, Nat.reduceDiv,
    Equiv.Loop.size_write, Equiv.moved_size, Array.size_replicate, Array.size_extract, Array.size_append,
    List.size_toArray, List.length_map, List.length_append, List.length_nil] at *)
  tabuf_omega))

/-- The bytes and values a talloc buffer's closer reads from the final
memory. First its blocks, through the pushes, stores and moves that made
it, with no side condition to discharge: a discharger that runs inside a
branch the hypotheses drop would read that branch's condition. Then the
bytes, through the stores, whose side conditions are numbers. -/
macro "tabuf_mem" : tactic => `(tactic| (
  (try simp only [equiv_mem, Equiv.bytesAt, Equiv.regrown_getElem?, Equiv.regrown_size,
    Aeneas.Std.alloc.vec.Vec.from_val, List.length_append, List.map_append, List.nil_append,
    List.length_nil, Int.zero_add, Int.mul_one, Int.toNat_natCast, Equiv.c_uofNat,
    BitVec.toNat_ofNat, Equiv.c_utoInt', Nat.reducePow, Nat.mod_eq_of_lt, *])
  all_goals (try simp (disch := tabuf_arith) only [Equiv.Loop.extract_write_same,
    Equiv.Loop.extract_write_other, Equiv.extract_write_after, Equiv.moved_extract,
    Array.extract_eq_self_of_le, Equiv.Loop.decode_encode_obj, Equiv.Loop.decode_encode_uint,
    List.append_toArray, Array.extract_zero, Array.empty_append, Nat.mod_eq_of_lt, *])))

/-- `TaGrown` in one pass over the final memory, one lemma for each push,
store, move and `kill` (`Equiv.TaFr`). -/
macro "tabuf_grown" : tactic => `(tactic| (
  apply Equiv.taGrown_of_tafr
  case h =>
    try dsimp only
    repeat' (first
      | ((with_reducible apply Equiv.tafr_kill); on_goal 2 => omega)
      | ((with_reducible apply Equiv.tafr_push_ta); on_goal 2 => rfl)
      | (with_reducible apply Equiv.tafr_push)
      | ((with_reducible apply Equiv.tafr_regrown)
         on_goal 2 => rfl
         on_goal 2 => omega)
      | ((with_reducible apply Equiv.tafr_slot)
         on_goal 2 => omega
         on_goal 2 => tabuf_arith
         on_goal 2 => tabuf_arith)
      | ((with_reducible apply Equiv.tafr_buf)
         on_goal 2 => rfl
         on_goal 2 => omega
         on_goal 2 => (intro _; exact ⟨rfl, rfl⟩))
      | ((with_reducible apply Equiv.tafr_modify)
         on_goal 2 => omega
         on_goal 2 => (intro _; exact ⟨rfl, rfl⟩))
      | ((with_reducible apply Equiv.tafr_refl)
         first
           | exact Equiv.taOwned_null _
           | exact Equiv.taOwned_obj (by assumption) (by assumption)))
  case hL => simp))

/-- The `struct bstr` of the final memory holds the port's vector: its
`start` as the C side stored it, its length, and the buffer, which fits
the length and is the one before or a block the call made. -/
macro "tabuf_bstr" : tactic => `(tactic| (
  apply Equiv.taBstr_next
  case hd0 => (tabuf_mem; try rfl)
  case hslot => tabuf_side
  case hd8 => (tabuf_mem
               all_goals ((try simp only [Except.ok.injEq])
                          (try simp only [equiv_nat, Achates.UInt.mk.injEq, List.length_append] at *)
                          omega))
  case hbuf => first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inl ⟨rfl, by assumption⟩
    | (apply Equiv.taBuf_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hob => first
    | exact Equiv.otherBlock_null _
    | (apply Equiv.otherBlock_obj; omega)
  case hfits => first
    | exact Equiv.taFits_null _ _
    | (apply Equiv.taFits_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hfresh => first
    | exact Equiv.taFresh_self _ _
    | exact Equiv.taFresh_null _ _
    | (apply Equiv.taFresh_new; tabuf_side)))

/-- A leaf of a talloc buffer's growth: both sides returned. -/
macro "tabuf_leaf" : tactic => `(tactic| (
  simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  refine ⟨?_, ?_⟩
  · tabuf_grown
  · tabuf_bstr))

/-- The first step of a talloc buffer's growth, once: the `struct bstr`
taken apart, the facts of each region's block, and one name for each
block. Fails when no `TaBstr` hypothesis is left to take apart. -/
macro "tabuf_open" : tactic => `(tactic| (
  tabstr_intro
  all_goals region_block_facts
  all_goals (repeat block_dedupe)))

/-- The allocation tier's steps, with those of a talloc buffer's growth
tried first, in the files that import this module. -/
macro_rules
  | `(tactic| alloc_step) => `(tactic| first | tabuf_open | sym_step_tabuf)

/-- The allocation tier's leaf, with that of a talloc buffer's growth
tried first. -/
macro_rules
  | `(tactic| alloc_leaf) => `(tactic| tabuf_leaf)
