import Equiv.Reject
import Equiv.FrameSteps
import Equiv.Locals
import Equiv.Assert
/-!
# A function that draws until a number is below a bound

`mp_rand_in_range32(s, min, max)` asserts `min < max`, rounds
`max - min` up to a power of 2 for a mask, and draws from the generator at
`s` until the masked number is below `max - min`; it returns `min` plus
that number. The C side draws and tests in one loop, whose number is a
local; the port draws once and calls a loop function of its own.

The template (`src/equiv/sides/in_range.rs`) is the two sides with their
callees, the generator's state and its relation left open: `cInRange` and
`rInRange`. A function of this shape is one of them by definition, so its
theorem is `equal_in_range` at the function's own callees and relation,
whose hypotheses the script proves:

* `hstop`: the failed `assert` stops, which the port's failure is;
* `hround`, `hnext`: the theorems of the two callees, at every memory;
* `hrel`, `hold`: the relation of the state reads one block, the
  caller's;
* `hloop`, `hdiv`: the equation of the port's loop function, and that it
  is `div` where no number of draws ends it, by its fixpoint induction;
* `hends`: the port's call ends (`src/equiv/draws.rs`).
-/
open Achates
namespace Equiv

/-! ## A member in a memory that keeps the block of its struct -/

/-- A member's struct is an object, in a block of the memory. -/
theorem fieldIs_block {α : Type} [CVal α] {M : Mem} {p : Ptr} {k : Int} {x : α}
    (h : FieldIs M p k α x) : ∃ b o, p = .obj b o ∧ AddOk M b o 1 k := by
  obtain ⟨q, hq, -⟩ := h
  cases p with
  | obj b o =>
    rw [run_add_if] at hq
    split at hq
    · exact ⟨b, o, rfl, by assumption⟩
    · cases hq
  | _ =>
    unfold Ptr.add Ptr.live at hq
    simp [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] at hq
    cases hq

/-- The block is one of the memory's. -/
theorem fieldIs_old {α : Type} [CVal α] {M : Mem} {p : Ptr} {k : Int} {x : α}
    (h : FieldIs M p k α x) : ∀ b o, p = .obj b o → b < M.blocks.size := by
  intro b o hp
  obtain ⟨b', o', hp', ha⟩ := fieldIs_block h
  rw [hp] at hp'
  cases hp'
  exact addOk_lt ha

/-- The member in a memory where that block is the same. -/
theorem fieldIs_kept {α : Type} [CVal α] {M M' : Mem} {p : Ptr} {k : Int} {x : α}
    (hb : ∀ b o, p = .obj b o → M'.blocks[b]? = M.blocks[b]?) (h : FieldIs M p k α x) :
    FieldIs M' p k α x := by
  obtain ⟨b, o, rfl, -⟩ := fieldIs_block h
  have hb := hb b o rfl
  rw [fieldIs_obj_iff] at h ⊢
  refine ⟨(addOk_local hb _ _ _).mpr h.1, ?_⟩
  rw [run_load_local hb, h.2]
  rfl

namespace Reject

/-! ## The two sides -/

/-- The C side, but for the assertion's stop, the rounding and the
generator. -/
def cInRange (stop : M Unit) (round : Nat → U32 → M U32) (next : Nat → M U64) (min max : U32)
    (fuel : Nat) : M U32 := do
  let ret_3 ← Mem.alloca 4 4
  let result : U32 ← (do
    let mut min_v : U32 := min
    let mut max_v : U32 := max
    let mut t1 : Unit := default
    if (decide (min_v < max_v)) then
      t1 := ()
    else
      stop
      t1 := ()
    let mut range_1 : U32 := (max_v - min_v)
    let t2 : U32 ← round fuel range_1
    let mut mask_2 : U32 := (t2 - (SInt.toU 32 (1 : I32)))
    Mem.undefine ret_3 4
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        let t3 : U64 ← next fuel
        let t4 : U32 := (UInt.toU 32 (UInt.band t3 (UInt.toU 64 mask_2)))
        Mem.store ret_3 t4
      let t5 : U32 ← Mem.load U32 ret_3
      if !(decide (t5 ≥ range_1)) then break
    let t6 : U32 ← Mem.load U32 ret_3
    return (min_v + t6)
    : M U32)
  Mem.popFrame [ret_3]
  pure result

variable {σ : Type}

/-- The port's mask of a power of 2. -/
def maskOf (pow : Aeneas.Std.U32) : Aeneas.Std.U32 :=
  Aeneas.Std.core.num.U32.wrapping_sub pow 1#u32

/-- One draw, masked. -/
def drawMasked (next : σ → Aeneas.Std.Result (Aeneas.Std.U64 × σ)) (mask : Aeneas.Std.U32)
    (s : σ) : Aeneas.Std.Result (Aeneas.Std.U32 × σ) :=
  next s >>= fun q => .ok (Aeneas.Std.UScalar.cast .U32 q.1 &&& mask, q.2)

/-- The port, but for its callees and its loop function. -/
def rInRange (round : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32)
    (next : σ → Aeneas.Std.Result (Aeneas.Std.U64 × σ))
    (loop : σ → Aeneas.Std.U32 → Aeneas.Std.U32 → Aeneas.Std.U32 →
      Aeneas.Std.Result (σ × Aeneas.Std.U32))
    (s : σ) (min max : Aeneas.Std.U32) : Aeneas.Std.Result (Aeneas.Std.U32 × σ) := do
  Aeneas.Std.massert (min < max)
  let range ← max - min
  let i ← round range
  let mask ← Aeneas.Std.lift (Aeneas.Std.core.num.U32.wrapping_sub i 1#u32)
  let (i1, s1) ← next s
  let i2 ← Aeneas.Std.lift (Aeneas.Std.UScalar.cast .U32 i1)
  let ret ← Aeneas.Std.lift (i2 &&& mask)
  let (s2, ret1) ← loop s1 range mask ret
  let i3 ← Aeneas.Std.lift (Aeneas.Std.core.num.U32.wrapping_add min ret1)
  .ok (i3, s2)

/-! ## The port's side, once `min < max` -/

theorem u32_lt {x y : U32} : (Equiv.u32 x < Equiv.u32 y) ↔ x < y := by
  rw [Aeneas.Std.UScalar.lt_equiv]
  exact Iff.rfl

theorem u32_ge {x y : U32} : (Equiv.u32 x ≥ Equiv.u32 y) ↔ x ≥ y := by
  rw [ge_iff_le, Aeneas.Std.UScalar.le_equiv]
  exact Iff.rfl

/-- The port's checked `max - min`. -/
theorem r_usub {x y : U32} (h : y < x) :
    (Equiv.u32 x - Equiv.u32 y : Aeneas.Std.Result Aeneas.Std.U32) = .ok (Equiv.u32 (x - y)) := by
  have hlt : y.bv.toNat < x.bv.toNat := h
  cases hs : (Equiv.u32 x - Equiv.u32 y : Aeneas.Std.Result Aeneas.Std.U32) with
  | ret z =>
    obtain ⟨hv, -⟩ := r_usub_ok hs
    have hz : z = Equiv.u32 (x - y) := by
      apply Aeneas.Std.UScalar.eq_of_val_eq
      rw [hv]
      show x.bv.toNat - y.bv.toNat = (x.bv - y.bv).toNat
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rw [hz]
  | _ =>
    exfalso
    change Aeneas.Std.UScalar.sub _ _ = _ at hs
    unfold Aeneas.Std.UScalar.sub at hs
    split at hs
    · rename_i h'
      have h' : x.bv.toNat < y.bv.toNat := h'
      omega
    · simp at hs

/-- The masked number is the same on both sides. -/
theorem masked_eq (r : U64) (pow : U32) :
    Aeneas.Std.UScalar.cast .U32 (Equiv.u64 r) &&& maskOf (Equiv.u32 pow) =
      Equiv.u32 (UInt.toU 32 (UInt.band r (UInt.toU 64 (pow - SInt.toU 32 (1 : I32))))) := by
  have h1 : SInt.toU 32 (1 : I32) = (⟨1#32⟩ : U32) := by decide
  rw [h1]
  apply Aeneas.Std.UScalar.eq_of_val_eq
  show ((r.bv.setWidth 32) &&& (pow.bv - 1#32)).toNat =
    ((r.bv &&& (pow.bv - 1#32).setWidth 64).setWidth 32).toNat
  congr 1
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth]
  have : i < 64 := by omega
  simp [this, BitVec.getLsbD_eq_getElem hi]

section
variable {Rel : Mem → σ → Prop} {p : Ptr} {k : Nat} {m : Mem} {v : σ} {stop : M Unit}
  {cround : Nat → U32 → M U32} {rround : Aeneas.Std.U32 → Aeneas.Std.Result Aeneas.Std.U32}
  {cnext : Nat → M U64} {rnext : σ → Aeneas.Std.Result (Aeneas.Std.U64 × σ)}
  {rloop : σ → Aeneas.Std.U32 → Aeneas.Std.U32 → Aeneas.Std.U32 →
    Aeneas.Std.Result (σ × Aeneas.Std.U32)}
  {min max : U32}

/-- The port's draws and what follows them, the first draw brought to the
loop function's form. -/
theorem draws_eq {γ : Type} (range mask : Aeneas.Std.U32) (s : σ)
    (K : σ × Aeneas.Std.U32 → Aeneas.Std.Result γ) :
    (rnext s >>= fun q => rloop q.2 range mask (Aeneas.Std.UScalar.cast .U32 q.1 &&& mask) >>= K) =
      ((drawMasked rnext mask s >>= fun q => rloop q.2 range mask q.1) >>= K) := by
  unfold drawMasked
  simp only [bind_assoc, Aeneas.Std.bind_tc_ok]

/-- The port where `min < max` and the rounding gave `pow`. -/
theorem rInRange_eq (h : min < max) {pow : Aeneas.Std.U32}
    (hp : rround (Equiv.u32 (max - min)) = .ok pow) :
    rInRange rround rnext rloop v (Equiv.u32 min) (Equiv.u32 max) =
      ((drawMasked rnext (maskOf pow) v >>= fun q =>
        rloop q.2 (Equiv.u32 (max - min)) (maskOf pow) q.1) >>= fun q =>
          .ok (Aeneas.Std.core.num.U32.wrapping_add (Equiv.u32 min) q.2, q.1)) := by
  rw [← draws_eq]
  unfold rInRange
  rw [Aeneas.Std.massert, if_pos (u32_lt.mpr h)]
  simp only [Aeneas.Std.bind_ok, r_usub h, hp, Aeneas.Std.lift, maskOf]
  rfl

/-! ## The C side's local -/

/-- What holds before each pass of the C side's loop: the caller's memory
but for the generator's state, the local of the number, and the state. -/
def Inv (Rel : Mem → σ → Prop) (m : Mem) (p : Ptr) (k : Nat) (M : Mem) (s : σ) : Prop :=
  UnchangedExcept m M [(p, k)] [m.blocks.size] ∧ AccessOk M m.blocks.size 0 4 4 true ∧ Rel M s

/-- What holds where the loop ends, with `x` the number in the local. -/
def Post (Rel : Mem → σ → Prop) (m : Mem) (p : Ptr) (k : Nat) (M : Mem) (s : σ)
    (x : Aeneas.Std.U32) : Prop :=
  Inv Rel m p k M s ∧ (Mem.load U32 (.obj m.blocks.size 0)).run M = .ok (⟨x.bv⟩, M)

/-- A call that writes only the `k` bytes at `p` keeps every other
block. -/
theorem kept_other {M M' : Mem} (h : UnchangedIn M M' [(p, k)]) {b : Nat} (hb : b < M.blocks.size)
    (hp : ∀ b' o, p = .obj b' o → b ≠ b') : M'.blocks[b]? = M.blocks[b]? := by
  obtain ⟨-, h2, -⟩ := h
  obtain ⟨blk', hb', he, -, hd⟩ := h2 b hb
  have hdata : blk'.data = M.blocks[b].data := by
    apply Array.ext_getElem?
    intro j
    refine hd j fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    unfold ApartAt
    split
    · rename_i h1 h2
      cases h1
      exact Or.inl (hp _ _ h2)
    · trivial
  rw [hb', Array.getElem?_eq_getElem hb, ← he, ← hdata]

/-- The frame through a call that writes only the `k` bytes at `p`. -/
theorem except_state {M M' : Mem} {ks : List Nat} (h : UnchangedExcept m M [(p, k)] ks)
    (hu : UnchangedIn M M' [(p, k)]) : UnchangedExcept m M' [(p, k)] ks := by
  obtain ⟨hs, hk, hd, hks⟩ := h
  obtain ⟨hs', hk', hd'⟩ := hu
  refine ⟨by omega, fun i hi => ?_, fun i hi hi' hn => ?_, hks⟩
  · obtain ⟨blk, hb, he, hsz, hj⟩ := hk i hi
    have hiM : i < M.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    have hMi : M.blocks[i] = blk := by
      rw [Array.getElem?_eq_getElem hiM] at hb; exact Option.some.inj hb
    obtain ⟨blk', hb', he', hsz', hj'⟩ := hk' i hiM
    rw [hMi] at he' hsz' hj'
    refine ⟨blk', hb', ?_, hsz'.trans hsz, fun j hap => (hj' j hap).trans (hj j hap)⟩
    rw [← he, ← he']
  · by_cases hiM : i < M.blocks.size
    · obtain ⟨blk', hb', he', -, -⟩ := hk' i hiM
      have hl := hd i hiM hi' hn
      have hM' : M'.blocks[i] = blk' := by
        rw [Array.getElem?_eq_getElem hi] at hb'; exact Option.some.inj hb'
      rw [hM']
      have hlive := congrArg Block.live he'
      simp only at hlive
      rw [hlive]; exact hl
    · exact hd' i hi (by omega)

/-- The state's relation past a write to the local. -/
theorem rel_local (hrel : ∀ M M' w, (∀ b o, p = .obj b o → M'.blocks[b]? = M.blocks[b]?) →
      Rel M w → Rel M' w) (hold : ∀ b o, p = .obj b o → b < m.blocks.size) {M : Mem} {s : σ}
    (h : Rel M s) (o : Int) (bs : Array MByte) : Rel (wr M m.blocks.size o bs) s := by
  refine hrel _ _ _ (fun b o' hp => ?_) h
  have := hold b o' hp
  rw [wr_getElem?, if_neg (by omega)]

/-- A store of a number to the local, and the load of it. -/
theorem local_store {M : Mem} (ha : AccessOk M m.blocks.size 0 4 4 true) (x : U32) :
    (Mem.store (.obj m.blocks.size 0) x).run M =
        .ok ((), wr M m.blocks.size 0 (CVal.encode x)) ∧
      (Mem.load U32 (.obj m.blocks.size 0)).run (wr M m.blocks.size 0 (CVal.encode x)) =
        .ok (x, wr M m.blocks.size 0 (CVal.encode x)) := by
  have hsz : (CVal.encode x).size = 4 := CStr.size_encode_uint x
  have ha' : AccessOk M m.blocks.size 0 (CVal.encode x).size (CVal.align U32) true := by
    rw [hsz]; exact ha
  refine ⟨?_, run_load_wr_encode M _ 0 x ha' hsz (Loop.decode_encode_uint (by decide) x)⟩
  rw [run_store_if _ _ _ _ rfl, if_pos ha']

/-! ## One pass -/

/-- One pass of the C side's loop against one masked draw. -/
theorem in_range_step
    (hnext : ∀ M w fuel, Rel M w → Agree (fun r m' y =>
      UnchangedIn M m' [(p, k)] ∧ y.1 = Equiv.u64 r ∧ Rel m' y.2) ((cnext fuel).run M) (rnext w))
    (hrel : ∀ M M' w, (∀ b o, p = .obj b o → M'.blocks[b]? = M.blocks[b]?) → Rel M w → Rel M' w)
    (hold : ∀ b o, p = .obj b o → b < m.blocks.size) (range pow : U32) (fuel : Nat) (M : Mem)
    (s : σ) (hI : Inv Rel m p k M s) :
    Agree (fun r M' y =>
        (y.1 ≥ Equiv.u32 range → r = .yield PUnit.unit ∧ Inv Rel m p k M' y.2) ∧
        (¬ y.1 ≥ Equiv.u32 range → r = .done PUnit.unit ∧ Post Rel m p k M' y.2 y.1))
      ((do
        for _ in Once.mk do
          let t3 : U64 ← cnext fuel
          let t4 : U32 := (UInt.toU 32 (UInt.band t3 (UInt.toU 64 (pow - SInt.toU 32 (1 : I32)))))
          Mem.store (.obj m.blocks.size 0) t4
        let t5 : U32 ← Mem.load U32 (.obj m.blocks.size 0)
        if !(decide (t5 ≥ range)) then
          pure (.done PUnit.unit)
        else
          pure (.yield PUnit.unit) : Achates.M (ForInStep PUnit)).run M)
      (drawMasked rnext (maskOf (Equiv.u32 pow)) s) := by
  obtain ⟨hE, hA, hR⟩ := hI
  unfold drawMasked
  simp only [StateT.run_bind, once_run, bind_assoc]
  refine agree_bind (hnext M s fuel hR) fun r M1 y hy => ?_
  obtain ⟨hU, hi, hR1⟩ := hy
  have hlt : m.blocks.size < M.blocks.size := accessOk_lt hA
  have hb := kept_other hU hlt fun b' o hp => by have := hold b' o hp; omega
  have hA1 : AccessOk M1 m.blocks.size 0 4 4 true := (accessOk_local hb _ _ _ _).mpr hA
  have hE1 := except_state hE hU
  simp only [hi, masked_eq]
  generalize UInt.toU 32 (UInt.band r (UInt.toU 64 (pow - SInt.toU 32 (1 : I32)))) = x
  obtain ⟨hst, hld⟩ := local_store (m := m) hA1 x
  simp only [hst, hld, except_bind_ok, StateT.run_pure, except_pure]
  have hI' : Inv Rel m p k (wr M1 m.blocks.size 0 (CVal.encode x)) y.2 :=
    ⟨except_wr_new hE1 (Nat.le_refl _), (accessOk_wr ..).mpr hA1, rel_local hrel hold hR1 _ _⟩
  by_cases hx : x ≥ range
  · simp only [hx, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_pure,
      except_pure]
    exact .inl ⟨_, _, rfl, _, rfl, fun _ => ⟨rfl, hI'⟩, fun h => absurd (u32_ge.mpr hx) h⟩
  · simp only [hx, decide_false, Bool.not_false, ite_true, StateT.run_pure, except_pure]
    exact .inl ⟨_, _, rfl, _, rfl, fun h => absurd (u32_ge.mp h) hx, fun _ => ⟨rfl, hI', hld⟩⟩

/-! ## The function -/

/-- The theorem of a function of this shape, from those of its callees. -/
theorem equal_in_range
    (hstop : ∀ (R : Unit → Mem → Unit → Prop) (f : Aeneas.Std.Error), Agree R
      (stop.run { m with
        blocks := m.blocks.push { data := .replicate 4 .undef, align := 4, kind := .stack } })
      (.fail f))
    (hround : ∀ M x fuel, Agree (fun r m' y => Unchanged M m' ∧ y = Equiv.u32 r)
      ((cround fuel x).run M) (rround (Equiv.u32 x)))
    (hnext : ∀ M w fuel, Rel M w → Agree (fun r m' y =>
      UnchangedIn M m' [(p, k)] ∧ y.1 = Equiv.u64 r ∧ Rel m' y.2) ((cnext fuel).run M) (rnext w))
    (hrel : ∀ M M' w, (∀ b o, p = .obj b o → M'.blocks[b]? = M.blocks[b]?) → Rel M w → Rel M' w)
    (hold : ∀ b o, p = .obj b o → b < m.blocks.size)
    (hloop : ∀ s range mask ret, rloop s range mask ret =
      if ret ≥ range then
        rnext s >>= fun q => rloop q.2 range mask (Aeneas.Std.UScalar.cast .U32 q.1 &&& mask)
      else .ok (s, ret))
    (hdiv : ∀ range mask s ret,
      (∀ n, ¬ EndsIn (fun x => x ≥ range) (drawMasked rnext mask) n s ret) →
        rloop s range mask ret = .div)
    (hv : Rel m v)
    (hends : rInRange rround rnext rloop v (Equiv.u32 min) (Equiv.u32 max) ≠ .div) :
    Equal (fun r m' y => UnchangedIn m m' [(p, k)] ∧ y.1 = Equiv.u32 r ∧ Rel m' y.2)
      (cInRange stop cround cnext min max) m
      (rInRange rround rnext rloop v (Equiv.u32 min) (Equiv.u32 max)) := by
  by_cases hlt : min < max
  · -- how many draws the port makes, for the mask its rounding gives
    obtain ⟨N, hN⟩ : ∃ N, ∀ pow, rround (Equiv.u32 (max - min)) = .ok pow →
        ∀ q, drawMasked rnext (maskOf pow) v = .ok q →
          EndsIn (fun x => x ≥ Equiv.u32 (max - min)) (drawMasked rnext (maskOf pow)) N q.2 q.1 := by
      by_cases hp : ∃ pow, rround (Equiv.u32 (max - min)) = .ok pow
      · obtain ⟨pow, hp⟩ := hp
        obtain ⟨N, hN⟩ := exists_draws (rej := fun x => x ≥ Equiv.u32 (max - min))
          (draw := drawMasked rnext (maskOf pow))
          (f := fun s x => rloop s (Equiv.u32 (max - min)) (maskOf pow) x)
          (fun s x h => hdiv _ _ s x h) (s := v) (fun hd => hends (by
            rw [rInRange_eq hlt hp, hd]
            exact Aeneas.Std.bind_tc_div _))
        refine ⟨N, fun pow' hp' => ?_⟩
        rw [hp] at hp'
        cases Aeneas.Std.Result.ok_injective hp'
        exact hN
      · exact ⟨0, fun pow h => absurd ⟨pow, h⟩ hp⟩
    refine ⟨N + 1, fun fuel hf => ?_⟩
    -- the port's side up to the rounding
    have hr : rInRange rround rnext rloop v (Equiv.u32 min) (Equiv.u32 max) =
        (rround (Equiv.u32 (max - min)) >>= fun pow =>
          (drawMasked rnext (maskOf pow) v >>= fun q =>
            rloop q.2 (Equiv.u32 (max - min)) (maskOf pow) q.1) >>= fun q =>
              .ok (Aeneas.Std.core.num.U32.wrapping_add (Equiv.u32 min) q.2, q.1)) := by
      simp only [← draws_eq]
      unfold rInRange
      rw [Aeneas.Std.massert, if_pos (u32_lt.mpr hlt)]
      simp only [Aeneas.Std.bind_ok, r_usub hlt, Aeneas.Std.lift, maskOf]
      rfl
    rw [hr]
    unfold cInRange
    simp only [StateT.run_bind, bind_assoc, s_alloca_lt _ _ _ (show 4 < 67108864 by decide),
      except_bind_ok, hlt, decide_true, ite_true, s_popFrame, StateT.run_pure, List.foldl_cons,
      List.foldl_nil, except_pure]
    refine agree_bind_eq (hround _ (max - min) fuel) fun pow M1 y hy hQ => ?_
    obtain ⟨hU, rfl⟩ := hQ
    -- the local, and the state, after the rounding
    have hnew : AccessOk ({ m with
        blocks := m.blocks.push { data := .replicate 4 .undef, align := 4, kind := .stack } } : Mem)
        m.blocks.size 0 4 4 true := (accessOk_push_new _ _ _ _ _ _).mpr (by simp)
    have hA1 := Loop.unchanged_access hU hnew
    have hE1 := except_call (except_push (rs := [(p, k)])
      { data := .replicate 4 .undef, align := 4, kind := .stack } (except_refl m _))
      (Host.unchangedIn_of_unchanged hU []) (fun _ h => absurd h List.not_mem_nil)
    have hR1 : Rel M1 v := by
      refine hrel m M1 v (fun b o hp => ?_) hv
      have hb := hold b o hp
      have hb' : b < ({ m with
          blocks := m.blocks.push { data := .replicate 4 .undef, align := 4, kind := .stack } } :
          Mem).blocks.size := by simp only [Array.size_push]; omega
      rw [hU.2.1 b hb', ← Array.getElem?_eq_getElem hb', push_get_lt m _ hb]
    -- the local left undefined
    have hund : (Mem.undefine (.obj m.blocks.size 0) 4).run M1 =
        .ok ((), wr M1 m.blocks.size 0 (Array.replicate 4 MByte.undef)) := by
      unfold Mem.undefine Mem.fill
      rw [run_storeBytes_if, if_pos]
      unfold AccessOk at hA1 ⊢
      split at hA1
      · rw [Array.size_replicate]
        exact ⟨hA1.1, hA1.2.1, hA1.2.2.1, hA1.2.2.2.1, .inl (Nat.le_refl 1)⟩
      · exact hA1.elim
    rw [hund]
    simp only [except_bind_ok]
    have hI : Inv Rel m p k (wr M1 m.blocks.size 0 (Array.replicate 4 MByte.undef)) v :=
      ⟨except_wr_new hE1 (Nat.le_refl _), (accessOk_wr ..).mpr hA1, rel_local hrel hold hR1 _ _⟩
    -- the loop
    rw [← Aeneas.Std.bind_assoc_eq]
    refine agree_bind (draws_agree (rej := fun x => x ≥ Equiv.u32 (max - min))
      (draw := drawMasked rnext (maskOf (Equiv.u32 pow)))
      (f := fun s x => rloop s (Equiv.u32 (max - min)) (maskOf (Equiv.u32 pow)) x)
      (Inv := Inv Rel m p k) (Post := Post Rel m p k) (fun s x => ?hf) _ (fun M s hI => ?step)
      N v _ fuel (by omega) hI (hN _ hy)) fun _ M' y hP => ?rest
    case hf =>
      rw [hloop]
      by_cases hx : x ≥ Equiv.u32 (max - min)
      · refine .inl ⟨?_, hx⟩
        rw [if_pos hx]
        unfold drawMasked
        simp only [bind_assoc, Aeneas.Std.bind_tc_ok]
      · exact .inr ⟨if_neg hx, hx⟩
    case step => exact in_range_step hnext hrel hold (max - min) pow fuel M s hI
    case rest =>
      obtain ⟨⟨hE, hA, hR⟩, hld⟩ := hP
      rw [hld]
      simp only [except_bind_ok]
      refine .inl ⟨_, _, rfl, _, rfl, unchangedIn_of_except (except_kill hE), rfl, ?_⟩
      refine hrel M' _ _ (fun b o hp => ?_) hR
      have := hold b o hp
      exact kill_get_ne M' (by omega)
  · -- `min < max` fails: the C side stops, and so does the port
    refine ⟨0, fun fuel _ => ?_⟩
    have hr : rInRange rround rnext rloop v (Equiv.u32 min) (Equiv.u32 max) =
        .fail .assertionFailure := by
      unfold rInRange
      rw [Aeneas.Std.massert, if_neg fun h => hlt (u32_lt.mp h)]
      exact Aeneas.Std.bind_tc_fail _ _
    rw [hr]
    unfold cInRange
    simp only [StateT.run_bind, bind_assoc, s_alloca_lt _ _ _ (show 4 < 67108864 by decide),
      except_bind_ok, hlt, decide_false, Bool.false_eq_true, ite_false]
    rcases hstop (fun _ _ _ => False) .assertionFailure with
      ⟨_, _, _, _, _, h⟩ | ⟨e, he, hu⟩ | ⟨e, he, hs, f, hf⟩
    · exact h.elim
    · rw [he]; exact .inr (.inl ⟨e, rfl, hu⟩)
    · rw [he]; exact .inr (.inr ⟨e, rfl, hs, _, rfl⟩)

end

end Reject

end Equiv

/-! ## The script's steps -/

/-- The relation of a struct whose members all lie in its own block, in a
memory that keeps that block: `hrel` of `equal_in_range`. -/
macro "rel_same " "[" rel:ident "]" : tactic => `(tactic| (
  intro M M' w hb h
  simp only [$rel:ident] at h ⊢
  casesm* _ ∧ _
  repeat' refine And.intro ?_ ?_
  all_goals exact Equiv.fieldIs_kept hb (by assumption)))

/-- The struct's block is one of the caller's: `hold`. -/
macro "rel_old " "[" rel:ident "]" h:ident : tactic => `(tactic| (
  have h0 := $h
  simp only [$rel:ident] at h0
  first
    | exact Equiv.fieldIs_old h0.1
    | exact Equiv.fieldIs_old h0))

/-- The equation of the port's loop function, from its `eq_def`: `hloop`.
The port's own steps are written with `Aeneas.Std.bind`, not the class's
`>>=`: a value bound to a name is put in its place with `bind_ok`. -/
macro "in_range_eq " e:term : tactic => `(tactic| (
  intro s range mask ret
  refine ($e _ _ _ _).trans ?_
  first
    | rfl
    | (split <;> first
        | rfl
        | (simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]; done)
        | (simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]; rfl))))

/-- The port's loop function is `div` where no number of draws ends it,
from its `fixpoint_induct`: `hdiv`. -/
macro "in_range_div " e:term : tactic => `(tactic| (
  intro range mask
  refine $e range mask (motive := fun f => ∀ s x,
    (∀ n, ¬ Equiv.Reject.EndsIn _ _ n s x) → f s x = .div)
    (Equiv.Reject.admissible_endless _) ?_
  intro f ih s x h
  obtain ⟨hr, hd⟩ := Equiv.Reject.endless_pass ih h
  simp only [Equiv.Reject.drawMasked, bind_assoc, Aeneas.Std.bind_tc_ok] at hd
  beta_reduce
  rw [ite_cond_eq_true _ _ (eq_true hr)]
  first
    | exact hd
    | (simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok]; exact hd)))
