import Equiv.Framed
import Equiv.Fill
import Equiv.Measure
import Equiv.LoopTactic
/-!
Steps of a function whose locals are a frame above its caller's memory
(`Equiv/Framed.lean`): a store into a local, as a step of the body and as
a step of a loop's pass; the distance of two pointers into a local; a
`bstr` built over a local array; the end of the frame after a callee grew
a talloc buffer of the caller (`frame_end`).

C's arithmetic on `int` either is undefined or has the value of the
mathematical operation (`sadd32_ok` and the others, `op_err`), and a step
that can only fail undefined leaves its value to the rest (`agree_lift`,
`pass_lift`). The port's operations that returned have the value of the
mathematical operation too (`r_usub_ok` and the others).

The tactics over these lemmas are in `Equiv/FrameTactic.lean`.
-/
namespace Equiv
open Achates

section
variable {m m' : Mem} {fr : List Block}

theorem framed_get (i : Nat) :
    (framed m fr).blocks[i]? = if i < m.blocks.size then m.blocks[i]? else fr[i - m.blocks.size]? := by
  split
  · exact framed_old ‹_›
  · rename_i h
    obtain ⟨j, rfl⟩ : ∃ j, i = m.blocks.size + j := ⟨i - m.blocks.size, by omega⟩
    rw [framed_new]
    simp

theorem framed_modify' {b : Nat} (hb : m.blocks.size ≤ b) (f : Block → Block) :
    ({ framed m fr with blocks := (framed m fr).blocks.modify b f } : Mem) =
      framed m (fr.modify (b - m.blocks.size) f) := by
  obtain ⟨j, rfl⟩ : ∃ j, b = m.blocks.size + j := ⟨b - m.blocks.size, by omega⟩
  rw [framed_modify]
  simp

theorem s_alloca_first (n al : Nat) (h : n < Mem.allocLimit) :
    (Mem.alloca n al).run m = .ok (.obj m.blocks.size 0, framed m [localBlk n al]) := by
  rw [s_alloca n al m h]
  simp [framed, localBlk]

theorem framed_store {α β : Type} {Q : α → Mem → β → Prop} {k : Unit × Mem → Except Err (α × Mem)}
    {r : Aeneas.Std.Result β} {b : Nat} {off : Int} {bs : Array MByte} {al : Nat}
    (hU : Unchanged (framed m fr) m') (hb : m.blocks.size ≤ b)
    (ha : AccessOk (framed m fr) b off bs.size al true)
    (hk : ∀ m'', Unchanged (framed m (fr.modify (b - m.blocks.size)
      fun blk => { blk with data := write blk.data off.toNat bs })) m'' → Agree Q (k ((), m'')) r) :
    Agree Q ((Mem.storeBytes (.obj b off) bs al).run m' >>= k) r := by
  rw [s_storeBytes (Loop.unchanged_access hU ha), except_bind_ok]
  apply hk
  have := unchanged_modify hU (accessOk_lt ha) (fun blk => { blk with data := write blk.data off.toNat bs })
  rwa [framed_modify' hb] at this


theorem framed_store_pass {β γ σ : Type} {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
    {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat} {k : Unit × Mem → Except Err (ForInStep β × Mem)}
    {r : Aeneas.Std.Result γ} {b : Nat} {off : Int} {bs : Array MByte} {al : Nat}
    (hU : Unchanged (framed m fr) m') (hb : m.blocks.size ≤ b)
    (ha : AccessOk (framed m fr) b off bs.size al true)
    (hk : ∀ m'', Unchanged (framed m (fr.modify (b - m.blocks.size)
      fun blk => { blk with data := write blk.data off.toNat bs })) m'' →
        Pass rf Inv μ Q bound (k ((), m'')) r) :
    Pass rf Inv μ Q bound ((Mem.storeBytes (.obj b off) bs al).run m' >>= k) r := by
  rw [s_storeBytes (Loop.unchanged_access hU ha), except_bind_ok]
  apply hk
  have := unchanged_modify hU (accessOk_lt ha) (fun blk => { blk with data := write blk.data off.toNat bs })
  rwa [framed_modify' hb] at this

end

theorem frame_add_lt (a b : Nat) : (a + b < a) = False :=
  propext ⟨fun h => absurd h (Nat.not_lt.mpr (Nat.le_add_right a b)), False.elim⟩

theorem framed_blockOf_get {m : Mem} {fr : List Block} (b : Nat) :
    blockOf (framed m fr) b =
      if b < m.blocks.size then blockOf m b else (fr[b - m.blocks.size]?).getD default := by
  unfold blockOf
  rw [framed_get]
  split <;> rfl

theorem extract_encode_uint {w : Nat} (v : UInt w) :
    (CVal.encode v).extract 0 (CVal.size (UInt w)) = CVal.encode v :=
  extract_all _ _ (Loop.size_encode_uint v)

theorem extract_encode_sint {w : Nat} (v : SInt w) :
    (CVal.encode v).extract 0 (CVal.size (SInt w)) = CVal.encode v :=
  extract_all _ _ (Loop.size_encode_sint v)

theorem decode_encode_u8 (v : U8) : CVal.decode (α := U8) (CVal.encode v) = .ok v :=
  Loop.decode_encode_uint (by decide) v

theorem decode_encode_i32 (v : I32) : CVal.decode (α := I32) (CVal.encode v) = .ok v :=
  Loop.decode_encode_sint (by decide) v

/-- C's `(size_t)(p - data)` of a count that fits. -/
theorem diff_len (k : Nat) (h : k < 2 ^ 63) :
    SInt.toU 64 (SInt.ofInt 64 (k : Int)) = UInt.ofNat 64 k := by
  show UInt.ofInt 64 (SInt.toInt (SInt.ofInt 64 (k : Int))) = _
  have h1 : SInt.toInt (SInt.ofInt 64 (k : Int)) = k := by
    show (BitVec.ofInt 64 (k : Int)).toInt = k
    rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
    rw [this]
    split <;> omega
  rw [h1]
  show (⟨BitVec.ofInt 64 (k : Int)⟩ : U64) = ⟨BitVec.ofNat 64 k⟩
  rw [BitVec.ofInt_natCast]

/-- `(bstr){(b, o), x}` written over 16 bytes is a view of `s` when `x`
is its length and `(b, o)` holds its bytes. -/
theorem isBstr_view {m : Mem} {d : Array MByte} (hd : d.size = 16) {b : Nat} {o : Int} {x : U64}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hx : x = UInt.ofNat 64 s.length)
    (hr : Region m (.obj b o) s.val) :
    IsBstr m ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ s := by
  have h := fill_lit hd b o x
  unfold IsBstr
  with_reducible exact ⟨h.1, _, h.2.1, by rw [h.2.2, hx], hr⟩

theorem write_replicate_undef (n : Nat) :
    write (Array.replicate n MByte.undef) 0 (Array.replicate n MByte.undef) = Array.replicate n .undef :=
  Equiv.Loop.write_all _ _ (by simp)

/-- The first byte stored into a fresh local array. -/
theorem write_fill_first (x : Aeneas.Std.U8) (n : Nat) :
    write (Array.replicate (n + 1) MByte.undef) 0 #[byte x] = fillBytes [x] (n + 1) := by
  have := fillBytes_store (v := []) x (Nat.succ_pos n)
  rw [fillBytes_nil] at this
  simpa using this

theorem framed_diff {m m' : Mem} {fr : List Block} {b : Nat} {o o' : Int}
    (hU : Unchanged (framed m fr) m') (ha : AccessOk (framed m fr) b o 0 1 false)
    (h0 : o ≤ o') (h1 : o' - o < 9223372036854775808) :
    (Ptr.diff (.obj b o') (.obj b o) 1).run m' = .ok (SInt.ofInt 64 (o' - o), m') := by
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    obtain ⟨hl, hpos, hsz, -, -⟩ := ha
    exact Equiv.run_diff_in (bs := []) ⟨b, o, blk, rfl, hb, hl, hpos, by simpa using hsz,
      fun i h => absurd h (Nat.not_lt_zero _)⟩ (Equiv.unchanged_frame hU) h0 h1
  · exact ha.elim

/-! ## The port's side, from a run that returned -/

theorem r_bind_ok {α β : Type} {x : Aeneas.Std.Result α} {f : α → Aeneas.Std.Result β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x using Aeneas.Std.Result.cases with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem r_lift_ok {α : Type} {x a : α} (h : Aeneas.Std.lift x = Aeneas.Std.Result.ok a) : a = x := by
  simp [Aeneas.Std.lift] at h
  exact h.symm

theorem r_update_ok {α : Type} {n : Aeneas.Std.Usize} {v w : Aeneas.Std.Array α n} {i : Aeneas.Std.Usize}
    {x : α} (h : v.update i x = .ok w) : w.val = v.val.set i.val x ∧ i.val < v.val.length := by
  unfold Aeneas.Std.Array.update at h
  split at h
  · simp at h
  · rename_i a ha
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    refine ⟨by simp, ?_⟩
    simp only [Aeneas.Std.Array.getElem?_Usize_eq] at ha
    exact (List.getElem?_eq_some_iff.mp ha).1

theorem r_uadd_ok {ty : Aeneas.Std.UScalarTy} {x y z : Aeneas.Std.UScalar ty}
    (h : (x + y : Aeneas.Std.Result (Aeneas.Std.UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  rw [r_uadd] at h
  split at h
  · simp at h
  · rename_i hn
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    simp only [BitVec.uaddOverflow, decide_eq_true_eq] at hn
    simp only [Aeneas.Std.UScalar.val, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)

theorem r_index_to_ok {n : Aeneas.Std.Usize} {a : Aeneas.Std.Array Aeneas.Std.U8 n}
    {e : Aeneas.Std.Usize} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Aeneas.Std.core.array.Array.index (Aeneas.Std.core.ops.index.IndexSlice
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8)) a { «end» := e } = .ok s) :
    s.val = a.val.take e.val ∧ e.val ≤ a.val.length := by
  simp only [Aeneas.Std.core.array.Array.index, Aeneas.Std.core.ops.index.IndexSlice,
    Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index, Aeneas.Std.Array.to_slice] at h
  split at h
  · rename_i hl
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    simp only [Aeneas.Std.Slice.length, Aeneas.Std.Slice.from_val] at hl ⊢
    exact ⟨by simp [List.slice], hl⟩
  · simp at h

/-! ## Where the frame ends -/

theorem accessOk_on {m m' : Mem} {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (h : m'.blocks[b]? = m.blocks[b]?) (ha : AccessOk m b o n al w) : AccessOk m' b o n al w := by
  unfold AccessOk at ha ⊢
  rw [h]
  exact ha

theorem fieldIs_on {α : Type} [CVal α] {m m' : Mem} {b : Nat} {o k : Int} {x : α}
    (h : m'.blocks[b]? = m.blocks[b]?) (hf : FieldIs m (.obj b o) k α x) : FieldIs m' (.obj b o) k α x := by
  obtain ⟨q, hq, hl⟩ := hf
  obtain ⟨_, _, he, rfl, hok⟩ := run_add_ok_obj hq
  cases he
  have hok' : AddOk m' b o 1 k := by
    unfold AddOk at hok ⊢
    rw [h]
    exact hok
  refine ⟨_, s_add hok', ?_⟩
  rw [run_load_if] at hl ⊢
  split at hl
  · rename_i ha
    have hbo : bytesAt m' b (o + k * ((1 : Nat) : Int)) (CVal.size α) =
        bytesAt m b (o + k * ((1 : Nat) : Int)) (CVal.size α) := by
      simp only [bytesAt, blockOf, h]
    simp only [accessOk_on h ha, ↓reduceIte, hbo]
    split at hl
    · cases hl
      rfl
    · cases hl
  · cases hl

theorem taBstr_on {m m' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (hb : TaBstr m p q v)
    (hp : ∀ b o, p = .obj b o → m'.blocks[b]? = m.blocks[b]?)
    (hq : ∀ b o, q = .obj b o → m'.blocks[b]? = m.blocks[b]?) : TaBstr m' p q v := by
  obtain ⟨⟨b, o, rfl, ha⟩, h0, h8, hqb, ho⟩ := hb
  have hpb := hp b o rfl
  refine ⟨⟨b, o, rfl, accessOk_on hpb ha⟩, fieldIs_on hpb h0, fieldIs_on hpb h8, ?_, ho⟩
  rcases hqb with hn | ⟨⟨b', blk, rfl, hb', rest⟩, ⟨b2, off, blk2, he, hb2, hr⟩⟩
  · exact .inl hn
  · cases he
    have := hq b' 0 rfl
    refine .inr ⟨⟨b', blk, rfl, by rw [this, hb'], rest⟩, ⟨b', 0, blk2, rfl, by rw [this, hb2], hr⟩⟩

theorem taFits_on {m m' : Mem} {q : Ptr} {n : Nat} (hf : TaFits m q n)
    (hq : ∀ b o, q = .obj b o → m'.blocks[b]? = m.blocks[b]?) : TaFits m' q n := by
  intro b blk he hb
  rw [hq b 0 he] at hb
  exact hf b blk he hb

theorem popFrame_other {m2 m3 : Mem} {k n i : Nat}
    (h3 : (Mem.popFrame (frameOf k n)).run m2 = .ok ((), m3)) (hi : i < k ∨ k + n ≤ i) :
    m3.blocks[i]? = m2.blocks[i]? := by
  rw [s_popFrame, popFrame_blocks _ (fun _ _ _ => rfl)] at h3
  cases h3
  simp only
  by_cases hl : i < m2.blocks.size
  · rw [Array.getElem?_eq_getElem (by simpa using hl), Array.getElem_ofFn,
      Array.getElem?_eq_getElem hl]
    simp only [Fin.getElem_fin]
    rw [if_neg (by omega)]
  · rw [Array.getElem?_eq_none (by simpa using hl), Array.getElem?_eq_none (by omega)]

/-- The frame of a function that called a function growing its caller's
talloc buffer ends: what the caller's statement says after the call. -/
theorem frame_end {m m1 m2 m3 : Mem} {fr : List Block} {p q q' : Ptr} {v : List Aeneas.Std.U8}
    (hU : Unchanged (framed m fr) m1) (hp : InMem m p) (hq : InMem m q)
    (hg : TaGrown m1 m2 p q) (hb : TaBstr m2 p q' v) (hf : TaFits m2 q' v.length)
    (hfr : TaFresh m1 q q')
    (h3 : (Mem.popFrame (frameOf m.blocks.size fr.length)).run m2 = .ok ((), m3)) :
    TaGrown m m3 p q ∧ ∃ q'', TaBstr m3 p q'' v ∧ TaFits m3 q'' v.length ∧ TaFresh m q q'' := by
  have hs1 : m.blocks.size + fr.length ≤ m1.blocks.size := by
    have := hU.1
    rwa [framed_size] at this
  have hq' : ∀ b o, q' = .obj b o → m3.blocks[b]? = m2.blocks[b]? := by
    intro b o he
    apply popFrame_other h3
    rcases hfr with rfl | hn
    · exact .inl (hq b o he)
    · exact .inr (Nat.le_trans hs1 (hn b o he))
  refine ⟨taGrown_popFrame hU hq hg h3, q', taBstr_on hb (fun b o he => popFrame_other h3
    (.inl (hp b o he))) hq', taFits_on hf hq', ?_⟩
  exact taFresh_trans (taFresh_self m q) (by omega) hfr

theorem taApart_framed' {m : Mem} {p q : Ptr} {a : Agg} {b : Nat} {o : Int}
    (hp : InMem m p) (hq : InMem m q) (hb : m.blocks.size ≤ b) (ha : Agg.get Ptr a 0 = .ok (.obj b o)) :
    TaApart p q a := by
  refine ⟨fun b1 o1 b2 o2 he hg => ?_, fun b1 o1 b2 o2 he hg => ?_⟩
  · rw [ha] at hg
    cases hg
    have := hp b1 o1 he
    omega
  · rw [ha] at hg
    cases hg
    have := hq b1 o1 he
    omega

/-- The bytes `v` first in a local array of `cap` bytes of the frame,
as a region the port's slice of them is a view of. -/
theorem framed_region_fill {m m' : Mem} {fr : List Block} {b : Nat} {v : List Aeneas.Std.U8}
    {cap al : Nat} (hU : Unchanged (framed m fr) m') (hb : m.blocks.size ≤ b)
    (hf : fr[b - m.blocks.size]? = some { data := fillBytes v cap, align := al, kind := .stack })
    (hv : v.length ≤ cap) : Region m' (.obj b 0) v := by
  have hg : (framed m fr).blocks[b]? = some { data := fillBytes v cap, align := al, kind := .stack } := by
    rw [framed_get, if_neg (by omega)]
    exact hf
  refine ⟨b, 0, _, rfl, Loop.unchanged_get hU hg, rfl, le_refl _, ?_, fun i hi => ?_⟩
  · show (0 : Int) + v.length ≤ ((fillBytes v cap).size : Int)
    rw [fillBytes_size hv]
    omega
  · show (fillBytes v cap)[(0 : Int).toNat + i]? = some (byte v[i])
    simp only [fillBytes, Int.toNat_zero, Nat.zero_add]
    rw [Array.getElem?_append_left (by simpa using hi), List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl

/-! C's arithmetic on `int`: a step either is undefined, or has the value
the mathematical operation has. -/

theorem i32_toInt_ofInt {i : Int} (h0 : -(2 ^ 31 : Int) ≤ i) (h1 : i < 2 ^ 31) :
    (SInt.ofInt 32 i).toInt = i := by
  simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
  omega

theorem checked32_ok {i : Int} {s : String} {c : I32} (h : SInt.checked 32 i s = .ok c) :
    c.toInt = i ∧ -(2 ^ 31 : Int) ≤ i ∧ i < 2 ^ 31 := by
  unfold SInt.checked at h
  split at h
  · rename_i hr
    cases h
    exact ⟨i32_toInt_ofInt hr.1 hr.2, hr.1, hr.2⟩
  · cases h

theorem checked_err {w : Nat} {i : Int} {s : String} {e : Err} (h : SInt.checked w i s = .error e) :
    Undefined e := by
  unfold SInt.checked at h
  split at h
  · cases h
  · cases h; trivial

theorem sadd32_ok {a b c : I32} (h : SInt.add a b = .ok c) : c.toInt = a.toInt + b.toInt :=
  (checked32_ok h).1
theorem ssub32_ok {a b c : I32} (h : SInt.sub a b = .ok c) : c.toInt = a.toInt - b.toInt :=
  (checked32_ok h).1
theorem smul32_ok {a b c : I32} (h : SInt.mul a b = .ok c) : c.toInt = a.toInt * b.toInt :=
  (checked32_ok h).1
theorem sdiv32_ok {a b c : I32} (h : SInt.div a b = .ok c) : c.toInt = Int.tdiv a.toInt b.toInt := by
  unfold SInt.div at h
  split at h
  · cases h
  · exact (checked32_ok h).1

theorem sshr_ok {w : Nat} {a c : SInt w} {n : Int} (h : SInt.shr a n = .ok c) :
    c = ⟨a.bv.sshiftRight n.toNat⟩ ∧ 0 ≤ n ∧ n < w := by
  unfold SInt.shr at h
  split at h
  · cases h
  · rename_i hn
    cases h
    exact ⟨rfl, by omega, by omega⟩

theorem ushr_ok {w : Nat} {a c : UInt w} {n : Int} (h : UInt.shr a n = .ok c) :
    c = ⟨a.bv >>> n.toNat⟩ ∧ 0 ≤ n ∧ n < w := by
  unfold UInt.shr at h
  split at h
  · cases h
  · rename_i hn
    cases h
    exact ⟨rfl, by omega, by omega⟩

/-- Every error of these operations is undefined behaviour. -/
theorem op_err {w : Nat} {e : Err} :
    ((∀ a b : SInt w, SInt.add a b = .error e → Undefined e) ∧
     (∀ a b : SInt w, SInt.sub a b = .error e → Undefined e) ∧
     (∀ a b : SInt w, SInt.mul a b = .error e → Undefined e) ∧
     (∀ a b : SInt w, SInt.div a b = .error e → Undefined e) ∧
     (∀ (a : SInt w) (n : Int), SInt.shr a n = .error e → Undefined e) ∧
     (∀ (a : UInt w) (n : Int), UInt.shr a n = .error e → Undefined e)) := by
  refine ⟨fun a b h => checked_err h, fun a b h => checked_err h, fun a b h => checked_err h,
    fun a b h => ?_, fun a n h => ?_, fun a n h => ?_⟩
  · unfold SInt.div at h
    split at h
    · cases h; trivial
    · exact checked_err h
  · unfold SInt.shr at h
    split at h
    · cases h; trivial
    · cases h
  · unfold UInt.shr at h
    split at h
    · cases h; trivial
    · cases h

/-- A C step that can only fail undefined: the rest from its value. -/
theorem agree_lift {α β γ : Type} {R : β → Mem → γ → Prop} {x : Except Err α} {m : Mem}
    {k : α × Mem → Except Err (β × Mem)} {r : Aeneas.Std.Result γ}
    (hx : ∀ e, x = .error e → Undefined e) (hk : ∀ a, x = .ok a → Agree R (k (a, m)) r) :
    Agree R ((liftM x : M α).run m >>= k) r := by
  rw [s_lift]
  cases hx' : x with
  | ok a => simpa only [except_bind_ok] using hk a hx'
  | error e => exact Or.inr (Or.inl ⟨e, rfl, hx e hx'⟩)

theorem pass_lift {α β γ σ : Type} {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
    {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat} {x : Except Err α} {m : Mem}
    {k : α × Mem → Except Err (ForInStep β × Mem)} {r : Aeneas.Std.Result γ}
    (hx : ∀ e, x = .error e → Undefined e) (hk : ∀ a, x = .ok a → Pass rf Inv μ Q bound (k (a, m)) r) :
    Pass rf Inv μ Q bound ((liftM x : M α).run m >>= k) r := by
  rw [s_lift]
  cases hx' : x with
  | ok a => simpa only [except_bind_ok] using hk a hx'
  | error e => exact pass_undef (hx e hx')

/-! The port's arithmetic that returned. -/
open Aeneas.Std in
theorem r_usub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x - y : Result (UScalar ty)) = .ok z) :
    z.val = x.val - y.val ∧ y.val ≤ x.val := by
  change UScalar.sub x y = _ at h
  unfold UScalar.sub at h
  split at h
  · simp at h
  · rename_i hlt
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    refine ⟨?_, by omega⟩
    show (BitVec.ofNat _ (x.val - y.val)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; omega)

open Aeneas.Std in
theorem r_udiv_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x / y : Result (UScalar ty)) = .ok z) :
    z.val = x.val / y.val := by
  change UScalar.div x y = _ at h
  unfold UScalar.div at h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    show (BitVec.udiv x.bv y.bv).toNat = _
    rw [BitVec.udiv_eq, BitVec.toNat_udiv]; rfl
  · simp at h

open Aeneas.Std in
theorem r_umul_ok {ty : UScalarTy} {x y z : UScalar ty} (h : (x * y : Result (UScalar ty)) = .ok z) :
    z.val = x.val * y.val := by
  rw [r_umul] at h
  split at h
  · simp at h
  · rename_i ho
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    show (x.bv * y.bv).toNat = x.bv.toNat * y.bv.toNat
    rw [BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by simpa [BitVec.umulOverflow] using ho)

open Aeneas.Std in
theorem r_ushr_ok {ty tys : UScalarTy} {x z : UScalar ty} {s : UScalar tys}
    (h : (x >>> s : Result (UScalar ty)) = .ok z) : z.bv = x.bv >>> s.val ∧ s.val < ty.numBits := by
  rw [r_shr_uu] at h
  change UScalar.shiftRight x s.val = _ at h
  unfold UScalar.shiftRight at h
  split at h
  · rename_i hs
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    exact ⟨rfl, hs⟩
  · simp at h

/-- An `int` with the bits of a `u32` below `2^31` has its value. -/
theorem toInt_of_bv {t : I32} {y : Aeneas.Std.U32} (h : t.bv = y.bv) (hy : y.val < 2 ^ 31) :
    t.toInt = y.val := by
  show t.bv.toInt = _
  rw [h, BitVec.toInt_eq_toNat_cond]
  have : y.bv.toNat = y.val := rfl
  split <;> omega

/-- `(unsigned)t` has the bits of a `u32` of the same value. -/
theorem toU_bv_of_toInt {t : I32} {y : Aeneas.Std.U32} (h : t.toInt = y.val) :
    (SInt.toU 32 t).bv = y.bv := by
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofInt 32 t.toInt).toNat = y.bv.toNat
  rw [BitVec.toNat_ofInt, h]
  have h1 := y.bv.isLt
  have h2 : y.bv.toNat = y.val := rfl
  omega

theorem fillBytes_store_at {v : List Aeneas.Std.U8} {k cap : Nat} (x : Aeneas.Std.U8)
    (hk : v.length = k) (h : k < cap) :
    write (fillBytes v cap) k #[byte x] = fillBytes (v ++ [x]) cap := by
  subst hk
  exact fillBytes_store x h

theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (h : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  rw [List.take_succ, List.getElem?_set_self h, List.take_set_of_le (Nat.le_refl n)]
  rfl

end Equiv
