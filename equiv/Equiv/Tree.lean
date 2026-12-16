import Equiv.LoopWalk
import Equiv.LoopCStr
import Equiv.Simp
import Equiv.Loop
import Equiv.Struct
import MiscRec
/-!
Tagged trees: a C struct whose enum member says which member of its union
holds the value, some members pointing to a list of such structs, against
a Rust enum with one constructor for each tag. `achates equiv` generates
the relation of each such pair (`Trees.lean` of a selection) and the
proofs of the functions that compare two trees; this file holds what they
share. `strcmp_eq`: the C model's `strcmp` and the port's on the bytes of
two C strings. `ArrayAt`: an array of elements, or a null pointer for an
empty one. `Holds`: a relation that holds to some depth of the tree.
-/
open Achates Equiv Equiv.Loop
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Equiv.Tree

/-- The difference of the first bytes where two byte lists differ, as
`strcmp` gives it; 0 when one ends first or they are equal. -/
def sdiff : List Aeneas.Std.U8 → List Aeneas.Std.U8 → Int
  | a :: xs, b :: ys => if a = b then sdiff xs ys else (a.val : Int) - b.val
  | _, _ => 0

theorem sdiff_eq {a b : Aeneas.Std.U8} (xs ys : List Aeneas.Std.U8) (h : a = b) :
    sdiff (a :: xs) (b :: ys) = sdiff xs ys := by
  simp [sdiff, h]

theorem sdiff_ne {a b : Aeneas.Std.U8} (xs ys : List Aeneas.Std.U8) (h : ¬ a = b) :
    sdiff (a :: xs) (b :: ys) = (a.val : Int) - b.val := by
  simp [sdiff, h]

theorem sdiff_bound : ∀ (A B : List Aeneas.Std.U8), -256 < sdiff A B ∧ sdiff A B < 256
  | a :: xs, b :: ys => by
    unfold sdiff
    split
    · exact sdiff_bound xs ys
    · have ha := a.hBounds; have hb := b.hBounds
      simp only [Aeneas.Std.UScalarTy.numBits] at ha hb
      constructor <;> omega
  | [], _ => by simp [sdiff]
  | _ :: _, [] => by simp [sdiff]

theorem toU8_toNat (a : Aeneas.Std.U8) : (toU8 a).toNat = a.val := by
  rfl

theorem firstDiff_map : ∀ (A B : List Aeneas.Std.U8),
    Libc.firstDiff (A.map toU8) (B.map toU8) = SInt.ofInt 32 (sdiff A B)
  | a :: xs, b :: ys => by
    simp only [List.map_cons, Libc.firstDiff, sdiff]
    by_cases h : a = b
    · subst h; simp [firstDiff_map xs ys]
    · have h' : toU8 a ≠ toU8 b := fun e => h (toU8_inj e)
      simp [h, h', toU8_toNat]
  | [], _ => by simp [Libc.firstDiff, sdiff]; rfl
  | _ :: _, [] => by simp [Libc.firstDiff, sdiff]; rfl

/-- A C string's bytes and its NUL, as the port reads them: `cat` up to the NUL. -/
theorem cs_drop (s : List Aeneas.Std.U8) (i : Nat) (hi : i ≤ (cnt s).length) :
    (cnt s ++ [0#u8]).drop i = cat s i :: (cnt s ++ [0#u8]).drop (i + 1) := by
  have hlt : i < (cnt s ++ [0#u8]).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlt]
  congr 1
  by_cases h : i < (cnt s).length
  · rw [List.getElem_append_left h, ← cnt_get s i h]
    simp [cat, List.getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le h (cnt_length_le s))]
  · have hi' : i = (cnt s).length := by omega
    subst hi'
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    by_cases hs : (cnt s).length < s.length
    · simp [cat, List.getD, List.getElem?_eq_getElem hs, cnt_end s hs]
    · exact (cat_ge (by have := cnt_length_le s; omega)).symm

theorem cat_ne_zero (s : List Aeneas.Std.U8) (i : Nat) (hi : i < (cnt s).length) :
    cat s i ≠ 0#u8 := by
  intro h
  have h1 := cnt_nz s (cnt s)[i] (List.getElem_mem hi)
  rw [← cnt_get s i hi] at h1
  simp [cat, List.getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hi (cnt_length_le s))] at h
  rw [h] at h1
  exact h1 rfl

theorem cat_zero_end (s : List Aeneas.Std.U8) (i : Nat) (hi : i ≤ (cnt s).length)
    (h : cat s i = 0#u8) : i = (cnt s).length := by
  by_contra hne
  exact cat_ne_zero s i (by omega) h

theorem hcast_u8_val (c : Aeneas.Std.U8) : (Aeneas.Std.UScalar.hcast .I32 c).val = c.val := by
  rw [Aeneas.Std.UScalar.hcast_val_eq]
  have := c.hBounds
  simp only [Aeneas.Std.UScalarTy.numBits, Aeneas.Std.IScalarTy.numBits] at *
  rw [Int.bmod_def]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  split <;> omega

/-- The port's `strncmp` loop, from an index both strings reach. -/
theorem strncmp_loop_eq (s t : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∀ k (i : Aeneas.Std.Usize), (cnt s.val).length + 1 - i.val ≤ k →
      i.val ≤ (cnt s.val).length → i.val ≤ (cnt t.val).length →
      ∃ y, rmpv_misc.clib.strncmp_loop s t Aeneas.Std.core.num.Usize.MAX i = .ok y ∧
        y.val = sdiff ((cnt s.val ++ [0#u8]).drop i.val) ((cnt t.val ++ [0#u8]).drop i.val) := by
  intro k
  induction k with
  | zero => intro i hk hs ht; omega
  | succ k ih =>
    intro i hk hs ht
    rw [rmpv_misc.clib.strncmp_loop]
    rw [cs_drop s.val i.val hs, cs_drop t.val i.val ht]
    have hsl := cnt_length_le s.val
    have htl := cnt_length_le t.val
    have hmaxs : s.val.length ≤ Aeneas.Std.Usize.max := s.property
    have hmaxt : t.val.length ≤ Aeneas.Std.Usize.max := t.property
    have hnil : ∀ (u : List Aeneas.Std.U8), (cnt u ++ [0#u8]).drop ((cnt u).length + 1) = [] := by
      intro u; simp
    by_cases hlt : i < Aeneas.Std.core.num.Usize.MAX
    · simp only [hlt, ↓reduceIte, cstr_at_eq, Aeneas.Std.bind_ok, result_bind_ok]
      by_cases hd : cat s.val i.val = cat t.val i.val
      · have hd' : (cat s.val i.val != cat t.val i.val) = false := by simp [hd]
        rw [if_neg (by rw [hd']; exact Bool.false_ne_true)]
        by_cases h0 : cat s.val i.val = 0#u8
        · have he := cat_zero_end s.val i.val hs h0
          have he' := cat_zero_end t.val i.val ht (hd ▸ h0)
          refine ⟨0#i32, by rw [if_pos h0], ?_⟩
          rw [sdiff_eq _ _ hd]
          rw [he, hnil, show (cnt s.val).length = (cnt t.val).length by omega, hnil]
          rfl
        · rw [if_neg h0]
          have his : i.val < (cnt s.val).length := by
            have := cat_zero_end s.val i.val hs; by_contra hc; exact h0 (by
              have hi : i.val = (cnt s.val).length := by omega
              rw [hi]; by_cases hh : (cnt s.val).length < s.val.length
              · simp [cat, List.getD, List.getElem?_eq_getElem hh, cnt_end s.val hh]
              · exact cat_ge (by omega))
          have hit : i.val < (cnt t.val).length := by
            by_contra hc
            have hi : i.val = (cnt t.val).length := by omega
            apply h0; rw [hd, hi]
            by_cases hh : (cnt t.val).length < t.val.length
            · simp [cat, List.getD, List.getElem?_eq_getElem hh, cnt_end t.val hh]
            · exact cat_ge (by omega)
          have h1v : (1#usize).val = 1 := rfl
          obtain ⟨j, hj, hjv⟩ := spec_exists (Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by
            rw [h1v]; simp only [Aeneas.Std.Usize.max] at *; omega))
          rw [hj]
          simp only [Aeneas.Std.bind_ok, result_bind_ok]
          obtain ⟨y, hy, hyv⟩ := ih j (by rw [hjv, h1v]; omega)
            (by rw [hjv, h1v]; omega)
            (by rw [hjv, h1v]; omega)
          refine ⟨y, hy, ?_⟩
          rw [hyv, sdiff_eq _ _ hd]
          rw [hjv, h1v]
      · have hd' : (cat s.val i.val != cat t.val i.val) = true := by simp [hd]
        rw [if_pos hd']
        simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok]
        have b1 := (cat s.val i.val).hBounds
        have b2 := (cat t.val i.val).hBounds
        obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.IScalar.sub_spec
          (x := Aeneas.Std.UScalar.hcast .I32 (cat s.val i.val))
          (y := Aeneas.Std.UScalar.hcast .I32 (cat t.val i.val))
          (by rw [hcast_u8_val, hcast_u8_val]; simp [Aeneas.Std.IScalar.min, Aeneas.Std.I32.min_def, Aeneas.Std.I32.numBits] at *; omega)
          (by rw [hcast_u8_val, hcast_u8_val]; simp [Aeneas.Std.IScalar.max, Aeneas.Std.I32.max_def, Aeneas.Std.I32.numBits] at *; omega))
        refine ⟨z, hz, ?_⟩
        rw [hzv, hcast_u8_val, hcast_u8_val, sdiff_ne _ _ hd]
    · have hi : i.val = Aeneas.Std.Usize.max := by
        have : ¬ i.val < Aeneas.Std.core.num.Usize.MAX.val := hlt
        simp [Aeneas.Std.core.num.Usize.MAX] at this
        omega
      simp only [hlt, ↓reduceIte]
      refine ⟨0#i32, rfl, ?_⟩
      have h1 : i.val = (cnt s.val).length := by omega
      have h2 : i.val = (cnt t.val).length := by omega
      rw [cat_ge (s := s.val) (by omega), cat_ge (s := t.val) (by omega)]
      rw [sdiff_eq _ _ rfl]
      rw [h1, hnil, show (cnt s.val).length = (cnt t.val).length by omega, hnil]
      rfl

/-- A Rust `i32` as the C model's `int`. -/
def cI32 (y : Aeneas.Std.I32) : Achates.I32 := ⟨y.bv⟩

theorem cI32_eq_zero (y : Aeneas.Std.I32) : (cI32 y = 0) ↔ y = 0#i32 := by
  constructor
  · intro e
    have hb : y.bv = 0#32 := congrArg SInt.bv e
    obtain ⟨bv⟩ := y
    have hb' : bv = 0#32 := hb
    subst hb'
    rfl
  · rintro rfl; rfl

theorem cI32_beq_zero (y : Aeneas.Std.I32) : (cI32 y == 0) = decide (y = 0#i32) := by
  rw [← decide_eq_decide.mpr (cI32_eq_zero y)]
  rfl

/-- `strcmp` on two C strings, against the port's `strcmp` on their slices:
the same difference of the first bytes that differ. -/
theorem strcmp_eq {m : Mem} {p q : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8}
    (hp : Region m p (s.val ++ [(⟨0⟩ : Aeneas.Std.U8)]))
    (hq : Region m q (t.val ++ [(⟨0⟩ : Aeneas.Std.U8)])) :
    ∃ y, rmpv_misc.clib.strcmp s t = .ok y ∧ (Libc.strcmp p q).run m = .ok (cI32 y, m) := by
  obtain ⟨y, hy, hyv⟩ := strncmp_loop_eq s t ((cnt s.val).length + 1) 0#usize
    (by simp) (by simp) (by simp)
  refine ⟨y, hy, ?_⟩
  obtain ⟨bp, op, -, hp_eq, -⟩ := id hp
  obtain ⟨bq, oq, -, hq_eq, -⟩ := id hq
  subst hp_eq hq_eq
  unfold Libc.strcmp
  simp only [StateT.run_bind]
  rw [run_cstr hp (fun _ _ => rfl)]
  simp only [except_bind_ok]
  rw [run_cstr hq (fun _ _ => rfl)]
  simp only [except_bind_ok, StateT.run_pure]
  have hm : ∀ (u : List Aeneas.Std.U8), (cnt u).map toU8 ++ [0] = (cnt u ++ [0#u8]).map toU8 := by
    intro u; rw [List.map_append]; rfl
  rw [hm, hm, firstDiff_map]
  have h00 : (0#usize).val = 0 := rfl
  rw [h00, List.drop_zero, List.drop_zero] at hyv
  rw [← hyv]
  show Except.ok (_, m) = _
  congr 2
  show (⟨BitVec.ofInt 32 y.bv.toInt⟩ : Achates.I32) = ⟨y.bv⟩
  rw [BitVec.ofInt_toInt]

/-- The elements of `xs`, `stride` bytes apart from `base`: the address of
each, as the C side computes it, and what `R` says of it. -/
def ElemsAt {α : Type} (R : Mem → Ptr → α → Prop) (m : Mem) (base : Ptr) (stride : Nat)
    (xs : List α) : Prop :=
  ∀ i (h : i < xs.length), ∃ e, (Ptr.add base stride (i : Int)).run m = .ok (e, m) ∧ R m e xs[i]

/-- An array member with `n` elements, or NULL when the port's vector is empty. -/
def ArrayAt {α : Type} (R : Mem → Ptr → α → Prop) (m : Mem) (base : Ptr) (stride n : Nat)
    (xs : List α) : Prop :=
  (base = .null ∧ xs = []) ∨ (xs.length = n ∧ ElemsAt R m base stride xs)

theorem ArrayAt.mono {α : Type} {R R' : Mem → Ptr → α → Prop} {m : Mem} {base : Ptr}
    {stride n : Nat} {xs : List α} (h : ArrayAt R m base stride n xs)
    (hR : ∀ e x, R m e x → R' m e x) : ArrayAt R' m base stride n xs := by
  rcases h with h | ⟨hl, he⟩
  · exact Or.inl h
  · refine Or.inr ⟨hl, fun i hi => ?_⟩
    obtain ⟨e, h1, h2⟩ := he i hi
    exact ⟨e, h1, hR _ _ h2⟩

/-- What a tree relation holds at some depth. -/
def Holds {α : Type} (R : Nat → Mem → Ptr → α → Prop) (m : Mem) (p : Ptr) (v : α) : Prop :=
  ∃ d, R d m p v

theorem bv_toInt_small (i : Int) (h0 : 0 ≤ i) (h1 : i < 2 ^ 31) :
    (BitVec.ofInt 32 i).toInt = i := by
  rw [BitVec.toInt_ofInt]
  rw [Int.bmod_def]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  split <;> omega

theorem bv_ofInt_inj (i j : Int) (hi0 : 0 ≤ i) (hi1 : i < 2 ^ 31) (hj0 : 0 ≤ j) (hj1 : j < 2 ^ 31) :
    (BitVec.ofInt 32 i = BitVec.ofInt 32 j) ↔ i = j := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [bv_toInt_small i hi0 hi1, bv_toInt_small j hj0 hj1] at this
  · rintro rfl; rfl

theorem bv_slt_small (i j : Int) (hi0 : 0 ≤ i) (hi1 : i < 2 ^ 31) (hj0 : 0 ≤ j) (hj1 : j < 2 ^ 31) :
    (BitVec.ofInt 32 i).slt (BitVec.ofInt 32 j) = decide (i < j) := by
  rw [BitVec.slt, bv_toInt_small i hi0 hi1, bv_toInt_small j hj0 hj1]

theorem bv_succ_small (i : Int) (hi0 : 0 ≤ i) (hi1 : i + 1 < 2 ^ 31) :
    (BitVec.ofInt 32 i).saddOverflow 1#32 = false ∧
      BitVec.ofInt 32 i + 1#32 = BitVec.ofInt 32 (i + 1) := by
  constructor
  · simp only [BitVec.saddOverflow, bv_toInt_small i hi0 (by omega)]
    have : (1#32).toInt = 1 := rfl
    rw [this]
    simp; omega
  · apply BitVec.eq_of_toInt_eq
    rw [bv_toInt_small (i + 1) (by omega) hi1, BitVec.toInt_add, bv_toInt_small i hi0 (by omega)]
    have : (1#32).toInt = 1 := rfl
    rw [this, Int.bmod_def, Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem run_add_null {m : Mem} {es : Nat} {i : Int} :
    ∃ e, (Ptr.add .null es i).run m = .error e ∧ Undefined e := by
  refine ⟨.ub "arithmetic on a null pointer", ?_, trivial⟩
  unfold Ptr.add Ptr.live
  rfl

theorem deref_val {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) :
    (Aeneas.Std.alloc.vec.Vec.deref v).val = v.val := by
  simp [Aeneas.Std.alloc.vec.Vec.deref]

theorem vec_index_ok {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (i : Aeneas.Std.Usize)
    (h : i.val < v.val.length) :
    Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok (v.val[i.val]'h) := by
  rw [Aeneas.Std.alloc.vec.Vec.index_slice_index]
  obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec v i h)
  rw [hz, hzv]


theorem fmt_lit {fmt : I32} {k : Nat} (h : fmt.toInt = k) (hk : k < 2 ^ 31) :
    fmt = (OfNat.ofNat k : I32) := by
  cases fmt
  show _ = SInt.ofInt 32 k
  simp only [SInt.ofInt, SInt.mk.injEq]
  apply BitVec.eq_of_toInt_eq
  rw [Equiv.Tree.bv_toInt_small _ (by omega) (by omega)]
  exact h

theorem agree_ok_eq {m : Mem} {cb rb : Bool} (h : rb = cb) :
    Agree (fun r m' y => m' = m ∧ y = r) (.ok (cb, m)) (.ok rb) :=
  Or.inl ⟨cb, m, rfl, rb, rfl, rfl, h⟩

theorem i32_bv_ne_zero {y : Aeneas.Std.I32} (h : ¬ y = 0#i32) : ¬ y.bv = 0#32 := by
  intro hb; apply h
  obtain ⟨bv⟩ := y
  have : bv = 0#32 := hb
  subst this; rfl

/-! ## A memory that keeps the blocks

A tree's relation holds in a memory that keeps every block of the one it
held in (`CStr.Kept`), as after a call that only made blocks: the stack
slot `node_map_bget` copies its key to. Each fact of the relation has its
lemma here; `Rel_<tag>.kept` (`Trees.lean`) puts them together by
induction over the depth. -/

theorem kept_some {m m' : Mem} (hk : CStr.Kept m.blocks m'.blocks) {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) : m'.blocks[b]? = some blk :=
  (hk b (Array.getElem?_eq_some_iff.mp hb).1).trans hb

theorem kept_add {m m' m0 : Mem} (hk : CStr.Kept m.blocks m'.blocks) {p q : Ptr} {es : Nat}
    {i : Int} (h : (Ptr.add p es i).run m = .ok (q, m0)) : (Ptr.add p es i).run m' = .ok (q, m') := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  refine s_add ?_
  unfold AddOk at hok ⊢
  split at hok
  · rename_i blk hb; rw [kept_some hk hb]; exact hok
  · exact hok.elim

theorem kept_accessOk {m m' : Mem} (hk : CStr.Kept m.blocks m'.blocks) {b : Nat} {off : Int}
    {n al : Nat} {w : Bool} (h : AccessOk m b off n al w) : AccessOk m' b off n al w := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb; rw [kept_some hk hb]; exact h
  · exact h.elim

theorem kept_load {α : Type} [CVal α] {m m' m0 : Mem} (hk : CStr.Kept m.blocks m'.blocks)
    {b : Nat} {off : Int} {x : α} (h : (Mem.load α (.obj b off)).run m = .ok (x, m0)) :
    (Mem.load α (.obj b off)).run m' = .ok (x, m') := by
  have hok : AccessOk m b off (CVal.size α) (CVal.align α) false := by
    by_contra hn
    unfold Mem.load at h
    simp only [StateT.run, bind, StateT.bind] at h
    have := run_loadBytes_if m b off (CVal.size α) (CVal.align α)
    simp only [StateT.run, hn, ite_false] at this
    rw [this] at h
    cases h
  have hblk : blockOf m' b = blockOf m b := by
    unfold AccessOk at hok
    split at hok
    · rename_i blk hb; rw [blockOf_eq hb, blockOf_eq (kept_some hk hb)]
    · exact hok.elim
  rw [s_load hok] at h
  rw [s_load (kept_accessOk hk hok), hblk]
  revert h
  cases CVal.decode (α := α) ((blockOf m b).data.extract off.toNat (off.toNat + CVal.size α)) <;>
    simp (config := { contextual := true })

theorem kept_fieldIs {α : Type} [CVal α] {m m' : Mem} (hk : CStr.Kept m.blocks m'.blocks)
    {p : Ptr} {o : Int} {x : α} (h : FieldIs m p o α x) : FieldIs m' p o α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  exact ⟨_, kept_add hk hq, kept_load hk hl⟩

theorem kept_cStrField {m m' : Mem} (hk : CStr.Kept m.blocks m'.blocks) {p : Ptr} {o : Int}
    {s : List Aeneas.Std.U8} (h : CStrField m p o s) : CStrField m' p o s := by
  obtain ⟨q, hq, hr⟩ := h
  exact ⟨q, kept_fieldIs hk hq, region_frame hr hk⟩

theorem kept_bstrField {m m' : Mem} (hk : CStr.Kept m.blocks m'.blocks) {p : Ptr} {o : Int}
    {s : List Aeneas.Std.U8} (h : BstrField m p o s) : BstrField m' p o s := by
  obtain ⟨q, hq, hl, ha⟩ := h
  refine ⟨q, kept_fieldIs hk hq, kept_fieldIs hk hl, ?_⟩
  rcases ha with ha | ha
  · exact .inl ha
  · exact .inr (region_frame ha hk)

theorem kept_arrayAt {α : Type} {R R' : Mem → Ptr → α → Prop} {m m' : Mem}
    (hk : CStr.Kept m.blocks m'.blocks) {base : Ptr} {stride n : Nat} {xs : List α}
    (hR : ∀ e x, R m e x → R' m' e x) (h : ArrayAt R m base stride n xs) :
    ArrayAt R' m' base stride n xs := by
  rcases h with h | ⟨hl, he⟩
  · exact Or.inl h
  · refine Or.inr ⟨hl, fun i hi => ?_⟩
    obtain ⟨e, h1, h2⟩ := he i hi
    exact ⟨e, kept_add hk h1, hR _ _ h2⟩

end Equiv.Tree

/-- Evaluates the C side of a tree comparison, with the facts `xs`. -/
macro "tree_eval" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {decide := true}) only [equiv_unfold, StateT.run_bind, except_bind_ok, ↓reduceIte,
    Nat.reduceLeDiff, Bool.or_false, Bool.false_or, Bool.or_true, Nat.le_eq, Nat.not_succ_le_zero, $xs,*])

/-- Evaluates the Rust side of a tree comparison, with its constants `xs`. -/
macro "tree_rust" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {decide := true}) only [Aeneas.Std.massert, equiv_unfold, Aeneas.Std.lift,
    ↓reduceIte, Aeneas.Std.core.cmp.impls.PartialEqI32.eq,
    Aeneas.Std.core.cmp.impls.PartialEqI64.eq, Aeneas.Std.bind_ok, $xs,*])

/-- Closes a tree comparison once both sides gave a truth value. -/
macro "tree_close" : tactic => `(tactic| first
  | done
  | (apply Equiv.Tree.agree_ok_eq; first | rfl | (split <;> simp_all))
  | (simp only [true_and]; first | rfl | (split <;> simp_all) | simp_all))

