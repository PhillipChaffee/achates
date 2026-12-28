import Equiv.Tags
import Equiv.SimListed
import Equiv.SimHandOn
import Equiv.Closing
import Equiv.IcyPort
import StreamRec

/-!
# The steps of a function that sets a tag

The state of a function that has a `struct mp_tags` of its caller's or one
it made (`Equiv/Tags.lean`), between two steps of the C side: its locals,
and the world `Owns`.

* `Holds m ρ t v`: the struct in block `t` is the port's `v`.
* `Changed m ρ t v M`: `M` is `m` after steps that made the struct `v`.
* `Outside ρ v`: the bytes of the `struct bstr` value `v` lie in no part of
  the map, so that no step that changes the map changes or frees them.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Tags

/-- The lists of a map whose places all hold a string. -/
def lists (ks vs : List Str) : Bool → List (Option Str) :=
  fun s => if s then vs.map some else ks.map some

/-- The count of a map with the names `ks`. -/
def count (ks : List Str) : I32 := SInt.ofInt 32 ks.length

/-- The `struct mp_tags` in block `t` is the port's `v`: as many values as
names, each a C string in an allocation of its own (`TagsAt`). -/
def Holds (m : Mem) (ρ : Nat → Option Role) (t : Nat) (v : rmpv_stream.tags.MpTags) : Prop :=
  v.values.val.length = v.keys.val.length ∧
    TagsAt ρ m t (count v.keys.val) (lists v.keys.val v.values.val)

/-- `M` is `m` but for the parts of the map, which is `v` now (`Owns`). -/
def Changed (m : Mem) (ρ : Nat → Option Role) (t : Nat) (v : rmpv_stream.tags.MpTags) (M : Mem) :
    Prop :=
  v.values.val.length = v.keys.val.length ∧
    Owns m ρ [] 0 t (count v.keys.val) (lists v.keys.val v.values.val) M

/-- The bytes of `v` lie in no part of the map. -/
def Outside (ρ : Nat → Option Role) (v : Agg) : Prop :=
  ∀ b o, Agg.get Ptr v 0 = .ok (.obj b o) → ρ b = none

section
variable {m M M' : Mem} {ρ : Nat → Option Role} {E : List Nat} {n t : Nat} {q q' : I32} {s : Bool} {i : Nat}
  {xs xs' : Bool → List (Option Str)} {fr : List Slot} {x : Str}

theorem Owns.modify (h : Owns m ρ E n t q xs M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Owns m ρ E n t q xs { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine h.locals (by simp only [Array.size_modify]) (fun i hi => ?_) (fun i blk' h1 h2 hb hl => ?_)
    (Nat.le_refl _)
  · rw [Array.getElem?_modify, if_neg (by omega)]
  · rw [Array.getElem?_modify] at hb
    split at hb
    · rename_i e
      subst e
      cases hm : M.blocks[m.blocks.size + j]? with
      | none => rw [hm] at hb; cases hb
      | some blk =>
        rw [hm] at hb
        simp only [Option.map_some, Option.some.injEq] at hb
        subst hb
        have e := hd blk hm
        exact ⟨rfl, blk, rfl, by rw [← e]; exact hl, by
          have := congrArg Block.parent e
          exact this.symm⟩
    · exact ⟨rfl, blk', hb, hl, rfl⟩

/-- The state once the locals are made, for a map the caller has. -/
theorem _root_.Equiv.St.owning (hS : St (Pristine m n) m.blocks.size fr M) (hn : fr.length = n)
    (hT : TagsAt ρ m t q xs) (hm : ParentsIn m) : St (Owns m ρ [] n t q xs) m.blocks.size fr M := by
  have hW := hS.world
  have hρ : ∀ i, ρ i ≠ none → i < m.blocks.size := fun i hi => by
    cases e : ρ i with
    | none => exact absurd e hi
    | some r => exact (hT.own i r e).lt
  refine ⟨⟨ρ, by rw [hW.size], fun i hi _ => hW.old i hi, fun _ _ h => h, fun j hj => ?_,
    fun i blk hi hb _ => ?_, hS.parents hm, hT.keep (fun i hi => hW.old i (hρ i hi))
      (fun i blk p hb hl hp => ?_), fun blk blk0 h1 h2 => by
        rw [hW.old t (Array.getElem?_eq_some_iff.mp h2).1, h2] at h1
        cases h1
        rfl⟩, hS.slots, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · by_contra e
    have := hρ _ e
    omega
  · rcases hi with hi | hi
    · have := (Array.getElem?_eq_some_iff.mp hb).1
      rw [hW.size] at this
      omega
    · exact .inl hi
  · by_cases e : i < m.blocks.size
    · exact hT.kids' i blk p ((hW.old i e).symm.trans hb) hl hp
    · rw [hW.bare i blk (by omega) hb] at hp
      cases hp

/-- The state after a step that changed the map and no local. -/
theorem _root_.Equiv.St.owned (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hW : Owns m ρ E n t q' xs' M')
    (hl : ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]?) :
    St (Owns m ρ E n t q' xs') m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    rw [hl j (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)]
    exact hS.slots j s hj, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩

/-- The state after a callee that left the memory as it was. -/
theorem _root_.Equiv.St.owned_same (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M)
    (hn : fr.length = n) (hU : Unchanged M M') : St (Owns m ρ E n t q xs) m.blocks.size fr M' := by
  obtain ⟨ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := hS.world
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]
  have hinv : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → blk.live = true →
      M.blocks[i]? = some blk := fun i blk hb hl => by
    by_cases e : i < M.blocks.size
    · exact (hold i e).symm.trans hb
    · obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hb
      have := hU.2.2 i hi (by omega)
      rw [he, hl] at this
      cases this
  refine hS.owned hn ⟨ρ', Nat.le_trans h1 hU.1, fun i hi h0 => (hold i (by omega)).trans (h2 i hi h0),
    h3, h4, fun i blk hi hb hl => h5 i blk hi (hinv i blk hb hl) hl, h6.unchanged hU,
    h7.keep (fun i hi => hold i ?_) (fun i blk p hb hl hp => h7.kids' i blk p (hinv i blk hb hl) hl hp),
    fun blk blk0 g1 g2 => h8 blk blk0 ((hold t (h7.own t _ h7.root).lt).symm.trans g1) g2⟩
    fun j hj => hold _ (by omega)
  cases e : ρ' i with
  | none => exact absurd e hi
  | some r => exact (h7.own i r e).lt

/-- Bytes outside the map are as they were. -/
theorem _root_.Equiv.St.outside (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) {v : Agg}
    {w : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v w) (ho : Outside ρ v) : IsBstr M v w := by
  obtain ⟨hsz, p, hp, hl, b, o, blk, rfl, hb, rest⟩ := h
  exact ⟨hsz, _, hp, hl, b, o, blk, rfl,
    (hS.world.old (Array.getElem?_eq_some_iff.mp hb).1 (ho b o hp)).trans hb, rest⟩

/-- The count, read. -/
theorem _root_.Equiv.St.tag_count (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) :
    (Ptr.add (.obj t 0) 1 16).run M = .ok (.obj t (16 : Nat), M) ∧
      (Mem.load I32 (.obj t (16 : Nat))).run M = .ok (q, M) := by
  obtain ⟨ρ', -, -, -, -, -, -, h7, -⟩ := hS.world
  have := Tree.FieldIs.runs h7.num
  rw [Int.zero_add] at this
  exact this

/-- A key of the map, read as the C side reads it. -/
theorem _root_.Equiv.St.tag_key (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M)
    (hi : (xs false)[i]? = some (some x)) : ∃ b c, (Mem.load Ptr (.obj t 0)).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj b ((8 * i : Nat) : Int))).run M = .ok (.obj c 0, M) ∧
      IsCStr M (.obj c 0) (Aeneas.Std.alloc.vec.Vec.deref x) := by
  obtain ⟨b, c, h1, h2, h3, h4⟩ := hS.world.elem hi
  exact ⟨b, c, (Tree.FieldIs.runs h1).2, h2, h3, cstr_deref h4⟩

/-- A value of the map freed, by the steps of the C side. -/
theorem _root_.Equiv.St.tag_free (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hi : (xs true)[i]? = some (some x)) : ∃ b c M',
      (Mem.load Ptr (.obj t (8 : Nat))).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj b ((8 * i : Nat) : Int))).run M = .ok (.obj c 0, M) ∧
      (Talloc.ta_free (.obj c 0)).run M = .ok ((), M') ∧
      St (Owns m ρ E n t q (put xs true ((xs true).set i none))) m.blocks.size fr M' := by
  obtain ⟨b, c, M', h1, h2, h3, h4, h5⟩ := hS.world.free hi
  obtain ⟨b', k1, k2, -⟩ := hS.world.slot (List.getElem?_eq_some_iff.mp hi).1
  have e1 := (Tree.FieldIs.runs h1).2
  have e2 := (Tree.FieldIs.runs k1).2
  rw [e1] at e2
  cases e2
  have e3 := (Tree.FieldIs.runs h2).2
  rw [Int.zero_add] at e1 e3
  exact ⟨b, c, M', e1, k2, e3, h3, hS.owned hn h4 h5⟩

/-- A string made and put at a place of an array, by the steps of the C side. -/
theorem _root_.Equiv.St.tag_slot (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hi : i < (xs s).length) : ∃ b, (Mem.load Ptr (.obj t (off s))).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      ∀ r M1 x, NewStr M M1 (some t) r x → ∃ M',
        (Mem.store (.obj b ((8 * i : Nat) : Int)) r).run M1 = .ok ((), M') ∧
        St (Owns m ρ E n t q (put xs s ((xs s).set i (some x)))) m.blocks.size fr M' := by
  obtain ⟨b, h1, h2, h3⟩ := hS.world.slot hi
  have e1 := (Tree.FieldIs.runs h1).2
  rw [Int.zero_add] at e1
  refine ⟨b, e1, h2, fun r M1 x h => ?_⟩
  obtain ⟨M', g1, g2, g3⟩ := h3 r M1 x h
  exact ⟨M', g1, hS.owned hn g2 g3⟩

/-- An array given one more place, by the steps of the C side. -/
theorem _root_.Equiv.St.tag_grow (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (s : Bool) {size : U64} (hlen : (xs s).length < allocBound)
    (hs : size.toNat = 8 * ((xs s).length + 1)) : ∃ p b M1 M',
      (Mem.load Ptr (.obj t (off s))).run M = .ok (p, M) ∧
      (Talloc.ta_xrealloc_size (.obj t 0) p size).run M = .ok (.obj b 0, M1) ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj b 0) loc).run M1 = .ok (.obj b 0, M1)) ∧
      (Mem.store (.obj t (off s)) (Ptr.obj b 0)).run M1 = .ok ((), M') ∧
      St (Owns m ρ E n t q (put xs s (xs s ++ [none]))) m.blocks.size fr M' := by
  obtain ⟨p, b, M1, M', h1, h2, h3, -, h5, h6, h7⟩ := hS.world.resize hlen hs
  have e1 := (Tree.FieldIs.runs h1).2
  rw [Int.zero_add] at e1
  exact ⟨p, b, M1, M', e1, h2, h3, h5, hS.owned hn h6 h7⟩

/-- The count stored. -/
theorem _root_.Equiv.St.tag_put_count (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M)
    (hn : fr.length = n) (q' : I32) : ∃ M', (Mem.store (.obj t (16 : Nat)) q').run M = .ok ((), M') ∧
      St (Owns m ρ E n t q' xs) m.blocks.size fr M' := by
  obtain ⟨M', h1, h2, h3⟩ := hS.world.count q'
  exact ⟨M', h1, hS.owned hn h2 h3⟩

/-- The struct, for a string made under it. -/
theorem _root_.Equiv.St.tag_parent (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) :
    TallocParent M (.obj t 0) := by
  obtain ⟨ρ', -, -, -, -, -, -, h7, -⟩ := hS.world
  exact (h7.own t _ h7.root).parent

/-- The static objects are as they were. -/
theorem _root_.Equiv.St.tag_statics (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M)
    {init : Achates.M Unit} (h : StaticsReady init m)
    (hs : ∀ b, ρ b ≠ none → NotStatic init (.obj b 0)) : StaticsReady init M := by
  obtain ⟨m0, h0, h1, h2⟩ := h
  have hle : m.blocks.size ≤ M.blocks.size := by
    obtain ⟨ρ', h, -⟩ := hS.world
    omega
  refine ⟨m0, h0, Nat.le_trans h1 hle, fun i hi => ?_⟩
  rw [hS.world.old (Nat.lt_of_lt_of_le hi h1), h2 i hi]
  by_contra e
  have := hs i e m0 h0 i 0 rfl
  omega

/-- The address of the values' array in the struct. -/
theorem _root_.Equiv.St.tag_values (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M) :
    (Ptr.add (.obj t 0) 1 8).run M = .ok (.obj t (8 : Nat), M) := by
  obtain ⟨ρ', -, -, -, -, -, -, h7, -⟩ := hS.world
  have : ∃ p, FieldIs M (.obj t 0) (off true) Ptr p := by
    rcases h7.arr true with ⟨-, h, -⟩ | ⟨b, -, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨p, h⟩ := this
  have := (Tree.FieldIs.runs h).1
  rw [Int.zero_add] at this
  exact this

/-- The end of the function's body. -/
theorem _root_.Equiv.St.left_owned {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Owns m ρ E n t q xs) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Owns m ρ E 0 t q xs M' → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  refine ⟨y, hr, M', hrun, h M' (hS.world.locals hsz (fun i hi => ?_) (fun i blk' h1 h2 hb hl => ?_)
    (Nat.zero_le _))⟩
  · rw [hget, if_neg (by omega)]
  · rw [hget, if_pos ⟨h1, h2⟩] at hb
    cases hm : M.blocks[i]? with
    | none => rw [hm] at hb; cases hb
    | some blk =>
      rw [hm] at hb
      cases hb
      cases hl
end

/-! ## The lists -/

section
variable {ks vs : List Str} {i : Nat} {x k v : Str}

theorem lists_get (ks vs : List Str) (s : Bool) (i : Nat) :
    (lists ks vs s)[i]? = ((if s then vs else ks)[i]?).map some := by
  cases s <;> simp [lists]

theorem lists_len (s : Bool) : (lists ks vs s).length = (if s then vs else ks).length := by
  cases s <;> simp [lists]

/-- A value freed and made again. -/
theorem put_value (h : i < vs.length) :
    put (put (lists ks vs) true ((lists ks vs true).set i none)) true
      (((lists ks vs true).set i none).set i (some x)) = lists ks (vs.set i x) := by
  funext s
  cases s
  · simp [put, lists]
  · simp [put, lists]

/-- Both arrays grown by one place, and the two strings put there. -/
theorem put_pair (h : vs.length = ks.length) :
    put (put (put (put (lists ks vs) false (lists ks vs false ++ [none])) true
      (lists ks vs true ++ [none])) false ((lists ks vs false ++ [none]).set ks.length (some k))) true
      ((lists ks vs true ++ [none]).set ks.length (some v)) = lists (ks ++ [k]) (vs ++ [v]) := by
  funext s
  cases s
  · simp [put, lists]
  · simp [put, lists, ← h]
end

/-! ## The count -/

theorem count_int {ks : List Str} (h : ks.length < allocBound) : (count ks).toInt = ks.length := by
  unfold allocBound at h
  simp only [count, SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
  omega

theorem count_test {ks : List Str} (h : ks.length < allocBound) {n0 : I32} {n : Nat}
    (hn : n0.toInt = n) : (!decide (n0 < count ks)) = true ↔ ¬ n < ks.length := by
  have : (n0 < count ks) ↔ n < ks.length := by
    show n0.toInt < (count ks).toInt ↔ _
    rw [hn, count_int h]
    omega
  simp only [this, Bool.not_eq_true', decide_eq_false_iff_not]

theorem count_succ {n0 : I32} {n : Nat} (hn : n0.toInt = n) (h : n < allocBound) :
    ∃ n1, SInt.add n0 1 = .ok n1 ∧ n1.toInt = ((n + 1 : Nat) : Int) := by
  unfold allocBound at h
  have h1 : (1 : I32).toInt = 1 := rfl
  refine ⟨SInt.ofInt 32 (n0.toInt + 1), ?_, ?_⟩
  · simp only [SInt.add, SInt.checked, h1]
    rw [if_pos (by omega)]
    rfl
  · simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod] at hn ⊢
    omega

theorem i32_zero (r : I32) : (r == 0) = true ↔ i32 r = 0#i32 := by
  have := i32_ne_zero_test r
  constructor
  · intro h
    rw [beq_iff_eq.mp h]
    rfl
  · intro h
    by_contra hc
    exact absurd h (bne_iff_ne.mp (this.mp (by simpa using hc)))

theorem count_push {ks : List Str} {k : Str} (h : ks.length < allocBound) :
    SInt.add (count ks) 1 = .ok (count (ks ++ [k])) := by
  have h1 : (1 : I32).toInt = 1 := rfl
  have h2 := count_int h
  unfold allocBound at h
  simp only [SInt.add, SInt.checked, h1, h2]
  rw [if_pos (by omega)]
  simp only [count, List.length_append, List.length_singleton]
  rfl

/-- `ta_calc_array_size` for one pointer more than the count. -/
theorem count_size {ks : List Str} (h : ks.length < allocBound) : ∃ size : U64,
    size.toNat = 8 * (ks.length + 1) ∧ ∀ n1, SInt.add (count ks) 1 = .ok n1 → ∀ M,
      (Talloc.ta_calc_array_size 8 (SInt.toU 64 n1)).run M = .ok (size, M) := by
  have hc := count_int h
  unfold allocBound at h
  have e1 : (SInt.toU 64 (SInt.ofInt 32 ((ks.length : Int) + 1))).toNat = ks.length + 1 := by
    have e : (SInt.ofInt 32 ((ks.length : Int) + 1)).toInt = (ks.length + 1 : Nat) := by
      simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
      omega
    simp only [SInt.toU, e, UInt.ofInt, UInt.toNat, BitVec.toNat_ofInt]
    omega
  refine ⟨8 * SInt.toU 64 (SInt.ofInt 32 ((ks.length : Int) + 1)), ?_, fun n1 hn M => ?_⟩
  · show ((8 : U64).bv * _).toNat = _
    rw [BitVec.toNat_mul]
    have : (SInt.toU 64 (SInt.ofInt 32 ((ks.length : Int) + 1))).bv.toNat = ks.length + 1 := e1
    rw [this]
    have : (8 : U64).bv.toNat = 8 := rfl
    rw [this]
    omega
  · have hn1 : n1 = SInt.ofInt 32 ((ks.length : Int) + 1) := by
      have h1 : (1 : I32).toInt = 1 := rfl
      simp only [SInt.add, SInt.checked, h1, hc] at hn
      rw [if_pos (by omega)] at hn
      exact (Except.ok.inj hn).symm
    subst hn1
    unfold Talloc.ta_calc_array_size
    have h8 : (8 : U64).toNat = 8 := rfl
    simp only [h8, e1]
    rw [if_neg (by omega), if_neg (by omega)]
    rfl

/-! ## The port -/

section
open Aeneas.Std rmpv_stream
variable {v : tags.MpTags} {key value : Slice Aeneas.Std.U8} {n : Usize}

/-- The value put in the place of key `n`. -/
def setAt (v : tags.MpTags) (n : Usize) (x : Str) : tags.MpTags := { v with values := v.values.set n x }

/-- `&mut v[n]` of the port, below the vector's length: the element, and the
vector with another in its place. -/
theorem vec_index_mut {V : Type} (v : Aeneas.Std.alloc.vec.Vec V) (n : Aeneas.Std.Usize)
    (h : n.val < v.val.length) :
    Aeneas.Std.alloc.vec.Vec.index_mut (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice V) v n =
      .ok (v.val[n.val], v.set n) := by
  rw [Aeneas.Std.alloc.vec.Vec.index_mut_slice_index]
  unfold Aeneas.Std.alloc.vec.Vec.index_mut_usize Aeneas.Std.alloc.vec.Vec.index_usize
  rw [Aeneas.Std.alloc.vec.Vec.getElem?_Nat_eq, List.getElem?_eq_getElem h]
  exact result_bind_ok _ _

/-- A round of the port's loop: the key at `n` compared. -/
theorem loop_round (hn : n.val < v.keys.val.length) (hv : v.values.val.length = v.keys.val.length)
    (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ tags.mp_tags_set_bstr_loop v key value n = (do
      let c ← rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 key (v.keys.val[n.val]'hn).deref
      if c = 0#i32 then do
        let x ← rmpv_stream.rmpv_misc.bstr.bstrto0 value
        .ok ((setAt v n x).keys, (setAt v n x).values)
      else tags.mp_tags_set_bstr_loop v key value n1) := by
  have hb : n.val + (1#usize : Usize).val ≤ Usize.max := by
    unfold allocBound at hs
    scalar_tac
  obtain ⟨n1, h1, h2⟩ := IcyPort.usize_add hb
  refine ⟨n1, h2, ?_⟩
  rw [tags.mp_tags_set_bstr_loop.eq_def]
  have hlt : n < alloc.vec.Vec.len v.keys := by scalar_tac
  simp only [hlt, if_true]
  rw [Tree.vec_index_ok v.keys n hn, vec_index_mut v.values n (by omega), h1]
  refine (result_bind_ok _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun c => ?_))
  split
  · refine congrArg (Aeneas.Std.bind _) (funext fun x => ?_)
    exact (result_bind_ok _ _)
  · exact (result_bind_ok _ _)

/-- The port's loop past the last key: the pair pushed. -/
theorem loop_last (hn : n.val = v.keys.val.length) :
    tags.mp_tags_set_bstr_loop v key value n = (do
      let k ← rmpv_stream.rmpv_misc.bstr.bstrto0 key
      let ks ← alloc.vec.Vec.push v.keys k
      let x ← rmpv_stream.rmpv_misc.bstr.bstrto0 value
      let vs ← alloc.vec.Vec.push v.values x
      .ok (ks, vs)) := by
  rw [tags.mp_tags_set_bstr_loop.eq_def]
  have hlt : ¬ n < alloc.vec.Vec.len v.keys := by scalar_tac
  simp only [hlt, if_false]

/-- What the port makes of its loop's result. -/
def out (p : alloc.vec.Vec Str × alloc.vec.Vec Str) : Result tags.MpTags :=
  .ok { keys := p.1, values := p.2 }

/-- The pair pushed. -/
def pushes (v : tags.MpTags) (key value : Slice Aeneas.Std.U8) : Result tags.MpTags := do
  let k ← rmpv_stream.rmpv_misc.bstr.bstrto0 key
  let ks ← alloc.vec.Vec.push v.keys k
  let x ← rmpv_stream.rmpv_misc.bstr.bstrto0 value
  let vs ← alloc.vec.Vec.push v.values x
  .ok { keys := ks, values := vs }

theorem set_eq : tags.mp_tags_set_bstr v key value =
    (tags.mp_tags_set_bstr_loop v key value 0#usize >>= out) := rfl

theorem round_eq (hn : n.val < v.keys.val.length) (hv : v.values.val.length = v.keys.val.length)
    (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ (tags.mp_tags_set_bstr_loop v key value n >>= out) =
      (rmpv_stream.rmpv_misc.bstr.bstrcasecmp0 key (v.keys.val[n.val]'hn).deref >>= fun c =>
        if c = 0#i32 then rmpv_stream.rmpv_misc.bstr.bstrto0 value >>= fun x => .ok (setAt v n x)
        else tags.mp_tags_set_bstr_loop v key value n1 >>= out) := by
  obtain ⟨n1, h1, h2⟩ := loop_round (key := key) (value := value) hn hv hs
  refine ⟨n1, h1, ?_⟩
  rw [h2]
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun c => ?_))
  split
  · exact (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun x => Aeneas.Std.bind_ok _ _))
  · rfl

theorem last_eq (hn : n.val = v.keys.val.length) :
    (tags.mp_tags_set_bstr_loop v key value n >>= out) = pushes v key value := by
  rw [loop_last hn]
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun k => ?_))
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun ks => ?_))
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun x => ?_))
  exact (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun x => Aeneas.Std.bind_ok _ _))

theorem setAt_len {x : Str} : (setAt v n x).values.val.length = v.values.val.length := by
  simp [setAt]
theorem setAt_vals {x : Str} : (setAt v n x).values.val = v.values.val.set n.val x := by
  simp [setAt]

theorem push_eq {α : Type} (l : alloc.vec.Vec α) (x : α) (h : l.val.length < allocBound) :
    ∃ l', alloc.vec.Vec.push l x = .ok l' ∧ l'.val = l.val ++ [x] := by
  obtain ⟨z, h1, h2⟩ := spec_exists (alloc.vec.Vec.push_spec l x (by
    unfold allocBound at h; scalar_tac))
  exact ⟨z, h1, h2⟩
end

end Equiv.Tags

namespace Equiv
/-- A pure step of the C side. -/
theorem run_lifted {α : Type} {x : Except Err α} {a : α} (h : x = .ok a) (M : Mem) :
    (liftM x : Achates.M α).run M = .ok (a, M) := by
  subst h
  rfl

section
variable {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}

/-- A `do .. while (0)` of the C side alone, whose round leaves what `Q` says. -/
theorem Sim.do_once (Q : β → Mem → Prop) {body : Nat → Unit → β → M (ForInStep β)}
    {k : Nat → β → M α} {b : β}
    (hbody : Sim (fun x m' _ => ∃ b', x = .done b' ∧ Q b' m') (fun f => body f () b) m r)
    (hk : ∀ b m', Q b m' → Sim P (fun f => k f b) m' r) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m r := by
  refine Sim.loop_alone (σ := Unit) (fun b' m' _ => b' = b ∧ m' = m) (fun _ => 0) (fun b m' _ => Q b m')
    (s := ()) ⟨rfl, rfl⟩ ?_ hk
  rintro _ _ - ⟨rfl, rfl⟩
  refine Sim.mono hbody ?_
  rintro _ _ ⟨b', rfl, h⟩
  exact h
end
end Equiv

open Lean Elab Tactic Meta Equiv.SimTactic in
/-- The C side with its next operation at its head, out of the binds it is
nested in. -/
elab (name := simHeadBinds) "sim_head" : tactic => do
  simNorm
  for _ in [0:8] do
    let some x ← nextOp | return
    match x.getAppFn.constName? with
    | some ``Bind.bind => evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
    | some ``Pure.pure => evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
    | _ => return
    simNorm

/-- The C side's next operation, by what its run gives. -/
macro "sim_by " h:term : tactic => `(tactic| (refine Equiv.Sim.step $h ?_; sim_head))
