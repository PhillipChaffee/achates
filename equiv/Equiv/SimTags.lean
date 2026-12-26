import Equiv.Tags
import Equiv.SimListed
import Equiv.SimHandOn
import StreamRec

/-!
# The steps of a function that sets a tag

The state of a function that has a `struct mp_tags` of its caller's or one
it made (`Equiv/Tags.lean`), between two steps of the C side: its locals,
and the world `Owns`.

* `Holds m ρ t v`: the struct in block `t` is the port's `v`.
* `Changed m ρ n t v M`: `M` is `m` after steps that made the struct `v`.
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
def Changed (m : Mem) (ρ : Nat → Option Role) (n t : Nat) (v : rmpv_stream.tags.MpTags) (M : Mem) :
    Prop :=
  v.values.val.length = v.keys.val.length ∧
    Owns m ρ n t (count v.keys.val) (lists v.keys.val v.values.val) M

/-- The bytes of `v` lie in no part of the map. -/
def Outside (ρ : Nat → Option Role) (v : Agg) : Prop :=
  ∀ b o, Agg.get Ptr v 0 = .ok (.obj b o) → ρ b = none

section
variable {m M M' : Mem} {ρ : Nat → Option Role} {n t : Nat} {q q' : I32} {s : Bool} {i : Nat}
  {xs xs' : Bool → List (Option Str)} {fr : List Slot} {x : Str}

theorem Owns.modify (h : Owns m ρ n t q xs M) {j : Nat} (hj : j < n) {f : Block → Block}
    (hd : ∀ blk, M.blocks[m.blocks.size + j]? = some blk → { f blk with data := blk.data } = blk) :
    Owns m ρ n t q xs { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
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
    (hT : TagsAt ρ m t q xs) (hm : ParentsIn m) : St (Owns m ρ n t q xs) m.blocks.size fr M := by
  have hW := hS.world
  have hρ : ∀ i, ρ i ≠ none → i < m.blocks.size := fun i hi => by
    cases e : ρ i with
    | none => exact absurd e hi
    | some r => exact (hT.own i r e).lt
  refine ⟨⟨ρ, by rw [hW.size], fun i hi _ => hW.old i hi, fun _ _ h => h, fun j hj => ?_,
    fun i blk hi hb _ => ?_, hS.parents hm, hT.keep (fun i hi => hW.old i (hρ i hi))
      fun i blk p hb hl hp => ?_⟩, hS.slots, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩
  · by_contra e
    have := hρ _ e
    omega
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    rw [hW.size] at this
    omega
  · by_cases e : i < m.blocks.size
    · exact hT.kids' i blk p ((hW.old i e).symm.trans hb) hl hp
    · rw [hW.bare i blk (by omega) hb] at hp
      cases hp

/-- The state after a step that changed the map and no local. -/
theorem _root_.Equiv.St.owned (hS : St (Owns m ρ n t q xs) m.blocks.size fr M) (hn : fr.length = n)
    (hW : Owns m ρ n t q' xs' M')
    (hl : ∀ j, j < n → M'.blocks[m.blocks.size + j]? = M.blocks[m.blocks.size + j]?) :
    St (Owns m ρ n t q' xs') m.blocks.size fr M' :=
  ⟨hW, fun j s hj => by
    rw [hl j (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)]
    exact hS.slots j s hj, fun _ _ f hj hd hW => hW.modify (hn ▸ hj) hd⟩

/-- The state after a callee that left the memory as it was. -/
theorem _root_.Equiv.St.owned_same (hS : St (Owns m ρ n t q xs) m.blocks.size fr M)
    (hn : fr.length = n) (hU : Unchanged M M') : St (Owns m ρ n t q xs) m.blocks.size fr M' := by
  obtain ⟨ρ', h1, h2, h3, h4, h5, h6, h7⟩ := hS.world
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
    h7.keep (fun i hi => hold i ?_) fun i blk p hb hl hp => h7.kids' i blk p (hinv i blk hb hl) hl hp⟩
    fun j hj => hold _ (by omega)
  cases e : ρ' i with
  | none => exact absurd e hi
  | some r => exact (h7.own i r e).lt

/-- Bytes outside the map are as they were. -/
theorem _root_.Equiv.St.outside (hS : St (Owns m ρ n t q xs) m.blocks.size fr M) {v : Agg}
    {w : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v w) (ho : Outside ρ v) : IsBstr M v w := by
  obtain ⟨hsz, p, hp, hl, b, o, blk, rfl, hb, rest⟩ := h
  exact ⟨hsz, _, hp, hl, b, o, blk, rfl,
    (hS.world.old (Array.getElem?_eq_some_iff.mp hb).1 (ho b o hp)).trans hb, rest⟩

/-- The count, read. -/
theorem _root_.Equiv.St.tag_count (hS : St (Owns m ρ n t q xs) m.blocks.size fr M) :
    (Ptr.add (.obj t 0) 1 16).run M = .ok (.obj t (16 : Nat), M) ∧
      (Mem.load I32 (.obj t (16 : Nat))).run M = .ok (q, M) := by
  obtain ⟨ρ', -, -, -, -, -, -, h7⟩ := hS.world
  have := Tree.FieldIs.runs h7.num
  rw [Int.zero_add] at this
  exact this

/-- The address of the values' array in the struct. -/
theorem _root_.Equiv.St.tag_values (hS : St (Owns m ρ n t q xs) m.blocks.size fr M) :
    (Ptr.add (.obj t 0) 1 8).run M = .ok (.obj t (8 : Nat), M) := by
  obtain ⟨ρ', -, -, -, -, -, -, h7⟩ := hS.world
  have : ∃ p, FieldIs M (.obj t 0) (off true) Ptr p := by
    rcases h7.arr true with ⟨-, h, -⟩ | ⟨b, -, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨p, h⟩ := this
  have := (Tree.FieldIs.runs h).1
  rw [Int.zero_add] at this
  exact this

/-- The end of the function's body. -/
theorem _root_.Equiv.St.left_owned {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Owns m ρ n t q xs) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Owns m ρ 0 t q xs M' → R a M' y) : Left ps R a M r := by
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

end Equiv.Tags
