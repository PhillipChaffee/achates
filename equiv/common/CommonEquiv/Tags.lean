import Equiv.SimTags
import Equiv.PortLen
import CommonRec

/-!
# `struct mp_tags` against the port of `common/`

What `Equiv/SimTags.lean` says of the port of `stream/`, for `MpTags` of the
port of `common/`: the two are different types. The steps of the C side and
their states (`Owns`) are those of that file.

* `Holds m ρ t v`: the struct in block `t` is the port's `v`.
* `Changed m ρ t v M`: `M` is `m` after steps that made the struct `v`.
* The rounds of the port's loops, for the functions that set a tag and
  that look one up.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.CommonTags

/-- The `struct mp_tags` in block `t` is the port's `v`: as many values as
names, each a C string in an allocation of its own (`TagsAt`). -/
def Holds (m : Mem) (ρ : Nat → Option Role) (t : Nat) (v : rmpv_common.tags.MpTags) : Prop :=
  v.values.val.length = v.keys.val.length ∧
    TagsAt ρ m t (count v.keys.val) (lists v.keys.val v.values.val)

/-- `M` is `m` but for the parts of the map, which is `v` now (`Owns`). -/
def Changed (m : Mem) (ρ : Nat → Option Role) (t : Nat) (v : rmpv_common.tags.MpTags) (M : Mem) :
    Prop :=
  v.values.val.length = v.keys.val.length ∧
    Owns m ρ [] 0 t (count v.keys.val) (lists v.keys.val v.values.val) M

/-! ## The port sets a tag -/

section
open Aeneas.Std rmpv_common
variable {v : tags.MpTags} {key value : Slice Aeneas.Std.U8} {n : Usize}

theorem port_assoc {α β γ : Type} (x : Result α) (f : α → Result β) (g : β → Result γ) :
    (x >>= f) >>= g = x >>= fun a => f a >>= g := Aeneas.Std.bind_assoc x f g
theorem port_ok {α β : Type} (a : α) (f : α → Result β) : (Result.ok a >>= f) = f a :=
  Aeneas.Std.bind_ok a f

/-- The value put in the place of key `n`. -/
def setAt (v : tags.MpTags) (n : Usize) (x : Tags.Str) : tags.MpTags := { v with values := v.values.set n x }

/-- What the port makes of its loop's result. -/
def out (p : alloc.vec.Vec Tags.Str × alloc.vec.Vec Tags.Str) : Result tags.MpTags :=
  .ok { keys := p.1, values := p.2 }

/-- The pair pushed. -/
def pushes (v : tags.MpTags) (key value : Slice Aeneas.Std.U8) : Result tags.MpTags := do
  let k ← rmpv_common.rmpv_misc.bstr.bstrto0 key
  let ks ← alloc.vec.Vec.push v.keys k
  let x ← rmpv_common.rmpv_misc.bstr.bstrto0 value
  let vs ← alloc.vec.Vec.push v.values x
  .ok { keys := ks, values := vs }

theorem set_eq : tags.mp_tags_set_bstr v key value =
    (tags.mp_tags_set_bstr_loop v key value 0#usize >>= out) := rfl

theorem usize_succ (hn : n.val < v.keys.val.length) (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, (n + 1#usize : Result Usize) = .ok n1 ∧ n1.val = n.val + 1 := by
  have hb : n.val + (1#usize : Usize).val ≤ Usize.max := by
    unfold allocBound at hs
    scalar_tac
  exact IcyPort.usize_add hb

theorem round_eq (hn : n.val < v.keys.val.length) (hv : v.values.val.length = v.keys.val.length)
    (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ (tags.mp_tags_set_bstr_loop v key value n >>= out) =
      (rmpv_common.rmpv_misc.bstr.bstrcasecmp0 key (v.keys.val[n.val]'hn).deref >>= fun c =>
        if c = 0#i32 then rmpv_common.rmpv_misc.bstr.bstrto0 value >>= fun x => .ok (setAt v n x)
        else tags.mp_tags_set_bstr_loop v key value n1 >>= out) := by
  obtain ⟨n1, h1, h2⟩ := usize_succ hn hs
  refine ⟨n1, h2, ?_⟩
  have hlt : n < alloc.vec.Vec.len v.keys := by scalar_tac
  rw [tags.mp_tags_set_bstr_loop.eq_def]
  simp only [hlt, ite_true]
  rw [Tree.vec_index_ok v.keys n hn, vec_index_mut v.values n (by omega), h1]
  refine (port_assoc _ _ _).trans ((port_ok _ _).trans ?_)
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun c => ?_))
  split
  · exact (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun x =>
      (port_assoc _ _ _).trans ((port_ok _ _).trans (port_ok _ _))))
  · exact congrArg (· >>= out) (port_ok _ _)

theorem last_eq (hn : n.val = v.keys.val.length) :
    (tags.mp_tags_set_bstr_loop v key value n >>= out) = pushes v key value := by
  have hlt : ¬ n < alloc.vec.Vec.len v.keys := by scalar_tac
  rw [tags.mp_tags_set_bstr_loop.eq_def]
  simp only [hlt, ite_false]
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun k => ?_))
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun ks => ?_))
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun x => ?_))
  exact (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun x => port_ok _ _))

theorem setAt_len {x : Tags.Str} : (setAt v n x).values.val.length = v.values.val.length := by
  simp [setAt]
theorem setAt_vals {x : Tags.Str} : (setAt v n x).values.val = v.values.val.set n.val x := by
  simp [setAt]

/-! ## The port looks a tag up -/

/-- What the port makes of the place its loop stopped at. -/
def found (p : alloc.vec.Vec Tags.Str × alloc.vec.Vec Tags.Str × Usize) : Result (Option (Slice Aeneas.Std.U8)) :=
  if p.2.2 < alloc.vec.Vec.len p.1 then do
    let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Tags.Str) p.2.1 p.2.2
    .ok (some (alloc.vec.Vec.deref x))
  else .ok none

theorem get_eq : tags.mp_tags_get_bstr v key =
    (tags.mp_tags_get_bstr_loop v key 0#usize >>= found) := rfl

theorem get_round (hn : n.val < v.keys.val.length) (hv : v.values.val.length = v.keys.val.length)
    (hs : v.keys.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ (tags.mp_tags_get_bstr_loop v key n >>= found) =
      (rmpv_common.rmpv_misc.bstr.bstrcasecmp0 key (v.keys.val[n.val]'hn).deref >>= fun c =>
        if c = 0#i32 then .ok (some (v.values.val[n.val]'(hv ▸ hn)).deref)
        else tags.mp_tags_get_bstr_loop v key n1 >>= found) := by
  obtain ⟨n1, h1, h2⟩ := usize_succ hn hs
  refine ⟨n1, h2, ?_⟩
  have hlt : n < alloc.vec.Vec.len v.keys := by scalar_tac
  rw [tags.mp_tags_get_bstr_loop.eq_def]
  simp only [hlt, ite_true]
  rw [Tree.vec_index_ok v.keys n hn, h1]
  refine (port_assoc _ _ _).trans ((port_ok _ _).trans ?_)
  refine (port_assoc _ _ _).trans (congrArg (Bind.bind _) (funext fun c => ?_))
  by_cases hc : c = 0#i32
  · rw [ite_eq_right (by simp [hc]), ite_eq_left hc]
    refine (port_ok _ _).trans ?_
    unfold found
    rw [ite_eq_left hlt, Tree.vec_index_ok v.values n (by omega)]
    exact port_ok _ _
  · rw [ite_eq_left (by simpa using hc), ite_eq_right hc]
    exact congrArg (· >>= found) (port_ok _ _)

theorem get_last (hn : n.val = v.keys.val.length) :
    (tags.mp_tags_get_bstr_loop v key n >>= found) = .ok none := by
  have hlt : ¬ n < alloc.vec.Vec.len v.keys := by scalar_tac
  rw [tags.mp_tags_get_bstr_loop.eq_def]
  rw [ite_eq_right hlt]
  refine (port_ok _ _).trans ?_
  unfold found
  rw [ite_eq_right hlt]
end

/-! ## The map read where its blocks are as they were -/

section
variable {m M : Mem} {ρ : Nat → Option Role} {n t : Nat} {q : I32} {s : Bool} {i : Nat}
  {xs : Bool → List (Option Str)} {fr : List Slot} {x : Str} {W : Mem → Prop} {k : Nat}

/-- The blocks of a map are as they were in a function that changes none of its caller's. -/
theorem TagsAt.old [Quiet W m] (h : TagsAt ρ m t q xs) (hS : St W k fr M) (i : Nat) (hi : ρ i ≠ none) :
    M.blocks[i]? = m.blocks[i]? := by
  cases e : ρ i with
  | none => exact absurd e hi
  | some r => exact hS.old i (h.own i r e).lt

/-- The count, read. -/
theorem read_count (h : TagsAt ρ m t q xs) (hM : ∀ i, ρ i ≠ none → M.blocks[i]? = m.blocks[i]?) :
    (Ptr.add (.obj t 0) 1 16).run M = .ok (.obj t (16 : Nat), M) ∧
      (Mem.load I32 (.obj t (16 : Nat))).run M = .ok (q, M) := by
  have := Tree.FieldIs.runs (Tree.fieldIs_local (hM t (by rw [h.root]; simp)) h.num)
  rw [Int.zero_add] at this
  exact this

/-- The address of the values' array in the struct. -/
theorem read_values (h : TagsAt ρ m t q xs) (hM : ∀ i, ρ i ≠ none → M.blocks[i]? = m.blocks[i]?) :
    (Ptr.add (.obj t 0) 1 8).run M = .ok (.obj t (8 : Nat), M) := by
  have : ∃ p, FieldIs m (.obj t 0) (off true) Ptr p := by
    rcases h.arr true with ⟨-, h, -⟩ | ⟨b, -, h, -⟩ <;> exact ⟨_, h⟩
  obtain ⟨p, hp⟩ := this
  have := (Tree.FieldIs.runs (Tree.fieldIs_local (hM t (by rw [h.root]; simp)) hp)).1
  rw [Int.zero_add] at this
  exact this

/-- A string of the map, read as the C side reads it. -/
theorem read_elem (h : TagsAt ρ m t q xs)
    (hM : ∀ i, ρ i ≠ none → M.blocks[i]? = m.blocks[i]?) (hi : (xs s)[i]? = some (some x)) :
    ∃ b c, (Mem.load Ptr (.obj t (off s))).run M = .ok (.obj b 0, M) ∧
      (Ptr.add (.obj b 0) 8 (i : Int)).run M = .ok (.obj b ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj b ((8 * i : Nat) : Int))).run M = .ok (.obj c 0, M) ∧
      IsCStr m (.obj c 0) (Aeneas.Std.alloc.vec.Vec.deref x) ∧ ρ c = some (.str s i) := by
  rcases h.arr s with ⟨h0, -⟩ | ⟨b, ⟨hb, -⟩, hf, hr, hall⟩
  · rw [h0] at hi; cases hi
  obtain ⟨c, h1, h2, h3⟩ := hall i x hi
  have e1 := Tree.FieldIs.runs (Tree.fieldIs_local (hM t (by rw [h.root]; simp)) hf)
  have e2 := Tree.FieldIs.runs (Tree.fieldIs_local (hM b (by rw [hb]; simp)) h2)
  rw [Int.zero_add] at e1 e2
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  refine ⟨b, c, e1.2, ?_, e2.2, cstr_deref h3, h1⟩
  obtain ⟨blk, hbb, hl, -⟩ := h.own b _ hb
  rw [blockOf_eq hbb] at hr
  rw [run_add ((hM b (by rw [hb]; simp)).trans hbb) hl (by omega) (by omega)]
  congr 3
  push_cast
  omega
end

/-! ## The map through a callee that changes nothing -/

/-- The pointer `p` is into no part of the map. -/
def OutsidePtr (ρ : Nat → Option Role) (p : Ptr) : Prop :=
  ∀ b o, p = .obj b o → ρ b = none

section
variable {m M M' : Mem} {ρ : Nat → Option Role} {t : Nat} {v : rmpv_common.tags.MpTags} {p : Ptr} {r : Agg}

/-- The view a callee made of a C string is outside the map, as the string is. -/
theorem OutsidePtr.view (h : OutsidePtr ρ p) (hb : PtrBlock [p] r) : Equiv.Tags.Outside ρ r := by
  obtain ⟨b, o, o', hm, hr⟩ := hb
  intro b' o1 h1
  rw [hr] at h1
  cases h1
  exact h b o (List.mem_singleton.mp hm).symm

/-- The port's `bstr0` makes no string longer. -/
theorem bstr0_le {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : rmpv_common.rmpv_misc.bstr.bstr0 s = .ok y) :
    y.length ≤ s.length := Equiv.bstr0_len ((show @rmpv_common.rmpv_misc.bstr.bstr0 =
  @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl) ▸ h)

theorem still_old (hU : Unchanged m M) {i : Nat} (hi : i < m.blocks.size) : M.blocks[i]? = m.blocks[i]? := by
  rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]

theorem still_live (hU : Unchanged m M) {i : Nat} {blk : Block} (hb : M.blocks[i]? = some blk)
    (hl : blk.live = true) : i < m.blocks.size := by
  by_contra e
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hb
  have := hU.2.2 i hi (by omega)
  rw [he, hl] at this
  cases this

theorem TagsAt.lt {q : I32} {xs : Bool → List (Option Str)} (h : TagsAt ρ m t q xs) {i : Nat} (hi : ρ i ≠ none) :
    i < m.blocks.size := by
  cases e : ρ i with
  | none => exact absurd e hi
  | some r => exact (h.own i r e).lt

theorem Holds.still (h : Holds m ρ t v) (hU : Unchanged m M) : Holds M ρ t v :=
  ⟨h.1, h.2.keep (fun i hi => still_old hU (TagsAt.lt h.2 hi)) fun i blk p hb hl hp =>
    h.2.kids' i blk p ((still_old hU (still_live hU hb hl)).symm.trans hb) hl hp⟩

/-- What a callee did to the map, for a caller that changed nothing before. -/
theorem Changed.before (h : Changed M ρ t v M') (hU : Unchanged m M) : Changed m ρ t v M' := by
  refine ⟨h.1, (Owns.trans (n := 0) (Nat.le_trans (Nat.le_refl _) hU.1) (fun i hi _ => still_old hU hi)
    (fun _ _ h => h) (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun i blk hi hb hl => ?_)
    (fun blk blk0 h1 h2 => ?_) h.2).1⟩
  · rcases hi with hi | hi
    · have := still_live hU hb hl
      omega
    · exact .inl hi
  · rw [still_old hU (Array.getElem?_eq_some_iff.mp h2).1, h2] at h1
    cases h1
    rfl
end

/-! ## The map between two callees that change it -/

section
variable {m M : Mem} {ρ : Nat → Option Role} {t : Nat} {v : rmpv_common.tags.MpTags}

/-- A map that callees changed, as the next one is given it, and what that
one does to it as a change since the start. -/
theorem Changed.again (h : Changed m ρ t v M) : ∃ ρ', Holds M ρ' t v ∧ ParentsIn M ∧ m.blocks.size ≤ M.blocks.size ∧
    (∀ i, i < m.blocks.size → ρ' i ≠ none → ρ i ≠ none) ∧
    (∀ i, i < m.blocks.size → ρ i = none → ρ' i = none ∧ M.blocks[i]? = m.blocks[i]?) ∧
    ∀ v' M', Changed M ρ' t v' M' → Changed m ρ t v' M' := by
  obtain ⟨hv, ρ', h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨ρ', ⟨hv, h7⟩, h6, h1, h3, fun i hi h0 => ⟨?_, h2 i hi h0⟩,
    fun v' M' g => ⟨g.1, (Owns.trans h1 h2 h3 h4 h5 h8 g.2).1⟩⟩
  by_contra e
  exact h3 i hi e h0

/-- A changed map as the state of a function without locals. -/
theorem Changed.st (h : Changed m ρ t v M) :
    St (Owns m ρ [] 0 t (count v.keys.val) (lists v.keys.val v.values.val)) m.blocks.size [] M :=
  ⟨h.2, fun j s hj => by simp at hj, fun _ j _ hj => by simp at hj⟩

/-- The same with the static objects, for a callee that reads some. -/
theorem Changed.next (h : Changed m ρ t v M) {init : Achates.M Unit} (hs : StaticsReady init m)
    (hh : ∀ b, ρ b ≠ none → NotStatic init (.obj b 0)) : ∃ ρ', Holds M ρ' t v ∧ ParentsIn M ∧
      StaticsReady init M ∧ (∀ b, ρ' b ≠ none → NotStatic init (.obj b 0)) ∧
      (∀ i, i < m.blocks.size → ρ i = none → ρ' i = none ∧ M.blocks[i]? = m.blocks[i]?) ∧
      ∀ v' M', Changed M ρ' t v' M' → Changed m ρ t v' M' := by
  have hS := h.st
  obtain ⟨ρ', h1, h2, h3, h4, h5, h6⟩ := h.again
  refine ⟨ρ', h1, h2, hS.tag_statics hs hh, fun b hb => ?_, h5, h6⟩
  by_cases e : b < m.blocks.size
  · exact hh b (h4 b e hb)
  · intro m0 h0 i o he
    cases he
    obtain ⟨m1, k0, k1, -⟩ := hs
    rw [h0] at k0
    cases k0
    omega

/-- A map that nothing changed yet. -/
theorem Changed.start (h : Holds m ρ t v) (hp : ParentsIn m) : Changed m ρ t v m := by
  refine ⟨h.1, ρ, Nat.le_refl _, fun _ _ _ => rfl, fun _ _ h => h, fun j hj => absurd hj (Nat.not_lt_zero _),
    fun i blk hi hb _ => .inl ?_, hp, h.2, fun blk blk0 h1 h2 => by rw [h1] at h2; cases h2; rfl⟩
  rcases hi with hi | hi
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    omega
  · exact hi
end

/-! ## The port sets the tags of another map -/

section
open Aeneas.Std rmpv_common
variable {v src : tags.MpTags} {key value : Slice Aeneas.Std.U8} {n : Usize}

theorem push_len {α : Type} {l y : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push l x = .ok y) :
    y.val.length = l.val.length + 1 := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp
  · simp at h

theorem usize_succ_val {x y : Usize} (h : (x + 1#usize : Result Usize) = .ok y) : y.val = x.val + 1 := by
  have := UScalar.add_equiv x 1#usize
  rw [show (x + 1#usize : Result Usize) = UScalar.add x 1#usize from rfl] at h
  rw [show (x + 1#usize : Result Usize) = UScalar.add x 1#usize from rfl, h] at this
  exact this.2.1

/-- To set a tag adds at most one key. -/
theorem set_loop_len {p : alloc.vec.Vec Tags.Str × alloc.vec.Vec Tags.Str} (k : Nat) :
    ∀ n : Usize, v.keys.val.length - n.val = k → tags.mp_tags_set_bstr_loop v key value n = .ok p →
      p.1.val.length ≤ v.keys.val.length + 1 := by
  induction k with
  | zero =>
    intro n hn h
    rw [tags.mp_tags_set_bstr_loop.eq_def, ite_eq_right (by scalar_tac)] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, h1, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases Aeneas.Std.Result.ok_injective h
    exact (push_len h1).le
  | succ k ih =>
    intro n hn h
    rw [tags.mp_tags_set_bstr_loop.eq_def, ite_eq_left (by scalar_tac)] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
      cases Aeneas.Std.Result.ok_injective h
      exact Nat.le_succ _
    · obtain ⟨n1, h1, h⟩ := bind_eq_ok h
      have := usize_succ_val h1
      exact ih n1 (by scalar_tac) h

theorem set_str_len {y : tags.MpTags} (h : tags.mp_tags_set_str v key value = .ok y) :
    y.keys.val.length ≤ v.keys.val.length + 1 := by
  unfold tags.mp_tags_set_str tags.mp_tags_set_bstr at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, h1, h⟩ := bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  exact set_loop_len _ _ rfl h1

theorem merge_round (hn : n.val < src.keys.val.length) (hv : src.values.val.length = src.keys.val.length)
    (hs : src.keys.val.length < allocBound) :
    ∃ n1 : Usize, n1.val = n.val + 1 ∧ tags.mp_tags_merge_loop v src n =
      (tags.mp_tags_set_str v (src.keys.val[n.val]'hn).deref (src.values.val[n.val]'(hv ▸ hn)).deref >>=
        fun v1 => tags.mp_tags_merge_loop v1 src n1) := by
  obtain ⟨n1, h1, h2⟩ := usize_succ hn hs
  refine ⟨n1, h2, ?_⟩
  have hlt : n < alloc.vec.Vec.len src.keys := by scalar_tac
  rw [tags.mp_tags_merge_loop.eq_def, ite_eq_left hlt, Tree.vec_index_ok src.keys n hn,
    Tree.vec_index_ok src.values n (by omega), h1]
  refine (port_ok _ _).trans ((port_ok _ _).trans (congrArg (Bind.bind _) (funext fun c => port_ok _ _)))

theorem merge_last (hn : n.val = src.keys.val.length) : tags.mp_tags_merge_loop v src n = .ok v := by
  rw [tags.mp_tags_merge_loop.eq_def, ite_eq_right (by scalar_tac)]
end

/-- Each string of the map is shorter than 1 MiB. -/
def Short (v : rmpv_common.tags.MpTags) : Prop :=
  (∀ x ∈ v.keys.val, x.val.length < allocBound) ∧ ∀ x ∈ v.values.val, x.val.length < allocBound

theorem short_get {l : List Str} (h : ∀ x ∈ l, x.val.length < allocBound) {i : Nat} (hi : i < l.length) :
    (Aeneas.Std.alloc.vec.Vec.deref l[i]).length < allocBound := by
  have := h _ (List.getElem_mem hi)
  simpa [Aeneas.Std.alloc.vec.Vec.deref] using this

/-- The pointer to a string of a map that shares no block with another is
outside that one. -/
theorem outside_apart {ρ ρ' : Nat → Option Role} (h : ∀ b, ρ b ≠ none → ρ' b = none) {c : Nat} {s : Bool} {i : Nat}
    (hc : ρ c = some (.str s i)) : OutsidePtr ρ' (.obj c 0) := by
  intro b o he
  cases he
  exact h c (by rw [hc]; simp)

end Equiv.CommonTags
