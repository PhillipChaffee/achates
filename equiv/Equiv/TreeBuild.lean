import Equiv.Tree
import Equiv.Outs
import Equiv.Locals
import Equiv.Open2
import Equiv.Assert
import Equiv.AllocStruct

/-!
# Making a node of a tagged tree

A C function that writes a node of a tagged tree through a pointer and
allocates what the node points to under a talloc parent (`node_init`),
against a port function that returns the new node.

* `ListOf m parent ctx`: the talloc parent a node is made under, NULL for
  no parent node, else the pointer the parent node's union holds.
* `MadeUnder m m' parent rs`: what the call did to the memory: it grew it
  by talloc allocations under that pointer and wrote the regions `rs`.
* `Building m M ctx rs ks`: the memory `M` of a call under way that began
  in `m`: the blocks of `m` are kept but for the bytes of the regions
  `rs`, and each block made since that is live is one of the locals `ks`
  or a talloc allocation under `ctx`. With no local left it is `GrownIn`.
* The frames of `FieldIs` over the steps of such a call, and the tactics
  that close the frame (`made_frame`, for the struct tier) and the
  relation of the node made (`tree_made`).
-/
open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-- The talloc parent a node is made under: NULL for no parent node, else
the pointer the parent node's union holds. -/
def ListOf (m : Mem) (parent ctx : Ptr) : Prop :=
  (parent = .null ∧ ctx = .null) ∨ (parent ≠ .null ∧ FieldIs m parent 0 Ptr ctx)

/-- A node that holds a pointer in its union is no NULL, and the pointer is
the parent of what is made under it. -/
theorem listOf_of_field {m : Mem} {parent ctx : Ptr} (h : FieldIs m parent 0 Ptr ctx) :
    ListOf m parent ctx := by
  refine .inr ⟨?_, h⟩
  obtain ⟨q, hq, -⟩ := h
  obtain ⟨b, off, rfl, -⟩ := run_add_ok_obj hq
  simp

/-- `MadeUnder m m' parent rs`: the call grew `m` to `m'` by talloc
allocations under the pointer a node at `parent` holds (under none for
NULL), and wrote the regions `rs`. -/
def MadeUnder (m m' : Mem) (parent : Ptr) (rs : List (Ptr × Nat)) : Prop :=
  ∃ ctx, ListOf m parent ctx ∧ GrownIn m m' ctx rs

/-- The memory `M` of a call under way that began in `m`: every block of
`m` is in `M` with everything but its bytes, and each byte outside the
regions `rs` as it was; each block made since that is live is one of the
locals `ks`, to end later, or a talloc allocation whose parent is `ctx`'s
block. -/
def Building (m M : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) (ks : List Nat) : Prop :=
  m.blocks.size ≤ M.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', M.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → i ∉ ks → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ blk.parent = parentOf ctx) ∧
  (∀ k ∈ ks, m.blocks.size ≤ k)

theorem building_refl (m : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) : Building m m ctx rs [] :=
  ⟨Nat.le_refl _, fun i h => ⟨m.blocks[i], by simp [h], rfl, rfl, fun _ _ => rfl⟩,
    fun i blk hi _ hb _ => by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega,
    fun _ hk => absurd hk List.not_mem_nil⟩

/-- A local is pushed. -/
theorem building_push {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} (x : Block)
    (h : Building m M ctx rs ks) :
    Building m { M with blocks := M.blocks.push x } ctx rs (M.blocks.size :: ks) := by
  obtain ⟨hs, hk, hn, hks⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun i blk hi hni hb hl => ?_, ?_⟩
  · obtain ⟨blk', hb', he⟩ := hk i hi
    exact ⟨blk', by rw [push_get_lt M x (by omega), hb'], he⟩
  · rw [Array.getElem?_push] at hb
    split at hb
    · rename_i he; subst he; exact absurd List.mem_cons_self hni
    · exact hn i blk hi (fun h => hni (List.mem_cons_of_mem _ h)) hb hl
  · intro k hk'
    rcases List.mem_cons.mp hk' with rfl | h
    · exact hs
    · exact hks k h

/-- A talloc allocation under `ctx` is pushed. -/
theorem building_push_ta {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} (x : Block)
    (h : Building m M ctx rs ks) (hk : x.kind = .talloc) (hp : x.parent = parentOf ctx) :
    Building m { M with blocks := M.blocks.push x } ctx rs ks := by
  obtain ⟨hs, hkp, hn, hks⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i hi => ?_, fun i blk hi hni hb hl => ?_, hks⟩
  · obtain ⟨blk', hb', he⟩ := hkp i hi
    exact ⟨blk', by rw [push_get_lt M x (by omega), hb'], he⟩
  · rw [Array.getElem?_push] at hb
    split at hb
    · cases hb; exact ⟨hk, hp⟩
    · exact hn i blk hi hni hb hl

/-- A write to a block made since. -/
theorem building_wr_new {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat}
    {b : Nat} {o : Int} {bs : Array MByte}
    (h : Building m M ctx rs ks) (hb : m.blocks.size ≤ b) :
    Building m (wr M b o bs) ctx rs ks := by
  obtain ⟨hs, hk, hn, hks⟩ := h
  refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hni hb' hl => ?_, hks⟩
  · obtain ⟨blk', hb', he⟩ := hk i hi
    refine ⟨blk', ?_, he⟩
    rw [wr_getElem?]
    split
    · omega
    · exact hb'
  · rw [wr_getElem?] at hb'
    split at hb'
    · cases hx : M.blocks[i]? with
      | none => rw [hx] at hb'; cases hb'
      | some b0 =>
        rw [hx] at hb'
        cases hb'
        exact hn i b0 hi hni hx hl
    · exact hn i blk hi hni hb' hl

/-- A write inside one of the regions. -/
theorem building_wr_in {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat}
    {b : Nat} {o : Int} {bs : Array MByte}
    (h : Building m M ctx rs ks) (hc : Covers rs b o bs.size) :
    Building m (wr M b o bs) ctx rs ks := by
  obtain ⟨o0, n, hr, h0, h1⟩ := covers_mem hc
  by_cases ho : 0 ≤ o
  · obtain ⟨hs, hk, hn, hks⟩ := h
    refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hni hb' hl => ?_, hks⟩
    · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
      by_cases hbi : b = i
      · subst hbi
        refine ⟨{ blk' with data := write blk'.data o.toNat bs }, ?_, ?_, ?_, ?_⟩
        · rw [wr_getElem?]; simp [ho, hb']
        · exact he
        · simp only [Loop.size_write]; exact hsz
        · intro j hj'
          rw [Loop.write_get]
          split
          · have := hj' _ hr
            simp only [ApartAt] at this
            omega
          · exact hj j hj'
      · refine ⟨blk', ?_, he, hsz, hj⟩
        rw [wr_getElem?]; simp [hbi, hb']
    · rw [wr_getElem?] at hb'
      split at hb'
      · cases hx : M.blocks[i]? with
        | none => rw [hx] at hb'; cases hb'
        | some b0 =>
          rw [hx] at hb'
          cases hb'
          exact hn i b0 hi hni hx hl
      · exact hn i blk hi hni hb' hl
  · have : wr M b o bs = M := by simp [wr, ho]
    rw [this]; exact h

/-- A write, inside one of the regions, of bytes read from a struct: a
struct copied whole. -/
theorem building_wr_copy {m M M0 : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat}
    {b : Nat} {o : Int} {b' : Nat} {o' : Int} {n : Nat}
    (h : Building m M ctx rs ks) (hr : AccessOk M0 b' o' n 1 false) (hc : Covers rs b o n) :
    Building m (wr M b o (bytesAt M0 b' o' n)) ctx rs ks :=
  building_wr_in h (by rw [size_bytesAt hr]; exact hc)

/-- A local ends. -/
theorem building_kill {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {k : Nat}
    (h : Building m M ctx rs (k :: ks)) :
    Building m { M with blocks := M.blocks.modify k kill } ctx rs ks := by
  obtain ⟨hs, hkp, hn, hks⟩ := h
  have hk0 : m.blocks.size ≤ k := hks k List.mem_cons_self
  refine ⟨by simpa using hs, fun i hi => ?_, fun i blk hi hni hb hl => ?_,
    fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')⟩
  · obtain ⟨blk', hb', he⟩ := hkp i hi
    exact ⟨blk', by rw [kill_get_ne M (by omega), hb'], he⟩
  · by_cases hik : k = i
    · subst hik
      simp only [Array.getElem?_modify, ite_true] at hb
      cases hx : M.blocks[k]? with
      | none => rw [hx] at hb; cases hb
      | some b0 => rw [hx] at hb; cases hb; cases hl
    · rw [kill_get_ne M hik] at hb
      refine hn i blk hi (fun h => ?_) hb hl
      rcases List.mem_cons.mp h with rfl | h
      · exact hik rfl
      · exact hni h

/-- With no local left, the call grew the memory under `ctx` and wrote the
regions. -/
theorem grownIn_of_building {m M : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)}
    (h : Building m M ctx rs []) : GrownIn m M ctx rs := by
  obtain ⟨hs, hk, hn, -⟩ := h
  exact ⟨hs, hk, fun i hi hnew hl => hn i _ hnew List.not_mem_nil (Array.getElem?_eq_getElem hi) hl⟩

/-! ## A member's read, through the steps of a call

`FieldIs` at the memory a call ends in, from the last step back: a block
ended, a block pushed, a write apart from the member, the write of the
member itself, and the copy of a whole struct that holds it. -/

/-- A member's read depends only on its block. -/
theorem fieldIs_local {α : Type} [CVal α] {M M' : Mem} {b : Nat} {o k : Int} {x : α}
    (hb : M'.blocks[b]? = M.blocks[b]?) (h : FieldIs M (.obj b o) k α x) :
    FieldIs M' (.obj b o) k α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', off, hp, rfl, -⟩ := run_add_ok_obj hq
  cases hp
  refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
  · rw [run_add_local hb, hq]; rfl
  · rw [run_load_local hb, hl]; rfl

/-- Through a block ended that is not the member's. -/
theorem fieldIs_kill {α : Type} [CVal α] {M : Mem} {b : Nat} {o k : Int} {x : α} {j : Nat}
    (h : FieldIs M (.obj b o) k α x) (hne : j ≠ b) :
    FieldIs { M with blocks := M.blocks.modify j kill } (.obj b o) k α x :=
  fieldIs_local (kill_get_ne M hne) h

/-- Through a block pushed. -/
theorem fieldIs_push {α : Type} [CVal α] {M : Mem} {p : Ptr} {k : Int} {x : α} (blk : Block)
    (h : FieldIs M p k α x) : FieldIs { M with blocks := M.blocks.push blk } p k α x :=
  kept_fieldIs (CStr.kept_push (CStr.kept_refl _) blk) h

/-- Through a write apart from the member's bytes. -/
theorem fieldIs_wr_apart {α : Type} [CVal α] {M : Mem} {b : Nat} {o k : Int} {x : α} {b' : Nat}
    {o' : Int} {bs : Array MByte} (h : FieldIs M (.obj b o) k α x)
    (ha : b' ≠ b ∨ o + k + CVal.size α ≤ o' ∨ o' + bs.size ≤ o + k) :
    FieldIs (wr M b' o' bs) (.obj b o) k α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b1, off, hp, rfl, -⟩ := run_add_ok_obj hq
  cases hp
  have e : o + k * ((1 : Nat) : Int) = o + k := by simp
  refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
  · rw [run_add_wr, hq]; rfl
  · rw [run_load_wr_apart _ _ _ _ _ _ (by rw [e]; exact ha), hl]; rfl

/-- `k` bytes on in a slot of `n` bytes, the pointer stays in the object. -/
theorem addOk_slot {M : Mem} {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (h : AccessOk M b o n al w) {k : Int} (hk0 : 0 ≤ k) (hkn : k ≤ n) : AddOk M b o 1 k := by
  unfold AccessOk at h
  unfold AddOk
  split at h
  · rename_i blk hb
    obtain ⟨hl, h0, hn, -, -⟩ := h
    simp only [Nat.cast_one, Int.mul_one]
    exact ⟨hl, by omega, by omega⟩
  · exact h.elim

/-- A read of `n'` bytes `k` bytes on in a slot of `n` bytes that is
aligned for it is defined. -/
theorem accessOk_slot {M : Mem} {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (h : AccessOk M b o n al w) {k : Int} {n' al' : Nat} (hk0 : 0 ≤ k) (hkn : k + n' ≤ n)
    (hal : al' ≤ 1 ∨ (1 < al ∧ al % al' = 0 ∧ k.toNat % al' = 0)) :
    AccessOk M b (o + k) n' al' false := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨hl, h0, hn, -, ha⟩ := h
    refine ⟨hl, by omega, by omega, fun hf => absurd hf (by simp), ?_⟩
    rcases hal with h1 | ⟨hgt, hd, hkd⟩
    · exact .inl h1
    · right
      rcases ha with ha | ⟨ha1, ha2⟩
      · omega
      · have d1 : al' ∣ al := Nat.dvd_of_mod_eq_zero hd
        have d2 : al' ∣ o.toNat := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero ha1)
        have d3 : al' ∣ k.toNat := Nat.dvd_of_mod_eq_zero hkd
        have d4 : al' ∣ blk.align := Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero ha2)
        have e : (o + k).toNat = o.toNat + k.toNat := by omega
        exact ⟨by rw [e]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add d2 d3),
          Nat.mod_eq_zero_of_dvd d4⟩
  · exact h.elim

/-- The member the write stored: `v`, `k` bytes on in a writable slot. -/
theorem fieldIs_wr_encode {α : Type} [CVal α] {M : Mem} {b : Nat} {o k o' : Int} {v x : α}
    {n al : Nat} (hs : AccessOk M b o n al true) (hv : v = x) (ho : o' = o + k) (hk0 : 0 ≤ k)
    (hkn : k + CVal.size α ≤ n)
    (hal : CVal.align α ≤ 1 ∨ (1 < al ∧ al % CVal.align α = 0 ∧ k.toNat % CVal.align α = 0))
    (hsz : (CVal.encode v).size = CVal.size α)
    (hdec : CVal.decode (α := α) (CVal.encode v) = .ok v) :
    FieldIs (wr M b o' (CVal.encode v)) (.obj b o) k α x := by
  subst ho
  subst hv
  have hadd : AddOk M b o 1 k := addOk_slot hs hk0 (by omega)
  have hacc : AccessOk M b (o + k) (CVal.encode v).size (CVal.align α) true := by
    have hr := accessOk_slot (n' := CVal.size α) hs hk0 hkn hal
    rw [hsz]
    unfold AccessOk at hr hs ⊢
    split at hr
    · rename_i blk hb
      rw [hb] at hs
      exact ⟨hr.1, hr.2.1, hr.2.2.1, hs.2.2.2.1, hr.2.2.2.2⟩
    · exact hr.elim
  refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
  · rw [run_add_wr, s_add hadd]; rfl
  · simp only [Nat.cast_one, Int.mul_one]
    exact run_load_wr_encode M b (o + k) v hacc hsz hdec

/-- A member of a struct copied whole: the copy's member is the source's. -/
theorem fieldIs_wr_copy {α : Type} [CVal α] {M : Mem} {b : Nat} {o k : Int} {x : α} {b' : Nat}
    {o' : Int} {n al : Nat} (hsrc : FieldIs M (.obj b' o') k α x)
    (hs : AccessOk M b o n al true) (hr : AccessOk M b' o' n 1 false) (hk0 : 0 ≤ k)
    (hkn : k + CVal.size α ≤ n)
    (hal : CVal.align α ≤ 1 ∨ (1 < al ∧ al % CVal.align α = 0 ∧ k.toNat % CVal.align α = 0)) :
    FieldIs (wr M b o (bytesAt M b' o' n)) (.obj b o) k α x := by
  have hadd : AddOk M b o 1 k := addOk_slot hs hk0 (by omega)
  have hacc := accessOk_slot (n' := CVal.size α) hs hk0 hkn hal
  have hs0 := (accessOk_facts hs).1
  have hr0 := (accessOk_facts hr).1
  obtain ⟨q, hq, hl⟩ := hsrc
  obtain ⟨b1, off, hp, rfl, -⟩ := run_add_ok_obj hq
  cases hp
  have hd := decode_of_run_load hl
  simp only [Nat.cast_one, Int.mul_one] at hd
  refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
  · rw [run_add_wr, s_add hadd]; rfl
  · simp only [Nat.cast_one, Int.mul_one]
    rw [run_load_wr_bytesAt M M b o (o + k) b' o' n hs0 (by omega) (by omega) hr0
      (size_bytesAt hr), if_pos hacc]
    have e : o' + (o + k - o) = o' + k := by omega
    rw [e, hd]

/-- A member in bytes the write zeroed: what the zeros decode to. -/
theorem fieldIs_wr_zero {α : Type} [CVal α] {M : Mem} {b : Nat} {o k o' : Int} {x : α}
    {n n0 al : Nat} (hs : AccessOk M b o n al true) (hk0 : 0 ≤ k) (hkn : k + CVal.size α ≤ n)
    (hal : CVal.align α ≤ 1 ∨ (1 < al ∧ al % CVal.align α = 0 ∧ k.toNat % CVal.align α = 0))
    (h0 : 0 ≤ o') (h1 : o' ≤ o + k) (h2 : o + k + CVal.size α ≤ o' + n0)
    (hdec : CVal.decode (α := α) (Array.replicate (CVal.size α) (.byte 0)) = .ok x) :
    FieldIs (wr M b o' (Array.replicate n0 (.byte 0))) (.obj b o) k α x := by
  have hadd : AddOk M b o 1 k := addOk_slot hs hk0 (by omega)
  have hacc := accessOk_slot (n' := CVal.size α) hs hk0 hkn hal
  have hf := accessOk_facts hs
  refine ⟨.obj b (o + k * ((1 : Nat) : Int)), ?_, ?_⟩
  · rw [run_add_wr, s_add hadd]; rfl
  · simp only [Nat.cast_one, Int.mul_one]
    rw [run_load_if, if_pos ((accessOk_wr _ _ _ _ _ _ _ _ _).mpr hacc)]
    unfold AccessOk at hs
    split at hs
    · rename_i blk hb
      rw [blockOf_eq hb] at hf
      rw [bytesAt_wr_in M b o' (o + k) _ (CVal.size α) hb h0 h1
        (by simp only [Array.size_replicate]; omega) (by omega)]
      have e : (Array.replicate n0 (MByte.byte 0)).extract (o + k - o').toNat
          ((o + k - o').toNat + CVal.size α) = Array.replicate (CVal.size α) (.byte 0) := by
        rw [Array.extract_replicate]
        congr 1
        omega
      rw [e, hdec]
    · exact hs.elim

/-- A member of the block of zeros just pushed, whose index is the size of
the memory it was pushed on. -/
theorem fieldIs_pushed_zero {α : Type} [CVal α] (M : Mem) (blk : Block) {i : Nat} (o : Int)
    (x : α) (hi : i = M.blocks.size) (hl : blk.live = true) (h0 : 0 ≤ o)
    (hn : o + CVal.size α ≤ blk.data.size)
    (hal : CVal.align α ≤ 1 ∨ (o.toNat % CVal.align α = 0 ∧ blk.align % CVal.align α = 0))
    (hd : CVal.decode (α := α) (blk.data.extract o.toNat (o.toNat + CVal.size α)) = .ok x) :
    FieldIs { M with blocks := M.blocks.push blk } (.obj i 0) o α x := by
  subst hi
  exact fieldIs_push_new M blk o x hl h0 hn hal hd

end Equiv.Tree

/-! ## The closers -/

namespace Equiv.Tree
open Lean Elab Tactic Meta

/-- Fails unless the memory the goal is about is, at its top, a write whose
bytes apply the constant `c`: the lemma for a write is chosen by what was
written, since unifying one write's bytes with another's unfolds both. -/
elab "wr_of " c:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  let some m ← Equiv.goalMem? t | throwError "wr_of: no memory in the goal"
  let m := m.consumeMData
  unless m.isAppOfArity ``Equiv.wr 4 &&
      (m.getArg! 3).consumeMData.isAppOf (← realizeGlobalConstNoOverload c) do
    throwError "wr_of: not a write of {c}"

end Equiv.Tree

/-- A slot of the caller's or a local of the call, writable at the memory a
step of the call left: through the writes and the blocks pushed since
(`accessOk_wr`, `accessOk_push`), a hypothesis, or the bounds of the block
the local is. -/
macro "slot_ok" : tactic => `(tactic| (
  goal_is [Equiv.AccessOk]
  simp (disch := size_arith) only [Equiv.accessOk_wr, Equiv.accessOk_push,
    Equiv.accessOk_push_new, Array.size_replicate]
  first
    | (with_reducible assumption)
    | (fail_if_success goal_is [Equiv.AccessOk]
       decide)))

/-- The arithmetic of a member in its slot, on numbers. -/
macro "slot_arith" : tactic => `(tactic| first
  | decide
  | (wr_sizes; first | decide | omega)
  | (simp only [Array.size_replicate]; wr_sizes; first | decide | omega))

/-- `FieldIs` of a member at the memory the call ended in, from the last
step back to the write that stored it, the zeros it was cleared to, or
the block of zeros `talloc_zero` pushed. The node is `n` bytes aligned to
`al`, at the caller's pointer and in the call's local alike. -/
syntax "field_made " num num : tactic
macro_rules
  | `(tactic| field_made $n $al) => `(tactic| (
  goal_is [Equiv.FieldIs]
  repeat (first
    | (mem_form kill; refine Equiv.Tree.fieldIs_kill ?_ (by size_arith))
    | (mem_form wr; refine Equiv.Tree.fieldIs_wr_apart ?_ (by first
        | (left; size_arith)
        | (wr_sizes; omega)))
    | (wr_of Achates.CVal.encode
       refine Equiv.Tree.fieldIs_wr_encode (n := $n) (al := $al) (by slot_ok)
        (by first | rfl | decide) (by omega) (by slot_arith) (by slot_arith) (by slot_arith)
        (by wr_sizes)
        (by first
          | exact Equiv.Loop.decode_encode_uint (by decide) _
          | exact Equiv.Loop.decode_encode_sint (by decide) _
          | exact Equiv.Loop.decode_encode_obj _ _))
    | (wr_of Array.replicate
       refine Equiv.Tree.fieldIs_wr_zero (n := $n) (al := $al) (by slot_ok)
        (by slot_arith) (by slot_arith) (by slot_arith) (by slot_arith) (by slot_arith)
        (by slot_arith) (by rfl))
    | (wr_of Equiv.bytesAt
       refine Equiv.Tree.fieldIs_wr_copy (al := $al) ?_ (by slot_ok) (by slot_ok)
        (by slot_arith) (by slot_arith) (by slot_arith))
    | (mem_form push; refine Equiv.Tree.fieldIs_pushed_zero _ _ _ _ (by size_arith) rfl
        (by decide) (by simp only [Array.size_replicate]; wr_sizes; decide)
        (by first | (left; decide) | (right; exact ⟨by decide, by simp [Achates.CVal.align]⟩))
        (by simp only [Array.extract_replicate, Array.size_replicate]; rfl))
    | (mem_form push; refine Equiv.Tree.fieldIs_push _ ?_))
  done))

/-- `MadeUnder m m' parent rs`, where `m'` is `m` and then locals pushed
and ended, talloc allocations pushed under the parent's pointer, and
writes to those blocks or inside the regions `rs` (`Building`, from the
last step back). The parent's pointer is the one the hypothesis `ListOf`
names. -/
macro "made_frame" : tactic => `(tactic| (
  goal_is [Equiv.Tree.MadeUnder]
  refine ⟨_, ‹Equiv.Tree.ListOf _ _ _›, Equiv.Tree.grownIn_of_building ?_⟩
  repeat (first
    | (mem_form kill; refine Equiv.Tree.building_kill ?_)
    | (mem_form wr; refine Equiv.Tree.building_wr_new ?_ (by size_arith))
    | (mem_form wr; refine Equiv.Tree.building_wr_in ?_ (by covers_arith))
    | (wr_of Equiv.bytesAt
       refine Equiv.Tree.building_wr_copy ?_ (by slot_ok) (by covers_arith))
    | (mem_form push; refine Equiv.Tree.building_push_ta _ ?_ rfl rfl)
    | (mem_form push; refine Equiv.Tree.building_push _ ?_))
  exact Equiv.Tree.building_refl _ _ _))

/-- The relation of the node a builder made, at depth 2, with the
relation's definitions `xs` and the node's size and alignment: its tag and
the member of its union, each a `FieldIs` at the memory the call ended in
(`field_made`); the list or the byte array it points to is the block of
zeros, with no element. -/
syntax "tree_made " "[" Lean.Parser.Tactic.simpLemma,* "]" num num : tactic
macro_rules
  | `(tactic| tree_made [$xs,*] $n $al) => `(tactic| (
      goal_is [Equiv.Tree.Holds]
      refine ⟨2, ?_⟩
      simp only [$xs,*, true_and, and_true, Equiv.BstrField, Aeneas.Std.alloc.vec.Vec.new,
        List.length_nil, Nat.cast_zero, Int.reduceAdd, Int.zero_add, Nat.ofNat_pos, pow_pos]
      repeat' (first
        | field_made $n $al
        | (refine And.intro ?_ ?_)
        | exact Or.inl ⟨rfl, rfl⟩
        | (goal_is [Exists]; refine ⟨?_, ?_⟩; rotate_left)
        | decide)))

macro_rules | `(tactic| struct_close) => `(tactic| made_frame)
