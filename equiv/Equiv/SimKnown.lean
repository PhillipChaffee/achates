import Equiv.SimListed
import Equiv.Host
import Equiv.SeenSteps

/-!
# A number the outside world gives, looked up in a local array

`check_stream_network (fd)`: a call of the outside world fills a local
`struct`, whose first member the function then compares with each number of
a local array that ends in 0. The port has the numbers in a constant
without the 0, and the search in a function of its own.
-/

namespace Equiv
open Achates

section
variable {W : Mem → Prop} {m M M' : Mem} {k j : Nat} {fr : List Slot}

/-- The bytes `Mem.storeList` writes. -/
def numBytes (vs : List U32) : Array MByte :=
  vs.foldl (init := #[]) fun acc v => acc ++ CVal.encode v

/-- The local array of the numbers `vs`. -/
def numsS (vs : List U32) : Slot :=
  slotS (4 * vs.length) 4 fun d => ∀ i, i < vs.length →
    ∃ v, vs[i]? = some v ∧ CVal.decode (α := U32) (d.extract (4 * i) (4 * i + 4)) = .ok v

/-- An array of numbers stored in a local, whole. `h` is a fact about the
numbers written out. -/
theorem St.store_nums {Q : Array MByte → Prop} {vs : List U32} {n : Nat} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n 4 Q)) (hn : n = 4 * vs.length)
    (h0 : vs.findSome? CVal.noBytes = none) (hsz : (numBytes vs).size = 4 * vs.length)
    (h : ∀ i, i < vs.length → ∃ v, vs[i]? = some v ∧
      CVal.decode (α := U32) ((numBytes vs).extract (4 * i) (4 * i + 4)) = .ok v) :
    ∃ M', (Mem.storeList (.obj (k + j) 0) vs).run M = .ok ((), M') ∧
      St W k (fr.set j (numsS vs)) M' := by
  subst hn
  have he : Mem.storeList (.obj (k + j) 0) vs =
      Mem.storeBytes (.obj (k + j) 0) (numBytes vs) (CVal.align U32) := by
    unfold Mem.storeList
    rw [h0]
    rfl
  rw [he]
  refine hS.store hj (le_refl _) (by rw [hsz]; simp) (Or.inr ⟨rfl, rfl⟩) fun d hd _ => ?_
  show ∀ i, i < vs.length → ∃ v, vs[i]? = some v ∧
    CVal.decode (α := U32) ((write d 0 (numBytes vs)).extract (4 * i) (4 * i + 4)) = .ok v
  rw [Loop.write_all _ _ (by rw [hsz, hd])]
  exact h

/-- Writable bytes a callee is handed are the local's. -/
theorem St.writable {n al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) : Host.Writable M (.obj (k + j) 0) n al :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by simp) (Or.inr ⟨Nat.zero_mod _, Nat.mod_self _⟩)⟩

/-- `St.call_raw`, for a local of any size. -/
theorem St.call_filled {m : Mem} [Quiet W m] {n al : Nat} {Q : Array MByte → Prop}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS n al Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, n)]) : St W k (fr.set j (rawS n al)) M' := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', -, he, hsz', hU'⟩ := unchanged_of_in hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  exact St.call (m := m) (hS.update hj (f := fun _ => blk')
    (fun b0 h0 => by cases hb.symm.trans h0; exact he) fun _ _ =>
    ⟨(congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
      (congrArg Block.align he).trans hal, hsz', trivial⟩) hU'

/-- `nums + n`, for an `n` up to the last number. -/
theorem St.add_num {vs : List U32} (hS : St W k fr M) (hj : fr[j]? = some (numsS vs)) {q : I32}
    {n : Nat} (hq : SInt.toInt q = (n : Int)) (hn : n < vs.length) :
    (Ptr.add (.obj (k + j) 0) 4 (SInt.toInt q)).run M =
      .ok (.obj (k + j) ((4 * n : Nat) : Int), M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  rw [hq, run_add hb hl (by omega) (by rw [hsz]; push_cast; omega)]
  congr 3
  push_cast
  omega

theorem St.load_num {vs : List U32} (hS : St W k fr M) (hj : fr[j]? = some (numsS vs))
    {n : Nat} {v : U32} (hv : vs[n]? = some v) :
    (Mem.load U32 (.obj (k + j) ((4 * n : Nat) : Int))).run M = .ok (v, M) := by
  obtain ⟨hn, -⟩ := List.getElem?_eq_some_iff.mp hv
  refine hS.load hj (Int.natCast_nonneg _) (by
    show ((4 * n : Nat) : Int) + ((4 : Nat) : Int) ≤ ((4 * vs.length : Nat) : Int)
    omega) (Or.inr ⟨by
      show (4 * n) % 4 = 0
      omega, rfl⟩) fun d _ h => ?_
  obtain ⟨w, hw, hd⟩ := h n hn
  cases hv.symm.trans hw
  exact hd

/-- A number of the port as the C side holds it. -/
def cU32 (x : Aeneas.Std.U32) : U32 := ⟨x.bv⟩

/-- The local array of the port's numbers `l` and a 0. -/
def tableS (l : List Aeneas.Std.U32) : Slot := numsS (l.map cU32 ++ [0])

/-- `St.store_nums`, for the numbers of a constant of the port and a 0. -/
theorem St.store_table {Q : Array MByte → Prop} {vs : List U32} {n : Nat}
    (l : List Aeneas.Std.U32) (hS : St W k fr M) (hj : fr[j]? = some (slotS n 4 Q))
    (he : vs = l.map cU32 ++ [0]) (hn : n = 4 * vs.length)
    (h0 : vs.findSome? CVal.noBytes = none) (hsz : (numBytes vs).size = 4 * vs.length)
    (h : ∀ i, i < vs.length → ∃ v, vs[i]? = some v ∧
      CVal.decode (α := U32) ((numBytes vs).extract (4 * i) (4 * i + 4)) = .ok v) :
    ∃ M', (Mem.storeList (.obj (k + j) 0) vs).run M = .ok ((), M') ∧
      St W k (fr.set j (tableS l)) M' := by
  subst he
  exact hS.store_nums hj hn h0 hsz h

theorem St.add_table {l : List Aeneas.Std.U32} (hS : St W k fr M)
    (hj : fr[j]? = some (tableS l)) {q : I32} {n : Nat} (hq : SInt.toInt q = (n : Int))
    (hn : n ≤ l.length) :
    (Ptr.add (.obj (k + j) 0) 4 (SInt.toInt q)).run M =
      .ok (.obj (k + j) ((4 * n : Nat) : Int), M) :=
  hS.add_num hj hq (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]; omega)

theorem St.load_table {l : List Aeneas.Std.U32} (hS : St W k fr M)
    (hj : fr[j]? = some (tableS l)) {n : Nat} (hn : n < l.length) :
    (Mem.load U32 (.obj (k + j) ((4 * n : Nat) : Int))).run M = .ok (cU32 l[n], M) :=
  hS.load_num hj (by
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hn), List.getElem?_map,
      List.getElem?_eq_getElem hn]
    rfl)

theorem St.load_table_end {l : List Aeneas.Std.U32} (hS : St W k fr M)
    (hj : fr[j]? = some (tableS l)) :
    (Mem.load U32 (.obj (k + j) ((4 * l.length : Nat) : Int))).run M = .ok (0, M) :=
  hS.load_num hj (by
    rw [List.getElem?_append_right (by rw [List.length_map])]
    simp)

/-- C's test for the 0 after the numbers. -/
theorem cU32_test (x : Aeneas.Std.U32) (h : x ≠ 0#u32) : ¬ (!(cU32 x != 0)) = true := by
  rw [Bool.not_eq_true', bne_eq_false_iff_eq]
  intro he
  refine h ?_
  cases x
  cases he
  rfl

theorem zero_test_u32 : (!((0 : U32) != 0)) = true := by decide

/-- The two sides' tests of a number against the member. -/
theorem known_test (x : Aeneas.Std.U32) (y : Aeneas.Std.I64) :
    (UInt.toS 64 (cU32 x) == (⟨y.bv⟩ : I64)) = true ↔ Aeneas.Std.UScalar.hcast .I64 x = y := by
  rw [beq_iff_eq]
  constructor
  · intro h
    cases y
    cases h
    rfl
  · rintro rfl
    rfl

/-- The member at the start of a `struct`, loaded. -/
theorem FieldIs.load0 {α : Type} [CVal α] {b : Nat} {o : Int} {x : α}
    (h : FieldIs M (.obj b o) 0 α x) : (Mem.load α (.obj b o)).run M = .ok (x, M) := by
  obtain ⟨q, hq, hx⟩ := h
  obtain ⟨b1, o1, he, hq', -⟩ := run_add_ok_obj hq
  cases he
  have : q = .obj b o := by
    first | (rw [hq']; simp) | (simp at hq'; exact hq')
  rw [← this]
  exact hx

theorem table_len {N : Aeneas.Std.Usize} (a : Aeneas.Std.Array Aeneas.Std.U32 N)
    (n : Aeneas.Std.Usize) :
    n < Aeneas.Std.Slice.len a.to_slice ↔ n.val < a.val.length := by
  have h : (Aeneas.Std.Slice.len a.to_slice).val = a.val.length := by
    rw [Loop.slice_len_val]
    simp
  rw [← h]
  exact Iff.rfl

theorem table_index {N : Aeneas.Std.Usize} (a : Aeneas.Std.Array Aeneas.Std.U32 N)
    (n : Aeneas.Std.Usize) (h : n.val < a.val.length) :
    Aeneas.Std.Array.index_usize a n = .ok a.val[n.val] := by
  obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.Array.index_usize_spec a n h)
  rw [hz, hzv]

/-- C's test that the outside world's call succeeded, and the port's. -/
theorem found_test {t : I32} {ok : Bool} (h : ok = true ↔ t = 0) :
    (t == (0 : I32)) = true ↔ ok = true := by
  rw [beq_iff_eq]
  exact h.symm

open Aeneas.Std in
theorem usize_next_lt {N : Nat} {n : Usize} (h : n.val < N) (hN : N < 2 ^ 31) :
    ∃ n1 : Usize, (n + 1#usize : Result Usize) = .ok n1 ∧ n1.val = n.val + 1 := by
  have h3 : 2 ^ 31 ≤ 2 ^ UScalarTy.Usize.numBits :=
    Nat.pow_le_pow_right (by decide) (by
      cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits])
  exact ⟨_, Loop.usize_succ n (by omega), UScalar.ofNatCore_val_eq _⟩

/-- The search so far: `n` numbers differ from the member. -/
structure Looked (m0 : Mem) (N : Nat) (p : Option Bool × I32) (M : Mem) (n : Aeneas.Std.Usize) :
    Prop where
  none : p.1 = .none
  count : SInt.toInt p.2 = (n.val : Int)
  le : n.val ≤ N
  mem : M = m0

/-- After the search: whether the member is one of the numbers. -/
def Looked.Done {γ : Type} (m0 : Mem) (rk : Bool → γ) (p : Option Bool × I32) (M : Mem)
    (r : Aeneas.Std.Result γ) : Prop :=
  M = m0 ∧ ((p.1 = .none ∧ r = .ok (rk false)) ∨ (p.1 = some true ∧ r = .ok (rk true)))

end

open Lean in
set_option hygiene false in
/-- Whether a number that the outside world gives is one of a local
array's. `call` is the contract of the call that gives it, whose world is
`h`. The rest are the port's: `list` the numbers, `test` the search, whose
loop is `rloop`, and `r` the function itself. -/
macro "sim_known " &"call " call:ident &" list " list:ident &" test " test:ident
    &" loop " rloop:ident &" port " r:ident : tactic => do
  let loopEq := mkIdent (rloop.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    sim_begin_seen
    sim_norm
    carry refine Equiv.Sim.step_ex (hS.undefine (j := 0) rfl) (fun M hS => ?_)
    carry refine Equiv.Sim.step_ex (hS.store_table ($list).val (j := 1) rfl (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (fun M hS => ?_)
    have h_nums : ∀ x ∈ ($list).val, x ≠ 0#u32 := by decide +kernel
    have h_count : ($list).val.length < 2 ^ 31 := by decide +kernel
    replace hS : Equiv.St (Equiv.Still m 2) m.blocks.size [Equiv.rawS 120 8, Equiv.tableS ($list).val] M := hS
    sim_norm
    sim_port [$r:ident, $test:ident]
    if_seen (
      refine Equiv.Sim.call ($call _ h _ _ h_sees (hS.writable (j := 0) rfl)) (by sim_fuel_mono) ?_
      rintro t M0 ⟨⟨ok, g⟩, h1⟩ - ⟨⟨hU, ho, hf⟩, h_sees⟩)
    else (
      refine Equiv.Sim.call ($call _ h _ _ (hS.writable (j := 0) rfl)) (by sim_fuel_mono) ?_
      rintro t M0 ⟨⟨ok, g⟩, h1⟩ - ⟨hU, ho, hf⟩)
    replace hS := hS.call_filled (j := 0) rfl hU
    sim_norm
    sim_port []
    replace hS : Equiv.St (Equiv.Still m 2) m.blocks.size [Equiv.rawS 120 8, Equiv.tableS ($list).val] M0 := hS
    sim_if (Equiv.found_test ho)
    · replace hf := (hf hq).load0
      refine Equiv.Sim.loop_bind
        (rg := fun n => $rloop g false n) (s := 0#usize)
        (Equiv.Looked M0 ($list).val.length)
        (fun n => ($list).val.length - n.val)
        (Equiv.Looked.Done M0 fun b => (b, h1))
        ⟨rfl, rfl, Nat.zero_le _, rfl⟩ ?_ ?_
      · rintro ⟨r, q⟩ M n ⟨rfl, hq', hn, rfl⟩
        simp only [] at hq'
        rw [$loopEq:ident g false n]
        sim_norm
        refine Equiv.Sim.step (hS.add_table (j := 1) rfl hq' hn) ?_
        sim_norm
        rcases Nat.lt_or_ge n.val ($list).val.length with hlt | hnl
        · refine Equiv.Sim.step (hS.load_table (j := 1) rfl hlt) ?_
          sim_norm
          simp only [if_neg (Equiv.cU32_test _ (h_nums _ (List.getElem_mem hlt)))]
          obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next_lt hlt h_count
          sim_flat [if_pos ((Equiv.table_len _ n).2 hlt), Equiv.table_index _ n hlt]
          sim_step
          sim_norm
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (hS.add_table (j := 1) rfl hq' hn) ?_
          sim_norm
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (hS.load_table (j := 1) rfl hlt) ?_
          sim_norm
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step hf ?_
          sim_norm
          sim_if (Equiv.known_test _ g)
          · sim_flat [hn1, $loopEq:ident g true n1]
            refine Equiv.Sim.val ?_
            sim_norm
            exact Equiv.Sim.leaf (Equiv.Round.done ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
          · sim_flat [hn1]
            refine Equiv.Sim.val ?_
            sim_norm
            obtain ⟨q1, hq1, hq1v⟩ := Equiv.i32_next hq' (by omega)
            refine Equiv.Sim.lift_ok hq1 ?_
            sim_norm
            exact Equiv.Sim.leaf (Equiv.Round.yield n1 rfl ⟨rfl, by rw [hq1v, hn1v], by omega, rfl⟩ (by omega))
        · obtain rfl' : n.val = ($list).val.length := Nat.le_antisymm hn hnl
          rw [rfl']
          refine Equiv.Sim.step (hS.load_table_end (j := 1) rfl) ?_
          sim_norm
          simp only [if_pos Equiv.zero_test_u32]
          sim_flat [if_neg (fun h => absurd ((Equiv.table_len _ n).1 h) (Nat.not_lt.mpr hnl))]
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨rfl, .inl ⟨rfl, rfl⟩⟩)
      · rintro ⟨r, q⟩ M ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [h2] <;> simp only [] at h1 <;> subst h1 <;>
          sim_norm <;> refine Equiv.Sim.leaf ?_ <;> seen_end <;> exact hS.left rfl rfl fun _ hU => ⟨hU, rfl⟩
    · refine Equiv.Sim.leaf ?_
      seen_end
      exact hS.left rfl rfl fun _ hU => ⟨hU, rfl⟩))

end Equiv
