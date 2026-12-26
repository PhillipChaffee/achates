import Equiv.StaticMembers

/-!
# The steps of a function that walks a table of structs

`for (int n = 0; n < MP_ARRAY_SIZE(table); n++)` over a static array of
pointers to structs, each with a function or an array that gives a list of
names. The port walks a list of enum values and builds each struct.
-/

namespace Equiv
open Achates Tree

section
variable {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m M : Mem}
  {r : Aeneas.Std.Result γ}

/-- `n < MP_ARRAY_SIZE(table)`, for a table of `k` entries. -/
theorem size_end_iff {i : I32} {t : U64} {n k : Nat} (hi : SInt.toInt i = (n : Int))
    (hn : n < 2 ^ 31) (ht : t.toNat = k) : (!decide (SInt.toU 64 i < t)) = true ↔ ¬ n < k := by
  subst ht
  obtain rfl := i32_of_toInt hi
  have h := toU64_ofInt32 n hn
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  have h2 : (SInt.toU 64 (SInt.ofInt 32 (n : Int)) < t) ↔ n < t.toNat := by
    show (SInt.toU 64 (SInt.ofInt 32 (n : Int))).toNat < t.toNat ↔ _
    rw [h]
    show n % 2 ^ 64 < _ ↔ _
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [h2]

theorem StructsAt.at_ {ρ σ : Type} {b : Nat} {f : ρ → Aeneas.Std.Result σ} {R : Ptr → σ → Prop}
    {rows : List ρ} (h : StructsAt m (.obj b 0) f R rows)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {i : I32} {k : Nat}
    (hi : SInt.toInt i = (k : Int)) (hk : k < rows.length) :
    ∃ q y, (Ptr.add (.obj b 0) 8 (SInt.toInt i)).run M = .ok (ptrAt (.obj b 0) k, M) ∧
      (Mem.load Ptr (ptrAt (.obj b 0) k)).run M = .ok (q, M) ∧ f rows[k] = .ok y ∧ R q y := by
  obtain ⟨q, h1, y, h2, h3⟩ := h k hk
  obtain ⟨h4, h5⟩ := (h1.frame hf).ptr_runs ⟨b, rfl⟩
  rw [hi]
  exact ⟨q, y, h4, h5, h2, h3⟩

theorem InfoAt.frame {γ : Type} {q : Ptr} {kO kG kL : Int} {G : Ptr → γ → Prop}
    {o : Aeneas.Std.I32} {g : γ} {l : Option (Aeneas.Std.alloc.vec.Vec NameVec)}
    (h : InfoAt m q kO kG kL G o g l) (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) :
    InfoAt M q kO kG kL G o g l := by
  obtain ⟨h1, ⟨f, h2, h3⟩, a, h4, h5⟩ := h
  exact ⟨h1.frame hf, ⟨f, h2.frame hf, h3⟩, a, h4.frame hf, h5.frame hf⟩

/-- The bound of the list after a row that adds `l` names. -/
theorem row_bound {v w l n n1 k : Nat} (h : v ≤ n * k) (hw : w ≤ v + l) (hl : l ≤ k)
    (h1 : n1 = n + 1) : w ≤ n1 * k := by
  subst h1
  rw [Nat.succ_mul]
  omega

/-- One goal for a rest of the function that two branches share. -/
theorem shared {G X : Prop} (h : G) (hx : G → X) : X := hx h

/-- `!*s`. -/
theorem IsCStr.load_first {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr M q s) :
    (Mem.load I8 q).run M = .ok (Loop.cI8 (Loop.cat s.val 0), M) := by
  obtain ⟨b, o, rfl⟩ := region_obj h
  exact Loop.walk_load0 h fun _ _ => rfl

theorem first_zero_iff (x : Aeneas.Std.U8) :
    (SInt.toS 32 (Loop.cI8 x) == (0 : I32)) = true ↔ ¬ (x != 0#u8) = true := by
  have h : (SInt.toS 32 (Loop.cI8 x) = (0 : I32)) = (x.val = 0) := Loop.toS_cI8_eq x 0 (by decide)
  rw [beq_iff_eq, h]
  simp [Aeneas.Std.UScalar.eq_equiv]

theorem StrList.ptr_ne {p : Ptr} {l : List NameVec} (h : StrList M p l) : (p != Ptr.null) = true := by
  obtain ⟨b, o, rfl⟩ := h.obj
  rfl

/-- The port's copy of a list, name by name, is the list: `g` is the loop
from a copy so far and a place, `h` its equation. -/
theorem copy_names {g : Aeneas.Std.alloc.vec.Vec NameVec → Aeneas.Std.Usize →
      Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec NameVec)} (L : Aeneas.Std.alloc.vec.Vec NameVec)
    (h : ∀ w n, g w n = if n < Aeneas.Std.alloc.vec.Vec.len L then
        Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice NameVec) L n >>=
          fun v => Aeneas.Std.alloc.vec.CloneVec.clone Aeneas.Std.core.clone.CloneU8 v >>= fun v1 =>
            Aeneas.Std.alloc.vec.Vec.push w v1 >>= fun w1 => n + 1#usize >>= fun n1 => g w1 n1
      else .ok w) : g (Aeneas.Std.alloc.vec.Vec.new NameVec) 0#usize = .ok L := by
  have key : ∀ k w (n : Aeneas.Std.Usize), L.val.length - n.val = k → n.val ≤ L.val.length →
      w.val = L.val.take n.val → g w n = .ok L := by
    intro k
    induction k with
    | zero =>
      intro w n hk hn hw
      rw [h, if_neg (by rw [usize_lt_len]; omega)]
      congr 1
      refine (Aeneas.Std.alloc.vec.Vec.eq_iff _ _).mpr ?_
      rw [hw, List.take_of_length_le (by omega)]
    | succ k ih =>
      intro w n hk hn hw
      have hlt : n.val < L.val.length := by omega
      have hL : L.val.length ≤ 4294967295 ∨ True := .inr trivial
      obtain ⟨n1, hn1, hn1v⟩ := usize_next L hlt
      rw [h, if_pos (usize_lt_len.mpr hlt), list_index L n hlt, result_bind_ok, clone_name,
        result_bind_ok]
      have hwl : w.val.length = n.val := by rw [hw, List.length_take]; omega
      obtain ⟨w1, hw1, hw1v⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.push_spec w L.val[n.val] (by
        have := L.property
        scalar_tac))
      rw [hw1, result_bind_ok, hn1, result_bind_ok]
      refine ih w1 n1 (by omega) (by omega) ?_
      rw [hw1v, hw, hn1v, List.take_succ_eq_append_getElem hlt]
  exact key _ _ _ rfl (Nat.zero_le _) (by simp)

/-- `ta_free(NULL)`. -/
theorem Sim.free_null {k : Nat → Unit → Achates.M α} (hk : Sim P (fun f => k f ()) M r) :
    Sim P (fun f => Talloc.ta_free .null >>= k f) M r :=
  Sim.step rfl hk

end

end Equiv

/-- `p->member`, which `h` gives. -/
macro "names_member " h:term : tactic => `(tactic| (
  obtain ⟨_, h_p, h_v⟩ := id $h
  refine Equiv.Sim.step h_p ?_
  names_norm
  refine Equiv.Sim.step h_v ?_
  clear h_p h_v
  names_norm))

open Lean in
set_option hygiene false in
/-- A loop of both sides that appends each name of `L` that is not empty to
the list `v` of `hF`, whose callees' lists are `qs`: the port's loop is `loop`, `g`
of the list so far and the place in `L`, `hs` bounds the names of `L`, and
`h` proves the C side's array of `L` in a memory that `hH` describes. The
rest is a goal where `hF` is the longer list, and `hw` its bound. `h_byte`
says which function of the port reads a byte of a string. -/
macro "names_copy " hF:ident &" of " v:term:max &" lists " qs:term:max &" from " L:term:max &" by " loop:ident g:term:max
    &" at " h:term:max hs:term:max : tactic => do
  let eq1 := mkIdent (loop.getId ++ `eq_1)
  `(tactic| (
  refine Equiv.Sim.fill_loop (σ := Aeneas.Std.alloc.vec.Vec Equiv.NameVec × Aeneas.Std.Usize)
    (m := m) (qs := $qs) (rg := fun x => $g x.1 x.2) (s := ($v, 0#usize)) (($v).val.length + ($L).val.length)
    (fun b : Achates.Ptr × Achates.I32 × Achates.I32 => b.2.1) (fun b => b.1)
    (fun b M x => Equiv.Filled m $qs b.2.1 b.1 M x.1 ∧
      Achates.SInt.toInt b.2.2 = (x.2.val : Int) ∧ x.2.val ≤ ($L).val.length ∧
      x.1.val.length ≤ ($v).val.length + x.2.val)
    (fun x => ($L).val.length - x.2.val) ⟨$hF, rfl, Nat.zero_le _, Nat.le_refl _⟩ ?_ ?_
  · clear $hF
    try clear hH
    rintro ⟨p', num', j⟩ M ⟨w, a⟩ ⟨$hF, hj, ha, hw⟩
    simp only [] at $hF hj ha hw ⊢
    rw [$eq1:ident]
    names_norm
    obtain ⟨n0, hH⟩ := ($hF).held
    have h_from := $h
    try simp only [Equiv.StrList.ptr_ne h_from, ite_true]
    names_norm
    names_reads
    sim_flat []
    sim_if (Equiv.StrList.end_iff h_from ha).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨w, rfl, $hF, by names_omega⟩)
    have hlt' : a.val < ($L).val.length := Equiv.usize_lt_len.mp hq
    obtain ⟨a1, ha1, ha1v⟩ := Equiv.usize_next $L hlt'
    have h_item := h_from.name hlt'
    sim_flat [Equiv.list_index $L a hlt', h_byte, Equiv.Loop.cstr_at_eq]
    refine Equiv.Sim.once ?_
    names_norm
    names_reads
    refine Equiv.Sim.step (Equiv.IsCStr.load_first h_item) ?_
    names_norm
    sim_if Equiv.first_zero_iff _
    · names_norm
      sim_flat [ha1]
      refine Equiv.Sim.next hj (by omega) (fun j' hj' => ?_)
      names_norm
      exact Equiv.Sim.leaf (Equiv.Round.yield (w, a1) rfl
        ⟨$hF, by rw [hj', ha1v], by names_omega, by names_omega⟩ (by names_omega))
    · names_norm
      sim_flat [Equiv.clone_name, ha1]
      clear h_item h_from hH
      names_append $hF (by omega) string (Equiv.StrList.named h_from $hs hlt') facts
        have h_from := $h
      refine Equiv.Sim.next hj (by omega) (fun j' hj' => ?_)
      names_norm
      exact Equiv.Sim.leaf (Equiv.Round.yield (_, a1) rfl
        ⟨$hF, by rw [hj', ha1v], by names_omega, by names_omega⟩ (by names_omega))
  clear $hF
  try clear hH))

open Lean in
set_option hygiene false in
/-- A loop of both sides that asks if one of the names of `L` is a given
one: the port's loop is `loop`, `g` of the answer so far and the place in
`L`, `h` proves the C side's array of `L`, and `hs` and `ht` say what the
two arguments of `strcmp` are (`h_from` is `h`, and `hlt'` that the place
`a` is in `L`). `h_cmp` says which function of the port compares. -/
macro "names_find " &"from " L:term:max &" by " loop:ident g:term:max &" at " h:term:max
    &" compare " hs:term:max ht:term:max : tactic => do
  let eq1 := mkIdent (loop.getId ++ `eq_1)
  `(tactic| (
  have h_from := $h
  have h_stop : ∀ j, $g true j = Aeneas.Std.Result.ok true := by
    intro j
    show $loop _ _ _ _ = _
    rw [$eq1:ident]
    exact if_pos rfl
  refine Equiv.Sim.find_loop (σ := Aeneas.Std.Usize) (rg := fun x => $g false x) (s := 0#usize)
    (fun b : Bool × Achates.I32 => b.1)
    (fun b x => b.1 = false ∧ Achates.SInt.toInt b.2 = (x.val : Int) ∧ x.val ≤ ($L).val.length)
    (fun x => ($L).val.length - x.val) ⟨rfl, rfl, Nat.zero_le _⟩ ?_ ?_
  · rintro ⟨_, j⟩ a ⟨rfl, hj, ha⟩
    simp only [] at hj ⊢
    rw [$eq1:ident]
    try simp only [Equiv.StrList.ptr_ne h_from, ite_true]
    names_norm
    names_reads
    sim_flat []
    first
      | sim_if (Equiv.StrList.end_iff h_from ha).trans (not_congr Equiv.usize_lt_slice.symm)
      | sim_if (Equiv.StrList.end_iff h_from ha).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨rfl, rfl⟩)
    have hlt' : a.val < ($L).val.length := by
      first
        | exact Equiv.usize_lt_slice.mp hq
        | exact Equiv.usize_lt_len.mp hq
    obtain ⟨a1, ha1, ha1v⟩ := Equiv.usize_next $L hlt'
    sim_flat [Equiv.row_index $L a hlt', Equiv.list_index $L a hlt', h_cmp]
    refine Equiv.Sim.once ?_
    names_norm
    names_reads
    refine Equiv.Sim.strcmp $hs $ht (fun y => ?_)
    names_norm
    sim_if (Equiv.cI32_zero_iff y)
    · names_norm
      sim_flat [ha1, h_stop]
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨rfl, rfl⟩)
    · names_norm
      refine Equiv.Sim.next hj (by omega) (fun j' hj' => ?_)
      names_norm
      sim_flat [ha1]
      exact Equiv.Sim.leaf (Equiv.Round.yield a1 rfl
        ⟨⟨rfl, by rw [hj', ha1v], by omega⟩, rfl⟩ (by omega))))
