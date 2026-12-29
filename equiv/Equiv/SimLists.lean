import Equiv.SimStructs

/-!
# The list templates

A function that makes a new talloc array of names (`char **`, ended by
NULL) from lists other functions give it, against a port that pushes onto
a vector. `sim_known_names` keeps the names a static table lists,
`sim_other_names` those that another list does not hold.
-/

open Lean in
set_option hygiene false in
/-- A list of the names that a table allows: for each name of the second
callee's list, the row of the table that starts with it, all of the row;
then two literals if the first callee's list holds the first of them. The
port has the row in a function `add` of its own, with the loop over the
table (`rows`) and in it the one over a row (`names`). -/
macro "sim_known_names "
    &"calls " "[" calls:ident,* "]" &"table " table:ident &"static " static:ident
    &"port " port:ident &"loop " loop:ident &"again " again:ident &"add " add:ident
    &"rows " rows:ident &"names " names:ident &"compare " compare:ident : tactic => do
  let loopEq := mkIdent (loop.getId ++ `eq_1)
  let againEq := mkIdent (again.getId ++ `eq_1)
  let rowsEq := mkIdent (rows.getId ++ `eq_1)
  let namesEq := mkIdent (names.getId ++ `eq_1)
  `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_norm
  have hH := Equiv.NamesHeld.start h_parents
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  unfold $port
  sim_flat []
  refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun b_d M1 d h1 hH h_d => ?_)
  sim_norm
  sim_flat []
  refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun b_p M2 v_p h2 hH h_p => ?_)
  sim_norm
  obtain ⟨V, hV, h_rows, h_ok⟩ : ∃ V, $table = .ok V ∧
      Equiv.RowsAt m $static V.val ∧ Equiv.RowsOk V.val := by
    clear * - h_walk h0 hx
    port_rows
    rename_i hv
    refine ⟨?_, Equiv.RowsOk.of_text hv (by decide +kernel)⟩
    static_lists h_walk h0 hx hv
  sim_flat [hV]
  have h_cmp : @$compare = @rmpv_misc.clib.strcmp := by with_unfolding_all rfl
  have h_stop : ∀ v s p j, $rows v s p true j = .ok v := by
    intro v s p j
    rw [$rowsEq:ident]
    exact if_pos rfl
  have h_len := h_p.1
  have h_lend := h_d.1
  have h_num := h_ok.1
  have hF := Equiv.NamesFilled.start hH (v := Aeneas.Std.alloc.vec.Vec.new _) rfl
  refine Equiv.Sim.fill_loop (m := m) (qs := [(b_p, v_p.val), (b_d, d.val)]) (σ := Aeneas.Std.alloc.vec.Vec Equiv.NameVec × Aeneas.Std.Usize)
    (rg := fun s => $loop s.1 v_p V s.2)
    (s := (Aeneas.Std.alloc.vec.Vec.new _, 0#usize))
    (4 * v_p.val.length) (fun b => b.1) (fun b => b.2.1)
    (fun b M s => Equiv.NamesFilled m [(b_p, v_p.val), (b_d, d.val)] b.1 b.2.1 M s.1 ∧
      Achates.SInt.toInt b.2.2 = (s.2.val : Int) ∧ s.2.val ≤ v_p.val.length ∧ s.1.val.length ≤ 4 * s.2.val)
    (fun s => v_p.val.length - s.2.val) ⟨hF, rfl, Nat.zero_le _, Nat.zero_le _⟩ ?_ ?_
  · clear hF hH
    rintro ⟨num, p, i⟩ M ⟨v, n⟩ ⟨hF, hi, hn, hv⟩
    simp only [] at hF hi hn hv ⊢
    rw [$loopEq:ident]
    sim_norm
    obtain ⟨n0, hH⟩ := hF.held
    have h_list := hH.list (b := b_p) (y := v_p.val) (by simp)
    refine Equiv.Sim.step (h_list.add_ptr hi hn) ?_
    sim_norm
    refine Equiv.Sim.step (h_list.load_ptr hn) ?_
    sim_norm
    sim_flat []
    sim_if (h_list.end_iff hn).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v, rfl, hF, by omega⟩)
    have hlt : n.val < v_p.val.length := Equiv.usize_lt_len.mp hq
    sim_flat [Equiv.list_index v_p n hlt, $add:ident]
    have hvl : v.val.length < 2 ^ 20 := by have := h_p.1; omega
    refine Equiv.Sim.once ?_
    sim_norm
    refine Equiv.Sim.assoc ?_
    have h_tab := h_rows.frame hH.same
    have h_item := h_list.name hlt
    refine Equiv.Sim.fill_loop (m := m) (qs := [(b_p, v_p.val), (b_d, d.val)]) (σ := Aeneas.Std.Usize)
      (rg := fun s => $rows v (Aeneas.Std.alloc.vec.Vec.deref V) (Aeneas.Std.alloc.vec.Vec.deref v_p.val[n.val]) false s)
      (s := 0#usize)
      (v.val.length + 4) (fun b => b.1) (fun b => b.2.1)
      (fun b M' s => b.1 = num ∧ b.2.1 = p ∧ M' = M ∧ Achates.SInt.toInt b.2.2 = (s.val : Int) ∧ s.val ≤ V.val.length)
      (fun s => V.val.length - s.val) ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩ ?_ ?_
    · rintro ⟨_, _, j⟩ _ a ⟨rfl, rfl, rfl, hj, ha⟩
      simp only [] at hj ⊢
      rw [$rowsEq:ident]
      sim_norm
      refine Equiv.Sim.step (h_tab.add_ptr hj ha) ?_
      sim_norm
      refine Equiv.Sim.step (h_tab.load_ptr ha) ?_
      sim_norm
      sim_flat []
      sim_if (h_tab.end_iff ha).trans (not_congr Equiv.usize_lt_slice.symm)
      · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v, rfl, hF, by omega⟩)
      have hlt' : a.val < V.val.length := Equiv.usize_lt_slice.mp hq
      have h_row := h_tab.row hlt'
      obtain ⟨h_pos, h_four, h_names⟩ := h_ok.2 _ (List.getElem_mem hlt')
      sim_flat [Equiv.row_index V a hlt', Equiv.list_index_zero V.val[a.val] h_pos, h_cmp]
      refine Equiv.Sim.once ?_
      sim_norm
      names_norm
      names_reads
      refine Equiv.Sim.strcmp h_item (h_row.name h_pos) (fun y => ?_)
      names_norm
      obtain ⟨a1, ha1, ha1v⟩ := Equiv.usize_next V hlt'
      sim_if (Equiv.cI32_nonzero_iff y)
      · names_norm
        refine Equiv.Sim.next hj (by omega) (fun j' hj' => ?_)
        names_norm
        sim_flat [ha1]
        exact Equiv.Sim.leaf (Equiv.Round.yield a1 rfl ⟨rfl, rfl, rfl, by rw [hj', ha1v], by omega⟩ (by omega))
      · names_norm
        refine Equiv.Sim.fill_loop (m := m) (qs := [(b_p, v_p.val), (b_d, d.val)]) (σ := Aeneas.Std.alloc.vec.Vec Equiv.NameVec × Aeneas.Std.Usize)
          (rg := fun s => $names s.1 (Aeneas.Std.alloc.vec.Vec.deref V) a s.2)
          (s := (v, 0#usize))
          (v.val.length + V.val[a.val].val.length) (fun b => b.1) (fun b => b.2.1)
          (fun b M s => Equiv.NamesFilled m [(b_p, v_p.val), (b_d, d.val)] b.1 b.2.1 M s.1 ∧
            Achates.SInt.toInt b.2.2 = (s.2.val : Int) ∧ s.2.val ≤ V.val[a.val].val.length ∧
            s.1.val.length = v.val.length + s.2.val)
          (fun s => V.val[a.val].val.length - s.2.val) ⟨hF, rfl, Nat.zero_le _, rfl⟩ ?_ ?_
        · clear hF hH h_list h_tab h_item h_row
          rintro ⟨num, p, k⟩ M ⟨v', c⟩ ⟨hF, hk, hc, hv'⟩
          simp only [] at hF hk hc hv' ⊢
          rw [$namesEq:ident]
          obtain ⟨n1, hH⟩ := hF.held
          have h_tab := h_rows.frame hH.same
          have h_row := h_tab.row hlt'
          names_norm
          names_reads
          sim_flat [Equiv.row_index V a hlt']
          sim_if (h_row.end_iff hc).trans (not_congr Equiv.usize_lt_len.symm)
          · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v', rfl, hF, by omega⟩)
          have hltk : c.val < V.val[a.val].val.length := Equiv.usize_lt_len.mp hq
          obtain ⟨c1, hc1, hc1v⟩ := Equiv.usize_next V.val[a.val] hltk
          sim_flat [Equiv.list_index V.val[a.val] c hltk, Equiv.clone_name]
          clear hH h_tab h_row
          names_append hF (by omega) string ((h_row.named h_names hltk)) facts
            have h_tab := h_rows.frame hH.same
            have h_row := h_tab.row hlt'
          refine Equiv.Sim.next hk (by omega) (fun k' hk' => ?_)
          names_norm
          sim_flat [hc1]
          exact Equiv.Sim.leaf (Equiv.Round.yield (w, c1) rfl ⟨hF, by rw [hk', hc1v], by names_omega, by names_omega⟩ (by names_omega))
        · rintro ⟨num', p', _⟩ M w hF hw
          simp only [] at hF hw ⊢
          names_norm
          sim_flat [ha1, h_stop]
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨w, rfl, hF, by omega⟩)
    · rintro ⟨num', p', _⟩ M w hF hw
      simp only [] at hF hw ⊢
      names_norm
      obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next v_p hlt
      refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
      names_norm
      sim_flat [hn1]
      exact Equiv.Sim.leaf (Equiv.Round.yield (w, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, by names_omega⟩ (by names_omega))
  · rintro ⟨num, p, _⟩ M v hF hv
    simp only [] at hF hv ⊢
    names_norm
    have hvl : v.val.length < 2 ^ 20 - 2 := by omega
    have h_stop1 : ∀ v d i, $again v d i true = .ok v := by
      intro v d i
      rw [$againEq:ident]
      exact if_pos rfl
    refine Equiv.Sim.fill_loop (m := m) (qs := [(b_p, v_p.val), (b_d, d.val)]) (σ := Aeneas.Std.Usize)
      (rg := fun s => $again v d s false)
      (s := 0#usize)
      (v.val.length + 2) (fun b => b.1) (fun b => b.2.1)
      (fun b M' s => b.1 = num ∧ b.2.1 = p ∧ M' = M ∧ Achates.SInt.toInt b.2.2 = (s.val : Int) ∧ s.val ≤ d.val.length)
      (fun s => d.val.length - s.val) ⟨rfl, rfl, rfl, rfl, Nat.zero_le _⟩ ?_ ?_
    · rintro ⟨_, _, j⟩ _ a ⟨rfl, rfl, rfl, hj, ha⟩
      simp only [] at hj ⊢
      rw [$againEq:ident]
      obtain ⟨n0, hH⟩ := hF.held
      have h_list := hH.list (b := b_d) (y := d.val) (by simp)
      names_norm
      names_reads
      sim_flat []
      sim_if (h_list.end_iff ha).trans (not_congr Equiv.usize_lt_len.symm)
      · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v, rfl, hF, by omega⟩)
      have hlt : a.val < d.val.length := Equiv.usize_lt_len.mp hq
      sim_flat [Equiv.list_index d a hlt, h_cmp, Equiv.to_vec_u8]
      refine Equiv.Sim.once ?_
      names_norm
      names_reads
      refine Equiv.Sim.strcmp (hH.cstr (by static_text h_walk h0 hx)) (h_list.name hlt) (fun y => ?_)
      names_norm
      obtain ⟨a1, ha1, ha1v⟩ := Equiv.usize_next d hlt
      sim_if (Equiv.cI32_zero_iff y)
      · names_norm
        clear hH h_list
        sim_flat []
        names_literal hF (by omega) text static_text h_walk h0 hx
        names_literal hF (by omega) text static_text h_walk h0 hx
        sim_flat [ha1, h_stop1]
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨w, rfl, hF, by omega⟩)
      · names_norm
        refine Equiv.Sim.next hj (by omega) (fun j' hj' => ?_)
        names_norm
        sim_flat [ha1]
        exact Equiv.Sim.leaf (Equiv.Round.yield a1 rfl ⟨rfl, rfl, rfl, by rw [hj', ha1v], by omega⟩ (by omega))
    · clear hF
      rintro ⟨num, p, _⟩ M w hF hw
      simp only [] at hF hw ⊢
      names_norm
      names_close hF (by omega)
      refine Equiv.Sim.names_free (xs := [(b_p, v_p.val)]) hH (fun M hH => ?_)
      names_norm
      refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
      names_norm
      exact Equiv.Sim.leaf ⟨_, rfl, hH.names ⟨by names_omega, hF.short, hF.noNul⟩⟩))

open Lean in
set_option hygiene false in
/-- A list of the names of the second callee's list that the first callee's
does not hold and that are none of two literals, then two literals more.
The port has the search of the list in a function `has` of its own with
the loop `search`, and the two comparisons in `own`. -/
macro "sim_other_names "
    &"calls " "[" calls:ident,* "]" &"port " port:ident &"loop " loop:ident &"has " has:ident
    &"search " search:ident &"own " own:ident &"compare " compare:ident : tactic => do
  let loopEq := mkIdent (loop.getId ++ `eq_1)
  `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_norm
  have hH := Equiv.NamesHeld.start h_parents
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  unfold $port
  sim_flat []
  refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun b_s M1 s h1 hH h_s => ?_)
  names_norm
  sim_flat []
  refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun b_p M2 v_p h2 hH h_p => ?_)
  names_norm
  have h_cmp : @$compare = @rmpv_misc.clib.strcmp := by with_unfolding_all rfl
  sim_flat [Equiv.to_vec_u8]
  have h_len := h_p.1
  have h_lens := h_s.1
  have hF := Equiv.NamesFilled.start hH (v := Aeneas.Std.alloc.vec.Vec.new _) rfl
  refine Equiv.Sim.fill_loop (m := m) (qs := [(b_p, v_p.val), (b_s, s.val)]) (σ := Aeneas.Std.alloc.vec.Vec Equiv.NameVec × Aeneas.Std.Usize)
    (rg := fun x => $loop x.1 s v_p x.2)
    (s := (Aeneas.Std.alloc.vec.Vec.new _, 0#usize))
    (v_p.val.length) (fun b => b.1) (fun b => b.2.1)
    (fun b M x => Equiv.NamesFilled m [(b_p, v_p.val), (b_s, s.val)] b.1 b.2.1 M x.1 ∧
      Achates.SInt.toInt b.2.2 = (x.2.val : Int) ∧ x.2.val ≤ v_p.val.length ∧ x.1.val.length ≤ x.2.val)
    (fun x => v_p.val.length - x.2.val) ⟨hF, rfl, Nat.zero_le _, Nat.zero_le _⟩ ?_ ?_
  · clear hF hH
    rintro ⟨num, p, i⟩ M ⟨v, n⟩ ⟨hF, hi, hn, hv⟩
    simp only [] at hF hi hn hv ⊢
    rw [$loopEq:ident]
    names_norm
    obtain ⟨n0, hH⟩ := hF.held
    have h_list := hH.list (b := b_p) (y := v_p.val) (by simp)
    have h_seen := hH.list (b := b_s) (y := s.val) (by simp)
    names_reads
    sim_flat []
    sim_if (h_list.end_iff hn).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v, rfl, hF, by omega⟩)
    have hlt : n.val < v_p.val.length := Equiv.usize_lt_len.mp hq
    have h_item := h_list.name hlt
    sim_flat [Equiv.list_index v_p n hlt, $has:ident]
    refine Equiv.Sim.once ?_
    names_norm
    names_find from s by $search (fun b a => $search (Aeneas.Std.alloc.vec.Vec.deref s) (Aeneas.Std.alloc.vec.Vec.deref v_p.val[n.val]) b a) at h_seen compare h_item (h_from.name hlt')
    rintro ⟨found, _⟩
    simp only []
    names_norm
    sim_flat [$own:ident, h_cmp]
    names_reads
    refine Equiv.Sim.strcmp h_item (hH.cstr (by static_text h_walk h0 hx)) (fun y => ?_)
    names_norm
    sim_if (Equiv.not_cI32_zero_iff y)
    · names_norm
      names_reads
      refine Equiv.Sim.strcmp h_item (hH.cstr (by static_text h_walk h0 hx)) (fun y => ?_)
      names_norm
      sim_flat []
      sim_if (Equiv.cI32_zero_iff y |>.trans (by simp))
      · names_norm
        obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next v_p hlt
        refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
        names_norm
        sim_flat [hn1]
        exact Equiv.Sim.leaf (Equiv.Round.yield (v, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, by names_omega⟩ (by names_omega))
      cases found
      · names_norm
        sim_flat [Equiv.clone_name]
        clear hH h_list h_seen h_item
        names_append hF (by omega) string (h_list.named h_p hlt) facts
          have h_list := hH.list (b := b_p) (y := v_p.val) (by simp)
        obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next v_p hlt
        refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
        names_norm
        sim_flat [hn1]
        exact Equiv.Sim.leaf (Equiv.Round.yield (w, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, by names_omega⟩ (by names_omega))
      · names_norm
        sim_flat []
        obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next v_p hlt
        refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
        names_norm
        sim_flat [hn1]
        exact Equiv.Sim.leaf (Equiv.Round.yield (v, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, by names_omega⟩ (by names_omega))
    · refine Equiv.Sim.ite_bind (fun _ => ?_) (fun h => absurd trivial h)
      names_norm
      sim_flat []
      obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next v_p hlt
      refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
      names_norm
      sim_flat [hn1]
      exact Equiv.Sim.leaf (Equiv.Round.yield (v, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, by names_omega⟩ (by names_omega))
  · clear hF hH
    rintro ⟨num, p, _⟩ M v hF hv
    simp only [] at hF hv ⊢
    names_norm
    obtain ⟨n0, hH⟩ := hF.held
    clear hH
    names_literal hF (by omega) text static_text h_walk h0 hx
    names_literal hF (by omega) text static_text h_walk h0 hx
    names_close hF (by omega)
    refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
    names_norm
    refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
    names_norm
    exact Equiv.Sim.leaf ⟨_, rfl, hH.names ⟨by names_omega, hF.short, hF.noNul⟩⟩))
