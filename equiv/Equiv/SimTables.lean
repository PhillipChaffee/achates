import Equiv.SimStructs

/-!
# Walks over a table of backends

A function that walks a static table of `struct`s, each with an integer
member, a pointer to a function that makes a list of names or NULL, and a
list of names or NULL, and that takes the names each row gives:
`sim_table_names` collects them, `sim_table_find` looks for one.
-/

open Lean in
set_option hygiene false in
/-- The names of all rows, each copied into a new list. `static` is the C side's table with `size` rows, `infos` the
port's, whose row's pointer `row` reads. The members are at the offsets
`at`, and `kinds` relates the C side's function pointer to the port's
name for the function, NULL first. `port` walks with `loop`, and does with
one row what `add` does, with the loop `each` over the row's names;
`info` gives those, through `has`, `run` and `clone` with its loop
`copy`.
Where `safe` is true,
a row is left out whose integer at `origin` has the bit `flag`. -/
macro "sim_table_names "
    &"calls " "[" calls:ident,* "]" &"static " static:ident &"size " n:num
    &"at " get:num list:num &"kinds " kinds:term:max &"infos " infos:ident &"row " row:ident
    &"port " port:ident &"loop " loop:ident &"add " add:ident &"each " each:ident
    &"info " info:ident &"has " has:ident &"run " run:ident &"clone " clone:ident
    &"copy " copy:ident &"byte " byte:ident &"origin " origin:num &"unless " safe:ident
    &"flag " flag:ident &"bit " bit:num bitR:term:max : tactic => do
  let loopEq := mkIdent (loop.getId ++ `eq_1)
  let copyEq := mkIdent (copy.getId ++ `eq_1)
  let total := Syntax.mkNumLit (toString (n.getNat * 65536))
  `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_norm
  have hH := Equiv.NamesHeld.start h_parents
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  unfold $port
  obtain ⟨V, h_run, hv⟩ : ∃ y, $infos = .ok y ∧ ∃ t, y.val = t ∧
      Equiv.StructsAt m $static $row
        (fun q y => Equiv.FieldIs m q $origin Achates.I32 (Equiv.Tree.cI32 y.stream_origin) ∧ Equiv.InfoAt m q $get $list $kinds
          y.get_protocols y.protocols) t ∧ t.length = $n := by
    port_rows
    rename_i hv
    refine ⟨_, hv, ?_, by decide +kernel⟩
    clear * - h_walk h0 hx
    show Equiv.StructsAt _ (Achates.Ptr.obj _ 0) _ _ _
    static_structs h_walk h0 hx =>
      dsimp only
      refine ⟨by static_member h_walk h0 hx $origin, ?_⟩
      static_info h_walk h0 hx $get $list =>
        try dsimp only
        focus
          repeat first
            | exact ⟨rfl, rfl⟩
            | exact .inl ⟨rfl, rfl⟩
            | refine .inr ?_
  obtain ⟨t, rfl, h_table, h_size⟩ := hv
  sim_flat [h_run]
  have hF := Equiv.NamesFilled.start hH (v := Aeneas.Std.alloc.vec.Vec.new _) rfl
  have h_flag : $flag = .ok $bitR := by with_unfolding_all rfl
  have h_byte : @$byte = @rmpv_misc.clib.cstr_at := by with_unfolding_all rfl
  have h_copy : ∀ L : Aeneas.Std.alloc.vec.Vec Equiv.NameVec, $copy L (Aeneas.Std.alloc.vec.Vec.new _) 0#usize = .ok L :=
    fun L => Equiv.copy_names (g := fun w n => $copy L w n) L (fun w n => $copyEq L w n)
  refine Equiv.Sim.port_end ?_
  refine Equiv.Sim.fill_loop_world (m := m) (qs := []) (σ := H × Aeneas.Std.alloc.vec.Vec Equiv.NameVec × Aeneas.Std.Usize)
    (rg := fun x => $loop inst x.1 $safe x.2.1 V x.2.2)
    (s := (h, Aeneas.Std.alloc.vec.Vec.new _, 0#usize))
    $total (fun b : Achates.Ptr × Achates.I32 × Achates.I32 => b.2.1) (fun b => b.1)
    (fun b M x => Equiv.NamesFilled m [] b.2.1 b.1 M x.2.1 ∧
      Achates.SInt.toInt b.2.2 = (x.2.2.val : Int) ∧ x.2.2.val ≤ V.val.length ∧ x.2.1.val.length ≤ x.2.2.val * 65536)
    (fun x => V.val.length - x.2.2.val) ⟨hF, rfl, Nat.zero_le _, Nat.zero_le _⟩ ?_ ?_
  · clear hF hH
    rintro ⟨p, num, i⟩ M ⟨h1, v, n⟩ ⟨hF, hi, hn, hv⟩
    simp only [] at hF hi hn hv ⊢
    rw [$loopEq:ident]
    names_norm
    obtain ⟨n0, hH⟩ := hF.held
    refine Equiv.Sim.lift_ok (a := ($n : Achates.U64)) rfl ?_
    names_norm
    sim_flat []
    sim_if (Equiv.size_end_iff hi (by omega) (k := V.val.length) (t := ($n : Achates.U64)) (by rw [h_size]; rfl)).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨v, h1, rfl, hF, by omega⟩)
    have hlt : n.val < V.val.length := Equiv.usize_lt_len.mp hq
    obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next V hlt
    obtain ⟨q, si, h_a, h_l, h_si, h_info⟩ := h_table.at_ hH.same hi hlt
    obtain ⟨h_origin, ⟨g, h_get, h_g⟩, a, h_list, h_names⟩ := h_info
    replace h_origin := h_origin.frame hH.same
    replace h_get := h_get.frame hH.same
    replace h_list := h_list.frame hH.same
    have hv1 : v.val.length ≤ n1.val * 65536 := Equiv.row_bound hv (Nat.le_refl _) (Nat.zero_le _) hn1v
    sim_flat [Equiv.list_index V n hlt, h_si]
    refine Equiv.Sim.once ?_
    names_norm
    refine Equiv.Sim.step h_a ?_
    names_norm
    refine Equiv.Sim.step h_l ?_
    names_norm
    apply Equiv.shared
    rotate_left
    · intro h_go
      sim_if (by rw [Equiv.Loop.sofBool_bne0] : (Achates.SInt.ofBool 32 $safe != 0) = true ↔ $safe = true)
      · names_norm
        names_member h_origin
        refine Equiv.Sim.lift_ok (a := ($bit : Achates.I32)) rfl ?_
        names_norm
        sim_flat [h_flag]
        sim_if (Equiv.band_nonzero_iff si.stream_origin $bitR).trans (by simp)
        · clear h_go
          names_norm
          sim_flat [hn1]
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (h1, v, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, hv1⟩ (by names_omega))
        · names_norm
          exact h_go
      · names_norm
        exact h_go
    · names_member h_get
      sim_flat [$add:ident, $info:ident, $has:ident]
      try dsimp only at h_g
      rcases h_g with ⟨h_g, rfl⟩ | h_g
      · names_norm
        names_member h_list
        sim_flat [h_g]
        cases h_l0 : si.protocols with
        | none =>
          obtain rfl : a = .null := by simpa [Equiv.ListAt, h_l0] using h_names
          refine Equiv.Sim.turn ?_
          names_norm
          sim_flat [$clone:ident, hn1]
          refine Equiv.Sim.leaf ⟨_, rfl, ?_⟩
          names_norm
          refine Equiv.Sim.free_null ?_
          names_norm
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (h1, v, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, hv1⟩ (by names_omega))
        | some L =>
          rw [h_l0] at h_names
          obtain ⟨h_row, h_len, h_short⟩ := h_names
          sim_flat [$clone:ident, h_copy, hn1]
          names_copy hF of v lists [] from L by $each (fun w a => $each w L a) at (h_row.frame hH.same) h_short
          rintro ⟨p, num, _⟩ M w hF hw
          simp only [] at hF hw ⊢
          names_norm
          obtain ⟨n0, hH⟩ := hF.held
          refine Equiv.Sim.free_null ?_
          names_norm
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (_, w, n1) rfl ⟨hF, by rw [hi', hn1v], by names_omega, Equiv.row_bound hv hw (by omega) hn1v⟩ (by names_omega))
      · repeat' (refine Or.elim h_g ?_ ?_ <;> clear h_g <;> intro h_g)
        all_goals (
          obtain ⟨h_g, rfl⟩ := h_g
          names_norm
          names_member h_get
          sim_flat [h_g, $run:ident]
          refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun c M L h2 hH h_names => ?_)
          names_norm
          sim_flat [hn1]
          have h_len := h_names.1
          replace hF : Equiv.NamesFilled m [(c, L.val)] num p M v := ⟨⟨_, hH⟩, hF.count, hF.short, hF.noNul⟩
          names_copy hF of v lists [(c, L.val)] from L by $each (fun w a => $each w L a) at (hH.list (b := c) (y := L.val) (by simp)) h_names
          rintro ⟨p, num, _⟩ M w hF hw
          simp only [] at hF hw ⊢
          names_norm
          obtain ⟨n0, hH⟩ := hF.held
          refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
          names_norm
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (_, w, n1) rfl ⟨⟨⟨_, hH⟩, hF.count, hF.short, hF.noNul⟩, by rw [hi', hn1v], by names_omega, Equiv.row_bound hv hw (by omega) hn1v⟩ (by names_omega)))
  · clear hF hH
    rintro ⟨p, num, _⟩ M v h hF hv
    simp only [] at hF hv ⊢
    names_norm
    obtain ⟨n0, hH⟩ := hF.held
    names_close hF (by omega)
    exact Equiv.Sim.leaf ⟨_, rfl, hH.names ⟨by names_omega, hF.short, hF.noNul⟩⟩))

open Lean in
set_option hygiene false in
/-- Whether a row has a given name, which `text` is and `given` proves. `static` is the C side's table with `size` rows, `infos` the
port's, whose row's pointer `row` reads. The members are at the offsets
`at`, and `kinds` relates the C side's function pointer to the port's
name for the function, NULL first. `port` walks with `loop`, and does with
one row what `add` does, with the loop `each` over the row's names;
`info` gives those, through `has`, `run` and `clone` with its loop
`copy`.
`compare`
is the port's `strcmp`. -/
macro "sim_table_find "
    &"calls " "[" calls:ident,* "]" &"static " static:ident &"size " n:num
    &"at " get:num list:num &"kinds " kinds:term:max &"infos " infos:ident &"row " row:ident
    &"port " port:ident &"loop " loop:ident &"add " add:ident &"each " each:ident
    &"info " info:ident &"has " has:ident &"run " run:ident &"clone " clone:ident
    &"copy " copy:ident &"compare " compare:ident &"text " text:ident &"given " given:ident : tactic => do
  let loopEq := mkIdent (loop.getId ++ `eq_1)
  let copyEq := mkIdent (copy.getId ++ `eq_1)
  `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_norm
  have hH := Equiv.NamesHeld.start h_parents
  obtain ⟨m0, h0, hx⟩ := id h_statics
  snapshot h0 as h_walk
  unfold $port
  obtain ⟨V, h_run, hv⟩ : ∃ y, $infos = .ok y ∧ ∃ t, y.val = t ∧
      Equiv.StructsAt m $static $row
        (fun q y => Equiv.InfoAt m q $get $list $kinds
          y.get_protocols y.protocols) t ∧ t.length = $n := by
    port_rows
    rename_i hv
    refine ⟨_, hv, ?_, by decide +kernel⟩
    clear * - h_walk h0 hx
    show Equiv.StructsAt _ (Achates.Ptr.obj _ 0) _ _ _
    static_structs h_walk h0 hx =>
      dsimp only
      static_info h_walk h0 hx $get $list =>
        try dsimp only
        focus
          repeat first
            | exact ⟨rfl, rfl⟩
            | exact .inl ⟨rfl, rfl⟩
            | refine .inr ?_
  obtain ⟨t, rfl, h_table, h_size⟩ := hv
  sim_flat [h_run]
  have h_copy : ∀ L : Aeneas.Std.alloc.vec.Vec Equiv.NameVec, $copy L (Aeneas.Std.alloc.vec.Vec.new _) 0#usize = .ok L :=
    fun L => Equiv.copy_names (g := fun w n => $copy L w n) L (fun w n => $copyEq L w n)
  have h_cmp : @$compare = @rmpv_misc.clib.strcmp := by with_unfolding_all rfl
  have h_found : ∀ h n, $loop inst h $text V n true = .ok (true, h) := by
    intro h n
    rw [$loopEq:ident]
    exact if_pos rfl
  refine Equiv.Sim.port_end ?_
  refine Equiv.Sim.loop_bind (σ := H × Aeneas.Std.Usize × Bool)
    (rg := fun x => $loop inst x.1 $text V x.2.1 x.2.2)
    (s := (h, 0#usize, false))
    (fun (b : Option Bool × Achates.I32) M x => b.1 = none ∧ x.2.2 = false ∧
      Equiv.NamesHeld m .null [] 0 false [] M ∧
      Achates.SInt.toInt b.2 = (x.2.1.val : Int) ∧ x.2.1.val ≤ V.val.length)
    (fun x => V.val.length - x.2.1.val)
    (fun b M r => ∃ h, r = .ok (b.1.getD false, h) ∧ Equiv.NamesHeld m .null [] 0 false [] M)
    ⟨rfl, rfl, hH, rfl, Nat.zero_le _⟩ ?_ ?_
  · clear hH
    rintro ⟨_, i⟩ M ⟨h1, n, _⟩ ⟨rfl, rfl, hH, hi, hn⟩
    simp only [] at hi hn ⊢
    rw [$loopEq:ident]
    names_norm
    refine Equiv.Sim.lift_ok (a := ($n : Achates.U64)) rfl ?_
    names_norm
    sim_flat []
    sim_if (Equiv.size_end_iff hi (by omega) (k := V.val.length) (t := ($n : Achates.U64)) (by rw [h_size]; rfl)).trans (not_congr Equiv.usize_lt_len.symm)
    · exact Equiv.Sim.leaf (Equiv.Round.done ⟨h1, rfl, hH⟩)
    have hlt : n.val < V.val.length := Equiv.usize_lt_len.mp hq
    obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next V hlt
    obtain ⟨q, si, h_a, h_l, h_si, h_info⟩ := h_table.at_ hH.same hi hlt
    obtain ⟨⟨g, h_get, h_g⟩, a, h_list, h_names⟩ := h_info
    replace h_get := h_get.frame hH.same
    replace h_list := h_list.frame hH.same
    sim_flat [Equiv.list_index V n hlt, h_si, $add:ident, $info:ident, $has:ident]
    refine Equiv.Sim.once ?_
    names_norm
    refine Equiv.Sim.step h_a ?_
    names_norm
    refine Equiv.Sim.step h_l ?_
    names_norm
    names_member h_get
    try dsimp only at h_g
    rcases h_g with ⟨h_g, rfl⟩ | h_g
    · names_norm
      names_member h_list
      sim_flat [h_g]
      cases h_l0 : si.protocols with
      | none =>
        obtain rfl : a = .null := by simpa [Equiv.ListAt, h_l0] using h_names
        refine Equiv.Sim.turn ?_
        names_norm
        sim_flat [$clone:ident, hn1]
        refine Equiv.Sim.leaf ⟨_, rfl, ?_⟩
        names_norm
        refine Equiv.Sim.free_null ?_
        names_norm
        refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
        names_norm
        exact Equiv.Sim.leaf (Equiv.Round.yield (h1, n1, false) rfl ⟨rfl, rfl, hH, by rw [hi', hn1v], by names_omega⟩ (by names_omega))
      | some L =>
        rw [h_l0] at h_names
        obtain ⟨h_row, h_len, h_short⟩ := h_names
        sim_flat [$clone:ident, h_copy]
        names_find from L by $each (fun b a => $each $text b L a) at (h_row.frame hH.same) compare (h_from.name hlt') (hH.cstr $given)
        rintro ⟨found, _⟩
        simp only []
        names_norm
        sim_flat [hn1]
        refine Equiv.Sim.free_null ?_
        names_norm
        cases found
        · names_norm
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (_, n1, false) rfl ⟨rfl, rfl, hH, by rw [hi', hn1v], by names_omega⟩ (by names_omega))
        · names_norm
          sim_flat [h_found]
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, hH⟩)
    · repeat' (refine Or.elim h_g ?_ ?_ <;> clear h_g <;> intro h_g)
      all_goals (
        obtain ⟨h_g, rfl⟩ := h_g
        names_norm
        names_member h_get
        sim_flat [h_g, $run:ident]
        refine Equiv.Sim.names_call hH (by names_theorem [$calls,*]) (by sim_fuel_mono) (fun c M L h2 hH h_names => ?_)
        names_norm
        sim_flat []
        have h_len := h_names.1
        names_find from L by $each (fun b a => $each $text b L a) at (hH.list (b := c) (y := L.val) (by simp)) compare (h_from.name hlt') (hH.cstr $given)
        rintro ⟨found, _⟩
        simp only []
        names_norm
        sim_flat [hn1]
        refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
        names_norm
        cases found
        · names_norm
          refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
          names_norm
          exact Equiv.Sim.leaf (Equiv.Round.yield (_, n1, false) rfl ⟨rfl, rfl, hH, by rw [hi', hn1v], by names_omega⟩ (by names_omega))
        · names_norm
          sim_flat [h_found]
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, hH⟩))
  · clear hH
    rintro ⟨ret, _⟩ M ⟨h2, hr, hH⟩
    rw [hr]
    cases ret with
    | none =>
      names_norm
      exact Equiv.Sim.leaf ⟨_, rfl, hH.unchanged, rfl⟩
    | some x =>
      names_norm
      exact Equiv.Sim.leaf ⟨_, rfl, hH.unchanged, rfl⟩))
