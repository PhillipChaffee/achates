refine Sim.equal ?_
tree_unfold
unfold PORT
have hl0 := Locals.none h_s h_statics
⟪carry ⟫refine Sim.step_ex2 (Q := fun c1 M => ∃ nb, c1 = .obj nb 0 ∧ Locals INIT wd K d m s v_s N [nb] M ∧
  Host.Writable M (.obj nb 0) 4 1 ∧ Outside K N (.obj nb 0)) ?_ ?_
· obtain ⟨M', nb, h1, h2, h3, h4, -⟩ := hl0.push (sz := 4) (al := 1) (by decide)
  exact ⟨_, _, h1, nb, rfl, h2, h3, h4⟩
rintro _ M ⟨nb, rfl, hl, hw, ho⟩
⟪tested
⟫⟪carry ⟫refine Sim.step_ex2 (Q := fun c1 M' => ∃ nc, c1 = .obj nc 0 ∧ Locals INIT wd K d m s v_s N [nb, nc] M' ∧
  Host.Writable M' (.obj nc 0) 16 8 ∧ nc ≠ nb ∧ Moved M M' [] [nc] Nowhere) ?_ ?_
· obtain ⟨M', nb, h1, h2, h3, h4, h5, h6⟩ := hl.push (sz := 16) (al := 8) (by decide)
  exact ⟨_, _, h1, nb, rfl, h2, h3, by simpa using h5, h6⟩
rintro _ M' ⟨nc, rfl, hl, hw2, hne, hm⟩
⟪tested
⟫replace hw := hw.moved hm (by simp)
refine Sim.assoc ?_
⟪carry ⟫refine Sim.step_ex (hl.undefine (by simp) hw) ?_
rintro M1 ⟨hl1, hm1⟩
⟪tested
⟫replace hw := hw.moved hm1 (by simp)
replace hw2 := hw2.moved hm1 (by simp)
refine Locals.pop⟪_seen⟫ (L := [nb, nc]) hl1 ?_
dsimp only
have h_tab : ∀ M, StaticsReady INIT M →
    StrTable M CTABLE 3 (textRow RTABLE) := fun M h => by
  unfold RTABLE
  static_rows h
simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.Array.to_slice_mut, Aeneas.Std.uncurry_apply_pair]
have hlen4 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.repeat 4#usize 0#u8)).val.length = 4 := by simp
refine Locals.read⟪_seen⟫ hl1 (nb := nb) (c := nc) (by simp) (by simp) hw hw2
  (stream_read_peek⟪_seen⟫ H inst h⟪ sees⟫ M1 ⟪h_sees ⟫wd K d hl1.kept s v_s N hl1.tree (.obj nb 0) (UInt.toS 32 (4 : U64)) _ hw
    (ho) (by show (4 : Int) ≤ ((Aeneas.Std.Array.to_slice (Aeneas.Std.Array.repeat 4#usize 0#u8)).val.length : Int); rw [hlen4]; decide) (by decide) contract_mp_cancel_test contract_mp_msg c_fill_buffer h_fill)
  ?mono ?_
case mono => tree_mono
rintro M2 ⟨x, h1, v2, t2⟩ hg hx0 hF hA hK hw2⟪ h_sees⟫
dsimp only at hx0 hF hA⟪ h_sees⟫ ⊢
have hxle := port_peek_le hg
have hq : t2.val.length = (4#usize : Aeneas.Std.Usize).val := by rw [hF.length, hlen4]; rfl
have hx4 := hF.le
change x.val ≤ 4 at hx4
have hxi := ImageOmega.usize_i32 x hx0
obtain ⟨data, hdi, hdv⟩ := port_array_take (i := Aeneas.Std.IScalar.hcast .Usize x)
  (a := Aeneas.Std.Array.repeat 4#usize 0#u8) hq (by rw [hq]; change _ ≤ 4; omega)
have hdl : (data.val.length : Int) = x.val := by
  rw [hdv, List.length_take, hq]; change ((min _ 4 : Nat) : Int) = _; omega
simp only [Aeneas.Std.uncurry_apply_pair, hdi, Aeneas.Std.bind_ok]
refine Search.start⟪_seen⟫ hA hK hl1 (by simp) hw2 (data := data) (nb := nb) (by
    rw [hdv, show (Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val = x.val.toNat by omega]; exact hF.region)
  hne ?_ ?_
· exact toU_len hdl
intro M3 hS⟪ hwd
replace h_sees := seen_carry h_sees hwd⟫
refine Sim.loop_tail (rl := fun n => PORT_loop data n (-1)#i32) (s := 0#i32)
  (fun b M n => ⟪sees M.world h1 ∧ ⟫b = (none, imI32 n) ∧ 0 ≤ n.val ∧ Search INIT wd K d M1 s N [nb, nc] nc data v2 M)
  (fun n => (3 - n.val).toNat) ⟨⟪h_sees, ⟫rfl, Int.le_refl 0, hS⟩ ?_
clear hS⟪ h_sees⟫
rintro _ M n ⟨⟪h_sees, ⟫rfl, hn0, hS⟩
dsimp only
generalize hQ : Round _ _ _ _ _ = Q0
have h_last : ∀ k : Aeneas.Std.I32, 0 ≤ k.val → PORT_loop data k k = .ok k := fun k hk => by
  unfold PORT_loop
  rw [if_neg (by rw [Aeneas.Std.IScalar.lt_equiv]; exact Int.not_lt.mpr hk)]
unfold PORT_loop
rw [if_pos (by decide)]
by_cases hn : n.val < 3
swap
· rw [if_neg (by rw [Aeneas.Std.IScalar.lt_equiv]; exact hn)]
  refine Sim.ite_yes (by
    have : ¬ (imI32 n < (3 : Achates.I32)) := hn
    simp [this]) ?_
  simp only [Aeneas.Std.bind_ok]
  rw [if_neg (by decide)]
  subst hQ
  exact Sim.leaf (Round.done (Sim.leaf ⟨_, rfl, ⟪⟨⟫rfl⟪, h_sees⟩⟫, hS.after⟩))
rw [if_pos (by rw [Aeneas.Std.IScalar.lt_equiv]; exact hn)]
refine Sim.ite_no (by
    have : imI32 n < (3 : Achates.I32) := hn
    simp [this]) ?_
obtain ⟨a, p', q, ha, h_add, h_load, h_txt⟩ := (h_tab M hS.kept.ready).row rfl hn0 hn
simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, ha]
obtain ⟨vw, hvw, hbs, -⟩ := hS.view.loadAgg
refine Sim.once (Sim.assoc (Sim.step hvw (Sim.assoc (Sim.step h_add (Sim.assoc (Sim.step h_load (Sim.assoc ?_)))))))
refine Sim.port (Aeneas.Std.bind_assoc _ _ _) ?_
⟪carry ⟫refine Sim.call_eq (bstr_startswith0 M vw data hbs q _ h_txt) (by tree_mono) (startswith0_cut data _) ?_
rintro _ M' t6 hsw ⟨hu, rfl⟩
⟪tested
⟫replace hS := hS.quiet hu
cases t6 with
| false =>
  simp only [Bool.false_eq_true, if_false, pure_bind, roundVal]
  refine Sim.port (Aeneas.Std.bind_assoc _ _ _) ?_
  refine Sim.add32 (b := 1#i32) fun n1 h1a h1v => ?_
  rw [h1a, Aeneas.Std.bind_ok]
  subst hQ
  refine Sim.leaf (Round.yield n1 rfl ⟨⟪h_sees, ⟫rfl, ?_, hS⟩ ?_)
  · have : (1#i32 : Aeneas.Std.I32).val = 1 := rfl
    omega
  · have : (1#i32 : Aeneas.Std.I32).val = 1 := rfl
    omega
| true =>
  rw [← startswith0_cut] at hsw
  have h_le := startswith0_le hsw
  clear hsw
  obtain ⟨a', p', q, ha', h_add, h_load, h_txt⟩ := (h_tab M' hS.kept.ready).row rfl hn0 hn
  obtain rfl : a' = a := by simpa using ha'.symm.trans ha
  simp only [if_true, h_last n hn0, Aeneas.Std.bind_ok]
  rw [if_pos (by rw [ge_iff_le, Aeneas.Std.IScalar.le_equiv]; exact hn0)]
  obtain ⟨z, hz, hzv⟩ := strlen_row (Aeneas.Std.Array.to_slice a')
  simp only [ha, Aeneas.Std.bind_ok, hz]
  obtain ⟨N2, hT2, hm2⟩ := hS.after
  refine Sim.assoc (Sim.call (hT2.tell hS.kept) (by tree_mono) ?_)
  rintro t7 _ y hty ⟨rfl, rfl⟩
  obtain ⟨bq, oq, rfl⟩ := region_obj h_txt
  have h_len := Loop.run_strlen_rg h_txt (fun _ _ => rfl)
  rw [cutText_val, cnt_cnt, ← hzv] at h_len
  refine Sim.assoc (Sim.step h_add (Sim.assoc (Sim.step h_load (Sim.assoc (Sim.step h_len ?_)))))
  rw [port_tell_next hty (by omega), Aeneas.Std.bind_ok]
  refine Sim.assoc (Sim.call (stream_seek_skip⟪_seen⟫ H inst h1⟪ sees⟫ _ ⟪h_sees ⟫wd K d hS.kept s v2 N2 hT2 _ contract_mp_cancel_test
    contract_mp_msg c_fill_buffer h_fill c_seek h_seek c_get_size h_size) (by tree_mono) ?_)
  rintro r M3 ⟨r1, h2, v3⟩ - ⟨⟪⟨⟫-⟪, h_sees⟩⟫, hA3⟩
  simp only [pure_bind, roundVal, Aeneas.Std.uncurry_apply_pair]
  subst hQ
  exact Sim.leaf (Round.done (Sim.leaf ⟨_, rfl, ⟪⟨⟫rfl⟪, h_sees⟩⟫, After.next hm2 hA3⟩))
