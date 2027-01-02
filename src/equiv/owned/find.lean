obtain ⟨b0, r, pp, P, rfl, rfl, hS, h_end⟩ := h_s.loose h_statics
refine Sim.equal ?_
generalize hP : Ret _ = P0
obtain ⟨c, st, sz, cur, rfl, hpv⟩ := hS.concat (.inr (.inl h_fn))
tree_unfold
unfold PORT
simp only [hpv]
BACK
tree_steps
refine Sim.loop_both (rf := fun s : H × ROOT.stream_concat.Priv × Aeneas.Std.I64 × Aeneas.Std.I64 × Aeneas.Std.I32 =>
    PORT_find_loop inst s.1 s.2.1 NUM1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 false)
  (s := (h, ⟨st, sz, cur⟩, 0#i64, 0#i64, 0#i32))
  (fun b M s => ⟪sees M.world s.1 ∧ ⟫b = (imI64 s.2.2.1, imI64 s.2.2.2.1, imI32 s.2.2.2.2) ∧ 0 ≤ s.2.2.2.2.val ∧
    ∃ P', Loose INIT wd K (d + 1) m (b0 :: P) Nowhere b0 (.obj r 0) (.obj c 0) P' (withPriv v_s (.Concat s.2.1)) (numsOf v_s) M)
  (fun s => s.2.1.streams.val.length - s.2.2.2.2.val.toNat)
  (fun b M y => ⟪sees M.world y.2.1 ∧ ⟫b.2.1 = imI64 y.1 ∧
    ∃ P', Loose INIT wd K (d + 1) m (b0 :: P) Nowhere b0 (.obj r 0) (.obj c 0) P'
      (withPriv v_s (.Concat y.2.2)) (numsOf v_s) M)
  ⟨⟪h_sees, ⟫rfl, Int.le_refl 0, P, by dsimp only; rw [withPriv_self hpv]; exact hS⟩ ?_ ?_
· clear hS hpv h_end⟪ h_sees⟫
  have h_last : ∀ h p a b n, PORT_find_loop inst h p NUM1 a b n true = .ok (b, h, p) := by
    intro h p a b n
    unfold PORT_find_loop
    rfl
  rintro _ M ⟨h1, ⟨st, sz, cur⟩, next, base, n⟩ ⟨⟪h_sees, ⟫rfl, h_n, P', hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS h_n⟪ h_sees⟫ ⊢
  unfold PORT_find_loop
  obtain ⟨ab, num, hA, hB, hC, hnum, hlt, hD, h0, h1', hj, hput⟩ := hS.strung (.inr (.inl h_fn))
  have h_len := len_i32 hnum hlt
  priv_dsimp
  simp only [h_len, h_last, Aeneas.Std.lift]
  inner_run
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, _, hS⟩
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, _, hS⟩
  obtain ⟨M2, hst, hS2⟩ := hput n h_n (by img_omega)
  clear hS hput hA hB hC hD hj h_len
  rename' hS2 => hS
⟪  see hst
⟫  refine Sim.step hst ?_
  obtain ⟨ab, num1, hA, hB, hC, hnum1, hlt1, hD, h0, h1', hj, -⟩ := hS.strung (.inr (.inl h_fn))
  obtain ⟨ip, A, N1, B, hptr, hI⟩ := hj _ (at_usize h0 h1')
  inner_run
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, _, hS⟩
  · subst hP
    exact Sim.leaf ⟨(_, _, _, _, _), rfl, ⟨⟪h_sees, ⟫rfl, by dsimp only; img_omega, _, hS⟩, by dsimp only; simp; img_omega⟩
· clear hS⟪ h_sees⟫
  rintro b M ⟨base, h1, ⟨st, sz, cur⟩⟩ - ⟨⟪h_sees, ⟫hb, P', hS⟩
  dsimp only at hb hS⟪ h_sees⟫ ⊢
  rw [hb]
  obtain ⟨ab, num, hA, hB, hC, hnum, hlt, hD, h0, h1', hj, -⟩ := hS.strung (.inr (.inl h_fn))
  obtain ⟨ip, A, N1, B, hptr, hI⟩ := hj _ (at_usize h0 h1')
  priv_dsimp
  inner_run
  all_goals
    clear hA hB hC hD hj hptr
    obtain ⟨ab, num, hA, hB, hC, hnum, hlt, hD, h0, h1', hj, -⟩ := hS.strung (.inr (.inl h_fn))
    obtain ⟨ip, A, N1, B, hptr, hI⟩ := hj _ (at_usize h0 h1')
    tree_port
    priv_dsimp
    inner_run
