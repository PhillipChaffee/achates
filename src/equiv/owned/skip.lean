obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_steps
refine Sim.loop_end (rf := fun s => PORT_loop inst s.1 s.2.1 s.2.2 true) (s := (h, v_s, NUM1))
  (fun b M s => ⟪sees M.world s.1 ∧ ⟫b = (none, imI64 s.2.2) ∧ Runs INIT wd K d m (b0 :: r :: P) Nowhere b0 s.2.1 M)
  (fun s => 2 * s.2.2.val.toNat + (1 - (avail s.2.1).val))
  (Ret fun b M y => ⟪sees M.world y.2.1 ∧ ⟫y.1 = b.1.getD true ∧ Runs INIT wd K d m (b0 :: r :: P) Nowhere b0 y.2.2 M) ⟨⟪h_sees, ⟫rfl, r, pp, P, hS⟩ ?_ ?_
· clear * - h_fill contract_mp_msg contract_mp_cancel_test
  rintro _ M ⟨h1, s1, NUM1⟩ ⟨⟪h_sees, ⟫rfl, r', pp', P', hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS⟪ h_sees⟫ ⊢
  unfold PORT_loop
  tree_run
clear hS⟪ h_sees⟫
rintro ⟨_ | x, _⟩ M ⟨⟨x', h1, s1⟩, hr, ⟪h_sees, ⟫hq, r', pp', P', hS⟩
all_goals
  dsimp only at hS hr hq⟪ h_sees⟫ ⊢
  rw [hr]
  tree_run
