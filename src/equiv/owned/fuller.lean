obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_steps
refine Sim.loop_both (rf := fun s => PORT_loop inst s.1 s.2 NUM1) (s := (h, v_s))
  (fun _ M s => ⟪sees M.world s.1 ∧ ⟫Runs INIT wd K d m (b :: r :: P) Nowhere b s.2 M)
  (fun s => 2 ^ 32 - (avail s.2).val)
  (fun _ M s => ⟪sees M.world s.1 ∧ ⟫Runs INIT wd K d m (b :: r :: P) Nowhere b s.2 M) ⟨⟪h_sees, ⟫r, pp, P, hS⟩ ?_ ?_
· clear * - h_ask h_fill contract_mp_msg contract_mp_cancel_test
  rintro _ M ⟨h1, s1⟩ ⟨⟪h_sees, ⟫r', pp', P', hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS⟪ h_sees⟫ ⊢
  unfold PORT_loop
  tree_run
clear hS⟪ h_sees⟫
rintro _ M ⟨h1, s1⟩ - ⟨⟪h_sees, ⟫r', pp', P', hS⟩
dsimp only at hS⟪ h_sees⟫ ⊢
tree_run
