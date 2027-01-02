refine Sim.equal ?_
tree_unfold
unfold PORT
have hl0 := Locals.none h_s h_statics
⟪carry ⟫refine Sim.step_ex2 (Q := fun c1 M => ∃ nb, c1 = .obj nb 0 ∧ Locals INIT wd K d m s v_s N [nb] M ∧
  Host.Writable M (.obj nb 0) 1 1 ∧ Outside K N (.obj nb 0)) ?_ ?_
· obtain ⟨M', nb, h1, h2, h3, h4, -⟩ := hl0.push (sz := 1) (al := 1) (by decide)
  exact ⟨_, _, h1, nb, rfl, h2, h3, h4⟩
rintro _ M ⟨nb, rfl, hl, hw, ho⟩
⟪tested
⟫refine Sim.assoc ?_
⟪carry ⟫refine Sim.step_ex (hl.undefine (by simp) hw) ?_
rintro M1 ⟨hl1, hm1⟩
⟪tested
⟫replace hw := hw.moved hm1 (by simp)
refine Locals.pop⟪_seen⟫ (L := [nb]) hl1 ?_
obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := hl1.tree.held hl1.kept Nowhere
clear hl hl0 hm1
have h_buf := hw
have h_buf_off := ho
generalize hP : Ret _ = P0
dsimp only
tree_run
