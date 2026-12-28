obtain ⟨b, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
first
  | strict obtain ⟨i, k, rfl, rfl, hpv, hk⟩ := hS.lavf h_fn
  | strict obtain ⟨c, i, k, rfl, hpv, hA, h_cookie, h_read, -⟩ := hS.cb h_fn
tree_unfold
unfold PORT
simp only [hpv]
BACK
leaf_run
