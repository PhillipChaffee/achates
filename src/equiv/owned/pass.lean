first
  | strict obtain ⟨b, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics Nowhere
  | strict obtain ⟨b, r, pp, P, rfl, rfl, hS, h_end⟩ := h_s.loose h_statics
refine Sim.equal ?_
generalize hP : Ret _ = P0
first
  | strict obtain ⟨c, start, stop, ip, iv, N', hpv, rfl, hA, hB, hC, hD, hI⟩ := hS.slice (.inl h_fn)
  | strict obtain ⟨c, start, stop, ip, iv, N', hpv, rfl, hA, hB, hC, hD, hI⟩ := hS.slice (.inr (.inl h_fn))
  | strict obtain ⟨c, w, ip, iv, N', hpv, hiv, rfl, hA, hB, hI⟩ := hS.aes (.inl h_fn)
  | strict obtain ⟨c, w, ip, iv, N', hpv, hiv, rfl, hA, hB, hI⟩ := hS.aes (.inr (.inl h_fn))
tree_unfold
unfold PORT
simp only [hpv]
try simp only [hiv]
try priv_dsimp
try rw [Equiv.i64_max]
BACK
inner_run
