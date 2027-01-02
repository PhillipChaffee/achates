obtain ⟨c0, o, hbuf0⟩ : ∃ c0 o, BUF = .obj c0 o := by obtain ⟨b, o, _, h, -⟩ := h_buf; exact ⟨b, o, h⟩
subst hbuf0
obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_run
tree_norm
port_ok (port_has_write _)
port_yes (by tree_num)
replace h_len : 0 ≤ NUM1.val := h_len
replace h_buf_room : NUM1.val ≤ s_buf.val.length := h_buf_room
replace h_buf : Region m (.obj c0 o) (s_buf.val.take NUM1.val.toNat) := h_buf
refine Sim.loop_both (rf := fun s : H × ROOT.stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.Usize =>
    PORT_loop inst s.1 s.2.1 s_buf s.2.2.1 s.2.2.2 false)
  (b := (none, Ptr.obj c0 o, imI32 NUM1)) (s := (h, v_s, NUM1, 0#usize))
  (fun b M s => ⟪sees M.world s.1 ∧ ⟫b = (none, Ptr.obj c0 (o + s.2.2.2.val), imI32 s.2.2.1) ∧
    (0 ≤ s.2.2.1.val ∧ s.2.2.2.val + s.2.2.1.val = NUM1.val) ∧
    Runs INIT wd K d m (b0 :: r :: P) Nowhere b0 s.2.1 M)
  (fun s => s.2.2.1.val.toNat)
  (fun b M y => ⟪sees M.world y.1 ∧ ⟫b.1 = (if y.2.2 = true then some (imI32 (-1)#i32) else none) ∧
    Runs INIT wd K d m (b0 :: r :: P) Nowhere b0 y.2.1 M)
  ⟨⟪h_sees, ⟫by simp, ⟨h_len, by simp⟩, r, pp, P, hS⟩ ?_ ?_
· clear hS⟪ h_sees⟫
  rintro _ M ⟨h1, s1, l, k⟩ ⟨⟪h_sees, ⟫rfl, hk, r', pp', P', hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS hk⟪ h_sees⟫ ⊢
  have h_buf1 : Region M (.obj c0 (o + k.val)) ((s_buf.val.drop k.val).take l.val.toNat) := by
    have h1 := Loop.region_drop (hS.moved.region_at (fun b i he => ⟨h_buf_off b i he, fun _ hc => hc⟩) h_buf) k.val
      (by simp; omega)
    rw [List.drop_take] at h1
    rwa [show l.val.toNat = NUM1.val.toNat - k.val by omega]
  have h_off1 : ∀ b i, Ptr.obj c0 (o + k.val) = .obj b i → b ∉ b0 :: r' :: P' := fun b i he hc => by
    obtain ⟨_, _, _, hb, hb1, -⟩ := h_buf
    cases hb; cases he
    have hlt := (Array.getElem?_eq_some_iff.mp hb1).1
    exact (hS.moved.own _ hc).elim (h_buf_off _ _ rfl) fun h => by omega
  have hklen : k.val + l.val ≤ (s_buf.length : Int) := by
    change NUM1.val ≤ (s_buf.length : Int) at h_buf_room; omega
  have hkl : k.val ≤ s_buf.length := by change NUM1.val ≤ (s_buf.length : Int) at h_buf_room; omega
  unfold PORT_loop
  tree_run
  rename_i hl1 part hpart h_part w h2 s2 r2 pp2 P2 hle hw z hz hzv M1 l1 hl1 hlv k1 hk1 hkv
  replace hle : w.val ≤ l.val := hle
  replace hw : ¬ w.val ≤ 0 := hw
  have hwu : ((Aeneas.Std.IScalar.hcast .Usize w : Aeneas.Std.Usize).val : Int) = w.val := ImageOmega.usize_i32 w (by omega)
  subst hP
  refine Sim.leaf ⟨(_, _, _, _), rfl, ⟨⟪h_sees, ⟫?_, by dsimp only; omega, hS.runs rfl rfl rfl rfl⟩, by dsimp only; omega⟩
  refine congrArg (fun i => (none, Ptr.obj c0 i, _)) ?_
  change o + k.val + w.val * 1 = o + k1.val
  omega
· clear hS⟪ h_sees⟫
  rintro ⟨o1, _⟩ M ⟨h1, s1, failed⟩ hr ⟨⟪h_sees, ⟫ho, r', pp', P', hS⟩
  dsimp only at ho hS⟪ h_sees⟫ ⊢
  subst ho
  cases failed
  all_goals tree_run
