obtain ⟨b0, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
obtain ⟨c, st, sz, cur, rfl, hpv⟩ := hS.concat (.inl h_fn)
tree_unfold
unfold PORT
simp only [hpv]
BACK
tree_steps
refine Sim.loop_both (rf := fun s : H × ROOT.stream_concat.Priv × Aeneas.Std.I32 =>
    PORT_loop inst s.1 s_buf NUM1 v_s.seekable s.2.1 s.2.2 false)
  (s := (h, ⟨st, sz, cur⟩, 0#i32))
  (fun b M s => ⟪sees M.world s.1 ∧ ⟫b = (none, ()) ∧
    ∃ P', Loose INIT wd K (d + 1) m (b0 :: P) Nowhere b0 q (.obj c 0) P' (withPriv v_s (.Concat s.2.1)) (numsOf v_s) M)
  (fun s => s.2.1.streams.val.length - s.2.1.cur.val.toNat)
  (fun b M y => ⟪sees M.world y.1 ∧ ⟫b.1 = some (imI32 y.2.2.2) ∧ Got BUF NUM1.val s_buf.val (imI32 y.2.2.2) M y.2.2.2 y.2.1.val ∧
    ∃ P', Loose INIT wd K (d + 1) m (b0 :: P) (Span BUF y.2.2.2.val.toNat) b0 q (.obj c 0) P'
      (withPriv v_s (.Concat y.2.2.1)) (numsOf v_s) M)
  ⟨⟪h_sees, ⟫rfl, P, by dsimp only; rw [withPriv_self hpv]; exact hS⟩ ?_ ?_
· clear hS hpv⟪ h_sees⟫
  have h_last : ∀ h b sk p r, PORT_loop inst h b NUM1 sk p r true = .ok (h, b, p, r) := by
    intro h b sk p r
    unfold PORT_loop
    rfl
  rintro _ M ⟨h1, ⟨st, sz, cur⟩, res⟩ ⟨⟪h_sees, ⟫rfl, P', hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS⟪ h_sees⟫ ⊢
  have h_out := h_buf_off.moved hS.moved h_buf
  have h_wr := h_buf.moved hS.moved fun b o he => (h_buf_off b o he).1
  replace h_buf_off := h_out
  replace h_buf := h_wr
  unfold PORT_loop
  obtain ⟨ab, num, hA, hB, hC, hnum, hlt, hD, h0, h1', hj, -⟩ := hS.strung (.inl h_fn)
  obtain ⟨ip, A, N1, B, hptr, hI⟩ := hj _ (at_usize h0 h1')
  iterate 6 inner_run1
  rename_i res1 f1 s1 mem1 N2 x
  clear hA hB hC hD hj hptr
  tree_port
  priv_dsimp
  generalize h_st : st.set _ s1 = st1 at hS ⊢
  have h_sl : st1.val.length = st.val.length := by rw [← h_st]; simp
  obtain ⟨ab, num1, hA, hB, hC, hnum1, hlt1, hD, h0, h1', hj, hput⟩ := hS.strung (.inl h_fn)
  have h_len := len_i32 hnum1 hlt1
  obtain ⟨hx, hx0, hF⟩ := id hq
  change _ = (_ : Aeneas.Std.I32) at hx
  simp only [i32_imI32] at hx
  subst hx
  simp only [h_len, h_last, Aeneas.Std.lift]
  inner_run
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, hq, _, hS⟩
  · rename_i hr0 _ hlast z hz hzv
    obtain ⟨M2, hst, hS2⟩ := hput z (by img_omega) (by img_omega)
⟪    see hst
⟫    refine Sim.step hst ?_
    have hr : res1 = 0#i32 := by simpa using ‹_›
    subst hr
    replace hS := hS2.none (Span.zero _ (by decide))
    obtain rfl := hq.none
    clear hS2 hput hA hB hC hD hj
    obtain ⟨ab, num2, hA, hB, hC, hnum2, hlt2, hD, h0', h2', hj, -⟩ := hS.strung (.inl h_fn)
    obtain ⟨ip, A2, N3, B2, hptr, hI⟩ := hj _ (at_usize h0' h2')
    inner_run
    all_goals
      subst hP
      rename_i h3 _ _
      exact Sim.leaf ⟨(_, _, _), rfl, ⟨⟪h_sees, ⟫rfl, _, hS⟩, by dsimp only; simp; img_omega⟩
  · subst hP
    simp only [if_true]
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, hq, _, hS⟩
· clear hS⟪ h_sees⟫
  rintro b M ⟨h1, mem, p, res⟩ - ⟨⟪h_sees, ⟫hb, hq, P', hS⟩
  dsimp only at hb hq hS⟪ h_sees⟫ ⊢
  rw [hb]
  inner_run
