obtain ⟨c0, o, rfl, -⟩ := id h_buf
obtain ⟨b0, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_steps
refine Sim.loop_both (rf := fun s : H × ROOT.stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Aeneas.Std.Usize => PORT_loop inst s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 false)
  (s := (h, v_s, s_buf, NUM1, 0#usize))
  (fun b M s => ⟪sees M.world s.1 ∧ ⟫b = (Ptr.obj c0 (o + s.2.2.2.2.val), imI32 s.2.2.2.1) ∧
    (0 ≤ NUM1.val ∧ 0 ≤ s.2.2.2.1.val ∧ s.2.2.2.2.val + s.2.2.2.1.val = NUM1.val ∨ NUM1.val < 0 ∧ s.2.2.2.1.val = NUM1.val ∧ s.2.2.2.2.val = 0) ∧
    Reads INIT wd K d m (b0 :: r :: P) (Ptr.obj c0 o) (max NUM1.val 0) s_buf.val b0 s.2.1 s.2.2.2.2.val s.2.2.1.val M)
  (fun s => s.2.2.2.1.val.toNat)
  (fun b M y => ⟪sees M.world y.1 ∧ ⟫b.2 = imI32 y.2.2.2 ∧ (0 ≤ NUM1.val ∧ 0 ≤ y.2.2.2.val ∧ y.2.2.2.val ≤ NUM1.val ∨ NUM1.val < 0 ∧ y.2.2.2.val = NUM1.val) ∧
    Reads INIT wd K d m (b0 :: r :: P) (Ptr.obj c0 o) (max NUM1.val 0) s_buf.val b0 y.2.1 (NUM1.val - y.2.2.2.val) y.2.2.1.val M)
  ⟨⟪h_sees, ⟫by simp, by rcases Int.lt_or_le NUM1.val 0 with h | h <;> simp [h], r, pp, P, .start h_buf (by change _ = NUM1.val.toNat; omega) (by omega) h_buf_off _, hS⟩ ?_ ?_
· clear hS⟪ h_sees⟫
  rintro _ M ⟨h1, s1, mem, l, k⟩ ⟨⟪h_sees, ⟫rfl, hk, r', pp', P', hw0, hS⟩
  generalize hP : Round _ _ _ _ _ = P0
  dsimp only at hS hw0 hk⟪ h_sees⟫ ⊢
  replace h_buf := (h_buf.moved hw0.moved (fun b o h => (h_buf_off b o h).1)).sub (k := k.val) (l := l.val.toNat) (by change _ ≤ NUM1.val.toNat; omega)
  replace h_buf_off : Outside K (b0 :: r' :: P') (Ptr.obj c0 (o + k.val)) := fun b i he => by cases he; exact hw0.out _ _ rfl
  have hlen : l.val.toNat + k.val ≤ mem.length := by
    have := hw0.filled.length
    replace h_buf_room : NUM1.val ≤ s_buf.val.length := h_buf_room
    change _ ≤ mem.val.length
    omega
  unfold PORT_loop
  tree_run
  · subst hP
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, by dsimp only; omega, r', pp', P', by
      rw [show NUM1.val - l.val = k.val by omega]; exact hw0, hS⟩
  · rename_i hl1 part back h_part h_back x h2 s2 s3 r2 pp2 P2 hw hx
    have h0 := hw.nonneg
    replace hl1 : ¬¬ 0 < l.val := hl1
    replace hx : x.val ≤ 0 := hx
    subst hP
    refine Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫rfl, by dsimp only; omega, r2, pp2, P2, ?_, hS⟩
    refine hw0.next hw (by change NUM1.val ≤ s_buf.length at h_buf_room; change _ ≤ (s_buf.length : Int); omega)
      (by change l.val = _; omega) (h_part.1.trans (by simp)) ((h_back _).trans (by simp)) (by dsimp only; omega)
  · rename_i hl1 part back h_part h_back x h2 s2 s3 r2 pp2 P2 hx M1 hw z hz hzv z' hz' hzv'
    have h0 := hw.nonneg
    replace hl1 : ¬¬ 0 < l.val := hl1
    have hxl := hw.filled.le
    replace hxl : x.val ≤ l.val := hxl
    replace hx : ¬ x.val ≤ 0 := hx
    have hxu : ((Aeneas.Std.IScalar.hcast .Usize x : Aeneas.Std.Usize).val : Int) = x.val := ImageOmega.usize_i32 x h0
    subst hP
    refine Sim.leaf ⟨(_, _, _, _, _), rfl, ⟨⟪h_sees, ⟫?_, by dsimp only; omega, r2, pp2, P2, ?_, hS⟩, by dsimp only; omega⟩
    · refine Prod.ext (congrArg (Ptr.obj c0) ?_) rfl
      change o + k.val + x.val * 1 = o + z'.val
      omega
    · refine hw0.next hw (by change NUM1.val ≤ s_buf.length at h_buf_room; change _ ≤ (s_buf.length : Int); omega)
        (by change l.val = _; omega) (h_part.1.trans (by simp)) ((h_back _).trans (by simp)) (by dsimp only; omega)
· clear hS⟪ h_sees⟫
  rintro ⟨p', l'⟩ M ⟨h1, s1, mem, l⟩ - ⟨⟪h_sees, ⟫hl, hk, r', pp', P', hw0, hS⟩
  dsimp only at hl hk hw0 hS⟪ h_sees⟫ ⊢
  subst hl
  tree_run
  rename_i z hz hzv
  subst hP
  ⟪refine Sim.leaf_seen h_sees ?_
  ⟫refine Sim.leaf ⟨_, rfl, Wrote.after hw0 hS hzv hS.after_self⟩
