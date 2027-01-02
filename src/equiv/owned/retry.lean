obtain ⟨b, pp, P, rfl, rfl, hS0⟩ := h_s.loose h_statics Nowhere
obtain ⟨c, w, rfl, hpv⟩ := hS0.file h_fn
rw [← withPriv_self hpv] at hS0
refine Sim.equal ?_
tree_unfold
unfold PORT ROOT.stream_file.fill_poll ROOT.stream_file.priv_fd
simp only [hpv]
BACK
refine Sim.scope⟪_seen⟫ (by decide) ?_
intro nb M hnb hlt hm hw⟪ hwd
have h_sees : sees M.world h := seen_carry h_sees hwd⟫
have hS := hS0.enter hm (fun i j => i = nb ∨ Nowhere i j)
have hn : nb ∉ b :: P := fun hc => absurd (hS0.apart _ hc).1 (by omega)
have hK : ¬ K nb := fun hc => absurd (hS0.kept.1 _ hc) (by omega)
have h_off : ∀ c o, BUF = .obj c o → c ∉ b :: P ∧ c ≠ nb ∧ ¬ K c := by
  intro c o hc
  obtain ⟨h1, h2⟩ := h_buf_off c o hc
  subst hc
  exact ⟨h1, by have := h_buf.lt; omega, h2⟩
have h_buf1 : Host.Writable M BUF (SInt.toInt (imI32 NUM1)).toNat 1 := h_buf.moved hm (by simp)
have h_end : ∀ (r : Aeneas.Std.I32) (h1 : H) (p1 : ROOT.backend.Priv) (t' : Aeneas.Std.Slice Aeneas.Std.U8) (M1 : Mem),
    Loose INIT wd K d M (b :: P) (fun i j => i = nb ∨ Span BUF (SInt.toInt (imI32 r)).toNat i j) b q (.obj c 0) P
      (withPriv v_s p1) (numsOf v_s) M1 →
    BufFilled M1 BUF (SInt.toInt (imI32 NUM1)) (SInt.toInt (imI32 r)) s_buf.val t'.val →⟪ sees M1.world h1 →⟫
    Sim (fun (x : Achates.I32) (m' : Mem) (y : Aeneas.Std.Result (Aeneas.Std.I32 × H × ROOT.stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) =>
        ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) → ⟪m''.world = m'.world → ⟫Ret (fun r m' y => ⟪(⟫ReadOf wd K d m (.obj b 0) q (b :: P) BUF (imI32 NUM1) s_buf.val r m' y.1 y.2.2.1 y.2.2.2.val ∧
          y.2.2.1 = withPriv v_s y.2.2.1.priv_⟪) ∧ sees m'.world y.2.1⟫) x m'' y)
      (fun _ => pure (imI32 r)) M1 (.ok (r, h1, withPriv v_s p1, t')) := fun r h1 p1 t' M1 hL hF⟪ hs⟫ =>
  Sim.leaf fun m'' h2⟪ h3⟫ => ⟨_, rfl, ⟪⟨⟫hS0.read_scoped hnb hlt hm h_buf hL hF rfl (Int.le_refl _) rfl rfl (h2 _ _ _ hL.moved)⟪, seen_carry hs h3⟩⟫⟩
generalize hP : (fun (x : Achates.I32) (m' : Mem) (y : Aeneas.Std.Result _) => _) = P0 at h_end ⊢
inner_run1
inner_run1
file_open
inner_run1
inner_run1
mem_is M
apply Sim.joined (Inv := fun M1 (h1 : H) => Loose INIT wd K d _ (b :: P) (fun i j => i = nb ∨ Nowhere i j) b q (.obj c 0) P
    (withPriv v_s (.File w)) (numsOf v_s) M1⟪ ∧ sees M1.world h1⟫)
  (r := fun h1 => PORT_loop inst h1 v_s s_buf NUM1 w.fd 0#i32 false 0#i32)
· intro h_loop
  cases hu : w.use_poll with
  | false =>
    iterate 2
      tree_port
      try simp only [Bool.false_eq_true, ite_false]
    tree_port
    exact h_loop _ _ ⟪⟨⟫hS⟪, h_sees⟩⟫
  | true =>
    simp only [ite_true]
    inner_run1
    inner_run1
    host_call
    rintro r M1 ⟨x, h1⟩ - ⟨⟪⟨⟫hq, hx⟩⟪, h_sees⟩⟫
    dsimp only at hx ⊢
    obtain ⟨x', rfl⟩ := ex_i32 r
    rw [i32_imI32] at hx
    subst hx
    replace hw := hw.moved (moved_unchanged hq [] Nowhere) (by simp)
    replace hS := hS.quiet hq
    file_open
    inner_run1
    local_put 0 (imI32 w.fd) f1 keeps []
    local_put 4 (1 : Achates.I16) f2 keeps [f1]
    local_put 6 (0 : Achates.I16) f3 keeps [f1, f2]
    local_put 8 (imI32 x) f4 keeps [f1, f2, f3]
    local_put 12 (1 : Achates.I16) f5 keeps [f1, f2, f3, f4]
    local_put 14 (0 : Achates.I16) f6 keeps [f1, f2, f3, f4, f5]
    host_call
    rintro r M2 ⟨ready, h2⟩ - ⟨⟪⟨⟫hq, rv, f7, hv⟩⟪, h_sees⟩⟫
    dsimp only at hv ⊢
    replace hS := hS.local_wrote hq hn hK (fun _ => .inl rfl)
    replace hw := hw.moved (moved_unchangedIn hq [] (by simp) (by simp)) (by simp)
    refine Sim.step (hw.step (o := 0) (k := 1) (es := 8) (by decide) (by decide)) ?_
    refine Sim.step (hw.step (o := 8) (k := 6) (es := 1) (by decide) (by decide)) ?_
    refine Sim.step f7.load ?_
    cases ready with
    | true =>
      refine Sim.ite (fun _ => ?_) (fun hr => absurd (hv.1 rfl) (by simpa using hr))
      iterate 2
        tree_port
        try simp only [ite_true]
      refine Sim.port (congrArg (fun v => Aeneas.Std.Result.ok ((-1)#i32, h2, v, s_buf)) (withPriv_self hpv).symm) ?_
      exact h_end (-1)#i32 h2 (.File w) s_buf _ (hS.widen _ (fun i j h => .inl (h.resolve_right id)))
        (BufFilled.none' (h_buf1.moved hS.moved fun c o he => (h_off c o he).1) (by simp only [img] at *; img_omega) (by simp only [img]; decide) _)⟪ h_sees⟫
    | false =>
      refine Sim.ite (fun hr => absurd (hv.2 (by simpa using hr)) (by simp)) (fun _ => ?_)
      iterate 2
        tree_port
        try simp only [Bool.false_eq_true, ite_false]
      tree_port
      exact h_loop _ _ ⟪⟨⟫hS⟪, h_sees⟩⟫
· intro M1 h1 ⟪⟨⟫hS⟪, h_sees⟩⟫
  refine Sim.port (congrArg (fun v => PORT_loop inst h1 v s_buf NUM1 w.fd 0#i32 false 0#i32)
    (withPriv_self hpv).symm) ?_
  refine Sim.loop_into (rf := fun s : H × ROOT.stream_file.Priv × Aeneas.Std.I32 =>
      PORT_loop inst s.1 (withPriv v_s (.File s.2.1)) s_buf NUM1 w.fd 0#i32 false s.2.2)
    (s := (h1, w, 0#i32))
    (fun b' M1 s => b' = (none, imI32 s.2.2) ∧ 0 ≤ s.2.2.val ∧ s.2.1.fd = w.fd ∧
      Loose INIT wd K d M (b :: P) (fun i j => i = nb ∨ Nowhere i j) b q (.obj c 0) P
        (withPriv v_s (.File s.2.1)) (numsOf v_s) M1⟪ ∧ sees M1.world s.1⟫)
    (fun s => (10 - s.2.2.val).toNat) ⟨rfl, Int.le_refl _, rfl, hS⟪, h_sees⟫⟩ ?_
  clear hS⟪ h_sees⟫
  rintro _ M1 ⟨h1, w1, rt⟩ ⟨rfl, h0, hfd, hS⟪, h_sees⟫⟩
  dsimp only at h0 hfd hS ⊢
  have h_last : ∀ h v t r rt, PORT_loop inst h v t NUM1 w.fd r true rt = .ok (r, h, v, t) := by
    intro h v t r rt
    unfold PORT_loop
    rfl
  generalize hQ : Round _ _ _ _ _ = Q0
  unfold PORT_loop
  have h_max : ROOT.stream_file.MAX_RETRIES = 10#i32 := by unfold ROOT.stream_file.MAX_RETRIES; rfl
  simp only [h_max, Bool.false_eq_true, ite_false]
  have h_stop : ∀ (w' : ROOT.stream_file.Priv) (h' : H) (M' : Mem),
      Loose INIT wd K d M (b :: P) (fun i j => i = nb ∨ Nowhere i j) b q (.obj c 0) P
        (withPriv v_s (.File w')) (numsOf v_s) M' →⟪ sees M'.world h' →⟫
      Q0 (ForInStep.done (none, imI32 rt)) M' (.ok (0#i32, h', withPriv v_s (.File w'), s_buf)) := by
    intro w' h' M' hL⟪ hs⟫
    subst hQ
    have h_buf := h_buf1.moved hL.moved fun c o he => (h_off c o he).1
    exact h_end 0#i32 h' (.File w') s_buf M' (hL.widen _ (fun i j h => .inl (h.resolve_right id)))
      (BufFilled.none' h_buf (by simp only [img] at *; img_omega) (by simp only [img]; decide) _)⟪ hs⟫
  by_cases hrt : rt.val < 10
  · rw [if_pos (show rt < 10#i32 by scalar_tac)]
    file_open
    rw [hfd] at h_fd
    inner_run1
    inner_run1
    inner_run1
    inner_run1
    inner_run1
    replace h_buf := h_buf1.moved hS.moved fun c o he => (h_off c o he).1
    host_call
    rintro x M2 ⟨y, h2, t2⟩ - ⟨⟪⟨⟫hx, hlo, hR⟩⟪, h_sees⟩⟫
    dsimp only at hx hR ⊢
    obtain ⟨x', rfl⟩ := Equiv.ex_i64 x
    simp only [img, i32_imI32, i64_imI64] at hx hlo hR ⊢
    subst hx
    have h_kept := i64_kept hlo hR.1 (by simp only [img] at *; img_omega)
    rw [← h_kept] at hR
    obtain ⟨y, h_y⟩ : ∃ y : Aeneas.Std.I32, y = Aeneas.Std.IScalar.cast .I32 x' := ⟨_, rfl⟩
    rw [← h_y] at h_kept hR ⊢
    have h_next : ∃ rt1 : Aeneas.Std.I32, (rt + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = Aeneas.Std.Result.ok rt1 ∧ rt1.val = rt.val + 1 := by
      have h := Aeneas.Std.I32.add_spec (x := rt) (y := 1#i32) (by scalar_tac) (by scalar_tac)
      obtain ⟨z, h1, h2⟩ := spec_exists h
      exact ⟨z, h1, by simpa using h2⟩
    obtain ⟨rt1, h_rt1, h_rtv⟩ := h_next
    refine Sim.ite_binds (by simp only [decide_eq_true_eq]) (fun hy => ?_) (fun hy => ?_)
    · skip
      obtain ⟨hS, hF⟩ := hS.read_on hR h_buf (fun c o he => ⟨(h_off c o he).1, (h_off c o he).2.2⟩)
        (fun i j => i = nb ∨ Span BUF y.val.toNat i j) (fun i j h => .inl (h.resolve_right id)) (fun i j h => .inr h)
      iterate 2 tree_port
      refine Sim.port (bind_ok_of h_rt1 _) ?_
      refine Sim.port (h_last _ _ _ _ _) ?_
      simp only [img] at h_end
      refine Sim.val ?_
      sim_norm
      refine Sim.leaf ?_
      subst hQ
      exact h_end y h2 (.File w1) t2 _ hS hF⟪ h_sees⟫
    · obtain rfl : s_buf = t2 := by
        have := hR.nothing (by scalar_tac)
        exact Aeneas.Std.Slice.ext _ _ this.symm
      obtain ⟨hS, -⟩ := hS.read_on hR h_buf (fun c o he => ⟨(h_off c o he).1, (h_off c o he).2.2⟩)
        (fun i j => i = nb ∨ Nowhere i j) (fun i j h => h) (fun i j h => absurd h (Span.zero _ (by scalar_tac) i j))
      clear hR
      have h_on : ∀ (w' : ROOT.stream_file.Priv) (h' : H) (M' : Mem), w'.fd = w.fd →
          Loose INIT wd K d M (b :: P) (fun i j => i = nb ∨ Nowhere i j) b q (.obj c 0) P
            (withPriv v_s (.File w')) (numsOf v_s) M' →⟪ sees M'.world h' →⟫
          Q0 (ForInStep.yield (none, imI32 rt1)) M' (PORT_loop inst h'
            (withPriv v_s (.File w')) s_buf NUM1 w.fd 0#i32 false rt1) := by
        intro w' h' M' hw' hL⟪ hs⟫
        subst hQ
        exact Round.yield (h', w', rt1) rfl ⟨rfl, by dsimp only; omega, hw', hL⟪, hs⟫⟩ (by dsimp only; omega)
      unfold ROOT.stream_file.fill_retry_ends ROOT.stream_file.fill_grew ROOT.stream_file.fill_stops ROOT.stream_file.warn_grew
      simp only [stream_eta]
      simp only [stream_priv]
      inner_run1
      port_norm
      refine Sim.call (stream_file_get_size_owned⟪_seen⟫ H inst h2 ⟪h_sees ⟫hS h_fn contract_fstat) (by tree_mono) ?_
      rintro x M3 ⟨y1, h3, v3⟩ - ⟨⟪⟨⟫⟨hy1, hv3⟩⟪, h_sees⟩⟫, hS⟩
      dsimp only at hy1 hv3 ⊢
      subst hy1 hv3
      obtain ⟨sz, rfl⟩ := Equiv.ex_i64 x
      rcases w1 with ⟨fd1, close1, poll1, regular1, appending1, orig1, cancel1⟩
      dsimp only at hfd
      by_cases h_sz : orig1 < sz
      all_goals
        cases regular1 <;> cases appending1 <;> cases poll1 <;> repeat' file_run1
  · rw [if_neg (show ¬ rt < 10#i32 by scalar_tac)]
    inner_run1
    refine Sim.leaf ?_
    exact h_stop _ _ _ hS⟪ h_sees⟫
