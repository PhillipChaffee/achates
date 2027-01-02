obtain ⟨b, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics (Span BUF 0)
refine Sim.equal ?_
generalize hP : Ret _ = P0
tree_unfold
unfold PORT
BACK
tree_steps
tree_port
tree_assert
have h0 : 0 ≤ NUM1.val := by img_omega
tree_steps
tree_if
· subst hP
⟪  refine Sim.leaf_seen h_sees ?_
⟫  refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, BufFilled.none' h_buf h0 (Int.le_refl _) _⟩, rfl, rfl, rfl, rfl, rfl⟩, _, hS.bare_self, hS.moved⟩
tree_steps
tree_port
port_ok (by cases v_s.fill_buffer <;> rfl :
  _ = Aeneas.Std.Result.ok (v_s.fill_buffer, fn_backend_FillBufferFn v_s.fill_buffer != Ptr.null))
tree_eta
tree_if
· tree_steps
  tree_port
  refine Sim.call (contract_mp_cancel_test m h _ _ ⟪h_sees ⟫hcancel) (fun _ => FuelLe.refl _)
    (fun stop M y _ hy => ?_)
  obtain ⟨stop', h1⟩ := y
  obtain ⟨⟪⟨⟫hu, rfl⟩⟪, h_sees⟩⟫ := hy
  have h_buf0 := h_buf
  replace h_buf := h_buf.moved (moved_unchanged hu [] Nowhere) (fun _ _ _ => by simp)
  replace hS := hS.unchanged hu
  clear hu h_s h_statics
  tree_join fun J rk => ∀ (M : Mem) (res : Aeneas.Std.I32) (h1 : H)
      (v1 : ROOT.stream_h.Stream) (t1 : Aeneas.Std.Slice Aeneas.Std.U8) (pp1 : Ptr) (P1 : List Nat),
      Loose INIT wd K d m (b :: P) (Span BUF res.val.toNat) b q pp1 P1 v1 (numsOf v1) M →
      BufFilled M BUF NUM1.val res.val s_buf.val t1.val → SameRing v_s v1 →⟪ sees M.world h1 →⟫
      Sim P0 (fun f => J f () (imI32 res)) M (rk (h1, v1, t1, res))
  · refine Sim.port (Equiv.port_ite_bind _ _ _) ?_
    refine Sim.ite_flip (by simp) (fun _ _ => ?_) (fun _ _ => ?_)
    · tree_steps
      tree_port
      refine Sim.head_at (x' := fun f => c_fill_buffer.fn v_s.fill_buffer f (.obj b 0) BUF (imI32 NUM1))
        (fun f => by cases v_s.fill_buffer <;> rfl) ?_
      obtain ⟨g1, g2⟩ := h_fill.fn v_s.fill_buffer
      refine Sim.call (g1 M h1 _ q v_s _ BUF s_buf (imI32 NUM1) ⟪h_sees ⟫hS.kept hS.bare_self rfl h_buf h_buf_off
        (by change 0 < NUM1.val; img_omega) h_buf_room) (g2 _ _ _) ?_
      rintro r M1 ⟨r', h2, v1, t1⟩ - ⟨⟪⟨⟫⟨h4, h5, N1, h6, h7⟩, h8⟩⟪, h_sees⟩⟫
      obtain ⟨r, rfl⟩ := ex_i32 r
      have h4 : r' = r := h4
      subst h4
      obtain ⟨pp1, P1, rfl, hS1⟩ := hS.call h6 h7 (W1 := Span BUF r'.val.toNat)
        (by intro i j hj; exact (span_outside h_buf_off hj).2) (span_mono (Nat.zero_le _)) (fun _ _ h => h)
      have h8 : v1 = withPriv v_s v1.priv_ := h8
      tree_port
      tree_norm
      exact hJ M1 r' h2 v1 t1 pp1 P1 hS1 h5 (by rw [h8]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)⟪ h_sees⟫
    · tree_rest (hJ M 0#i32 h1 v_s s_buf _ _ hS (BufFilled.none' h_buf h0 (Int.le_refl _) _) ⟨rfl, rfl, rfl, rfl, rfl⟩⟪ h_sees⟫)
  intro M res h1 v1 t1 pp1 P1 hS hF hR⟪ h_sees⟫
  have hm := hS.moved
  have ho := h_buf_off.moved hm h_buf0
  replace hS := hS.root
  tree_port
  tree_norm
  by_cases hr : res ≤ 0#i32
  · tree_yes hr
    port_ok (massert_ok (by simp [hr]))
    port_yes hr
    tree_steps
    subst hP
    have h1 : res.val ≤ 0 := by img_omega
⟪    refine Sim.leaf_seen h_sees ?_
⟫    refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, ?_⟩, hR⟩, _, hS.bare rfl, ?_⟩
    · exact (hF.zero h1 h0).outside hS.moved ho
    · have := hm.own_after hS.moved
      rwa [show res.val.toNat = 0 by omega] at this
  tree_no hr
  have hle : res.val ≤ NUM1.val := hF.le
  port_ok (massert_ok (by simp; right; img_omega))
  port_no hr
  tree_yes (by img_omega)
  tree_steps
  tree_math z hz hzv
  port_ok hz
  tree_steps
  subst hP
⟪  refine Sim.leaf_seen h_sees ?_
⟫  exact Sim.leaf ⟨_, rfl, ⟨⟨rfl, by change 0 ≤ res.val; img_omega, hF.outside hS.moved ho⟩, hR⟩, _, hS.bare rfl, hm.own_after hS.moved⟩
tree_steps
tree_port
port_ok (massert_ok (by simp))
port_yes (by simp)
tree_inline
tree_steps
subst hP
⟪refine Sim.leaf_seen h_sees ?_
⟫refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, Int.le_refl _, ?_⟩, ?_⟩, _, hS.bare rfl, hS.moved⟩
· exact (BufFilled.none' h_buf h0 (Int.le_refl _) _).outside hS.moved.nowhere h_buf_off
· exact ⟨rfl, rfl, rfl, rfl, rfl⟩
