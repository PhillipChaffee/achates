obtain ⟨b, pp, P, rfl, rfl, hS⟩ := h_s.loose h_statics Nowhere
refine Sim.equal ?_
generalize hP : Ret _ = P0
obtain ⟨c, w, ip, iv, N', hpv, hiv, rfl, hA, hB, hI⟩ := hS.aes (.inl h_fn)
tree_unfold
unfold PORT
simp only [hpv]
simp only [hiv]
BACK
inner_run1
inner_run1
inner_run1
inner_run1
inner_run1
inner_run1
rename_i r1 h1 iv1 t1 N1 r1'
obtain ⟨hx, h0, hF⟩ := id hq
rw [i32_imI32] at hx
subst hx
refine Sim.ite_same (by simp only [decide_eq_true_eq]; exact Iff.rfl) (fun _ hr => ?_) (fun _ _ => ?_)
rotate_left
· inner_run
tree_port
obtain ⟨c', a, hc', hcP, hA', hFa, hk, hIV⟩ := hS.cipher (w := ⟨some iv1, w.aes, w.iv⟩) h_fn rfl
cases hc'
obtain ⟨key, hkey⟩ : ∃ key, w.aes = some key := by
  cases h : w.aes with
  | none => rw [h] at hk; exact absurd hk (h_keyed _)
  | some key => exact ⟨key, rfl⟩
rw [hkey] at hk
simp only [img] at h0 hF hS h_buf_room h_buf_pos h_buf ⊢
have h_le := hF.le
have h_len : SInt.toInt (imI32 r1) ≤ (t1.length : Int) := by
  have := hF.length; show SInt.toInt (imI32 r1) ≤ (t1.val.length : Int); rw [this]
  simp only [img, Aeneas.Std.Slice.length] at h_buf_room ⊢; omega
have h_buf' : Host.Writable M BUF (SInt.toInt (imI32 r1)).toNat 1 :=
  (h_buf.moved hS.moved fun c o he => (h_buf_off c o he).1).less (by simp only [img]; omega)
have h_out : ∀ e o, BUF = .obj e o → e ∉ b :: ([c] ++ N1 ++ []) ∧ ¬ K e := by
  intro e o he
  obtain ⟨g1, g2⟩ := h_buf_off e o he
  have hlt : e < _ := (he ▸ h_buf).lt
  exact ⟨fun hc => (hS.moved.own e hc).elim g1 fun g => by omega, g2⟩
refine Sim.call (⟪(⟫apply_keystream (fun a k => wd.keys a (some k)) M (.obj c 0) ⟨some iv1, w.aes, w.iv⟩ a key hkey hFa hk
  (.obj c 16) (hA'.add 16 (by omega)) hIV _ BUF t1 (imI32 r1) hF.region h_buf' ?_ h_len
  contract_av_aes_crypt⟪.1).keeps_seen h_sees
    fun _ => apply_keystream_keeps_seen (contract_av_aes_crypt.2 _) _ _ _ _ _⟫) (by tree_mono) ?_
· cases hb : BUF with
  | obj e o => exact .inl fun he => (h_out e o hb).1 (by rw [← he]; simp)
  | _ => trivial
rintro - M' y - ⟨⟪⟨⟫hu, hy, hR, hD⟪⟩, h_sees⟫⟩
subst hP
refine Sim.leaf ⟨_, rfl, ?_⟩
⟪refine ⟨?_, h_sees⟩
⟫obtain ⟨e, o, he, -⟩ := id h_buf
exact hS.read_changed (by rw [i32_imI32]) hF h_out ⟨e, o, he⟩ hu hy hR hD (by simp only [img]; omega) (by inner_same) (by inner_same)
