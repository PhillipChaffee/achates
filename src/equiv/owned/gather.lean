obtain ⟨b0, r0, pp0, P0', rfl, -, -⟩ := h_s.held h_statics Nowhere
refine Sim.equal ?_
tree_unfold
unfold PORT
BACK
alloc_room h_alloc
have hBig : ¬ (v_s.allow_partial_read = true ∨ 2 ^ 26 ≤ SInt.toInt (imI32 NUM1) + 2) →
    v_s.allow_partial_read = false ∧ NUM1.val + 2 < 2 ^ 26 := fun h =>
  ⟨by simpa using fun h1 => h (.inl h1), Int.not_le.mp fun h1 => h (.inr h1)⟩
generalize (v_s.allow_partial_read = true ∨ 2 ^ 26 ≤ SInt.toInt (imI32 NUM1) + 2) = Big at hBig ⊢
obtain ⟨M1, nl, e1, hO⟩ := Owns.first h_s h_statics h_parents h_ctx
⟪see e1
⟫refine Sim.step e1 ?_
obtain ⟨M2, c1, e1, hO⟩ := hO.more
⟪see e1
⟫refine Sim.step e1 ?_
obtain ⟨M3, c2, e1, hO⟩ := hO.more
⟪see e1
⟫refine Sim.step e1 ?_
obtain ⟨M4, c3, e1, hO⟩ := hO.more
⟪see e1
⟫refine Sim.step e1 ?_
obtain ⟨M5, c4, e1, hO⟩ := hO.more
⟪see e1
⟫refine Sim.step e1 ?_
simp only [List.nil_append, List.cons_append] at hO
refine Locals.pop_handed⟪_seen⟫ hO.locals ?_
have hG := hO.gather h_ctx_off
generalize hP : Ret _ = P0
clear hO h_s h_statics h_parents h_ctx h_ctx_off h_alloc e1
have h_abort : ∀ {m : Mem} (k : Unit → M Agg), Stops (Libc.abort >>= k) m := fun k => ⟨.abort, rfl, trivial⟩
rw [max_read_size]
have h_yes : ∀ {γ : Type} {p : Prop} [Decidable p] (k : Unit → Aeneas.Std.Result γ), p →
    Aeneas.Std.bind (Aeneas.Std.massert p) k = k () := fun k hp => by simp [Aeneas.Std.massert, hp]
have h_no : ∀ {γ : Type} {p : Prop} [Decidable p] (k : Unit → Aeneas.Std.Result γ), ¬ p →
    Aeneas.Std.bind (Aeneas.Std.massert p) k = .fail .assertionFailure := fun k hp => by simp [Aeneas.Std.massert, hp]
have h_fail : ∀ {m : Mem} {c : Nat → Unit → M Agg}, Sim P0 (fun f => Libc.abort >>= c f) m (.fail .assertionFailure) :=
  fun {_ _} => .inr (.inr ⟨0, fun _ _ => ⟨.abort, rfl, trivial⟩, _, rfl⟩)
tree_port
by_cases h0 : NUM1 ≥ 0#i32
swap
· refine Sim.port (h_no _ h0) ?_
  tree_no (not_not.mpr (Int.lt_of_not_ge h0))
  tree_norm
  exact h_fail
refine Sim.port (h_yes _ h0) ?_
tree_yes (Int.not_lt.mpr h0)
refine Sim.step (a := (2147483646 : Achates.I32)) (m' := M5) rfl ?_
tree_port
by_cases h1 : NUM1 ≤ 2147483646#i32
swap
· refine Sim.port (h_no _ h1) ?_
  tree_yes (Int.lt_of_not_ge h1)
  exact h_fail
refine Sim.port (h_yes _ h1) ?_
tree_no (Int.not_lt.mpr h1)
replace h0 : 0 ≤ NUM1.val := h0
replace h1 : NUM1.val ≤ 2147483646 := h1
tree_port
obtain ⟨r, pp, P, -, hS⟩ := hG.held
tree_steps
tree_if
· obtain ⟨m1, m2, m3, a, e1, e2, e3, e4, e5, hH⟩ := hG.none (c := c1) (by simp)
⟪  see e1 e2 e3 e4 e5
⟫  refine Sim.step e1 (Sim.step e2 (Sim.step e3 (Sim.step e4 (Sim.tail (Sim.step e5 ?_)))))
  subst hP
  exact Sim.leaf ⟨_, rfl, ⟪⟨⟫hH, nofun⟪⟩, h_sees⟫⟩
clear hS
obtain ⟨M6, e1, hG⟩ := hG.undefine
⟪see e1
⟫refine Sim.step e1 ?_
tree_norm
refine Sim.alone (hG.read.tree.tell_alone hG.read.kept) ?_
rintro t8 _ ⟨rfl, h8⟩
refine Sim.call (stream_get_size_owned⟪_seen⟫ H⟪ sees⟫ inst h _ ⟪h_sees ⟫wd K d hG.read.kept _ v_s _ hG.read.tree c_get_size h_size) (by tree_mono) ?_
rintro t9 M7 ⟨y9, h2, s1⟩ hy9 ⟨⟪⟨⟫⟨h9, h_priv, -⟩⟪, h_sees⟩⟫, hA⟩
dsimp only at h9 h_priv hA⟪ h_sees⟫
have h_np : ¬ Big → s1.allow_partial_read = false := fun hb => h_priv.partial_.trans (hBig hb).1
refine Sim.port (show _ = _ from rfl) ?_
obtain ⟨N1, hG⟩ := hG.after hA
refine Sim.call (hG.read.tree.tell hG.read.kept) (by tree_mono) ?_
rintro t10 M7 y10 hy10 ⟨rfl, h10⟩
subst h9 h10
obtain ⟨t9, rfl⟩ := Equiv.ex_i64 t9
obtain ⟨t10, rfl⟩ := Equiv.ex_i64 t10
rw [i64_imI64] at hy10
tree_math size hsize hsv
port_ok hsize
tree_norm
refine Sim.alone (hG.read.tree.tell_alone hG.read.kept) ?_
rintro t12 M7 ⟨rfl, h12⟩
obtain rfl : t12 = t8 := by
  rw [h_priv.tell, h8, Aeneas.Std.Result.ok.injEq] at h12
  have : ∀ a b : Achates.I64, i64 a = i64 b → a = b := fun a b h => by
    cases a; cases b; exact congrArg SInt.mk (congrArg Aeneas.Std.IScalar.bv h)
  exact (this _ _ h12).symm
tree_no (by simp)
have h_over : s1.allow_partial_read = true → size.val ≤ 0 ∨ 2 ≤ (size.val + 1) % 2 ^ 32 := fun hp => by
  have := h_left (h_priv.partial_ ▸ hp) _ _ _ _ hy9 hy10
  change (i64 (imI64 t9)).val - _ ≤ 0 ∨ _ at this
  rw [i64_imI64] at this
  rwa [hsv]
clear hy9 hy10 h12 h8 e1 hsize hsv h_left
tree_join_c (fun J _ => Sim P0 (fun f => J f () true) M7 (.ok (none, h2, s1)) ∧ ∀ rl, (rl = wholeRound inst NUM1 rl) → (size.val ≤ NUM1.val ∨ s1.allow_partial_read = true) →
  Sim P0 (fun f => J f () false) M7 (wholeRest NUM1 rl h2 s1 size))
· tree_if
  · obtain ⟨e1, e2⟩ := hG.asks
    refine Sim.step e1 (Sim.step e2 ?_)
    tree_norm
    by_cases h_part : s1.allow_partial_read = true
    · port_yes h_part
      refine Sim.port (wholeRest_apart inst NUM1 h2 s1 size).symm ?_
      rw [h_part]
      exact hJ.2 _ (wholeApart_eq inst NUM1) (.inr h_part)
    · port_no h_part
      replace h_part : s1.allow_partial_read = false := by simpa using h_part
      rw [h_part]
      exact hJ.1
  · refine Sim.port (wholeRest_loop inst NUM1 h2 s1 size).symm ?_
    refine hJ.2 _ (wholeLoop_eq inst NUM1) (.inl ?_)
    replace hq : ¬ (Aeneas.Std.IScalar.cast .I64 NUM1 : Aeneas.Std.I64).val < size.val := hq
    img_omega
refine ⟨?_, fun rl hrl hsz => ?_⟩
· tree_norm
  obtain ⟨m1, m2, m3, a, e1, e2, e3, e4, e5, hH⟩ := hG.none (c := c2) (by simp)
⟪  see e1 e2 e3 e4 e5
⟫  refine Sim.step e1 (Sim.step e2 (Sim.step e3 (Sim.step e4 (Sim.tail (Sim.step e5 ?_)))))
  subst hP
  exact Sim.leaf ⟨_, rfl, ⟪⟨⟫hH, nofun⟪⟩, h_sees⟫⟩
unfold wholeRest ROOT.stream.read_complete_bufsize
tree_port
tree_norm
tree_join_c (fun J _ => ∀ (w : Aeneas.Std.I32) M', w.val = 1000 ∨ 0 < size.val ∧ w.val = Int.bmod (size.val + 1) (2 ^ 32) →
  Gather INIT wd K d M5 N nl [c1, c2, c3, c4] (Ptr.obj b0 0) CTX .null 0 [] s1 N1 (some (imI32 w)) M' →⟪ sees M'.world h2 →⟫
  Sim P0 (fun f => J f ()) M' (Aeneas.Std.bind (if s1.allow_partial_read = true then
    Aeneas.Std.bind (NUM1 + 1#i32) fun i => ROOT.stream.min_int w i else .ok w) fun bufsize =>
    Aeneas.Std.bind (rl h2 s1 bufsize 0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32) (wholeEnd NUM1)))
· tree_if
  · tree_img
    tree_math w1 hw1 hwv1
    port_ok hw1
    tree_img
    obtain ⟨M8, e1, hG⟩ := hG.set (imI32 (Aeneas.Std.IScalar.cast .I32 w1))
⟪    see e1
⟫    refine Sim.step e1 ?_
    refine hJ _ _ (.inr ⟨hq, ?_⟩) hG⟪ h_sees⟫
    rw [Aeneas.Std.IScalar.cast_val_eq, hwv1]
    rfl
  · obtain ⟨M8, e1, hG⟩ := hG.set (imI32 1000#i32)
⟪    see e1
⟫    refine Sim.step e1 ?_
    tree_port
    exact hJ _ _ (.inl rfl) hG⟪ h_sees⟫
clear hG⟪ h_sees⟫
intro w M8 hw hG⟪ h_sees⟫
tree_norm
obtain ⟨e1, e2⟩ := hG.asks
refine Sim.step e1 (Sim.step e2 ?_)
tree_join_c (fun J _ => ∀ (b : Aeneas.Std.I32) M', 2 ≤ b.val ∨ (b.val = 1 ∧ NUM1.val = 0) ∨ b.val < 0 → ((¬ Big → 0 ≤ b.val) ∧ (b.val ≤ NUM1.val + 1 ∨ b.val ≤ 1000)) →
  Gather INIT wd K d M5 N nl [c1, c2, c3, c4] (Ptr.obj b0 0) CTX .null 0 [] s1 N1 (some (imI32 b)) M' →⟪ sees M'.world h2 →⟫
  Sim P0 (fun f => J f ()) M' (Aeneas.Std.bind (rl h2 s1 b 0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32) (wholeEnd NUM1)))
· have h2' : (NUM1.val + 1) % 2 ^ 32 = NUM1.val + 1 := by omega
  by_cases h_part : s1.allow_partial_read = true
  · tree_yes (by rw [h_part]; decide)
    port_yes h_part
    tree_norm
    refine Sim.step (hG.val _ rfl) ?_
    tree_img
    tree_math w2 hw2 hwv2
    port_ok hw2
    unfold ROOT.stream.min_int
    have hw' : 2 ≤ w.val ∨ w.val < 0 := by
      rcases hw with hw | ⟨hw, hw'⟩
      · omega
      · have := h_over h_part
        rw [Int.bmod_def] at hw'
        split at hw' <;> omega
    change w2.val = NUM1.val + 1 at hwv2
    tree_if
    · replace hq : w2.val < w.val := hq
      tree_img
      tree_again hw2
      tree_norm
      obtain ⟨M9, e3, hG⟩ := hG.set (imI32 w2)
⟪      see e3
⟫      refine Sim.step e3 ?_
      tree_port
      exact hJ _ _ (by omega) ⟨fun hb => absurd h_part (by rw [h_np hb]; decide), by omega⟩ hG⟪ h_sees⟫
    · replace hq : ¬ w2.val < w.val := hq
      refine Sim.step (hG.val _ rfl) ?_
      tree_norm
      obtain ⟨M9, e3, hG⟩ := hG.set (imI32 w)
⟪      see e3
⟫      refine Sim.step e3 ?_
      tree_port
      exact hJ _ _ (by omega) ⟨fun hb => absurd h_part (by rw [h_np hb]; decide), by omega⟩ hG⟪ h_sees⟫
  · tree_no (by simp [h_part])
    port_no h_part
    tree_port
    refine hJ _ _ ?_ ⟨fun _ => ?_, ?_⟩ hG⟪ h_sees⟫
    all_goals
      rcases hw with hw | ⟨hw, hw'⟩
      · omega
      · rcases hsz with hsz | hsz
        · rw [Int.bmod_def] at hw'
          split at hw' <;> omega
        · exact absurd hsz h_part
clear hG hw h_over⟪ h_sees⟫
intro b M9 hb hcap hG⟪ h_sees⟫
refine Sim.loop_both
  (rf := fun s : H × ROOT.stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32 =>
    rl s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2)
  (s := (h2, s1, b, 0#i32, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8, 0#i32))
  (fun x M s => ⟪sees M.world s.1 ∧ ⟫∃ q sz N', x = (none, imI32 s.2.2.2.1, q) ∧ s.2.2.2.2.2 = 0#i32 ∧
    (0 ≤ s.2.2.2.1.val ∧ s.2.2.2.1.val ≤ s.2.2.2.2.1.val.length ∧ (s.2.2.2.1.val ≤ s.2.2.1.val ∨ s.2.2.2.1.val = 0)) ∧
    (2 ≤ s.2.2.1.val ∨ (s.2.2.1.val = 1 ∧ NUM1.val = 0) ∨ s.2.2.1.val < 0) ∧
      ((¬ Big → 0 ≤ s.2.2.1.val) ∧ (s.2.2.1.val ≤ NUM1.val + 1 ∨ s.2.2.1.val ≤ 1000)) ∧
    Gather INIT wd K d M5 N nl [c1, c2, c3, c4] (Ptr.obj b0 0) CTX q sz
      (s.2.2.2.2.1.val.take s.2.2.2.1.val.toNat) s.2.1 N' (some (imI32 s.2.2.1)) M)
  (fun s => (NUM1.val + 1 - s.2.2.1.val).toNat)
  (fun x M y => ⟪sees M.world y.1 ∧ ⟫((y.2.2.2.2 = 3#i32 ∧ ∃ a, x.1 = some a ∧
      Handed wd K d M5 (Ptr.obj b0 0) N (InBlocks [nl, c1, c2, c3, c4]) CTX a none M y.2.1) ∨
    (y.2.2.2.2 ≠ 3#i32 ∧ ∃ nb sz N' T, x = (none, imI32 T, Ptr.obj nb 0) ∧
      T = (if y.2.2.2.2 = 1#i32 then NUM1 else y.2.2.1) ∧ 0 ≤ T.val ∧ T.val ≤ y.2.2.2.1.val.length ∧ (T.val ≤ NUM1.val ∨ T.val ≤ 999) ∧
      ∃ z, Gather INIT wd K d M5 N nl [c1, c2, c3, c4] (Ptr.obj b0 0) CTX (Ptr.obj nb 0) sz
        (y.2.2.2.1.val.take T.val.toNat) y.2.1 N' z M)))
  ⟨⟪h_sees, ⟫.null, 0, N1, rfl, rfl, ⟨Int.le_refl _, Int.le_refl _, .inr rfl⟩, hb, hcap, hG⟩ ?_ ?_
· clear hG hb hcap⟪ h_sees⟫
  rintro _ M ⟨h3, s2, bs, tot, v, st⟩ ⟨⟪h_sees, ⟫q, sz, N', hx, rfl, hT, hb, hcap, hG⟩
  generalize hR : Round _ _ _ _ _ = P1
  dsimp only at hx hT hb hcap hG⟪ h_sees⟫
  subst hx
  refine Sim.port (show _ = rl h3 s2 bs tot v 0#i32 from rfl) ?_
  rw [hrl]
  unfold wholeRound
  refine Sim.port (if_pos rfl) ?_
  tree_norm
  refine Sim.step (hG.val _ rfl) ?_
  refine Sim.xrealloc fun h_size' => ?_
  have h_len : (v.val.take tot.val.toNat).length = tot.val.toNat := by rw [List.length_take]; omega
  replace h_size' := (Classical.em Big).elim h_size' fun hB =>
    room_small (hcap.1 hB) (by have := hcap.2; have := (hBig hB).2; omega)
  obtain ⟨hb1, hb2, M', nb, e1, hG⟩ := hG.grow (by omega) h_size' (by
    rcases hT.2.2 with h | h
    · left; omega
    · right; exact List.eq_nil_of_length_eq_zero (by omega))
⟪  see e1
⟫  have ht0 := hT.1
  have ht1 : tot.val ≤ bs.val := by omega
  have ht2 := hT.2.1
  replace hb : 2 ≤ bs.val ∨ NUM1.val = 0 := by omega
  clear hT h_size'
  refine Sim.step e1 (Sim.step (hG.loc _) ?_)
  tree_norm
  refine Sim.step (hG.past (y := tot) (by omega)) (Sim.step (hG.val _ rfl) ?_)
  tree_math room hroom hroomv
  have hbu : ((Aeneas.Std.IScalar.hcast .Usize bs : Aeneas.Std.Usize).val : Int) = bs.val := ImageOmega.usize_i32 bs (by omega)
  have htu : ((Aeneas.Std.IScalar.hcast .Usize tot : Aeneas.Std.Usize).val : Int) = tot.val := ImageOmega.usize_i32 tot (by omega)
  tree_port
  obtain ⟨v1, h_v1, h_v1l, h_v1t⟩ := port_resize v (Aeneas.Std.IScalar.hcast .Usize bs)
  port_ok h_v1
  obtain ⟨part, back, h_mut, h_partl, h_back⟩ := port_vec_from (t := v1) (i := Aeneas.Std.IScalar.hcast .Usize tot) (by omega)
  port_ok h_mut
  port_ok hroom
  have h_room' := hG.read.room (k := room.val.toNat) (o := tot.val) (by omega) (by omega)
  refine Sim.call (stream_read⟪_seen⟫ H inst h3⟪ sees⟫ _ ⟪h_sees ⟫wd K d hG.read.kept _ s2 _ hG.read.tree (Ptr.obj nb tot.val) (imI32 room) part
    h_room'.1 h_room'.2 (by change room.val ≤ _; omega) contract_mp_cancel_test contract_mp_msg c_fill_buffer h_fill) (by tree_mono) ?_
  rintro x M1 ⟨rs, h4, s4, sl⟩ - ⟨⟪⟨⟫⟨hx, h0x, hF⟩⟪, h_sees⟩⟫, hA⟩
  dsimp only at hx hF hA⟪ h_sees⟫
  obtain ⟨x, rfl⟩ := ex_i32 x
  rw [i32_imI32] at hx
  subst hx
  replace h0x : 0 ≤ rs.val := h0x
  obtain ⟨N2, hG⟩ := hG.more (o := tot.val) (by omega) hA hF.region
  have hxl : rs.val ≤ max room.val 0 := hF.le
  have hsl : sl.val.length = part.length := hF.length
  tree_norm
  tree_math tot' htot htotv
  port_ok htot
  have h_bv : (back sl).val = v1.val.take tot.val.toNat ++ sl.val := by
    rw [h_back sl hsl, show (Aeneas.Std.IScalar.hcast .Usize tot : Aeneas.Std.Usize).val = tot.val.toNat by omega]
  have h_bl : (back sl).val.length = bs.val.toNat := by
    rw [h_bv, List.length_append, List.length_take, hsl]; omega
  have h_bt : v.val.take tot.val.toNat ++ sl.val.take (SInt.toInt (imI32 rs)).toNat = (back sl).val.take tot'.val.toNat := by
    have h1 := h_v1t tot.val.toNat (by omega) (by omega)
    change _ ++ sl.val.take rs.val.toNat = _
    have h2 : tot'.val.toNat = (v.val.take tot.val.toNat).length + rs.val.toNat := by omega
    rw [h_bv, h1, h2, List.take_length_add_append]
  rw [h_bt] at hG
  obtain ⟨st, h_st, hs1, hs2, hs3, hs0⟩ := port_state s4.allow_partial_read tot' bs NUM1
  port_ok h_st
  clear h_bt h_bv hF hA h_back h_mut h_room' h_v1t
  tree_join_c (fun J r => (NUM1.val ≤ tot'.val ∧ s4.allow_partial_read = true → Sim P1 (fun f => J f () true) M1 r) ∧
    (¬ (NUM1.val ≤ tot'.val ∧ s4.allow_partial_read = true) → Sim P1 (fun f => J f () false) M1 r))
  · by_cases hm : NUM1.val ≤ tot'.val
    · tree_yes hm
      obtain ⟨e1, e2⟩ := hG.asks
      refine Sim.step e1 (Sim.step e2 ?_)
      tree_norm
      by_cases h_part : s4.allow_partial_read = true
      · rw [h_part]
        exact hJ.1 ⟨hm, h_part⟩
      · rw [show s4.allow_partial_read = false by simpa using h_part]
        exact hJ.2 fun hc => h_part hc.2
    · tree_no hm
      exact hJ.2 fun hc => hm hc.1
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain rfl := hs1 hc
    port_no (by decide)
    refine Sim.port (wholeRound_end hrl (by decide) _ _ _ _ _) ?_
    tree_norm
    have hc1 := hc.1
    replace hG := hG.cut NUM1.val.toNat
    rw [List.take_take, Nat.min_eq_left (by omega)] at hG
    subst hR
    refine Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫.inr ⟨show (1#i32 : Aeneas.Std.I32) ≠ 3#i32 by decide, nb, _, N2, NUM1, rfl, rfl, h0, ?_, Or.inl (Int.le_refl _), _, hG⟩⟩
    change NUM1.val ≤ (back sl).val.length; omega
  tree_norm
  refine Sim.step (hG.val _ rfl) ?_
  by_cases hlt : tot'.val < bs.val
  · tree_yes hlt
    obtain rfl := hs2 hc hlt
    port_no (by decide)
    refine Sim.port (wholeRound_end hrl (by decide) _ _ _ _ _) ?_
    subst hR
    refine Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫.inr ⟨show (2#i32 : Aeneas.Std.I32) ≠ 3#i32 by decide, nb, _, N2, tot', rfl, rfl, by omega, ?_, by have := hcap.2; omega, _, hG⟩⟩
    change tot'.val ≤ (back sl).val.length; omega
  tree_no hlt
  refine Sim.step (hG.val _ rfl) ?_
  by_cases hgt : NUM1.val < bs.val
  · tree_yes hgt
    obtain rfl := hs3 hc hlt hgt
    port_no (by decide)
    refine Sim.port (wholeRound_end hrl (by decide) _ _ _ _ _) ?_
    obtain ⟨M2, e1, hG⟩ := hG.free
⟪    see e1
⟫    refine Sim.step e1 ?_
    obtain ⟨m1, m2, m3, a, e1, e2, e3, e4, e5, hH⟩ := hG.none (c := c3) (by simp)
⟪    see e1 e2 e3 e4 e5
⟫    refine Sim.step e1 (Sim.step e2 (Sim.step e3 (Sim.step e4 (Sim.step e5 ?_))))
    subst hR
    exact Sim.leaf ⟨_, rfl, ⟪h_sees, ⟫.inl ⟨rfl, a, rfl, hH⟩⟩
  tree_no hgt
  obtain rfl := hs0 hc hlt hgt
  clear hs0 hs1 hs2 hs3 hc
  port_yes rfl
  obtain ⟨hf, h_half, h_half', h_halfv⟩ := half_both bs
  refine Sim.step (hG.val _ rfl) (Sim.step (hG.val _ rfl) (Sim.lift_ok h_half' ?_))
  tree_math w1 hw1 hwv1
  port_ok h_half
  port_ok hw1
  tree_img
  tree_math w2 hw2 hwv2
  port_ok hw2
  unfold ROOT.stream.min_int
  change w2.val = NUM1.val + 1 at hwv2
  have hs' : 2 ≤ bs.val := by omega
  replace h_halfv : hf.val = bs.val / 2 := h_halfv
  tree_norm
  tree_if
  · replace hq : w2.val < w1.val := hq
    tree_again hw2
    tree_norm
    obtain ⟨M2, e1, hG⟩ := hG.set (imI32 w2)
⟪    see e1
⟫    refine Sim.step e1 ?_
    tree_port
    subst hR
    refine Sim.leaf ⟨(h4, s4, w2, tot', back sl, 0#i32), rfl, ⟨⟪h_sees, ⟫_, _, N2, rfl, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, hG⟩, ?_⟩
    · change 0 ≤ tot'.val; omega
    · change tot'.val ≤ (back sl).val.length; omega
    · change tot'.val ≤ w2.val ∨ _; omega
    · change 2 ≤ w2.val ∨ _; omega
    · change (¬ Big → 0 ≤ w2.val) ∧ (w2.val ≤ NUM1.val + 1 ∨ w2.val ≤ 1000); exact ⟨fun _ => by omega, by omega⟩
    · change (NUM1.val + 1 - w2.val).toNat < (NUM1.val + 1 - bs.val).toNat; omega
  · replace hq : ¬ w2.val < w1.val := hq
    refine Sim.step (hG.val _ rfl) (Sim.step (hG.val _ rfl) (Sim.lift_ok h_half' ?_))
    tree_again hw1
    tree_norm
    obtain ⟨M2, e1, hG⟩ := hG.set (imI32 w1)
⟪    see e1
⟫    refine Sim.step e1 ?_
    tree_port
    subst hR
    refine Sim.leaf ⟨(h4, s4, w1, tot', back sl, 0#i32), rfl, ⟨⟪h_sees, ⟫_, _, N2, rfl, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, hG⟩, ?_⟩
    · change 0 ≤ tot'.val; omega
    · change tot'.val ≤ (back sl).val.length; omega
    · change tot'.val ≤ w1.val ∨ _; omega
    · change 2 ≤ w1.val ∨ _; omega
    · change (¬ Big → 0 ≤ w1.val) ∧ (w1.val ≤ NUM1.val + 1 ∨ w1.val ≤ 1000); exact ⟨fun _ => by omega, by omega⟩
    · change (NUM1.val + 1 - w1.val).toNat < (NUM1.val + 1 - bs.val).toNat; omega
· clear hG hb hcap⟪ h_sees⟫
  rintro x M ⟨h3, s2, tot, v, st⟩ - ⟪⟨h_sees, ⟫(⟨hst, a, hx, hH⟩ | ⟨hst, nb, sz, N', T, hx, hT, hT0, hT1, h_most, z, hG⟩)⟪⟩⟫
  · dsimp only at hst hx hH⟪ h_sees⟫
    subst hst
    obtain ⟨x, t, q⟩ := x
    replace hx : x = some a := hx
    subst hx hP
    exact Sim.leaf ⟨_, rfl, ⟪⟨⟫hH, nofun⟪⟩, h_sees⟫⟩
  dsimp only at hst hT hT1 h_most hG⟪ h_sees⟫
  subst hx
  unfold wholeEnd
  refine Sim.port (if_neg hst) ?_
  refine Sim.port (show _ = Aeneas.Std.bind (if st = 1#i32 then Aeneas.Std.Result.ok NUM1 else .ok tot) _ from rfl) ?_
  refine Sim.port (Equiv.bind_ok_of (a := T) (by rw [hT]; split <;> rfl) _) ?_
  clear hT hst
  tree_norm
  tree_img
  tree_math T1 hT1' hTv
  change T1.val = T.val + 1 at hTv
  refine Sim.xrealloc fun h_size' => ?_
  have h_len : (v.val.take T.val.toNat).length = T.val.toNat := by rw [List.length_take]; omega
  replace h_size' := (Classical.em Big).elim h_size' fun hB =>
    room_small (y := T1) (by omega) (by have := (hBig hB).2; omega)
  obtain ⟨-, hT2, M1, nb', e1, hG⟩ := hG.grow (by omega) h_size' (by left; omega)
⟪  see e1
⟫  refine Sim.step e1 (Sim.step (hG.loc _) ?_)
  tree_norm
  refine Sim.step (hG.past (y := T) (by omega)) ?_
  obtain ⟨M2, N2, e1, hG⟩ := hG.nul (o := T.val) (by omega) (by omega)
    (c := imI32 0#i32) rfl (n := imU64 (Aeneas.Std.IScalar.hcast .U64 1#i32)) rfl
⟪  see e1
⟫  refine Sim.step e1 ?_
  tree_norm
  have hTu : ((Aeneas.Std.IScalar.hcast .Usize T : Aeneas.Std.Usize).val : Int) = T.val := ImageOmega.usize_i32 T (by omega)
  obtain ⟨v1, h_v1, h_v1l, h_v1t⟩ := port_resize v (Aeneas.Std.IScalar.hcast .Usize T)
  tree_port
  port_ok h_v1
  have h_v : v1.val = v.val.take T.val.toNat := by
    have := h_v1t T.val.toNat (by omega) (by omega)
    rwa [List.take_of_length_le (by omega)] at this
  obtain ⟨m1, m2, m3, a, e1, e2, e3, e4, e5, hH⟩ := hG.done (c := c4) (by simp) h_v (by omega) 
    (w := imU64 (Aeneas.Std.IScalar.hcast .U64 T)) (by
      change (Aeneas.Std.IScalar.hcast .U64 T : Aeneas.Std.U64).val = _; img_omega)
⟪  see e1 e2 e3 e4 e5
⟫  refine Sim.step e1 (Sim.step e2 (Sim.step e3 (Sim.step e4 (Sim.tail (Sim.step e5 ?_)))))
  subst hP
  refine Sim.leaf ⟨_, rfl, ⟪⟨⟫hH, fun t ht h9 => ?_⟪⟩, h_sees⟫⟩
  cases ht
  have := h_most
  rw [h_v, h_len]
  omega
