import Equiv.SimPath
import Equiv.KinNew
/-!
# The script of a function that takes the parts of a path one after another

`sim_normal` proves `mp_normalize_path` of mpv's `misc/path_utils.c`: a URL and
`-` as they are, any other path with each `.` and each empty part left out, and
up to the first `..`, where the world's `realpath` gives the answer. A path
that is not absolute goes after the working directory.

The tactics below are its pieces. They use the names the piece before left:
`hS` the state, `hw`, `hap`, `hf0`, `hfl` and `hkept` what is known of `errno`
and of the whole path, and `hRP`, `hPF`, `hDA`, `hNA`, `hpar`, `hcx` the
contracts of the callees and the function's own hypotheses.
-/
namespace Equiv
open Achates

set_option hygiene false in
/-- A `..`: the result is what the world's `realpath` gives for the whole path, or
that path. -/
macro "normal_dots " inst:term:max h:term:max pb:term:max po:term:max full:term:max :
    tactic => `(tactic| (
  subst hcc
  obtain ⟨h1, h2⟩ := Equiv.char_at hpart (i := 0) (z := 0) (by simp) rfl
  obtain ⟨h3, h4⟩ := Equiv.char_at hpart (i := 1) (z := 1) (by simp) rfl
  replace h2 : _ = Except.ok ((⟨(46#u8 : Aeneas.Std.U8).bv⟩ : Achates.I8), _) := h2
  replace h4 : _ = Except.ok ((⟨(46#u8 : Aeneas.Std.U8).bv⟩ : Achates.I8), _) := h4
  have hdot := (Equiv.char_dot 46#u8).mpr rfl
  refine Equiv.Sim.assoc (Equiv.Sim.once ?_)
  simp only [List.length_cons, List.length_nil]
  sim_norm
  sim_run h1
  sim_run h2
  sim_run h3
  sim_run h4
  -- The world's `realpath`, or the whole path where it gives none.
  have hcs : Equiv.IsCStr M1 (.obj $pb $po) $full := hpath
  have hwM := hS.world.1.writable hw
  refine Equiv.Sim.port (Equiv.parts_dots (x := (r, i)) (hdd rfl)) ?_
  refine Equiv.Sim.assoc (Equiv.Sim.call (hRP M1 $h (.obj $pb $po) $full hwM hcs hf0)
    (by sim_fuel_mono) ?_)
  clear hpart h1 h2 h3 h4
  rintro q M2 ⟨o, w⟩ hrp hq
  cases o with
  | none =>
    obtain ⟨rfl, hU⟩ := hq
    have hcs1 := Equiv.cstr_errno hcs hU hwM hap
    obtain ⟨mb1, hS1⟩ := hS.kids_errno rfl rfl hw hU
    sim_norm
    obtain ⟨rb1, M3, hrun, hrb1, hlt1, hS2⟩ := hS1.kids_copy rfl rfl
      (hS1.world.1.caller hcx) (.inr rfl) hcs1 hf0 (by omega)
    sim_run hrun
    obtain ⟨M4, hrun1, hS3⟩ := hS2.store_val (j := 1) (x := Achates.Ptr.obj rb1 0) rfl rfl
      (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
    sim_run hrun1
    sim_run (show (Achates.Libc.free .null).run M4 = .ok ((), M4) from rfl)
    repeat (refine Equiv.Sim.val ?_; sim_norm)
    exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, ⟨$full⟩, w, mb1, rb1, rfl, hrb1,
      ((hS3.forget (j := 2) rfl).forget (j := 3) rfl).facts_some rfl rfl (fun x hx => by
        cases List.mem_singleton.mp hx
        exact .head _)⟩))
  | some v =>
    obtain ⟨hv0, rfl, M3, hU, hz3, rfl⟩ := hq
    obtain ⟨mb1, hS1⟩ := hS.kids_errno rfl rfl hw hU
    have hS2 := hS1.kids_real rfl rfl v.val
    have hvl := hPF _ _ _ _ hrp
    have hTq : T < M3.blocks.size := hS1.world.1.size
    rw [← hz3]
    sim_norm
    obtain ⟨rb1, M4, hrun, hrb1, hlt1, hS3⟩ := hS2.kids_copy rfl rfl
      (hS2.world.1.caller hcx) (.inr rfl)
      (Equiv.mallocBlock_region (hS2.world.2 _ (.head _)).2) hv0 (by omega)
    sim_run hrun
    obtain ⟨M5, hrun1, hS4⟩ := hS3.store_val (j := 1) (x := Achates.Ptr.obj rb1 0) rfl rfl
      (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
    sim_run hrun1
    obtain ⟨M6, hrun2, hS5⟩ := (hS4.facts_some (G := [_, _]) rfl rfl (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .head _
      · cases List.mem_singleton.mp hx
        exact .tail _ (.head _))).kids_free rfl rfl hTq
        (Nat.ne_of_gt (hlt1 _ (.head _)))
    sim_run hrun2
    repeat (refine Equiv.Sim.val ?_; sim_norm)
    exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, v, w, mb1, rb1, rfl, hrb1,
      (hS5.forget (j := 2) rfl).forget (j := 3) rfl⟩))))

set_option hygiene false in
/-- What the `switch` says of a part that is not `..`: whether it is empty, and
whether it is `.`. -/
macro "normal_switch" : tactic => `(tactic| (
  refine Equiv.Sim.assoc (Equiv.Sim.cut (Q := fun b M' _ => M' = M1 ∧
    b = (false, decide (c = []), decide (c = [46#u8]))) ?_ ?_)
  · refine Equiv.Sim.tail (Equiv.Sim.once ?_)
    rcases c with - | ⟨x0, - | ⟨x1, - | ⟨x2, c⟩⟩⟩
    · simp only [List.length_nil, decide_true, ite_true, Nat.zero_le]
      exact Equiv.Sim.leaf ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := Equiv.char_at hpart (i := 0) (z := 0) (by simp) rfl
      simp only [List.length_cons, List.length_nil]
      replace h2 : _ = Except.ok ((⟨x0.bv⟩ : Achates.I8), _) := h2
      sim_norm
      sim_run h1
      sim_run h2
      by_cases hx0 : x0 = 46#u8
      · rw [ite_eq_left ((Equiv.char_dot x0).mpr hx0)]
        sim_norm
        exact Equiv.Sim.leaf ⟨rfl, by simp [hx0, Equiv.roundVal]⟩
      · rw [ite_eq_right (mt (Equiv.char_dot x0).mp hx0)]
        sim_norm
        exact Equiv.Sim.leaf ⟨rfl, by simp [hx0, Equiv.roundVal]⟩
    · obtain ⟨h1, h2⟩ := Equiv.char_at hpart (i := 0) (z := 0) (by simp) rfl
      simp only [List.length_cons, List.length_nil]
      replace h2 : _ = Except.ok ((⟨x0.bv⟩ : Achates.I8), _) := h2
      sim_norm
      sim_run h1
      sim_run h2
      by_cases hx0 : x0 = 46#u8
      · rw [ite_eq_left ((Equiv.char_dot x0).mpr hx0)]
        obtain ⟨h3, h4⟩ := Equiv.char_at hpart (i := 1) (z := 1) (by simp) rfl
        replace h4 : _ = Except.ok ((⟨x1.bv⟩ : Achates.I8), _) := h4
        sim_norm
        sim_run h3
        sim_run h4
        rw [ite_eq_right (mt (Equiv.char_dot x1).mp fun hx1 => hcc (by rw [hx0, hx1]))]
        sim_norm
        exact Equiv.Sim.leaf ⟨rfl, by simp [Equiv.roundVal]⟩
      · rw [ite_eq_right (mt (Equiv.char_dot x0).mp hx0)]
        sim_norm
        exact Equiv.Sim.leaf ⟨rfl, by simp [Equiv.roundVal]⟩
    · have h3 : ¬ (x0 :: x1 :: x2 :: c).length = 0 := by simp
      have h4 : ¬ (x0 :: x1 :: x2 :: c).length = 1 := by simp
      have h5 : ¬ (x0 :: x1 :: x2 :: c).length = 2 := by simp
      simp only [h3, h4, h5]
      sim_norm
      exact Equiv.Sim.leaf ⟨rfl, by simp [Equiv.roundVal]⟩))

set_option hygiene false in
/-- The rest of the round of a part that is not `..`: past one that says
nothing, or with it after the result. -/
macro "normal_go " pb:term:max po:term:max full:term:max : tactic => `(tactic| (
  rintro _ M ⟨rfl, rfl⟩
  by_cases hdl : Equiv.Dull c
  · simp only [Equiv.ite_left (show decide (c = []) = true ∨ decide (c = [46#u8]) = true by
      simp only [decide_eq_true_eq]
      exact hdl)]
    sim_norm
    refine Equiv.Sim.val ?_
    sim_norm
    sim_run (hS.load_val (j := 2) rfl)
    sim_run (Equiv.path_add hpath (i := i.val + c.length) (j := i.val + c.length + 1) (z := 1)
      (by omega) (by simp only [List.length_append, List.length_singleton]; omega))
    refine Equiv.Sim.leaf (Equiv.Round.yield (r, i2) ?_ ?_ ?_)
    · exact congrArg (Aeneas.Std.bind · _) (hd hdl)
    · refine ⟨by rw [hi2], ?_, ?_, hr0, rb, hrb, hlt, hS.forget (j := 2) rfl⟩ <;>
        dsimp only <;> omega
    · dsimp only
      omega
  · obtain ⟨hc0, hc1⟩ := not_or.mp hdl
    obtain ⟨r2, hr2, hgo⟩ := hgo hdl hcc
    simp only [hc0, hc1, decide_false, Bool.false_eq_true, ite_false]
    sim_lines
    have hlim : 6 * Equiv.allocBound + 4 < Achates.Mem.allocLimit := by decide
    obtain ⟨rb1, M1, hrun, hrb1, hlt1, hS1⟩ := hS.kids_dup_append
      hDA rfl rfl hpar hcx hrb hlt hkept
      hks (u := [47#u8]) (by
        intro c hc
        cases List.mem_singleton.mp hc
        decide) (by simp) (by simp only [List.length_singleton]; omega)
    sim_run hrun
    clear hS hrun hpath hpart
    have hS := hS1
    clear hS1
    sim_lines
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    sim_run (Equiv.path_diff hpath (Nat.le_add_right i.val c.length) h2)
    rw [Nat.add_sub_cancel_left]
    obtain ⟨l, hpart⟩ := Equiv.path_part hpath (Nat.le_of_lt hil)
    rw [hc] at hpart
    obtain ⟨rb2, M2, hrun, hrb2, hlt2, hS1⟩ := hS.kids_ndup_append
      hNA rfl rfl hpar hcx hrb1 hlt1 hkept
      hpart (n := Achates.SInt.toU 64 (Achates.SInt.ofInt 64 (c.length : Int))) (by
        rw [Equiv.toU_diff]
        show (BitVec.ofNat 64 _).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hp0 hc0
      (by simp only [List.length_append, List.length_singleton]; omega)
    sim_run hrun
    clear hS hrun hpath hpart
    have hS := hS1
    clear hS1
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    obtain ⟨M3, hrun, hS1⟩ := hS.store_val (j := 1) (x := Achates.Ptr.obj rb2 0) rfl rfl
      (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
    sim_run hrun
    clear hS hrun hpath
    have hS := hS1
    clear hS1
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    refine Equiv.Sim.val ?_
    sim_norm
    sim_run (hS.load_val (j := 2) rfl)
    sim_run (Equiv.path_add hpath (i := i.val + c.length) (j := i.val + c.length + 1) (z := 1)
      (by omega) (by simp only [List.length_append, List.length_singleton]; omega))
    have hr2' : r2.val = r.val ++ [47#u8] ++ c := by
      rw [hr2, Equiv.withPart, List.append_assoc]
      rfl
    have hl2 : r2.val.length = r.val.length + 1 + c.length := by
      rw [hr2', List.length_append, List.length_append, List.length_singleton]
    refine Equiv.Sim.leaf (Equiv.Round.yield (r2, i2) ?_ ?_ ?_)
    · exact congrArg (Aeneas.Std.bind · _) hgo
    · refine ⟨by rw [hi2], ?_, ?_, ?_, rb2, hrb2, hlt2, ?_⟩
      · dsimp only
        omega
      · dsimp only
        omega
      · intro x hx
        rw [hr2'] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · exact hr0 x hx
          · cases List.mem_singleton.mp hx
            decide
        · exact hp0 x hx
      · dsimp only
        rw [hr2']
        exact hS.forget (j := 2) rfl
    · dsimp only
      omega))

set_option hygiene false in
/-- After the loop: `/` for no part at all, and the result to the caller. -/
macro "normal_after " inst:term:max h:term:max pb:term:max po:term:max full:term:max :
    tactic => `(tactic| (
  clear hS hrb hlt
  rintro ⟨q, j45⟩ M hQ
  rcases hQ with ⟨h45, ⟨r, i⟩, hil, he, hi, hri, hr0, rb, hrb, hlt, hS⟩ |
    ⟨h45, v, w, mb1, rb, he, hrb, hS⟩
  · dsimp only at h45 hil hi hri hr0 hS ⊢
    subst h45
    sim_norm
    obtain ⟨r2, hr2, hend⟩ := Equiv.normal_end $full r i hil
    refine Equiv.Sim.port (he.trans ((congrArg (Aeneas.Std.bind · _) hend).trans
      ((Aeneas.Std.bind_ok _ _).trans
      (show Equiv.answer $inst $h $full (some r2) = .ok (r2, $h) from rfl)))) ?_
    obtain ⟨v, h1, h2, h3⟩ := Equiv.first_char
      (Equiv.strBlock_region (hS.world.2 _ (.head _)).2) hr0
    sim_run (hS.load_val (j := 1) rfl)
    sim_run h1
    sim_run h2
    rw [h3]
    clear h1 h2 h3
    by_cases hr1 : r.val = []
    · simp only [hr1, ne_eq, not_true, decide_false, Bool.not_false, ite_true]
      sim_run (hS.load_val (j := 1) rfl)
      rw [hr1] at hS
      obtain ⟨rb1, M1, hrun, hrb1, hlt1, hS1⟩ := hS.kids_dup_append
        hDA rfl rfl hpar hcx hrb hlt hkept
        hks (u := [47#u8]) (by
          intro c hc
          cases List.mem_singleton.mp hc
          decide) (by simp) (by decide)
      sim_run hrun
      clear hS hrun
      obtain ⟨M2, hrun, hS⟩ := hS1.store_val (j := 1) (x := Achates.Ptr.obj rb1 0) rfl rfl
        (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
      sim_run hrun
      clear hS1 hrun
      rw [hr1, ite_eq_left rfl] at hr2
      rw [List.nil_append, ← hr2] at hS
      normal_give hpar hcx
    · rw [ite_eq_right hr1] at hr2
      rw [← hr2] at hS
      simp only [hr1, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true,
        ite_false]
      normal_give hpar hcx
  · dsimp only at h45 ⊢
    subst h45
    refine Equiv.Sim.port he ?_
    refine Equiv.Sim.val ?_
    sim_norm
    normal_finish hpar hcx hrb (Equiv.strBlock_region (hS.world.2 _ (.head _)).2)
      (fun _ h => by
        rw [(hS.world.2 _ (.head _)).2] at h
        cases h
        rfl)))

set_option hygiene false in
/-- From `result = talloc_strdup (tmp, "")` on, with the string `full` at
`pb` that stays. -/
macro "normal_rest " inst:term:max h:term:max e:term:max ctx:term:max mb:term:max F:term:max
    pb:term:max po:term:max full:term:max : tactic => `(tactic| (
  have hbs := hS.world.1.bsize
  have hks := Equiv.Stays.of_caller (m := m) (T := T) hbs hSs.1
  have hke := Equiv.Stays.of_caller (m := m) (T := T) hbs hSe.1
  sim_lines
  obtain ⟨rb, M1, hrun, hrb, hlt, hS1⟩ := hS.kids_copy rfl rfl hS.world.1.parent (.inl rfl)
    (c := []) (hke.region hS.world (by simp)) (by simp) (by decide)
  refine Equiv.Sim.step hrun ?_
  clear hS hrun hke
  have hS := hS1
  clear hS1
  sim_lines
  have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
  have h63 : ($full).val.length < 2 ^ 63 :=
    Nat.lt_trans hfl (by decide)
  obtain ⟨hrun1, hrun2⟩ := Equiv.path_end hpath hf0 h63
  refine Equiv.Sim.step hrun1 ?_
  sim_norm
  refine Equiv.Sim.assoc (Equiv.Sim.step hrun2 ?_)
  clear hrun1 hrun2
  clear hpath
  sim_lines
  refine Equiv.Sim.loop_end (rf := Equiv.partsLeft $inst $h $full)
    (s := (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8, 0#usize))
    (Equiv.RoundInv m $mb $e $ctx T $F m.blocks.size $pb $po $full)
    (fun x => ($full).val.length + 1 - x.2.val)
    (Equiv.RoundEnd $inst $h m $mb $e $ctx T $F m.blocks.size $pb $po $full) ?_ ?_ ?_
  · exact ⟨by simp, by simp, by simp, by simp, rb, hrb, hlt, hS⟩
  · clear hS hrb hlt
    rintro _ M ⟨r, i⟩ ⟨rfl, hi, hri, hr0, rb, hrb, hlt, hS⟩
    dsimp only at hi hri hr0 hS ⊢
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    sim_lines
    refine Equiv.Sim.step (Equiv.path_lt hpath _ _) ?_
    by_cases hil : i.val < ($full).val.length
    case neg =>
      simp only [hil, decide_false]
      sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.done (.inl ⟨rfl, (r, i), hil, rfl, hi, hri, hr0, rb, hrb,
        hlt, hS⟩))
    simp only [hil, decide_true]
    sim_norm
    refine Equiv.Sim.once ?_
    sim_lines
    sim_run (Equiv.path_diff hpath (Nat.le_of_lt hil) h63)
    sim_run (Equiv.path_find hpath (Nat.le_of_lt hil) h63)
    have hple := Equiv.part_length ($full).val i.val
    have hdec := Equiv.decode_found (b := $pb)
      (z := $po + ((i.val + (Equiv.part ($full).val i.val).length : Nat) : Int))
      (c := (Equiv.part ($full).val i.val).length < ($full).val.length - i.val)
    sim_lines
    clear hpath
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    obtain ⟨_, hlv⟩ := Equiv.found_live (c := (Equiv.part ($full).val i.val).length <
      ($full).val.length - i.val)
      (z := $po + ((i.val + (Equiv.part ($full).val i.val).length : Nat) : Int)) hpath
    sim_run hlv
    simp only [Equiv.found_beq, pure_bind]
    sim_norm
    -- `next`, where the part ends.
    apply Equiv.Sim.ite_join (Equiv.St (Equiv.KidsF m $e $ctx T (fun _ => False) $mb
      ((rb, Equiv.strBlock r.val (some T)) :: $F)) m.blocks.size
      [Equiv.valS Achates.Ptr (some (.obj T 0)), Equiv.valS Achates.Ptr (some (.obj rb 0)),
        Equiv.valS Achates.Ptr (some (.obj $pb ($po +
          ((i.val + (Equiv.part ($full).val i.val).length : Nat) : Int)))),
        Equiv.valS Achates.Ptr (some (.obj $pb ($po + (($full).val.length : Int))))])
    · intro hc
      simp only [decide_eq_true_eq] at hc
      simp only [hc, ite_false] at hS
      obtain ⟨M1, hrun, hS1⟩ := hS.store_val (j := 2)
        (x := Achates.Ptr.obj $pb ($po + (($full).val.length : Int))) rfl rfl
        (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
      refine ⟨_, _, _, _, hS.load_val (j := 3) rfl, hrun, ?_⟩
      rwa [show i.val + (Equiv.part ($full).val i.val).length = ($full).val.length by omega]
    · intro hc
      simp only [decide_eq_true_eq, Classical.not_not] at hc
      simp only [hc, ite_true] at hS
      exact hS
    intro M1 hS1
    clear hS hdec hpath
    clear hlv
    have hS := hS1
    clear hS1
    have hpath := hkept.region hS.world (fun x hx => .tail _ hx)
    have h2 : i.val + (Equiv.part ($full).val i.val).length < 2 ^ 63 := by omega
    sim_lines
    sim_run (Equiv.path_diff hpath
      (Nat.le_add_right i.val (Equiv.part ($full).val i.val).length) h2)
    rw [Nat.add_sub_cancel_left]
    obtain ⟨l, hpart⟩ := Equiv.path_part hpath (Nat.le_of_lt hil)
    have hp0 : ∀ c ∈ Equiv.part ($full).val i.val, c ≠ ⟨0⟩ := fun c hc =>
      hf0 c (List.mem_of_mem_drop ((List.takeWhile_prefix _).subset hc))
    obtain ⟨hl0, hl1, hl2⟩ := Equiv.switch_len
      (n := (Equiv.part ($full).val i.val).length) (by omega)
    simp only [hl0, hl1, hl2]
    clear hl0 hl1 hl2
    obtain ⟨i2, hi2, hd, hdd, hgo⟩ := Equiv.normal_step $full r i hil (by
      have : 3 * Equiv.allocBound < 2 ^ 31 := by decide
      omega)
    generalize hc : Equiv.part ($full).val i.val = c at *
    by_cases hcc : c = [46#u8, 46#u8]
    · normal_dots $inst $h $pb $po $full
    normal_switch
    · normal_go $pb $po $full
  · normal_after $inst $h $pb $po $full))


end Equiv
