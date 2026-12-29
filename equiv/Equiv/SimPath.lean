import Equiv.SimNormal
/-!
# One part of a path after another

What the script of `mp_normalize_path` (`Equiv/SimNormal.lean`) needs of one
round of its loop: the part up to the next `/`, the world's `realpath`, and the
string the parts go to.
-/
namespace Equiv
open Achates

/-! ## Pointers into the path -/

section
variable {M : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}

/-- `p + z`, from the byte `i` to the byte `j` of a region or its end. -/
theorem path_add (hr : Region M (.obj b o) bs) {i j : Nat} {z : Int} (hz : i + z = j)
    (hj : j ≤ bs.length) :
    (Ptr.add (.obj b (o + (i : Int))) 1 z).run M = .ok (.obj b (o + (j : Int)), M) := by
  obtain ⟨b1, o1, blk, e1, hb, hl, h0, hsz, -⟩ := hr
  cases e1
  have := run_add (es := 1) (i := z) hb hl (off := o + (i : Int)) (by omega) (by omega)
  rw [this, show o + (i : Int) + z * ((1 : Nat) : Int) = o + (j : Int) by omega]

/-- `path_end = path + strlen (path)`. -/
theorem path_end {s : List Aeneas.Std.U8} (hr : Region M (.obj b o) (s ++ [⟨0⟩]))
    (h0 : ∀ c ∈ s, c ≠ ⟨0⟩) (hs : s.length < 2 ^ 63) :
    (Libc.strlen (.obj b o)).run M = .ok (UInt.ofNat 64 s.length, M) ∧
      (Ptr.add (.obj b o) 1 (UInt.toInt (UInt.ofNat 64 s.length))).run M =
        .ok (.obj b (o + (s.length : Int)), M) := by
  refine ⟨run_strlen ⟨hr, fun c hc h => h0 c hc (toU8_inj (h.trans Loop.toU8_zero.symm))⟩, ?_⟩
  have h1 : UInt.toInt (UInt.ofNat 64 s.length) = (s.length : Int) := by
    show ((BitVec.ofNat 64 s.length).toNat : Int) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 := path_add hr (i := 0) (j := s.length) (z := (s.length : Int)) (by simp) (by simp)
  rw [h1]
  simpa using h2

theorem path_lt (hr : Region M (.obj b o) bs) (i j : Nat) :
    (Ptr.lt (.obj b (o + (i : Int))) (.obj b (o + (j : Int)))).run M = .ok (decide (i < j), M) := by
  obtain ⟨b1, o1, blk, e1, hb, hl, -⟩ := hr
  cases e1
  unfold Ptr.lt Ptr.cmp
  simp only [StateT.run_bind, run_live hb hl, except_bind_ok, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  show Except.ok (_, M) = _
  congr 2
  exact decide_eq_decide.mpr (by omega)

theorem path_isNull (hr : Region M (.obj b o) bs) (z : Int) :
    (Ptr.isNull (.obj b z)).run M = .ok (false, M) := by
  obtain ⟨b1, o1, blk, e1, hb, hl, -⟩ := hr
  cases e1
  unfold Ptr.isNull
  simp only [StateT.run_bind, run_live hb hl, except_bind_ok]
  rfl

theorem null_isNull : (Ptr.isNull .null).run M = .ok (true, M) := rfl

theorem path_diff (hr : Region M (.obj b o) bs) {i j : Nat} (hij : i ≤ j) (hj : j < 2 ^ 63) :
    (Ptr.diff (.obj b (o + (j : Int))) (.obj b (o + (i : Int))) 1).run M =
      .ok (SInt.ofInt 64 ((j - i : Nat) : Int), M) := by
  obtain ⟨b1, o1, blk, e1, hb, hl, -⟩ := hr
  cases e1
  unfold Ptr.diff
  have h1 : (o + (j : Int) - (o + (i : Int))) = ((j - i : Nat) : Int) := by omega
  simp only [StateT.run_bind, run_live hb hl, except_bind_ok, bne_self_eq_false, Bool.false_eq_true,
    ite_false, h1]
  have h2 : ¬ ((1 : Nat) = 0 ∨ ((((j - i : Nat) : Int) % ((1 : Nat) : Int)) != 0) = true) := by
    simp
  have h3 : ¬ (((j - i : Nat) : Int) / ((1 : Nat) : Int) < -9223372036854775808 ∨
      ((j - i : Nat) : Int) / ((1 : Nat) : Int) ≥ 9223372036854775808) := by omega
  rw [ite_eq_right h2, ite_eq_right h3]
  show Except.ok (SInt.ofInt 64 _, M) = _
  rw [show ((j - i : Nat) : Int) / ((1 : Nat) : Int) = ((j - i : Nat) : Int) by omega]

/-- `memchr (ptr, '/', path_end - ptr)`. -/
theorem path_find {s : List Aeneas.Std.U8} (hr : Region M (.obj b o) (s ++ [⟨0⟩])) {i : Nat}
    (hi : i ≤ s.length) (hs : s.length < 2 ^ 63) :
    (Libc.memchr (.obj b (o + (i : Int))) 47
      (SInt.toU 64 (SInt.ofInt 64 ((s.length - i : Nat) : Int)))).run M =
      .ok (if (part s i).length < s.length - i then
        .obj b (o + ((i + (part s i).length : Nat) : Int)) else .null, M) := by
  have hr' : Region M (.obj b (o + (i : Int))) (s.drop i) := by
    obtain ⟨b1, o1, blk, e1, hb, hl, h0, hsz, hd⟩ := hr
    cases e1
    simp only [List.length_append, List.length_singleton] at hsz
    refine ⟨_, _, blk, rfl, hb, hl, by omega, by rw [List.length_drop]; omega, fun j hj => ?_⟩
    rw [List.length_drop] at hj
    have := hd (i + j) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left (by omega)] at this
    rw [List.getElem_drop, ← this]
    congr 1
    omega
  rw [Loop.run_memchr hr' (fun _ _ => rfl) 47 _ (by
    rw [toU_diff, List.length_drop]
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
  rw [show UInt8.ofNat (SInt.toU 8 (47 : I32)).toNat = toU8 47#u8 from rfl, midx_part,
    List.length_drop]
  show Except.ok (Loop.midxPtr _ _ (if (part s i).length < _ then some (part s i).length else none),
    M) = _
  split
  · simp only [Loop.midxPtr]
    congr 3
    omega
  · rfl

/-- The bytes of the part, read from its start. -/
theorem path_part {s : List Aeneas.Std.U8} (hr : Region M (.obj b o) (s ++ [⟨0⟩])) {i : Nat}
    (hi : i ≤ s.length) : ∃ l, Region M (.obj b (o + (i : Int))) (part s i ++ l) := by
  have hp : part s i <+: s.drop i ++ [⟨0⟩] :=
    (List.takeWhile_prefix _).trans (List.prefix_append _ _)
  obtain ⟨l, hl'⟩ := hp
  refine ⟨l, ?_⟩
  rw [hl']
  obtain ⟨b1, o1, blk, e1, hb, hl, h0, hsz, hd⟩ := hr
  cases e1
  simp only [List.length_append, List.length_singleton] at hsz
  refine ⟨_, _, blk, rfl, hb, hl, by omega, by simp; omega, fun j hj => ?_⟩
  simp only [List.length_append, List.length_drop, List.length_singleton] at hj
  have := hd (i + j) (by simp only [List.length_append, List.length_singleton]; omega)
  have he : (s.drop i ++ [⟨0⟩])[j]'(by simp; omega) =
      (s ++ [⟨0⟩])[i + j]'(by simp; omega) := by
    have h1 : s.drop i ++ [⟨0⟩] = (s ++ [(⟨0⟩ : Aeneas.Std.U8)]).drop i := by
      rw [List.drop_append_of_le_length hi]
    simp only [h1, List.getElem_drop]
  rw [he, ← this]
  congr 1
  omega

end

/-- The length of a part compared with a `case` of C's `switch`. -/
theorem switch_len {n : Nat} (hn : n < 2 ^ 63) :
    (SInt.ofInt 64 (n : Int) == SInt.toS 64 (0 : I32)) = decide (n = 0) ∧
    (SInt.ofInt 64 (n : Int) == SInt.toS 64 (1 : I32)) = decide (n = 1) ∧
    (SInt.ofInt 64 (n : Int) == SInt.toS 64 (2 : I32)) = decide (n = 2) := by
  have key : ∀ k : Nat, k < 2 ^ 63 → (SInt.ofInt 64 (n : Int) == SInt.ofInt 64 (k : Int)) =
      decide (n = k) := fun k hk => by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 := congrArg (fun x : I64 => x.bv.toNat) h
    simp only [SInt.ofInt, BitVec.ofInt_natCast, BitVec.toNat_ofNat] at h1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact ⟨key 0 (by decide), key 1 (by decide), key 2 (by decide)⟩

/-! ## A branch with one step more than the other -/

/-- `if (!next) next = path_end;` and what comes after it, which each branch
has a copy of. -/
theorem Sim.ite_join {α β γ δ ε : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {c : Prop}
    [Decidable c] {x : Achates.M β} {y : β → Achates.M δ} {K : Nat → Achates.M ε}
    {J : Nat → ε → Achates.M α} {M : Mem} {r : Aeneas.Std.Result γ} (I : Mem → Prop)
    (h1 : c → ∃ a M1 d M2, x.run M = .ok (a, M1) ∧ (y a).run M1 = .ok (d, M2) ∧ I M2)
    (h2 : ¬ c → I M) (hk : ∀ M', I M' → Sim P (fun f => K f >>= J f) M' r) :
    Sim P (fun f => (if c then x >>= fun a => y a >>= fun _ => K f else K f) >>= J f) M r := by
  by_cases h : c
  · simp only [h, ite_true, bind_assoc]
    obtain ⟨a, M1, d, M2, hx, hy, hI⟩ := h1 h
    exact Sim.step hx (Sim.step hy (hk _ hI))
  · simp only [h, ite_false]
    exact hk _ (h2 h)

/-- Where `memchr` found the `/`, or NULL, as a stored pointer. -/
theorem decode_found {b : Nat} {c : Prop} [Decidable c] {z : Int} :
    CVal.decode (CVal.encode (if c then Ptr.obj b z else .null)) =
      .ok (if c then Ptr.obj b z else .null) := by
  split
  · exact CStr.decode_encode_obj b z
  · rfl

/-- What C asks of a pointer that it compares with NULL. -/
theorem found_live {b : Nat} {c : Prop} [Decidable c] {M : Mem} {o z : Int}
    {bs : List Aeneas.Std.U8} (hr : Region M (.obj b o) bs) :
    ∃ v, (Ptr.live (if c then Ptr.obj b z else .null)).run M = .ok (v, M) := by
  obtain ⟨b1, o1, blk, e1, hb, hl, -⟩ := hr
  cases e1
  split
  · exact ⟨_, run_live hb hl⟩
  · exact ⟨_, rfl⟩

theorem found_beq {b : Nat} {c : Prop} [Decidable c] {z : Int} :
    ((if c then Ptr.obj b z else .null) == Ptr.null) = decide (¬ c) := by
  by_cases h : c
  · simp only [h, ite_true, not_true, decide_false]
    rfl
  · simp only [h, ite_false, not_false_eq_true, decide_true]
    rfl

/-! ## The world's `realpath` -/

theorem KinStep.unchangedIn {par : Option Nat} {k : Nat} {M M' : Mem} {rs : List (Ptr × Nat)}
    (hU : UnchangedIn M M' rs) : KinStep par k M M' := by
  have hg : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk →
      blk.live = true → ∃ y : Block, M.blocks[i]? = some y ∧
      blk.live = y.live ∧ blk.kind = y.kind ∧ blk.parent = y.parent ∧ blk.dtor = y.dtor :=
    fun i blk hb hl => by
      obtain ⟨hlt, h1⟩ := Array.getElem?_eq_some_iff.mp hb
      by_cases hi : i < M.blocks.size
      case neg =>
        rw [← h1, hU.2.2 i hlt (Nat.not_lt.mp hi)] at hl
        cases hl
      obtain ⟨x, hx, he, -⟩ := hU.2.1 i hi
      rw [hb] at hx
      cases hx
      have hs := block_same he
      exact ⟨_, Array.getElem?_eq_getElem (by omega), hs.1, hs.2.2.2.1, hs.2.2.2.2.1,
        hs.2.2.2.2.2⟩
  refine ⟨hU.1, fun i _ ⟨blk, hb, hl⟩ => ?_, fun _ ha i blk hi hb hl hk => ?_,
    fun _ ha i blk hi hb hl => ?_⟩
  · obtain ⟨y, hy, h1, -⟩ := hg i blk hb hl
    exact ⟨y, hy, h1.symm.trans hl⟩
  · obtain ⟨y, hy, h1, h2, h3, -⟩ := hg i blk hb hl
    exact h3.trans (ha i y hi hy (h1.symm.trans hl) (h2.symm.trans hk))
  · obtain ⟨y, hy, h1, -, -, h4⟩ := hg i blk hb hl
    exact h4.trans (ha i y hi hy (h1.symm.trans hl))

/-- What `realpath` gives back. -/
def mallocBlock (c : List Aeneas.Std.U8) : Block :=
  { data := (List.map byte (c ++ [⟨0⟩])).toArray, align := 16, kind := .malloc }

section
variable {m mb M M' : Mem} {e ctx : Ptr} {T k : Nat} {X : Nat → Prop} {F : Facts} {fr : List Slot}

/-- The state after a write of `errno`. -/
theorem St.kids_errno (hS : St (KidsF m e ctx T X mb F) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hw : Host.Writable mb e 4 4) (hU : UnchangedIn M M' [(e, 4)]) :
    ∃ mb', St (KidsF m e ctx T X mb' F) k fr M' := by
  have hG : GrownWorld M M' (.obj T 0) [(e, 4)] :=
    ⟨hU.1, hU.2.1, fun i blk hi hb hl => by
      obtain ⟨hlt, h1⟩ := Array.getElem?_eq_some_iff.mp hb
      rw [← h1, hU.2.2 i hlt hi] at hl
      cases hl⟩
  obtain ⟨mb', hS1, -⟩ := (hS.facts_out hk hn).kids_grown hk hn hw hG (.unchangedIn hU)
  refine ⟨mb', hS1.facts_in hk hn fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hS.world.2 x hx
  obtain ⟨eb, eo, rfl, hacc⟩ := hw
  have := accessOk_lt hacc
  have := hS.world.1.bsize
  have := hS.world.1.after
  exact ⟨h1, (grown_other hG (Array.getElem?_eq_some_iff.mp h2).1 (by omega)).trans h2⟩

/-- The state after `realpath` gave a path. -/
theorem St.kids_real (hS : St (KidsF m e ctx T (fun _ => False) mb F) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (c : List Aeneas.Std.U8) :
    St (KidsF m e ctx T (fun i => i = M.blocks.size) mb ((M.blocks.size, mallocBlock c) :: F)) k fr
      { M with blocks := M.blocks.push (mallocBlock c) } := by
  refine ((hS.facts_out hk hn).kids_push (blk := mallocBlock c)
    (X' := fun i => i = M.blocks.size) hk hn (fun _ h => h.elim)
    ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩).facts_in hk hn fun x hx => ?_
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨Nat.le_of_lt hS.world.1.size, Array.getElem?_push_size⟩
  · obtain ⟨h2, h3⟩ := hS.world.2 x hx
    refine ⟨h2, ?_⟩
    have := (Array.getElem?_eq_some_iff.mp h3).1
    simp only [Array.getElem?_push, ite_eq_right (show ¬ x.1 = M.blocks.size by omega)]
    exact h3

theorem mallocBlock_region {rb : Nat} {c : List Aeneas.Std.U8}
    (h : M.blocks[rb]? = some (mallocBlock c)) : Region M (.obj rb 0) (c ++ [⟨0⟩]) := by
  refine ⟨_, _, _, rfl, h, rfl, le_refl _, by simp [mallocBlock], fun i hi => ?_⟩
  rw [Int.toNat_zero, Nat.zero_add]
  simp only [mallocBlock, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some]

/-- `free` of what `realpath` gave, after the copy `B` of it at `rb`. -/
theorem St.kids_free {q rb : Nat} {B : Block} {c : List Aeneas.Std.U8}
    (hS : St (KidsF m e ctx T (fun i => i = q) mb ((rb, B) :: (q, mallocBlock c) :: F)) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hq : T < q) (hne : rb ≠ q) :
    ∃ M', (Libc.free (.obj q 0)).run M = .ok ((), M') ∧
      St (KidsF m e ctx T (fun _ => False) mb [(rb, B)]) k fr M' := by
  obtain ⟨-, hb⟩ := hS.world.2 (q, mallocBlock c) (.tail _ (.head _))
  refine ⟨{ M with blocks := M.blocks.modify q kill }, ?_, ?_⟩
  · unfold Libc.free
    simp only [StateT.run_bind, StateT.run_get, except_pure, except_bind_ok, hb]
    rw [show ({ M with blocks := M.blocks.modify q kill } : Mem) =
      { M with blocks := [Ptr.obj q 0].foldl (fun acc p => match p with
        | .obj b _ => acc.modify b kill
        | _ => acc) M.blocks } from rfl]
    exact s_popFrame _ _
  · refine ((hS.facts_out hk hn).kids_end hk hn hq fun _ h h' => h h').facts_in hk hn fun x hx => ?_
    cases List.mem_singleton.mp hx
    obtain ⟨h2, h3⟩ := hS.world.2 (rb, B) (.head _)
    refine ⟨h2, ?_⟩
    simp only [Array.getElem?_modify, ite_eq_right (Ne.symm hne)]
    exact h3

/-- Some of the facts. -/
theorem St.facts_some {G : Facts} (hS : St (KidsF m e ctx T X mb F) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hG : ∀ x ∈ G, x ∈ F) :
    St (KidsF m e ctx T X mb G) k fr M :=
  (hS.facts_out hk hn).facts_in hk hn fun x hx => hS.world.2 x (hG x hx)

/-- The string at `rb` put under the caller's parent. -/
theorem St.kids_give {rb : Nat} {c : List Aeneas.Std.U8}
    (hS : St (KidsF m e ctx T X mb ((rb, strBlock c (some T)) :: F)) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hrb : T < rb) (hc : TallocParent m ctx) :
    ∃ M', (Talloc.ta_steal_ ctx (.obj rb 0)).run M = .ok (.obj rb 0, M') ∧
      St (KidsF m e ctx T X mb [(rb, strBlock c (parentOf ctx))]) k fr M' := by
  obtain ⟨-, hb⟩ := hS.world.2 _ (.head _)
  refine ⟨reparentMem M rb (parentOf ctx), ?_, ?_⟩
  · unfold Talloc.ta_steal_
    simp only [StateT.run_bind, run_ta_set_parent_obj (.inr ⟨rb, _, rfl, hb, rfl, rfl⟩)
      (hS.world.1.caller hc), except_bind_ok]
    rfl
  · refine ((hS.facts_out hk hn).kids_steal hk hn hrb fun blk h => ?_).facts_in hk hn fun x hx => ?_
    · rw [hb] at h
      cases h
      rfl
    · cases List.mem_singleton.mp hx
      refine ⟨Nat.le_of_lt hrb, ?_⟩
      rw [reparent_getElem?, ite_eq_left rfl, hb]
      rfl

end

/-! ## The string the parts go to -/

theorem region_left {M : Mem} {p : Ptr} {u l : List Aeneas.Std.U8} (h : Region M p (u ++ l)) :
    Region M p u := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  rw [List.length_append] at hsz
  refine ⟨b, o, blk, rfl, hb, hl, h0, by omega, fun i hi => ?_⟩
  rw [hd i (by rw [List.length_append]; omega), List.getElem_append_left hi]

section
variable {m mb M : Mem} {e ctx pp : Ptr} {T k rb : Nat} {X : Nat → Prop} {F : Facts}
  {fr : List Slot} {c full : List Aeneas.Std.U8}

/-- `talloc_strdup_append_buffer (result, a)`, for a literal `a`. -/
theorem St.kids_dup_append {f : Ptr → Ptr → Achates.M Ptr}
    (hf : Contract.strdupAppendBuffer f)
    (hS : St (KidsF m e ctx T X mb ((rb, strBlock c (some T)) :: F)) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hp : ParentsIn m) (hc : TallocParent m ctx)
    (hrb : T < rb) (hF : ∀ x ∈ F, x.1 < rb) (hq : Stays m mb T F pp full)
    {a : Ptr} {u : List Aeneas.Std.U8} (ha : Stays m mb T [] a (u ++ [⟨0⟩]))
    (h0 : ∀ c ∈ u, c ≠ ⟨0⟩) (hu : u ≠ []) (hl : c.length + u.length + 1 < Mem.allocLimit) :
    ∃ rb' M', (f (.obj rb 0) a).run M = .ok (.obj rb' 0, M') ∧ T < rb' ∧ (∀ x ∈ F, x.1 < rb') ∧
      St (KidsF m e ctx T X mb ((rb', strBlock (c ++ u) (some T)) :: F)) k fr M' := by
  have hT := hS.world.1.after
  obtain ⟨hJ, h1, h2, h3⟩ := hS.kids_more hk hn hp hc hrb (fun x hx => ⟨hF x hx, hq.par x hx⟩) u
  exact ⟨_, _, hf M rb _ c u a hJ (ha.region hS.world (by simp)) h0 hu
    (ha.ne (by omega) (by simp)) (by
      intro h
      cases h
      exact Nat.lt_irrefl _ hrb) hl, h1, fun x hx => (h2 x hx).1, h3⟩

/-- `talloc_strndup_append_buffer (result, a, n)`, for `n` bytes of the path. -/
theorem St.kids_ndup_append {f : Ptr → Ptr → U64 → Achates.M Ptr}
    (hf : Contract.strndupAppendBuffer f)
    (hS : St (KidsF m e ctx T X mb ((rb, strBlock c (some T)) :: F)) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = 4) (hp : ParentsIn m) (hc : TallocParent m ctx)
    (hrb : T < rb) (hF : ∀ x ∈ F, x.1 < rb) {pb : Nat} {po o : Int}
    (hq : Stays m mb T F (.obj pb po) full)
    {u l : List Aeneas.Std.U8} {n : U64} (ha : Region M (.obj pb o) (u ++ l))
    (hnu : n.toNat = u.length) (h0 : ∀ c ∈ u, c ≠ ⟨0⟩) (hu : u ≠ [])
    (hl : c.length + u.length + 1 < Mem.allocLimit) :
    ∃ rb' M', (f (.obj rb 0) (.obj pb o) n).run M = .ok (.obj rb' 0, M') ∧ T < rb' ∧
      (∀ x ∈ F, x.1 < rb') ∧
      St (KidsF m e ctx T X mb ((rb', strBlock (c ++ u) (some T)) :: F)) k fr M' := by
  have hT := hS.world.1.after
  obtain ⟨hJ, h1, h2, h3⟩ := hS.kids_more hk hn hp hc hrb (fun x hx => ⟨hF x hx, hq.par x hx⟩) u
  refine ⟨_, _, hf M rb _ c u (.obj pb o) n hJ (region_left ha) hnu h0 hu ?_ (by
      intro h
      cases h
      exact Nat.lt_irrefl _ hrb) hl, h1, fun x hx => (h2 x hx).1, h3⟩
  intro o' h
  cases h
  exact hq.ne (by omega) hF po rfl

end

/-- The rest of a round that a `case` left. -/
theorem ite_left {α : Type} {a b : Bool} {x y : α} (h : a = true ∨ b = true) :
    (if a = true then x else if b = true then x else y) = x := by
  rcases h with h | h <;> simp [h]

/-! ## The loop over the parts -/

section
open Aeneas.Std rmpv_misc
variable {H : Type}

/-- The state between two parts: the port has the result `r` so far and is at
the byte `i` of the path `full`, `n` bytes long; the C side is at the same
byte, and its result is the block `rb`. -/
def RoundAt (m mb : Mem) (e ctx : Ptr) (T : Nat) (F : Facts) (k pb : Nat) (po : Int)
    (full r : List Aeneas.Std.U8) (i : Nat) (M : Mem) : Prop :=
  i ≤ full.length + 1 ∧ r.length ≤ i ∧ (∀ c ∈ r, c ≠ ⟨0⟩) ∧ ∃ rb, T < rb ∧
    (∀ x ∈ F, x.1 < rb) ∧
    St (KidsF m e ctx T (fun _ => False) mb ((rb, strBlock r (some T)) :: F)) k
      [valS Ptr (some (.obj T 0)), valS Ptr (some (.obj rb 0)), rawS 8 8,
        valS Ptr (some (.obj pb (po + (full.length : Int))))] M

/-- The port from `x` on. -/
abbrev partsLeft (inst : host.Host H) (h : H) (full : Slice Aeneas.Std.U8)
    (x : alloc.vec.Vec Aeneas.Std.U8 × Usize) : Result (alloc.vec.Vec Aeneas.Std.U8 × H) :=
  Aeneas.Std.bind (partsFrom full x.1 x.2) (answer inst h full)

theorem parts_dots {inst : host.Host H} {h : H} {full : Slice Aeneas.Std.U8}
    {x : alloc.vec.Vec Aeneas.Std.U8 × Usize} (he : partsFrom full x.1 x.2 = .ok none) :
    partsLeft inst h full x = Aeneas.Std.bind (inst.realpath h full) fun o =>
      match o.1 with
      | none => .ok (⟨full⟩, o.2)
      | some v => .ok (v, o.2) := by
  show Aeneas.Std.bind _ _ = _
  rw [he, Aeneas.Std.bind_ok, answer]
  congr 1

/-- The loop's state in both, `b` the C side's own. -/
def RoundInv (m mb : Mem) (e ctx : Ptr) (T : Nat) (F : Facts) (k pb : Nat) (po : Int)
    (full : Slice Aeneas.Std.U8) (b : Ptr × Bool) (M : Mem)
    (x : alloc.vec.Vec Aeneas.Std.U8 × Usize) : Prop :=
  b = (.obj pb (po + (x.2.val : Int)), false) ∧
    RoundAt m mb e ctx T F k pb po full.val x.1.val x.2.val M

/-- The state after the loop: at the end of the path, or at a `..`, where the
answer is the world's and its string is under the caller's parent. -/
def RoundEnd (inst : host.Host H) (h : H) (m mb : Mem) (e ctx : Ptr) (T : Nat) (F : Facts)
    (k pb : Nat) (po : Int) (full : Slice Aeneas.Std.U8) (b : Ptr × Bool) (M : Mem)
    (res : Result (alloc.vec.Vec Aeneas.Std.U8 × H)) : Prop :=
  (b.2 = false ∧ ∃ x : alloc.vec.Vec Aeneas.Std.U8 × Usize, ¬ x.2.val < full.val.length ∧
    res = partsLeft inst h full x ∧ RoundAt m mb e ctx T F k pb po full.val x.1.val x.2.val M) ∨
  (b.2 = true ∧ ∃ v w mb' rb, res = .ok (v, w) ∧ T < rb ∧
    St (KidsF m e ctx T (fun _ => False) mb' [(rb, strBlock v.val (parentOf ctx))]) k
      [valS Ptr (some (.obj T 0)), valS Ptr (some (.obj rb 0)), rawS 8 8, rawS 8 8] M)

end

/-- The next step by what it does (`h : x.run M = .ok (a, M')`), at the head
of the goal or at the head of its first step. -/
macro "sim_run " h:term : tactic => `(tactic| (
  first
  | refine Equiv.Sim.step $h ?_
  | refine Equiv.Sim.assoc (Equiv.Sim.step $h ?_)
  try sim_norm))

/-- `result[0]`, for a result that has no NUL in it. -/
theorem first_char {M : Mem} {rb : Nat} {l : List Aeneas.Std.U8}
    (hr : Region M (.obj rb 0) (l ++ [⟨0⟩])) (h : ∀ x ∈ l, x ≠ ⟨0⟩) :
    ∃ v : I8, (Ptr.add (.obj rb 0) 1 0).run M = .ok (.obj rb 0, M) ∧
      (Mem.load I8 (.obj rb 0)).run M = .ok (v, M) ∧ (v != 0) = decide (l ≠ []) := by
  have hp : 0 < (l ++ [(⟨0⟩ : Aeneas.Std.U8)]).length := by simp
  obtain ⟨h1, h2⟩ := char_at hr (i := 0) (z := 0) hp rfl
  refine ⟨_, h1, h2, ?_⟩
  rw [Bool.eq_iff_iff, char_zero]
  exact ((not_congr (first_of_empty h hp)).trans not_not).symm.trans decide_eq_true_iff.symm

set_option hygiene false in
/-- `return talloc_steal (talloc_ctx, result)`, after the context is freed. -/
macro "normal_give " hp:ident hcx:ident : tactic => `(tactic| (
  sim_run (hS.load_val (j := 1) rfl)
  obtain ⟨M4, hrun, hS1⟩ := hS.kids_give rfl rfl (by assumption) $hcx
  sim_run hrun
  clear hS hrun
  obtain ⟨M5, hrun, hS⟩ := hS1.store_val (j := 1) (x := Achates.Ptr.obj _ 0) rfl rfl
    (Equiv.CStr.size_encode_ptr _) (Equiv.CStr.decode_encode_obj _ _)
  sim_run hrun
  clear hS1 hrun
  simp only [List.set_cons_succ, List.set_cons_zero] at hS
  refine Equiv.Sim.val ?_
  sim_norm
  normal_finish $hp $hcx (by assumption) (Equiv.strBlock_region (hS.world.2 _ (.head _)).2)
    (fun _ h => by
      rw [(hS.world.2 _ (.head _)).2] at h
      cases h
      rfl)))

end Equiv
