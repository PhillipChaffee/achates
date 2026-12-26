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
theorem Sim.ite_join {α β γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {c : Prop}
    [Decidable c] {x : Achates.M β} {y : β → Achates.M δ} {K : Nat → Achates.M α} {M : Mem}
    {r : Aeneas.Std.Result γ} {I : Mem → Prop}
    (h1 : c → ∃ a M1 d M2, x.run M = .ok (a, M1) ∧ (y a).run M1 = .ok (d, M2) ∧ I M2)
    (h2 : ¬ c → I M) (hk : ∀ M', I M' → Sim P K M' r) :
    Sim P (fun f => if c then x >>= fun a => y a >>= fun _ => K f else K f) M r := by
  by_cases h : c
  · simp only [h, ite_true]
    obtain ⟨a, M1, d, M2, hx, hy, hI⟩ := h1 h
    exact Sim.step hx (Sim.step hy (hk _ hI))
  · simp only [h, ite_false]
    exact hk _ (h2 h)

/-! ## The world's `realpath` -/

theorem KinStep.unchangedIn {par : Option Nat} {k : Nat} {M M' : Mem} {rs : List (Ptr × Nat)}
    (hU : UnchangedIn M M' rs) (hz : M'.blocks.size = M.blocks.size) : KinStep par k M M' := by
  have hg : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → ∃ y : Block, M.blocks[i]? = some y ∧
      blk.live = y.live ∧ blk.kind = y.kind ∧ blk.parent = y.parent ∧ blk.dtor = y.dtor :=
    fun i blk hb => by
      have hlt := (Array.getElem?_eq_some_iff.mp hb).1
      obtain ⟨x, hx, he, -⟩ := hU.2.1 i (by omega)
      rw [hb] at hx
      cases hx
      have hs := block_same he
      exact ⟨_, Array.getElem?_eq_getElem (by omega), hs.1, hs.2.2.2.1, hs.2.2.2.2.1,
        hs.2.2.2.2.2⟩
  refine ⟨by omega, fun i _ ⟨blk, hb, hl⟩ => ?_, fun _ ha i blk hi hb hl hk => ?_,
    fun _ ha i blk hi hb hl => ?_⟩
  · obtain ⟨y, hy, h1, -⟩ := hg i blk hb
    exact ⟨y, hy, h1.symm.trans hl⟩
  · obtain ⟨y, hy, h1, h2, h3, -⟩ := hg i blk hb
    exact h3.trans (ha i y hi hy (h1.symm.trans hl) (h2.symm.trans hk))
  · obtain ⟨y, hy, h1, -, -, h4⟩ := hg i blk hb
    exact h4.trans (ha i y hi hy (h1.symm.trans hl))

/-- What `realpath` gives back. -/
def mallocBlock (c : List Aeneas.Std.U8) : Block :=
  { data := (List.map byte (c ++ [⟨0⟩])).toArray, align := 16, kind := .malloc }

section
variable {m mb M M' : Mem} {e ctx : Ptr} {T k : Nat} {X : Nat → Prop} {F : Facts} {fr : List Slot}

/-- The state after a write of `errno`. -/
theorem St.kids_errno (hS : St (KidsF m e ctx T X mb F) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = 4) (hw : Host.Writable mb e 4 4) (hU : UnchangedIn M M' [(e, 4)])
    (hz : M'.blocks.size = M.blocks.size) :
    ∃ mb', St (KidsF m e ctx T X mb' F) k fr M' := by
  have hG : GrownWorld M M' (.obj T 0) [(e, 4)] :=
    ⟨hU.1, hU.2.1, fun i blk hi hb _ => by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega⟩
  obtain ⟨mb', hS1, -⟩ := (hS.facts_out hk hn).kids_grown hk hn hw hG (.unchangedIn hU hz)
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

end Equiv
