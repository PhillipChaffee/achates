import Equiv.SimCStr
import Equiv.RingSteps
import Equiv.Parents
import Equiv.Host

/-!
# A copy of a C string that the function cuts in place

`mp_mkdirp (dir)` makes each directory on the way to `dir`. C copies the
string (`ta_xstrdup`). At each `/` it writes a NUL over the byte, calls
`mkdir` on the copy, which now ends there, and writes the `/` back; at the
end it frees the copy. The port copies nothing: it calls `mkdir` on the
bytes before the `/`.

The copy is a block of the function's own, so the proof keeps it as it
keeps a local: a slot (`strS`) that holds a list of bytes. A store sets one
byte of the list, so the store of the `/` gives the list the round started
with. `ta_free` ends the block as the end of a frame ends a local
(`St.free`), and the caller's memory is as it was.
-/

namespace Equiv
open Achates

/-! ## A talloc allocation of the function's own -/

/-- A talloc allocation under no parent and without a destructor, which
holds the bytes `bs` and no more. -/
def strS (bs : List Aeneas.Std.U8) : Slot := fun blk =>
  blk.live = true ∧ blk.readonly = false ∧ blk.kind = .talloc ∧ blk.dtor = none ∧
    blk.parent = none ∧ blk.data = (bs.map byte).toArray

/-- Inside a function called at `m` whose only block of its own holds
`bs`. -/
abbrev Copied (m : Mem) (bs : List Aeneas.Std.U8) (M : Mem) : Prop :=
  St (Still m 1) m.blocks.size [strS bs] M

/-- Every live block's parent, if it has one, is a block the memory
holds. -/
def LiveParents (m : Mem) : Prop :=
  ∀ i (h : i < m.blocks.size), m.blocks[i].live = true →
    ∀ q, m.blocks[i].parent = some q → q < m.blocks.size

theorem ParentsIn.live {m M : Mem} (h : ParentsIn m) (hU : Unchanged m M) : LiveParents M := by
  obtain ⟨h1, h2, h3⟩ := hU
  intro i hi hl q hq
  by_cases hm : i < m.blocks.size
  · have h4 := h2 i hm
    rw [Array.getElem?_eq_getElem hi] at h4
    rw [Option.some.inj h4] at hq
    exact Nat.lt_of_lt_of_le (h i hm q hq) h1
  · rw [h3 i hi (by omega)] at hl
    cases hl

/-- A block pushed onto the caller's memory, as the function's own. -/
theorem copied_push {m : Mem} {blk : Block} {bs : List Aeneas.Std.U8} (h : strS bs blk) :
    Copied m bs { m with blocks := m.blocks.push blk } := by
  refine ⟨⟨by simp, fun i hi => ?_, fun i b hi hb => ?_, fun _ h => h⟩, fun j t hj => ?_,
    fun M' j f hj _ hW => hW.modify (by simpa using hj) f⟩
  · simp only [Array.getElem?_push, ite_eq_right (show ¬ i = m.blocks.size by omega)]
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · cases j with
    | zero =>
      cases hj
      exact ⟨blk, by simp, h⟩
    | succ j => simp at hj

/-- `ta_xstrdup (NULL, p)` for a string `bs` without a NUL in it. -/
theorem run_ta_xstrdup {m : Mem} {p : Ptr} {bs : List Aeneas.Std.U8}
    (h : Region m p (bs ++ [⟨0⟩])) (hz : Loop.cnt bs = bs) (hs : bs.length + 2 < Mem.allocLimit) :
    ∃ M, (Talloc.ta_xstrdup .null p).run m = .ok (.obj m.blocks.size 0, M) ∧
      Copied m (bs ++ [⟨0⟩]) M := by
  obtain ⟨b, o, rfl⟩ := region_obj h
  have hn : (UInt.ofNat 64 ((Loop.cnt bs).map toU8).length).toNat = bs.length := by
    rw [List.length_map, hz]
    exact uint64_toNat (by simp only [Mem.allocLimit] at hs; omega)
  have hcut : cut (bs ++ [⟨0⟩]) bs.length = bs := by
    unfold cut
    rw [List.take_left']
    · exact hz
    · rfl
  let blk : Block := {
    data := ((bs ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray, align := 16, kind := .talloc,
    parent := none }
  refine ⟨_, ?_, copied_push (blk := blk) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  unfold Talloc.ta_xstrdup
  rw [ite_eq_right (by simp)]
  simp only [StateT.run_bind]
  rw [Loop.run_cstr h (fun _ _ => rfl)]
  simp only [except_bind_ok]
  rw [run_ta_xstrndup (tallocParent_null m) h (by rw [hn]; simp) (by simp; omega), hn, hcut]
  rfl

section
variable {m M : Mem} {bs : List Aeneas.Std.U8}

theorem Copied.region (hS : Copied m bs M) : Region M (.obj m.blocks.size 0) bs := by
  obtain ⟨blk, hb, hl, -, -, -, -, hd⟩ := hS.slots 0 _ rfl
  refine ⟨_, _, blk, rfl, hb, hl, le_refl _, by rw [hd]; simp, fun i hi => ?_⟩
  rw [hd]
  simp [hi]

/-- `p + i` for the copy `p`. -/
theorem Copied.add (hS : Copied m bs M) {i j : Nat} {k : Int} (hk : k = j)
    (h : i + j ≤ bs.length) : (Ptr.add (.obj m.blocks.size (i : Int)) 1 k).run M =
      .ok (.obj m.blocks.size ((i + j : Nat) : Int), M) := by
  subst hk
  have hr := Loop.region_drop hS.region i (by omega)
  rw [Int.zero_add] at hr
  have h1 := Loop.rg_add0 hr (fun _ _ => rfl) 1 (j : Int) (by omega)
    (by rw [List.length_drop]; omega)
  rw [h1]
  simp

/-- `p[i] = v` for the copy `p`. -/
theorem Copied.store (hS : Copied m bs M) {i : Nat} (hi : i < bs.length) (v : I8) :
    ∃ M', (Mem.store (.obj m.blocks.size (i : Int)) v).run M = .ok ((), M') ∧
      Copied m (bs.set i ⟨v.bv⟩) M' := by
  have hj : ([strS bs] : List Slot)[0]? = some (strS bs) := rfl
  obtain ⟨blk, hb, hl, hro, -, -, -, hd⟩ := hS.slots 0 _ hj
  have hsz : blk.data.size = bs.length := by rw [hd]; simp
  have he : CVal.encode v = #[byte ⟨v.bv⟩] := by
    show leBytes 1 v.bv.toNat = _
    simp only [leBytes, byte, toU8]
    apply Array.ext
    · simp
    · intro q h1 h2
      simp only [Array.size_ofFn] at h1
      obtain rfl : q = 0 := by omega
      simp only [Array.getElem_ofFn, Nat.mul_zero, Nat.shiftRight_zero, List.getElem_toArray,
        List.getElem_cons_zero]
      exact congrArg (fun x => MByte.byte (UInt8.ofBitVec x))
        ((BitVec.ofNat_toNat 8 v.bv).trans (BitVec.setWidth_eq _))
  have hacc : AccessOk M (m.blocks.size + 0) (i : Int) (CVal.encode v).size 1 true := by
    unfold AccessOk
    rw [hb]
    refine ⟨hl, by omega, ?_, fun _ => hro, Or.inl (le_refl _)⟩
    rw [he, hsz]
    simp only [List.size_toArray, List.length_singleton]
    omega
  refine ⟨_, s_storeBytes hacc, hS.update hj (s' := strS (bs.set i ⟨v.bv⟩))
    (fun _ _ => rfl) fun blk' hs => ?_⟩
  obtain ⟨hl', hro', hk, hdt, hp, hd'⟩ := hs
  refine ⟨hl', hro', hk, hdt, hp, ?_⟩
  show write blk'.data (i : Int).toNat (CVal.encode v) = _
  rw [hd', he, Int.toNat_natCast]
  apply Array.ext_getElem?
  intro q
  rw [getElem?_write]
  simp only [List.size_toArray, List.length_singleton, List.length_map, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_set]
  by_cases h : i = q
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left hi, Nat.sub_self]
    rfl
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- `ta_free (p)` for the copy `p`. -/
theorem Copied.free (hS : Copied m bs M) (hp : LiveParents m) :
    ∃ M', (Talloc.ta_free (.obj m.blocks.size 0)).run M = .ok ((), M') ∧ Unchanged m M' := by
  obtain ⟨blk, hb, hl, -, hk, hdt, hpar, -⟩ := hS.slots 0 _ rfl
  rw [Nat.add_zero] at hb
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  have hbo : blockOf M m.blocks.size = blk := blockOf_eq hb
  have hsz := hS.world.size
  have hleaf : TaLeaf M m.blocks.size := by
    refine ⟨by rw [hbo]; exact hk, by rw [hbo]; exact hdt, fun i hi hlive _ q hq => ?_⟩
    have hg : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi
    by_cases h1 : i < m.blocks.size
    · have h2 := hS.world.old i h1
      rw [hg, Array.getElem?_eq_getElem h1] at h2
      rw [Option.some.inj h2] at hlive hq
      have := hp i h1 hlive q hq
      omega
    · by_cases h2 : i = m.blocks.size
      · subst h2
        rw [hblk, hpar] at hq
        cases hq
      · rw [hS.world.past i _ (by omega) hg] at hlive
        cases hlive
  refine ⟨_, run_ta_free_leaf hleaf hlt (by rw [hblk]; exact hl), ?_, fun i hi => ?_,
    fun i hi hk => ?_⟩
  · simp only [Array.size_modify]
    omega
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size = i by omega)]
    rw [hS.world.old i hi, Array.getElem?_eq_getElem hi]
  · simp only [Array.size_modify] at hi
    simp only [Array.getElem_modify]
    by_cases h1 : m.blocks.size = i
    · rw [ite_eq_left h1]
      rfl
    · rw [ite_eq_right h1]
      exact hS.world.past i _ (by omega) (Array.getElem?_eq_getElem hi)

end

/-! ## `strchr` on both sides -/

theorem mem_ne_zero {l : List Aeneas.Std.U8} (h : Loop.cnt l = l) : ∀ x ∈ l, x ≠ 0#u8 := by
  intro x hx h0
  rw [← h] at hx
  exact Loop.cnt_nz l x hx (by rw [h0]; rfl)

theorem cnt_self {l : List Aeneas.Std.U8} (h : ∀ x ∈ l, x ≠ 0#u8) : Loop.cnt l = l := by
  unfold Loop.cnt
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons, ite_eq_left (by simpa using h a List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The port's `strchr` from index `i` on: the first byte that is `c`, or
the first NUL. -/
theorem strchr_loop_index (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Aeneas.Std.U8) :
    ∀ k (i : Aeneas.Std.Usize), i.val + k = (Loop.cnt s.val).length →
      ∃ o, rmpv_misc.clib.strchr_loop s c i = .ok o ∧ o.map (·.val) =
        ((((Loop.cnt s.val).drop i.val).map toU8 ++ [0]).findIdx? (· = toU8 c)).map
          (· + i.val) := by
  have hle := Loop.cnt_length_le s.val
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [rmpv_misc.clib.strchr_loop.eq_1]
    unfold rmpv_misc.clib.cstr_at
    have hdrop : (Loop.cnt s.val).drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdrop]
    have hcur : (if i < Aeneas.Std.Slice.len s then s.index_usize i
        else Aeneas.Std.Result.ok 0#u8) = Aeneas.Std.Result.ok 0#u8 := by
      split
      · rename_i hlt
        have hlt' : i.val < s.val.length := by simpa [r_ult, BitVec.lt_def] using hlt
        rw [index_ok s i hlt']
        congr 1
        have := Loop.cnt_end s.val (by omega)
        simpa [← hi] using this
      · rfl
    rw [hcur]
    simp only [Aeneas.Std.bind_ok, result_bind_ok]
    by_cases hc : (0#u8 : Aeneas.Std.U8) = c
    · subst hc
      exact ⟨some i, by simp, by simp [List.findIdx?_cons, Loop.toU8_zero]⟩
    · refine ⟨none, by simp [hc], ?_⟩
      have : ¬ (0 : UInt8) = toU8 c := fun h => hc (toU8_inj (Loop.toU8_zero.trans h))
      simp [List.findIdx?_cons, this]
  | succ k ih =>
    intro i hi
    have hlt : i.val < (Loop.cnt s.val).length := by omega
    have hlt' : i.val < s.val.length := by omega
    rw [rmpv_misc.clib.strchr_loop.eq_1]
    unfold rmpv_misc.clib.cstr_at
    rw [ite_eq_left (by simpa [r_ult, BitVec.lt_def] using hlt'), index_ok s i hlt']
    simp only [Aeneas.Std.bind_ok, result_bind_ok]
    rw [List.drop_eq_getElem_cons hlt, ← Loop.cnt_get s.val i.val hlt, List.map_cons,
      List.cons_append, List.findIdx?_cons]
    have hnz : s.val[i.val] ≠ 0#u8 := by
      intro h
      have := Loop.cnt_nz s.val _ (List.getElem_mem hlt)
      rw [← Loop.cnt_get s.val i.val hlt, h] at this
      exact this Loop.toU8_zero
    by_cases hc : s.val[i.val] = c
    · exact ⟨some i, by simp [hc], by simp [hc]⟩
    · have hc' : ¬ toU8 s.val[i.val] = toU8 c := fun h => hc (toU8_inj h)
      obtain ⟨j, hj, hjv⟩ := succ_ok i (by
        have := s.property; have := Aeneas.Std.Usize.max_def; scalar_tac)
      obtain ⟨o, ho, hos⟩ := ih j (by omega)
      refine ⟨o, by simp only [hc, hnz, ↓reduceIte, hj, Aeneas.Std.bind_ok, result_bind_ok, ho],
        ?_⟩
      rw [hos, hjv, ite_eq_right (by simpa using hc'), Option.map_map]
      congr 1
      funext q
      simp only [Function.comp]
      omega

/-- `strchr (p + i, c)` for a string `bs` at `p` without a NUL in it, and
the port's `strchr` of the bytes from `i` on: neither finds the byte, or
both find it at the same place. -/
theorem strchr_both {M : Mem} {b : Nat} {bs : List Aeneas.Std.U8}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {i : Nat} {c : I32} {x : Aeneas.Std.U8}
    (hr : Region M (.obj b 0) (bs ++ [⟨0⟩])) (hz : Loop.cnt bs = bs) (hi : i ≤ bs.length)
    (hs : s.val = bs.drop i) (hc : UInt8.ofNat (SInt.toU 8 c).toNat = toU8 x) (hx : x ≠ 0#u8) :
    ((Libc.strchr (.obj b (i : Int)) c).run M = .ok (.null, M) ∧
      rmpv_misc.clib.strchr_loop s x 0#usize = .ok none) ∨
    ∃ d : Aeneas.Std.Usize, (Libc.strchr (.obj b (i : Int)) c).run M =
        .ok (.obj b ((i + d.val : Nat) : Int), M) ∧
      rmpv_misc.clib.strchr_loop s x 0#usize = .ok (some d) ∧ i + d.val < bs.length ∧
      bs[i + d.val]? = some x := by
  have hr' := Loop.region_drop hr i (by simp; omega)
  rw [Int.zero_add, List.drop_append_of_le_length hi, ← hs] at hr'
  have hcs : Loop.cnt s.val = s.val := cnt_self fun y hy =>
    mem_ne_zero hz y (List.mem_of_mem_drop (hs ▸ hy))
  have h1 := Loop.run_strchr hr' (fun _ _ => rfl) c
  rw [hc] at h1
  unfold Loop.cstrchr at h1
  obtain ⟨o, ho, hv⟩ := strchr_loop_index s x _ 0#usize (Nat.zero_add _)
  have h0 : (0#usize : Aeneas.Std.Usize).val = 0 := rfl
  rw [h0, List.drop_zero, hcs] at hv
  rw [hcs] at h1
  cases hf : (s.val.map toU8 ++ [0]).findIdx? (· = toU8 x) with
  | none =>
    rw [hf] at h1 hv
    cases o with
    | none => exact Or.inl ⟨h1, ho⟩
    | some d => simp at hv
  | some d' =>
    rw [hf] at h1 hv
    cases o with
    | none => simp at hv
    | some d =>
      have hd : d.val = d' := by simpa using hv
      subst hd
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hx0 : (0 : UInt8) ≠ toU8 x := fun h => hx (toU8_inj (h.symm.trans Loop.toU8_zero.symm))
      have hdl : d.val < s.val.length := by
        by_contra hnonneg
        rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hnonneg)] at hp
        simp only [List.getElem_singleton, decide_eq_true_eq] at hp
        exact hx0 hp
      rw [List.getElem_append_left (by simpa using hdl), List.getElem_map, decide_eq_true_eq] at hp
      have hl : s.val.length = bs.length - i := by rw [hs, List.length_drop]
      refine Or.inr ⟨d, ?_, ho, by omega, ?_⟩
      · rw [h1]
        simp
      · have h2 : s.val[d.val]? = some x := by
          rw [List.getElem?_eq_getElem hdl, toU8_inj hp]
        rwa [hs, List.getElem?_drop] at h2

/-- `strchr` just past a string's block reads past its end. -/
theorem strchr_past {M : Mem} {b n : Nat} {blk : Block} (hb : M.blocks[b]? = some blk)
    (hl : blk.live = true) (hn : blk.data.size = n) (c : I32) :
    ∃ e, (Libc.strchr (.obj b (n : Int)) c).run M = .error e ∧ Undefined e := by
  have hadd : (Ptr.add (.obj b (n : Int)) 1 ((0 : Nat) : Int)).run M =
      .ok (.obj b (n : Int), M) := by
    rw [run_add hb hl (by omega) (by omega)]
    simp
  have hacc : ¬ AccessOk M b (n : Int) 1 1 false := by
    unfold AccessOk
    rw [hb]
    rintro ⟨-, -, h, -⟩
    push_cast at h
    omega
  refine ⟨.ub (accessMsg M b (n : Int) 1 1 false), ?_, trivial⟩
  unfold Libc.strchr Libc.cstr
  simp only [StateT.run_bind]
  rw [run_live (off := (n : Int)) hb hl]
  simp only [except_bind_ok]
  rw [show blk.data.size - (n : Int).toNat + 1 = 0 + 1 by omega, Libc.cstr.go]
  simp only [StateT.run_bind]
  rw [hadd]
  simp only [except_bind_ok, Mem.loadByte, StateT.run_bind]
  rw [run_loadBytes_if, ite_eq_right hacc]
  rfl

/-! ## The bytes before the cut -/

/-- The copy with a NUL over byte `i`, up to that NUL. -/
theorem take_set_nul {bs : List Aeneas.Std.U8} {i : Nat} (hi : i < bs.length)
    (z : Aeneas.Std.U8) : ((bs ++ [z]).set i ⟨0⟩).take (i + 1) = bs.take i ++ [⟨0⟩] := by
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_take, List.getElem?_set]
  by_cases h : q < i
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_take, ite_eq_left h]
  · by_cases h1 : q = i
    · subst h1
      rw [ite_eq_left (by omega), ite_eq_left rfl, ite_eq_left (by simp; omega),
        List.getElem?_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt hi)]
    · rw [ite_eq_right (by omega), List.getElem?_eq_none (by simp; omega)]

/-- A byte written over with a NUL and then with what it was. -/
theorem set_back {bs : List Aeneas.Std.U8} {i : Nat} {x z : Aeneas.Std.U8}
    (h : bs[i]? = some x) : ((bs ++ [z]).set i ⟨0⟩).set i x = bs ++ [z] := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [List.set_set]
  apply List.ext_getElem?
  intro q
  rw [List.getElem?_set]
  by_cases h1 : i = q
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left (by simp; omega), List.getElem?_append_left hi, h]
  · rw [ite_eq_right h1]

/-- The copy cut at byte `i`, as the C string of the bytes before. -/
theorem Copied.cut {m M : Mem} {bs : List Aeneas.Std.U8} {i : Nat}
    (hS : Copied m ((bs ++ [(⟨0⟩ : Aeneas.Std.U8)]).set i ⟨0⟩) M) (hi : i < bs.length)
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hs : s.val = bs.take i) :
    IsCStr M (.obj m.blocks.size 0) s := by
  have h := Loop.region_take hS.region (i + 1)
  rw [take_set_nul hi, ← hs] at h
  exact h

/-! ## The port's steps -/

/-- `&s[i..]` with `i` in range. -/
theorem index_from_val (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (h : i.val ≤ s.val.length) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s
      { start := i } = .ok y ∧ y.val = s.val.drop i.val :=
  ⟨_, index_from_ok s i h, drop_val s i⟩

end Equiv

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that makes a directory for each prefix of its C string
argument that ends before a `/`, unless the callee of the theorem `he`
says that the argument is there. `h` is the argument's hypothesis, `s` the
port's slice, `hl` that it is short enough to copy, `hp` that the parents
of the caller's blocks are blocks (`ParentsIn`), `hm` the contract of
`mkdir`, `r` the port's function and `rl` its loop. -/
macro "sim_mkdirs " h:ident s:ident &" short " hl:ident &" parents " hp:ident
    &" exists " he:ident &" mkdir " hm:ident &" port " r:ident &" loop " rl:ident : tactic => do
  let r1 := mkIdent (rl.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hmk := $hm
    unfold Equiv.Host.mkdir at hmk
    obtain ⟨y1, hy1, hc1⟩ := Equiv.bstr0_ok $s
    have hcs := ($h).content hy1
    have hcc : Equiv.Loop.cnt y1.val = y1.val := by rw [hc1, Equiv.cnt_cnt]
    have hlen : y1.val.length < Equiv.allocBound := by
      have h1 := Equiv.Loop.cnt_length_le ($s).val
      have h2 : ($s).val.length < Equiv.allocBound := $hl
      rw [hc1]
      omega
    have hnz : ∀ b ∈ y1.val, b ≠ ⟨0⟩ := Equiv.mem_ne_zero hcc
    clear $h
    obtain ⟨_, _, rfl⟩ := Equiv.region_obj hcs.region
    sim_unfold
    sim_begin
    sim_port [$r:ident, hy1]
    sim_call $he
    rintro ex M1 ⟨_, w1⟩ - ⟨hU, rfl⟩
    clear hS
    sim_port []
    sim_if Iff.rfl
    · -- The directory is there.
      sim_lines
      exact ⟨_, rfl, hU⟩
    clear hc hq
    replace hcs := Equiv.Region.still hU hcs
    have hlive := ($hp).live hU
    unfold Equiv.allocBound at hlen
    refine Equiv.Sim.step_ex (Equiv.run_ta_xstrdup hcs hcc
      (by unfold Achates.Mem.allocLimit; omega)) (fun M hS => ?_)
    sim_lines
    by_cases h0 : y1.val.length = 0
    · -- Of the empty path C reads the byte past the NUL.
      have hs0 : (y1.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).length = 1 := by simp [h0]
      refine Equiv.Sim.step (Equiv.Copied.add hS (i := 0) (j := 1) rfl (by omega)) ?_
      sim_lines
      refine Equiv.Sim.loop_alone (σ := Unit)
        (fun b M _ => b = Achates.Ptr.obj M1.blocks.size ((0 + 1 : Nat) : Int) ∧
          Equiv.Copied M1 (y1.val ++ [⟨0⟩]) M) (fun _ => 0) (fun _ _ _ => False) (s := ())
        ⟨rfl, hS⟩ ?_ (fun _ _ h => h.elim)
      rintro _ M _ ⟨rfl, hS⟩
      obtain ⟨blk, hb, hbl, -, -, -, -, hbd⟩ := hS.slots 0 _ rfl
      obtain ⟨e, he1, he2⟩ := Equiv.strchr_past (n := 0 + 1) hb hbl
        (by rw [hbd]; simp [h0]) (47 : Achates.I32)
      sim_norm
      exact Equiv.Sim.undef he1 he2
    refine Equiv.Sim.port (ite_eq_right h0) ?_
    refine Equiv.Sim.step (Equiv.Copied.add hS (i := 0) (j := 1) rfl (by simp)) ?_
    sim_lines
    refine Equiv.Sim.loop_end (rf := fun t => $rl _ t.1 y1 t.2.1 t.2.2) (s := (w1, 1#usize, true))
      (fun b M t => Equiv.Copied M1 (y1.val ++ [⟨0⟩]) M ∧ t.2.1.val ≤ y1.val.length ∧
        (t.2.2 = true ∧ b = Achates.Ptr.obj M1.blocks.size (t.2.1.val : Int) ∨
          t.2.2 = false ∧ b = Achates.Ptr.null))
      (fun t => 2 * (y1.val.length - t.2.1.val) + t.2.2.toNat)
      (fun _ M p => Equiv.Copied M1 (y1.val ++ [⟨0⟩]) M ∧ ∃ w, p = .ok w)
      ⟨hS, (show 1 ≤ y1.val.length by omega), Or.inl ⟨rfl, rfl⟩⟩ ?_ ?_
    · rintro _ M ⟨w, i, _⟩ ⟨hS, hle, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine Equiv.Sim.port (($r1 _ _ _ _ _).trans (ite_eq_left rfl)) ?_
        obtain ⟨t, ht, htv⟩ := Equiv.index_from_val y1 i hle
        have hle' : i.val ≤ y1.val.length := hle
        sim_norm
        rcases Equiv.strchr_both (c := (47 : Achates.I32)) (x := 47#u8) (Equiv.Copied.region hS) hcc hle' htv rfl
            (by decide) with ⟨hC, hR⟩ | ⟨d, hC, hR, hd, hdx⟩
        · -- The last name.
          sim_port [ht, rmpv_misc.clib.strchr, hR]
          refine Equiv.Sim.step hC ?_
          sim_lines
          refine Equiv.Sim.call_eq (hmk _ w _ y1 _ (Equiv.Copied.region hS) hnz)
            (Equiv.FuelMono.of_const fun _ _ => rfl) rfl ?_
          rintro _ M' ⟨_, w'⟩ - ⟨hU', -⟩
          replace hS := hS.call hU'
          sim_port []
          sim_lines
          exact Equiv.Round.yield (w', i, false) rfl ⟨hS, hle, Or.inr ⟨rfl, rfl⟩⟩
            (show 2 * (y1.val.length - i.val) + 0 < 2 * (y1.val.length - i.val) + 1 by omega)
        · -- A name before a `/`.
          obtain ⟨j, hj, hjv⟩ := Equiv.usize_add (a := i) (b := d) (by omega)
          obtain ⟨j1, hj1, hj1v⟩ := Equiv.usize_add (a := d) (b := 1#usize)
            (show d.val + 1 < 2 ^ 32 by omega)
          have hj1v' : j1.val = d.val + 1 := hj1v
          obtain ⟨j2, hj2, hj2v⟩ := Equiv.usize_add (a := i) (b := j1) (by omega)
          obtain ⟨y, hy, hyv⟩ := Equiv.index_to_ok y1 j (by omega)
          sim_port [ht, rmpv_misc.clib.strchr, hR, hj, hy, hj1, hj2]
          refine Equiv.Sim.step hC ?_
          sim_lines
          refine Equiv.Sim.step_ex (Equiv.Copied.store hS (by simp; omega) _) (fun M hS => ?_)
          have hcut := Equiv.Copied.cut hS hd (by rw [hyv, hjv])
          have hynz : ∀ b ∈ y.val, b ≠ ⟨0⟩ := fun b hb =>
            hnz b (List.mem_of_mem_take (by rw [← hyv]; exact hb))
          sim_lines
          refine Equiv.Sim.call_eq (hmk _ w _ y _ hcut hynz)
            (Equiv.FuelMono.of_const fun _ _ => rfl) rfl ?_
          rintro _ M' ⟨_, w'⟩ - ⟨hU', -⟩
          replace hS := hS.call hU'
          sim_port []
          sim_lines
          refine Equiv.Sim.step (Equiv.Copied.add hS (j := 1) rfl (by simp; omega)) ?_
          sim_lines
          refine Equiv.Sim.step_ex (Equiv.Copied.store hS (by simp; omega) _) (fun M hS => ?_)
          replace hS : Equiv.Copied M1 (y1.val ++ [⟨0⟩]) M := by
            rw [← Equiv.set_back (z := ⟨0⟩) hdx]
            exact hS
          sim_lines
          have hv2 : j2.val = i.val + d.val + 1 := by omega
          exact Equiv.Round.yield (w', j2, true) rfl
            ⟨hS, (show j2.val ≤ y1.val.length by omega), Or.inl ⟨rfl, by rw [hv2]⟩⟩
            (show 2 * (y1.val.length - j2.val) + 1 < 2 * (y1.val.length - i.val) + 1 by omega)
      · -- The loop has ended.
        refine Equiv.Sim.port ($r1 _ _ _ _ _) ?_
        sim_port []
        sim_lines
        exact Equiv.Round.done ⟨hS, _, rfl⟩
    · rintro _ M ⟨hS, w, hw⟩
      sim_norm
      refine Equiv.Sim.step_ex (Equiv.Copied.free hS hlive) (fun M' hU' => ?_)
      sim_lines
      exact ⟨w, hw, Equiv.unchanged_trans hU hU'⟩))
