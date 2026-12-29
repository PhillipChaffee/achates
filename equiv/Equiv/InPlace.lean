import Equiv.LoopTactic
import Equiv.OffsetsCalls
import Equiv.Write
/-!
A loop that replaces each byte of a `struct bstr` argument, in place, by
what a callee gives for it (`bstr_lower`), against the port's loop that
updates its slice and gives it back.

* `placeMem m b o w a`: the caller's memory `m` with the bytes `w` from
  byte `o` of block `b` on, where the argument's `start` points, and the C
  side's copy of the argument (`a`) pushed after the caller's blocks. The
  loop's invariant (`PlaceInv`) says the memory is `Unchanged` from it,
  with the port's slice so far as `w`.
* `place_store_if`: the C side's store of a byte is undefined (where the
  block may not be written: a string literal), or leaves that form, with
  the byte the port sets.
* `place_end`: where the function ends, the memory is the caller's but for
  the bytes of the argument, which holds the port's slice.

Only the theorems of this shape import this module
(`src/equiv/sides/inplace.rs`).
-/
open Achates
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace Equiv

/-- Writing the bytes a place holds leaves it as it was. -/
theorem write_same {d : Array MByte} {off : Nat} {bs : Array MByte}
    (h : ∀ i (hi : i < bs.size), d[off + i]? = some bs[i]) : write d off bs = d := by
  apply Array.ext_getElem?
  intro j
  rw [Loop.write_get]
  split
  · rename_i hj
    have h1 := h (j - off) (by omega)
    rw [show off + (j - off) = j by omega] at h1
    rw [h1, Array.getElem?_eq_getElem (by omega)]
  · rfl

/-- One byte written over a run of bytes written before is the run with
that byte set. -/
theorem write_set (d : Array MByte) (off k : Nat) (w : List Aeneas.Std.U8) (x : Aeneas.Std.U8)
    (hk : k < w.length) :
    write (write d off (w.map byte).toArray) (off + k) #[byte x] =
      write d off ((w.set k x).map byte).toArray := by
  apply Array.ext_getElem?
  intro j
  simp only [Loop.write_get, Loop.size_write, List.size_toArray, List.length_map, List.length_set,
    List.length_cons, List.length_nil, Nat.zero_add]
  by_cases hj : j = off + k
  · subst hj
    by_cases hd : off + k < d.size
    · rw [if_pos (by omega), if_pos (by omega)]
      simp [hk]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [if_neg (by omega)]
    split
    · simp [List.getElem?_set, show ¬ k = j - off by omega]
    · rfl

/-- Writing over a region the bytes it holds leaves the memory. -/
theorem wr_same {m : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) s) : wr m b o (s.map byte).toArray = m := by
  obtain ⟨_, _, blk, hp, hb, hl, h0, hsz, hd⟩ := h
  cases hp
  have hw : write blk.data o.toNat (s.map byte).toArray = blk.data := by
    apply write_same
    intro i hi
    simp only [List.size_toArray, List.length_map] at hi
    rw [hd i hi]
    simp
  have hm : m.blocks.modify b (fun blk =>
      { blk with data := write blk.data o.toNat (s.map byte).toArray }) = m.blocks := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_modify]
    split
    · rename_i hi
      subst hi
      rw [hb, Option.map_some]
      simp only [hw]
    · rfl
  unfold wr
  rw [if_pos h0, hm]

theorem setSlice_whole {s w : List Aeneas.Std.U8} (h : w.length = s.length) :
    s.setSlice! 0 w = w := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
  rw [← h, Nat.min_self, List.take_length, h, List.drop_length, List.append_nil]

/-- The region `s` after its bytes are written with as many others. -/
theorem wr_region {m : Mem} {b : Nat} {o : Int} {s w : List Aeneas.Std.U8}
    (h : Region m (.obj b o) s) (hl : w.length = s.length) :
    Region (wr m b o (w.map byte).toArray) (.obj b o) w := by
  have h1 := region_wr_in (ds := w) (o := o) 0 h (by simp) (by omega)
  rwa [setSlice_whole hl] at h1

/-- The memory of a loop that writes a `struct bstr` argument's bytes in
place: the caller's `m`, with `w` where the argument's `start` points
(byte `o` of block `b`), and the C side's copy `a` of the argument. -/
def placeMem (m : Mem) (b : Nat) (o : Int) (w : List Aeneas.Std.U8) (a : Agg) : Mem :=
  { wr m b o (w.map byte).toArray with
    blocks := (wr m b o (w.map byte).toArray).blocks.push
      { data := a.bytes, align := 8, kind := .stack } }

section
variable {m M : Mem} {a : Agg} {b : Nat} {o : Int} {s w : List Aeneas.Std.U8}

theorem placeMem_size : (placeMem m b o w a).blocks.size = m.blocks.size + 1 := by
  simp only [placeMem, Array.size_push, wr_size]

theorem placeMem_local : (placeMem m b o w a).blocks[m.blocks.size]? =
    some { data := a.bytes, align := 8, kind := .stack } := by
  simp only [placeMem]
  rw [Array.getElem?_push, if_pos (by rw [wr_size])]

theorem placeMem_old {i : Nat} (hi : i < m.blocks.size) :
    (placeMem m b o w a).blocks[i]? = (wr m b o (w.map byte).toArray).blocks[i]? := by
  simp only [placeMem]
  rw [Array.getElem?_push, if_neg (by rw [wr_size]; omega)]

/-- The memory where the loop starts. -/
theorem placeMem_start (h : Region m (.obj b o) s) :
    placeMem m b o s a =
      { m with blocks := m.blocks.push { data := a.bytes, align := 8, kind := .stack } } := by
  simp only [placeMem, wr_same h]

/-- The caller's blocks, in the loop's memory. -/
theorem place_old (hU : Unchanged (placeMem m b o w a) M) :
    ∀ i, i < (wr m b o (w.map byte).toArray).blocks.size →
      M.blocks[i]? = (wr m b o (w.map byte).toArray).blocks[i]? := by
  intro i hi
  rw [wr_size] at hi
  have hlt : i < (placeMem m b o w a).blocks.size := by rw [placeMem_size]; omega
  rw [hU.2.1 i hlt, ← Array.getElem?_eq_getElem hlt, placeMem_old hi]

/-- The bytes the loop has written so far. -/
theorem place_region (h : Region m (.obj b o) s) (hl : w.length = s.length)
    (hU : Unchanged (placeMem m b o w a) M) : Region M (.obj b o) w :=
  region_frame (wr_region h hl) (place_old hU)

/-! ## The steps of a pass -/

/-- The address of the copy's `len`. -/
theorem place_len_ptr (hU : Unchanged (placeMem m b o w a) M) (h16 : a.bytes.size = 16) :
    (Ptr.add (.obj m.blocks.size 0) 1 8).run M = .ok (.obj m.blocks.size 8, M) := by
  have h1 := Loop.u_add (es := 1) (i := 8) (off := 0) hU (by
    unfold AddOk
    rw [placeMem_local]
    refine ⟨rfl, by omega, ?_⟩
    simp only [h16]
    omega)
  simpa using h1

/-- The copy's `len`. -/
theorem place_len {n : Nat} (hU : Unchanged (placeMem m b o w a) M) (h16 : a.bytes.size = 16)
    (hlen : Agg.get U64 a 8 = .ok (UInt.ofNat 64 n)) :
    (Mem.load U64 (.obj m.blocks.size 8)).run M = .ok (UInt.ofNat 64 n, M) := by
  rw [Loop.u_load hU (by
    unfold AccessOk
    rw [placeMem_local]
    refine ⟨rfl, by omega, ?_, by simp, .inr ⟨by decide, show (8 : Nat) % CVal.align U64 = 0 by decide⟩⟩
    simp only [h16]
    decide), blockOf_eq placeMem_local]
  have h1 : CVal.decode (α := U64)
      (a.bytes.extract (8 : Int).toNat ((8 : Int).toNat + CVal.size U64)) =
        .ok (UInt.ofNat 64 n) := hlen
  simp only [h1]

/-- The copy's `start`. -/
theorem place_start {p : Ptr} (hU : Unchanged (placeMem m b o w a) M) (h16 : a.bytes.size = 16)
    (hst : Agg.get Ptr a 0 = .ok p) :
    (Mem.load Ptr (.obj m.blocks.size 0)).run M = .ok (p, M) := by
  rw [Loop.u_load hU (by
    unfold AccessOk
    rw [placeMem_local]
    refine ⟨rfl, by omega, ?_, by simp, .inr ⟨by decide, show (8 : Nat) % CVal.align Ptr = 0 by decide⟩⟩
    simp only [h16]
    decide), blockOf_eq placeMem_local]
  have h1 : CVal.decode (α := Ptr)
      (a.bytes.extract (0 : Int).toNat ((0 : Int).toNat + CVal.size Ptr)) = .ok p := hst
  simp only [h1]

/-- The address of the byte at `i`. -/
theorem place_add {i : Int} (h : Region m (.obj b o) s) (hl : w.length = s.length)
    (hU : Unchanged (placeMem m b o w a) M) (h0 : 0 ≤ i) (h1 : i ≤ w.length) :
    (Ptr.add (.obj b o) 1 i).run M = .ok (.obj b (o + i), M) := by
  have h2 := Loop.rg_add0 (place_region h hl hU) (fun _ _ => rfl) 1 i (by simpa using h0)
    (by simpa using h1)
  simpa using h2

/-- The byte at `i`. -/
theorem place_load {i : Int} (h : Region m (.obj b o) s) (hl : w.length = s.length)
    (hU : Unchanged (placeMem m b o w a) M) (h0 : 0 ≤ i) (h1 : i.toNat < w.length) :
    (Mem.load Achates.U8 (.obj b (o + i))).run M = .ok (Loop.cU8 (w[i.toNat]'h1), M) :=
  Loop.rg_load (place_region h hl hU) (fun _ _ => rfl) i h0 h1

/-- The byte a C `char` is, converted to `unsigned char`, in memory. -/
theorem encode_toU8 (r : Achates.I8) : CVal.encode (SInt.toU 8 r) = #[byte (Equiv.charU8 r)] := by
  show leBytes 1 (SInt.toU 8 r).toNat = _
  have h1 : (SInt.toU 8 r).toNat = r.bv.toNat := by
    show (BitVec.ofInt 8 r.bv.toInt).toNat = r.bv.toNat
    rw [BitVec.ofInt_toInt]
  rw [h1]
  simp only [leBytes, byte, toU8, Equiv.charU8]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_ofFn] at h1
    have : i = 0 := by omega
    subst this
    simp only [Array.getElem_ofFn, Nat.mul_zero, Nat.shiftRight_zero, List.getElem_toArray,
      List.getElem_cons_zero]
    congr 1
    apply UInt8.toBitVec_inj.mp
    simp [UInt8.toBitVec_ofNat]

/-- The port's write of a byte inside the slice. -/
theorem place_update (w : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (x : Aeneas.Std.U8) (h : i.val < w.val.length) : w.update i x = .ok (w.set i x) := by
  simp only [Aeneas.Std.Slice.update, Aeneas.Std.Slice.set, Aeneas.Std.Slice.setAtNat,
    List.getElem?_eq_getElem h]

/-- The loop's memory after a byte is stored at `k`. -/
theorem place_store (h : Region m (.obj b o) s) (hU : Unchanged (placeMem m b o w a) M) {k : Nat}
    (hk : k < w.length) (x : Aeneas.Std.U8) :
    Unchanged (placeMem m b o (w.set k x) a) (wr M b (o + k) #[byte x]) := by
  obtain ⟨_, _, blk, hp, hb, -, h0, -, -⟩ := h
  cases hp
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have h1 := unchanged_modify hU (b := b) (by rw [placeMem_size]; omega)
    (fun blk => { blk with data := write blk.data (o + k).toNat #[byte x] })
  have h2 : { placeMem m b o w a with
      blocks := (placeMem m b o w a).blocks.modify b fun blk =>
        { blk with data := write blk.data (o + k).toNat #[byte x] } } =
      placeMem m b o (w.set k x) a := by
    simp only [placeMem, wr, if_pos h0, Mem.mk.injEq, and_true]
    apply Array.ext_getElem?
    intro i
    simp only [Array.getElem?_modify, Array.getElem?_push, Array.size_modify]
    by_cases hi : b = i
    · subst hi
      rw [if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, hb]
      simp only [Option.map_some, Option.some.injEq]
      rw [show (o + k).toNat = o.toNat + k by omega, write_set _ _ _ _ _ hk]
    · simp only [if_neg hi]
  rw [h2] at h1
  unfold wr
  rw [if_pos (by omega)]
  exact h1

/-- The C side's store of the byte `r` at `k`: undefined, or the loop's
memory with that byte. -/
theorem place_store_if (h : Region m (.obj b o) s) (hU : Unchanged (placeMem m b o w a) M)
    {i : Int} (h0 : 0 ≤ i) (h1 : i.toNat < w.length) (r : Achates.I8) (al : Nat) :
    (∃ M', (Mem.storeBytes (.obj b (o + i)) (CVal.encode (SInt.toU 8 r)) al).run M = .ok ((), M') ∧
        Unchanged (placeMem m b o (w.set i.toNat (Equiv.charU8 r)) a) M') ∨
      ∃ e, (Mem.storeBytes (.obj b (o + i)) (CVal.encode (SInt.toU 8 r)) al).run M = .error (.ub e) := by
  rw [run_storeBytes_if, encode_toU8]
  split
  · refine .inl ⟨_, rfl, ?_⟩
    have h2 := place_store h hU h1 (Equiv.charU8 r)
    rwa [Int.toNat_of_nonneg h0] at h2
  · exact .inr ⟨_, rfl⟩

/-- The `start` of the argument is one pointer. -/
theorem place_start_eq {a : Agg} {p q : Ptr} (h : Agg.get Ptr a 0 = .ok p)
    (h' : Agg.get Ptr a 0 = .ok q) : p = q := by
  rw [h] at h'
  exact Except.ok.inj h'

/-! ## The loop's invariant, and the end of the function -/

/-- The invariant: the memory is the loop's with the port's slice, which is
as long as the argument, and both count the same `int`, at most that
length. -/
def PlaceInv (m : Mem) (a : Agg) (b : Nat) (o : Int) (n : Nat) (i : Achates.I32) (M : Mem)
    (st : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32) : Prop :=
  Unchanged (placeMem m b o st.1.val a) M ∧ st.1.val.length = n ∧ i = Loop.cI32 st.2 ∧
    0 ≤ st.2.val ∧ st.2.val ≤ n

/-- What holds where the loop ends: the same, with the slice the port gives
back. -/
def PlacePost (m : Mem) (a : Agg) (b : Nat) (o : Int) (n : Nat) (_ : Achates.I32) (M : Mem)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  Unchanged (placeMem m b o y.val a) M ∧ y.val.length = n

/-- The invariant where the loop starts. -/
theorem place_init {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : Region m (.obj b o) s.val) :
    PlaceInv m a b o s.val.length (0 : Achates.I32)
      { m with blocks := m.blocks.push { data := a.bytes, align := 8, kind := .stack } }
      (s, 0#i32) := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · rw [placeMem_start h]
    exact unchanged_refl _
  · exact Int.le_refl 0
  · exact Int.natCast_nonneg _

/-- Where the function ends, its copy of the argument dies. -/
theorem place_end {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : Region m (.obj b o) s.val)
    (h16 : a.bytes.size = 16) (hst : Agg.get Ptr a 0 = .ok (.obj b o))
    (hlen : Agg.get U64 a 8 = .ok (UInt.ofNat 64 s.val.length))
    (hU : Unchanged (placeMem m b o y.val a) M) (hl : y.val.length = s.val.length) :
    UnchangedIn m { M with blocks := M.blocks.modify m.blocks.size kill } [(.obj b o, s.length)] ∧
      IsBstr { M with blocks := M.blocks.modify m.blocks.size kill } a y := by
  have hU1 : Unchanged (wr m b o (y.val.map byte).toArray)
      { M with blocks := M.blocks.modify m.blocks.size kill } := by
    have h1 := Loop.unchanged_pop1 (m := wr m b o (y.val.map byte).toArray) hU
    rwa [wr_size] at h1
  have hW : UnchangedIn m (wr m b o (y.val.map byte).toArray) [(.obj b o, s.length)] := by
    apply unchangedIn_wr_of (unchangedIn_refl m _)
    have : s.length = s.val.length := rfl
    simp [Covers, hl, this]
  refine ⟨?_, h16, .obj b o, hst, ?_, ?_⟩
  · obtain ⟨hs, hk, hd⟩ := hW
    obtain ⟨hs1, hk1, hd1⟩ := hU1
    refine ⟨Nat.le_trans hs hs1, ?_, ?_⟩
    · intro i hi
      obtain ⟨blk', hb', he, hsz, hj⟩ := hk i hi
      have hi1 : i < (wr m b o (y.val.map byte).toArray).blocks.size := by rw [wr_size]; exact hi
      refine ⟨blk', ?_, he, hsz, hj⟩
      rw [hk1 i hi1, ← Array.getElem?_eq_getElem hi1, hb']
    · intro i hi h_ge
      exact hd1 i hi (by rw [wr_size]; exact h_ge)
  · have : y.length = s.val.length := hl
    rw [this]
    exact hlen
  · exact region_frame (wr_region h hl) (fun i hi => by
      rw [hU1.2.1 i hi, ← Array.getElem?_eq_getElem hi])

end

end Equiv

/-- Arithmetic of a pass: the count is not negative and below the length. -/
macro "place_arith" : tactic => `(tactic| first
  | omega
  | (simp only [equiv_nat, equiv_loop_nat, Equiv.Loop.toInt_cI32] at *; omega)
  | loop_arith)

/-- One step of a pass on the loop's memory. -/
macro "place_step" : tactic => `(tactic| first
  | (rw [Equiv.place_len_ptr ?hU ?h16]
     case hU => assumption
     case h16 => assumption)
  | (rw [Equiv.place_len ?hU ?h16 ?hl]
     case hU => assumption
     case h16 => assumption
     case hl => assumption)
  | (rw [Equiv.place_start ?hU ?h16 ?hs]
     case hU => assumption
     case h16 => assumption
     case hs => assumption)
  | (rw [Equiv.place_add ?hr ?hl ?hU ?h0 ?h1]
     case hr => assumption
     case hl => assumption
     case hU => assumption
     case h0 => place_arith
     case h1 => place_arith)
  | (rw [Equiv.place_load ?hr ?hl ?hU ?h0 ?h1]
     case hr => assumption
     case hl => assumption
     case hU => assumption
     case h0 => place_arith
     case h1 => place_arith)
  | (rw [Equiv.place_update _ _ _ ?h]
     case h => place_arith))

open Lean Elab Tactic Meta in
/-- The C side's store of a byte into the argument: undefined, or the
memory after it named, in the loop's form. `hr` is the argument's region in
the caller's memory. -/
elab "place_store " hr:term:max : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Pass 10 do throwError "place_store: not a pass"
  let mut c := goal.getArg! 8
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  unless c.isAppOfArity ``StateT.run 5 do throwError "place_store: no step"
  let act := (c.getArg! 3).consumeMData
  unless act.isAppOfArity ``Achates.Mem.storeBytes 3 do throwError "place_store: not a store"
  let M ← Term.exprToSyntax (c.getArg! 4)
  let al ← Term.exprToSyntax (act.getArg! 2)
  evalTactic (← `(tactic| (
    rcases Equiv.place_store_if (M := $M) (al := $al) $hr (by assumption) (by place_arith)
      (by place_arith) _ with ⟨M', hrun, hU'⟩ | ⟨e, hrun⟩
    all_goals rw [hrun]
    all_goals simp only [Equiv.except_bind_ok, Equiv.except_bind_error])))

/-- A leaf of a pass: the port's slice given back, the invariant again one
byte on, or a pass that is undefined. -/
macro "place_leaf" : tactic => `(tactic| first
  | ((with_reducible refine Equiv.pass_done ?_)
     exact ⟨by assumption, by assumption⟩)
  | ((with_reducible refine Equiv.pass_yield2 _ _ ?hi ?hm)
     case hi =>
       refine ⟨?hU, ?hl, rfl, ?h0, ?h1⟩
       case hU =>
         simp only [Aeneas.Std.Slice.set_val_eq, Aeneas.Std.UScalar.ofNatCore_val_eq]
         assumption
       case hl => first | assumption | (simp; assumption)
       case h0 => place_arith
       case h1 => place_arith
     case hm => place_arith)
  | ((with_reducible refine Equiv.pass_undef ?_); simp only [Equiv.Undefined]; done))

/-- A pass of the loop, from the invariant to its leaves: `eq` unfolds the
port's loop once, and `hr` is the argument's region. -/
syntax "place_pass " term:max term:max : tactic
macro_rules
  | `(tactic| place_pass $eq $hr) => `(tactic| (
      intro cst M st hinv
      obtain ⟨w, i⟩ := st
      obtain ⟨hU, hw, hc, hi0, hin⟩ := hinv
      dsimp only at hU hw hc hi0 hin ⊢
      subst hc
      rw [$eq:term]
      simp only [StateT.run_bind, Equiv.except_bind_ok]
      repeat' (first | place_leaf | place_step | place_store $hr | sym_step_loop)))

/-- The function's end, after the loop: `hr` is the argument's region. -/
syntax "place_after " term:max : tactic
macro_rules
  | `(tactic| place_after $hr) => `(tactic| (
      intro cst M y hpost
      obtain ⟨hU, hl⟩ := hpost
      simp only [StateT.run_bind, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure,
        Equiv.s_popFrame, List.foldl_cons, List.foldl_nil]
      exact Or.inl ⟨_, _, rfl, _, rfl,
        Equiv.place_end $hr (by assumption) (by assumption) (by assumption) hU hl⟩))
