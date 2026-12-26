import Equiv.Read
import Equiv.SimTactic
import Equiv.SimPort
import Equiv.StructFrame

/-!
# The steps of a reader of a text, under `Sim`

What `json.c`'s readers do between two calls, each step on the state
`Equiv.Read.At` (`Equiv/Read.lean`): a tag and a pointer stored in the
node, the text's string cut out by the port, a run of bytes that a test
takes. The macros at the end put them together for a function by its
shape; the generator gives them the hypotheses' names.
-/

namespace Equiv.Read
open Achates Equiv.Tree

variable {m : Mem} {M M' : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int}
  {b : Nat} {o : Int} {s : List Aeneas.Std.U8} {pos : Nat} {bd : Nat} {od : Int}

/-! ## The node written -/

/-- `dst->format = t; dst->u.string = q;`: the node's two members, and
every block but the node's as it was. -/
theorem At.put (h : At m M rs ks bs os b o s pos) (hd : AccessOk M bd od 16 8 true)
    (hr : ((Ptr.obj bd od, 16) : Ptr × Nat) ∈ rs ∨ m.blocks.size ≤ bd)
    (hs : ApartAt (.obj bd od) 16 (.obj bs os) 8)
    (ht : ApartAt (.obj bd od) 16 (.obj b o) (s.length + 1)) (t : U32) (c : Nat) (x : Int) :
    (Ptr.add (.obj bd od) 1 8).run M = .ok (.obj bd (od + 8), M) ∧
    ∃ M1, (Mem.store (.obj bd (od + 8)) t).run M = .ok ((), M1) ∧
      ∃ M2, (Mem.store (.obj bd od) (Ptr.obj c x)).run M1 = .ok ((), M2) ∧
        At m M2 rs ks bs os b o s pos ∧ FieldIs M2 (.obj bd od) 8 U32 t ∧
        FieldIs M2 (.obj bd od) 0 Ptr (.obj c x) ∧ AccessOk M2 bd od 16 8 true ∧
        ∀ i, i ≠ bd → M2.blocks[i]? = M.blocks[i]? := by
  have h4 : (CVal.encode t).size = 4 := CStr.size_encode_uint _
  have h8 : (CVal.encode (Ptr.obj c x)).size = 8 := CStr.size_encode_ptr _
  have hadd : AddOk M bd od 1 8 := addOk_slot hd (by decide) (by decide)
  have hacc : AccessOk M bd (od + 8) 4 4 true := by
    unfold AccessOk at hd ⊢
    split at hd
    · obtain ⟨h1, h2, h3, h5, h6⟩ := hd
      refine ⟨h1, by omega, by omega, h5, .inr ?_⟩
      rcases h6 with h6 | h6 <;> omega
    · exact hd.elim
  have hacc0 : AccessOk M bd od 8 8 true := by
    unfold AccessOk at hd ⊢
    split at hd
    · obtain ⟨h1, h2, h3, h5, h6⟩ := hd
      exact ⟨h1, h2, by omega, h5, h6⟩
    · exact hd.elim
  refine ⟨by rw [s_add hadd]; simp, wr M bd (od + 8) (CVal.encode t), ?_,
    wr (wr M bd (od + 8) (CVal.encode t)) bd od (CVal.encode (Ptr.obj c x)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h4]
    exact hacc
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h8]
    exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr hacc0
  · exact (h.wr_slot hr hs ht (by omega) (by rw [h4]; omega)).wr_slot hr hs ht (Int.le_refl _)
      (by rw [h8]; omega)
  · refine fieldIs_wr_apart ?_ (.inr (.inr (by rw [h8]; exact Int.le_refl _)))
    exact fieldIs_wr_encode hd rfl rfl (by decide) (by decide) (by decide)
      (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) t)
  · exact fieldIs_wr_encode ((accessOk_wr _ _ _ _ _ _ _ _ _).mpr hd) rfl (by omega)
      (Int.le_refl _) (by decide) (by decide) (CStr.size_encode_ptr _) (CStr.decode_encode_obj c x)
  · exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr ((accessOk_wr _ _ _ _ _ _ _ _ _).mpr hd)
  · intro i hi
    rw [wr_getElem?, ite_eq_right (fun h => hi h.2.symm), wr_getElem?, ite_eq_right
        (fun h => hi h.2.symm)]

/-- `*src - start`, for `start` a place in the text before the cursor. -/
theorem At.diff (h : At m M rs ks bs os b o s pos) {k : Nat} (hk : k ≤ pos)
    (hs : s.length + 2 < Mem.allocLimit) :
    ∃ d : I64, (Ptr.diff (.obj b (o + (pos : Int))) (.obj b (o + (k : Int))) 1).run M = .ok (d, M) ∧
      (SInt.toU 64 d).toNat = pos - k := by
  have hle := h.le
  simp only [Mem.allocLimit] at hs
  refine ⟨SInt.ofInt 64 ((pos : Int) - (k : Int)), ?_, ?_⟩
  · rw [Loop.walk_diff h.text (fun _ _ => rfl) pos k, ite_eq_right (by omega)]
  · rw [show (pos : Int) - (k : Int) = ((pos - k : Nat) : Int) by omega]
    show (BitVec.ofInt 64 (BitVec.ofInt 64 ((pos - k : Nat) : Int)).toInt).toNat = _
    rw [BitVec.ofInt_toInt, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega

/-! ## The return -/

/-- A reader's return of 0, from where it stands: the value stays. -/
theorem At.gives {α : Type} {R : Mem → Ptr → α → Prop} {S S' : Aeneas.Std.Slice Aeneas.Std.U8}
    {pos0 pos' : Aeneas.Std.Usize} {n : Nat} {v : α} {es : List (Ptr × Nat)}
    (h : At m M ((.obj bs os, 8) :: (.obj bd od, n) :: (.obj b o, S.length) :: es) [] bs os b o
        S'.val
      pos'.val) (hd : AccessOk M bd od n 8 true) (hl : S'.length = S.length)
    (h0 : pos0.val ≤ pos'.val) (hp : S'.val.take pos0.val = S.val.take pos0.val)
    (hv : Stays R n 8 (fun j => j < m.blocks.size) b o pos'.val M (.obj bd od) v) :
    Gives R n 8 m (.obj bd od) (.obj bs os) b o S pos0 es 0 M (0#i32, v, S', pos') := by
  have hle := h.le
  have ht : AccessOk M b o pos'.val 1 true := by
    have := h.room.text
    unfold AccessOk at this ⊢
    split at this
    · exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
    · exact this.elim
  exact ⟨rfl, .inl rfl, h.grown, h.src, h.text, hl, h0, Nat.le_trans hle (Nat.le_of_eq hl), hp,
    fun _ => ⟨hv.here rfl hd (by decide) ht, hv⟩⟩

/-- A reader's return of -1. -/
theorem At.gives_none {α : Type} {R : Mem → Ptr → α → Prop} {S S' : Aeneas.Std.Slice Aeneas.Std.U8}
    {pos0 pos' : Aeneas.Std.Usize} {n al : Nat} {v : α} {es : List (Ptr × Nat)}
    (h : At m M ((.obj bs os, 8) :: (.obj bd od, n) :: (.obj b o, S.length) :: es) [] bs os b o
        S'.val
      pos'.val) (hl : S'.length = S.length)
    (h0 : pos0.val ≤ pos'.val) (hp : S'.val.take pos0.val = S.val.take pos0.val) :
    Gives R n al m (.obj bd od) (.obj bs os) b o S pos0 es (SInt.ofInt 32 (-1)) M
      ((-1)#i32, v, S', pos') :=
  ⟨rfl, .inr rfl, h.grown, h.src, h.text, hl, h0, Nat.le_trans h.le (Nat.le_of_eq hl), hp,
    fun h => absurd h (by decide)⟩

/-! ## A run of bytes that a test takes -/

/-- The bytes of the text from `a` up to `e` that `f` takes or that are
`x`; the byte at `e` is neither. -/
def Run (f : Aeneas.Std.U8 → Aeneas.Std.Result Bool) (x : Aeneas.Std.U8) (s : List Aeneas.Std.U8)
    (a e : Nat) : Prop :=
  a ≤ e ∧ ∀ k, a ≤ k → k < e → f (Loop.cat s k) = .ok true ∨ Loop.cat s k = x

theorem Run.nil (f : Aeneas.Std.U8 → Aeneas.Std.Result Bool) (x : Aeneas.Std.U8)
    (s : List Aeneas.Std.U8) (a : Nat) : Run f x s a a :=
  ⟨Nat.le_refl _, fun k h1 h2 => absurd h1 (by omega)⟩

theorem Run.succ {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} {x : Aeneas.Std.U8} {a e : Nat}
    (h : Run f x s a e) (he : f (Loop.cat s e) = .ok true ∨ Loop.cat s e = x) :
    Run f x s a (e + 1) :=
  ⟨by have := h.1; omega, fun k h1 h2 => by
    by_cases hk : k = e
    · rw [hk]; exact he
    · exact h.2 k h1 (by omega)⟩

/-- None of the run's bytes is a NUL, where the test does not take NUL. -/
theorem Run.no_nul {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} {x : Aeneas.Std.U8} {a e : Nat}
    (h : Run f x s a e) (h0 : f 0#u8 = .ok false) (hx : x ≠ 0#u8) (he : e ≤ s.length) :
    ∀ y ∈ (s.drop a).take (e - a), y ≠ 0#u8 := by
  intro y hy h1
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  rw [List.length_take, List.length_drop] at hi
  have hc : Loop.cat s (a + i) = 0#u8 := by
    rw [← h1, List.getElem_take, List.getElem_drop]
    simp [Loop.cat, List.getD, List.getElem?_eq_getElem (show a + i < s.length by omega)]
  rcases h.2 (a + i) (by omega) (by omega) with h2 | h2 <;> rw [hc] at h2
  · rw [h0] at h2
    simp at h2
  · exact hx h2.symm

/-- The bytes `a` to `e` of the text, `e` set to NUL, and that NUL. -/
theorem region_cut {k a e : Nat} (hr : Region M (.obj b o) (s.set e ⟨0⟩ ++ [⟨0⟩])) (ha : a ≤ e)
    (he : e < s.length) (hk : k = e) :
    Region M (.obj b (o + (a : Int))) (((s.set e ⟨0⟩).drop a).take (k - a) ++ [⟨0⟩]) := by
  subst hk
  have h1 := Loop.region_drop hr a (by simp; omega)
  obtain ⟨b1, o1, blk, hp, hb, hl, h0, hsz, hd⟩ := h1
  cases hp
  refine ⟨_, _, blk, rfl, hb, hl, h0, ?_, fun i hi => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_set,
      List.length_singleton] at hsz ⊢
    omega
  · simp only [List.length_append, List.length_take, List.length_drop, List.length_set,
      List.length_singleton] at hi
    rw [hd i (by simp only [List.length_drop, List.length_append, List.length_set,
      List.length_singleton]; omega)]
    congr 2
    by_cases hi' : i = k - a
    · subst hi'
      rw [List.getElem_append_right (by simp)]
      simp only [List.getElem_drop, List.getElem_singleton]
      rw [List.getElem_append_left (by simp; omega)]
      simp only [show a + (k - a) = k by omega, List.getElem_set_self]
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getElem_append_left (by simp; omega)]

/-! ## The port's side -/

/-- `src[a..e].to_vec()`. -/
theorem port_cut {γ : Type} {S : Aeneas.Std.Slice Aeneas.Std.U8} {a e : Aeneas.Std.Usize}
    (h1 : a.val ≤ e.val) (h2 : e.val ≤ S.val.length)
    (f : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Result γ) :
    ∃ v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8,
      v.val = (S.val.drop a.val).take (e.val - a.val) ∧
      (Aeneas.Std.bind (Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) S
          { start := a, «end» := e }) fun s =>
        Aeneas.Std.bind (Aeneas.Std.alloc.slice.Slice.to_vec Aeneas.Std.core.clone.CloneU8 s) f) =
        f v := by
  rw [index_range_ok S a e h1 h2, Aeneas.Std.bind_ok, to_vec_u8, Aeneas.Std.bind_ok]
  exact ⟨_, subslice_val S a e, rfl⟩

/-- `src[e] = 0`. -/
theorem port_nul {S : Aeneas.Std.Slice Aeneas.Std.U8} {e : Aeneas.Std.Usize}
    (h : e.val < S.val.length) :
    ∃ S' : Aeneas.Std.Slice Aeneas.Std.U8, S.update e 0#u8 = .ok S' ∧
      S'.val = S.val.set e.val ⟨0⟩ ∧ S'.length = S.length := by
  refine ⟨_, Loop.update_set S e _ h, ?_, ?_⟩
  · exact Aeneas.Std.Slice.set_val_eq S e 0#u8
  · simp only [Aeneas.Std.Slice.length, Aeneas.Std.Slice.set_val_eq, List.length_set]

/-- `e + 1` for a place in the text. -/
theorem port_next {S : Aeneas.Std.Slice Aeneas.Std.U8} {e : Aeneas.Std.Usize}
    (h : e.val < S.val.length) :
    ∃ e' : Aeneas.Std.Usize, (e + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok e' ∧
      e'.val = e.val + 1 := by
  have hb : e.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have := Loop.length_lt_usize S
    omega
  exact ⟨_, Loop.usize_succ e hb, Aeneas.Std.UScalar.ofNatCore_val_eq hb⟩

/-! ## The tests on a byte -/

/-- C's `c == '..'` on a `char`, widened, next to the port's on the byte. -/
theorem char_eq (x c : Aeneas.Std.U8) (n : Nat) (hn : n < 128) (hc : c.val = n) :
    (SInt.toS 32 (Loop.cI8 x) == (no_index (OfNat.ofNat n) : I32)) = decide (x = c) := by
  rw [Loop.toS_cI8_beq_lit x n hn]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h, hc]⟩
  exact Aeneas.Std.UScalar.eq_of_val_eq (h.trans hc.symm)

/-- C's `c != '..'` on a `char`, widened, next to the port's on the byte. -/
theorem char_ne (x c : Aeneas.Std.U8) (n : Nat) (hn : n < 128) (hc : c.val = n) :
    (SInt.toS 32 (Loop.cI8 x) != (no_index (OfNat.ofNat n) : I32)) = (x != c) := by
  rw [bne, char_eq x c n hn hc]
  by_cases h : x = c <;> simp [h]

/-- What a C test of a `char` that returns an `int` has to give next to the
port's test of the byte: the same truth value, and no write. -/
abbrev TestSpec (g : Nat → I8 → Achates.M I32) (f : Aeneas.Std.U8 → Aeneas.Std.Result Bool) : Prop
    :=
  ∀ (m : Mem) (c : I8), Equal (fun r m' y => Unchanged m m' ∧ r = ofBool y) (fun fuel => g fuel c) m
    (f (charU8 c))

/-- A place in the text whose byte is not NUL is before the text's end. -/
theorem lt_of_char {e : Nat} (h : Loop.cat s e ≠ 0#u8) : e < s.length := Loop.cat_lt_of_ne h

/-- Where the port's test takes the byte, it is no NUL. -/
theorem ne_of_test {f : Aeneas.Std.U8 → Aeneas.Std.Result Bool} (h0 : f 0#u8 = .ok false)
    {x : Aeneas.Std.U8} (h : f x = .ok true) : x ≠ 0#u8 := by
  rintro rfl
  rw [h0] at h
  simp at h

end Equiv.Read

/-! ## The script of a name's reader -/

open Lean in
set_option hygiene false in
/-- `*src += 1` in a round of a loop that runs over a name, and the
port's `pos + 1`: the next round. `hlt` says that the cursor is before the
text's end, `ht` that the byte belongs to the name. -/
macro "read_next " hlt:term:max ht:term:max : tactic => `(tactic| (
  obtain ⟨p1, hp1, hv1⟩ := Equiv.Read.port_next $hlt
  rw [hp1]
  simp only [Aeneas.Std.bind_ok]
  sim_norm
  refine Equiv.Sim.step hA.load ?_
  sim_norm
  refine Equiv.Sim.step (hA.add (d := 1) (by omega)) ?_
  sim_norm
  obtain ⟨M3, hr3, hA3, -⟩ := hA.move (k := p.val + 1) (by omega)
  refine Equiv.Sim.step hr3 ?_
  sim_norm
  refine Equiv.Sim.leaf (Equiv.Round.yield p1 rfl ⟨hv1 ▸ hA3, hv1 ▸ hrun.succ $ht⟩ ?_)
  try dsimp only
  omega))

open Lean in
set_option hygiene false in
/-- The loop that runs over the bytes of a name, those that the test `h`
takes and `x`, a byte of the code `n`; the port's loop is `f`. -/
macro "read_run " h:ident test:ident x:term:max f:ident : tactic => do
  let eq := mkIdent (f.getId ++ `eq_1)
  `(tactic| (
  sim_norm
  refine Equiv.Sim.loop_both (rf := fun p => $f s p)
    (fun _ M (p : Aeneas.Std.Usize) => Equiv.Read.At m M rs [] bs os b o s.val p.val ∧
      Equiv.Read.Run $test $x s.val pos.val p.val)
    (fun p => s.val.length + 1 - p.val)
    (fun _ M (p : Aeneas.Std.Usize) => Equiv.Read.At m M rs [] bs os b o s.val p.val ∧
      Equiv.Read.Run $test $x s.val pos.val p.val)
    ⟨hA, Equiv.Read.Run.nil _ _ _ _⟩ ?_ ?_
  · clear hA
    rintro _ M p ⟨hA, hrun⟩
    have hle := hA.le
    beta_reduce
    rw [$eq:ident]
    sim_port [Equiv.Loop.cstr_at_eq]
    sim_norm
    refine Equiv.Sim.step hA.load ?_
    sim_norm
    refine Equiv.Sim.step hA.char ?_
    sim_norm
    refine Equiv.Sim.call_eq ($h M _) (by sim_fuel_mono) rfl ?_
    rintro _ M2 y hy ⟨hU, rfl⟩
    replace hA := hA.same hU
    cases y with
    | true =>
      have hlt := Equiv.Read.lt_of_char (Equiv.Read.ne_of_test h0 hy)
      sim_norm
      simp only [if_true]
      read_next hlt (.inl hy)
    | false =>
      sim_norm
      refine Equiv.Sim.step hA.load ?_
      sim_norm
      refine Equiv.Sim.step hA.char ?_
      sim_norm
      rw [Equiv.Read.char_eq _ $x _ (by decide) (by decide)]
      simp only [Bool.false_eq_true, if_false]
      by_cases hx : Equiv.Loop.cat s.val p.val = $x
      · have hlt := Equiv.Read.lt_of_char (s := s.val) (e := p.val) (by rw [hx]; decide)
        rw [ite_eq_left hx]
        refine Equiv.Sim.ite (fun hc => absurd hc (by rw [decide_eq_true hx]; decide)) (fun _ => ?_)
        read_next hlt (.inr hx)
      · rw [ite_eq_right hx]
        refine Equiv.Sim.ite (fun _ => ?_) (fun hc => absurd (by rw [decide_eq_false hx]; rfl) hc)
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨p, rfl, hA, hrun⟩)))

open Lean in
set_option hygiene false in
/-- The end of a name's reader, from the byte after the name: the name
ended in the text where that byte is a space, else copied; then the node.
`node` is the relation of the node. -/
macro "read_name_end " node:term:max : tactic => `(tactic| (
  rintro _ M p - ⟨hA, hrun⟩
  have hle := hA.le
  have hap := hrun.1
  have ho : 0 ≤ o := by
    obtain ⟨_, _, _, he, -, -, h0, -⟩ := hA.text
    cases he
    exact h0
  have hR : ∀ (m : Achates.Mem) (q : Achates.Ptr) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
      Equiv.FieldIs m q 8 Achates.U32 (Achates.SInt.toU 32 (1 : Achates.I32)) →
      Equiv.CStrField m q 0 v.val →
      Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x)) m q (.String v) := fun m q v h8 h0 =>
    ⟨1, ⟨v, rfl⟩, h8, h0⟩
  sim_norm
  refine Equiv.Sim.step hA.load ?_
  sim_norm
  refine Equiv.Sim.step hA.char ?_
  sim_norm
  rw [Equiv.Read.char_eq _ 32#u8 _ (by decide) (by decide)]
  by_cases hx : Equiv.Loop.cat s.val p.val = 32#u8
  · have hlt : p.val < s.val.length :=
      Equiv.Read.lt_of_char (s := s.val) (e := p.val) (by rw [hx]; decide)
    rw [ite_eq_left hx]
    refine Equiv.Sim.ite (fun _ => ?_) (fun hc => absurd (decide_eq_true hx) hc)
    obtain ⟨S', hS1, hS2, hS3⟩ := Equiv.Read.port_nul hlt
    obtain ⟨p1, hp1, hv1⟩ := Equiv.Read.port_next hlt
    rw [hS1]
    simp only [Aeneas.Std.bind_ok]
    rw [hp1]
    simp only [Aeneas.Std.bind_ok]
    obtain ⟨v, hv, hv2⟩ := Equiv.Read.port_cut (S := S') (a := pos) (e := p) hap
      (Nat.le_trans hle (Nat.le_of_eq hS3.symm)) (fun v => Aeneas.Std.Result.ok (0#i32, _, S', p1))
    rw [hv2]
    sim_norm
    refine Equiv.Sim.step hA.load ?_
    sim_norm
    obtain ⟨M1, hr1, hA1, -⟩ := hA.nul hlt
    refine Equiv.Sim.step hr1 ?_
    sim_norm
    refine Equiv.Sim.step hA1.load ?_
    sim_norm
    refine Equiv.Sim.step (hA1.add (d := 1) (by rw [List.length_set]; omega)) ?_
    sim_norm
    obtain ⟨M2, hr2, hA2, -⟩ := hA1.move (k := p.val + 1) (by rw [List.length_set]; omega)
    refine Equiv.Sim.step hr2 ?_
    sim_norm
    have hd2 := hA2.grown.access h_slot
    obtain ⟨hr3, M3, hr4, M4, hr5, hA5, h8, h0, hd5, -⟩ := hA2.put hd2 (.inl hin) hds
      (by rw [List.length_set]; exact hdt) (Achates.SInt.toU 32 (1 : Achates.I32)) b
      (o + (pos.val : Int))
    refine Equiv.Sim.step hr3 ?_
    sim_norm
    refine Equiv.Sim.step hr4 ?_
    sim_norm
    refine Equiv.Sim.step hr5 ?_
    sim_norm
    rw [← hS2, ← hv1] at hA5
    subst hrs
    refine Equiv.Sim.leaf ⟨_, rfl, hA5.gives hd5 hS3 (by omega) ?_
      (Equiv.Read.stays_string (fun m q => hR m q v) h0 h8 (.inl ⟨pos.val, rfl, ho, ?_, ?_⟩))⟩
    · rw [hS2, List.take_set_of_le (by omega)]
    · rw [hv, List.length_take, List.length_drop]
      omega
    · rw [hv, hS2]
      exact Equiv.Read.region_cut (hS2 ▸ hA5.text) hap hlt rfl
  · rw [ite_eq_right hx]
    refine Equiv.Sim.ite (fun hc => absurd (of_decide_eq_true hc) hx) (fun _ => ?_)
    obtain ⟨v, hv, hv2⟩ := Equiv.Read.port_cut (S := s) (a := pos) (e := p) hap hle
      (fun v => Aeneas.Std.Result.ok (0#i32, _, s, p))
    rw [hv2]
    sim_norm
    refine Equiv.Sim.step hA.load ?_
    sim_norm
    obtain ⟨d, hd1, hd2⟩ := hA.diff hap hroom
    refine Equiv.Sim.step hd1 ?_
    sim_norm
    obtain ⟨M1, hr1, hA1, hsz, hreg⟩ := hA.strndup (hA.grown.parent hctx) hap
      (hrun.no_nul h0 (by decide) hle) hroom hd2
    refine Equiv.Sim.step hr1 ?_
    sim_norm
    have hd2 := hA1.grown.access h_slot
    obtain ⟨hr3, M3, hr4, M4, hr5, hA5, h8, h0', hd5, hk5⟩ := hA1.put hd2 (.inl hin) hds hdt
      (Achates.SInt.toU 32 (1 : Achates.I32)) M.blocks.size 0
    refine Equiv.Sim.step hr3 ?_
    sim_norm
    refine Equiv.Sim.step hr4 ?_
    sim_norm
    refine Equiv.Sim.step hr5 ?_
    sim_norm
    have hbd := Equiv.accessOk_lt h_slot
    have hsz' := hA.grown.1
    subst hrs
    refine Equiv.Sim.leaf ⟨_, rfl, hA5.gives hd5 rfl hap rfl
      (Equiv.Read.stays_string (fun m q => hR m q v) h0' h8 (.inr ⟨M.blocks.size, rfl,
        by first | omega | (dsimp only; omega), ?_⟩))⟩
    rw [hv]
    obtain ⟨_, _, blk, he, hb', rest⟩ := hreg
    cases he
    exact ⟨_, _, blk, rfl, (hk5 _ (by omega)).trans hb', rest⟩))

open Lean in
set_option hygiene false in
/-- `int f(void *ta_parent, struct node *dst, char **src)`: a name, read
off the text into a string node. The port's function is `f`, with one loop
for each of its two tests of the first byte. -/
macro "sim_read_name " f:ident l0:ident l1:ident &"parent" hp:ident &"slot" hd:ident
    &"cursor" hs:ident hsrc:ident &"text" ht:ident hstr:ident &"at_" hpos:ident &"small" hsm:ident
    &"apart" ha:ident hds:ident hdt:ident &"first" h1:ident &"next" h2:ident test:ident hz:term:max
    &"node" node:ident &"names" cx:ident s0:ident b0:ident o0:ident p0:ident :
    tactic => `(tactic| (
  rename' $cx => ctx, $s0 => s, $b0 => b, $o0 => o, $p0 => pos
  have hctx := $hp
  have hroom : s.val.length + 2 < Achates.Mem.allocLimit := by
    have h1 : s.length < Equiv.allocBound := $hsm
    have h2 : Equiv.allocBound + 2 < Achates.Mem.allocLimit := by decide
    simp only [Aeneas.Std.Slice.length] at h1
    omega
  obtain ⟨bs, os, rfl, h_cur⟩ := $hs
  obtain ⟨_, _, he, h_text⟩ := $ht
  cases he
  obtain ⟨bd, od, rfl, h_slot⟩ := $hd
  have hds := $hds
  have hdt := $hdt
  have hA : Equiv.Read.At m m [(.obj bs os, 8), (.obj bd od, 16), (.obj b o, s.length)] [] bs os
      b o s.val pos.val :=
    ⟨Equiv.Read.grown_refl _ _, ⟨h_cur, h_text, $ha⟩, $hsrc, $hstr, $hpos,
      .head _, .tail _ (.tail _ (.head _))⟩
  have hin : ((Achates.Ptr.obj bd od, 16) : Achates.Ptr × Nat) ∈
      [(.obj bs os, 8), (.obj bd od, 16), ((.obj b o : Achates.Ptr), s.length)] :=
    .tail _ (.head _)
  generalize hrs : [((.obj bs os : Achates.Ptr), 8), (.obj bd od, 16),
    ((.obj b o : Achates.Ptr), s.length)] = rs at hA hin
  have h0 : $test 0#u8 = .ok false := $hz
  refine Equiv.Sim.equal ?_
  sim_unfold
  rw [$f:ident]
  sim_port [Equiv.Loop.cstr_at_eq]
  sim_norm
  refine Equiv.Sim.step hA.load ?_
  sim_norm
  refine Equiv.Sim.step hA.load ?_
  sim_norm
  refine Equiv.Sim.step hA.char ?_
  sim_norm
  refine Equiv.Sim.call_eq ($h1 m _) (by sim_fuel_mono) rfl ?_
  rintro _ M y - ⟨hU, rfl⟩
  replace hA := hA.same hU
  cases y with
  | true =>
    sim_norm
    simp only [if_true]
    read_run $h2 $test 95#u8 $l0
    read_name_end $node
  | false =>
    sim_norm
    refine Equiv.Sim.step hA.load ?_
    sim_norm
    refine Equiv.Sim.step hA.char ?_
    sim_norm
    rw [Equiv.Read.char_ne _ 95#u8 _ (by decide) (by decide)]
    simp only [Bool.false_eq_true, if_false]
    refine Equiv.Sim.ite_same Iff.rfl (fun _ _ => ?_) (fun _ _ => ?_)
    · subst hrs
      exact Equiv.Sim.leaf ⟨_, rfl, hA.gives_none rfl (Nat.le_refl _) rfl⟩
    read_run $h2 $test 95#u8 $l1
    read_name_end $node))
