import Equiv.BstrRef
import Equiv.Contracts
import Equiv.Tables

/-!
# A C string built in a local, passed to `strtoll`

`bstrtoll` copies at most 50 bytes of a view into a local `char buf[51]`
with `memcpy`, ends them with a NUL, calls libc's `strtoll` on the local
with a local `char *endptr`, and cuts the view at `endptr - buf`. The
port calls its model of `strtoll` on the same prefix and cuts at the count
it returns. These steps take the memory's normal form through that:

* `memcpy_under`: the copy into the local, from the region of a view a
  callee returned in the block of its argument (`u_memcpy_region`);
* `cstr_arg`: the local, with its NUL, as the C string of the port's
  prefix (`isCStr_local`, `cstr_bytes`);
* `contract_arg`: the 8 bytes of `endptr`, writable;
* `strtoll_facts`: after the call, for a base `strtoll` takes, the normal
  form with the bytes of `endptr` replaced and the pointer they hold; for
  any other base, the memory as before, where loading `endptr` reads
  uninitialised bytes (`get_undef8`), undefined in C;
* `diff_local`: `endptr - buf`, undefined where it does not fit
  `ptrdiff_t`, otherwise the count, whose `(int)` is the port's `as i32`
  of it (`i32_toS_count`);
* `slot_isbstr`, `slot_bstr`: the view `bstr_cut` returned of the view
  `bstr_lstrip` returned, in the block of the first callee's argument
  (`sameBlock_trans`);
* two leaves: a view whose start does not decode, which `IsBstr` rules
  out, and C undefined.
-/

namespace Equiv.LocalCStr
open Achates

/-- Bytes that may be written may be read. -/
theorem accessOk_read {m : Mem} {b : Nat} {off : Int} {n al : Nat}
    (h : AccessOk m b off n al true) : AccessOk m b off n al false := by
  unfold AccessOk at h ⊢
  split at h
  · obtain ⟨h1, h2, h3, -, h5⟩ := h
    exact ⟨h1, h2, h3, by simp, h5⟩
  · exact h.elim

/-- The bytes an access may make are all there. -/
theorem size_extract_of_access {m : Mem} {b : Nat} {off : Int} {n al : Nat} {w : Bool}
    (h : AccessOk m b off n al w) :
    ((blockOf m b).data.extract off.toNat (off.toNat + n)).size = n := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    obtain ⟨-, h0, hn, -, -⟩ := h
    rw [blockOf_eq hb, Array.size_extract]
    omega
  · exact h.elim

/-- A run whose value is dropped, by the run it makes. -/
theorem run_discard_ok {α : Type} {x : M α} {m m' : Mem} {a : α} (h : x.run m = .ok (a, m')) :
    (discard x).run m = .ok ((), m') := by
  show (StateT.map (Function.const α ()) x).run m = _
  simp only [StateT.run, StateT.map] at h ⊢
  rw [h]
  rfl

/-- `memcpy` of `n` bytes from a block of `m₀` into another, in a memory
`m'` that keeps `m₀`'s blocks: it stores the source's bytes as `m₀` holds
them, and the memory after keeps `m₀`'s blocks with that store made. -/
theorem u_memcpy {m₀ m' : Mem} {b b' : Nat} {off off' : Int} {n : U64}
    (h : Unchanged m₀ m') (hne : b ≠ b')
    (hd : AccessOk m₀ b off n.toNat 1 true) (hs : AccessOk m₀ b' off' n.toNat 1 false) :
    ∃ m2, (Libc.memcpy (.obj b off) (.obj b' off') n).run m' = .ok (.obj b off, m2) ∧
      Unchanged { m₀ with blocks := m₀.blocks.modify b fun blk => { blk with data := write blk.data off.toNat ((blockOf m₀ b').data.extract off'.toNat (off'.toNat + n.toNat)) } } m2 := by
  have hdr := s_loadBytes (Loop.unchanged_access h (accessOk_read hd))
  have hsr := s_loadBytes (Loop.unchanged_access h hs)
  rw [Loop.unchanged_blockOf h hs] at hsr
  have hsz := size_extract_of_access hs
  have hd' := Loop.unchanged_access h hd
  rw [← hsz] at hd'
  have hst := s_storeBytes (al := 1) hd'
  refine ⟨_, ?_, unchanged_modify h (accessOk_lt hd) _⟩
  unfold Libc.memcpy Libc.checkRange
  simp only [StateT.run_bind] at hdr hsr hst ⊢
  simp only [beq_iff_eq, reduceCtorEq, ite_false]
  rw [run_discard_ok hdr]
  simp only [Equiv.except_bind_ok, hsr, hne, false_and, ite_false, StateT.run_bind, hst, StateT.run_pure]
  rfl

/-- The block of a region is one of the memory's. -/
theorem region_lt {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) : b < m.blocks.size := by
  obtain ⟨b', o', blk, he, hb, -⟩ := h
  cases he
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- The first `n` bytes of a region may be read. -/
theorem access_of_region {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8} {n : Nat}
    (h : Region m (.obj b o) bs) (hn : n ≤ bs.length) : AccessOk m b o n 1 false := by
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, -⟩ := h
  cases he
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, by omega, by simp, Or.inl (Nat.le_refl _)⟩

/-- The first `n` bytes of a region, as `memcpy` reads them. -/
theorem extract_region {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8} {n : Nat}
    (h : Region m (.obj b o) bs) (hn : n ≤ bs.length) :
    (blockOf m b).data.extract o.toNat (o.toNat + n) = ((bs.take n).map byte).toArray := by
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  rw [blockOf_eq hb]
  apply Array.ext
  · simp only [Array.size_extract, List.size_toArray, List.length_map, List.length_take]
    omega
  · intro i h1 h2
    simp only [Array.getElem_extract, List.getElem_toArray, List.getElem_map, List.getElem_take]
    have hi : i < bs.length := by
      simp only [List.size_toArray, List.length_map, List.length_take] at h2
      omega
    have := hd i hi
    rw [Array.getElem?_eq_getElem (by simp only [Array.size_extract] at h1; omega)] at this
    exact Option.some.inj this

/-- `memcpy` of the first `n` bytes of a region of `m₀` into another
block, in a memory that keeps `m₀`'s blocks: the memory after keeps
`m₀`'s blocks with those bytes stored. -/
theorem u_memcpy_region {m₀ m' : Mem} {b b' : Nat} {off off' : Int} {n : U64}
    {bs : List Aeneas.Std.U8} (h : Unchanged m₀ m') (hne : b ≠ b')
    (hd : AccessOk m₀ b off n.toNat 1 true) (hr : Region m₀ (.obj b' off') bs)
    (hn : n.toNat ≤ bs.length) :
    ∃ m2, (Libc.memcpy (.obj b off) (.obj b' off') n).run m' = .ok (.obj b off, m2) ∧
      Unchanged { m₀ with blocks := m₀.blocks.modify b fun blk =>
        { blk with data := write blk.data off.toNat ((bs.take n.toNat).map byte).toArray } } m2 := by
  obtain ⟨m2, h1, h2⟩ := u_memcpy h hne hd (access_of_region hr hn)
  rw [extract_region hr hn] at h2
  exact ⟨m2, h1, h2⟩

/-- Where a view a callee returned starts: in the block of the argument
its theorem names (`SameBlock`), at the region of its bytes. -/
theorem view_start {m1 : Mem} {r a : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8} {v : Ptr}
    {B : Nat} {O : Int} (hb : IsBstr m1 r y) (hs : SameBlock [a] r)
    (ha : Agg.get Ptr a 0 = .ok (.obj B O)) (hv : Agg.get Ptr r 0 = .ok v) :
    ∃ o', v = .obj B o' ∧ Region m1 (.obj B o') y.val := by
  obtain ⟨a', ha', b, o, o', hga, hgr⟩ := hs
  simp only [List.mem_singleton] at ha'
  subst ha'
  rw [ha] at hga
  injection hga with hga
  injection hga with hb1 ho1
  subst hb1
  rw [hgr] at hv
  injection hv with hv
  subst hv
  obtain ⟨-, p, hp, -, hr⟩ := hb
  rw [hgr] at hp
  injection hp with hp
  subst hp
  exact ⟨o', rfl, hr⟩

/-- A region of a memory `Unchanged` from `m₀` is one of `m₀`: its block
is live, and the blocks `m₀` does not have are dead. -/
theorem region_back {m₀ m1 : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hU : Unchanged m₀ m1) (hr : Region m1 (.obj b o) bs) : Region m₀ (.obj b o) bs := by
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, hd⟩ := hr
  cases he
  have hlt1 : b < m1.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  by_cases hlt : b < m₀.blocks.size
  · have := hU.2.1 b hlt
    rw [hb] at this
    have hblk := Option.some.inj this
    subst hblk
    exact ⟨b, o, _, rfl, Array.getElem?_eq_getElem hlt, hl, h0, hsz, hd⟩
  · have hdead := hU.2.2 b hlt1 (by omega)
    rw [Array.getElem?_eq_getElem hlt1] at hb
    have hblk := Option.some.inj hb
    rw [hblk] at hdead
    rw [hdead] at hl
    cases hl

/-- A block with its bytes replaced, as the normal form writes it. -/
theorem block_eta (x y : Block) (d : Array MByte) (h : { x with data := d } = y) :
    x = { y with data := x.data } := by
  subst h
  cases x
  rfl

/-- After a call that may write `k` bytes at `(e, o)`, in a memory
`Unchanged` from the normal form `N`: the memory is `Unchanged` from `N`
with the bytes of block `e` some array `d` of the same size. -/
theorem unchanged_in_local {N w w' : Mem} {e : Nat} {o : Int} {k : Nat}
    (hU : Unchanged N w) (hin : UnchangedIn w w' [(.obj e o, k)]) (he : e < N.blocks.size) :
    ∃ d : Array MByte, d.size = N.blocks[e].data.size ∧
      Unchanged { N with blocks := N.blocks.modify e fun blk => { blk with data := d } } w' := by
  obtain ⟨h1, h2, h3⟩ := hU
  obtain ⟨i1, i2, i3⟩ := hin
  have hget : ∀ i (hi : i < N.blocks.size), ∃ hw : i < w.blocks.size, w.blocks[i] = N.blocks[i] := by
    intro i hi
    have := h2 i hi
    have hw : i < w.blocks.size := by omega
    rw [Array.getElem?_eq_getElem hw] at this
    exact ⟨hw, Option.some.inj this⟩
  obtain ⟨hew, hwe⟩ := hget e he
  obtain ⟨blk', hb', hmeta, hsz, -⟩ := i2 e hew
  refine ⟨blk'.data, by rw [hsz, hwe], ?_, ?_, ?_⟩
  · simp only [Array.size_modify]; omega
  · intro i hi
    simp only [Array.size_modify] at hi
    obtain ⟨hiw, hwi⟩ := hget i hi
    obtain ⟨bi, hbi, hmi, hszi, hji⟩ := i2 i hiw
    rw [hbi, Array.getElem_modify]
    congr 1
    by_cases hie : e = i
    · subst hie
      rw [hb'] at hbi
      cases Option.some.inj hbi
      rw [ite_eq_left rfl]
      exact (block_eta _ _ _ hmi).trans (by rw [hwe])
    · rw [ite_eq_right hie]
      have hdata : bi.data = w.blocks[i].data := by
        apply Array.ext_getElem?
        intro j
        apply hji j
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact Or.inl (Ne.symm hie)
      exact (block_eta _ _ _ hmi).trans (by rw [hdata, ← hwi])
  · intro i hi hk
    simp only [Array.size_modify] at hk
    by_cases hiw : i < w.blocks.size
    · obtain ⟨bi, hbi, hmi, -, -⟩ := i2 i hiw
      have hd := h3 i hiw hk
      rw [Array.getElem?_eq_getElem hi] at hbi
      rw [Option.some.inj hbi]
      exact (congrArg Block.live hmi).trans hd
    · exact i3 i hi (by omega)

/-- The value C reads where a callee's contract says it left it. -/
theorem load_of_field {m : Mem} {b : Nat} {α : Type} [CVal α] {x : α}
    (h : FieldIs m (.obj b 0) 0 α x) : (Mem.load α (.obj b 0)).run m = .ok (x, m) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨rfl, -⟩ := add_zero_run hq
  exact hl

/-- `p - q` for two pointers into one live block of the normal form:
their offsets' difference, undefined where it does not fit `ptrdiff_t`. -/
theorem u_diff_local {N w : Mem} {b : Nat} {o o' : Int} {blk : Block} (hU : Unchanged N w)
    (hb : N.blocks[b]? = some blk) (hl : blk.live = true) :
    (Ptr.diff (.obj b o') (.obj b o) 1).run w =
      if o' - o < -9223372036854775808 ∨ o' - o ≥ 9223372036854775808 then
        .error (.ub "pointer difference not representable in ptrdiff_t")
      else .ok (SInt.ofInt 64 (o' - o), w) := by
  have hw := Loop.unchanged_get hU hb
  unfold Ptr.diff
  simp only [StateT.run_bind]
  rw [run_live (off := o') hw hl]
  simp only [Equiv.except_bind_ok]
  rw [run_live (off := o) hw hl]
  simp only [Equiv.except_bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Int.natCast_one, Int.emod_one, Nat.one_ne_zero, false_or, Int.ediv_one]
  by_cases h : o' - o < -9223372036854775808 ∨ o' - o ≥ 9223372036854775808
  · simp only [h, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]
    rfl

/-- C's `(int)` of a pointer difference, a `ptrdiff_t` that holds the
port's count `x`: the port's `x as i32`. -/
theorem i32_toS_count (x : Aeneas.Std.Usize) :
    Equiv.i32 (SInt.toS 32 (SInt.ofInt 64 (x.val : Int))) = Aeneas.Std.UScalar.hcast .I32 x := by
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rw [Aeneas.Std.UScalar.hcast_val_eq]
  show (BitVec.ofInt 32 (BitVec.ofInt 64 (x.val : Int)).toInt).toInt = _
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, Int.bmod_bmod_of_dvd (by decide)]
  rfl

/-- `(size_t)(int)x` of a `size_t` below `2 ^ 31`. -/
theorem toU64_toS32 (x : UInt 64) (h : x.toNat < 2 ^ 31) :
    (SInt.toU 64 (UInt.toS 32 x)).toNat = x.toNat := by
  show (BitVec.ofInt 64 (BitVec.setWidth 32 x.bv).toInt).toNat = x.bv.toNat
  have hx : x.toNat = x.bv.toNat := rfl
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  rw [Int.bmod_def]
  split <;> omega

/-- `(int)x` of a `size_t` below `2 ^ 31`, as an integer. -/
theorem toS32_toInt (x : UInt 64) (h : x.toNat < 2 ^ 31) :
    (UInt.toS 32 x).toInt = (x.toNat : Int) := by
  show (BitVec.setWidth 32 x.bv).toInt = (x.bv.toNat : Int)
  have hx : x.toNat = x.bv.toNat := rfl
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, Int.bmod_def]
  split <;> omega

/-- A small literal `int` passed as `size_t`. -/
theorem toU64_lit (n : Nat) (h : n < 2 ^ 31) :
    (SInt.toU 64 (no_index (OfNat.ofNat n : SInt 32))).toNat = n := by
  show (BitVec.ofInt 64 (BitVec.ofInt 32 (n : Int)).toInt).toNat = n
  rw [BitVec.toInt_ofInt]
  simp only [BitVec.toNat_ofInt]
  rw [Int.bmod_def]
  split <;> omega

/-- A `size_t` from a natural number, as one. -/
theorem toNat_ofNat64 (k : Nat) : (UInt.ofNat 64 k).toNat = k % 2 ^ 64 := by
  show (BitVec.ofNat 64 k).toNat = _
  simp

/-- A local the caller wrote as a C string, for a callee that reads one:
the block's first bytes are the string's, then a NUL. -/
theorem isCStr_local {N w : Mem} {b : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hU : Unchanged N w) (hb : b < N.blocks.size) (hl : (blockOf N b).live = true)
    (hsz : s.val.length + 1 ≤ (blockOf N b).data.size)
    (hd : ∀ i (hi : i < s.val.length + 1),
      (blockOf N b).data[i]? = some (byte ((s.val ++ [⟨0⟩])[i]'(by simp; omega)))) :
    IsCStr w (.obj b 0) s := by
  have hget : N.blocks[b]? = some (blockOf N b) := by
    unfold blockOf
    rw [Array.getElem?_eq_getElem hb]
    rfl
  refine ⟨b, 0, blockOf N b, rfl, Loop.unchanged_get hU hget, hl, le_refl _, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    simpa using hd i hi

/-- The bytes of a local that a copy of `xs` and then a NUL wrote. -/
theorem cstr_bytes {R Z : Array MByte} {xs ys : List Aeneas.Std.U8} {k : Nat}
    (hxs : ys = xs) (hk : k = xs.length) (hR : xs.length + 1 ≤ R.size)
    (hz : Z = #[byte ⟨0⟩]) (i : Nat) (hi : i < ys.length + 1) :
    (write (write R 0 (xs.map byte).toArray) k Z)[i]? =
      some (byte ((ys ++ [⟨0⟩])[i]'(by simp; omega))) := by
  subst hxs hk hz
  rw [Loop.write_get, Loop.write_get]
  simp only [List.size_toArray, List.length_map, Loop.size_write, List.size_toArray]
  by_cases h : i < ys.length
  · rw [ite_eq_right (by simp; omega), ite_eq_left (by omega)]
    simp [h, List.getElem_append_left h]
  · have hi' : i = ys.length := by omega
    subst hi'
    rw [ite_eq_left (by simp; omega)]
    simp

/-- A pointer's 8 bytes that no store wrote. -/
theorem decode_undef8 :
    CVal.decode (α := Ptr) (Array.replicate 8 MByte.undef) =
      .error (.ub "read of uninitialised memory") := by
  rfl

/-- `u_diff_local` for a block of the normal form, by its index. -/
theorem u_diff_block {N w : Mem} {b : Nat} {o o' : Int} (hU : Unchanged N w)
    (hb : b < N.blocks.size) (hl : (blockOf N b).live = true) :
    (Ptr.diff (.obj b o') (.obj b o) 1).run w =
      if o' - o < -9223372036854775808 ∨ o' - o ≥ 9223372036854775808 then
        .error (.ub "pointer difference not representable in ptrdiff_t")
      else .ok (SInt.ofInt 64 (o' - o), w) := by
  have hb' : N.blocks[b]? = some (blockOf N b) := by
    simp only [blockOf, Array.getElem?_eq_getElem hb, Option.getD_some]
  exact u_diff_local hU hb' hl

/-- A block of the caller's is below the size of the memory with up to
seven locals pushed. -/
theorem lt_pushed {b n : Nat} (h : b < n) :
    b < n + 1 ∧ b < n + 1 + 1 ∧ b < n + 1 + 1 + 1 ∧ b < n + 1 + 1 + 1 + 1 ∧
      b < n + 1 + 1 + 1 + 1 + 1 ∧ b < n + 1 + 1 + 1 + 1 + 1 + 1 ∧
      b < n + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
  omega

/-- A view of a view: in the block of the first one's argument. -/
theorem sameBlock_trans {args : List Agg} {x r : Agg} (h1 : SameBlock [x] r)
    (h2 : SameBlock args x) : SameBlock args r := by
  obtain ⟨a, ha, b, o, o', h1a, h1r⟩ := h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  obtain ⟨c, hc, b2, o2, o2', h2c, h2x⟩ := h2
  rw [h2x] at h1a
  injection h1a with h
  injection h with hb ho
  subst hb
  exact ⟨c, hc, b2, o2, o', h2c, h1r⟩

/-- `OtherView` of the one argument of `SameBlock`. -/
theorem otherView_one {p : Ptr} {x : Agg} (h : OtherView p x) : ∀ a ∈ [x], OtherView p a := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  exact h

/-- A pointer member no store wrote: C reads uninitialised bytes. -/
theorem get_undef8 :
    Agg.get Ptr ⟨Array.replicate 8 MByte.undef⟩ 0 = .error (.ub "read of uninitialised memory") := by
  rfl

/-- The start of a `bstr` decodes. -/
theorem isBstr_get_error {m : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {e : Err}
    (he : Agg.get Ptr v 0 = .error e) (h : IsBstr m v s) : False := by
  obtain ⟨_, p, hp, _⟩ := h
  rw [hp] at he
  cases he

end Equiv.LocalCStr


open Lean Elab Tactic Meta in
/-- The facts `b < size` of the regions of the caller's memory. -/
elab "region_lt_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 0).isFVar do continue
    unless (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 do continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| have := Equiv.LocalCStr.region_lt $h))

/-- The counts C computes as `int` from a `size_t` below `2 ^ 31`, and
passes back as `size_t` or adds to a pointer: the same count. -/
macro "count_simp" : tactic => `(tactic|
    try simp (disch := first | decide | ((try simp (disch := first | decide | omega) only
        [Equiv.LocalCStr.toU64_lit, Equiv.LocalCStr.toNat_ofNat64, Aeneas.Std.Slice.length])
        <;> omega)) only [Equiv.LocalCStr.toU64_toS32, Equiv.LocalCStr.toS32_toInt,
      Equiv.LocalCStr.toU64_lit, Equiv.LocalCStr.toNat_ofNat64, Aeneas.Std.Slice.length] at *)


open Lean Elab Tactic Meta in
/-- For each block of the caller's (`b < m.blocks.size`), the facts that
it is below the size with up to seven locals pushed, once: a store into
it then moves below the pushes (`modify_push_lt`). -/
elab "pushed_lt_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, _, b, n) := ty.app4? ``LT.lt | continue
    unless b.isFVar && n.isAppOfArity ``Array.size 2 && (n.getArg! 1).isAppOfArity ``Achates.Mem.blocks 1 do
      continue
    let facts ← inferType (← mkAppM ``Equiv.LocalCStr.lt_pushed #[d.toExpr])
    let some (first, _) := facts.and? | continue
    let mut known := false
    for d' in ← getLCtx do
      if (← instantiateMVars d'.type).consumeMData == first then known := true
    if known then continue
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| obtain ⟨_, _, _, _, _, _, _⟩ := Equiv.LocalCStr.lt_pushed $h))

open Lean Elab Tactic Meta in
elab "memcpy_under" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some st := goal.find? fun e =>
      e.isAppOfArity ``StateT.run 5 && (e.getArg! 3).isAppOfArity ``Achates.Libc.memcpy 3 &&
      (e.getArg! 4).isFVar && ((e.getArg! 3).getArg! 0).isAppOfArity ``Achates.Ptr.obj 2
    | throwError "memcpy_under: no memcpy into a block in a memory a callee left"
  let call := st.getArg! 3
  let mem := st.getArg! 4
  let src := call.getArg! 1
  let mut hyps : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    hyps := hyps.push (d.toExpr, (← instantiateMVars d.type).consumeMData)
  let some (hU, _) := hyps.find? fun (_, ty) =>
      ty.isAppOfArity ``Equiv.Unchanged 2 && !(ty.getArg! 0).isFVar && ty.getArg! 1 == mem
    | throwError "memcpy_under: the memory is not known as `Unchanged`"
  let some (hv, hvty) := hyps.find? fun (_, ty) =>
      match ty.eq? with
      | some (_, lhs, rhs) => lhs.isAppOfArity ``Achates.Agg.get 4 &&
          rhs.isAppOfArity ``Except.ok 3 && rhs.appArg! == src
      | none => false
    | throwError "memcpy_under: the source is not the start of a view"
  let some (_, lhs, _) := hvty.eq? | throwError "memcpy_under: no view"
  let r := lhs.getArg! 2
  let some (_, bty) := hyps.find? fun (_, ty) => ty.isAppOfArity ``Equiv.IsBstr 3 && ty.getArg! 1 == r
    | throwError "memcpy_under: the view is not known as `IsBstr`"
  let some (hs, _) := hyps.find? fun (_, ty) => ty.isAppOfArity ``Equiv.SameBlock 2 && ty.getArg! 1 == r
    | throwError "memcpy_under: the view's block is not known"
  let dst := call.getArg! 0
  let bS ← Term.exprToSyntax (dst.getArg! 0)
  let offS ← Term.exprToSyntax (dst.getArg! 1)
  let nS ← Term.exprToSyntax (call.getArg! 2)
  let memS ← Term.exprToSyntax mem
  let rS ← Term.exprToSyntax r
  let yS ← Term.exprToSyntax (bty.getArg! 2)
  let hUS ← Term.exprToSyntax hU
  let hvS ← Term.exprToSyntax hv
  let hsS ← Term.exprToSyntax hs
  Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
    have hview : Equiv.IsBstr $memS $rS $yS := by slot_isbstr
    obtain ⟨_, hveq, hreg⟩ := Equiv.LocalCStr.view_start hview $hsS (by with_reducible assumption) $hvS
    subst hveq
    replace hreg := Equiv.LocalCStr.region_back $hUS hreg
    region_lt_facts
    pushed_lt_facts
    obtain ⟨_, hrun, hU⟩ := Equiv.LocalCStr.u_memcpy_region (b := $bS) (off := $offS) (n := $nS)
      $hUS (by omega) (by count_simp; simp only [equiv_mem, equiv_loop, *] <;> omega) hreg
      (by count_simp; omega)
    rw [hrun]
    clear hrun hview
    simp only [equiv_mem, equiv_loop, Array.size_push, *] at hU
    count_simp)))

macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (goal_has Achates.Libc.memcpy; memcpy_under))

/-- A block of the normal form, as the pushes and stores leave it. -/
macro "local_block_simp" : tactic => `(tactic|
    simp (disch := omega) only [Equiv.blockOf, Array.getElem?_push, Array.size_push,
      Equiv.ite_of_not, ↓reduceIte, Option.getD_some])

/-- A C string a function built in one of its locals: a copy of a view's
bytes and a NUL after them (`isCStr_local`, `cstr_bytes`). -/
macro_rules
  | `(tactic| cstr_arg) => `(tactic| (
      target_is Equiv.IsCStr
      refine Equiv.LocalCStr.isCStr_local (by unchanged_from_start) ?lb ?ll ?lsz ?ld
      case lb => simp only [Array.size_push]; omega
      case ll => local_block_simp
      case lsz =>
        local_block_simp
        simp only [Equiv.Loop.size_write, Array.size_replicate, Aeneas.Std.Slice.from_val,
          List.length_take, Aeneas.Std.core.cmp.impls.OrdUsize.min]
        contract_nat
      case ld =>
        local_block_simp
        refine Equiv.LocalCStr.cstr_bytes ?cxs ?ck ?cR ?cz
        case cz => rfl
        case cxs =>
          simp only [Aeneas.Std.Slice.from_val, Aeneas.Std.core.cmp.impls.OrdUsize.min]
          congr 1
          contract_nat
        case ck => simp only [List.length_take]; contract_nat
        case cR => simp only [List.length_take, Array.size_replicate]; contract_nat))

/-- Bytes of a local a contract may write: its block, as the normal form
has it, writable and aligned. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (
      refine ⟨_, _, rfl, Equiv.Loop.unchanged_access (by unchanged_from_start) ?_⟩
      simp (config := { decide := true }) (disch := omega) only [Equiv.AccessOk,
        Array.getElem?_push, Array.size_push, ↓reduceIte, Equiv.ite_of_not, Array.size_replicate,
        true_and, and_true, true_or]))

open Lean Elab Tactic Meta in
/-- What the contract of `strtoll` says after its call into a local
`endptr` (`hres` and the `UnchangedIn` of the call): for a base it takes,
the memory as the normal form before the call with the local's bytes
replaced, and the pointer it holds (`hload`); for any other base, the
memory as before. -/
elab "strtoll_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``And 2 do continue
    let rest := ty.getArg! 1
    unless rest.isAppOfArity ``And 2 do continue
    let imp := rest.getArg! 0
    unless imp.isForall && imp.bindingDomain!.isAppOf ``Equiv.Contract.BaseOk do continue
    let bad := rest.getArg! 1
    unless bad.isForall do continue
    let un := bad.bindingBody!
    unless un.isAppOfArity ``Equiv.Unchanged 2 do continue
    let w := un.getArg! 0
    let m' := un.getArg! 1
    let mut hin? : Option Expr := none
    let mut hU0? : Option Expr := none
    for d' in ← getLCtx do
      if d'.isImplementationDetail then continue
      let t := (← instantiateMVars d'.type).consumeMData
      if t.isAppOfArity ``Equiv.UnchangedIn 3 && t.getArg! 0 == w && t.getArg! 1 == m' then
        hin? := some d'.toExpr
      if t.isAppOfArity ``Equiv.Unchanged 2 && t.getArg! 1 == w && !(t.getArg! 0).isFVar then
        hU0? := some d'.toExpr
    let (some hin, some hU0) := (hin?, hU0?) | continue
    let h ← Term.exprToSyntax d.toExpr
    let hinS ← Term.exprToSyntax hin
    let hU0S ← Term.exprToSyntax hU0
    let baseS ← Term.exprToSyntax imp.bindingDomain!
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      obtain ⟨hval, hfound, hbad⟩ := $h
      refine (em $baseS).elim (fun hbase => ?_) (fun hbase => ?_)
      on_goal 1 =>
        have hfield := hfound hbase
        clear hfound hbad
        obtain ⟨_, hdsz, hU⟩ := Equiv.LocalCStr.unchanged_in_local $hU0S $hinS
          (by simp only [Array.size_push]; omega)
        have hload := Equiv.LocalCStr.load_of_field hfield
        clear hfield $hinS
        simp only [Equiv.Contract.found_some] at hload
        simp only [equiv_mem, equiv_loop, Array.size_push] at hU
      on_goal 2 =>
        have hU := Equiv.unchanged_trans $hU0S (hbad hbase)
        clear hfound hbad $hinS)))
    return
  throwError "strtoll_facts: no result of strtoll to take apart"

macro_rules | `(tactic| call_facts) => `(tactic| strtoll_facts)

attribute [equiv_loop] Equiv.LocalCStr.decode_undef8 Equiv.LocalCStr.get_undef8

open Lean Elab Tactic Meta in
/-- The distance of two pointers into one local of the normal form: the
`ub` case where it does not fit `ptrdiff_t` and the value otherwise, as a
count the port's `hcast` to `i32` takes. -/
elab "diff_local" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let some e := g.find? fun e => e.isAppOfArity ``StateT.run 5 && (e.getArg! 3).isAppOf ``Achates.Ptr.diff
    | throwError "diff_local: no pointer difference"
  let w := e.getArg! 4
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``Equiv.Unchanged 2 && ty.getArg! 1 == w do continue
    if (ty.getArg! 0).isFVar then continue
    let h ← Term.exprToSyntax d.toExpr
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      rw [Equiv.LocalCStr.u_diff_block $h (by simp only [Array.size_push]; omega) (by local_block_simp)]
      split
      on_goal 1 => (simp only [Equiv.except_bind_error]; exact Equiv.agree_ub _ _ _)
      simp only [Equiv.except_bind_ok, Int.zero_add, Int.sub_zero, ← Equiv.LocalCStr.i32_toS_count])))
    return
  throwError "diff_local: no normal form of the memory"

macro_rules | `(tactic| sym_step_loop) => `(tactic| (goal_has Achates.Ptr.diff; diff_local))

macro_rules | `(tactic| slot_leaf) => `(tactic|
  (exfalso; exact Equiv.LocalCStr.isBstr_get_error (by assumption) (by assumption)))

macro_rules | `(tactic| slot_leaf) => `(tactic|
  ((try simp only [Equiv.except_bind_error]); exact Equiv.agree_ub _ _ _))

/-- A `bstr` a callee returned of a view another callee returned: the
block of the first callee's argument (`sameBlock_trans`). -/
macro_rules | `(tactic| slot_isbstr) => `(tactic| (
    refine' Equiv.IsBstr.move_at (m := $(Lean.mkIdent `m))
      (Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption)) ?hr ?hargs
    case hr => assumption
    case hargs =>
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact ⟨_, _, _, by with_reducible assumption, by assumption, fun _ => by block_frame,
        fun _ => by block_frame⟩))

/-- `slot_bstr` for such a `bstr`: apart from the 16 bytes through the
block of the first callee's argument. -/
macro_rules | `(tactic| slot_bstr) => `(tactic| (
    refine Equiv.BstrIn.store ?ha ?hv ?hov
    case ha =>
      first
        | exact Equiv.BstrIn.access (by assumption)
        | exact Equiv.BstrSlot.access (by assumption)
    case hv => slot_isbstr
    case hov =>
      exact Equiv.OtherView.same (Equiv.LocalCStr.otherView_one (by assumption))
        (Equiv.LocalCStr.sameBlock_trans (by assumption) (by assumption))))
