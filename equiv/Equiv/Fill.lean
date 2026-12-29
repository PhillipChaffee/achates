import Equiv.AllocLoop
import Equiv.Views
import Equiv.RingSteps
import Equiv.Outs
import Equiv.Parents
/-!
A loop that fills a talloc array the C side allocated before it
(`bstr_decode_hex`: `talloc_array(talloc_ctx, char, hex.len / 2)`, then a
byte stored at `arr[len++]` in each pass), against the port's loop that
pushes onto a `Vec`. Only the theorems of that shape import this module
(`src/equiv/sides/modules.rs`), so the steps it adds change no other
theorem.

* `fillMem m a v cap par`: the caller's memory `m` with the C side's
  three blocks pushed: its copy of the `bstr` argument (holding `a`), the
  local of the `bstr` it builds after the loop, and the array of `cap`
  bytes under `par` that holds the port's bytes `v`, then undefined bytes.
  The loop's invariant says the memory is `Unchanged` from it.
* `fill_store_hex'`, `fill_store_arr'`: the stores of a pass, into the
  copy of the argument and into the array, keep that form.
* `fill_free`: on a byte that is not a hex digit the C side frees the
  array, and that frees it alone (`fillFreed`), where every block of the
  caller's memory has its parent, if any, in that memory (`ParentsIn`, a
  hypothesis of the theorem, in `Equiv/Parents.lean`).
* `fill_splice`, `fill_byte`, `fill_sadd`, `fill_push`: what a pass needs
  of `bstr_splice`'s theorem, of the byte C computes, of the count and of
  the port's push.
-/
namespace Equiv
open Achates

theorem run_ta_calc_array_size_one (n : U64) (m : Mem) :
    (Talloc.ta_calc_array_size 1 n).run m = .ok (n, m) := by
  unfold Talloc.ta_calc_array_size
  have h1 : (1 : U64).toNat = 1 := rfl
  have hn : n.toNat < 2 ^ 64 := n.bv.isLt
  simp only [h1, Nat.one_ne_zero, ite_false, Nat.div_one]
  rw [if_neg (by omega)]
  have : (1 : U64) * n = n := by
    show (⟨(1 : U64).bv * n.bv⟩ : U64) = n
    have : (1 : U64).bv = 1#64 := rfl
    rw [this, BitVec.one_mul]
  simp only [this]
  rfl

theorem udiv_ofNat (n : Nat) (d : U64) (hn : n < 2 ^ 64) (hd : d.toNat ≠ 0) :
    UInt.div (UInt.ofNat 64 n) d = .ok (UInt.ofNat 64 (n / d.toNat)) := by
  unfold UInt.div; rw [if_neg hd, uofNat_toNat_lt hn]; rfl

theorem toU64_two : (SInt.toU 64 (2 : I32)).toNat = 2 := by decide

@[simp] theorem fill_obj_bne_null (b : Nat) (o : Int) : (Ptr.obj b o != Ptr.null) = true := rfl

/-- The bytes of the array a decoding loop fills: the port's bytes so
far, then undefined bytes up to the array's length `cap`. -/
def fillBytes (v : List Aeneas.Std.U8) (cap : Nat) : Array MByte :=
  (v.map byte).toArray ++ Array.replicate (cap - v.length) .undef

/-- The memory of a decoding loop: the caller's `m`, the C side's copy of
its `bstr` argument holding `a`, a second local of 16 undefined bytes, and
the array the loop fills, a talloc allocation of `cap` bytes under `par`
holding `v`. -/
def fillMem (m : Mem) (a : Agg) (v : List Aeneas.Std.U8) (cap : Nat) (par : Option Nat) : Mem :=
  { m with blocks := (((m.blocks.push { data := a.bytes, align := 8, kind := .stack }).push
      { data := Array.replicate 16 .undef, align := 8, kind := .stack }).push
      { data := fillBytes v cap, align := 16, kind := .talloc, parent := par }) }

/-- `fillMem` after the C side freed the array. -/
def fillFreed (m : Mem) (a : Agg) (v : List Aeneas.Std.U8) (cap : Nat) (par : Option Nat) : Mem :=
  { m with blocks := (fillMem m a v cap par).blocks.modify (m.blocks.size + 1 + 1) kill }

section
variable {m m' : Mem} {a : Agg} {v : List Aeneas.Std.U8} {cap : Nat} {par : Option Nat}

theorem fillBytes_size (h : v.length ≤ cap) : (fillBytes v cap).size = cap := by
  simp only [fillBytes, Array.size_append, List.size_toArray, List.length_map, Array.size_replicate]
  omega

theorem fillBytes_nil (cap : Nat) : fillBytes [] cap = Array.replicate cap .undef := by
  simp [fillBytes]

theorem fillMem_size : (fillMem m a v cap par).blocks.size = m.blocks.size + 3 := by
  simp [fillMem]

theorem fillMem_old {i : Nat} (hi : i < m.blocks.size) :
    (fillMem m a v cap par).blocks[i]? = m.blocks[i]? := by
  simp only [fillMem]
  rw [Array.getElem?_push, if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push,
    if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push, if_neg (by omega)]

theorem fillMem_hex :
    (fillMem m a v cap par).blocks[m.blocks.size]? =
      some { data := a.bytes, align := 8, kind := .stack } := by
  simp only [fillMem]
  rw [Array.getElem?_push, if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push,
    if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push, if_pos rfl]

theorem fillMem_arr {b : Nat} (hb : b = m.blocks.size + 2) :
    (fillMem m a v cap par).blocks[b]? =
      some { data := fillBytes v cap, align := 16, kind := .talloc, parent := par } := by
  subst hb
  simp only [fillMem]
  rw [Array.getElem?_push, if_pos (by simp only [Array.size_push] <;> omega)]

theorem fillMem_blockOf_hex : blockOf (fillMem m a v cap par) m.blocks.size =
    { data := a.bytes, align := 8, kind := .stack } := blockOf_eq fillMem_hex

theorem fillMem_blockOf_arr {b : Nat} (hb : b = m.blocks.size + 2) :
    blockOf (fillMem m a v cap par) b =
      { data := fillBytes v cap, align := 16, kind := .talloc, parent := par } :=
  blockOf_eq (fillMem_arr hb)

/-- A region of the caller's memory is one of the loop's memory. -/
theorem fill_region {p : Ptr} {s : List Aeneas.Std.U8} (hU : Unchanged (fillMem m a v cap par) m')
    (h : Region m p s) : Region m' p s := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hn, hx⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨b, off, blk, rfl, ?_, hl, h0, hn, hx⟩
  exact Loop.unchanged_get hU (by rw [fillMem_old hlt, hb])

/-- A region of the loop's memory in a block of the caller's is one of the
caller's memory. -/
theorem fill_region_back {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (hU : Unchanged (fillMem m a v cap par) m') (hb : b < m.blocks.size)
    (h : Region m' (.obj b o) s) : Region m (.obj b o) s := by
  obtain ⟨b', off, blk, he, hb', hl, h0, hn, hx⟩ := h
  cases he
  refine ⟨b, o, blk, rfl, ?_, hl, h0, hn, hx⟩
  have hm : m.blocks[b]? = some m.blocks[b] := Array.getElem?_eq_getElem hb
  have := Loop.unchanged_get hU (by rw [fillMem_old hb, hm])
  rw [this] at hb'
  rw [hm, hb']

/-- The `bstr` the C side keeps in its local, as a callee's argument. -/
theorem fill_isBstr {s : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o : Int}
    (hU : Unchanged (fillMem m a v cap par) m') (h16 : a.bytes.size = 16)
    (hP : Agg.get Ptr a 0 = .ok (.obj b o)) (hL : Agg.get U64 a 8 = .ok (UInt.ofNat 64 s.length))
    (hr : Region m (.obj b o) s.val) : IsBstr m' a s :=
  ⟨h16, .obj b o, hP, hL, fill_region hU hr⟩

/-- The memory after the C side wrote a `bstr` value of 16 bytes into its
local: the loop's memory with the local holding it. -/
theorem fillMem_store_hex (bs : Array MByte) (h : a.bytes.size = 16) (hs : bs.size = 16) :
    { fillMem m a v cap par with blocks := ((fillMem m a v cap par).blocks.modify m.blocks.size
        fun blk => { blk with data := write blk.data (0 : Int).toNat bs }) } =
      fillMem m ⟨bs⟩ v cap par := by
  simp only [fillMem, Mem.mk.injEq, and_true]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_modify, Array.size_push] at h1
    simp only [Array.getElem_modify, Array.getElem_push, Array.size_push]
    split_ifs <;> first
      | rfl
      | omega
      | (subst_vars; simp only [Int.toNat_zero]; rw [Loop.write_all _ _ (by rw [hs, h])])
      | (exfalso; omega)

/-- The C side's store of a `bstr` value into its local. -/
theorem fill_store_hex {bs : Array MByte} (hU : Unchanged (fillMem m a v cap par) m')
    (h16 : a.bytes.size = 16) (hs : bs.size = 16) :
    (Mem.storeBytes (.obj m.blocks.size 0) bs 8).run m' =
      .ok ((), { m' with blocks := (m'.blocks.modify m.blocks.size
        fun blk => { blk with data := write blk.data (0 : Int).toNat bs }) }) := by
  apply s_storeBytes
  apply Loop.unchanged_access hU
  unfold AccessOk
  rw [fillMem_hex]
  refine ⟨rfl, le_refl _, ?_, fun _ => rfl, .inr ⟨by decide, Nat.mod_self 8⟩⟩
  simp only [h16, hs]; omega

/-- The loop's memory after that store. -/
theorem fill_unchanged_store_hex {bs : Array MByte} (hU : Unchanged (fillMem m a v cap par) m')
    (h16 : a.bytes.size = 16) (hs : bs.size = 16) :
    Unchanged (fillMem m ⟨bs⟩ v cap par) { m' with blocks := (m'.blocks.modify m.blocks.size
        fun blk => { blk with data := write blk.data (0 : Int).toNat bs }) } := by
  have := unchanged_modify hU (b := m.blocks.size) (by rw [fillMem_size]; omega)
    (fun blk => { blk with data := write blk.data (0 : Int).toNat bs })
  rwa [fillMem_store_hex bs h16 hs] at this

/-- What the C side's next `bstr` is, from the theorem of the callee that
made it (`bstr_splice(hex, j, hex.len)`): 16 bytes, `j` bytes on in the
same block of the caller's memory, and the port's slice without its first
`j` bytes. -/
theorem fill_next {M : Mem} {t : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o j : Int}
    (hU : Unchanged (fillMem m a v cap par) M) (hb : b < m.blocks.size)
    (hP : Agg.get Ptr a 0 = .ok (.obj b o)) (hs : s.length < 2 ^ 31) (hj0 : 0 ≤ j)
    (hj : j ≤ s.length) (hi : IsBstr M t y) (ht : TailFrom a s t y j) :
    t.bytes.size = 16 ∧ Agg.get Ptr t 0 = .ok (.obj b (o + j)) ∧
      Agg.get U64 t 8 = .ok (UInt.ofNat 64 y.length) ∧ Region m (.obj b (o + j)) y.val ∧
      (y.val.length : Int) + j = s.val.length := by
  obtain ⟨b', o', k, hPa, hPt, hy, hk⟩ := ht hs
  rw [hP] at hPa
  injection hPa with hPa
  injection hPa with hb' ho'
  subst hb' ho'
  have hkj : (k : Int) = j := hk hj0 hj
  obtain ⟨h16, p, hp, hl, hr⟩ := hi
  rw [hPt] at hp
  injection hp with hp
  subst hp
  rw [← hkj] at ⊢
  refine ⟨h16, hPt, hl, fill_region_back hU hb hr, ?_⟩
  have hjs : j ≤ (s.val.length : Int) := hj
  rw [hy, List.length_drop]
  omega

/-- `fill_store_hex` with the memory after the store named. -/
theorem fill_store_hex' {bs : Array MByte} (hU : Unchanged (fillMem m a v cap par) m')
    (h16 : a.bytes.size = 16) (hs : bs.size = 16) :
    ∃ m'', (Mem.storeBytes (.obj m.blocks.size 0) bs 8).run m' = .ok ((), m'') ∧
      Unchanged (fillMem m ⟨bs⟩ v cap par) m'' :=
  ⟨_, fill_store_hex hU h16 hs, fill_unchanged_store_hex hU h16 hs⟩

theorem fillMem_arr' : (fillMem m a v cap par).blocks[m.blocks.size + 1 + 1]? =
    some { data := fillBytes v cap, align := 16, kind := .talloc, parent := par } :=
  fillMem_arr rfl

/-- A Rust byte with the bits of a C `signed char`. -/
def u8OfI8 (x : I8) : Aeneas.Std.U8 := ⟨x.bv⟩

theorem encode_i8 (x : I8) : CVal.encode x = #[byte (u8OfI8 x)] := by
  show leBytes 1 x.bv.toNat = _
  simp only [leBytes, byte, toU8, u8OfI8]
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

/-- The array with the port's bytes `v` and one more byte stored after
them. -/
theorem fillBytes_store (x : Aeneas.Std.U8) (h : v.length < cap) :
    write (fillBytes v cap) v.length #[byte x] = fillBytes (v ++ [x]) cap := by
  apply Array.ext_getElem?
  intro j
  rw [Loop.write_get, fillBytes_size (by omega)]
  simp only [fillBytes, Array.getElem?_append, List.size_toArray, List.length_map,
    List.length_append, List.length_singleton, Array.getElem?_replicate, List.map_append]
  by_cases hj1 : j < v.length
  · rw [if_neg (by omega), if_pos hj1, if_pos (by omega)]
    simp only [List.getElem?_toArray]
    rw [List.getElem?_append_left (by simpa using hj1)]
  · by_cases hj2 : j = v.length
    · subst hj2
      rw [if_pos ⟨Nat.le_refl _, by omega, h⟩, if_pos (by omega)]
      simp
    · rw [if_neg (show ¬(v.length ≤ j ∧ j < v.length + 1 ∧ j < cap) by omega), if_neg hj1,
        if_neg (show ¬(j < v.length + 1) by omega)]
      by_cases hc : j - v.length < cap - v.length
      · rw [if_pos hc, if_pos (show j - (v.length + 1) < cap - (v.length + 1) by omega)]
      · rw [if_neg hc, if_neg (show ¬(j - (v.length + 1) < cap - (v.length + 1)) by omega)]

/-- The C side's store of a byte after the port's bytes so far. -/
theorem fill_store_arr' {b : Nat} {o : Int} {x : I8} {al : Nat}
    (hU : Unchanged (fillMem m a v cap par) m') (hb : b = m.blocks.size + 1 + 1)
    (ho : o = (v.length : Int)) (hk : v.length < cap) (hal : al ≤ 1) :
    ∃ m'', (Mem.storeBytes (.obj b o) (CVal.encode x) al).run m' = .ok ((), m'') ∧
      Unchanged (fillMem m a (v ++ [u8OfI8 x]) cap par) m'' := by
  subst hb ho
  have hsz : (fillBytes v cap).size = cap := fillBytes_size (by omega)
  have ha : AccessOk (fillMem m a v cap par) (m.blocks.size + 1 + 1) (v.length : Int)
      (CVal.encode x).size al true := by
    unfold AccessOk
    rw [fillMem_arr', encode_i8]
    refine ⟨rfl, by omega, ?_, fun _ => rfl, .inl hal⟩
    simp only [hsz, List.size_toArray, List.length_cons, List.length_nil]
    omega
  refine ⟨_, s_storeBytes (Loop.unchanged_access hU ha), ?_⟩
  have := unchanged_modify hU (b := m.blocks.size + 1 + 1) (by rw [fillMem_size]; omega)
    (fun blk => { blk with data := write blk.data (v.length : Int).toNat (CVal.encode x) })
  convert this using 1
  simp only [fillMem, Mem.mk.injEq, and_true]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_push] at h1
    simp only [Array.getElem_modify, Array.getElem_push, Array.size_push]
    split_ifs <;> first
      | rfl
      | omega
      | (exfalso; omega)
      | (subst_vars; simp only [Int.toNat_natCast, encode_i8]; rw [fillBytes_store _ hk])


/-! ## The array freed on a byte that is not a hex digit -/

/-- The array is a leaf of the talloc tree: no live allocation names it
as its parent. -/
theorem fill_taLeaf (hU : Unchanged (fillMem m a v cap par) m') (hP : ParentsIn m)
    (hpar : ∀ q, par = some q → q < m.blocks.size) : TaLeaf m' (m.blocks.size + 1 + 1) := by
  have harr := Loop.unchanged_get hU fillMem_arr'
  have hsz : m.blocks.size + 3 ≤ m'.blocks.size := by
    have := hU.1; rw [fillMem_size] at this; exact this
  refine ⟨by rw [blockOf_eq harr], by rw [blockOf_eq harr], ?_⟩
  intro i hi hl hk q hq
  refine ⟨?_, ?_⟩
  · by_cases h1 : i < m.blocks.size
    · have hm : m.blocks[i]? = some m.blocks[i] := Array.getElem?_eq_getElem h1
      have h' := Loop.unchanged_get hU (by rw [fillMem_old h1, hm])
      rw [Array.getElem?_eq_getElem hi] at h'
      rw [Option.some.inj h'] at hl hk hq
      have := hP i h1 hl q hq
      omega
    · by_cases h2 : i < m.blocks.size + 3
      · by_cases h3 : i = m.blocks.size + 1 + 1
        · subst h3
          rw [Array.getElem?_eq_getElem hi] at harr
          rw [Option.some.inj harr] at hq
          have := hpar q hq
          omega
        · have hfi : i < (fillMem m a v cap par).blocks.size := by rw [fillMem_size]; omega
          have h' := hU.2.1 i hfi
          rw [Array.getElem?_eq_getElem hi] at h'
          rw [Option.some.inj h'] at hk
          exfalso
          have hk' := hk
          simp only [fillMem, Array.getElem_push, Array.size_push] at hk'
          split_ifs at hk' <;> first | omega | exact absurd hk' (by decide)
      · have := hU.2.2 i hi (by rw [fillMem_size]; omega)
        rw [this] at hl
        exact absurd hl (by decide)
  · intro he
    subst he
    by_cases h1 : i < m.blocks.size
    · have hm : m.blocks[i]? = some m.blocks[i] := Array.getElem?_eq_getElem h1
      have h' := Loop.unchanged_get hU (by rw [fillMem_old h1, hm])
      rw [Array.getElem?_eq_getElem hi] at h'
      rw [Option.some.inj h'] at hl hk hq
      have := hP i h1 hl _ hq
      omega
    · by_cases h2 : i < m.blocks.size + 3
      · by_cases h3 : i = m.blocks.size + 1 + 1
        · subst h3
          rw [Array.getElem?_eq_getElem hi] at harr
          rw [Option.some.inj harr] at hq
          have := hpar _ hq
          omega
        · have hfi : i < (fillMem m a v cap par).blocks.size := by rw [fillMem_size]; omega
          have h' := hU.2.1 i hfi
          rw [Array.getElem?_eq_getElem hi] at h'
          rw [Option.some.inj h'] at hk
          exfalso
          have hk' := hk
          simp only [fillMem, Array.getElem_push, Array.size_push] at hk'
          split_ifs at hk' <;> first | omega | exact absurd hk' (by decide)
      · have := hU.2.2 i hi (by rw [fillMem_size]; omega)
        rw [this] at hl
        exact absurd hl (by decide)

/-- `ta_free` of the array frees it alone. -/
theorem fill_free (hU : Unchanged (fillMem m a v cap par) m') (hP : ParentsIn m)
    (hpar : ∀ q, par = some q → q < m.blocks.size) :
    ∃ m'', (Talloc.ta_free (.obj (m.blocks.size + 1 + 1) 0)).run m' = .ok ((), m'') ∧
      Unchanged (fillFreed m a v cap par) m'' := by
  have harr := Loop.unchanged_get hU fillMem_arr'
  have hlt : m.blocks.size + 1 + 1 < m'.blocks.size := (Array.getElem?_eq_some_iff.mp harr).1
  have hl : (m'.blocks[m.blocks.size + 1 + 1]'hlt).live = true := by
    rw [Array.getElem?_eq_getElem hlt] at harr
    rw [Option.some.inj harr]
  exact ⟨_, run_ta_free_leaf (fill_taLeaf hU hP hpar) hlt hl,
    unchanged_modify hU (b := m.blocks.size + 1 + 1) (by rw [fillMem_size]; omega) kill⟩

/-! ## A byte decoded -/

theorem fill_toInt_ofNat (k : Nat) (h : k < 2 ^ 31) :
    SInt.toInt (SInt.ofInt 32 (k : Int)) = k := by
  show (BitVec.ofInt 32 (k : Int)).toInt = k
  rw [BitVec.ofInt_natCast, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  have : k % 2 ^ 32 = k := Nat.mod_eq_of_lt (by omega)
  rw [this]
  split <;> omega

/-- C's `n + 1` on the count of bytes decoded. -/
theorem fill_sadd (k : Nat) (h : k + 1 < 2 ^ 31) :
    SInt.add (SInt.ofInt 32 (k : Int)) 1 = .ok (SInt.ofInt 32 ((k + 1 : Nat) : Int)) := by
  unfold SInt.add SInt.checked
  rw [fill_toInt_ofNat k (by omega)]
  have h1 : SInt.toInt (1 : Achates.I32) = 1 := by decide
  rw [h1]
  split
  · show Except.ok (SInt.ofInt 32 ((k : Int) + 1)) = _
    push_cast; rfl
  · omega

theorem fill_i32_two : ((Equiv.i32 2).val : Int) = 2 := by decide

theorem fill_toInt_four : SInt.toInt (4 : Achates.I32) = 4 := by decide

/-- The byte C stores is the port's. -/
theorem fill_byte (x y : Achates.I32) :
    u8OfI8 (SInt.toS 8 (SInt.bor ⟨x.bv <<< 4⟩ y)) =
      Aeneas.Std.IScalar.hcast .U8 ((⟨(Equiv.i32 x).bv.shiftLeft 4⟩ : Aeneas.Std.I32) |||
        Equiv.i32 y) := by
  rfl

/-- `shl_ofInt_eq` of `Equiv/SlotLoop.lean`, which this module does not
import: its steps are for another loop. -/
theorem fill_shl_ofInt_eq {w : Nat} (a : BitVec w) (k : Nat) (h : 0 ≤ a.toInt) :
    BitVec.ofInt w (a.toInt * 2 ^ k) = a <<< k := by
  have hlt := a.isLt
  have ha : a.toInt = (a.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    by_cases hc : 2 * a.toNat < 2 ^ w
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc] at h; omega
  apply BitVec.eq_of_toNat_eq
  rw [ha, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have : ((a.toNat : Int) * 2 ^ k) = ((a.toNat * 2 ^ k : Nat) : Int) := by push_cast; rfl
  rw [this, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

/-- C's signed left shift, with its value as the bits shifted: the three
tests that make it undefined come first, as the definition has them. -/
theorem fill_c_sshl {w : Nat} (a : SInt w) (n : Int) :
    SInt.shl a n =
      if n < 0 ∨ n ≥ w then .error (.ub s!"shift by {n} of a {w}-bit value")
      else if a.bv.toInt < 0 then .error (.ub "left shift of a negative value")
      else if -(2 ^ (w - 1) : Int) ≤ a.bv.toInt * 2 ^ n.toNat ∧
          a.bv.toInt * 2 ^ n.toNat < (2 ^ (w - 1) : Int) then
        .ok ⟨a.bv <<< n.toNat⟩
      else .error (.ub s!"signed overflow in {"left shift"}: {a.bv.toInt * 2 ^ n.toNat} does not fit in {w} bits") := by
  unfold SInt.shl SInt.checked
  simp only [SInt.toInt]
  by_cases h1 : n < 0 ∨ n ≥ w
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.bv.toInt < 0
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (-(2 ^ (w - 1) : Int) ≤ a.bv.toInt * 2 ^ n.toNat ∧
          a.bv.toInt * 2 ^ n.toNat < (2 ^ (w - 1) : Int))
      · simp only [h3, ↓reduceIte, and_self]
        show Except.ok (SInt.ofInt w (a.bv.toInt * 2 ^ n.toNat)) = _
        rw [SInt.ofInt, fill_shl_ofInt_eq _ _ (by omega)]
      · simp only [h3, ↓reduceIte]; rfl

/-- The port's `x << 4` on an `i32`: `x`'s bits shifted. -/
theorem fill_rshl (x : Aeneas.Std.I32) :
    (x <<< (4#i32) : Aeneas.Std.Result Aeneas.Std.I32) = .ok ⟨x.bv.shiftLeft 4⟩ := by
  rfl

/-- The port's push onto the array. -/
theorem fill_push {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ 4294967295) :
    ∃ v', Aeneas.Std.alloc.vec.Vec.push v x = .ok v' ∧ v'.val = v.val ++ [x] := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  rw [dif_pos (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    left
    rw [Aeneas.Std.U32.max_eq]
    exact h)]
  refine ⟨_, rfl, ?_⟩
  rw [Aeneas.Std.alloc.vec.Vec.from_val]
  simp

theorem fill_len_usize {α : Type} {l : List α} (h : l.length ≤ 4294967295) :
    l.length ≤ Aeneas.Std.Usize.max := by
  rcases Aeneas.Std.Usize.bounds_eq with e | e <;> rw [e] <;>
    simp only [Aeneas.Std.U32.max_eq, Aeneas.Std.U64.max_eq] <;> omega

/-- The vector the port's push gives. -/
def fillPushed {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ 4294967295) : Aeneas.Std.alloc.vec.Vec α :=
  Aeneas.Std.alloc.vec.Vec.from (v.val ++ [x]) (fill_len_usize (by simpa using h))

@[simp] theorem fillPushed_val {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (x : α)
    (h : v.val.length + 1 ≤ 4294967295) : (fillPushed v x h).val = v.val ++ [x] :=
  Aeneas.Std.alloc.vec.Vec.from_val _ _

/-- The port's push, as a rewrite. -/
theorem fill_push_rw {α : Type} {v : Aeneas.Std.alloc.vec.Vec α} {x : α}
    (h : v.val.length + 1 ≤ 4294967295) :
    Aeneas.Std.alloc.vec.Vec.push v x = .ok (fillPushed v x h) := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  rw [dif_pos (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    left
    rw [Aeneas.Std.U32.max_eq]
    exact h)]
  simp only [fillPushed, List.concat_eq_append]

/-- What the theorem of `bstr_splice(hex, j, hex.len)` says of its
result, in the loop's memory. -/
theorem fill_splice {M : Mem} {t : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o j : Int}
    (h : IsBstr M t y ∧ SameBlock [a] t ∧ TailAt a s t y j (UInt.toS 32 (UInt.ofNat 64 s.length)))
    (hU : Unchanged (fillMem m a v cap par) M) (hb : b < m.blocks.size)
    (hP : Agg.get Ptr a 0 = .ok (.obj b o)) (hs : s.length < 2 ^ 31) (hj0 : 0 ≤ j)
    (hj : j ≤ s.length) :
    t.bytes.size = 16 ∧ Agg.get Ptr t 0 = .ok (.obj b (o + j)) ∧
      Agg.get U64 t 8 = .ok (UInt.ofNat 64 y.length) ∧ Region m (.obj b (o + j)) y.val ∧
      (y.val.length : Int) + j = s.val.length :=
  fill_next hU hb hP hs hj0 hj h.1 (h.2.2 rfl)


/-! ## After the loop

On `some v` the C side builds `(bstr){arr, len}` in its second local,
copies it to `*out` and pops both locals; on a byte that is not a hex
digit it has freed the array and pops them. -/

/-- `fillMem` with the second local holding `l`. -/
def fillOut (m : Mem) (a : Agg) (l : Array MByte) (v : List Aeneas.Std.U8) (cap : Nat)
    (par : Option Nat) : Mem :=
  { m with blocks := (((m.blocks.push { data := a.bytes, align := 8, kind := .stack }).push
      { data := l, align := 8, kind := .stack }).push
      { data := fillBytes v cap, align := 16, kind := .talloc, parent := par }) }

theorem fillMem_out : fillMem m a v cap par = fillOut m a (Array.replicate 16 .undef) v cap par :=
  rfl

theorem fillOut_size {l : Array MByte} :
    (fillOut m a l v cap par).blocks.size = m.blocks.size + 3 := by
  simp [fillOut]

theorem fillOut_old {l : Array MByte} {i : Nat} (hi : i < m.blocks.size) :
    (fillOut m a l v cap par).blocks[i]? = m.blocks[i]? := by
  simp only [fillOut]
  rw [Array.getElem?_push, if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push,
    if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push, if_neg (by omega)]

theorem fillOut_loc {l : Array MByte} : (fillOut m a l v cap par).blocks[m.blocks.size + 1]? =
    some { data := l, align := 8, kind := .stack } := by
  simp only [fillOut]
  rw [Array.getElem?_push, if_neg (by simp only [Array.size_push]; omega), Array.getElem?_push,
    if_pos (by simp only [Array.size_push])]

theorem fillOut_arr {l : Array MByte} : (fillOut m a l v cap par).blocks[m.blocks.size + 1 + 1]? =
    some { data := fillBytes v cap, align := 16, kind := .talloc, parent := par } := by
  simp only [fillOut]
  rw [Array.getElem?_push, if_pos (by simp only [Array.size_push])]

/-- A store into the second local. -/
theorem fill_store_out {l bs : Array MByte} {o : Int} {al : Nat}
    (hU : Unchanged (fillOut m a l v cap par) m') (hl : l.size = 16) (ho : 0 ≤ o)
    (hn : o + bs.size ≤ 16) (hal : al ≤ 1 ∨ (o.toNat % al = 0 ∧ 8 % al = 0)) :
    ∃ m'', (Mem.storeBytes (.obj (m.blocks.size + 1) o) bs al).run m' = .ok ((), m'') ∧
      Unchanged (fillOut m a (write l o.toNat bs) v cap par) m'' := by
  have ha : AccessOk (fillOut m a l v cap par) (m.blocks.size + 1) o bs.size al true := by
    unfold AccessOk
    rw [fillOut_loc]
    exact ⟨rfl, ho, by simp only [hl]; omega, fun _ => rfl, hal⟩
  refine ⟨_, s_storeBytes (Loop.unchanged_access hU ha), ?_⟩
  have := unchanged_modify hU (b := m.blocks.size + 1) (by rw [fillOut_size]; omega)
    (fun blk => { blk with data := write blk.data o.toNat bs })
  convert this using 1
  simp only [fillOut, Mem.mk.injEq, and_true]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_push] at h1
    simp only [Array.getElem_modify, Array.getElem_push, Array.size_push]
    split_ifs <;> first | rfl | omega | (exfalso; omega)

/-- The load of the second local, whole. -/
theorem fill_load_out {l : Array MByte} (hU : Unchanged (fillOut m a l v cap par) m')
    (hl : l.size = 16) :
    (Mem.loadAgg (.obj (m.blocks.size + 1) 0) 16 8).run m' = .ok (⟨l⟩, m') := by
  have ha : AccessOk (fillOut m a l v cap par) (m.blocks.size + 1) 0 16 8 false := by
    unfold AccessOk
    rw [fillOut_loc]
    exact ⟨rfl, le_refl _, by simp only [hl]; omega, fun h => absurd h (by decide),
      .inr ⟨by decide, Nat.mod_self 8⟩⟩
  rw [Loop.u_loadAgg hU ha, blockOf_eq fillOut_loc]
  simp only [Int.toNat_zero, Nat.zero_add]
  rw [show l.extract 0 16 = l by rw [← hl]; exact Array.extract_size]

/-- The pointer to the second local's length. -/
theorem fill_add_out {l : Array MByte} (hU : Unchanged (fillOut m a l v cap par) m')
    (hl : l.size = 16) :
    (Ptr.add (.obj (m.blocks.size + 1) 0) 1 8).run m' = .ok (.obj (m.blocks.size + 1) 8, m') := by
  have ha : AddOk (fillOut m a l v cap par) (m.blocks.size + 1) 0 1 8 := by
    unfold AddOk
    rw [fillOut_loc]
    exact ⟨rfl, by decide, by simp only [hl]; omega⟩
  rw [Loop.u_add hU ha]
  rfl

/-- The array as the port's bytes: a region of the memory. -/
theorem fill_region_arr {M : Mem} {blk : Block} (hb : M.blocks[m.blocks.size + 1 + 1]? = some blk)
    (hd : blk.data = fillBytes v cap) (hl : blk.live = true) (hk : v.length ≤ cap) :
    Region M (.obj (m.blocks.size + 1 + 1) 0) v := by
  refine ⟨_, 0, blk, rfl, hb, hl, le_refl _, ?_, ?_⟩
  · rw [hd, fillBytes_size hk]; omega
  · intro i hi
    rw [hd]
    simp only [fillBytes, Int.toNat_zero, Nat.zero_add]
    rw [Array.getElem?_append_left (by simpa using hi)]
    simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

/-- The `struct bstr` at `p` in `m'` starts at the start of a block that `m`
does not have: a buffer the call from `m` to `m'` made. -/
def StartNew (m m' : Mem) (p : Ptr) : Prop :=
  ∃ b o v c, p = .obj b o ∧ bytesAt m' b o 16 = v.bytes ∧ Agg.get Ptr v 0 = .ok (.obj c 0) ∧
    m.blocks.size ≤ c

/-- What the theorem says after the loop on `some v`: `*out` holds
`(bstr){arr, len}`, the caller's memory changed in those 16 bytes alone, and
the array is the one block left live after the caller's. -/
theorem fill_out_final {M : Mem} {l : Array MByte} {vs : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {ob : Nat} {oo : Int} {ctx : Ptr}
    (hU : Unchanged (fillOut m a l vs.val cap (parentOf ctx)) M) (hout : BstrSlot m (.obj ob oo))
    (hl : l.size = 16) (hP : Agg.get Ptr ⟨l⟩ 0 = .ok (.obj (m.blocks.size + 1 + 1) 0))
    (hL : Agg.get U64 ⟨l⟩ 8 = .ok (UInt.ofNat 64 vs.val.length)) (hk : vs.val.length ≤ cap) :
    ∃ M', (Mem.storeBytes (.obj ob oo) l 8).run M = .ok ((), M') ∧
      GrownIn m { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } ctx [(.obj ob oo, 16)] ∧
      BstrIn { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } (.obj ob oo) vs.slice ∧
      StartNew m { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } (.obj ob oo) := by
  obtain ⟨b', o', blk, hpo, hb, hlt, hlive, ho0, hosz, hro, hoal, hbal⟩ := hout.elim
  cases hpo
  have hsz := hU.1
  rw [fillOut_size] at hsz
  have hMb : M.blocks[ob]? = some blk := Loop.unchanged_get hU (by rw [fillOut_old hlt, hb])
  have hMlt : ob < M.blocks.size := by omega
  have ha : AccessOk M ob oo l.size 8 true := by
    unfold AccessOk
    rw [hMb]
    exact ⟨hlive, ho0, by rw [hl]; exact hosz, fun _ => hro, .inr ⟨hoal, hbal⟩⟩
  refine ⟨_, s_storeBytes ha, ?_, ?_⟩
  · refine ⟨by simp only [Array.size_modify]; omega, ?_, ?_⟩
    · intro i hi
      have hne1 : i ≠ m.blocks.size := by omega
      have hne2 : i ≠ m.blocks.size + 1 := by omega
      have hmi : m.blocks[i]? = some m.blocks[i] := Array.getElem?_eq_getElem hi
      have hMi : M.blocks[i]? = some m.blocks[i] := Loop.unchanged_get hU (by rw [fillOut_old hi, hmi])
      by_cases hio : i = ob
      · subst hio
        have hbe : blk = m.blocks[i] := by rw [hb] at hmi; exact Option.some.inj hmi
        subst hbe
        refine ⟨{ m.blocks[i] with data := write m.blocks[i].data oo.toNat l }, ?_, rfl, ?_, ?_⟩
        · simp only [Array.getElem?_modify, hMb, Option.map_some]
          rw [if_neg (Ne.symm hne2), if_neg (Ne.symm hne1), if_pos trivial]
        · exact Loop.size_write _ _ _
        · intro j hj
          have hap := hj _ (List.mem_singleton_self _)
          simp only [ApartAt] at hap
          rw [Loop.write_get, if_neg]
          rintro ⟨h1, h2, -⟩
          rw [hl] at h2
          rcases hap with h | h | h
          · exact h rfl
          · omega
          · omega
      · refine ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩
        simp only [Array.getElem?_modify, hMi, Option.map_some]
        rw [if_neg (Ne.symm hne2), if_neg (Ne.symm hne1), if_neg (Ne.symm hio)]
    · intro i hi hpast hlv
      simp only [Array.size_modify] at hi
      simp only [Array.getElem_modify] at hlv ⊢
      by_cases h1 : m.blocks.size + 1 = i
      · rw [if_pos h1] at hlv; exact absurd hlv (by simp [kill])
      · rw [if_neg h1] at hlv ⊢
        by_cases h2 : m.blocks.size = i
        · rw [if_pos h2] at hlv; exact absurd hlv (by simp [kill])
        · rw [if_neg h2] at hlv ⊢
          have hio : ob ≠ i := by omega
          rw [if_neg hio] at hlv ⊢
          by_cases h3 : i = m.blocks.size + 1 + 1
          · subst h3
            have harr := Loop.unchanged_get hU fillOut_arr
            rw [Array.getElem?_eq_getElem hi] at harr
            rw [Option.some.inj harr]
            exact ⟨rfl, rfl⟩
          · have := hU.2.2 i hi (by rw [fillOut_size]; omega)
            rw [this] at hlv
            exact absurd hlv (by decide)
  · have harr := Loop.unchanged_get hU fillOut_arr
    dsimp only
    have hM6ob : (((M.blocks.modify ob fun blk => { blk with data := write blk.data oo.toNat l }).modify
        m.blocks.size kill).modify (m.blocks.size + 1) kill)[ob]? =
        some { blk with data := write blk.data oo.toNat l } := by
      simp only [Array.getElem?_modify, hMb, Option.map_some]
      rw [if_neg (by omega), if_neg (by omega), if_pos trivial]
    have hM6arr : (((M.blocks.modify ob fun blk => { blk with data := write blk.data oo.toNat l }).modify
        m.blocks.size kill).modify (m.blocks.size + 1) kill)[m.blocks.size + 1 + 1]? =
        some { data := fillBytes vs.val cap, align := 16, kind := .talloc, parent := parentOf ctx } := by
      simp only [Array.getElem?_modify, harr, Option.map_some]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hbytes : bytesAt { M with blocks := (((M.blocks.modify ob fun blk =>
        { blk with data := write blk.data oo.toNat l }).modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } ob oo 16 = l := by
      unfold bytesAt
      rw [blockOf_eq hM6ob]
      exact Loop.extract_write_same _ _ _ _ (by rw [hl]) (by omega)
    refine ⟨⟨ob, oo, ⟨l⟩, rfl, ?_, hbytes, ⟨hl, _, hP, hL, fill_region_arr hM6arr rfl rfl hk⟩, ?_⟩,
      ob, oo, ⟨l⟩, _, rfl, hbytes, hP, by omega⟩
    · unfold AccessOk
      rw [hM6ob]
      exact ⟨hlive, ho0, by rw [Loop.size_write]; exact hosz, fun _ => hro, .inr ⟨hoal, hbal⟩⟩
    · intro b o b2 o2 hpo hq
      cases hpo
      rw [hP] at hq
      cases hq
      omega

/-- What the theorem says after the loop on a byte that is not a hex
digit: the caller's memory as it was, with no new live block. -/
theorem fill_freed_final {M : Mem} {ctx : Ptr} (hU : Unchanged (fillFreed m a v cap par) M) :
    Grown m { M with blocks := ((M.blocks.modify m.blocks.size kill).modify
      (m.blocks.size + 1) kill) } ctx := by
  have hsz := hU.1
  simp only [fillFreed, Array.size_modify, fillMem_size] at hsz
  refine ⟨by simp only [Array.size_modify]; omega, ?_, ?_⟩
  · intro i hi
    have hmi : m.blocks[i]? = some m.blocks[i] := Array.getElem?_eq_getElem hi
    have hF : (fillFreed m a v cap par).blocks[i]? = some m.blocks[i] := by
      simp only [fillFreed, Array.getElem?_modify]
      rw [fillMem_old hi, hmi, Option.map_some, if_neg (by omega)]
    have hMi := Loop.unchanged_get hU hF
    simp only [Array.getElem?_modify, hMi, Option.map_some]
    rw [if_neg (by omega), if_neg (by omega)]
  · intro i hi hpast hlv
    simp only [Array.size_modify] at hi
    simp only [Array.getElem_modify] at hlv
    exfalso
    by_cases h1 : m.blocks.size + 1 = i
    · rw [if_pos h1] at hlv; simp [kill] at hlv
    · rw [if_neg h1] at hlv
      by_cases h2 : m.blocks.size = i
      · rw [if_pos h2] at hlv; simp [kill] at hlv
      · rw [if_neg h2] at hlv
        by_cases h3 : i = m.blocks.size + 1 + 1
        · subst h3
          have hF : (fillFreed m a v cap par).blocks[m.blocks.size + 1 + 1]? =
              some (kill { data := fillBytes v cap, align := 16, kind := .talloc, parent := par }) := by
            simp only [fillFreed, Array.getElem?_modify]
            rw [fillMem_arr', Option.map_some]
            simp
          have := Loop.unchanged_get hU hF
          rw [Array.getElem?_eq_getElem hi] at this
          rw [Option.some.inj this] at hlv
          simp [kill] at hlv
        · have := hU.2.2 i hi (by simp only [fillFreed, Array.size_modify, fillMem_size]; omega)
          rw [this] at hlv
          exact absurd hlv (by decide)

/-- The memory at the loop's start. -/
theorem fill_init :
    Unchanged (fillMem m a [] cap par)
      { m with blocks := (((m.blocks.push { data := a.bytes, align := 8, kind := .stack }).push
          { data := Array.replicate 16 .undef, align := 8, kind := .stack }).push
          { data := Array.replicate cap .undef, align := 16, kind := .talloc, parent := par }) } := by
  simp only [fillMem, fillBytes_nil]
  exact unchanged_refl _


/-- The 16 bytes of `(bstr){(b, o), x}` written over `d`: its start and its
length. -/
theorem fill_lit {d : Array MByte} (hd : d.size = 16) (b : Nat) (o : Int) (x : U64) :
    (write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)).size = 16 ∧
      Agg.get Ptr ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ 0 =
        .ok (.obj b o) ∧
      Agg.get U64 ⟨write (write d 0 (CVal.encode (Ptr.obj b o))) 8 (CVal.encode x)⟩ 8 = .ok x := by
  refine ⟨by rw [Loop.size_write, Loop.size_write, hd], get_ptr_lit hd b o x, ?_⟩
  show CVal.decode (Array.extract _ 8 (8 + 8)) = _
  rw [Equiv.extract_write_same _ _ _ 8 (CStr.size_encode_uint _) (by rw [Loop.size_write]; omega),
    CStr.decode_encode_u64]

/-- C's `(size_t)len` of the count. -/
theorem fill_toU_ofNat (k : Nat) (h : k < 2 ^ 31) :
    SInt.toU 64 (SInt.ofInt 32 (k : Int)) = UInt.ofNat 64 k := by
  show UInt.ofInt 64 (SInt.toInt (SInt.ofInt 32 (k : Int))) = _
  rw [fill_toInt_ofNat k h]
  show (⟨BitVec.ofInt 64 (k : Int)⟩ : U64) = ⟨BitVec.ofNat 64 k⟩
  rw [BitVec.ofInt_natCast]

end

/-- The bound on an argument of an allocating function, as a number. -/
theorem fill_small {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : s.length < allocBound) :
    s.val.length < 1048576 := h


/-- The store of the array's start into the local. -/
theorem fill_store_out_ptr {m m' : Mem} {a : Agg} {v : List Aeneas.Std.U8} {cap : Nat}
    {par : Option Nat} {l : Array MByte} (hU : Unchanged (fillOut m a l v cap par) m')
    (hl : l.size = 16) :
    ∃ m'', (Mem.storeBytes (.obj (m.blocks.size + 1) 0)
        (CVal.encode (Ptr.obj (m.blocks.size + 1 + 1) 0)) 8).run m' = .ok ((), m'') ∧
      Unchanged (fillOut m a (write l 0 (CVal.encode (Ptr.obj (m.blocks.size + 1 + 1) 0)))
        v cap par) m'' :=
  fill_store_out hU hl (le_refl _) (by rw [Loop.size_encode_ptr]; omega)
    (Or.inr ⟨by decide, by decide⟩)

/-- The store of the count, as a `size_t`, into the local's `len`. -/
theorem fill_store_out_len {m m' : Mem} {a : Agg} {v : List Aeneas.Std.U8} {cap : Nat}
    {par : Option Nat} {l : Array MByte} (hU : Unchanged (fillOut m a l v cap par) m')
    (hl : l.size = 16) (n : Nat) :
    ∃ m'', (Mem.storeBytes (.obj (m.blocks.size + 1) 8) (CVal.encode (UInt.ofNat 64 n)) 8).run m' =
        .ok ((), m'') ∧
      Unchanged (fillOut m a (write l 8 (CVal.encode (UInt.ofNat 64 n))) v cap par) m'' :=
  fill_store_out hU hl (by decide) (by rw [Loop.size_encode_uint]; omega)
    (Or.inr ⟨by decide, by decide⟩)

/-- The local as the C side leaves it, `(bstr){arr, len}`, copied through
the out pointer. -/
theorem fill_out_done {m M : Mem} {a : Agg} {cap : Nat} {vs : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {ob : Nat} {oo : Int} {ctx : Ptr}
    (hU : Unchanged (fillOut m a (write (write (write (Array.replicate 16 .undef) 0
      (Array.replicate 16 .undef)) 0 (CVal.encode (Ptr.obj (m.blocks.size + 1 + 1) 0))) 8
      (CVal.encode (UInt.ofNat 64 vs.val.length))) vs.val cap (parentOf ctx)) M)
    (hout : BstrSlot m (.obj ob oo)) (hk : vs.val.length ≤ cap) :
    ∃ M', (Mem.storeBytes (.obj ob oo) (write (write (write (Array.replicate 16 .undef) 0
      (Array.replicate 16 .undef)) 0 (CVal.encode (Ptr.obj (m.blocks.size + 1 + 1) 0))) 8
      (CVal.encode (UInt.ofNat 64 vs.val.length))) 8).run M = .ok ((), M') ∧
      GrownIn m { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } ctx [(.obj ob oo, 16)] ∧
      BstrIn { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } (.obj ob oo) vs.slice ∧
      StartNew m { M' with blocks := ((M'.blocks.modify m.blocks.size kill).modify
        (m.blocks.size + 1) kill) } (.obj ob oo) := by
  have hd : (write (Array.replicate 16 MByte.undef) 0 (Array.replicate 16 MByte.undef)).size = 16 := by
    rw [Loop.size_write, Array.size_replicate]
  obtain ⟨hl16, hP, hL⟩ := fill_lit hd (m.blocks.size + 1 + 1) 0 (UInt.ofNat 64 vs.val.length)
  exact fill_out_final hU hout hl16 hP hL hk


/-- The loop's invariant, for an argument of `n` bytes in block `hb` of the
caller's memory `m` and the parent `ctx`: the memory is the caller's with
the C side's blocks (`fillMem`), its copy of the argument holds a view of
the bytes left, which lie in `m`; the C side has not returned and its
count is the length of the port's vector; two bytes went into each. -/
def FillInv (m : Mem) (hb n : Nat) (ctx : Ptr) (cst : Option Bool × I32) (m' : Mem)
    (st : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  ∃ (a : Agg) (o : Int), Unchanged (fillMem m a st.2.val (n / 2) (parentOf ctx)) m' ∧
    a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj hb o) ∧
    Agg.get U64 a 8 = .ok (UInt.ofNat 64 st.1.val.length) ∧
    Region m (.obj hb o) st.1.val ∧
    cst = (none, SInt.ofInt 32 st.2.val.length) ∧
    2 * st.2.val.length + st.1.val.length = n

/-- What holds where the loop stops: with the port's vector, the C side's
count is its length and the array holds it; with `none`, the C side
returns false and freed the array. -/
def FillPost (m : Mem) (n : Nat) (ctx : Ptr) (cst : Option Bool × I32) (m' : Mem)
    (y : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  (∃ (a : Agg) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8), y = some v ∧
    cst = (none, SInt.ofInt 32 v.val.length) ∧
    Unchanged (fillMem m a v.val (n / 2) (parentOf ctx)) m' ∧ 2 * v.val.length ≤ n) ∨
  (∃ (a : Agg) (v : List Aeneas.Std.U8), y = none ∧ cst.1 = some false ∧
    Unchanged (fillFreed m a v (n / 2) (parentOf ctx)) m')


/-- The port's unsigned division by a number that is not 0: `r_udiv` of
`Equiv/TaGrow.lean`, whose steps must not come with it. -/
theorem fill_rudiv {ty : Aeneas.Std.UScalarTy} (x y : Aeneas.Std.UScalar ty) (h : y.bv.toNat ≠ 0) :
    x / y = Aeneas.Std.Result.ok ⟨x.bv / y.bv⟩ := by
  have hy : (y.bv != 0) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h'; apply h; rw [h']; rfl
  show Aeneas.Std.UScalar.div x y = _
  unfold Aeneas.Std.UScalar.div
  rw [if_pos hy]; rfl


/-- The C side's `(struct bstr){...}`: its local undefined first. -/
theorem fill_store_out_clear {m m' : Mem} {a : Agg} {v : List Aeneas.Std.U8} {cap : Nat}
    {par : Option Nat} {l : Array MByte} (hU : Unchanged (fillOut m a l v cap par) m')
    (hl : l.size = 16) :
    ∃ m'', (Mem.storeBytes (.obj (m.blocks.size + 1) 0) (Array.replicate 16 .undef)).run m' =
        .ok ((), m'') ∧
      Unchanged (fillOut m a (write l 0 (Array.replicate 16 .undef)) v cap par) m'' :=
  fill_store_out hU hl (le_refl _) (by rw [Array.size_replicate]; omega) (Or.inl (le_refl _))

end Equiv
