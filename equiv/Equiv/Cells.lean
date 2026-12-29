import Equiv.Offsets
import Equiv.Freed
import Equiv.Bits
import Equiv.Locals

/-!
# The members of a struct, one fact for each

What a proof knows of an allocation that holds a struct is a list of
`Cell`s: a range of its bytes and a fact about them (`valC`: the bytes read
back as a value; `bitsC`: a byte of bit-fields). The ranges are apart, so
a store into one member changes the fact of that member and keeps the
others (`CellsS.put`), whatever the struct: that is a test on the list's
offsets, which `decide` answers.

`objS par n cs` is an allocation of talloc's under the block `par`, with no
destructor, of `n` bytes of which `cs` holds; `txtS par s` one that holds
the bytes `s`.
-/

namespace Equiv
open Achates

/-- The bytes from `off` on, `size` of them, and what is known of them. -/
structure Cell where
  off : Nat
  size : Nat
  is : Array MByte → Prop

/-- A member of the type `α` with the value `x`. -/
def valC {α : Type} [CVal α] (off : Nat) (x : α) : Cell :=
  ⟨off, CVal.size α, fun bs => CVal.decode bs = .ok x⟩

/-- A byte of bit-fields that holds `y`. -/
def bitsC (off : Nat) (y : UInt8) : Cell := ⟨off, 1, fun bs => bs = #[.byte y]⟩

/-- `cs` holds of the bytes `d`. -/
def CellsS (cs : List Cell) (d : Array MByte) : Prop :=
  ∀ c ∈ cs, c.is (d.extract c.off (c.off + c.size))

/-- Where the members lie. -/
def places (cs : List Cell) : List (Nat × Nat) := cs.map fun c => (c.off, c.size)

/-- The range of `k` bytes from `o` is apart from every place of the list but
the one at `j`. -/
def apartBut : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | _ :: ps, 0, o, k => ps.all fun p => p.1 + p.2 ≤ o || o + k ≤ p.1
  | p :: ps, j + 1, o, k => (p.1 + p.2 ≤ o || o + k ≤ p.1) && apartBut ps j o k

theorem apartBut_get : ∀ {ps : List (Nat × Nat)} {j o k : Nat}, apartBut ps j o k = true →
    ∀ i p, i ≠ j → ps[i]? = some p → p.1 + p.2 ≤ o ∨ o + k ≤ p.1
  | [], _, _, _, _, i, p, _, h => by simp at h
  | q :: ps, 0, o, k, ha, i, p, hi, h => by
    cases i with
    | zero => exact absurd rfl hi
    | succ i =>
      have := List.all_eq_true.mp ha p (List.mem_of_getElem? (by simpa using h))
      simpa using this
  | q :: ps, j + 1, o, k, ha, i, p, hi, h => by
    simp only [apartBut, Bool.and_eq_true] at ha
    cases i with
    | zero =>
      obtain rfl : q = p := by simpa using h
      simpa using ha.1
    | succ i => exact apartBut_get ha.2 i p (by omega) (by simpa using h)

/-- A write over the member `j`: its fact is the one of the new bytes, and
the others hold as they did. -/
theorem CellsS.put {cs : List Cell} {d : Array MByte} (h : CellsS cs d) {j : Nat} {c c' : Cell}
    (hj : cs[j]? = some c) {bs : Array MByte} (hc : c'.off = c.off ∧ c'.size = bs.size)
    (ha : apartBut (places cs) j c.off bs.size = true) (hn : c.off + bs.size ≤ d.size)
    (his : c'.is bs) : CellsS (cs.set j c') (write d c.off bs) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_set] at hi
  rw [List.getElem_set]
  split
  · rw [hc.1, hc.2, extract_write_same _ _ _ _ rfl hn]
    exact his
  · rename_i hij
    have := apartBut_get ha i (cs[i].off, cs[i].size) (by omega) (by simp [places, hi])
    rw [extract_write_other _ _ _ _ _ (by simpa using this)]
    exact h _ (List.getElem_mem hi)

theorem CellsS.get {cs : List Cell} {d : Array MByte} (h : CellsS cs d) {j : Nat} {c : Cell}
    (hj : cs[j]? = some c) : c.is (d.extract c.off (c.off + c.size)) :=
  h c (List.mem_of_getElem? hj)

/-- An allocation of talloc's under the block `par`, with no destructor. -/
def objS (par : Option Nat) (n : Nat) (cs : List Cell) : Block → Prop := fun blk =>
  blk.live = true ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.data.size = n ∧
    blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = par ∧ CellsS cs blk.data

/-- One that starts with the bytes `s`. -/
def txtS (par : Option Nat) (s : List Aeneas.Std.U8) : Block → Prop := fun blk =>
  blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = par ∧
    s.length ≤ blk.data.size ∧ ∀ i (h : i < s.length), blk.data[i]? = some (byte s[i])

theorem txtS.region {M : Mem} {i : Nat} {par : Option Nat} {s : List Aeneas.Std.U8} {blk : Block}
    (hb : M.blocks[i]? = some blk) (h : txtS par s blk) : Region M (.obj i 0) s := by
  obtain ⟨h1, -, -, -, h2, h3⟩ := h
  exact ⟨i, 0, blk, rfl, hb, h1, Int.le_refl _, by simpa using h2, fun j hj => by simpa using h3 j hj⟩

section
variable {M : Mem} {i : Nat} {par : Option Nat} {n : Nat} {cs : List Cell} {blk : Block}

theorem objS.access (hb : M.blocks[i]? = some blk) (h : objS par n cs blk) {o : Int} {k al : Nat}
    {w : Bool} (h0 : 0 ≤ o) (h1 : o + k ≤ n) (ha : al ≤ 1 ∨ o.toNat % al = 0 ∧ 16 % al = 0) :
    AccessOk M i o k al w := by
  obtain ⟨hl, hr, hal, hs, -⟩ := h
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, by rw [hs]; exact h1, fun _ => hr, by rw [hal]; exact ha⟩

theorem objS.add (hb : M.blocks[i]? = some blk) (h : objS par n cs blk) {o : Int}
    (h0 : 0 ≤ o) (h1 : o ≤ n) : (Ptr.add (.obj i 0) 1 o).run M = .ok (.obj i o, M) := by
  have := run_add (off := 0) (es := 1) (i := o) hb h.1 (by omega) (by rw [h.2.2.2.1]; omega)
  simpa using this

theorem objS.load {α : Type} [CVal α] (hb : M.blocks[i]? = some blk) (h : objS par n cs blk)
    {j o : Nat} {x : α} (hj : cs[j]? = some (valC o x)) (h1 : o + CVal.size α ≤ n)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    (Mem.load α (.obj i o)).run M = .ok (x, M) := by
  have hc := h.2.2.2.2.2.2.2.get hj
  exact run_load hb h.1 (by omega) (by rw [h.2.2.2.1]; exact_mod_cast h1)
    (by rw [h.2.2.1]; simpa using ha) (by simpa [valC] using hc)

theorem objS.field {α : Type} [CVal α] (hb : M.blocks[i]? = some blk) (h : objS par n cs blk)
    {j o : Nat} {x : α} (hj : cs[j]? = some (valC o x)) (h1 : o + CVal.size α ≤ n)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    FieldIs M (.obj i 0) o α x :=
  ⟨_, objS.add hb h (by omega) (by omega), objS.load hb h hj h1 ha⟩

end

/-- What a store into the member `j` leaves. -/
theorem objS.put {par : Option Nat} {n : Nat} {cs : List Cell} {blk : Block} (h : objS par n cs blk)
    {j : Nat} {c c' : Cell} (hj : cs[j]? = some c) {bs : Array MByte}
    (hc : c'.off = c.off ∧ c'.size = bs.size) (ha : apartBut (places cs) j c.off bs.size = true)
    (hn : c.off + bs.size ≤ n) (his : c'.is bs) :
    objS par n (cs.set j c') { blk with data := write blk.data c.off bs } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, (size_write _ _ _).trans h4, h5, h6, h7,
    h8.put hj hc ha (by rw [h4]; exact hn) his⟩

/-! ## From the facts of a struct's members, and back -/

section
variable {M : Mem} {b : Nat} {blk : Block}

/-- A member's fact, as one of the bytes of the block. -/
theorem valC_of_field {α : Type} [CVal α] {o : Nat} {x : α} (hb : M.blocks[b]? = some blk)
    (h : FieldIs M (.obj b 0) o α x) :
    (valC o x).is (blk.data.extract (valC o x).off ((valC o x).off + (valC o x).size)) := by
  have h1 := ((fieldIs_obj_iff M b 0 o x).mp h).2
  rw [run_load_if] at h1
  split at h1
  · have hbytes : bytesAt M b (0 + (o : Int)) (CVal.size α) = blk.data.extract o (o + CVal.size α) := by
      unfold bytesAt blockOf
      rw [hb]
      simp
    rw [hbytes] at h1
    show CVal.decode (blk.data.extract o (o + CVal.size α)) = .ok x
    split at h1
    · rename_i v hv
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      rw [hv, h1.1]
    · cases h1
  · cases h1

/-- The byte bit-fields are in. -/
theorem bitsC_of_bits {o s n : Nat} (hs : s < 8) (hb : M.blocks[b]? = some blk)
    (h : BitsAre M (.obj b 0) o s 1 n) :
    ∃ y, (bitsC o y).is (blk.data.extract o (o + 1)) := by
  obtain ⟨q, hq, hl⟩ := h
  rw [run_add_if] at hq
  split at hq
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, -⟩ := hq
    obtain ⟨y, hy⟩ := byteDef_of_loadBits (by unfold Mem.bitBytes; omega) hl
    refine ⟨y, ?_⟩
    unfold bytesAt blockOf at hy
    rw [hb] at hy
    simpa [bitsC] using hy
  · cases hq

theorem objS.bits_iff {par : Option Nat} {n : Nat} {cs : List Cell} (hb : M.blocks[b]? = some blk)
    (h : objS par n cs blk) {j o : Nat} {y : UInt8} (hj : cs[j]? = some (bitsC o y))
    (h1 : o + 1 ≤ n) {s k : Nat} (hs : s < 8) :
    BitsAre M (.obj b 0) o s 1 k ↔ (y.toNat >>> s) % 2 = k := by
  have hy : bytesAt M b o 1 = #[.byte y] := by
    have := h.2.2.2.2.2.2.2.get hj
    unfold bytesAt blockOf
    rw [hb]
    simpa [bitsC] using this
  have hrun : (Mem.loadBits (.obj b o) s 1).run M = .ok ((y.toNat >>> s) % 2, M) := by
    rw [run_loadBits_one M b o s 1 (by unfold Mem.bitBytes; omega) _ hy
      (h.access hb (by omega) (by exact_mod_cast h1) (.inl (Nat.le_refl 1)))]
    rfl
  constructor
  · rintro ⟨q, hq, hl⟩
    rw [h.add hb (by omega) (by omega)] at hq
    cases hq
    rw [hrun] at hl
    exact congrArg Prod.fst (Except.ok.inj hl)
  · rintro rfl
    exact ⟨_, h.add hb (by omega) (by omega), hrun⟩

end

end Equiv
