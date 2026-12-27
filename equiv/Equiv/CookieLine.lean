import Equiv.CookieFile
import Equiv.Columns
import Equiv.SimLog
import Equiv.TreeCall

/-!
A line of the cookie file inside `load_cookies_from`: what `parse_line`
leaves in the caller's two locals, the place in the file and the seven
columns, as one state of the function's frame (`colsS`). `parse_line`'s
theorem says for each column that C wrote it or that the port gives back
the number it was given; the port gives the same answer whatever numbers it
is given, so two uses of the theorem, with different ones, say that C wrote
each column of a line that is a cookie.
-/

namespace Equiv
open Achates

namespace Cookies
open Aeneas.Std (Usize Slice)

/-- The seven columns: each is as far into the file's bytes in block `d` as
the port's number says. -/
def colsS (d : Nat) (y : Aeneas.Std.Array Usize 7#usize) : Slot :=
  slotS 56 8 fun x => ∀ i, i < 7 →
    CVal.decode (α := Ptr) (x.extract (8 * i) (8 * i + 8)) = .ok (.obj d ((at_ y i : Nat) : Int))

/-- Numbers other than those the port's loop starts from. -/
def ones : Aeneas.Std.Array Usize 7#usize := Aeneas.Std.Array.make 7#usize [
  1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize, 1#usize]

section
variable {par : Option Nat} {m M M' : Mem} {n d : Nat} {v : List Aeneas.Std.U8} {p : Ptr} {l : List Cookie}
  {fr : List Slot}

/-- The state after a call that wrote nothing but the locals `a` and `b`. -/
theorem _root_.Equiv.St.wrote_two (hS : St (Loaded par m n d v p l) m.blocks.size fr M) (hn : fr.length = n)
    {a b k1 k2 : Nat} (ha : a < n) (hb : b < n)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + a) 0, k1), (.obj (m.blocks.size + b) 0, k2)]) :
    (∀ i, i ≠ m.blocks.size + a → i ≠ m.blocks.size + b → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) ∧
      ∀ (s s' : Slot), (∀ blk, M'.blocks[m.blocks.size + a]? = some blk → s blk) →
        (∀ blk, M'.blocks[m.blocks.size + b]? = some blk → s' blk) →
        St (Loaded par m n d v p l) m.blocks.size ((fr.set a s).set b s') M' := by
  have hsame : ∀ i, i ≠ m.blocks.size + a → i ≠ m.blocks.size + b → i < M.blocks.size →
      M'.blocks[i]? = M.blocks[i]? := fun i h1 h2 hi => by
    obtain ⟨blk, h3, h4, h5, h6⟩ := hU.2.1 i hi
    rw [h3, Array.getElem?_eq_getElem hi, ← h4]
    congr 1
    rw [show M.blocks[i].data = blk.data from (Array.ext_getElem? fun j => h6 j fun r hr => ?_).symm]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact .inl (by omega)
  have hW : Upto par m n d v M.blocks.size p l M := hS.world
  have h1 := hW.lo
  have h2 := hW.under
  refine ⟨hsame, fun s s' hs hs' => ⟨?_, fun j t hj => ?_, fun M1 j f hj _ hW => ?_⟩⟩
  · exact hW.keep hU.1 (Nat.le_refl _) (fun i hi hlt => hsame i (by omega) (by omega) hlt)
      fun i blk g1 g2 hb => by
        have h := hU.2.2 i g2 g1
        rw [Array.getElem?_eq_getElem g2] at hb
        cases hb
        exact h
  · have hjl := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_set] at hjl
    have hlt : m.blocks.size + j < M'.blocks.size := by
      have := hU.1
      omega
    by_cases e2 : b = j
    · subst e2
      rw [List.getElem?_set_self (by simpa using hjl)] at hj
      cases hj
      exact ⟨_, Array.getElem?_eq_getElem hlt, hs' _ (Array.getElem?_eq_getElem hlt)⟩
    · rw [List.getElem?_set_ne e2] at hj
      by_cases e1 : a = j
      · subst e1
        rw [List.getElem?_set_self hjl] at hj
        cases hj
        exact ⟨_, Array.getElem?_eq_getElem hlt, hs _ (Array.getElem?_eq_getElem hlt)⟩
      · rw [List.getElem?_set_ne e1] at hj
        obtain ⟨blk, g1, g2⟩ := hS.slots j t hj
        exact ⟨blk, (hsame _ (by omega) (by omega) (by omega)).trans g1, g2⟩
  · exact hW.modify (by simpa [hn] using hj) f

/-- What stays of a local a callee wrote through a pointer to it. -/
theorem slot_kept {k j N al : Nat} {Q Q' : Array MByte → Prop} (hS : St (Loaded par m n d v p l) k fr M)
    (hj : fr[j]? = some (slotS N al Q)) {rs : List (Ptr × Nat)} (hU : UnchangedIn M M' rs)
    (h : ∀ blk, M'.blocks[k + j]? = some blk → blk.live = true → blk.align = al → blk.data.size = N → Q' blk.data) :
    ∀ blk, M'.blocks[k + j]? = some blk → slotS N al Q' blk := by
  intro blk hb
  obtain ⟨blk0, h0, h1, h2, h3, h4, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp h0
  obtain ⟨blk', g1, g2, g3, -⟩ := hU.2.1 _ hlt
  rw [hb] at g1
  cases g1
  have e1 : blk.live = true := by rw [← h1, ← g2]
  have e2 : blk.readonly = false := by rw [← h2, ← g2]
  have e3 : blk.align = al := by rw [← h3, ← g2]
  exact ⟨e1, e2, e3, g3.trans h4, h blk hb e1 e3 (g3.trans h4)⟩

/-- What `parse_line`'s own theorem says, of a function `c`. -/
def LineSpec (c : Nat → Ptr → Ptr → Achates.M I32) : Prop :=
  ∀ (m : Mem) (ptr : Ptr) (b : Nat) (o : Int) (s : Slice Aeneas.Std.U8) (pos : Usize),
    IsCStr m (.obj b o) s → pos.val ≤ s.length → s.length < Usize.max →
    FieldIs m ptr 0 Ptr (.obj b (o + (pos.val : Int))) → ∀ (cols : Ptr) (x : Aeneas.Std.Array Usize 7#usize),
    PtrSlots m cols 7 → ApartAt ptr 8 cols 56 → ApartAt cols 56 (.obj b o) (s.length + 1) →
    Equal (fun r m' y => UnchangedIn m m' [(ptr, 8), (cols, 56)] ∧ y.1 = i32 r ∧
      FieldIs m' ptr 0 Ptr (.obj b (o + (y.2.1.val : Int))) ∧ ColumnsAre m m' cols b o x.val y.2.2.val)
      (fun fuel => c fuel ptr cols) m (rmpv_stream.cookies.parse_line s pos x)

theorem at_get {x : Aeneas.Std.Array Usize 7#usize} {i : Nat} (hi : i < 7) :
    ∃ u : Usize, x.val[i]? = some u ∧ u.val = at_ x i := by
  have hl : x.val.length = 7 := x.property
  refine ⟨x.val[i], List.getElem?_eq_getElem (by omega), ?_⟩
  unfold at_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem at_zeros {i : Nat} (hi : i < 7) : at_ zeros i = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem at_ones {i : Nat} (hi : i < 7) : at_ ones i = 1 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem chained_same {s : List Aeneas.Std.U8} {y z : Aeneas.Std.Array Usize 7#usize} (hy : Chained s y 1)
    (hz : Chained s z 1) (h0 : at_ y 0 = at_ z 0) : ∀ i, i < 7 → at_ y i = at_ z i := by
  intro i
  induction i with
  | zero => exact fun _ => h0
  | succ i ih =>
    intro hi
    rw [hy (i + 1) (by omega) hi, hz (i + 1) (by omega) hi, Nat.add_sub_cancel, ih (by omega)]

/-- `parse_line (&ptr, cols)` in the function's frame. -/
theorem _root_.Equiv.St.line {data : Slice Aeneas.Std.U8}
    (hS : St (Loaded par m n d data.val p l) m.blocks.size fr M) (hn : fr.length = n)
    {c : Nat → Ptr → Ptr → Achates.M I32} (hc : LineSpec c) {a b : Nat} (hab : a ≠ b) {pos : Usize}
    (hpos : pos.val ≤ data.length) (hlen : data.length < Usize.max)
    (ha : fr[a]? = some (valS Ptr (some (.obj d (pos.val : Int))))) (hb : fr[b]? = some (rawS 56 8)) :
    Equal (fun r m' y => y.1 = i32 r ∧
        (y.1 = 0#i32 ∧ St (Loaded par m n d data.val p l) m.blocks.size
            ((fr.set a (valS Ptr (some (.obj d (y.2.1.val : Int))))).set b (rawS 56 8)) m' ∨
          y.1 = 1#i32 ∧ St (Loaded par m n d data.val p l) m.blocks.size
            ((fr.set a (valS Ptr (some (.obj d (y.2.1.val : Int))))).set b (colsS d y.2.2)) m'))
      (fun f => c f (.obj (m.blocks.size + a) 0) (.obj (m.blocks.size + b) 0)) M
      (rmpv_stream.cookies.parse_line data pos zeros) := by
  have hW : Upto par m n d data.val M.blocks.size p l M := hS.world
  have h1 := hW.lo
  have han : a < n := hn ▸ (List.getElem?_eq_some_iff.mp ha).1
  have hbn : b < n := hn ▸ (List.getElem?_eq_some_iff.mp hb).1
  have hF : FieldIs M (.obj (m.blocks.size + a) 0) 0 Ptr (.obj d (0 + (pos.val : Int))) := by
    rw [Int.zero_add]
    obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ ha
    exact fieldIs_zero.mpr ⟨by rw [run_add hb hl (by omega) (by omega)]; rfl, hS.load_val ha⟩
  have hP : PtrSlots M (.obj (m.blocks.size + b) 0) 7 :=
    ⟨_, _, rfl, hS.access hb (Int.le_refl _) (by decide) (.inr ⟨rfl, rfl⟩)⟩
  have hA : ApartAt (.obj (m.blocks.size + a) 0) 8 (.obj (m.blocks.size + b) 0) 56 := .inl (by omega)
  have hB : ApartAt (.obj (m.blocks.size + b) 0) 56 (.obj d 0) (data.length + 1) := .inl (by omega)
  have hz := hc M _ d 0 data pos hW.data hpos hlen hF _ zeros hP hA hB
  have ho := hc M _ d 0 data pos hW.data hpos hlen hF _ ones hP hA hB
  refine Tree.equal_imp ?_ (hz.also ho)
  rintro r M' y hy ⟨⟨hU, e1, hp, hC⟩, y', hy', -, e2, -, hC'⟩
  refine ⟨e1, ?_⟩
  obtain ⟨r0, q, z⟩ := y
  obtain ⟨r1, q', z'⟩ := y'
  simp only at e1 e2 hp hC hC' ⊢
  obtain rfl : r0 = r1 := e1.trans e2.symm
  obtain ⟨-, hst⟩ := hS.wrote_two hn han hbn hU
  have hs1 := slot_kept (Q' := fun x => ∀ w, some (Ptr.obj d (q.val : Int)) = some w → CVal.decode x = .ok w) hS ha hU
    fun blk g1 g2 g3 g4 w hw => by
      cases hw
      obtain ⟨blk', f1, -, -, -, -, f6⟩ := Tree.fieldIs_blk.mp hp
      rw [g1] at f1
      cases f1
      rw [Int.zero_add, Int.zero_add] at f6
      rw [Int.toNat_zero, Nat.zero_add, extract_all _ _ g4] at f6
      exact f6
  rcases (line_ok hpos hy).2 with ⟨e, -⟩ | ⟨e, -, hch, h0⟩
  · exact .inl ⟨e, hst _ _ hs1 (slot_kept hS hb hU fun _ _ _ _ _ => trivial)⟩
  · refine .inr ⟨e, hst _ _ hs1 (slot_kept hS hb hU fun blk g1 g2 g3 g4 i hi => ?_)⟩
    have hz' : ∀ i, i < 7 → at_ z i = at_ z' i := by
      rcases (line_ok hpos hy').2 with ⟨e', -⟩ | ⟨-, -, hch', h0'⟩
      · rw [e] at e'
        cases e'
      · exact chained_same hch hch' (h0.trans h0'.symm)
    have hF : FieldIs M' (.obj (m.blocks.size + b) 0) ((8 * i : Nat) : Int) Ptr (.obj d (0 + ((at_ z i : Nat) : Int))) := by
      obtain ⟨u, hu, hu'⟩ := at_get (x := zeros) hi
      obtain ⟨w, hw, hw'⟩ := at_get (x := z) hi
      obtain ⟨u1, hu1, hu1'⟩ := at_get (x := ones) hi
      obtain ⟨w1, hw1, hw1'⟩ := at_get (x := z') hi
      rcases hC i u w hu hw with h | ⟨h, -⟩
      · rw [← hw']
        exact h
      · rcases hC' i u1 w1 hu1 hw1 with h' | ⟨h', -⟩
        · rw [hz' i hi, ← hw1']
          exact h'
        · subst h h'
          have := hz' i hi
          rw [at_zeros hi] at hu'
          rw [at_ones hi] at hu1'
          omega
    obtain ⟨blk', f1, -, -, -, -, f6⟩ := Tree.fieldIs_blk.mp hF
    rw [g1] at f1
    cases f1
    rw [Int.zero_add, Int.zero_add] at f6
    exact f6

/-- `cols[i]`, a pointer to a column. -/
theorem _root_.Equiv.St.column {W : Mem → Prop} {k j : Nat} {y : Aeneas.Std.Array Usize 7#usize} (hS : St W k fr M)
    (hj : fr[j]? = some (colsS d y)) {i : Nat} (hi : i < 7) :
    (Ptr.add (.obj (k + j) 0) 8 ((i : Nat) : Int)).run M = .ok (.obj (k + j) ((8 * i : Nat) : Int), M) ∧
      (Mem.load Ptr (.obj (k + j) ((8 * i : Nat) : Int))).run M = .ok (.obj d ((at_ y i : Nat) : Int), M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  refine ⟨?_, hS.load hj (Int.natCast_nonneg _) ?_ (.inr ⟨?_, rfl⟩) fun x _ hx => hx i hi⟩
  · rw [run_add hb hl (by omega) (by rw [hsz]; omega)]
    simp only [Int.zero_add, Nat.cast_mul]
    rw [Int.mul_comm]
  · show ((8 * i : Nat) : Int) + ((8 : Nat) : Int) ≤ ((56 : Nat) : Int)
    omega
  · show (8 * i) % 8 = 0
    omega

end

end Cookies

end Equiv
