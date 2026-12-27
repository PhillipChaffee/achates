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

/-- A fact of the offsets of the texts stored so far. -/
theorem offsets {ts : List (Nat × Text)} {P : Nat → Prop} (h : ∀ o ∈ ts.map (·.1), P o) :
    ∀ o t, (o, t) ∈ ts → P o := fun _ _ ht => h _ (List.mem_map_of_mem (f := (·.1)) ht)

/-- What `col_dup`'s own theorem says, of a function `cd`. -/
def DupSpec (cd : Nat → Ptr → Ptr → Achates.M Ptr) : Prop :=
  ∀ (m : Mem) (ctx : Ptr), TallocParent m ctx → ∀ (src : Ptr) (s : Slice Aeneas.Std.U8), IsCStr m src s →
    s.length < allocBound → Equal (fun r m' y => Grown m m' ctx ∧ IsCStr m' r y.slice)
      (fun fuel => cd fuel ctx src) m (rmpv_stream.cookies.col_dup s)

/-- The text of a column, inside the file's bytes. -/
theorem _root_.Equiv.IsCStr.from_ {data s : Slice Aeneas.Std.U8} (h : IsCStr M (.obj d 0) data) {i : Nat}
    (hi : i ≤ data.length) (hs : s.val = data.val.drop i) : IsCStr M (.obj d (i : Int)) s := by
  have h1 := Loop.region_drop h i (by rw [List.length_append]; exact Nat.le_trans hi (Nat.le_add_right _ _))
  rw [List.drop_append_of_le_length hi, Int.zero_add] at h1
  unfold IsCStr
  rw [hs]
  exact h1

/-- `new->x = col_dup (new, cols[i])`, once the column is read. -/
theorem _root_.Equiv.Sim.cookie_col {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {k : Nat → Unit → Achates.M α}
    {r : Aeneas.Std.Result γ} {cc : Nat} {ts : List (Nat × Text)} {data s : Slice Aeneas.Std.U8}
    (hS : St (Making par m n d data.val p l cc ts none) m.blocks.size fr M) (hn : fr.length = n)
    {cd : Nat → Ptr → Ptr → Achates.M Ptr} (hd : DupSpec cd) {i : Nat} (hi : i ≤ data.length)
    (hs : s.val = data.val.drop i) (hsm : data.length < allocBound) {t : Text}
    (ht : rmpv_stream.cookies.col_dup s = .ok t) (o : Nat)
    (hdup : ∀ f, Dups (cd f (.obj cc 0) (.obj d (i : Int))))
    (hm : FuelMono fun f => cd f (.obj cc 0) (.obj d (i : Int)))
    (ho : o + 8 ≤ 48) (ha : o % 8 = 0) (hts : ∀ o' ∈ ts.map (·.1), o' + 8 ≤ o ∨ o + 8 ≤ o')
    (hk : ∀ M', St (Making par m n d data.val p l cc ((o, t) :: ts) none) m.blocks.size fr M' →
      Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => cd f (.obj cc 0) (.obj d (i : Int)) >>= fun x =>
      Mem.store (.obj cc ((o : Nat) : Int)) x >>= k f) M r := by
  have hsl : s.length < allocBound := by
    have : s.length = s.val.length := rfl
    rw [this, hs, List.length_drop]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsm
  refine Sim.call_ok ((hd M _ hS.cookie_parent _ s (IsCStr.from_ hS.world.upto.data hi hs) hsl).dups hdup) hm ht ?_
  rintro x M' ⟨⟨hG, hx⟩, hnew⟩
  obtain ⟨hS1, hT⟩ := hS.cookie_text hn hG hx hnew
  obtain ⟨M2, h2, hS2⟩ := hS1.cookie_put hn hT ho ha (offsets hts) rfl
  exact Sim.step h2 (hk M2 hS2)

/-- What the function returns where the file was not read: no cookies. -/
theorem none_read {ctx : Ptr} (hU : Unchanged m M') : TwoDeep m M' ctx ∧
    ListAt M' m.blocks.size M'.blocks.size .null (Aeneas.Std.alloc.vec.Vec.new Cookie).val.reverse ∧
      size (Aeneas.Std.alloc.vec.Vec.new Cookie).val ≤ 7000000 := by
  have h : (Aeneas.Std.alloc.vec.Vec.new Cookie).val = [] := by simp
  rw [h]
  refine ⟨⟨hU.1, fun i hi => (Loop.unchanged_get hU (Array.getElem?_eq_getElem hi)).trans (Array.getElem?_eq_getElem hi).symm, fun i blk h1 h2 hb hl => ?_⟩,
    rfl, Nat.zero_le _⟩
  rw [dead_past hU i blk h1 h2 hb] at hl
  cases hl

/-- `*p` in the file's bytes. -/
theorem Upto.char {hi : Nat} {data : Slice Aeneas.Std.U8} (h : Upto par m n d data.val hi p l M) {i : Nat}
    (hq : i ≤ data.length) :
    (Mem.load I8 (.obj d (i : Int))).run M = .ok (Loop.cI8 (Loop.cat data.val i), M) := by
  have := Loop.walk_load h.data (fun _ _ => rfl) i hq
  rwa [Int.zero_add] at this

/-- The locals of `load_cookies_from` between two lines: of them only the
place in the file holds anything still needed. -/
def places (d q : Nat) : List Slot :=
  [rawS 16 8, valS Ptr (some (.obj d (q : Int))), rawS 56 8, rawS 8 8, rawS 16 8]

/-- A state of the five locals with that place. -/
theorem _root_.Equiv.St.at_place {W : Mem → Prop} {k q : Nat} {Q0 Q2 Q3 Q4 : Array MByte → Prop}
    (hS : St W k [slotS 16 8 Q0, valS Ptr (some (.obj d (q : Int))), slotS 56 8 Q2, slotS 8 8 Q3, slotS 16 8 Q4] M) :
    St W k (places d q) M :=
  (((hS.forget (j := 0) rfl).forget (j := 2) rfl).forget (j := 3) rfl).forget (j := 4) rfl

end

theorem dup_short {s : Slice Aeneas.Std.U8} {l : List Aeneas.Std.U8} {p : Nat} (hs : s.val = l.drop p) {v : Text}
    (h : rmpv_stream.cookies.col_dup s = .ok v) : v.val.length ≤ run l p := by
  obtain ⟨v', h1, h2⟩ := dup_ok s
  obtain rfl := Aeneas.Std.Result.ok_injective (h.symm.trans h1)
  rwa [run_drop hs] at h2

theorem chained_le {l : List Aeneas.Std.U8} {y : Aeneas.Std.Array Usize 7#usize} (h : Chained l y 1) :
    ∀ k i, i + k = 6 → at_ y i + k ≤ at_ y 6 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 6 := by omega
    exact Nat.le_refl _
  | succ k ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    have h2 := h (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at h2
    omega

/-- A line that is a cookie, whole: `after_found` with the place after it. -/
theorem line_found {data : Slice Aeneas.Std.U8} {list : Aeneas.Std.alloc.vec.Vec Cookie} {p q : Usize}
    {y : Aeneas.Std.Array Usize 7#usize} (hp : p.val ≤ data.length) (hF : Fits data.val p.val list.val)
    (hlen : data.length ≤ 1000000) (h : rmpv_stream.cookies.parse_line data p zeros = .ok (1#i32, q, y)) :
    ∃ (c : Cookie) (list' : Aeneas.Std.alloc.vec.Vec Cookie) (s0 s2 s5 s6 : Slice Aeneas.Std.U8),
      (s0.val = data.val.drop (at_ y 0) ∧ s2.val = data.val.drop (at_ y 2) ∧
        s5.val = data.val.drop (at_ y 5) ∧ s6.val = data.val.drop (at_ y 6)) ∧
      (rmpv_stream.cookies.col_dup s5 = .ok c.name ∧ rmpv_stream.cookies.col_dup s6 = .ok c.value ∧
        rmpv_stream.cookies.col_dup s2 = .ok c.path ∧ rmpv_stream.cookies.col_dup s0 = .ok c.domain) ∧
      c.secure = flagged (Loop.cat data.val (at_ y 3)) ∧ list'.val.reverse = c :: list.val.reverse ∧
      after data list (1#i32, q, y) = rmpv_stream.cookies.load_cookies_from_data_loop data q list' ∧
      (∀ i, i < 7 → at_ y i ≤ data.length) ∧ q.val ≤ data.length ∧ Fits data.val q.val list'.val ∧ p.val < q.val := by
  obtain ⟨hq, h2⟩ := line_ok hp h
  rcases h2 with ⟨e, -⟩ | ⟨-, h6, hch, h0⟩
  · exact absurd e (by decide)
  have hle := chained_le hch
  have hall : ∀ i, i < 7 → at_ y i ≤ data.length := fun i hi => by
    have := hle (6 - i) i (by omega)
    omega
  have hsz := size_len list.val
  have hd := hF.done hp
  have hdl : data.val.length = data.length := rfl
  obtain ⟨c, list', s0, s2, s5, s6, hs, d5, d6, d2, d0, hsec, hl, ha⟩ := after_found (q := q) (list := list) hall (by
    show _ < 2 ^ 20
    omega)
  refine ⟨c, list', s0, s2, s5, s6, hs, ⟨d5, d6, d2, d0⟩, hsec, by rw [hl, List.reverse_append]; rfl, ha, hall, hq, ?_, ?_⟩
  · rw [h6, hl]
    exact hF.push hch h0 (dup_short hs.2.2.1 d5) (dup_short hs.2.2.2 d6) (dup_short hs.2.1 d2) (dup_short hs.1 d0)
  · have := hle 6 0 rfl
    omega

/-- A line that is none. -/
theorem line_skipped {data : Slice Aeneas.Std.U8} {list : Aeneas.Std.alloc.vec.Vec Cookie} {p q : Usize}
    {y : Aeneas.Std.Array Usize 7#usize} (hp : p.val ≤ data.length) (hF : Fits data.val p.val list.val)
    (hne : Loop.cat data.val p.val ≠ 0#u8)
    (h : rmpv_stream.cookies.parse_line data p zeros = .ok (0#i32, q, y)) :
    q.val ≤ data.length ∧ Fits data.val q.val list.val ∧ p.val < q.val := by
  obtain ⟨hq, h2⟩ := line_ok hp h
  rcases h2 with ⟨-, h3, h4⟩ | ⟨e, -⟩
  · exact ⟨hq, hF.skip h3, h4 hne⟩
  · exact absurd e (by decide)

theorem i32_zero {r : I32} (h : 0#i32 = i32 r) : r = 0 := by
  have := congrArg Aeneas.Std.IScalar.bv h
  cases r
  exact congrArg _ this.symm

theorem i32_one {r : I32} (h : 1#i32 = i32 r) : r = 1 := by
  have := congrArg Aeneas.Std.IScalar.bv h
  cases r
  exact congrArg _ this.symm

/-- `(*cols[3] == 'T') || (*cols[3] == 't')`, where the first is so. -/
theorem flag_first {x : Aeneas.Std.U8} (h : (SInt.toS 32 (Loop.cI8 x) == (116 : I32)) = true) :
    i32 (SInt.ofBool 32 true) = flagged x := by
  rw [beq_iff_eq, show (SInt.toS 32 (Loop.cI8 x) = (116 : I32)) = (x.val = 116) from Loop.toS_cI8_eq x 116 (by decide)] at h
  have : x = 116#u8 := by
    rw [Aeneas.Std.UScalar.eq_equiv]
    exact h
  rw [this]
  rfl

theorem flag_second {x : Aeneas.Std.U8} (h : ¬ (SInt.toS 32 (Loop.cI8 x) == (116 : I32)) = true) :
    i32 (SInt.ofBool 32 (SInt.toS 32 (Loop.cI8 x) == (84 : I32))) = flagged x := by
  have e1 : (SInt.toS 32 (Loop.cI8 x) = (116 : I32)) = (x.val = 116) := Loop.toS_cI8_eq x 116 (by decide)
  have e2 : (SInt.toS 32 (Loop.cI8 x) = (84 : I32)) = (x.val = 84) := Loop.toS_cI8_eq x 84 (by decide)
  rw [beq_iff_eq, e1] at h
  have h1 : ¬ x = 116#u8 := fun he => h (by rw [he]; rfl)
  unfold flagged
  by_cases h2 : x = 84#u8
  · rw [if_pos (.inr h2), beq_iff_eq.mpr (e2.mpr (by rw [h2]; rfl))]
    rfl
  · rw [if_neg fun h => h.elim h1 h2, beq_eq_false_iff_ne.mpr fun h => h2 (by
      rw [Aeneas.Std.UScalar.eq_equiv]
      exact e2.mp h)]
    rfl

end Cookies

end Equiv
