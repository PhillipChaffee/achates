import StreamRec
import Equiv.SimColumns
import Equiv.LavfPort
import Equiv.PrintPort
import Equiv.SanitizeLen
import Equiv.SimCopy
import Equiv.SimTags

/-!
# The port of `cookies.c`: where the columns are, and how long the text is

`load_cookies_from` cuts a file of at most 1000000 bytes into cookies, and
`cookies_lavf` writes them out as one text. The C model has no allocation
of 2^26 bytes or more, so the C side's theorem needs that the text is
shorter, which is a fact about the port's loop:

* `run l p`: how many bytes from place `p` on belong to its column;
* `line_ok`: `parse_line` that finds a cookie leaves each column's start
  one past the tab that ends the column before it, and its place at the
  last column; one that finds none still moves on;
* `load_len`: so the cookies' text is at most 7 bytes for each byte of the
  file. A line's last column is looked at again as the first of the next
  line, so it is counted from the next place on.
-/

namespace Equiv.Cookies
open Aeneas.Std rmpv_stream

abbrev Cookie := cookies.CookieListType

/-- The byte goes on a column. -/
abbrev Above (c : U8) : Prop := UScalar.hcast .I8 c > 31#i8

/-- How many bytes from place `p` on belong to the column there. -/
def run (l : List U8) (p : Nat) : Nat := ((l.drop p).takeWhile fun c => decide (Above c)).length

theorem run_le (l : List U8) (p : Nat) : run l p ≤ l.length - p := by
  have := (List.takeWhile_prefix (fun c => decide (Above c)) (l := l.drop p)).length_le
  rw [List.length_drop] at this
  exact this

theorem cat_lt {l : List U8} {p : Nat} (hp : p < l.length) : Loop.cat l p = l[p] := by
  unfold Loop.cat
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  rfl

theorem run_step {l : List U8} {p : Nat} (h : Above (Loop.cat l p)) : run l p = run l (p + 1) + 1 := by
  have hp := above_lt h
  unfold run
  rw [List.drop_eq_getElem_cons hp, List.takeWhile_cons_of_pos, List.length_cons]
  rw [cat_lt hp] at h
  exact decide_eq_true h

theorem run_stop {l : List U8} {p : Nat} (h : ¬ Above (Loop.cat l p)) : run l p = 0 := by
  unfold run
  by_cases hp : p < l.length
  · rw [List.drop_eq_getElem_cons hp, List.takeWhile_cons_of_neg, List.length_nil]
    rw [cat_lt hp] at h
    exact fun hc => h (of_decide_eq_true hc)
  · rw [List.drop_of_length_le (by omega)]
    rfl

theorem cstr_at_eq (s : Slice U8) (i : Usize) :
    rmpv_stream.rmpv_misc.clib.cstr_at s i = .ok (Loop.cat s.val i.val) := by
  rw [show @rmpv_stream.rmpv_misc.clib.cstr_at = @rmpv_misc.clib.cstr_at by with_unfolding_all rfl]
  exact Loop.cstr_at_eq s i

theorem above_eq (c : U8) : cookies.above_31 c = .ok (decide (Above c)) := by
  unfold cookies.above_31 Aeneas.Std.lift
  exact Aeneas.Std.bind_ok _ _

theorem add_ok {a b c : Usize} (h : (a + b : Result Usize) = .ok c) : c.val = a.val + b.val :=
  Equiv.SanitizeLen.add_ok h

theorem skip_ok {s : Slice U8} : ∀ (n : Nat) (p q : Usize), s.length - p.val ≤ n →
    cookies.skip_column_loop s p = .ok q →
    q.val = p.val + run s.val p.val ∧ ¬ Above (Loop.cat s.val q.val) := by
  intro n
  induction n with
  | zero =>
    intro p q hn h
    have hp : ¬ Above (Loop.cat s.val p.val) := fun h => by
      have := above_lt h
      have : s.val.length = s.length := rfl
      omega
    rw [cookies.skip_column_loop.eq_def, cstr_at_eq, bind_ok, above_eq, bind_ok,
      if_neg (by simpa using hp)] at h
    cases Result.ok_injective h
    exact ⟨by rw [run_stop hp]; rfl, hp⟩
  | succ n ih =>
    intro p q hn h
    rw [cookies.skip_column_loop.eq_def, cstr_at_eq, bind_ok, above_eq, bind_ok] at h
    by_cases hp : Above (Loop.cat s.val p.val)
    · rw [if_pos (by simpa using hp)] at h
      obtain ⟨p1, h1, h⟩ := Equiv.bind_eq_ok h
      have e := add_ok h1
      have e1 : (1#usize : Usize).val = 1 := rfl
      obtain ⟨h2, h3⟩ := ih p1 q (by omega) h
      refine ⟨?_, h3⟩
      rw [run_step hp, h2, e, e1]
      omega
    · rw [if_neg (by simpa using hp)] at h
      cases Result.ok_injective h
      exact ⟨by rw [run_stop hp]; rfl, hp⟩

/-! ## A line -/

/-- Entry `i` of the port's array of columns. -/
def at_ (c : Array Usize 7#usize) (i : Nat) : Nat := (c.val.getD i 0#usize).val

theorem at_set (c : Array Usize 7#usize) {i : Usize} (hi : i.val < 7) (p : Usize) (j : Nat) :
    at_ (c.set i p) j = if i.val = j then p.val else at_ c j := by
  have hl : c.val.length = 7 := c.property
  unfold at_
  rw [show (c.set i p).val = c.val.set i.val p from Aeneas.Std.Array.set_val_eq .., List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i.val = j
  · rw [if_pos h, if_pos h, if_pos (by omega)]
    rfl
  · rw [if_neg h, if_neg h]

/-- Each column from `c` on starts one past the tab that ends the one
before it. -/
def Chained (l : List U8) (y : Array Usize 7#usize) (c : Nat) : Prop :=
  ∀ i, c ≤ i → i < 7 → at_ y i = at_ y (i - 1) + run l (at_ y (i - 1)) + 1

theorem line_loop {s : Slice U8} : ∀ (n : Nat) (p : Usize) (x : Array Usize 7#usize) (c : Usize)
    (r : I32) (q : Usize) (y : Array Usize 7#usize), 7 - c.val ≤ n → 1 ≤ c.val → c.val ≤ 7 →
    p.val ≤ s.length → at_ x (c.val - 1) = p.val →
    cookies.parse_line_loop s p x c = .ok (r, q, y) → q.val ≤ s.length ∧
      (r = 0#i32 ∧ p.val + run s.val p.val ≤ q.val ∧ (Loop.cat s.val p.val ≠ 0#u8 → p.val < q.val) ∨
        r = 1#i32 ∧ q.val = at_ y 6 ∧ Chained s.val y c.val ∧ ∀ i, i < c.val → at_ y i = at_ x i) := by
  have hc7 : (7#usize : Usize).val = 7 := rfl
  have h1u : (1#usize : Usize).val = 1 := rfl
  intro n
  induction n with
  | zero =>
    intro p x c r q y hn h1 h7 hp hx h
    rw [cookies.parse_line_loop.eq_def, if_neg (show ¬ c < 7#usize from fun hh => by
      have hh : c.val < 7 := hh
      omega)] at h
    cases Result.ok_injective h
    refine ⟨hp, .inr ⟨rfl, ?_, fun i h2 h3 => by omega, fun _ _ => rfl⟩⟩
    rw [← hx]
    congr 1
    omega
  | succ n ih =>
    intro p x c r q y hn h1 h7 hp hx h
    by_cases hc : c.val < 7
    · rw [cookies.parse_line_loop.eq_def, if_pos (show c < 7#usize from hc)] at h
      obtain ⟨p1, h2, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨e1, e2⟩ := skip_ok _ _ _ (Nat.le_refl _) h2
      have hr := run_le s.val p.val
      have hsl : s.val.length = s.length := rfl
      rw [cstr_at_eq, bind_ok] at h
      by_cases hz : Loop.cat s.val p1.val = 0#u8
      · rw [if_pos hz] at h
        cases Result.ok_injective h
        refine ⟨by omega, .inl ⟨rfl, by omega, fun hne => ?_⟩⟩
        by_contra h_ge
        rw [show q.val = p.val by omega] at hz
        exact hne hz
      · rw [if_neg hz] at h
        have hlt := Loop.cat_lt_of_ne hz
        obtain ⟨p2, h3, h⟩ := Equiv.bind_eq_ok h
        have e3 := add_ok h3
        rw [place_back (p := p1) (by omega), bind_ok, cstr_at_eq, bind_ok] at h
        split at h
        · cases Result.ok_injective h
          exact ⟨by omega, .inl ⟨rfl, by omega, fun _ => by omega⟩⟩
        · rw [column_put x (show c.val < (7#usize : Usize).val from hc) p2, bind_ok] at h
          obtain ⟨c1, h4, h⟩ := Equiv.bind_eq_ok h
          have e4 := add_ok h4
          obtain ⟨g1, g2⟩ := ih p2 (x.set c p2) c1 r q y (by omega) (by omega) (by omega) (by omega)
            (by rw [at_set x hc, if_pos (by omega)]) h
          refine ⟨g1, ?_⟩
          rcases g2 with ⟨rfl, g2, -⟩ | ⟨rfl, g2, g3, g4⟩
          · exact .inl ⟨rfl, by omega, fun _ => by omega⟩
          · refine .inr ⟨rfl, g2, fun i h5 h6 => ?_, fun i hi => ?_⟩
            · by_cases hi : i = c.val
              · subst hi
                rw [g4 _ (by omega), g4 _ (by omega), at_set x hc, if_pos rfl, at_set x hc,
                  if_neg (by omega), hx]
                omega
              · exact g3 i (by omega) h6
            · rw [g4 i (by omega), at_set x hc, if_neg (by omega)]
    · rw [cookies.parse_line_loop.eq_def, if_neg (show ¬ c < 7#usize from hc)] at h
      cases Result.ok_injective h
      refine ⟨hp, .inr ⟨rfl, ?_, fun i h2 h3 => by omega, fun _ _ => rfl⟩⟩
      rw [← hx]
      congr 1
      omega

theorem line_ok {s : Slice U8} {p q : Usize} {x y : Array Usize 7#usize} {r : I32}
    (hp : p.val ≤ s.length) (h : cookies.parse_line s p x = .ok (r, q, y)) : q.val ≤ s.length ∧
      (r = 0#i32 ∧ p.val + run s.val p.val ≤ q.val ∧ (Loop.cat s.val p.val ≠ 0#u8 → p.val < q.val) ∨
        r = 1#i32 ∧ q.val = at_ y 6 ∧ Chained s.val y 1 ∧ at_ y 0 = p.val) := by
  have h0u : (0#usize : Usize).val = 0 := rfl
  unfold cookies.parse_line at h
  rw [column_put x (show (0#usize : Usize).val < (7#usize : Usize).val by decide) p, bind_ok] at h
  have h0 := at_set x (i := 0#usize) (by decide) p 0
  rw [if_pos h0u] at h0
  obtain ⟨h1, h2⟩ := line_loop 7 p (x.set 0#usize p) 1#usize r q y (by decide) (by decide) (by decide) hp h0 h
  refine ⟨h1, h2.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩⟩
  rw [h.2.2.2 0 (by decide), h0]

/-! ## A cookie's text -/

theorem dup_loop {s : Slice U8} : ∀ (n : Nat) (p : Usize), p.val ≤ s.length → s.length - p.val ≤ n →
    ∃ q : Usize, cookies.col_dup_loop s p = .ok q ∧ q.val = p.val + run s.val p.val := by
  have hsl : s.val.length = s.length := rfl
  intro n
  induction n with
  | zero =>
    intro p hp0 hn
    have hp : ¬ Above (Loop.cat s.val p.val) := fun h => by
      have := above_lt h
      omega
    refine ⟨p, ?_, by rw [run_stop hp]; rfl⟩
    rw [cookies.col_dup_loop.eq_def, cstr_at_eq, bind_ok, above_eq, bind_ok, if_neg (by simpa using hp)]
  | succ n ih =>
    intro p hp0 hn
    rw [cookies.col_dup_loop.eq_def, cstr_at_eq, bind_ok, above_eq, bind_ok]
    by_cases hp : Above (Loop.cat s.val p.val)
    · have hlt := above_lt hp
      have hmax : s.val.length ≤ Usize.max := s.property
      obtain ⟨p1, h1, e⟩ := Equiv.succ_ok p (by omega)
      obtain ⟨q, h2, h3⟩ := ih p1 (by omega) (by omega)
      refine ⟨q, ?_, ?_⟩
      · rw [if_pos (by simpa using hp), h1, bind_ok, h2]
      · rw [run_step hp, h3, e]
        omega
    · exact ⟨p, by rw [if_neg (by simpa using hp)], by rw [run_stop hp]; rfl⟩

theorem dup_ok (s : Slice U8) : ∃ v, cookies.col_dup s = .ok v ∧ v.val.length ≤ run s.val 0 := by
  obtain ⟨n, h1, h2⟩ := dup_loop (s := s) _ 0#usize (Nat.zero_le _) (Nat.le_refl _)
  unfold cookies.col_dup
  rw [h1, bind_ok, show @rmpv_stream.rmpv_misc.clib.strndup = @rmpv_misc.clib.strndup by with_unfolding_all rfl,
    strndup_ok]
  refine ⟨_, rfl, Nat.le_trans (m := n.val) ?_ (by rw [h2]; exact Nat.le_of_eq (Nat.zero_add _))⟩
  show (Slice.from (cut s.val n.val) _).val.length ≤ _
  rw [Slice.from_val]
  unfold cut
  exact Nat.le_trans (List.takeWhile_prefix _).length_le (List.length_take_le _ _)

/-- The length of what `cookies_lavf` writes of the cookies, or more. -/
def size (l : List Cookie) : Nat :=
  (l.map fun c => c.name.val.length + c.value.val.length + c.path.val.length + c.domain.val.length + 26).sum

/-- What the cookies found before place `p` take. -/
def Fits (l : List U8) (p : Nat) (v : List Cookie) : Prop := size v ≤ 7 * p + run l p

theorem Fits.skip {l : List U8} {p q : Nat} {v : List Cookie} (h : Fits l p v)
    (hq : p + run l p ≤ q) : Fits l q v := by
  unfold Fits at h ⊢
  omega

theorem Fits.push {l : List U8} {p : Nat} {y : Array Usize 7#usize} {v : List Cookie} (h : Fits l p v)
    (hc : Chained l y 1) (h0 : at_ y 0 = p) {c : Cookie}
    (h1 : c.name.val.length ≤ run l (at_ y 5)) (h2 : c.value.val.length ≤ run l (at_ y 6))
    (h3 : c.path.val.length ≤ run l (at_ y 2)) (h4 : c.domain.val.length ≤ run l (at_ y 0)) :
    Fits l (at_ y 6) (v ++ [c]) := by
  unfold Fits size at h ⊢
  have e1 := hc 1 (by omega) (by omega)
  have e2 := hc 2 (by omega) (by omega)
  have e3 := hc 3 (by omega) (by omega)
  have e4 := hc 4 (by omega) (by omega)
  have e5 := hc 5 (by omega) (by omega)
  have e6 := hc 6 (by omega) (by omega)
  simp only [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
    show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl] at e1 e2 e3 e4 e5 e6
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  subst h0
  omega

theorem Fits.done {l : List U8} {p : Nat} {v : List Cookie} (h : Fits l p v) (hp : p ≤ l.length) :
    size v ≤ 7 * l.length := by
  have := run_le l p
  unfold Fits at h
  omega

/-! ## A round of the port's loop -/

/-- What `load_cookies_from_data_loop` does with a line once it is cut. -/
def after (data : Slice U8) (list : alloc.vec.Vec Cookie) (x : I32 × Usize × Array Usize 7#usize) :
    Result (alloc.vec.Vec Cookie) :=
  if x.1 != 0#i32 then do
    let i1 ← Array.index_usize x.2.2 3#usize
    let flag ← rmpv_stream.rmpv_misc.clib.cstr_at data i1
    let i2 ← Array.index_usize x.2.2 5#usize
    let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data { start := i2 }
    let v ← cookies.col_dup s
    let i3 ← Array.index_usize x.2.2 6#usize
    let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data { start := i3 }
    let v1 ← cookies.col_dup s1
    let i4 ← Array.index_usize x.2.2 0#usize
    let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data { start := i4 }
    let v2 ← cookies.col_dup s2
    let i5 ← Array.index_usize x.2.2 2#usize
    let s3 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data { start := i5 }
    let v3 ← cookies.col_dup s3
    if flag = 116#u8 then do
      let i6 ← lift (core.convert.num.FromI32Bool.from true)
      let list1 ← alloc.vec.Vec.push list
        ({ «name» := v, value := v1, domain := v2, path := v3, secure := i6 } : Cookie)
      cookies.load_cookies_from_data_loop data x.2.1 list1
    else do
      let i6 ← lift (core.convert.num.FromI32Bool.from (flag = 84#u8))
      let list1 ← alloc.vec.Vec.push list
        ({ «name» := v, value := v1, domain := v2, path := v3, secure := i6 } : Cookie)
      cookies.load_cookies_from_data_loop data x.2.1 list1
  else cookies.load_cookies_from_data_loop data x.2.1 list

/-- The array the port hands `parse_line`. -/
abbrev zeros : Array Usize 7#usize := Array.repeat 7#usize 0#usize

theorem data_round {data : Slice U8} {p : Usize} {list : alloc.vec.Vec Cookie}
    (h : Loop.cat data.val p.val ≠ 0#u8) : cookies.load_cookies_from_data_loop data p list =
      Aeneas.Std.bind (cookies.parse_line data p zeros) (after data list) := by
  rw [cookies.load_cookies_from_data_loop.eq_def, cstr_at_eq, bind_ok, if_pos (bne_iff_ne.mpr h)]
  refine LavfPort.step_congr _ fun ⟨r, q, y⟩ => ?_
  rfl

theorem data_end {data : Slice U8} {p : Usize} {list : alloc.vec.Vec Cookie}
    (h : Loop.cat data.val p.val = 0#u8) : cookies.load_cookies_from_data_loop data p list = .ok list := by
  rw [cookies.load_cookies_from_data_loop.eq_def, cstr_at_eq, bind_ok, if_neg (fun hn => bne_iff_ne.mp hn h)]

theorem index_at (y : Array Usize 7#usize) {i : Usize} (h : i.val < 7) :
    ∃ v : Usize, Array.index_usize y i = .ok v ∧ v.val = at_ y i.val := by
  have hl : y.val.length = 7 := y.property
  refine ⟨_, index_usize_elt y i h, ?_⟩
  unfold elt at_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The number C and the port keep of the flag's byte. -/
def flagged (c : U8) : I32 := if c = 116#u8 ∨ c = 84#u8 then 1#i32 else 0#i32

/-- A line that is a cookie: its texts, each from where its column starts,
and the round's end. -/
theorem after_found {data : Slice U8} {list : alloc.vec.Vec Cookie} {q : Usize}
    {y : Array Usize 7#usize} (h : ∀ i, i < 7 → at_ y i ≤ data.length)
    (hl : list.val.length < allocBound) :
    ∃ (c : Cookie) (list' : alloc.vec.Vec Cookie) (s0 s2 s5 s6 : Slice U8),
      (s0.val = data.val.drop (at_ y 0) ∧ s2.val = data.val.drop (at_ y 2) ∧
        s5.val = data.val.drop (at_ y 5) ∧ s6.val = data.val.drop (at_ y 6)) ∧
      cookies.col_dup s5 = .ok c.name ∧ cookies.col_dup s6 = .ok c.value ∧
      cookies.col_dup s2 = .ok c.path ∧ cookies.col_dup s0 = .ok c.domain ∧
      c.secure = flagged (Loop.cat data.val (at_ y 3)) ∧ list'.val = list.val ++ [c] ∧
      after data list (1#i32, q, y) = cookies.load_cookies_from_data_loop data q list' := by
  obtain ⟨i3, a3, b3⟩ := index_at y (i := 3#usize) (by decide)
  obtain ⟨i5, a5, b5⟩ := index_at y (i := 5#usize) (by decide)
  obtain ⟨i6, a6, b6⟩ := index_at y (i := 6#usize) (by decide)
  obtain ⟨i0, a0, b0⟩ := index_at y (i := 0#usize) (by decide)
  obtain ⟨i2, a2, b2⟩ := index_at y (i := 2#usize) (by decide)
  obtain ⟨s5, c5, d5⟩ := index_from_val data i5 (by rw [b5]; exact h 5 (by decide))
  obtain ⟨s6, c6, d6⟩ := index_from_val data i6 (by rw [b6]; exact h 6 (by decide))
  obtain ⟨s0, c0, d0⟩ := index_from_val data i0 (by rw [b0]; exact h 0 (by decide))
  obtain ⟨s2, c2, d2⟩ := index_from_val data i2 (by rw [b2]; exact h 2 (by decide))
  obtain ⟨v5, e5, -⟩ := dup_ok s5
  obtain ⟨v6, e6, -⟩ := dup_ok s6
  obtain ⟨v0, e0, -⟩ := dup_ok s0
  obtain ⟨v2, e2, -⟩ := dup_ok s2
  obtain ⟨list', hp, hv⟩ := Tags.push_eq list
    ({ «name» := v5, value := v6, domain := v0, path := v2, secure := flagged (Loop.cat data.val i3.val) } : Cookie) hl
  refine ⟨_, list', s0, s2, s5, s6, ⟨by rw [d0, b0]; rfl, by rw [d2, b2]; rfl, by rw [d5, b5]; rfl,
    by rw [d6, b6]; rfl⟩, e5, e6, e2, e0, by dsimp only; rw [b3]; rfl, hv, ?_⟩
  unfold after
  dsimp only
  rw [if_pos (by decide), a3, bind_ok, cstr_at_eq, bind_ok, a5, bind_ok, c5, bind_ok, e5, bind_ok, a6,
    bind_ok, c6, bind_ok, e6, bind_ok, a0, bind_ok, c0, bind_ok, e0, bind_ok, a2, bind_ok, c2, bind_ok,
    e2, bind_ok]
  unfold flagged at hp
  by_cases h1 : Loop.cat data.val i3.val = 116#u8
  · rw [if_pos h1]
    rw [if_pos (.inl h1)] at hp
    unfold lift
    rw [bind_ok, show core.convert.num.FromI32Bool.from true = 1#i32 by decide, hp, bind_ok]
  · rw [if_neg h1]
    unfold lift
    by_cases h2 : Loop.cat data.val i3.val = 84#u8
    · rw [if_pos (.inr h2)] at hp
      rw [bind_ok, decide_eq_true h2, show core.convert.num.FromI32Bool.from true = 1#i32 by decide, hp, bind_ok]
    · rw [if_neg (fun h => h.elim h1 h2)] at hp
      rw [bind_ok, decide_eq_false h2, show core.convert.num.FromI32Bool.from false = 0#i32 by decide, hp, bind_ok]

theorem after_none {data : Slice U8} {list : alloc.vec.Vec Cookie} {q : Usize} {y : Array Usize 7#usize} :
    after data list (0#i32, q, y) = cookies.load_cookies_from_data_loop data q list := by
  unfold after
  exact if_neg (show ¬ ((0#i32 : I32) != 0#i32) = true by decide)

theorem size_len (l : List Cookie) : 26 * l.length ≤ size l := by
  unfold size
  induction l with
  | nil => exact Nat.le_refl _
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem Chained.le {l : List U8} {y : Array Usize 7#usize} (h : Chained l y 1) {n : Nat}
    (hn : at_ y 6 ≤ n) : ∀ i, i < 7 → at_ y i ≤ n := by
  intro i hi
  have e1 := h 1 (by omega) (by omega)
  have e2 := h 2 (by omega) (by omega)
  have e3 := h 3 (by omega) (by omega)
  have e4 := h 4 (by omega) (by omega)
  have e5 := h 5 (by omega) (by omega)
  have e6 := h 6 (by omega) (by omega)
  simp only [show 1 - 1 = 0 from rfl, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl,
    show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl] at e1 e2 e3 e4 e5 e6
  interval_cases i <;> omega

theorem run_drop {s : Slice U8} {l : List U8} {k : Nat} (h : s.val = l.drop k) : run s.val 0 = run l k := by
  unfold run
  rw [h]
  rfl

end Equiv.Cookies
