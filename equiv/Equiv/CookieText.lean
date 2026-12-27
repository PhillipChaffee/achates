import Equiv.Cookies
import Equiv.AsprintfAppend
import Equiv.Regrow
import Equiv.TreeGrow
import Equiv.SimStructs

/-!
# The string `cookies_lavf` makes of the list of cookies

The C side goes through the list and formats each cookie at the end of a
talloc string; the port goes through its vector from the end and appends
the same text to a vector.

* `Cookies.line`: the text of one cookie;
* `Cookies.lavf_round`: a round of the port's loop;
* `Cookies.Strung`: the C side's memory between two rounds, and what each
  step does to it.
-/

namespace Equiv.Cookies
open Achates hiding U8 I32
open Aeneas.Std (Slice U8 Usize UScalar IScalar Result alloc.vec.Vec)

/-! ## The port -/

/-- `%s` of the port's bytes. -/
theorem conv_s_all (v : Slice U8) : ∃ y, rmpv_stream.printf.conv_s v (-1)#i32 = .ok y ∧
    y.val = Loop.cnt v.val := by
  have hle := Loop.cnt_length_le v.val
  unfold rmpv_stream.printf.conv_s
  rw [PrintPort.strlen_ok, Aeneas.Std.bind_ok, ite_eq_right (by decide), Aeneas.Std.bind_ok]
  obtain ⟨y, hy, hv⟩ := index_to_ok v (UScalar.ofNatCore (Loop.cnt v.val).length (Loop.cnt_lt v))
    (by rw [UScalar.ofNatCore_val_eq]; exact hle)
  refine ⟨y, hy, hv.trans ?_⟩
  rw [UScalar.ofNatCore_val_eq]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

/-- What a cookie's flag adds. -/
def tail (c : Cookie) : List U8 :=
  if c.secure = 0#i32 then [] else [115#u8, 101#u8, 99#u8, 117#u8, 114#u8, 101#u8]

/-- The text of a cookie, as `"%s=%s; path=%s; domain=%s; %s\\n"` spells it. -/
def line (c : Cookie) : List U8 :=
  Loop.cnt c.name.val ++ 61#u8 :: (Loop.cnt c.value.val ++
    59#u8 :: 32#u8 :: 112#u8 :: 97#u8 :: 116#u8 :: 104#u8 :: 61#u8 :: (Loop.cnt c.path.val ++
      59#u8 :: 32#u8 :: 100#u8 :: 111#u8 :: 109#u8 :: 97#u8 :: 105#u8 :: 110#u8 :: 61#u8 ::
        (Loop.cnt c.domain.val ++ 59#u8 :: 32#u8 :: (tail c ++ [10#u8]))))

theorem line_len (c : Cookie) : (line c).length ≤
    c.name.val.length + c.value.val.length + c.path.val.length + c.domain.val.length + 26 := by
  have h1 := Loop.cnt_length_le c.name.val
  have h2 := Loop.cnt_length_le c.value.val
  have h3 := Loop.cnt_length_le c.path.val
  have h4 := Loop.cnt_length_le c.domain.val
  have h5 : (tail c).length ≤ 6 := by unfold tail; split <;> decide
  unfold line
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem line_ne (c : Cookie) : line c ≠ [] := by
  unfold line
  simp

theorem cnt_ne (l : List U8) : ∀ x ∈ Loop.cnt l, x ≠ 0#u8 := fun x hx => by
  have h := (List.all_takeWhile (p := fun x : U8 => x != 0#u8) (l := l))
  exact bne_iff_ne.mp (List.all_eq_true.mp h x hx)

theorem line_nz (c : Cookie) : ∀ x ∈ line c, x ≠ 0#u8 := by
  have h1 := cnt_ne c.name.val
  have h2 := cnt_ne c.value.val
  have h3 := cnt_ne c.path.val
  have h4 := cnt_ne c.domain.val
  have h5 : ∀ x ∈ tail c, x ≠ 0#u8 := by unfold tail; split <;> decide
  unfold line
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  intro x h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    first
      | exact h1 x h
      | exact h2 x h
      | exact h3 x h
      | exact h4 x h
      | exact h5 x h
      | (rw [h]; decide)

/-- A piece put into the text, for the steps that follow. -/
theorem put_piece {β : Type} (t : rmpv_stream.printf.Text) (p : Slice U8) (hf : t.fits = true)
    (h : t.out.val.length + p.val.length < Mem.allocLimit) :
    ∃ t', (∀ k : rmpv_stream.printf.Text → Result β, Aeneas.Std.bind (rmpv_stream.printf.put t p) k = k t') ∧
      t'.fits = true ∧ t'.out.val = t.out.val ++ p.val := by
  obtain ⟨t', h1, h2⟩ := PrintPort.put_ok t p hf (Nat.lt_trans h (by decide))
  exact ⟨t', fun k => by rw [h1, Aeneas.Std.bind_ok], h2⟩

theorem lit_val {n : Usize} (l : List U8) (h : l.length = n.val) :
    (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make n l h)).val = l := by
  unfold Aeneas.Std.Array.to_slice Aeneas.Std.Array.make
  simp

/-- A round of the port's loop: the vector's last cookie of the first `n`. -/
theorem lavf_round {list : Slice Cookie} {res : alloc.vec.Vec U8} {n : Usize} {l : List Cookie} {c : Cookie}
    (hle : n.val ≤ list.val.length) (hl : list.val.take n.val = l ++ [c])
    (hs : res.val.length + size [c] < Mem.allocLimit) :
    ∃ (n1 : Usize) (res1 : alloc.vec.Vec U8), n1.val + 1 = n.val ∧ list.val.take n1.val = l ∧
      res1.val = res.val ++ line c ∧ rmpv_stream.cookies.cookies_lavf_list_loop list res n =
        rmpv_stream.cookies.cookies_lavf_list_loop list res1 n1 := by
  have hlim : Mem.allocLimit = 2 ^ 26 := rfl
  have hlen := congrArg List.length hl
  rw [List.length_take, Nat.min_eq_left hle, List.length_append, List.length_singleton] at hlen
  have hlt : l.length < list.val.length := by omega
  have hc : list.val[l.length]? = some c := by
    have h1 : (list.val.take n.val)[l.length]? = some c := by rw [hl]; simp
    rwa [List.getElem?_take_of_lt (by omega)] at h1
  have hl1 : list.val.take l.length = l := by
    have h1 := congrArg (List.take l.length) hl
    rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left] at h1
  have h1u : (1#usize : Usize).val = 1 := rfl
  have h0u : (0#usize : Usize).val = 0 := rfl
  obtain ⟨n1, hn1, hn2⟩ := spec_exists (Usize.sub_spec (x := n) (y := 1#usize) (by omega))
  have e1 : n1.val = l.length := by omega
  have hidx : Slice.index_usize list n1 = .ok c := by
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq, e1, hc]
  have hsz := line_len c
  unfold size at hs
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
  have h1 := Loop.cnt_length_le c.name.val
  have h2 := Loop.cnt_length_le c.value.val
  have h3 := Loop.cnt_length_le c.path.val
  have h4 := Loop.cnt_length_le c.domain.val
  obtain ⟨a1, c1, d1⟩ := conv_s_all (alloc.vec.Vec.deref c.name)
  obtain ⟨a2, c2, d2⟩ := conv_s_all (alloc.vec.Vec.deref c.value)
  obtain ⟨a3, c3, d3⟩ := conv_s_all (alloc.vec.Vec.deref c.path)
  obtain ⟨a4, c4, d4⟩ := conv_s_all (alloc.vec.Vec.deref c.domain)
  obtain ⟨sec, hsec, hsv⟩ : ∃ s : Slice U8, (if c.secure != 0#i32 then
      .ok (Aeneas.Std.Array.to_slice rmpv_stream.cookies.SECURE)
      else .ok (Aeneas.Std.Array.to_slice rmpv_stream.cookies.NOT_SECURE) : Result (Slice U8)) = .ok s ∧
      s.val = tail c := by
    unfold tail
    by_cases h : c.secure = 0#i32
    · rw [if_neg (by simp [h]), if_pos h]
      exact ⟨_, rfl, by unfold rmpv_stream.cookies.NOT_SECURE Aeneas.Std.Array.to_slice; rfl⟩
    · rw [if_pos (bne_iff_ne.mpr h), if_neg h]
      exact ⟨_, rfl, by unfold rmpv_stream.cookies.SECURE; exact lit_val _ _⟩
  obtain ⟨a5, c5, d5⟩ := conv_s_all sec
  rw [PrintPort.deref_val] at d1 d2 d3 d4
  have d5 : a5.val = tail c := by
    rw [d5, hsv]
    unfold tail
    split
    · rfl
    · rfl
  have h5 : (tail c).length ≤ 6 := by unfold tail; split <;> decide
  have hnil : (alloc.vec.Vec.new U8).val = [] := by simp
  have l1 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [61#u8])).val = [61#u8] := lit_val _ _
  have l3 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [59#u8, 32#u8, 112#u8, 97#u8, 116#u8, 104#u8, 61#u8])).val = [59#u8, 32#u8, 112#u8, 97#u8, 116#u8, 104#u8, 61#u8] := lit_val _ _
  have l5 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 9#usize [59#u8, 32#u8, 100#u8, 111#u8, 109#u8, 97#u8, 105#u8, 110#u8, 61#u8])).val = [59#u8, 32#u8, 100#u8, 111#u8, 109#u8, 97#u8, 105#u8, 110#u8, 61#u8] := lit_val _ _
  have l7 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [59#u8, 32#u8])).val = [59#u8, 32#u8] := lit_val _ _
  have l9 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [10#u8])).val = [10#u8] := lit_val _ _
  have b1 := congrArg List.length d1
  have b2 := congrArg List.length d2
  have b3 := congrArg List.length d3
  have b4 := congrArg List.length d4
  have b5 := congrArg List.length d5
  obtain ⟨t0, q0, f0, v0⟩ := put_piece (β := alloc.vec.Vec U8) ({ out := alloc.vec.Vec.new U8, fits := true }) a1 rfl (by
    try rw [l0]
    simp only [hnil, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t1, q1, f1, v1⟩ := put_piece (β := alloc.vec.Vec U8) (t0) (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [61#u8])) f0 (by
    try rw [l1]
    simp only [v0, hnil, l1, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t2, q2, f2, v2⟩ := put_piece (β := alloc.vec.Vec U8) (t1) a2 f1 (by
    try rw [l2]
    simp only [v1, v0, hnil, l1, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t3, q3, f3, v3⟩ := put_piece (β := alloc.vec.Vec U8) (t2) (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 7#usize [59#u8, 32#u8, 112#u8, 97#u8, 116#u8, 104#u8, 61#u8])) f2 (by
    try rw [l3]
    simp only [v2, v1, v0, hnil, l1, l3, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t4, q4, f4, v4⟩ := put_piece (β := alloc.vec.Vec U8) (t3) a3 f3 (by
    try rw [l4]
    simp only [v3, v2, v1, v0, hnil, l1, l3, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t5, q5, f5, v5⟩ := put_piece (β := alloc.vec.Vec U8) (t4) (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 9#usize [59#u8, 32#u8, 100#u8, 111#u8, 109#u8, 97#u8, 105#u8, 110#u8, 61#u8])) f4 (by
    try rw [l5]
    simp only [v4, v3, v2, v1, v0, hnil, l1, l3, l5, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t6, q6, f6, v6⟩ := put_piece (β := alloc.vec.Vec U8) (t5) a4 f5 (by
    try rw [l6]
    simp only [v5, v4, v3, v2, v1, v0, hnil, l1, l3, l5, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t7, q7, f7, v7⟩ := put_piece (β := alloc.vec.Vec U8) (t6) (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize [59#u8, 32#u8])) f6 (by
    try rw [l7]
    simp only [v6, v5, v4, v3, v2, v1, v0, hnil, l1, l3, l5, l7, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t8, q8, f8, v8⟩ := put_piece (β := alloc.vec.Vec U8) (t7) a5 f7 (by
    try rw [l8]
    simp only [v7, v6, v5, v4, v3, v2, v1, v0, hnil, l1, l3, l5, l7, List.length_append, List.length_cons, List.length_nil]
    omega)
  obtain ⟨t9, q9, f9, v9⟩ := put_piece (β := alloc.vec.Vec U8) (t8) (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [10#u8])) f8 (by
    try rw [l9]
    simp only [v8, v7, v6, v5, v4, v3, v2, v1, v0, hnil, l1, l3, l5, l7, l9, List.length_append, List.length_cons, List.length_nil]
    omega)
  have htext : t9.out.val = line c := by
    rw [v9, v8, v7, v6, v5, v4, v3, v2, v1, v0, hnil, l1, l3, l5, l7, l9, d1, d2, d3, d4, d5]
    unfold line
    simp only [List.nil_append, List.append_assoc, List.cons_append]
  have hd := PrintPort.deref_val t9.out
  refine ⟨n1, alloc.vec.Vec.from (res.val ++ line c) (by
    have := usize_max_ge
    rw [List.length_append]
    omega), by omega, by rw [e1, hl1], by rw [alloc.vec.Vec.from_val], ?_⟩
  rw [rmpv_stream.cookies.cookies_lavf_list_loop.eq_def, if_pos (show n > 0#usize by
    show (0#usize : Usize).val < n.val
    omega)]
  rw [hn1, Aeneas.Std.bind_ok, hidx, Aeneas.Std.bind_ok, hsec, Aeneas.Std.bind_ok]
  unfold rmpv_stream.printf.text_new Aeneas.Std.lift
  rw [Aeneas.Std.bind_ok]
  try dsimp only
  rw [c1, Aeneas.Std.bind_ok]
  refine (q0 _).trans ?_
  rw [Aeneas.Std.bind_ok]
  refine (q1 _).trans ?_
  try dsimp only
  rw [c2, Aeneas.Std.bind_ok]
  refine (q2 _).trans ?_
  rw [Aeneas.Std.bind_ok]
  refine (q3 _).trans ?_
  try dsimp only
  rw [c3, Aeneas.Std.bind_ok]
  refine (q4 _).trans ?_
  rw [Aeneas.Std.bind_ok]
  refine (q5 _).trans ?_
  try dsimp only
  rw [c4, Aeneas.Std.bind_ok]
  refine (q6 _).trans ?_
  rw [Aeneas.Std.bind_ok]
  refine (q7 _).trans ?_
  rw [c5, Aeneas.Std.bind_ok]
  refine (q8 _).trans ?_
  rw [Aeneas.Std.bind_ok]
  refine (q9 _).trans ?_
  unfold rmpv_stream.printf.done
  rw [if_pos f9, Aeneas.Std.bind_ok]
  dsimp only
  rw [extend_from_slice_u8 _ _ (by
    rw [hd, htext]
    omega), Aeneas.Std.bind_ok]
  congr 1
  apply alloc.vec.Vec.ext
  rw [alloc.vec.Vec.from_val, alloc.vec.Vec.from_val, hd, htext]

theorem lavf_end {list : Slice Cookie} {res : alloc.vec.Vec U8} {n : Usize} (h : n.val = 0) :
    rmpv_stream.cookies.cookies_lavf_list_loop list res n = .ok res := by
  rw [rmpv_stream.cookies.cookies_lavf_list_loop.eq_def, if_neg (show ¬ n > 0#usize from fun hh => by
    have hh : (0#usize : Usize).val < n.val := hh
    omega)]

theorem size_reverse (l : List Cookie) : size l.reverse = size l := by
  unfold size
  rw [List.map_reverse, List.sum_reverse]

theorem size_concat (l : List Cookie) (c : Cookie) : size (l ++ [c]) = size l + size [c] := by
  unfold size
  rw [List.map_append, List.sum_append]

theorem size_cons (l : List Cookie) (c : Cookie) : size (c :: l) = size [c] + size l := by
  unfold size
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
  omega

/-- What the port does with the list it read. -/
def rest {H : Type} (y : alloc.vec.Vec Cookie × H) : Result (alloc.vec.Vec U8 × H) :=
  Aeneas.Std.bind (rmpv_stream.cookies.cookies_lavf_list_loop (alloc.vec.Vec.deref y.1)
    (alloc.vec.Vec.new U8) (Slice.len (alloc.vec.Vec.deref y.1))) fun v => .ok (v, y.2)

theorem lavf_some {H : Type} (inst : rmpv_stream.host.Host H) (h : H) (g : rmpv_stream.global.MpvGlobal)
    (log : rmpv_stream.msg.MpLog) {s : Slice U8} (hs : Loop.cat s.val (0#usize : Usize).val ≠ 0#u8) :
    rmpv_stream.cookies.cookies_lavf inst h g log s =
      Aeneas.Std.bind (rmpv_stream.cookies.load_cookies_from inst h g log s) rest := by
  rw [rmpv_stream.cookies.cookies_lavf.eq_def, cstr_at_eq, Aeneas.Std.bind_ok, if_pos (bne_iff_ne.mpr hs)]
  rw [Aeneas.Std.bind_assoc]
  refine LavfPort.step_congr _ fun ⟨y, h'⟩ => ?_
  exact Aeneas.Std.bind_ok _ _

theorem lavf_none {H : Type} (inst : rmpv_stream.host.Host H) (h : H) (g : rmpv_stream.global.MpvGlobal)
    (log : rmpv_stream.msg.MpLog) {s : Slice U8} (hs : Loop.cat s.val (0#usize : Usize).val = 0#u8) :
    rmpv_stream.cookies.cookies_lavf inst h g log s = rest (alloc.vec.Vec.new Cookie, h) := by
  rw [rmpv_stream.cookies.cookies_lavf.eq_def, cstr_at_eq, Aeneas.Std.bind_ok, if_neg fun hn => bne_iff_ne.mp hn hs]
  exact Aeneas.Std.bind_ok _ _

/-! ## The C side's memory -/

/-- The memory of `cookies_lavf`, called at `m`, between two rounds: the
empty allocation the list is under is the first new block; the list, with
what the C side has yet to format at `p`, is before `hi`; the string so far,
`s`, is the block `r` under `ctx`; nothing else is live. -/
structure Strung (m : Mem) (ctx : Ptr) (hi r : Nat) (p : Ptr) (l : List Cookie) (s : List U8)
    (M : Mem) : Prop where
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  tmp : ∃ blk, M.blocks[m.blocks.size]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.dtor = none ∧ blk.parent = none
  lo : m.blocks.size < hi
  hi_r : hi ≤ r
  list : ListAt M (m.blocks.size + 1) hi p l
  kids : Below (some m.blocks.size) (m.blocks.size + 1) hi M
  text : M.blocks[r]? = some
    { data := (List.map byte (s ++ [⟨0⟩])).toArray, align := 16, kind := .talloc, parent := parentOf ctx }
  dead : ∀ i blk, hi ≤ i → i ≠ r → M.blocks[i]? = some blk → blk.live = false
  nz : ∀ x ∈ s, x ≠ 0#u8

/-- A member's block is one of the memory's. -/
theorem field_block {m : Mem} {p : Ptr} {b : Nat} {k : Int} {lg : Ptr} (hp : p = .obj b 0)
    (h : FieldIs m p k Ptr lg) : b < m.blocks.size := by
  subst hp
  obtain ⟨blk, hb, -⟩ := Tree.fieldIs_blk.mp h
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- The name of the cookies' file: a C string, or NULL where the port's is
empty. -/
def FileAt (m : Mem) (p : Ptr) (s : Slice U8) : Prop := IsCStr m p s ∨ p = .null ∧ s.val = []

/-- `p[0]` of a C string. -/
theorem first_char {M : Mem} {p : Ptr} {s : Slice U8} (h : IsCStr M p s) : (p != .null) = true ∧
    (Ptr.add p 1 (SInt.toInt (0 : Achates.I32))).run M = .ok (p, M) ∧
    (Mem.load Achates.I8 p).run M = .ok (Loop.cI8 (Loop.cat s.val 0), M) ∧
    (SInt.toS 32 (Loop.cI8 (Loop.cat s.val 0)) != (0 : Achates.I32)) = (Loop.cat s.val 0 != 0#u8) := by
  have h1 := h.load_first
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, -⟩ := h
  refine ⟨rfl, ?_, h1, ?_⟩
  · rw [show SInt.toInt (0 : Achates.I32) = 0 from rfl, run_add hb hl (by omega) (by omega)]
    simp
  · have := first_zero_iff (Loop.cat s.val 0)
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← beq_iff_eq, this]
    exact not_not

theorem cat_none {s : Slice U8} (h : s.val = []) : (Loop.cat s.val 0 != 0#u8) = false := by
  rw [h]
  rfl

/-- `talloc_new (NULL)`: the caller's memory and one empty allocation. -/
def withTmp (m : Mem) : Mem :=
  { m with blocks := m.blocks.push ({ data := #[], align := 16, kind := .talloc, parent := none } : Block) }

theorem run_tmp (m : Mem) : (Talloc.ta_new_context .null).run m = .ok (.obj m.blocks.size 0, withTmp m) := by
  unfold Talloc.ta_new_context
  rw [run_ta_alloc_size (tallocParent_null m) 0 (by decide)]
  rfl

theorem withTmp_size (m : Mem) : (withTmp m).blocks.size = m.blocks.size + 1 := Array.size_push ..

theorem withTmp_old (m : Mem) {i : Nat} (h : i < m.blocks.size) : (withTmp m).blocks[i]? = m.blocks[i]? := by
  unfold withTmp
  rw [Array.getElem?_push, if_neg (by omega)]

theorem withTmp_new (m : Mem) : (withTmp m).blocks[m.blocks.size]? =
    some ({ data := #[], align := 16, kind := .talloc, parent := none } : Block) := by
  unfold withTmp
  rw [Array.getElem?_push, if_pos rfl]

theorem withTmp_parent (m : Mem) : TallocParent (withTmp m) (.obj m.blocks.size 0) :=
  .inr ⟨_, _, rfl, withTmp_new m, rfl, rfl⟩

theorem withTmp_parents {m : Mem} (h : ParentsIn m) : ParentsIn (withTmp m) :=
  Tags.parentsIn_iff.mpr fun i blk p hb hl hp => by
    rw [withTmp_size]
    by_cases e : i < m.blocks.size
    · have := Tags.parentsIn_iff.mp h i blk p ((withTmp_old m e).symm.trans hb) hl hp
      omega
    · have hlt := (Array.getElem?_eq_some_iff.mp hb).1
      rw [withTmp_size] at hlt
      obtain rfl : i = m.blocks.size := by omega
      cases (withTmp_new m).symm.trans hb
      cases hp

theorem under_refl (m : Mem) (ctx : Ptr) : TwoDeep m m ctx :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun i _ h1 h2 => absurd h1 (by omega)⟩

/-- The format of a cookie's text, and the two texts of its flag, as C's
literals have them. -/
def format : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 30#usize [37#u8, 115#u8, 61#u8,
  37#u8, 115#u8, 59#u8, 32#u8, 112#u8, 97#u8, 116#u8, 104#u8, 61#u8, 37#u8, 115#u8, 59#u8, 32#u8, 100#u8,
  111#u8, 109#u8, 97#u8, 105#u8, 110#u8, 61#u8, 37#u8, 115#u8, 59#u8, 32#u8, 37#u8, 115#u8, 10#u8])

def secure : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 6#usize
  [115#u8, 101#u8, 99#u8, 117#u8, 114#u8, 101#u8])

def empty : Slice U8 := Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 0#usize [])

section
variable {m M : Mem} {ctx : Ptr} {hi r : Nat} {p : Ptr} {l : List Cookie} {s : List U8}

/-- `talloc_strdup (ctx, "")` after the list is made. -/
theorem strung_start (hU : TwoDeep (withTmp m) M (.obj m.blocks.size 0))
    (hl : ListAt M (withTmp m).blocks.size M.blocks.size p l) (hc : TallocParent m ctx) {q : Ptr}
    (hq : IsCStr m q empty) :
    ∃ M', (Talloc.ta_xstrdup ctx q).run M = .ok (.obj M.blocks.size 0, M') ∧
      Strung m ctx M.blocks.size M.blocks.size p l [] M' := by
  replace hq : Region m q [⟨0⟩] := hq
  obtain ⟨h1, h2, h3⟩ := hU
  rw [withTmp_size] at h1 h2 h3 hl
  have hold : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]? := fun i hi =>
    (h2 i (by omega)).trans (withTmp_old m hi)
  obtain ⟨b, o, blk, rfl, hq'⟩ := hq
  have hget : ∀ (x : Block) i, i < M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? :=
    fun x i hi => by rw [Array.getElem?_push, if_neg (by omega)]
  refine ⟨_, Regrow.run_ta_xstrdup (c := []) (tallocParent_frame hc hold)
    (region_frame (show Region m (.obj b o) ([] ++ [⟨0⟩]) from ⟨b, o, blk, rfl, hq'⟩) hold) (by simp) (by decide),
    fun i hi => (hget _ i (by omega)).trans (hold i hi), ⟨_, (hget _ _ (by omega)).trans
      ((h2 _ (by omega)).trans (withTmp_new m)), rfl, rfl, rfl, rfl⟩, by omega, Nat.le_refl _,
    hl.keep (Nat.le_refl _) (Nat.le_refl _) fun i _ hi => hget _ i hi,
    h3.keep (fun i _ hi => hget _ i hi) (Nat.le_refl _) fun i _ h1 h2 => absurd h1 (by omega), ?_,
    fun i blk hi hne hb => ?_, by simp⟩
  · simp
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega

theorem Strung.r_lt (h : Strung m ctx hi r p l s M) : r < M.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.text).1

theorem parentOf_lt (hc : TallocParent m ctx) {j : Nat} (h : parentOf ctx = some j) : j < m.blocks.size := by
  rcases hc with rfl | ⟨b, blk, rfl, hb, -⟩
  · cases h
  · cases h
    exact (Array.getElem?_eq_some_iff.mp hb).1

/-- Nothing is under the string. -/
theorem Strung.childless (h : Strung m ctx hi r p l s M) (hm : ParentsIn m) (hc : TallocParent m ctx) :
    ∀ (i : Nat) (x : Block), M.blocks[i]? = some x → x.live = true → x.parent ≠ some r := by
  intro i x hx hl hp
  have h1 := h.lo
  have h2 := h.hi_r
  by_cases e1 : i < m.blocks.size
  · have := Tags.parentsIn_iff.mp hm i x r ((h.old i e1).symm.trans hx) hl hp
    omega
  by_cases e2 : i = m.blocks.size
  · subst e2
    obtain ⟨blk, hb, -, -, -, hb2⟩ := h.tmp
    cases hb.symm.trans hx
    rw [hb2] at hp
    cases hp
  by_cases e3 : i < hi
  · obtain ⟨-, -, g | ⟨j, _, g, -, g2, -⟩⟩ := h.kids i x (by omega) e3 hx hl <;>
    · rw [g] at hp
      cases hp
      omega
  by_cases e4 : i = r
  · subst e4
    cases h.text.symm.trans hx
    have := parentOf_lt hc hp
    omega
  · rw [h.dead i x (by omega) e4 hx] at hl
    cases hl

theorem dropped_get {M : Mem} {b i : Nat} (h : i ≠ b) : (dropped M b).blocks[i]? = M.blocks[i]? :=
  modify_other h

/-- What the format of `cookies_lavf` spells for a cookie of the list. -/
theorem spelled_line {M : Mem} {lo hi : Nat} {c : Cookie} {p1 p2 p3 p4 p5 : Ptr}
    (h1 : TextAt M lo hi p1 c.name) (h2 : TextAt M lo hi p2 c.value) (h3 : TextAt M lo hi p3 c.path)
    (h4 : TextAt M lo hi p4 c.domain) (h5 : Region M p5 (tail c ++ [⟨0⟩])) {t1 t2 t3 t4 t5 : String} :
    Contract.Spelled M [37#u8, 115#u8, 61#u8, 37#u8, 115#u8, 59#u8, 32#u8, 112#u8, 97#u8, 116#u8,
      104#u8, 61#u8, 37#u8, 115#u8, 59#u8, 32#u8, 100#u8, 111#u8, 109#u8, 97#u8, 105#u8, 110#u8, 61#u8,
      37#u8, 115#u8, 59#u8, 32#u8, 37#u8, 115#u8, 10#u8]
      [.ptr t1 p1, .ptr t2 p2, .ptr t3 p3, .ptr t4 p4, .ptr t5 p5] (line c) := by
  have hs : ∀ {lo hi : Nat} {p : Ptr} {v : Text} {ty : String} {f : List U8} {a : List VArg} {t : List U8},
      TextAt M lo hi p v → Contract.Spelled M f a t →
      Contract.Spelled M (37#u8 :: 115#u8 :: f) (.ptr ty p :: a) (Loop.cnt v.val ++ t) := by
    rintro lo hi p v ty f a t ⟨b, o, rfl, -, -, h⟩ hr
    have := Contract.Spelled.str (ty := ty) h hr
    rwa [show v.slice.length = v.slice.val.length from rfl, PrintPort.cut_whole] at this
  have hlit : ∀ {ty : String} {f : List U8} {a : List VArg} {t : List U8}, Contract.Spelled M f a t →
      Contract.Spelled M (37#u8 :: 115#u8 :: f) (.ptr ty p5 :: a) (tail c ++ t) := fun h =>
    spelled_lit h5 (by unfold tail; split <;> decide) (by unfold tail; split <;> decide) h
  unfold line
  refine hs h1 ?_
  refine .plain (by decide) (by decide) (hs h2 ?_)
  iterate 6 refine .plain (by decide) (by decide) ?_
  refine .plain (by decide) (by decide) (hs h3 ?_)
  iterate 8 refine .plain (by decide) (by decide) ?_
  refine .plain (by decide) (by decide) (hs h4 ?_)
  iterate 2 refine .plain (by decide) (by decide) ?_
  exact hlit (.plain (by decide) (by decide) .nil)

/-- A round's reads, and the string with the text of the list's first
cookie, whose rest is at `q`. -/
theorem Strung.append {c : Cookie} (h : Strung m ctx hi r p (c :: l) s M) (hm : ParentsIn m)
    (hc : TallocParent m ctx) {f : Ptr → Ptr → List VArg → Achates.M Ptr} (hf : Contract.taAppend f)
    {fmt yes no : Ptr} (hfmt : IsCStr m fmt format) (hyes : IsCStr m yes secure) (hno : IsCStr m no empty)
    (hs : s.length + size (c :: l) + 1 < Mem.allocLimit) :
    ∃ (b : Nat) (p1 p2 p3 p4 q : Ptr) (v : Achates.I32), p = .obj b 0 ∧
      (Mem.load Ptr (.obj b 0)).run M = .ok (p1, M) ∧
      (Ptr.add (.obj b 0) 1 8).run M = .ok (.obj b 8, M) ∧ (Mem.load Ptr (.obj b 8)).run M = .ok (p2, M) ∧
      (Ptr.add (.obj b 0) 1 24).run M = .ok (.obj b 24, M) ∧ (Mem.load Ptr (.obj b 24)).run M = .ok (p3, M) ∧
      (Ptr.add (.obj b 0) 1 16).run M = .ok (.obj b 16, M) ∧ (Mem.load Ptr (.obj b 16)).run M = .ok (p4, M) ∧
      (Ptr.add (.obj b 0) 1 32).run M = .ok (.obj b 32, M) ∧
      (Mem.load Achates.I32 (.obj b 32)).run M = .ok (v, M) ∧ ∀ t1 t2 t3 t4 t5 : String, ∃ (r' : Nat) (M' : Mem),
      (f (.obj r 0) fmt [.ptr t1 p1, .ptr t2 p2, .ptr t3 p3, .ptr t4 p4,
        .ptr t5 (if (v != 0) = true then yes else no)]).run M = .ok (.obj r' 0, M') ∧
      (Ptr.add (.obj b 0) 1 40).run M' = .ok (.obj b 40, M') ∧ (Mem.load Ptr (.obj b 40)).run M' = .ok (q, M') ∧
      Strung m ctx hi r' q l (s ++ line c) M' := by
  have hfs : format.val = _ := lit_val _ _
  obtain ⟨b, q, rfl, hb1, hb2, hC, hL⟩ := h.list
  obtain ⟨⟨p1, a1, g1⟩, ⟨p2, a2, g2⟩, ⟨p4, a4, g4⟩, ⟨p3, a3, g3⟩, ⟨v, a5, g5⟩, a6⟩ := hC
  have hrun : ∀ {α : Type} [CVal α] {M : Mem} {k : Nat} {x : α}, FieldIs M (.obj b 0) ((k : Nat) : Int) α x →
      (Ptr.add (.obj b 0) 1 ((k : Nat) : Int)).run M = .ok (.obj b ((k : Nat) : Int), M) ∧
        (Mem.load α (.obj b ((k : Nat) : Int))).run M = .ok (x, M) := fun h => by
    have := Tree.FieldIs.runs h
    rwa [Int.zero_add] at this
  have hlo := h.lo
  have hhr := h.hi_r
  have hrl := h.r_lt
  refine ⟨b, p1, p2, p3, p4, q, v, rfl, (hrun a1).2, (hrun a2).1, (hrun a2).2, (hrun a3).1, (hrun a3).2,
    (hrun a4).1, (hrun a4).2, (hrun a5).1, (hrun a5).2, fun t1 t2 t3 t4 t5 => ?_⟩
  have hw : ∀ i, i < r → (dropped M r).blocks[i]? = M.blocks[i]? := fun i hi => dropped_get (by omega)
  have hwm : ∀ i, i < m.blocks.size → (dropped M r).blocks[i]? = m.blocks[i]? := fun i hi =>
    (hw i (by omega)).trans (h.old i hi)
  have hk : ∀ {p : Ptr} {v : Text}, TextAt M (m.blocks.size + 1) hi p v →
      TextAt (dropped M r) (m.blocks.size + 1) hi p v := fun h =>
    h.keep (Nat.le_refl _) (Nat.le_refl _) fun i _ hi => hw i (by omega)
  have h5 : Region (dropped M r) (if (v != 0) = true then yes else no) (tail c ++ [⟨0⟩]) := by
    unfold tail
    by_cases e : c.secure = 0#i32
    · rw [if_pos e, if_neg (by rw [i32_ne_test, g5]; exact not_not.mpr e)]
      exact region_frame hno hwm
    · rw [if_neg e, if_pos (by rw [i32_ne_test, g5]; exact e)]
      exact region_frame hyes hwm
  have hsz := line_len c
  have hs' : s.length + ((c.name.val.length + c.value.val.length + c.path.val.length + c.domain.val.length + 26) +
      size l) + 1 < Mem.allocLimit := by
    unfold size at hs ⊢
    simpa only [List.map_cons, List.sum_cons] using hs
  have hsp := spelled_line (hk g1) (hk g2) (hk g3) (hk g4) h5 (t1 := t1) (t2 := t2) (t3 := t3) (t4 := t4) (t5 := t5)
  rw [← hfs] at hsp
  have hcall := hf M r _ s fmt format _ (line c) h.text rfl rfl rfl rfl h.nz (h.childless hm hc)
    (region_frame hfmt hwm) hsp (line_ne c) (by rw [List.length_append]; omega)
  have hwz : (dropped M r).blocks.size = M.blocks.size := Array.size_modify
  generalize hM' : ({ dropped M r with blocks := (dropped M r).blocks.push _ } : Mem) = M' at hcall
  have hget : ∀ i, i < r → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [← hM']
    exact (Array.getElem?_push ..).trans ((if_neg (by omega)).trans (hw i hi))
  have hq := hrun (FieldIs.same a6 (hget b (by omega)))
  refine ⟨_, M', hcall, hq.1, hq.2, fun i hi => (hget i (by omega)).trans (h.old i hi),
    h.tmp.imp fun blk h => ⟨(hget _ (by omega)).trans h.1, h.2⟩, hlo, by omega,
    hL.keep (Nat.le_refl _) (Nat.le_refl _) fun i _ hi => hget i (by omega),
    h.kids.keep (fun i _ hi => hget i (by omega)) (Nat.le_refl _) fun i _ h1 h2 => absurd h1 (by omega), ?_,
    fun i blk h1 h2 h3 => ?_, fun x hx => (List.mem_append.mp hx).elim (h.nz x) (line_nz c x)⟩
  · rw [← hM', ← hwz]
    simp [List.append_assoc]
  · rw [← hM'] at h3
    have hlt := (Array.getElem?_eq_some_iff.mp h3).1
    simp only [Array.size_push] at hlt
    rw [show ({ dropped M r with blocks := (dropped M r).blocks.push _ } : Mem).blocks[i]? = _ from
      (Array.getElem?_push ..).trans (if_neg (by omega))] at h3
    by_cases e : i = r
    · subst e
      unfold dropped at h3
      rw [Array.getElem?_modify, if_pos rfl, h.text] at h3
      cases h3
      rfl
    · exact h.dead i blk h1 e ((dropped_get e).symm.trans h3)

/-- `talloc_free` of the empty allocation: the list goes, the string stays. -/
theorem Strung.free (h : Strung m ctx hi r p l s M) (hm : ParentsIn m) (hc : TallocParent m ctx) :
    ∃ M', (Talloc.ta_free (.obj m.blocks.size 0)).run M = .ok ((), M') ∧ Grown m M' ctx ∧
      (∀ i blk, m.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → blk.dtor = none) ∧
      Region M' (.obj r 0) (s ++ [⟨0⟩]) := by
  obtain ⟨tb, htb, hl, hk, hd, hp⟩ := h.tmp
  have hlo := h.lo
  have hhr := h.hi_r
  have hrl := h.r_lt
  have hlt := (Array.getElem?_eq_some_iff.mp htb).1
  have hT : ∀ i, InTree M m.blocks.size i → m.blocks.size ≤ i ∧ i < hi := fun i hi => by
    induction hi with
    | root => omega
    | child hb hbl hbk hbp _ ih =>
      rename_i i p x _
      by_contra e
      by_cases e1 : i < m.blocks.size
      · have := Tags.parentsIn_iff.mp hm i x p ((h.old i e1).symm.trans hb) hbl hbp
        omega
      by_cases e2 : i = r
      · subst e2
        cases h.text.symm.trans hb
        have := parentOf_lt hc hbp
        omega
      · rw [h.dead i x (by omega) e2 hb] at hbl
        cases hbl
  have hall : ∀ i blk, m.blocks.size ≤ i → i < hi → M.blocks[i]? = some blk → blk.live = true →
      InTree M m.blocks.size i := fun i blk h1 h2 hb hbl => by
    by_cases e : i = m.blocks.size
    · subst e
      exact .root
    · obtain ⟨g1, -, g | ⟨j, x, e1, e2, e3, e4, e5, e6, e7⟩⟩ := h.kids i blk (by omega) h2 hb hbl
      · exact .child hb hbl g1 g .root
      · exact .child hb hbl g1 e1 (.child e4 e5 e6 e7 .root)
  have hrun : (Talloc.ta_free (.obj m.blocks.size 0)).run M =
      .ok ((), killAll M (Talloc.descendants M m.blocks.size)) := by
    unfold Talloc.ta_free
    simp only [StateT.run_bind, run_block (.inr ⟨_, tb, rfl, htb, hl, hk⟩), except_bind_ok]
    refine run_freeBlocks _ fun i hi' x hx => ?_
    have hi' := (mem_descendants hlt).mp hi'
    obtain ⟨y, hy, hyl, -⟩ := inTree_block ⟨tb, htb, hl, hk⟩ hi'
    cases hx.symm.trans hy
    by_cases e : i = m.blocks.size
    · subst e
      cases htb.symm.trans hx
      exact hd
    · have := hT i hi'
      exact (h.kids i x (by omega) this.2 hx hyl).2.1
  have hget : ∀ i, ¬ InTree M m.blocks.size i →
      (killAll M (Talloc.descendants M m.blocks.size)).blocks[i]? = M.blocks[i]? :=
    fun i hi => by rw [killAll_get, if_neg fun h => hi ((mem_descendants hlt).mp h)]
  have hnew : ∀ i x, m.blocks.size ≤ i →
      (killAll M (Talloc.descendants M m.blocks.size)).blocks[i]? = some x → x.live = true →
        x.kind = .talloc ∧ x.parent = parentOf ctx ∧ x.dtor = none := fun i x h1 hb hbl => by
    by_cases e : InTree M m.blocks.size i
    · rw [killAll_get, if_pos ((mem_descendants hlt).mpr e)] at hb
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hb; cases hb
      | some y => rw [hM] at hb; cases hb; cases hbl
    · rw [hget i e] at hb
      by_cases e1 : i < hi
      · exact absurd (hall i x h1 e1 hb hbl) e
      by_cases e2 : i = r
      · subst e2
        cases h.text.symm.trans hb
        exact ⟨rfl, rfl, rfl⟩
      · rw [h.dead i x (by omega) e2 hb] at hbl
        cases hbl
  refine ⟨_, hrun, ⟨by rw [killAll_size]; omega, fun i hi => ?_, fun i hlt' h1 hbl => ?_⟩,
    fun i x h1 hb hbl => (hnew i x h1 hb hbl).2.2, ?_⟩
  · rw [hget i fun h => by have := hT i h; omega, h.old i hi, Array.getElem?_eq_getElem hi]
  · have := hnew i _ h1 (Array.getElem?_eq_getElem hlt') hbl
    exact ⟨this.1, this.2.1⟩
  · refine ⟨r, 0, _, rfl, (hget r fun h => by have := hT r h; omega).trans h.text, rfl, by omega, ?_, ?_⟩
    · simp
    · intro i hi
      rw [show (0 : Int).toNat + i = i by simp]
      simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]

end

end Equiv.Cookies
