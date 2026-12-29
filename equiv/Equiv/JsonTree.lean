import Equiv.JsonText
import Equiv.SimFill
import Equiv.Tree

/-!
# What the port's `json_append` appends for a tree

`Writes d v ind u`: `u` is the text of JSON for the tree `v`, whose nodes
are at most `d` deep, where `ind` is the depth of indent (negative for a
text on one line). The port's `json_append` appends such a text
(`append_inv`), if it returns.

The other half says that the port's functions for a part of a tree do
return (`write_str_ok`, `add_indent_ok`) where the text is short: a step
of the C side that calls one is known by a theorem that asks for it.
-/

namespace Equiv.Json
open Aeneas Aeneas.Std Result rmpv_misc
open Equiv.Loop (cnt cat)

/-! ## The indent -/

/-- A line break and `ind` spaces, or nothing for a text on one line. -/
def indentText (ind : I32) : List U8 :=
  if ind.val < 0 then [] else 10#u8 :: List.replicate ind.val.toNat 32#u8

theorem indent_loop_inv {ind : I32} : ∀ (k : Nat) (b y : alloc.vec.Vec U8) (n : I32),
    ind.val - n.val ≤ k → json.add_indent_loop b ind n = .ok y →
    y.val = b.val ++ List.replicate (ind.val - n.val).toNat 32#u8 := by
  intro k
  induction k with
  | zero =>
    intro b y n hk h
    rw [json.add_indent_loop.eq_1, ite_eq_right (show ¬ n < ind from fun e => by
      have : n.val < ind.val := e
      omega)] at h
    simp only [Result.ok.injEq] at h
    rw [← h, show (ind.val - n.val).toNat = 0 by omega, List.replicate_zero, List.append_nil]
  | succ k ih =>
    intro b y n hk h
    rw [json.add_indent_loop.eq_1] at h
    by_cases hlt : n < ind
    · have hlt' : n.val < ind.val := hlt
      rw [ite_eq_left hlt] at h
      simp only [lift, bind_ok] at h
      obtain ⟨b1, hb1, h⟩ := bind_inv h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have hv : n1.val = n.val + 1 := IScalar.add_equiv n 1#i32 |> fun e => by
        rw [hn1] at e; exact e.2.1
      rw [ih b1 y n1 (by omega) h, xappend_inv hb1, List.append_assoc]
      congr 1
      rw [hv, show (ind.val - n.val).toNat = (ind.val - (n.val + 1)).toNat + 1 by omega,
        List.replicate_succ]
      rfl
    · have hlt' : ¬ n.val < ind.val := hlt
      rw [ite_eq_right hlt] at h
      simp only [Result.ok.injEq] at h
      rw [← h, show (ind.val - n.val).toNat = 0 by omega, List.replicate_zero, List.append_nil]

theorem add_indent_inv {b y : alloc.vec.Vec U8} {ind : I32} (h : json.add_indent b ind = .ok y) :
    y.val = b.val ++ indentText ind := by
  unfold json.add_indent at h
  unfold indentText
  by_cases hi : ind < 0#i32
  · have hi' : ind.val < 0 := hi
    rw [ite_eq_left hi] at h
    simp only [Result.ok.injEq] at h
    rw [ite_eq_left hi', ← h, List.append_nil]
  · have hi' : ¬ ind.val < 0 := hi
    rw [ite_eq_right hi] at h
    simp only [lift, bind_ok] at h
    obtain ⟨b1, hb1, h⟩ := bind_inv h
    rw [indent_loop_inv ind.val.toNat b1 y 0#i32 (by show ind.val - 0 ≤ _; omega) h,
      xappend_inv hb1, ite_eq_right hi', List.append_assoc,
      show ind.val - (0#i32 : I32).val = ind.val by show ind.val - 0 = _; omega]
    rfl

theorem indent_loop_ok {ind : I32} : ∀ (k : Nat) (b : alloc.vec.Vec U8) (n : I32),
    ind.val - n.val ≤ k → b.val.length + (ind.val - n.val).toNat + 1 < 2 ^ 22 →
    ∃ y, json.add_indent_loop b ind n = .ok y := by
  intro k
  induction k with
  | zero =>
    intro b n hk _
    rw [json.add_indent_loop.eq_1, ite_eq_right (show ¬ n < ind from fun e => by
      have : n.val < ind.val := e
      omega)]
    exact ⟨_, rfl⟩
  | succ k ih =>
    intro b n hk hb
    rw [json.add_indent_loop.eq_1]
    by_cases hlt : n < ind
    · have hlt' : n.val < ind.val := hlt
      rw [ite_eq_left hlt]
      simp only [lift, bind_ok]
      obtain ⟨b1, h1, hv1⟩ := Equiv.xappend_ok b (Array.to_slice (Array.make 1#usize [32#u8]))
        (by show _ + 1 + 1 < _; omega)
      have hl1 : b1.val.length = b.val.length + 1 := by
        rw [hv1, List.length_append]; rfl
      obtain ⟨n1, hn1, hv⟩ := spec_exists (IScalar.add_spec (x := n) (y := 1#i32)
        (by scalar_tac) (by scalar_tac))
      have hv' : n1.val = n.val + 1 := hv
      rw [h1, bind_ok, hn1, bind_ok]
      exact ih b1 n1 (by omega) (by omega)
    · rw [ite_eq_right hlt]
      exact ⟨_, rfl⟩

theorem add_indent_ok (b : alloc.vec.Vec U8) (ind : I32)
    (hb : b.val.length + (indentText ind).length + 1 < 2 ^ 22) :
    ∃ y, json.add_indent b ind = .ok y ∧ y.val = b.val ++ indentText ind := by
  have : ∃ y, json.add_indent b ind = .ok y := by
    unfold json.add_indent
    by_cases hi : ind < 0#i32
    · rw [ite_eq_left hi]; exact ⟨_, rfl⟩
    · have hi' : ¬ ind.val < 0 := hi
      rw [indentText, ite_eq_right hi', List.length_cons, List.length_replicate] at hb
      rw [ite_eq_right hi]
      simp only [lift, bind_ok]
      obtain ⟨b1, h1, hv1⟩ := Equiv.xappend_ok b (Array.to_slice (Array.make 1#usize [10#u8]))
        (by show _ + 1 + 1 < _; omega)
      have hl1 : b1.val.length = b.val.length + 1 := by
        rw [hv1, List.length_append]; rfl
      have h0 : (0#i32 : I32).val = 0 := rfl
      rw [h1, bind_ok]
      exact indent_loop_ok ind.val.toNat b1 0#i32 (by omega) (by omega)
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy, add_indent_inv hy⟩

/-! ## The writer of a string returns -/

theorem scan_ok {s : Slice U8} : ∀ (n : Nat) (cur : Usize), s.val.length - cur.val < n →
    ∃ r, json.scan_plain_loop s cur = .ok r := by
  intro n
  induction n with
  | zero => intro cur h; omega
  | succ n ih =>
    intro cur hn
    rw [json.scan_plain_loop.eq_1, Equiv.Loop.cstr_at_eq]
    simp only [bind_ok]
    by_cases h1 : cat s.val cur.val ≥ 32#u8
    · rw [ite_eq_left h1]
      by_cases h2 : cat s.val cur.val = 34#u8
      · rw [ite_eq_right (by simp [h2])]; exact ⟨_, rfl⟩
      · rw [ite_eq_left (by simpa using h2)]
        by_cases h3 : cat s.val cur.val = 92#u8
        · rw [ite_eq_right (by simp [h3])]; exact ⟨_, rfl⟩
        · rw [ite_eq_left (by simpa using h3)]
          have hp : plain (cat s.val cur.val) := ⟨h1, h2, h3⟩
          have hlt : cur.val < s.val.length :=
            Equiv.Loop.cat_lt_of_prop (P := plain) hp not_plain_zero
          have := s.property
          obtain ⟨c, hc, hcv⟩ := spec_exists (UScalar.add_spec (x := cur) (y := 1#usize)
            (by scalar_tac))
          have hcv' : c.val = cur.val + 1 := hcv
          rw [hc, bind_ok]
          exact ih c (by omega)
    · rw [ite_eq_right h1]; exact ⟨_, rfl⟩

theorem escText_length (x : U8) : 2 ≤ (escText x).length ∧ (escText x).length ≤ 6 := by
  unfold escText
  split
  · decide
  · split
    · decide
    · split <;> simp

theorem write_loop_ok {s : Slice U8} : ∀ (n : Nat) (b : alloc.vec.Vec U8) (start cur : Usize),
    (cnt s.val).length - cur.val < n → start.val ≤ (cnt s.val).length →
    ScanEnd s.val start.val cur.val →
    b.val.length + (restText s.val start.val).length + 1 < 2 ^ 22 →
    ∃ r, json.write_json_str_loop b s start cur = .ok r := by
  intro n
  induction n with
  | zero => intro b start cur h; omega
  | succ n ih =>
    intro b start cur hn hs hE hb
    have hce := hE.end_le hs
    have hcl := Equiv.Loop.cnt_length_le s.val
    rw [json.write_json_str_loop.eq_1, Equiv.Loop.cstr_at_eq]
    simp only [bind_ok]
    by_cases h0 : cat s.val cur.val = 0#u8
    · rw [ite_eq_right (by simp [h0])]; exact ⟨_, rfl⟩
    · rw [ite_eq_left (by simpa using h0)]
      have hlt := lt_of_byte hce h0
      rw [restText_scan hE hs, restText_step hlt, charText, ite_eq_right hE.stop] at hb
      simp only [List.length_append] at hb
      rw [part_length (Nat.le_trans hce hcl)] at hb
      have h_el := escText_length (cat s.val cur.val)
      rw [Equiv.index_range_ok s start cur hE.le (Nat.le_trans hce hcl), bind_ok]
      have hsv := Equiv.subslice_val s start cur
      have hsl : ∀ z : Slice U8, z.val = part s.val start.val cur.val →
          z.val.length = cur.val - start.val := fun z hz => by
        rw [hz, part_length (Nat.le_trans hce hcl)]
      obtain ⟨b1, hb1, hv1⟩ := Equiv.xappend_ok b _ (by rw [hsl _ hsv]; omega)
      have hl1 := congrArg List.length hv1
      rw [List.length_append, hsl _ hsv] at hl1
      rw [hb1, bind_ok]
      have key : ∀ z : Slice U8, z.val = escText (cat s.val cur.val) →
          ∃ b2, bstr.bstr_xappend b1 z = .ok b2 ∧
            b2.val.length = b1.val.length + (escText (cat s.val cur.val)).length := fun z hz => by
        obtain ⟨b2, h2, hv2⟩ := Equiv.xappend_ok b1 z (by rw [hz]; omega)
        exact ⟨b2, h2, by rw [hv2, List.length_append, hz]⟩
      have next : ∀ b2 : alloc.vec.Vec U8,
          b2.val.length = b1.val.length + (escText (cat s.val cur.val)).length →
          ∃ r, (do
            let start1 ← cur + 1#usize
            let cur1 ← json.scan_plain s start1
            json.write_json_str_loop b2 s start1 cur1) = ok r := by
        intro b2 hb2
        have := s.property
        obtain ⟨st1, hst1, hst⟩ := spec_exists (UScalar.add_spec (x := cur) (y := 1#usize)
          (by scalar_tac))
        have hst' : st1.val = cur.val + 1 := hst
        rw [hst1, bind_ok]
        obtain ⟨c1, hc1⟩ := scan_ok (s := s) _ st1 (Nat.lt_succ_self _)
        rw [json.scan_plain, hc1, bind_ok]
        have hE1 := scan_inv _ _ _ (Nat.lt_succ_self _) hc1
        exact ih b2 st1 c1 (by have := hE1.le; omega) (by omega) hE1 (by rw [hst']; omega)
      unfold escText at key
      by_cases h34 : cat s.val cur.val = 34#u8
      · rw [ite_eq_left h34] at key ⊢
        simp only [lift, bind_ok]
        obtain ⟨b2, h2, hl2⟩ := key (Array.to_slice (Array.make 2#usize [92#u8, 34#u8])) rfl
        rw [h2, bind_ok]
        exact next b2 (by rw [hl2, escText, ite_eq_left h34])
      rw [ite_eq_right h34] at key ⊢
      by_cases h92 : cat s.val cur.val = 92#u8
      · rw [ite_eq_left h92] at key ⊢
        simp only [lift, bind_ok]
        obtain ⟨b2, h2, hl2⟩ := key (Array.to_slice (Array.repeat 2#usize 92#u8)) rfl
        rw [h2, bind_ok]
        exact next b2 (by rw [hl2, escText, ite_eq_right h34, ite_eq_left h92])
      rw [ite_eq_right h92] at key ⊢
      rw [special_ok]
      simp only [lift, bind_ok]
      by_cases hl : letter (cat s.val cur.val) = 0#u8
      · rw [ite_eq_right (by simp [hl])] at key
        rw [ite_eq_right (by simp [hl])]
        obtain ⟨i2, hi2, hv2⟩ := shr4 (cat s.val cur.val)
        have hx : (cat s.val cur.val).val < 256 := by
          have := (cat s.val cur.val).hBounds; scalar_tac
        rw [hi2]
        simp only [bind_ok]
        rw [hex_ok i2 (by omega), hex_ok _ (by rw [and15]; omega), and15, hv2]
        simp only [bind_ok]
        obtain ⟨b2, h2, hl2⟩ := key (Array.to_slice (Array.make 6#usize [92#u8, 117#u8, 48#u8,
            48#u8,
          PrintfRun.digit ((cat s.val cur.val).val / 16),
          PrintfRun.digit ((cat s.val cur.val).val % 16)])) rfl
        rw [h2, bind_ok]
        exact next b2 (by
          rw [hl2, escText, ite_eq_right h34, ite_eq_right h92, ite_eq_right (by simp [hl])])
      · rw [ite_eq_left hl] at key
        rw [ite_eq_left (by simpa using hl)]
        obtain ⟨b2, h2, hl2⟩ := key
          (Array.to_slice (Array.make 2#usize [92#u8, letter (cat s.val cur.val)])) rfl
        rw [h2, bind_ok]
        exact next b2 (by
          rw [hl2, escText, ite_eq_right h34, ite_eq_right h92, ite_eq_left hl])

theorem write_str_ok (b : alloc.vec.Vec U8) (s : Slice U8)
    (hb : b.val.length + (strText (cnt s.val)).length + 1 < 2 ^ 22) :
    ∃ y, json.write_json_str b s = .ok y ∧ y.val = b.val ++ strText (cnt s.val) := by
  have : ∃ y, json.write_json_str b s = .ok y := by
    have hr : (strText (cnt s.val)).length = (restText s.val 0).length + 2 := by
      simp [strText, restText]
    unfold json.write_json_str
    simp only [lift, bind_ok]
    obtain ⟨b1, h1, hv1⟩ := Equiv.xappend_ok b (Array.to_slice (Array.make 1#usize [34#u8]))
      (by show _ + 1 + 1 < _; omega)
    have hl1 : b1.val.length = b.val.length + 1 := by rw [hv1, List.length_append]; rfl
    rw [h1, bind_ok]
    obtain ⟨c, hc⟩ := scan_ok (s := s) _ 0#usize (Nat.lt_succ_self _)
    rw [json.scan_plain, hc, bind_ok]
    have hE := scan_inv _ _ _ (Nat.lt_succ_self _) hc
    have h00 : (0#usize : Usize).val = 0 := rfl
    obtain ⟨⟨b2, st, cu⟩, hr2⟩ := write_loop_ok (s := s) _ b1 0#usize c (Nat.lt_succ_self _)
      (Nat.zero_le _) hE (by rw [h00]; omega)
    obtain ⟨i1, i2, i3⟩ := write_loop_inv _ _ _ _ _ (Nat.lt_succ_self _) (Nat.zero_le _) hE hr2
    dsimp only at i1 i2 i3
    have hcl := Equiv.Loop.cnt_length_le s.val
    have hl2 := congrArg List.length i3
    rw [List.length_append, List.length_append, part_length (Nat.le_trans (Nat.le_of_eq i2) hcl),
        h00] at hl2
    rw [hr2, bind_ok]
    show ∃ y, (do
      let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := st, «end» := cu }
      let b3 ← bstr.bstr_xappend b2 s2
      bstr.bstr_xappend b3 (Array.to_slice (Array.make 1#usize [34#u8]))) = ok y
    rw [Equiv.index_range_ok s st cu i1 (Nat.le_trans (Nat.le_of_eq i2) hcl), bind_ok]
    have hsv : (Equiv.subslice s st cu).val.length = cu.val - st.val := by
      rw [show (Equiv.subslice s st cu).val = part s.val st.val cu.val from
        Equiv.subslice_val s st cu, part_length (Nat.le_trans (Nat.le_of_eq i2) hcl)]
    obtain ⟨b3, h3, hv3⟩ := Equiv.xappend_ok b2 _ (by rw [hsv]; omega)
    have hl3 := congrArg List.length hv3
    rw [List.length_append, hsv] at hl3
    rw [h3, bind_ok]
    obtain ⟨b4, h4, -⟩ := Equiv.xappend_ok b3 (Array.to_slice (Array.make 1#usize [34#u8]))
      (by show _ + 1 + 1 < _; omega)
    exact ⟨b4, h4⟩
  obtain ⟨y, hy⟩ := this
  exact ⟨y, hy, write_str_inv hy⟩

/-! ## The text of a tree -/

/-- The indent of what a list holds. -/
def Next (ind nx : I32) : Prop := nx.val = if 0 ≤ ind.val then ind.val + 1 else -1

/-- What comes before the `n`th element of an object: its key. -/
def keyText (key : Bool) (l : node.MpvNodeList) (n : Nat) : List U8 :=
  if key then strText (cnt (l.keys.val[n]?.getD (alloc.vec.Vec.new U8)).val) ++ [58#u8] else []

/-- The text of the elements of `l` from the `n`th on, each on a line of
its own that starts with `g`. -/
inductive Items (W : node.MpvNode → List U8 → Prop) (key : Bool) (l : node.MpvNodeList)
    (g : List U8) : Nat → List U8 → Prop
  | done : Items W key l g l.values.val.length []
  | next {n : Nat} {w u : List U8} (hn : n < l.values.val.length) (hw : W l.values.val[n] w)
      (hk : key = true → n < l.keys.val.length) (hu : Items W key l g (n + 1) u) :
      Items W key l g n ((if n = 0 then [] else [44#u8]) ++ (g ++ (keyText key l n ++ (w ++ u))))

/-- What `isfinite` says. -/
def finite (x : U64) : Bool := (x &&& clib.INF_BITS) != clib.INF_BITS

/-- The quotes of a number: JSON has no infinity and no NaN. -/
def quoteText (x : U64) (ind : I32) : List U8 :=
  if finite x = true ∨ ind = 0#i32 then [] else [34#u8]

/-- `u` is the text of `v`, a tree at most `d` deep, at the indent
`ind`. -/
def Writes : Nat → node.MpvNode → I32 → List U8 → Prop
  | 0, _, _, _ => False
  | d + 1, v, ind, u =>
    match v with
    | .None => u = [110#u8, 117#u8, 108#u8, 108#u8]
    | .String s => u = if ind = 0#i32 then cnt s.val else strText (cnt s.val)
    | .Flag x => u = if x ≠ 0#i32 then [116#u8, 114#u8, 117#u8, 101#u8]
        else [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]
    | .Int64 x => u = PrintfRun.intText x
    | .Double x => ∃ f, cfloat.format_f x = .ok f ∧
        u = quoteText x ind ++ f.val ++ quoteText x ind
    | .NodeArray l => ∃ nx w, Next ind nx ∧
        Items (fun v u => Writes d v nx u) false l (indentText nx) 0 w ∧
        u = [91#u8] ++ (w ++ (indentText ind ++ [93#u8]))
    | .NodeMap l => ∃ nx w, Next ind nx ∧
        Items (fun v u => Writes d v nx u) true l (indentText nx) 0 w ∧
        u = [123#u8] ++ (w ++ (indentText ind ++ [125#u8]))
    | .ByteArray _ => u = []

/-- What the writer returns: a byte array has no text. -/
def code : node.MpvNode → I32
  | .ByteArray _ => (-1)#i32
  | _ => 0#i32

/-- `v` is at most `d` deep. -/
def Deep : Nat → node.MpvNode → Prop
  | 0, _ => False
  | d + 1, v =>
    match v with
    | .NodeArray l => ∀ x ∈ l.values.val, Deep d x
    | .NodeMap l => ∀ x ∈ l.values.val, Deep d x
    | _ => True

/-! ## The port's writer of a tree -/

theorem vec_index_inv {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  by_cases hi : i.val < v.val.length
  · rw [Equiv.Tree.vec_index_ok v i hi] at h
    simp only [Result.ok.injEq] at h
    exact ⟨hi, h.symm⟩
  · exfalso
    rw [alloc.vec.Vec.index_slice_index] at h
    unfold alloc.vec.Vec.index_usize at h
    have : v[i.val]? = none := by
      show v.val[i.val]? = none
      exact List.getElem?_eq_none (by omega)
    simp [this] at h

theorem list_inv {d : Nat} {l : node.MpvNodeList} {key : Bool} {nx : I32}
    (ih : ∀ x ∈ l.values.val, ∀ (b : alloc.vec.Vec U8) (r : I32 × alloc.vec.Vec U8),
      json.json_append b x nx = .ok r → ∃ u, Writes d x nx u ∧ r.2.val = b.val ++ u) :
    ∀ (k : Nat) (b y : alloc.vec.Vec U8) (n : Usize), l.values.val.length - n.val < k →
      n.val ≤ l.values.val.length → json.append_list_loop b l key nx n = .ok y →
      ∃ u, Items (fun v u => Writes d v nx u) key l (indentText nx) n.val u ∧
        y.val = b.val ++ u := by
  intro k
  induction k with
  | zero => intro b y n h; omega
  | succ k ihk =>
    intro b y n hk hn h
    rw [json.append_list_loop.eq_1] at h
    dsimp only at h
    have hlen : (alloc.vec.Vec.len l.values).val = l.values.val.length := by simp
    by_cases hlt : n < alloc.vec.Vec.len l.values
    · have hlt' : n.val < l.values.val.length := by
        have : n.val < (alloc.vec.Vec.len l.values).val := hlt
        omega
      rw [ite_eq_left hlt] at h
      obtain ⟨b1, hb1, h⟩ := bind_inv h
      have hb1' : b1.val = b.val ++ if n.val = 0 then [] else [44#u8] := by
        by_cases h0 : n = 0#usize
        · have : n.val = 0 := by rw [h0]; rfl
          rw [ite_eq_right (by simp [h0])] at hb1
          simp only [Result.ok.injEq] at hb1
          rw [ite_eq_left this, ← hb1, List.append_nil]
        · have : ¬ n.val = 0 := fun e => h0 (UScalar.eq_of_val_eq e)
          rw [ite_eq_left (by simpa using h0)] at hb1
          simp only [lift, bind_ok] at hb1
          rw [ite_eq_right this]
          exact xappend_inv hb1
      obtain ⟨b2, hb2, h⟩ := bind_inv h
      replace hb2 := add_indent_inv hb2
      obtain ⟨b3, hb3, h⟩ := bind_inv h
      have hb3' : b3.val = b2.val ++ keyText key l n.val ∧
          (key = true → n.val < l.keys.val.length) := by
        unfold keyText
        cases key with
        | false =>
          rw [ite_eq_right (by simp)] at hb3 ⊢
          simp only [Result.ok.injEq] at hb3
          rw [← hb3, List.append_nil]
          exact ⟨rfl, fun h => by cases h⟩
        | true =>
          rw [ite_eq_left rfl] at hb3 ⊢
          obtain ⟨v, hv, hb3⟩ := bind_inv hb3
          obtain ⟨hi, rfl⟩ := vec_index_inv hv
          obtain ⟨b4, hb4, hb3⟩ := bind_inv hb3
          simp only [lift, bind_ok] at hb3
          refine ⟨?_, fun _ => hi⟩
          rw [xappend_inv hb3, write_str_inv hb4, Equiv.Tree.deref_val, List.getElem?_eq_getElem hi,
            List.append_assoc]
          rfl
      obtain ⟨mn, hmn, h⟩ := bind_inv h
      obtain ⟨hi, rfl⟩ := vec_index_inv hmn
      obtain ⟨⟨r, b4⟩, hb4, h⟩ := bind_inv h
      obtain ⟨w, hw, hb4'⟩ := ih _ (List.getElem_mem hi) _ _ hb4
      dsimp only at h hb4'
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      have hv : n1.val = n.val + 1 := UScalar.add_equiv n 1#usize |> fun e => by
        rw [hn1] at e; exact e.2.1
      obtain ⟨u, hu, hy⟩ := ihk b4 y n1 (by omega) (by omega) h
      rw [hv] at hu
      refine ⟨_, .next hi hw hb3'.2 hu, ?_⟩
      rw [hy, hb4', hb3'.1, hb2, hb1']
      simp only [List.append_assoc]
    · have hlt' : ¬ n.val < l.values.val.length := fun h' => hlt (by
        show n.val < (alloc.vec.Vec.len l.values).val; omega)
      rw [ite_eq_right hlt] at h
      simp only [Result.ok.injEq] at h
      have : n.val = l.values.val.length := by omega
      rw [this]
      exact ⟨[], .done, by rw [h, List.append_nil]⟩

theorem next_inv {ind nx : I32}
    (h : (if ind >= 0#i32 then ind + 1#i32 else ok (-1)#i32) = Result.ok nx) : Next ind nx := by
  unfold Next
  by_cases h0 : ind >= 0#i32
  · have h0' : 0 ≤ ind.val := h0
    rw [ite_eq_left h0] at h
    rw [ite_eq_left h0']
    have := IScalar.add_equiv ind 1#i32
    rw [h] at this
    exact this.2.1
  · have h0' : ¬ 0 ≤ ind.val := h0
    rw [ite_eq_right h0] at h
    simp only [Result.ok.injEq] at h
    rw [ite_eq_right h0', ← h]
    rfl

theorem container_inv {d : Nat} {l : node.MpvNodeList} {key : Bool} {ind : I32}
    {b y : alloc.vec.Vec U8}
    (ih : ∀ x ∈ l.values.val, ∀ nx (b : alloc.vec.Vec U8) (r : I32 × alloc.vec.Vec U8),
      json.json_append b x nx = .ok r → ∃ u, Writes d x nx u ∧ r.2.val = b.val ++ u)
    (h : json.append_container b l key ind = .ok y) :
    ∃ nx w, Next ind nx ∧ Items (fun v u => Writes d v nx u) key l (indentText nx) 0 w ∧
      y.val = b.val ++ ([if key then 123#u8 else 91#u8] ++
        (w ++ (indentText ind ++ [if key then 125#u8 else 93#u8]))) := by
  rw [json.append_container.eq_1] at h
  cases key <;> simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h ⊢ <;>
  · obtain ⟨b1, hb1, h⟩ := bind_inv h
    obtain ⟨nx, hnx, h⟩ := bind_inv h
    obtain ⟨b2, hb2, h⟩ := bind_inv h
    obtain ⟨b3, hb3, h⟩ := bind_inv h
    rw [json.append_list.eq_1] at hb2
    obtain ⟨w, hw, hy⟩ := list_inv (fun x hx => ih x hx nx) _ _ _ _ (Nat.lt_succ_self _)
      (Nat.zero_le _) hb2
    refine ⟨nx, w, next_inv hnx, hw, ?_⟩
    rw [xappend_inv h, add_indent_inv hb3, hy, xappend_inv hb1]
    simp only [List.append_assoc]
    rfl

theorem isfinite_ok (x : U64) : clib.isfinite x = .ok (finite x) := by
  unfold clib.isfinite finite
  simp only [lift, bind_ok]

theorem double_inv {b y : alloc.vec.Vec U8} {x : U64} {ind : I32}
    (h : json.append_double b x ind = .ok y) : ∃ f, cfloat.format_f x = .ok f ∧
      y.val = b.val ++ (quoteText x ind ++ f.val ++ quoteText x ind) := by
  unfold json.append_double at h
  rw [isfinite_ok] at h
  simp only [bind_ok] at h
  obtain ⟨q, hq, h⟩ := bind_inv h
  have hq' : q.val = quoteText x ind := by
    unfold quoteText
    by_cases h1 : finite x = true
    · rw [ite_eq_left h1] at hq
      simp only [Result.ok.injEq] at hq
      rw [ite_eq_left (.inl h1), ← hq]
      rfl
    · rw [ite_eq_right h1] at hq
      by_cases h2 : ind = 0#i32
      · rw [ite_eq_left h2] at hq
        simp only [Result.ok.injEq] at hq
        rw [ite_eq_left (.inr h2), ← hq]
        rfl
      · rw [ite_eq_right h2] at hq
        simp only [Result.ok.injEq] at hq
        rw [ite_eq_right (by simp [h1, h2]), ← hq]
        rfl
  obtain ⟨b2, hb2, h⟩ := bind_inv h
  obtain ⟨f, hf, h⟩ := bind_inv h
  obtain ⟨b3, hb3, h⟩ := bind_inv h
  refine ⟨f, hf, ?_⟩
  rw [xappend_inv h, xappend_inv hb3, xappend_inv hb2, Equiv.Tree.deref_val, hq']
  simp only [List.append_assoc]

theorem lift_inv {b y : alloc.vec.Vec U8} {c : I32} {x : Result (alloc.vec.Vec U8)}
    {r : I32 × alloc.vec.Vec U8} (h : (do let b1 ← x; ok (c, b1)) = Result.ok r) :
    x = .ok r.2 ∧ r.1 = c := by
  obtain ⟨b1, hb1, h⟩ := bind_inv h
  simp only [Result.ok.injEq] at h
  rw [← h]
  exact ⟨hb1, rfl⟩

/-- What the port's `json_append` returns for a tree, if it does. -/
theorem append_inv : ∀ (d : Nat) (v : node.MpvNode), Deep d v →
    ∀ (ind : I32) (b : alloc.vec.Vec U8) (r : I32 × alloc.vec.Vec U8),
      json.json_append b v ind = .ok r → ∃ u, Writes d v ind u ∧ r.2.val = b.val ++ u ∧
        r.1 = code v := by
  intro d
  induction d with
  | zero => intro v h; exact h.elim
  | succ d ih =>
    intro v hd ind b r h
    rw [json.json_append.eq_def] at h
    cases v with
    | None =>
      simp only [lift, bind_ok] at h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      exact ⟨_, rfl, xappend_inv h, hc⟩
    | String s =>
      dsimp only at h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      refine ⟨_, rfl, ?_, hc⟩
      unfold json.append_string at h
      by_cases h0 : ind = 0#i32
      · rw [ite_eq_left h0] at h ⊢
        obtain ⟨z, hz, h⟩ := bind_inv h
        obtain ⟨z', hz', hzv⟩ := Equiv.bstr0_ok (alloc.vec.Vec.deref s)
        rw [hz] at hz'
        simp only [Result.ok.injEq] at hz'
        rw [xappend_inv h, hz', hzv, Equiv.Tree.deref_val]
      · rw [ite_eq_right h0] at h ⊢
        rw [write_str_inv h, Equiv.Tree.deref_val]
    | Flag x =>
      dsimp only at h
      by_cases h0 : x = 0#i32
      · rw [ite_eq_right (by simp [h0])] at h
        simp only [lift, bind_ok] at h
        obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
        exact ⟨_, rfl, by rw [ite_eq_right (by simp [h0])]; exact xappend_inv h, hc⟩
      · rw [ite_eq_left (by simpa using h0)] at h
        simp only [lift, bind_ok] at h
        obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
        exact ⟨_, rfl, by rw [ite_eq_left h0]; exact xappend_inv h, hc⟩
    | Int64 x =>
      dsimp only at h
      obtain ⟨z, hz, h⟩ := bind_inv h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      obtain ⟨z', hz', hzv⟩ := PrintfRun.format_d_ok x
      rw [hz] at hz'
      simp only [Result.ok.injEq] at hz'
      exact ⟨_, rfl, by rw [xappend_inv h, Equiv.Tree.deref_val, hz', hzv], hc⟩
    | Double x =>
      dsimp only at h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      obtain ⟨f, hf, hy⟩ := double_inv h
      exact ⟨_, ⟨f, hf, rfl⟩, hy, hc⟩
    | NodeArray l =>
      dsimp only at h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      obtain ⟨nx, w, h1, h2, h3⟩ := container_inv (fun x hx nx b r hr => by
        obtain ⟨u, hu, hb, -⟩ := ih x (hd x hx) nx b r hr
        exact ⟨u, hu, hb⟩) h
      exact ⟨_, ⟨nx, w, h1, h2, rfl⟩, h3, hc⟩
    | NodeMap l =>
      dsimp only at h
      obtain ⟨h, hc⟩ := lift_inv (y := b) (b := b) h
      obtain ⟨nx, w, h1, h2, h3⟩ := container_inv (fun x hx nx b r hr => by
        obtain ⟨u, hu, hb, -⟩ := ih x (hd x hx) nx b r hr
        exact ⟨u, hu, hb⟩) h
      exact ⟨_, ⟨nx, w, h1, h2, rfl⟩, h3, hc⟩
    | ByteArray x =>
      simp only [Result.ok.injEq] at h
      rw [← h]
      exact ⟨[], rfl, by simp, rfl⟩

end Equiv.Json
