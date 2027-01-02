import CommonEquiv.Qsort
import CommonEquiv.PlaylistShuffle

/-!
# The entries of a list sorted

* `qsort_back`: the port's `qsort` comes back, with the same number of
  elements, each one of those it was given.
* `cmp_says`, `cmp_dead`: one call of `cmp_unshuffle` on two places of the
  array.
* `Table.arranged`: the table after the array holds other entries.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize Slice)

/-! ## The port's sort comes back -/

section
variable {T C : Type} {S : T → Prop} {copy : Aeneas.Std.core.marker.Copy T} {inst : rmpv_common.clib.Compar C T} {c : C}

/-- A step of the port that comes back. -/
theorem go {α β : Type} {x : Aeneas.Std.Result α} {v : α} {f : α → Aeneas.Std.Result β} {r : Aeneas.Std.Result β} (h : x = .ok v) (k : f v = r) :
    Aeneas.Std.bind x f = r := (congrArg (Aeneas.Std.bind · f) h).trans ((Aeneas.Std.bind_ok _ _).trans k)

/-- A slice of `n` elements, all in `S`. -/
def Of (S : T → Prop) (n : Nat) (s : Slice T) : Prop := s.val.length = n ∧ ∀ t ∈ s.val, S t

theorem Of.at {s : Slice T} {n : Nat} (h : Of S n s) {i : Usize} (hi : i.val < n) : ∃ t, Slice.index_usize s i = .ok t ∧ S t := by
  obtain ⟨t, h1, h2⟩ := Equiv.spec_exists (Slice.index_usize_spec s i (by show i.val < s.val.length; rw [h.1]; exact hi))
  refine ⟨t, h1, h.2 t ?_⟩
  rw [h2]
  simp

theorem Of.set {s : Slice T} {n : Nat} (h : Of S n s) {i : Usize} (hi : i.val < n) {t : T} (ht : S t) :
    ∃ s', Slice.update s i t = .ok s' ∧ Of S n s' := by
  obtain ⟨s', h1, h2⟩ := Equiv.spec_exists (Slice.update_spec s i t (by show i.val < s.val.length; rw [h.1]; exact hi))
  refine ⟨s', h1, ?_, fun x hx => ?_⟩
  · rw [h2, Slice.set_val_eq, List.length_set]; exact h.1
  · rw [h2, Slice.set_val_eq] at hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.2 x hx
    · exact ht

theorem add_ok {a b : Usize} {n : Nat} {s : Slice T} (hs : s.val.length = n) (h : a.val + b.val ≤ n) :
    ∃ z : Usize, (a + b : Aeneas.Std.Result Usize) = .ok z ∧ z.val = a.val + b.val := by
  have hb : s.val.length ≤ Usize.max := s.property
  exact Equiv.spec_exists (Usize.add_spec (x := a) (y := b) (by omega))

theorem copy_back_ok {n len : Nat} {tmp : Slice T} (ht : Of S n tmp) {start k : Usize} (hk : k.val ≤ n) :
    ∀ (d : Nat) (b : Slice T) (i : Usize), Of S len b → k.val - i.val = d → start.val + k.val ≤ len →
      ∃ b', rmpv_common.clib.copy_back_loop tmp b start k i = .ok b' ∧ Of S len b' := by
  intro d
  induction d with
  | zero =>
    intro b i hb hd _
    rw [rmpv_common.clib.copy_back_loop, ite_eq_right (show ¬ i < k from fun h => by have : i.val < k.val := h; omega)]
    exact ⟨b, rfl, hb⟩
  | succ d ih =>
    intro b i hb hd hl
    rw [rmpv_common.clib.copy_back_loop, ite_eq_left (show i < k from show i.val < k.val by omega)]
    obtain ⟨t, h1, h2⟩ := ht.at (i := i) (by omega)
    obtain ⟨z, h3, h4⟩ := add_ok (a := start) (b := i) hb.1 (by omega)
    obtain ⟨b1, h5, h6⟩ := hb.set (i := z) (by omega) h2
    have hmax : k.val ≤ Usize.max := k.hBounds |> fun h => by scalar_tac
    obtain ⟨i2, h7, h8⟩ := Equiv.spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by have : (1#usize).val = 1 := rfl; omega))
    have h8' : i2.val = i.val + 1 := h8
    rw [h1, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok, h5, Aeneas.Std.bind_ok, h7, Aeneas.Std.bind_ok]
    exact ih b1 i2 h6 (by omega) hl

theorem merge1_ok {n len : Nat} {b : Slice T} (hb : Of S len b) {mid : Usize} (hm : mid.val ≤ len) :
    ∀ (d : Nat) (tmp : Slice T) (b1 out : Usize), Of S n tmp → mid.val - b1.val = d → out.val + (mid.val - b1.val) ≤ n →
      ∃ o tmp', rmpv_common.clib.merge_loop1 tmp b mid b1 out = .ok (o, tmp') ∧ Of S n tmp' ∧ o.val = out.val + (mid.val - b1.val) := by
  intro d
  induction d with
  | zero =>
    intro tmp b1 out ht hd _
    rw [rmpv_common.clib.merge_loop1, ite_eq_right (show ¬ b1 < mid from fun h => by have : b1.val < mid.val := h; omega)]
    exact ⟨out, tmp, rfl, ht, by omega⟩
  | succ d ih =>
    intro tmp b1 out ht hd hl
    rw [rmpv_common.clib.merge_loop1, ite_eq_left (show b1 < mid from show b1.val < mid.val by omega)]
    obtain ⟨t, h1, h2⟩ := hb.at (i := b1) (by omega)
    obtain ⟨t1, h3, h4⟩ := ht.set (i := out) (by omega) h2
    obtain ⟨z, h5, h6⟩ := add_ok (a := b1) (b := 1#usize) hb.1 (by show b1.val + 1 ≤ len; omega)
    obtain ⟨y, h7, h8⟩ := add_ok (a := out) (b := 1#usize) ht.1 (by show out.val + 1 ≤ n; omega)
    have h6' : z.val = b1.val + 1 := h6
    have h8' : y.val = out.val + 1 := h8
    rw [h1, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok, h5, Aeneas.Std.bind_ok, h7, Aeneas.Std.bind_ok]
    obtain ⟨o, t2, g1, g2, g3⟩ := ih t1 z y h4 (by omega) (by omega)
    exact ⟨o, t2, g1, g2, by omega⟩

/-- The comparison comes back on the elements in `S`. -/
def Total (S : T → Prop) (inst : rmpv_common.clib.Compar C T) (c : C) : Prop := ∀ s t, S s → S t → ∃ v, inst.compar c s t = .ok v

theorem merge0_ok (hc : Total S inst c) {n len : Nat} {b : Slice T} (hb : Of S len b) {mid en : Usize} (hm : mid.val ≤ len) (he : en.val ≤ len) :
    ∀ (d : Nat) (tmp : Slice T) (b1 b2 out : Usize), Of S n tmp → (mid.val - b1.val) + (en.val - b2.val) = d → b1.val ≤ mid.val → b2.val ≤ en.val →
      out.val + d ≤ n →
      ∃ tmp' b1' o, rmpv_common.clib.merge_loop0 inst c tmp b mid en b1 b2 out = .ok (tmp', b1', o) ∧ Of S n tmp' ∧
        b1'.val ≤ mid.val ∧ o.val + (mid.val - b1'.val) ≤ out.val + d := by
  intro d
  induction d with
  | zero =>
    intro tmp b1 b2 out ht hd h1 h2 _
    rw [rmpv_common.clib.merge_loop0, ite_eq_right (show ¬ b1 < mid from fun h => by have : b1.val < mid.val := h; omega)]
    exact ⟨tmp, b1, out, rfl, ht, h1, by omega⟩
  | succ d ih =>
    intro tmp b1 b2 out ht hd h1 h2 hl
    rw [rmpv_common.clib.merge_loop0]
    by_cases g1 : b1 < mid
    swap
    · rw [ite_eq_right g1]; exact ⟨tmp, b1, out, rfl, ht, h1, by omega⟩
    rw [ite_eq_left g1]
    by_cases g2 : b2 < en
    swap
    · rw [ite_eq_right g2]; exact ⟨tmp, b1, out, rfl, ht, h1, by omega⟩
    rw [ite_eq_left g2]
    have g1' : b1.val < mid.val := g1
    have g2' : b2.val < en.val := g2
    obtain ⟨s, e1, e2⟩ := hb.at (i := b1) (by omega)
    obtain ⟨t, e3, e4⟩ := hb.at (i := b2) (by omega)
    obtain ⟨v, e5⟩ := hc s t e2 e4
    obtain ⟨y, h7, h8⟩ := add_ok (a := out) (b := 1#usize) ht.1 (by show out.val + 1 ≤ n; omega)
    have h8' : y.val = out.val + 1 := h8
    rw [e1, Aeneas.Std.bind_ok, e3, Aeneas.Std.bind_ok, e5, Aeneas.Std.bind_ok]
    by_cases hv : v <= 0#i32
    · obtain ⟨t1, h3, h4⟩ := ht.set (i := out) (by omega) e2
      obtain ⟨z, h5, h6⟩ := add_ok (a := b1) (b := 1#usize) hb.1 (by show b1.val + 1 ≤ len; omega)
      have h6' : z.val = b1.val + 1 := h6
      obtain ⟨a1, a2, a3, k1, k2, k3, k4⟩ := ih t1 z b2 y h4 (by omega) (by omega) h2 (by omega)
      exact ⟨a1, a2, a3, go ((ite_eq_left hv).trans (go h3 (go h5 rfl))) (go h7 k1), k2, k3, by omega⟩
    · obtain ⟨t1, h3, h4⟩ := ht.set (i := out) (by omega) e4
      obtain ⟨z, h5, h6⟩ := add_ok (a := b2) (b := 1#usize) hb.1 (by show b2.val + 1 ≤ len; omega)
      have h6' : z.val = b2.val + 1 := h6
      obtain ⟨a1, a2, a3, k1, k2, k3, k4⟩ := ih t1 b1 z y h4 (by omega) h1 (by omega) (by omega)
      exact ⟨a1, a2, a3, go ((ite_eq_right hv).trans (go h3 (go h5 rfl))) (go h7 k1), k2, k3, by omega⟩

theorem msort_ok (hc : Total S inst c) {len : Nat} :
    ∀ (k : Nat) (n start : Usize) (tmp b : Slice T), n.val ≤ k → Of S len tmp → Of S len b → start.val + n.val ≤ len →
      ∃ tmp' b', rmpv_common.clib.msort_with_tmp copy inst c tmp b start n = .ok (tmp', b') ∧ Of S len tmp' ∧ Of S len b' := by
  intro k
  induction k with
  | zero =>
    intro n start tmp b hk ht hb _
    rw [rmpv_common.clib.msort_with_tmp, ite_eq_left (show n <= 1#usize from show n.val ≤ 1 by omega)]
    exact ⟨tmp, b, rfl, ht, hb⟩
  | succ k ih =>
    intro n start tmp b hk ht hb hl
    rw [rmpv_common.clib.msort_with_tmp]
    by_cases h1 : n <= 1#usize
    · rw [ite_eq_left h1]; exact ⟨tmp, b, rfl, ht, hb⟩
    rw [ite_eq_right h1]
    have h1' : ¬ n.val ≤ 1 := h1
    obtain ⟨n1, a1, a2⟩ := Equiv.spec_exists (Usize.div_spec n (y := 2#usize) (by decide))
    have a2' : n1.val = n.val / 2 := a2
    obtain ⟨n2, b1, b2⟩ := Equiv.spec_exists (Usize.sub_spec (x := n) (y := n1) (by omega))
    have b2' : n2.val = n.val - n1.val := by omega
    obtain ⟨i, c1, c2⟩ := add_ok (a := start) (b := n1) hb.1 (by omega)
    obtain ⟨i1, d1, d2⟩ := add_ok (a := start) (b := n) hb.1 (by omega)
    obtain ⟨t1, x1, e1, e2, e3⟩ := ih n1 start tmp b (by omega) ht hb (by omega)
    obtain ⟨t2, x2, f1, f2, f3⟩ := ih n2 i t1 x1 (by omega) e2 e3 (by omega)
    obtain ⟨t3, q, o, g1, g2, g3, g4⟩ := merge0_ok hc f3 (mid := i) (en := i1) (by omega) (by omega) _ t2 start i 0#usize f2 rfl (by omega) (by omega)
      (by show 0 + _ ≤ len; omega)
    have g4' : o.val + (i.val - q.val) ≤ 0 + ((i.val - start.val) + (i1.val - i.val)) := g4
    obtain ⟨o2, t4, k1, k2, k3⟩ := merge1_ok f3 (mid := i) (by omega) _ t3 q o g2 rfl (by omega)
    obtain ⟨x3, l1, l2⟩ := copy_back_ok k2 (start := start) (k := o2) (by omega) _ x2 0#usize f3 rfl (by omega)
    refine ⟨t4, x3, ?_, k2, l2⟩
    exact go a1 (go b1 (go e1 (go c1 (go f1 (go d1 (go (go g1 k1) (go l1 rfl)))))))

theorem fill_ok {base : Slice T} {n : Usize} (hb : Of S n.val base) (h0 : 0 < n.val) :
    ∀ (d : Nat) (tmp : Aeneas.Std.alloc.vec.Vec T), n.val - tmp.val.length = d → tmp.val.length ≤ n.val → (∀ t ∈ tmp.val, S t) →
      ∃ v, rmpv_common.clib.qsort_loop base n tmp = .ok v ∧ v.val.length = n.val ∧ ∀ t ∈ v.val, S t := by
  intro d
  induction d with
  | zero =>
    intro tmp hd hl hs
    have e : (Aeneas.Std.alloc.vec.Vec.len tmp).val = tmp.val.length := Aeneas.Std.alloc.vec.Vec.len_val tmp
    rw [rmpv_common.clib.qsort_loop]
    rw [ite_eq_right (show ¬ Aeneas.Std.alloc.vec.Vec.len tmp < n from fun h => by have : (Aeneas.Std.alloc.vec.Vec.len tmp).val < n.val := h; omega)]
    exact ⟨tmp, rfl, by omega, hs⟩
  | succ d ih =>
    intro tmp hd hl hs
    have e : (Aeneas.Std.alloc.vec.Vec.len tmp).val = tmp.val.length := Aeneas.Std.alloc.vec.Vec.len_val tmp
    rw [rmpv_common.clib.qsort_loop]
    rw [ite_eq_left (show Aeneas.Std.alloc.vec.Vec.len tmp < n from show (Aeneas.Std.alloc.vec.Vec.len tmp).val < n.val by omega)]
    obtain ⟨t, h1, h2⟩ := hb.at (i := 0#usize) h0
    have hmax : n.val ≤ Usize.max := by scalar_tac
    obtain ⟨v, h3, h4⟩ := Equiv.spec_exists (Aeneas.Std.alloc.vec.Vec.push_spec tmp t (by show tmp.val.length < _; omega))
    have h4' : v.val = tmp.val ++ [t] := by simpa using h4
    rw [h1, Aeneas.Std.bind_ok, h3, Aeneas.Std.bind_ok]
    refine ih v (by rw [h4']; simp; omega) (by rw [h4']; simp; omega) fun x hx => ?_
    rw [h4'] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hs x hx
    · rw [List.mem_singleton.mp hx]; exact h2

/-- The port's `qsort` comes back where its comparison does. -/
theorem qsort_back {base : Slice T} (hc : 2 ≤ base.val.length → Total (· ∈ base.val) inst c) :
    ∃ out, rmpv_common.clib.qsort copy inst base c = .ok out ∧ out.val.length = base.val.length ∧ ∀ t ∈ out.val, t ∈ base.val := by
  have e : (Slice.len base).val = base.val.length := Slice.len_val base
  have hb : Of (· ∈ base.val) (Slice.len base).val base := ⟨e.symm, fun _ h => h⟩
  rw [rmpv_common.clib.qsort]
  by_cases h : Slice.len base <= 1#usize
  · rw [ite_eq_left h]; exact ⟨base, rfl, rfl, fun _ h => h⟩
  rw [ite_eq_right h]
  have h' : ¬ (Slice.len base).val ≤ 1 := h
  obtain ⟨v, h1, h2, h3⟩ := fill_ok hb (by omega) _ (Aeneas.Std.alloc.vec.Vec.new T) rfl (by simp) (by simp)
  obtain ⟨t1, b1, h4, -, h5⟩ := msort_ok (copy := copy) (hc (by omega)) _ (Slice.len base) 0#usize (Aeneas.Std.alloc.vec.Vec.deref_mut v).1 base (Nat.le_refl _) ⟨h2, h3⟩ hb
    (by show 0 + _ ≤ _; omega)
  exact ⟨b1, go h1 (go (v := Aeneas.Std.alloc.vec.Vec.deref_mut v) rfl (go h4 rfl)), h5.1.trans e, h5.2⟩
end

/-! ## One comparison -/

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {M : Mem} {w : Playlists} {a b : Ptr} {s t : EntryPtr} {e1 e2 : Entry}

/-- What the port's comparison says of two entries. -/
def order (e1 e2 : Entry) : Aeneas.Std.I32 :=
  if 0 ≤ e1.original_index.val ∧ e1.original_index ≠ e2.original_index then
    if e1.original_index = e2.original_index then 0#i32 else if e1.original_index > e2.original_index then 1#i32 else (-1)#i32
  else if e1.pl_index = e2.pl_index then 0#i32 else if e1.pl_index > e2.pl_index then 1#i32 else (-1)#i32

theorem cmp_int_eq (x y : Aeneas.Std.I32) :
    rmpv_common.playlist.cmp_int x y = .ok (if x = y then 0#i32 else if x > y then 1#i32 else (-1)#i32) := by
  unfold rmpv_common.playlist.cmp_int
  split
  · rfl
  · split <;> rfl

theorem cmp_port (h1 : w.entries.val[s.id.val]? = some (some e1)) (h2 : w.entries.val[t.id.val]? = some (some e2)) :
    rmpv_common.playlist.cmp_unshuffle w s t = .ok (order e1 e2) := by
  unfold rmpv_common.playlist.cmp_unshuffle order
  rw [entry_ref_ok h1, Aeneas.Std.bind_ok, entry_ref_ok h2, Aeneas.Std.bind_ok]
  by_cases c1 : 0 ≤ e1.original_index.val
  · rw [ite_eq_left (show e1.original_index >= 0#i32 from c1)]
    by_cases c2 : e1.original_index = e2.original_index
    · rw [ite_eq_right (by simp [c2]), ite_eq_right (fun h => h.2 c2), cmp_int_eq]
    · rw [ite_eq_left (by simp [c2]), ite_eq_left ⟨c1, c2⟩, cmp_int_eq]
  · rw [ite_eq_right (show ¬ e1.original_index >= 0#i32 from c1), ite_eq_right (fun h => c1 h.1), cmp_int_eq]

/-- C's `MPCMP` of two numbers. -/
theorem cmp_int_c (x y : Aeneas.Std.I32) :
    (if (ci32 x == ci32 y) = true then (0 : I32) else if (decide (ci32 x > ci32 y)) = true then (1 : I32) else SInt.ofInt 32 (-1)).toInt =
      (if x = y then 0#i32 else if x > y then 1#i32 else (-1)#i32 : Aeneas.Std.I32).val := by
  rw [ci32_beq, ci32_gt]
  by_cases h1 : x = y
  · simp only [h1, decide_true, ite_true]; rfl
  · by_cases h2 : x > y
    · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]; rfl
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ite_false]; rfl

/-- The two loads of a member of an entry. -/
theorem runs {m : Mem} {k o : Nat} {v : I32} (h : FieldIs m (.obj k 0) (o : Int) I32 v) {β : Type} (f : I32 → Achates.M β) :
    ((Ptr.add (.obj k 0) 1 (o : Int)) >>= fun q => Mem.load I32 q >>= f).run m = (f v).run m := by
  obtain ⟨h1, h2⟩ := FieldIs.rd h
  rw [run_bind_of_ok h1, run_bind_of_ok h2]

theorem cmp_says (ha : (Mem.load Ptr a).run M = .ok (.obj (N.ent s.id.val) 0, M)) (hb : (Mem.load Ptr b).run M = .ok (.obj (N.ent t.id.val) 0, M))
    (h1 : EntAt N M s.id.val e1) (h2 : EntAt N M t.id.val e2) (fuel : Nat) :
    Equiv.Contract.Says (order e1 e2) M ((Common.Common.Playlist_c.cmp_unshuffle fuel a b).run M) := by
  have o1 := fun f => runs (β := I32) h1.original f
  have o2 := fun f => runs (β := I32) h2.original f
  have p1 := fun f => runs (β := I32) h1.pl_index f
  have p2 := fun f => runs (β := I32) h2.pl_index f
  simp only [Int.cast_ofNat_Int] at o1 o2 p1 p2
  unfold Common.Common.Playlist_c.cmp_unshuffle order
  rw [run_bind_of_ok ha, run_bind_of_ok hb, o1]
  have fin : ∀ x y : Aeneas.Std.I32, Equiv.Contract.Says (if x = y then 0#i32 else if x > y then 1#i32 else (-1)#i32) M
      (Except.ok ((if (ci32 x == ci32 y) = true then (0 : I32) else if (decide (ci32 x > ci32 y)) = true then (1 : I32) else SInt.ofInt 32 (-1)), M)) :=
    fun x y => ⟨_, rfl, cmp_int_c _ _⟩
  by_cases c1 : 0 ≤ e1.original_index.val
  · rw [ite_eq_left ((ge_zero (ci32 e1.original_index)).mpr c1), o1, o2, ci32_ne]
    dsimp only
    by_cases c2 : e1.original_index = e2.original_index
    · rw [ite_eq_right (show ¬ (e1.original_index != e2.original_index) = true by simp [c2]),
        ite_eq_right (show ¬ (0 ≤ e1.original_index.val ∧ e1.original_index ≠ e2.original_index) from fun h => h.2 c2), p1, p2]
      have h := fin e1.pl_index e2.pl_index
      by_cases c3 : (ci32 e1.pl_index == ci32 e2.pl_index) = true
      · rw [ite_eq_left c3] at h ⊢; exact h
      · rw [ite_eq_right c3] at h ⊢; rw [p1, p2]; exact h
    · rw [ite_eq_left (show (e1.original_index != e2.original_index) = true by simp [c2]),
        ite_eq_left (show 0 ≤ e1.original_index.val ∧ e1.original_index ≠ e2.original_index from ⟨c1, c2⟩), o1, o2]
      have h := fin e1.original_index e2.original_index
      by_cases c3 : (ci32 e1.original_index == ci32 e2.original_index) = true
      · rw [ite_eq_left c3] at h ⊢; exact h
      · rw [ite_eq_right c3] at h ⊢; rw [o1, o2]; exact h
  · rw [ite_eq_right (mt (ge_zero (ci32 e1.original_index)).mp c1),
      ite_eq_right (show ¬ (0 ≤ e1.original_index.val ∧ e1.original_index ≠ e2.original_index) from fun h => c1 h.1)]
    dsimp only
    rw [ite_eq_right (show ¬ false = true by decide), p1, p2]
    have h := fin e1.pl_index e2.pl_index
    by_cases c3 : (ci32 e1.pl_index == ci32 e2.pl_index) = true
    · rw [ite_eq_left c3] at h ⊢; exact h
    · rw [ite_eq_right c3] at h ⊢; rw [p1, p2]; exact h

/-- A freed entry cannot be compared. -/
theorem cmp_dead (T : Table N P H M w) (ha : (Mem.load Ptr a).run M = .ok (.obj (N.ent s.id.val) 0, M))
    (hb : (Mem.load Ptr b).run M = .ok (.obj (N.ent t.id.val) 0, M))
    (hs : s.id.val < w.entries.val.length) (hd : ¬ Alive M (N.ent s.id.val) ∨ ¬ Alive M (N.ent t.id.val)) (fuel : Nat) :
    Equiv.Contract.Undefined M ((Common.Common.Playlist_c.cmp_unshuffle fuel a b).run M) := by
  unfold Common.Common.Playlist_c.cmp_unshuffle
  rw [run_bind_of_ok ha, run_bind_of_ok hb]
  have dead : ∀ {k : Nat} (h : ¬ Alive M k) (o : Int) {β : Type} (f : Ptr → Achates.M β),
      ∃ s, ((Ptr.add (.obj k 0) 1 o) >>= f).run M = .error (.ub s) := fun h o β f => by
    obtain ⟨s, h⟩ := add_dead h 0 1 o
    exact ⟨s, run_bind_of_err h⟩
  rcases T.entry_or hs with ⟨e1, he⟩ | h
  swap
  · exact dead h _ _
  have h1 := T.entry he
  have ht := hd.resolve_left fun h => h h1.alive
  have o1 := fun f => runs (β := I32) h1.original f
  have p1 := fun f => runs (β := I32) h1.pl_index f
  simp only [Int.cast_ofNat_Int] at o1 p1
  rw [o1]
  by_cases c1 : decide (ci32 e1.original_index ≥ 0) = true
  · rw [ite_eq_left c1, o1]; exact dead ht _ _
  · rw [ite_eq_right c1]
    dsimp only
    rw [ite_eq_right (show ¬ false = true by decide), p1]
    exact dead ht _ _

/-! ## The table with other entries in an array -/

/-- The pointer C has for an entry. -/
def Names.at (N : Names) (e : EntryPtr) : Ptr := .obj (N.ent e.id.val) 0

/-- The table after the array of a list holds the entries `es`. -/
theorem Table.arranged (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {a : Nat}
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0)) {es : Aeneas.Std.alloc.vec.Vec EntryPtr} {M1 : Mem}
    (hn : es.val.length = l.entries.val.length) (hes : ∀ e ∈ es.val, e ∈ l.entries.val) (h : Equiv.Contract.Arranged M a (es.val.map N.at) M1) :
    Mid [] (fun r => r = .arr j.val) N M N M1 ∧ Table N P noHole M1 (setL w j (some { l with entries := es })) := by
  obtain ⟨bs, h1, rfl, h2⟩ := h
  obtain ⟨hr, hL, hcl, hel⟩ := T.lst _ _ hj
  have hA : ArrAt N (noHole j.val) M j.val a l.entries.val := by
    rcases hL.entries with ⟨g, -⟩ | ⟨b, g, gb⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact gb
  obtain ⟨ga, gal, gsz, gc⟩ := hA
  refine ⟨mid_wr ga _ _ rfl, T.set_lst (M2 := wr M a (0 : Nat) bs) (H' := noHole) hj (T.heap.wr _ _ _) T.within (fun _ _ h => h) rfl rfl
    (fun i r hi h1 h2 _ => Tree.wr_other _ _ _ (ne_of_role hi ga h2)) (fun _ _ => rfl) ?_ hcl fun c hc => hel c (hes c hc)⟩
  refine hL.wr_arr hr ga _ _ rfl hn hf ⟨ga, (wr_alive ..).mpr gal, by rw [wr_size_block _ _ _ _ _ gal.lt]; show 8 * es.val.length ≤ _; rw [hn]; exact gsz, fun k e hk' _ => ?_⟩
  have hk : es.val[k]? = some e := hk'
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have hsz : 8 * (k + 1) ≤ (blockOf (wr M a (0 : Nat) bs) a).data.size := by rw [wr_size_block _ _ _ _ _ gal.lt]; omega
  refine ⟨.obj a ((8 * k : Nat) : Int), ?_, h2 k _ (by rw [List.getElem?_map, hk]; rfl)⟩
  exact ((wr_alive ..).mpr gal).add (n := 8 * (k + 1)) hsz (by omega)

/-- `qsort` of a list's array. It is undefined where two entries or more are
sorted and one of them is freed. Else the port's sort comes back, and the
array holds what it gives. -/
theorem Table.sorted {call : Ptr → U64 → U64 → Ptr → Achates.M Unit}
    (hq : Equiv.Contract.qsort "Common.Playlist_c.cmp_unshuffle" Common.Common.Playlist_c.cmp_unshuffle call rmpv_common.clib.qsort)
    (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {a : Nat}
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0)) {n : U64} (hn : n.toNat = l.entries.val.length)
    {w1 : Playlists} (hw : w1.entries = w.entries) {base : Slice EntryPtr} (hb : base.val = l.entries.val) :
    (∃ s, (call (.obj a 0) n 8 (.fn "Common.Playlist_c.cmp_unshuffle")).run M = .error (.ub s)) ∨
    ∃ out M1, rmpv_common.clib.qsort rmpv_common.playlist.EntryPtr.Insts.CoreMarkerCopy
        rmpv_common.playlist.Playlists.Insts.Rmpv_commonClibComparEntryPtr base w1 = .ok out ∧
      (call (.obj a 0) n 8 (.fn "Common.Playlist_c.cmp_unshuffle")).run M = .ok ((), M1) ∧ Mid [] (fun r => r = .arr j.val) N M N M1 ∧
      ∀ es : Aeneas.Std.alloc.vec.Vec EntryPtr, es.val = out.val → es.val.length = l.entries.val.length ∧ (∀ p ∈ es.val, p ∈ l.entries.val) ∧
        Table N P noHole M1 (setL w j (some { l with entries := es })) := by
  have hL := T.list hj
  have hA : ArrAt N (noHole j.val) M j.val a l.entries.val := by
    rcases hL.entries with ⟨g, -⟩ | ⟨b, g, gb⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact gb
  obtain ⟨ga, gal, gsz, gc⟩ := hA
  obtain ⟨q1, q2⟩ := hq rmpv_common.playlist.EntryPtr.Insts.CoreMarkerCopy rmpv_common.playlist.Playlists.Insts.Rmpv_commonClibComparEntryPtr w1
    N.at base M a n (T.heap.own ga gal) (by rw [hb]; exact gsz) (by rw [hb]; exact hn)
    fun i t hi => (FieldIs.rd (gc i t (by rw [← hb]; exact hi) id)).2
  -- one comparison, in a memory where the array holds other entries
  have one : ∀ s ∈ base.val, ∀ t ∈ base.val,
      (∀ e1 e2, w.entries.val[s.id.val]? = some (some e1) → w.entries.val[t.id.val]? = some (some e2) →
        Equiv.Contract.Compares Common.Common.Playlist_c.cmp_unshuffle M a N.at base.val s t (Equiv.Contract.Says (order e1 e2))) ∧
      (¬ Alive M (N.ent s.id.val) ∨ ¬ Alive M (N.ent t.id.val) →
        Equiv.Contract.Compares Common.Common.Playlist_c.cmp_unshuffle M a N.at base.val s t Equiv.Contract.Undefined) := by
    intro s hs t ht
    have key : ∀ (es : List EntryPtr) (M1 : Mem), es.length = base.val.length → (∀ x ∈ es, x ∈ base.val) → Equiv.Contract.Arranged M a (es.map N.at) M1 →
        ∃ w', Table N P noHole M1 w' ∧ w'.entries = w.entries ∧ Mid [] (fun r => r = .arr j.val) N M N M1 := by
      intro es M1 h1 h2 h3
      have hmax : base.val.length ≤ Usize.max := base.property
      obtain ⟨v, hv⟩ : ∃ v : Aeneas.Std.alloc.vec.Vec EntryPtr, v.val = es := ⟨.from es (by rw [h1]; exact hmax), by simp⟩
      obtain ⟨g1, g2⟩ := T.arranged hj hf (es := v) (by rw [← hb, hv]; exact h1) (fun e he => by rw [hv] at he; rw [← hb]; exact h2 e he) (by rw [hv]; exact h3)
      exact ⟨_, g2, rfl, g1⟩
    refine ⟨fun e1 e2 he1 he2 es M1 h1 h2 h3 i k hik hi hk => ⟨0, fun fuel _ => ?_⟩, fun hd es M1 h1 h2 h3 i k hik hi hk => ⟨0, fun fuel _ => ?_⟩⟩
    · obtain ⟨w', T', e, -⟩ := key es M1 h1 h2 h3
      obtain ⟨_, _, _, h4⟩ := h3
      exact cmp_says (h4 i _ (by rw [List.getElem?_map, hi]; rfl)) (h4 k _ (by rw [List.getElem?_map, hk]; rfl))
        (T'.entry (by rw [e]; exact he1)) (T'.entry (by rw [e]; exact he2)) fuel
    · obtain ⟨w', T', e, hm⟩ := key es M1 h1 h2 h3
      obtain ⟨_, _, _, h4⟩ := h3
      have keep : ∀ x : EntryPtr, x ∈ base.val → ¬ Alive M (N.ent x.id.val) → ¬ Alive M1 (N.ent x.id.val) := fun x hx h => by
        have hlt := T.held hj (by rw [← hb]; exact hx)
        have hr := (T.ent _ _ (List.getElem?_eq_getElem hlt)).1
        rintro ⟨blk, g1, g2⟩
        refine h ⟨blk, ?_, g2⟩
        rw [← hm.same _ (T.heap.lt hr) fun r h => by rw [hr] at h; cases h; simp]
        exact g1
      refine cmp_dead T' (h4 i _ (by rw [List.getElem?_map, hi]; rfl)) (h4 k _ (by rw [List.getElem?_map, hk]; rfl))
        (by rw [e]; exact T.held hj (by rw [← hb]; exact hs)) (hd.imp (keep s hs) (keep t ht)) fuel
  have held : ∀ s ∈ base.val, s.id.val < w.entries.val.length := fun s hs => T.held hj (by rw [← hb]; exact hs)
  by_cases hd : 2 ≤ base.val.length ∧ ∃ x ∈ base.val, ¬ Alive M (N.ent x.id.val)
  · obtain ⟨h2, x, hx, hd⟩ := hd
    refine .inl (q2 h2 (fun s hs t ht => ?_) ⟨x, hx, fun t ht => ⟨(one x hx t ht).2 (.inl hd), (one t ht x hx).2 (.inr hd)⟩⟩)
    rcases T.entry_or (held s hs) with ⟨e1, h1⟩ | h1
    · rcases T.entry_or (held t ht) with ⟨e2, h2⟩ | h2
      · exact .inr ⟨_, (one s hs t ht).1 e1 e2 h1 h2⟩
      · exact .inl ((one s hs t ht).2 (.inr h2))
    · exact .inl ((one s hs t ht).2 (.inl h1))
  have live : 2 ≤ base.val.length → ∀ s ∈ base.val, ∃ e, w.entries.val[s.id.val]? = some (some e) := fun h2 s hs =>
    (T.entry_or (held s hs)).resolve_right fun h => hd ⟨h2, s, hs, h⟩
  have port : ∀ {s t : EntryPtr} {e1 e2 : Entry}, w.entries.val[s.id.val]? = some (some e1) → w.entries.val[t.id.val]? = some (some e2) →
      rmpv_common.playlist.Playlists.Insts.Rmpv_commonClibComparEntryPtr.compar w1 s t = .ok (order e1 e2) := fun h1 h2 =>
    cmp_port (w := w1) (by rw [hw]; exact h1) (by rw [hw]; exact h2)
  obtain ⟨out, h1, h2, h3⟩ := qsort_back (copy := rmpv_common.playlist.EntryPtr.Insts.CoreMarkerCopy)
    (inst := rmpv_common.playlist.Playlists.Insts.Rmpv_commonClibComparEntryPtr) (c := w1) (base := base) fun h2 s t hs ht => by
      obtain ⟨e1, g1⟩ := live h2 s hs
      obtain ⟨e2, g2⟩ := live h2 t ht
      exact ⟨_, port g1 g2⟩
  obtain ⟨M1, h4, h5⟩ := q1 (fun h2 s hs t ht => by
    obtain ⟨e1, g1⟩ := live h2 s hs
    obtain ⟨e2, g2⟩ := live h2 t ht
    exact ⟨_, port g1 g2, (one s hs t ht).1 e1 e2 g1 g2⟩) out h1
  have all : ∀ es : Aeneas.Std.alloc.vec.Vec EntryPtr, es.val = out.val → es.val.length = l.entries.val.length ∧ (∀ p ∈ es.val, p ∈ l.entries.val) := fun es he =>
    ⟨by rw [he, h2, hb], fun p hp => by rw [← hb]; exact h3 p (by rw [← he]; exact hp)⟩
  have arr := fun (es : Aeneas.Std.alloc.vec.Vec EntryPtr) (he : es.val = out.val) =>
    T.arranged hj hf (es := es) (all es he).1 (all es he).2 (by rw [he]; exact h4)
  exact .inr ⟨out, M1, h1, h5, (arr ⟨out⟩ rfl).1, fun es he => ⟨(all es he).1, (all es he).2, (arr es he).2⟩⟩

theorem toU64_nat {n : I32} (h : 0 ≤ n.toInt) : (SInt.toU 64 n).toNat = n.toInt.toNat := by
  have h2 : n.toInt < 2 ^ 31 := BitVec.toInt_lt (x := n.bv)
  show (BitVec.ofInt 64 n.toInt).toNat = _
  rw [BitVec.toNat_ofInt]
  omega

/-- What the port does, with the sort that came back. -/
theorem unshuffle_port {pl : ListPtr} {l : Lst} (hl : w.lists.val[pl.id.val]? = some (some l)) {out : Slice EntryPtr}
    (h : rmpv_common.clib.qsort rmpv_common.playlist.EntryPtr.Insts.CoreMarkerCopy
      rmpv_common.playlist.Playlists.Insts.Rmpv_commonClibComparEntryPtr (Aeneas.Std.alloc.vec.Vec.deref_mut l.entries).1
      (setL w pl.id (some { l with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })) = .ok out) :
    rmpv_common.playlist.playlist_unshuffle w pl =
      rmpv_common.playlist.playlist_update_indexes
        (setL w pl.id (some { l with entries := (Aeneas.Std.alloc.vec.Vec.deref_mut l.entries).2 out })) pl 0#i32 (-1)#i32 := by
  have hlt := (List.getElem?_eq_some_iff.mp hl).1
  unfold rmpv_common.playlist.playlist_unshuffle
  refine go (list_mut_ok hl) (go rfl (go h ((go (list_mut_ok (setL_get hlt _)) ?_))))
  exact congrArg (rmpv_common.playlist.playlist_update_indexes · pl 0#i32 (-1)#i32) (setL_setL _ _ _ _)

theorem deref_mut_back (v : Aeneas.Std.alloc.vec.Vec EntryPtr) (s : Slice EntryPtr) : ((Aeneas.Std.alloc.vec.Vec.deref_mut v).2 s).val = s.val := rfl
end

end Equiv.Playlist
