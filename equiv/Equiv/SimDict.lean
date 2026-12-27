import Equiv.AvDict
import Equiv.IcyTags
import Equiv.LavfPort
import Equiv.SimAvio
import Equiv.SimCtr
import Equiv.SimMade

/-!
# The steps of a walk over a list of texts

`mp_set_avdict` (`common/av_common.c`) reads two entries of a
NULL-terminated array of `char *` in each round and stores the pair in an
`AVDictionary`; `mp_setup_av_network_options` (`stream/stream_lavf.c`) reads
one, for a header's line.
-/

namespace Equiv
open Achates

section
variable {K : Nat → Prop} {m M M' : Mem} {p : Ptr} {b : Nat} {dicts : Ptr → Dict → Prop} {d d' : Dict}
  {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}

/-- The array's entry `i`: a text of the list, or NULL at its end. -/
theorem strs_at (h : StrsIn K m (.obj b 0) l) {i : Nat} (hi : i ≤ l.length) : ∃ q,
    (Ptr.add (.obj b 0) 8 ((i : Nat) : Int)).run m = .ok (.obj b (((i : Nat) : Int) * 8), m) ∧
      (Mem.load Ptr (.obj b (((i : Nat) : Int) * 8))).run m = .ok (q, m) ∧
      (∀ h : i < l.length, StrIn K m q l[i].slice ∧ q ≠ .null) ∧ (i = l.length → q = .null) := by
  obtain ⟨b', hp, -, h1, h2⟩ := h.resolve_left fun h => by cases h.1
  cases hp
  have hrun : ∀ {q : Ptr}, FieldIs m (.obj b 0) ((8 * i : Nat) : Int) Ptr q →
      (Ptr.add (.obj b 0) 8 ((i : Nat) : Int)).run m = .ok (.obj b (((i : Nat) : Int) * 8), m) ∧
        (Mem.load Ptr (.obj b (((i : Nat) : Int) * 8))).run m = .ok (q, m) := fun {q} hf => by
    obtain ⟨t, ht, hl⟩ := hf
    obtain ⟨b', o', e1, rfl, hok⟩ := run_add_ok_obj ht
    cases e1
    have e : (0 : Int) + ((8 * i : Nat) : Int) * ((1 : Nat) : Int) = ((i : Nat) : Int) * 8 := by push_cast; omega
    rw [e] at hl
    refine ⟨?_, hl⟩
    have h8 : AddOk m b 0 8 ((i : Nat) : Int) := by
      unfold AddOk at hok ⊢
      split at hok
      · refine ⟨hok.1, ?_, ?_⟩
        · have := hok.2.1; push_cast at this ⊢; omega
        · have := hok.2.2; push_cast at this ⊢; omega
      · exact hok.elim
    have := s_add h8
    rwa [Int.zero_add] at this
  rcases Nat.lt_or_ge i l.length with hlt | h_ge
  · obtain ⟨q, hq, ht⟩ := h1 i hlt
    refine ⟨q, (hrun hq).1, (hrun hq).2, fun _ => ⟨ht, ?_⟩, fun h => absurd h (by omega)⟩
    obtain ⟨_, _, rfl, -⟩ := ht
    exact Ptr.noConfusion
  · obtain rfl : i = l.length := by omega
    exact ⟨_, (hrun h2).1, (hrun h2).2, fun h => absurd h (by omega), fun _ => rfl⟩

theorem dictPut_refl (h : DictAt dicts m p d) : DictPut dicts m m p d := ⟨unchangedIn_refl _ _, h⟩

theorem DictPut.trans (h : DictPut dicts m M p d) (h' : DictPut dicts M M' p d') : DictPut dicts m M' p d' :=
  ⟨unchangedIn_trans h.1 h'.1, h'.2⟩

/-- A block that the dictionary's pointer is not in. -/
theorem DictPut.other (h : DictPut dicts m M p d) {i : Nat} (hi : i < m.blocks.size)
    (hb : ∀ o, p ≠ .obj i o) : M.blocks[i]? = m.blocks[i]? := by
  obtain ⟨b, o, _, rfl, -⟩ := h.2
  exact wrote_other h.1 hi fun e => hb o (e ▸ rfl)

theorem DictPut.strs (h : DictPut dicts m M p d) {q : Ptr} (hq : StrsIn K m q l)
    (hK : ∀ i, K i → ∀ o, p ≠ .obj i o) : StrsIn K M q l :=
  hq.keep (fun _ h _ => h) fun i hi hlt => h.other hlt (hK i hi)

end

namespace Avdict
open Aeneas.Std rmpv_stream.av_common

abbrev Text := alloc.vec.Vec Aeneas.Std.U8

theorem usize_mul2 {n : Usize} (h : 2 * n.val < 2 ^ 32) :
    ∃ i : Usize, (n * 2#usize : Result Usize) = .ok i ∧ i.val = 2 * n.val := by
  obtain ⟨i, hi, hv⟩ := spec_exists (Aeneas.Std.UScalar.mul_spec (x := n) (y := 2#usize) (by
    rw [Aeneas.Std.UScalar.max_def]
    have h1 := Nat.pow_le_pow_right (n := 2) (by decide) usize_bits
    have h2 : (2#usize : Usize).val = 2 := by simp
    rw [h2]
    omega))
  exact ⟨i, hi, by rw [hv]; simp; omega⟩

/-- The port at the list's end. -/
theorem round_end {d : Dict} {kv : Slice Text} {n : Usize} (h : kv.val.length ≤ 2 * n.val + 1)
    (hn : 2 * n.val + 1 < 2 ^ 32) : mp_set_avdict_loop d kv n = .ok d := by
  obtain ⟨i, hi, hiv⟩ := usize_mul2 (n := n) (by omega)
  obtain ⟨i1, h1, h1v⟩ := usize_add (a := i) (b := 1#usize) (by simp; omega)
  rw [mp_set_avdict_loop.eq_def, hi, Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok]
  have : ¬ i1 < Slice.len kv := by
    intro hc
    have : i1.val < (Slice.len kv).val := hc
    rw [Slice.len_val, h1v, hiv] at this
    simp at this
    omega
  exact if_neg this

/-- The port at a pair. -/
theorem round_pair {d : Dict} {kv : Slice Text} {n : Usize} (h : 2 * n.val + 1 < kv.val.length)
    (hn : 2 * n.val + 1 < 2 ^ 32) : ∃ n1 : Usize, n1.val = n.val + 1 ∧
    mp_set_avdict_loop d kv n = Aeneas.Std.bind (av_dict_set d (kv.val[2 * n.val]).slice
      (kv.val[2 * n.val + 1]).slice) fun d' => mp_set_avdict_loop d' kv n1 := by
  obtain ⟨i, hi, hiv⟩ := usize_mul2 (n := n) (by omega)
  obtain ⟨i1, h1, h1v⟩ := usize_add (a := i) (b := 1#usize) (by simp; omega)
  obtain ⟨n1, h2, h2v⟩ := usize_add (a := n) (b := 1#usize) (by simp; omega)
  have h1v' : i1.val = 2 * n.val + 1 := by rw [h1v, hiv]; simp
  refine ⟨n1, by rw [h2v]; simp, ?_⟩
  rw [mp_set_avdict_loop.eq_def, hi, Aeneas.Std.bind_ok, h1, Aeneas.Std.bind_ok]
  have hlt : i1 < Slice.len kv := by
    show i1.val < (Slice.len kv).val
    rw [Slice.len_val, h1v']
    exact h
  have g : ∀ (j : Usize) (k : Nat) (hk : k < kv.val.length), j.val = k → Slice.index_usize kv j = .ok kv.val[k] := by
    intro j k hk e
    subst e
    unfold Slice.index_usize
    simp [List.getElem?_eq_getElem hk]
  refine (if_pos hlt).trans ?_
  simp only [h1, h2, g i (2 * n.val) (by omega) hiv, g i1 (2 * n.val + 1) h h1v', Aeneas.Std.bind_ok, Equiv.result_bind_ok, vec_deref]

end Avdict

end Equiv
