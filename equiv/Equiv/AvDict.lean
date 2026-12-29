import Equiv.Host
import Equiv.SlotView

/-!
# Calls that keep an `AVDictionary`

`stream_lavf.c` hands `avio_open2` its options in an `AVDictionary`, a type
FFmpeg defines and mpv never looks into. The port has the dictionary as its
entries (`av_common.AvDictionary`), with FFmpeg's `av_dict_set` for a new
value written out over them. A theorem takes a relation `dicts`: the pointer
that stands for the entries, NULL for none.

* `DictAt dicts m p d`: the `AVDictionary *` at `p` stands for `d`;
* `DictPut dicts m m' p d`: a call wrote no byte but that pointer, which
  stands for `d` now;
* `Contract.avDictSet`: what `av_dict_set` does.

A dictionary changes in place in FFmpeg, and may keep its address. mpv's
callers hold it in one place and hand on that place alone, so the pointer's
value after each call stands for the entries it has then.
-/

namespace Equiv
open Achates

/-- The dictionary the port has. -/
abbrev Dict := rmpv_stream.av_common.AvDictionary

/-- The `AVDictionary *` at `p`, 8 writable bytes, stands for `d`. -/
def DictAt (dicts : Ptr → Dict → Prop) (m : Mem) (p : Ptr) (d : Dict) : Prop :=
  ∃ b o q, p = .obj b o ∧ AccessOk m b o 8 8 true ∧ FieldIs m p 0 Ptr q ∧ dicts q d

/-- From `m` to `m'` nothing but the `AVDictionary *` at `p` changed, and it
stands for `d`. -/
def DictPut (dicts : Ptr → Dict → Prop) (m m' : Mem) (p : Ptr) (d : Dict) : Prop :=
  UnchangedIn m m' [(p, 8)] ∧ DictAt dicts m' p d

/-- No byte of `l` is a NUL. -/
def NulFree (l : List Aeneas.Std.U8) : Prop := ∀ x ∈ l, x ≠ 0#u8

/-- The C string at `p`, in a block of `K`, is `s`, and `s` has no NUL. -/
def StrIn (K : Nat → Prop) (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  ∃ b o, p = .obj b o ∧ K b ∧ IsCStr m p s ∧ NulFree s.val

/-- `p` is NULL and the port has no string, or it is the port's. -/
def OptStrIn (K : Nat → Prop) (m : Mem) (p : Ptr) :
    Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) → Prop
  | none => p = .null
  | some s => StrIn K m p s.slice

/-- `p` is an array of `char *` that ends in NULL, in a block of `K`, and
points to the strings of `l`, in blocks of `K`; or NULL where `l` is empty. -/
def StrsIn (K : Nat → Prop) (m : Mem) (p : Ptr)
    (l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  (p = .null ∧ l = []) ∨ ∃ b, p = .obj b 0 ∧ K b ∧
    (∀ i (h : i < l.length), ∃ q, FieldIs m p ((8 * i : Nat) : Int) Ptr q ∧ StrIn K m q l[i].slice) ∧
    FieldIs m p ((8 * l.length : Nat) : Int) Ptr .null

section
variable {K K' : Nat → Prop} {m m' : Mem} {p : Ptr}

theorem StrIn.keep {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : StrIn K m p s) (hk : ∀ i, K i → i < m.blocks.size → K' i)
    (hs : ∀ i, K i → i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : StrIn K' m' p s := by
  obtain ⟨b, o, rfl, h1, h2, h3⟩ := h
  have hb : b < m.blocks.size := by
    obtain ⟨b', o', blk, e, hb, -⟩ := h2
    cases e
    exact (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨b, o, rfl, hk b h1 hb, region_frame_at h2 fun h => hs b h1 h, h3⟩

theorem OptStrIn.keep {s : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : OptStrIn K m p s)
    (hk : ∀ i, K i → i < m.blocks.size → K' i) (hs : ∀ i, K i → i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : OptStrIn K' m' p s := by
  cases s with
  | none => exact h
  | some s => exact StrIn.keep h hk hs

theorem fieldIs_unmoved {α : Type} [CVal α] {b : Nat} {o k : Int} {v : α} (h : FieldIs m (.obj b o) k α v)
    (hb : m'.blocks[b]? = m.blocks[b]?) : FieldIs m' (.obj b o) k α v := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', o', h1, rfl, hok⟩ := run_add_ok_obj hq
  cases h1
  have h2 : AddOk m' b o 1 k := by unfold AddOk at hok ⊢; rw [hb]; exact hok
  refine ⟨_, s_add h2, ?_⟩
  rw [run_load_if] at hl ⊢
  have h3 : ∀ x n al w, AccessOk m' b x n al w ↔ AccessOk m b x n al w := fun x n al w => by
    unfold AccessOk; rw [hb]
  have h4 : ∀ x n, bytesAt m' b x n = bytesAt m b x n := fun x n => by
    unfold bytesAt blockOf; rw [hb]
  simp only [h3, h4]
  split at hl
  · rename_i hc
    rw [if_pos hc]
    split at hl
    · cases hl
      rfl
    · cases hl
  · cases hl

/-- The block of an object's member. -/
theorem fieldIs_in_mem {α : Type} [CVal α] {b : Nat} {o k : Int} {v : α} (h : FieldIs m (.obj b o) k α v) :
    b < m.blocks.size := by
  obtain ⟨q, hq, -⟩ := h
  obtain ⟨b', o', h1, -, hok⟩ := run_add_ok_obj hq
  cases h1
  unfold AddOk at hok
  split at hok
  · rename_i hb
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · exact hok.elim

theorem StrsIn.keep {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : StrsIn K m p l)
    (hk : ∀ i, K i → i < m.blocks.size → K' i) (hs : ∀ i, K i → i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : StrsIn K' m' p l := by
  rcases h with h | ⟨b, rfl, h1, h2, h3⟩
  · exact .inl h
  · refine .inr ⟨b, rfl, hk b h1 (fieldIs_in_mem h3), fun i hi => ?_, fieldIs_unmoved h3 (hs b h1 (fieldIs_in_mem h3))⟩
    obtain ⟨q, hq, ht⟩ := h2 i hi
    exact ⟨q, fieldIs_unmoved hq (hs b h1 (fieldIs_in_mem h3)), ht.keep hk hs⟩

end

namespace Contract

/-- `av_dict_set (pm, key, value, 0)` against the port's `av_dict_set`, for
a key and a value that are C strings (`docs/research/contract-check/
av_dict_check.c` compares them on the FFmpeg the build links): from a
memory where the `AVDictionary *` at `pm` stands for `d`, it writes no byte
of the model's memory but that pointer, which stands afterwards for what the
port makes of `d`. What it returns is not said: 0, or a negative number
where it has no memory left, which the port does not model. -/
def avDictSet (dicts : Ptr → Dict → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32) : Prop :=
  ∀ (m : Mem) (p : Ptr) (d : Dict) (k v : Ptr) (sk sv : Aeneas.Std.Slice Aeneas.Std.U8),
    DictAt dicts m p d → IsCStr m k sk → NulFree sk.val → IsCStr m v sv → NulFree sv.val →
    Equal (fun _ m' d' => DictPut dicts m m' p d') (fun _ => f p k v 0) m
      (rmpv_stream.av_common.av_dict_set d sk sv)

end Contract

end Equiv
