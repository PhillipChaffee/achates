import Equiv.Copy
/-!
# The pointers a call stores

A call that writes a struct of its caller's may store pointers in it. A
caller that ends a local after the call needs to know that none of them
points to that local: `stream_memory.c`'s `open2` gives
`stream_bstr_open2` its stream, and ends its local `data` when that
returns.

* `NoNewAlias m M`: a part of a pointer that a block of `m` holds in `M`
  was there in `m`, unless the pointer is to static memory or to a block
  made since. The frames of an open (`Equiv.Opened`,
  `Equiv.OpenedInner`) say it: an open stores in the stream numbers,
  flags, addresses of functions, string literals (`stream->demuxer =
  "mf"`), and pointers to what it allocated itself.
* `NoPtrTo m bs`: the bytes `bs` hold no pointer to a block of `m` other
  than static memory; the lemmas after it give it for each kind of value
  an open stores.
-/

namespace Equiv
open Achates

/-- A byte of a block of `m` that holds in `M` a part of a pointer to a block
of `m` held it in `m`, or the pointer is to static memory: what a call stored
in the caller's blocks since is no pointer to a local or an allocation of the
caller's. -/
def NoNewAlias (m M : Mem) : Prop :=
  ∀ (i : Nat) (h : i < m.blocks.size) (blk' : Block), M.blocks[i]? = some blk' →
    ∀ (j b : Nat) (o : Int) (n : Nat), blk'.data[j]? = some (.frag (.obj b o) n) →
      ∀ blk, m.blocks[b]? = some blk → blk.kind ≠ .static →
        m.blocks[i].data[j]? = some (.frag (.obj b o) n)

theorem noNewAlias_refl (m : Mem) : NoNewAlias m m := by
  intro i hi blk' hb j b o n hd _ _ _
  rw [Array.getElem?_eq_getElem hi] at hb
  cases hb
  exact hd

/-- The blocks of `m` hold in `M'` the bytes they hold in `M`. -/
theorem noNewAlias_data {m M M' : Mem} (h : NoNewAlias m M)
    (hs : ∀ i, i < m.blocks.size → ∀ blk', M'.blocks[i]? = some blk' →
      ∃ blk, M.blocks[i]? = some blk ∧ blk.data = blk'.data) : NoNewAlias m M' := by
  intro i hi blk' hb j b o n hd blk hblk hk
  obtain ⟨blk0, hbM, he⟩ := hs i hi blk' hb
  exact h i hi blk0 hbM j b o n (by rw [he]; exact hd) blk hblk hk

theorem noNewAlias_same {m M M' : Mem} (h : NoNewAlias m M)
    (hs : ∀ i, i < m.blocks.size → M'.blocks[i]? = M.blocks[i]?) : NoNewAlias m M' :=
  noNewAlias_data h fun i hi blk' hb => ⟨blk', by rw [← hs i hi]; exact hb, rfl⟩

/-- No byte of `bs` is a part of a pointer to a block of `m` other than static
memory. -/
def NoPtrTo (m : Mem) (bs : Array MByte) : Prop :=
  ∀ (j b : Nat) (o : Int) (n : Nat), bs[j]? = some (.frag (.obj b o) n) →
    ∀ blk, m.blocks[b]? = some blk → blk.kind = .static

theorem noPtrTo_leBytes (m : Mem) (k v : Nat) : NoPtrTo m (leBytes k v) := by
  intro j b o n h
  unfold leBytes at h
  rw [Array.getElem?_ofFn] at h
  split at h <;> cases h

theorem noPtrTo_uint (m : Mem) {w : Nat} (v : UInt w) : NoPtrTo m (CVal.encode v) :=
  noPtrTo_leBytes m _ _

theorem noPtrTo_sint (m : Mem) {w : Nat} (v : SInt w) : NoPtrTo m (CVal.encode v) :=
  noPtrTo_leBytes m _ _

theorem noPtrTo_bool (m : Mem) (v : Bool) : NoPtrTo m (CVal.encode v) :=
  noPtrTo_leBytes m _ _

theorem noPtrTo_null (m : Mem) : NoPtrTo m (CVal.encode Ptr.null) :=
  noPtrTo_leBytes m _ _

theorem noPtrTo_fn (m : Mem) (f : String) : NoPtrTo m (CVal.encode (Ptr.fn f)) := by
  intro j b o n h
  have h' : (Array.ofFn (n := 8) fun i => MByte.frag (Ptr.fn f) i.val)[j]? =
      some (.frag (.obj b o) n) := h
  rw [Array.getElem?_ofFn] at h'
  split at h' <;> cases h'

/-- A pointer to a block of static memory, or to one made since `m`. -/
theorem noPtrTo_obj_of (m : Mem) (k : Nat) (off : Int)
    (hk : ∀ blk, m.blocks[k]? = some blk → blk.kind = .static) :
    NoPtrTo m (CVal.encode (Ptr.obj k off)) := by
  intro j b o n h
  have h' : (Array.ofFn (n := 8) fun i => MByte.frag (Ptr.obj k off) i.val)[j]? =
      some (.frag (.obj b o) n) := h
  rw [Array.getElem?_ofFn] at h'
  split at h'
  · cases h'
    exact hk
  · cases h'

theorem noPtrTo_obj (m : Mem) (k : Nat) (off : Int) (hk : m.blocks.size ≤ k) :
    NoPtrTo m (CVal.encode (Ptr.obj k off)) :=
  noPtrTo_obj_of m k off fun blk hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega

theorem noPtrTo_zeros (m : Mem) (k : Nat) (x : UInt8) :
    NoPtrTo m (Array.replicate k (.byte x)) := by
  intro j b o n h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

theorem noPtrTo_undef (m : Mem) (k : Nat) : NoPtrTo m (Array.replicate k .undef) := by
  intro j b o n h
  rw [Array.getElem?_replicate] at h
  split at h <;> cases h

/-- A write of bytes that hold no pointer to a block of `m` but to static
memory. -/
theorem noNewAlias_wr {m M : Mem} {b : Nat} {o : Int} {bs : Array MByte} (h : NoNewAlias m M)
    (hp : NoPtrTo m bs) : NoNewAlias m (wr M b o bs) := by
  intro i hi blk' hb j b' o' n hd blk hblk hk
  rw [wr_getElem?] at hb
  split at hb
  · cases hm : M.blocks[i]? with
    | none => rw [hm] at hb; cases hb
    | some blk0 =>
      rw [hm] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      simp only [Loop.write_get] at hd
      split at hd
      · exact absurd (hp _ _ _ _ hd blk hblk) hk
      · exact h i hi blk0 hm j b' o' n hd blk hblk hk
  · exact h i hi blk' hb j b' o' n hd blk hblk hk

end Equiv
