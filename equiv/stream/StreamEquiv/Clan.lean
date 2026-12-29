import Equiv.Owned
import Equiv.Freed
import Equiv.Parents
import StreamEquiv.Structs

/-!
# The talloc tree of a stream

What `free_stream` needs of a stream and no read or seek ever writes: how its
allocations hang under each other. `Tree` (`StreamEquiv/Tree.lean`) says it
with the rest, so each function that takes a `Tree` and gives one back keeps
it, and the stream can be freed after any run of them
(`StreamEquiv/TreeClose.lean`).
-/

namespace Equiv
open Achates

section
variable {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop}

theorem ParentsIn.moved (h : ParentsIn m) (hm : Moved m m' A A' W) : ParentsIn m' := by
  intro i hi hl q hq
  rcases hm.tall i hi hl with ⟨g1, g2, -, g4, -⟩ | ⟨-, -, g⟩
  · exact hm.lt (h i g1 g2 q (g4 ▸ hq))
  · exact (g q hq).1

/-- A block that was there before the call and is in a tree after it was in
that tree. -/
theorem Moved.inTree (h : Moved m m' A A' W) (hp : ParentsIn m) {b i : Nat} (hi : InTree m' b i)
    (hb : b < m.blocks.size) (hlt : i < m.blocks.size) : InTree m b i := by
  induction hi with
  | root => exact .root
  | @child i j blk h1 hl hk hq hj ih =>
    have h2 := (Array.getElem?_eq_some_iff.mp h1)
    obtain ⟨h3, h4⟩ := h2
    subst h4
    rcases h.tall i h3 hl with ⟨g1, g2, g3, g4, -⟩ | ⟨g1, -⟩
    · have hq' := g4 ▸ hq
      exact .child (Array.getElem?_eq_getElem g1) g2 (g3 ▸ hk) hq' (ih (hp i g1 g2 j hq'))
    · omega

end

namespace StreamGen
open rmpv_stream

/-- The block `i`, while it is live, is a talloc allocation under `b`. -/
def Kid (m : Mem) (b i : Nat) : Prop :=
  ∃ blk, m.blocks[i]? = some blk ∧ (blk.live = true → blk.kind = .talloc ∧ blk.parent = some b)

/-- The block `i`, where it is a live talloc allocation, is one under the
block `p` points into. A static string is none. -/
def HeldBy (m : Mem) (p : Ptr) (i : Nat) : Prop :=
  ∃ blk, m.blocks[i]? = some blk ∧
    (blk.live = true → blk.kind = .talloc → ∃ b o, p = .obj b o ∧ blk.parent = some b)

/-- The member `close` is of the backend whose record `priv` is; or null, for
a backend that keeps no other stream and no `AVIOContext`. -/
def CloseFits : backend.CloseFn → backend.Priv → Prop
  | .Null, .Slicing _ => False
  | .Null, .AesCtr _ => False
  | .Null, .Concat _ => False
  | .Null, .Lavf _ => False
  | .Null, _ => True
  | .CbClose, .Cb _ => True
  | .FileClose, .File _ => True
  | .LavfCloseF, .Lavf _ => True
  | .SliceClose, .Slicing _ => True
  | .AesCtrClose, .AesCtr _ => True
  | .ConcatClose, .Concat _ => True
  | _, _ => False

/-- The member `write_buffer` is of the backend whose record `priv` is, or null. -/
def WriteFits : backend.WriteBufferFn → backend.Priv → Prop
  | .Null, _ => True
  | .FileWriteBuffer, .File _ => True
  | .LavfWriteBuffer, .Lavf _ => True
  | _, _ => False

/-- The block `r` that `priv` points to in a stream with the struct `b`: a
talloc allocation under it; or, for `stream_lavf.c`, the `AVIOContext`, which
is FFmpeg's and in no talloc tree. -/
def Stowed (m : Mem) (b : Nat) (c : backend.CloseFn) (r : Nat) : Prop :=
  Kid m b r ∨ (c = .LavfCloseF ∧ HeldBy m (.obj b 0) r)

/-- `p'` may take the place of the record `p` in a stream: it is of the same
backend. -/
def SameRecord (p p' : backend.Priv) : Prop :=
  (∀ c, CloseFits c p → CloseFits c p') ∧ (∀ f, WriteFits f p → WriteFits f p') ∧ ∀ w, p = .AesCtr w → ∃ w', p' = .AesCtr w'

/-- The talloc tree of the stream `v` whose struct is the block `b`, with the
ring `q` and the record `pp`: `b` is a root and has no destructor; the ring
and the record hang under it (`Stowed`); `close` and `write_buffer` are the record's; and no block of the
tree has a destructor but the record of `stream_aes_ctr.c`. -/
structure Clan (m : Mem) (b : Nat) (v : stream_h.Stream) (q pp : Ptr) : Prop where
  parents : ParentsIn m
  root : ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.parent = none ∧ blk.dtor = none
  ring : ∀ r j, q = .obj r j → Kid m b r
  priv : ∀ r j, pp = .obj r j → Stowed m b v.close r
  fits : CloseFits v.close v.priv_
  pens : WriteFits v.write_buffer v.priv_
  heirs : ∀ i blk d, InTree m b i → m.blocks[i]? = some blk → blk.dtor = some d →
    d = aesPrivDtor ∧ pp = .obj i 0 ∧ ∃ w, v.priv_ = .AesCtr w

variable {m m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop} {b i : Nat} {p : Ptr}

theorem SameRecord.refl (p : backend.Priv) : SameRecord p p := ⟨fun _ h => h, fun _ h => h, fun w h => ⟨w, h⟩⟩

/-- Two records that are values of one constructor. -/
macro "same_record" : tactic => `(tactic| exact ⟨fun c h => by cases c <;> first | exact h | exact h.elim,
  fun f h => by cases f <;> first | exact h | exact h.elim, fun _ h => by
  first | cases h; done | exact ⟨_, rfl⟩⟩)

theorem Kid.lt (h : Kid m b i) : i < m.blocks.size := by
  obtain ⟨blk, h, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem HeldBy.lt (h : HeldBy m p i) : i < m.blocks.size := by
  obtain ⟨blk, h, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h).1

theorem Kid.held (h : Kid m b i) (o : Int) : HeldBy m (.obj b o) i := by
  obtain ⟨blk, h1, h2⟩ := h
  exact ⟨blk, h1, fun hl _ => ⟨b, o, rfl, (h2 hl).2⟩⟩

theorem Kid.moved (h : Kid m b i) (hm : Moved m m' A A' W) : Kid m' b i := by
  have hi := h.lt
  obtain ⟨blk, h1, h2⟩ := h
  rw [Array.getElem?_eq_getElem hi] at h1
  have h1 := Option.some.inj h1
  subst h1
  refine ⟨_, Array.getElem?_eq_getElem (hm.lt hi), fun hl => ?_⟩
  rcases hm.tall i (hm.lt hi) hl with ⟨g1, g2, g3, g4, -⟩ | ⟨g1, -⟩
  · rw [g3, g4]; exact h2 g2
  · omega

theorem HeldBy.moved (h : HeldBy m p i) (hm : Moved m m' A A' W) : HeldBy m' p i := by
  have hi := h.lt
  obtain ⟨blk, h1, h2⟩ := h
  rw [Array.getElem?_eq_getElem hi] at h1
  have h1 := Option.some.inj h1
  subst h1
  refine ⟨_, Array.getElem?_eq_getElem (hm.lt hi), fun hl hk => ?_⟩
  rcases hm.tall i (hm.lt hi) hl with ⟨g1, g2, g3, g4, -⟩ | ⟨g1, -⟩
  · rw [g4]; exact h2 g2 (g3 ▸ hk)
  · omega

theorem Kid.same (h : Kid m b i) (hs : m'.blocks[i]? = m.blocks[i]?) : Kid m' b i := by
  obtain ⟨blk, h1, h2⟩ := h
  exact ⟨blk, hs.trans h1, h2⟩

theorem HeldBy.same (h : HeldBy m p i) (hs : m'.blocks[i]? = m.blocks[i]?) : HeldBy m' p i := by
  obtain ⟨blk, h1, h2⟩ := h
  exact ⟨blk, hs.trans h1, h2⟩

variable {c : backend.CloseFn}

theorem Stowed.held (h : Stowed m b c i) : HeldBy m (.obj b 0) i := h.elim (·.held 0) (·.2)

theorem Stowed.kid (h : Stowed m b c i) (hc : c ≠ .LavfCloseF) : Kid m b i := h.resolve_right fun h => hc h.1

theorem Stowed.moved (h : Stowed m b c i) (hm : Moved m m' A A' W) : Stowed m' b c i :=
  h.imp (·.moved hm) fun h => ⟨h.1, h.2.moved hm⟩

theorem Stowed.same (h : Stowed m b c i) (hs : m'.blocks[i]? = m.blocks[i]?) : Stowed m' b c i :=
  h.imp (·.same hs) fun h => ⟨h.1, h.2.same hs⟩

variable {v v' : stream_h.Stream} {q q' pp : Ptr}

theorem Clan.lt (h : Clan m b v q pp) : b < m.blocks.size := by
  obtain ⟨blk, h, -⟩ := h.root
  exact (Array.getElem?_eq_some_iff.mp h).1

/-- A call keeps the tree of a stream whose struct is still live. -/
theorem Clan.moved (h : Clan m b v q pp) (hm : Moved m m' A A' W)
    (hl : ∃ blk, m'.blocks[b]? = some blk ∧ blk.live = true) : Clan m' b v q pp := by
  have hb := h.lt
  refine ⟨h.parents.moved hm, ?_, fun r j he => (h.ring r j he).moved hm,
    fun r j he => (h.priv r j he).moved hm, h.fits, h.pens, fun i blk d hi h1 hd => ?_⟩
  · obtain ⟨blk, h1, h2⟩ := hl
    obtain ⟨h3, rfl⟩ := Array.getElem?_eq_some_iff.mp h1
    obtain ⟨blk, g1, g2, g3, g4⟩ := h.root
    obtain ⟨g5, rfl⟩ := Array.getElem?_eq_some_iff.mp g1
    rcases hm.tall b h3 h2 with ⟨k1, k2, k3, k4, k5⟩ | ⟨k1, -⟩
    · exact ⟨_, h1, h2, k4.trans g3, k5.trans g4⟩
    · omega
  · obtain ⟨h3, rfl⟩ := Array.getElem?_eq_some_iff.mp h1
    have hlive : m'.blocks[i].live = true := by
      cases hi with
      | root =>
        obtain ⟨blk, g1, g2⟩ := hl
        obtain ⟨g3, rfl⟩ := Array.getElem?_eq_some_iff.mp g1
        exact g2
      | child k1 k2 => obtain ⟨g3, rfl⟩ := Array.getElem?_eq_some_iff.mp k1; exact k2
    rcases hm.tall i h3 hlive with ⟨k1, k2, k3, k4, k5⟩ | ⟨k1, k2, -⟩
    · exact h.heirs i _ d (hm.inTree h.parents hi hb k1) (Array.getElem?_eq_getElem k1) (k5 ▸ hd)
    · rw [k2] at hd; cases hd

/-- A new ring under the struct. -/
theorem Clan.ringTo (h : Clan m b v q pp) (hq : ∀ r j, q' = .obj r j → Kid m b r) : Clan m b v q' pp :=
  ⟨h.parents, h.root, hq, h.priv, h.fits, h.pens, h.heirs⟩

/-- The same tree under a stream with the same `close` and `write_buffer` and a record of the
same kind. -/
theorem Clan.record (h : Clan m b v q pp) (hc : v'.close = v.close) (hw : v'.write_buffer = v.write_buffer) (hs : SameRecord v.priv_ v'.priv_) :
    Clan m b v' q pp :=
  ⟨h.parents, h.root, h.ring, hc ▸ h.priv, hc ▸ hs.1 _ h.fits, hw ▸ hs.2.1 _ h.pens, fun i blk d h1 h2 h3 => by
    obtain ⟨g1, g2, w, g3⟩ := h.heirs i blk d h1 h2 h3
    exact ⟨g1, g2, hs.2.2 w g3⟩⟩

end StreamGen
end Equiv
