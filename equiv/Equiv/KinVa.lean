import Equiv.Kin
/-!
# Parents of allocations through a variadic call

What `kin_run` (`Equiv/Kin.lean`) needs of the steps of a variadic function
and of libc's `vsnprintf`: a `va_list` is state of the model beside its
blocks, so its operations make no allocation and change no parent.
-/
namespace Equiv
open Achates

namespace Contract

/-- The clause of `vsnprintf`'s contract (`Contract.vsnprintf`) on the
objects of the memory, about libc's `f`: where `f buf size fmt ap` returns,
every object is still there, as live as it was, of the same kind and with
the same parent, and what `f` made for itself has ended. glibc's `vsnprintf`
may take memory for a long text or a large precision, which is its own and
which it gives back. -/
def vsnprintfBlocks (f : Ptr → U64 → Ptr → Ptr → M I32) : Prop :=
  ∀ (m : Mem) (buf : Ptr) (size : U64) (fmt ap : Ptr) (x : I32) (m' : Mem),
    (f buf size fmt ap).run m = .ok (x, m') →
    m.blocks.size ≤ m'.blocks.size ∧
    (∀ (i : Nat) (blk : Block), m.blocks[i]? = some blk → ∃ blk' : Block, m'.blocks[i]? = some blk' ∧
      blk'.live = blk.live ∧ blk'.kind = blk.kind ∧ blk'.parent = blk.parent) ∧
    ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = false

end Contract

section
variable {α : Type} {par : Option Nat} {k : Nat} {M M' : Mem}

/-- A step that changes no block. -/
theorem KinStep.same (h : M'.blocks = M.blocks) : KinStep par k M M' := by
  refine ⟨by rw [h], fun i _ hl => ?_, fun _ ha => ?_⟩
  · unfold LiveAt at hl ⊢
    rwa [h] at hl
  · unfold AllKin at ha ⊢
    rwa [h]

/-- A computation that changes the memory beside its blocks. -/
theorem KeepsKin.beside (g : Mem → Mem) (h : ∀ m, (g m).blocks = m.blocks) :
    KeepsKin par k (modify g : Achates.M Unit) :=
  ⟨fun _ M a M' _ hr => by
    cases hr
    exact KinStep.same (h M)⟩

theorem KeepsKin.vaEnter (args : List VArg) :
    KeepsKin par k (VaList.enter args) := by
  unfold VaList.enter
  kin_run

theorem KeepsKin.vaLeave (n : Nat) :
    KeepsKin par k (VaList.leave n) := by
  unfold VaList.leave
  kin_run

theorem KeepsKin.vaCall :
    KeepsKin par k VaList.call := by
  unfold VaList.call
  kin_run

theorem KeepsKin.vaCheckEnded (c : Nat) :
    KeepsKin par k (VaList.checkEnded c) := by
  unfold VaList.checkEnded
  kin_run

theorem KeepsKin.vaStart (p : Ptr) (args c : Nat) :
    KeepsKin par k (VaList.start p args c) := by
  unfold VaList.start VaList.fresh
  kin_run

theorem KeepsKin.vaCopy (dst src : Ptr) (c : Nat) :
    KeepsKin par k (VaList.copy dst src c) := by
  unfold VaList.copy VaList.held VaList.fresh
  kin_run

theorem KeepsKin.vaEnd (p : Ptr) (c : Nat) :
    KeepsKin par k (VaList.end p c) := by
  unfold VaList.end VaList.held
  kin_run

theorem KeepsKin.vaPassing (p : Ptr) {x : Achates.M α} (h : KeepsKin par k x) :
    KeepsKin par k (VaList.passing p x) := by
  unfold VaList.passing
  refine .bind .get fun m => .bind h fun r => ?_
  kin_run

theorem KeepsKin.vsnprintf {f : Ptr → U64 → Ptr → Ptr → Achates.M I32} (h : Contract.vsnprintfBlocks f)
    (buf : Ptr) (size : U64) (fmt ap : Ptr) : KeepsKin par k (f buf size fmt ap) := by
  refine ⟨fun _ M a M' _ hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h M buf size fmt ap a M' hr
  have hg : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → blk.live = true →
      ∃ blk0 : Block, M.blocks[i]? = some blk0 ∧ blk0.live = true ∧ blk0.kind = blk.kind ∧
        blk0.parent = blk.parent := by
    intro i blk hi hl
    by_cases hlt : i < M.blocks.size
    · obtain ⟨blk', hb', e1, e2, e3⟩ := h2 i _ (Array.getElem?_eq_getElem hlt)
      rw [hi] at hb'
      cases hb'
      exact ⟨_, Array.getElem?_eq_getElem hlt, e1.symm.trans hl, e2.symm, e3.symm⟩
    · rw [h3 i blk (Nat.not_lt.mp hlt) hi] at hl
      cases hl
  refine ⟨h1, fun i _ hl => ?_, fun _ ha i blk hi hb hl hk => ?_⟩
  · obtain ⟨blk, hb, hl⟩ := hl
    obtain ⟨blk0, h, hl0, -⟩ := hg i blk hb hl
    exact ⟨blk0, h, hl0⟩
  · obtain ⟨blk0, h, hl0, hk0, hp0⟩ := hg i blk hb hl
    rw [← hp0]
    exact ha i blk0 hi h hl0 (hk0.trans hk)

end

end Equiv
