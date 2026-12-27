import Equiv.Env
import Equiv.Kin
/-!
# Parents of allocations through calls from outside

What `kin_run` (`Equiv/Kin.lean`) needs of the steps of a variadic function
and of the callees a theorem takes with a contract. A `va_list` is state of
the model beside its blocks, so its operations make no allocation and
change no parent.

The contracts say what a callee does where its arguments are as they should
be, and `kin_run` goes through a function without knowing that they are. So
a clause of its own says the little it needs of every call that returns
(`Makes`). `docs/research/contract-check/blocks_check.c` checks the clauses
of `getcwd`, `stat`, `getenv` and `ta_asprintf`.
-/
namespace Equiv
open Achates

namespace Contract

/-- Where `x` returns, every object is still there, as live as it was, of
the same kind and with the same talloc parent and destructor, and `K` holds
of each live one that `x` made. -/
def Makes {α : Type} (K : Block → Prop) (x : M α) : Prop :=
  ∀ (m : Mem) (a : α) (m' : Mem), x.run m = .ok (a, m') →
    m.blocks.size ≤ m'.blocks.size ∧
    (∀ (i : Nat) (blk : Block), m.blocks[i]? = some blk →
      ∃ blk' : Block, m'.blocks[i]? = some blk' ∧
      blk'.live = blk.live ∧ blk'.kind = blk.kind ∧ blk'.parent = blk.parent ∧
      blk'.dtor = blk.dtor) ∧
    ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      K blk

/-- libc's `vsnprintf` gives back what it takes for itself: glibc's may take
memory for a long text or a large precision. -/
def vsnprintfBlocks (f : Ptr → U64 → Ptr → Ptr → M I32) : Prop :=
  ∀ buf size fmt ap, Makes (fun _ => False) (f buf size fmt ap)

/-- So do libc's `getcwd` and `stat`. -/
def getcwdBlocks (f : Ptr → U64 → M Ptr) : Prop := ∀ buf n, Makes (fun _ => False) (f buf n)

def statBlocks (f : Ptr → Ptr → M I32) : Prop := ∀ p st, Makes (fun _ => False) (f p st)

/-- What libc's `getenv` leaves in the model is the environment's
(`WorldBlock`), no allocation of talloc's. -/
def getenvBlocks (f : Ptr → M Ptr) : Prop :=
  ∀ p, Makes (fun blk => WorldBlock blk ∧ blk.parent = none) (f p)

/-- What mpv's `ta_asprintf` leaves is an allocation under the parent it is
handed, with no destructor, and the object it returns is one it made. -/
def taAsprintfBlocks (f : Ptr → Ptr → List VArg → M Ptr) : Prop :=
  ∀ ctx fmt args, Makes (fun blk => blk.kind = .talloc ∧ blk.parent = parentOf ctx ∧
    blk.dtor = none) (f ctx fmt args) ∧
    ∀ (m : Mem) (b : Nat) (o : Int) (m' : Mem), (f ctx fmt args).run m = .ok (.obj b o, m') →
      m.blocks.size ≤ b

end Contract

section
variable {α : Type} {par : Option Nat} {k : Nat} {M M' : Mem}

/-- A step that changes no block. -/
theorem KinStep.same (h : M'.blocks = M.blocks) : KinStep par k M M' := by
  refine ⟨by rw [h], fun i _ hl => ?_, fun _ ha => ?_, fun _ ha => ?_⟩
  · unfold LiveAt at hl ⊢
    rwa [h] at hl
  · unfold AllKin at ha ⊢
    rwa [h]
  · unfold NoDtorFrom at ha ⊢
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

/-- A callee that makes no talloc allocation but under `par`, and none with
a destructor. -/
theorem KeepsKin.makes {K : Block → Prop} {x : Achates.M α} (h : Contract.Makes K x)
    (hK : ∀ blk, K blk → blk.dtor = none ∧ (blk.kind = .talloc → blk.parent = par)) :
    KeepsKin par k x := by
  refine ⟨fun _ M a M' _ hr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h M a M' hr
  have hg : ∀ (i : Nat) (blk : Block), M'.blocks[i]? = some blk → blk.live = true →
      (∃ blk0 : Block, M.blocks[i]? = some blk0 ∧ blk0.live = true ∧ blk0.kind = blk.kind ∧
        blk0.parent = blk.parent ∧ blk0.dtor = blk.dtor) ∨ (M.blocks.size ≤ i ∧ K blk) := by
    intro i blk hi hl
    by_cases hlt : i < M.blocks.size
    · obtain ⟨blk', hb', e1, e2, e3, e4⟩ := h2 i _ (Array.getElem?_eq_getElem hlt)
      rw [hi] at hb'
      cases hb'
      exact .inl ⟨_, Array.getElem?_eq_getElem hlt, e1.symm.trans hl, e2.symm, e3.symm, e4.symm⟩
    · exact .inr ⟨Nat.not_lt.mp hlt, h3 i blk (Nat.not_lt.mp hlt) hi hl⟩
  refine ⟨h1, fun i hi hl => ?_, fun _ ha i blk hi hb hl hk => ?_, fun _ ha i blk hi hb hl => ?_⟩
  · obtain ⟨blk, hb, hl⟩ := hl
    rcases hg i blk hb hl with ⟨blk0, h, hl0, -⟩ | ⟨h, -⟩
    · exact ⟨blk0, h, hl0⟩
    · omega
  · rcases hg i blk hb hl with ⟨blk0, h, hl0, hk0, hp0, -⟩ | ⟨-, h⟩
    · rw [← hp0]
      exact ha i blk0 hi h hl0 (hk0.trans hk)
    · exact (hK blk h).2 hk
  · rcases hg i blk hb hl with ⟨blk0, h, hl0, -, -, hd0⟩ | ⟨-, h⟩
    · rw [← hd0]
      exact ha i blk0 hi h hl0
    · exact (hK blk h).1

/-- One that makes nothing it leaves. -/
theorem KeepsKin.makes_none {x : Achates.M α} (h : Contract.Makes (fun _ => False) x) :
    KeepsKin par k x := .makes h fun _ h => h.elim

theorem KeepsKin.vsnprintf {f : Ptr → U64 → Ptr → Ptr → Achates.M I32}
    (h : Contract.vsnprintfBlocks f) (buf : Ptr) (size : U64) (fmt ap : Ptr) :
    KeepsKin par k (f buf size fmt ap) := .makes_none (h buf size fmt ap)

theorem KeepsKin.getenv {f : Ptr → Achates.M Ptr} (h : Contract.getenvBlocks f) (p : Ptr) :
    KeepsKin par k (f p) :=
  .makes (h p) fun _ h => ⟨h.1.2.2, fun hk => by rw [h.1.1] at hk; cases hk⟩

theorem KeepsKin.asprintf {f : Ptr → Ptr → List VArg → Achates.M Ptr}
    (h : Contract.taAsprintfBlocks f) {ctx : Ptr} (hc : parentOf ctx = par) (fmt : Ptr)
    (args : List VArg) : KeepsKin par k (f ctx fmt args) :=
  .makes (h ctx fmt args).1 fun _ h => ⟨h.2.2, fun _ => h.2.1.trans hc⟩

end

end Equiv
