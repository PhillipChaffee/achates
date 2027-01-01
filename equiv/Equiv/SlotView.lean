import Equiv.BstrRef
/-!
# Where a callee leaves its views, for a caller that pops its locals

A caller that copies a `bstr` argument into a local, hands the copy to a
callee and pops the local after the call (`bstr_getline` hands its `str`
to `bstr_splitchar` that way) keeps the callee's views only if they do not
point into the local. The callee's theorem says where they point, as the
caller states it again:

* `SameBlock args r` after a view in a pair (`IsBstr m' r y.1`), as
  `calls.rs` adds it after a view result;
* `SlotView m' p args` after a `bstr` the callee left in the 16 bytes at
  `p` (`BstrIn m' p y.2`): it points into the block of one of the `bstr`
  arguments `args`.

At the callee's leaves, `view_store_leaf` proves them (a view a callee
returned, stored: `SlotView.store`). At the caller's leaf, `view_pop_leaf`
takes the callee's frame past the kills of the caller's locals
(`UnchangedInBut`) and its views into the memory after them
(`IsBstr.keep`, `BstrIn.keep`). Both are alternatives of `slot_leaf` that
fail at once where the goal has none of these facts.

A callee that reads the static objects (`split_ext` reads `"."`) assumes
`StaticsReady` of the memory at the call, which holds the caller's locals
too; `StaticsReady.frame` gives it from the caller's own, as an
alternative of `contract_arg`.
-/
open Achates
namespace Equiv

/-- The 16 bytes at `p`, in a block of `m`, hold a `bstr` that points into
the block one of the `bstr`s `args` points into. -/
def SlotView (m : Mem) (p : Ptr) (args : List Agg) : Prop :=
  ∃ b o, p = .obj b o ∧ b < m.blocks.size ∧ SameBlock args ⟨bytesAt m b o 16⟩

theorem region_lt {m : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) : b < m.blocks.size := by
  obtain ⟨_, _, _, he, hb, -⟩ := h
  cases he
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- A store of a whole `bstr` value that points into an argument's block:
the 16 bytes hold it after. The memory is written as the run's normal form
has it (`BstrIn.store`). -/
theorem SlotView.store {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc w0 : Nat}
    {b : Nat} {o : Int} {v : Agg} {args : List Agg}
    (ha : AccessOk ⟨X, va, vl, vc, w0⟩ b o 16 8 true) (hsz : v.bytes.size = 16)
    (hs : SameBlock args v) :
    SlotView ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc, w0⟩ (.obj b o) args := by
  have h0 : 0 ≤ o := (accessOk_facts ha).1
  have hlt : b < X.size := accessOk_lt ha
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc, w0⟩ : Mem) = wr ⟨X, va, vl, vc, w0⟩ b o v.bytes := by
    simp [wr, h0]
  rw [hw]
  refine ⟨b, o, rfl, by simpa [wr, h0] using hlt, ?_⟩
  have hby : bytesAt (wr ⟨X, va, vl, vc, w0⟩ b o v.bytes) b o 16 = v.bytes := by
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨-, -, hn, -, -⟩ := ha
      simp only [bytesAt, blockOf, wr_getElem?, h0, true_and, ite_true, hb, Option.map_some,
        Option.getD_some]
      exact Loop.extract_write_same _ _ _ _ (by omega) (by omega)
    · exact ha.elim
  rw [hby]
  exact hs

/-- A view stored in the 16 bytes at `(b, o)`, past a later store of 16
bytes beside them (`bstr_split_tok` stores into `out_left`, then into
`out_right`). -/
theorem SlotView.store_beside {X : Array Block} {va : Array VaArgs} {vl : Array VaState}
    {vc w0 : Nat} {b b' : Nat} {o o' : Int} {v : Agg} {args : List Agg}
    (h : SlotView ⟨X, va, vl, vc, w0⟩ (.obj b o) args) (h0 : 0 ≤ o) (h0' : 0 ≤ o')
    (hp : ApartAt (.obj b o) 16 (.obj b' o') 16) (hsz : v.bytes.size = 16) :
    SlotView ⟨X.modify b' fun blk => { blk with data := write blk.data o'.toNat v.bytes }, va, vl,
      vc, w0⟩ (.obj b o) args := by
  have hw : (⟨X.modify b' fun blk => { blk with data := write blk.data o'.toNat v.bytes }, va, vl,
      vc, w0⟩ : Mem) = wr ⟨X, va, vl, vc, w0⟩ b' o' v.bytes := by
    simp [wr, h0']
  rw [hw]
  obtain ⟨b1, o1, hp1, hlt, hs⟩ := h
  cases hp1
  refine ⟨b, o, rfl, by simpa [wr, h0'] using hlt, ?_⟩
  rw [bytesAt_wr_beside _ _ _ _ _ _ _ h0 (by rw [hsz]; exact hp)]
  exact hs

/-- A block's access, past a store into the memory: the store keeps each
block's size and flags. -/
theorem accessOk_modify_write {X : Array Block} {va : Array VaArgs} {vl : Array VaState}
    {vc w0 : Nat} {b : Nat} {o : Int} {bs : Array MByte} {b' : Nat} {off : Int} {n al : Nat}
    {w : Bool} (h0 : 0 ≤ o) (h : AccessOk ⟨X, va, vl, vc, w0⟩ b' off n al w) :
    AccessOk ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat bs }, va, vl, vc, w0⟩
      b' off n al w := by
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data o.toNat bs }, va, vl,
      vc, w0⟩ : Mem) = wr ⟨X, va, vl, vc, w0⟩ b o bs := by
    simp [wr, h0]
  rw [hw]
  exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h

/-- `SlotView` in a memory that keeps the caller's blocks. -/
theorem SlotView.frame {m m' : Mem} {p : Ptr} {args : List Agg} (h : SlotView m p args)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : SlotView m' p args := by
  obtain ⟨b, o, hp, hlt, hs⟩ := h
  have hb := hf b hlt
  have hlt' : b < m'.blocks.size := by
    have : (m'.blocks[b]?).isSome := by rw [hb]; simp [hlt]
    simpa using this
  refine ⟨b, o, hp, hlt', ?_⟩
  simp only [bytesAt, blockOf] at hs ⊢
  rw [hb]
  exact hs

/-- A view of `m` that points into the block of one of `args`, in a memory
that keeps those blocks: the caller's after it pops its locals. -/
theorem IsBstr.keep {m m' : Mem} {r : Agg} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    {args : List Agg} (hr : IsBstr m r y) (hs : SameBlock args r)
    (hargs : ∀ a ∈ args, ∃ b o, Agg.get Ptr a 0 = .ok (.obj b o) ∧
      m'.blocks[b]? = m.blocks[b]?) : IsBstr m' r y := by
  obtain ⟨a, hm, b, o, o', ha, hrp⟩ := hs
  obtain ⟨b', o1, ha', hf⟩ := hargs a hm
  have hb : b' = b := by
    have := ha'.symm.trans ha
    injection this with this
    injection this
  subst hb
  obtain ⟨hsz, p, hp, hl, hR⟩ := hr
  have hptr : p = .obj b' o' := by
    have := hp.symm.trans hrp
    injection this
  subst hptr
  exact ⟨hsz, _, hp, hl, region_frame_at hR fun _ => hf⟩

/-- A `bstr` a callee left in the 16 bytes at `p`, in a memory that keeps
the block of `p` and the blocks of `args`, one of which it points into
(`SlotView`): the caller's after it pops its locals. -/
theorem BstrIn.keep {m m' : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {args : List Agg} (h : BstrIn m (.obj b o) s) (hv : SlotView m (.obj b o) args)
    (hp : m'.blocks[b]? = m.blocks[b]?)
    (hargs : ∀ a ∈ args, ∃ b o, Agg.get Ptr a 0 = .ok (.obj b o) ∧
      m'.blocks[b]? = m.blocks[b]?) : BstrIn m' (.obj b o) s := by
  obtain ⟨b1, o1, v, hp1, ha, hby, hvb, hov⟩ := h
  cases hp1
  obtain ⟨b2, o2, hp2, -, hs⟩ := hv
  cases hp2
  rw [hby] at hs
  refine ⟨_, _, v, rfl, ?_, ?_, IsBstr.keep hvb hs hargs, hov⟩
  · unfold AccessOk at ha ⊢
    rw [hp]
    exact ha
  · simp only [bytesAt, blockOf, hp] at hby ⊢
    exact hby

/-- Where the 16 bytes at `p` point, in a memory that keeps their block. -/
theorem SlotView.keep {m m' : Mem} {b : Nat} {o : Int} {args : List Agg}
    (h : SlotView m (.obj b o) args) (hf : m'.blocks[b]? = m.blocks[b]?) :
    SlotView m' (.obj b o) args := by
  obtain ⟨b1, o1, hp, hlt, hs⟩ := h
  cases hp
  refine ⟨b, o, rfl, ?_, ?_⟩
  · have : (m'.blocks[b]?).isSome := by rw [hf]; simp [hlt]
    simpa using this
  · simp only [bytesAt, blockOf] at hs ⊢
    rw [hf]
    exact hs

/-! ## The callee's frame past the caller's pop -/

/-- `UnchangedIn` while the locals at the indices `L` are still live
(`Loop.UnchangedBut` for a callee that writes the regions `rs`). -/
def UnchangedInBut (m m' : Mem) (rs : List (Ptr × Nat)) (L : List Nat) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
    blk'.data.size = m.blocks[i].data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → i ∉ L → m'.blocks[i].live = false)

theorem unchangedIn_of_butIn {m m' : Mem} {rs : List (Ptr × Nat)}
    (h : UnchangedInBut m m' rs []) : UnchangedIn m m' rs :=
  ⟨h.1, h.2.1, fun i hi hk => h.2.2 i hi hk List.not_mem_nil⟩

/-- The last kill of the caller's pop: the local `j` is dead after it. -/
theorem butIn_kill {m w : Mem} {bs : Array Block} {j : Nat} {L : List Nat}
    {rs : List (Ptr × Nat)} (h : UnchangedInBut m { w with blocks := bs } rs (j :: L))
    (hj : m.blocks.size ≤ j) : UnchangedInBut m { w with blocks := bs.modify j kill } rs L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa only [Array.size_modify] using h1, ?_, ?_⟩
  · intro i hi
    obtain ⟨blk', hb, rest⟩ := h2 i hi
    refine ⟨blk', ?_, rest⟩
    simp only [Array.getElem?_modify, show ¬ j = i by omega, ↓reduceIte]
    exact hb
  · intro i hi hk hL
    simp only [Array.size_modify] at hi
    show (bs.modify j kill)[i].live = false
    rw [Array.getElem_modify]
    split
    · rfl
    · exact h3 i hi hk (by simp only [List.mem_cons, not_or]; exact ⟨by omega, hL⟩)

/-- A callee's frame after the caller's locals: the normal form keeps the
caller's blocks (`Loop.UnchangedBut`), and the callee writes `rs` alone. -/
theorem butIn_trans {m m₀ m' : Mem} {L : List Nat} {rs : List (Ptr × Nat)}
    (h0 : Loop.UnchangedBut m m₀ L) (h : UnchangedIn m₀ m' rs) : UnchangedInBut m m' rs L := by
  obtain ⟨a1, a2, a3⟩ := h0
  obtain ⟨b1, b2, b3⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    have hi0 : i < m₀.blocks.size := by omega
    have he : m₀.blocks[i] = m.blocks[i] := by
      have := a2 i hi
      rw [Array.getElem?_eq_getElem hi0] at this
      exact Option.some.inj this
    obtain ⟨blk', h1', h2', h3', h4'⟩ := b2 i hi0
    rw [he] at h2' h3'
    refine ⟨blk', h1', h2', h3', fun j hj => ?_⟩
    rw [h4' j hj, he]
  · intro i hi hk hL
    by_cases hi0 : i < m₀.blocks.size
    · obtain ⟨blk', h1', h2', -, -⟩ := b2 i hi0
      have hl : blk'.live = m₀.blocks[i].live := by
        have := congrArg Block.live h2'
        simpa using this
      rw [Array.getElem?_eq_getElem hi] at h1'
      rw [Option.some.inj h1', hl]
      exact a3 i hi0 hk hL
    · exact b3 i hi (by omega)

/-! ## A callee that reads the static objects -/

/-- The static objects are as `init` leaves them in a memory that keeps the
caller's blocks: the caller's, with its locals pushed and stored, at a call
of a callee whose theorem assumes them. -/
theorem StaticsReady.frame {init : M Unit} {m m' : Mem} (h : StaticsReady init m)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : StaticsReady init m' := by
  obtain ⟨m0, hrun, hs, he⟩ := h
  refine ⟨m0, hrun, ?_, fun i hi => ?_⟩
  · rcases Nat.eq_zero_or_pos m0.blocks.size with h0 | h0
    · omega
    · have hlt : m0.blocks.size - 1 < m.blocks.size := by omega
      have h1 := hf _ hlt
      rw [Array.getElem?_eq_getElem hlt] at h1
      have := (Array.getElem?_eq_some_iff.mp h1).1
      omega
  · rw [hf i (by omega)]
    exact he i hi

end Equiv

/-- The pushes and stores of the caller's normal form, before a callee's
frame: what `slot_pop` peels for `Unchanged`. -/
macro "locals_peel" : tactic => `(tactic| (
    repeat (first
      | (refine Equiv.Loop.but_push ?_ ?_
         on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
           List.not_mem_nil, or_false, or_true, true_or] <;> omega))
      | (refine Equiv.Loop.but_modify ?_ ?_ ?_
         on_goal 2 => (simp only [Array.size_modify]; omega)
         on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
           List.not_mem_nil, or_false, or_true, true_or] <;> omega)))
    exact Equiv.Loop.but_refl _ _))

/-- An argument of a view's `SameBlock` or `SlotView`, kept: it points into
a block of the caller's, which the pop does not kill. -/
macro "args_kept" : tactic => `(tactic| (
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact ⟨_, _, by with_reducible assumption, by block_simp⟩))

open Lean Elab Tactic Meta in
/-- The caller's leaf after a call that wrote the 16 bytes it was given,
where the caller then pops its locals: the callee's frame past the kills
(`UnchangedInBut`), and the callee's views, which point into the blocks of
its `bstr` arguments (`SameBlock`, `SlotView`), kept. Fails at once
without a callee's `UnchangedIn` on a memory the kills leave. -/
elab "view_pop_leaf" : tactic => do
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "view_pop_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    unless (mem.find? (·.isConstOf ``Equiv.kill)).isSome do
      throwError "view_pop_leaf: no pop"
    let mut found : Option (Expr × Expr) := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
      let m2 := ty.getArg! 1
      unless m2.isFVar do continue
      if (mem.find? (· == m2)).isSome then found := some (d.toExpr, m2)
    let some (hU, m2) := found | throwError "view_pop_leaf: no callee frame"
    -- The caller's blocks, as facts `omega` sees.
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := Equiv.region_lt $h))
    let hUs ← Term.exprToSyntax hU
    let m2s ← Term.exprToSyntax m2
    evalTactic (← `(tactic| (
      refine And.intro ?hin ?hrest
      case hin =>
        refine Equiv.unchangedIn_of_butIn ?_
        repeat (refine Equiv.butIn_kill ?_ (by first | omega | (simp only [Array.size_modify]; omega)))
        refine Equiv.butIn_trans ?_ $hUs
        locals_peel
      case hrest =>
        try casesm* _ ∧ _
        repeat' (first
          | (target_is Equiv.IsBstr
             refine Equiv.IsBstr.keep (m := $m2s) (by assumption) (by assumption) ?_
             args_kept)
          | (target_is Equiv.BstrIn
             refine Equiv.BstrIn.keep (m := $m2s) (by assumption) (by assumption) (by block_simp) ?_
             args_kept)
          | (target_is Equiv.SlotView
             exact Equiv.SlotView.keep (m := $m2s) (by assumption) (by block_simp))
          | (target_is Equiv.SameBlock; assumption)
          | (target_is And; refine And.intro ?_ ?_)
          | rfl
          | decide))))

open Lean Elab Tactic Meta in
/-- `slot_store_leaf` for a statement that also says where the views lie
(`SameBlock`, `SlotView`): the callee's own `SameBlock` facts, and a view
a callee returned, stored (`SlotView.store`). Fails at once where the goal
has neither. -/
elab "view_store_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let views := (goal.find? fun e =>
      e.isConstOf ``Equiv.SlotView || e.isConstOf ``Equiv.SameBlock).isSome
    unless views do throwError "view_store_leaf: no view's block in the goal"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "view_store_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "view_store_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 5 do throwError "view_store_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => slot_written
      case hrest =>
        intro hf
        repeat' (first
          | (target_is Equiv.BstrIn; refine Equiv.BstrIn.frame ?_ hf; slot_bstr)
          | (target_is Equiv.SlotView
             refine Equiv.SlotView.frame ?_ hf
             repeat (refine Equiv.SlotView.store_beside ?_ (by assumption) (by assumption) (by assumption) (by assumption))
             first
               | assumption
               | (refine Equiv.SlotView.store ?_ (by assumption) (by assumption)
                  repeat (refine Equiv.accessOk_modify_write (by assumption) ?_)
                  first
                    | exact Equiv.BstrIn.access (by assumption)
                    | exact Equiv.BstrSlot.access (by assumption)))
          | (target_is Equiv.SameBlock; assumption)
          | (target_is Equiv.IsBstr; slot_isbstr)
          | (target_is And; refine And.intro ?_ ?_)
          | rfl
          | decide))))

/-- A callee's `StaticsReady` at a call made after the caller pushed or
stored its locals: the caller's own, framed. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (
      target_is Equiv.StaticsReady
      refine Equiv.StaticsReady.frame (m := $(Lean.mkIdent `m)) (by assumption) ?_
      loop_frame))

macro_rules | `(tactic| slot_leaf) => `(tactic| view_store_leaf)
macro_rules | `(tactic| slot_leaf) => `(tactic| view_pop_leaf)
