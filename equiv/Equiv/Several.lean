import Equiv.Locals
import Equiv.Struct
/-!
# Several locals in the struct tier

The struct tier's lemmas about a local take a memory that is another one
with a block pushed or ended (`{ m with blocks := m.blocks.push blk }`).
Once a C function makes a second local, the memory below the last push is
no variable any more: the simplifier writes the memory out,
`⟨(m.blocks.push b1).push b2, m.vaArgs, ..⟩`, and the unifier finds no `m'`
whose blocks are `m.blocks.push b1`. The lemmas here say the same of a
memory given by its parts, so they take any number of locals, and
`mem_parts` puts the parts of a memory together again.

* A local left undefined (`Mem.undefine`) is a store of undefined bytes
  like any other: the step for it in `Equiv/Locals.lean`
  (`run_undefine_new`) takes a local only where its block is the last
  pushed and nothing was written since.
* The places of the locals' blocks are counted from the caller's last one
  (`m.blocks.size + 1`, `Array.size_push`), so that `omega` tells them
  apart.
* `access_among` proves that an access of a local, or of a block of the
  caller's, is defined, through what was pushed and written since; the
  tier's side conditions try it (`wr_disch`).
* `room_among` gives the room a contract with the world asks for in a
  local (`Writable`), wherever its block is among the others.
* `several_frame` closes the frame at the end, whatever the order in which
  the locals end, and through a call that writes only in them.
-/
open Achates
namespace Equiv

section
variable {bs : Array Block} (blk : Block) {a : Array VaArgs} {l : Array VaState} {c w0 : Nat}

/-- A memory from its parts. -/
@[equiv_unfold] theorem mem_parts (m : Mem) :
    (⟨m.blocks, m.vaArgs, m.vaLists, m.vaCalls, m.world⟩ : Mem) = m := rfl

/-! ## A block below the last one pushed -/

@[equiv_unfold] theorem accessOk_parts_push {b : Nat} (h : b < bs.size) (off : Int) (n al : Nat)
    (w : Bool) : AccessOk ⟨bs.push blk, a, l, c, w0⟩ b off n al w ↔ AccessOk ⟨bs, a, l, c, w0⟩ b off n al w :=
  accessOk_push ⟨bs, a, l, c, w0⟩ blk h off n al w

@[equiv_unfold] theorem addOk_parts_push {b : Nat} (h : b < bs.size) (off : Int) (es : Nat)
    (i : Int) : AddOk ⟨bs.push blk, a, l, c, w0⟩ b off es i ↔ AddOk ⟨bs, a, l, c, w0⟩ b off es i :=
  addOk_push ⟨bs, a, l, c, w0⟩ blk h off es i

@[equiv_unfold] theorem run_add_parts_push {b : Nat} (h : b < bs.size) (off : Int) (es : Nat)
    (i : Int) :
    (Ptr.add (.obj b off) es i).run ⟨bs.push blk, a, l, c, w0⟩ =
      withMem ((Ptr.add (.obj b off) es i).run ⟨bs, a, l, c, w0⟩) ⟨bs.push blk, a, l, c, w0⟩ :=
  run_add_push ⟨bs, a, l, c, w0⟩ blk h off es i

@[equiv_unfold] theorem run_load_parts_push {α : Type} [CVal α] {b : Nat} (h : b < bs.size)
    (off : Int) :
    (Mem.load α (.obj b off)).run ⟨bs.push blk, a, l, c, w0⟩ =
      withMem ((Mem.load α (.obj b off)).run ⟨bs, a, l, c, w0⟩) ⟨bs.push blk, a, l, c, w0⟩ :=
  run_load_push ⟨bs, a, l, c, w0⟩ blk h off

@[equiv_unfold] theorem bytesAt_parts_push {b : Nat} (h : b < bs.size) (o : Int) (n : Nat) :
    bytesAt ⟨bs.push blk, a, l, c, w0⟩ b o n = bytesAt ⟨bs, a, l, c, w0⟩ b o n :=
  bytesAt_push ⟨bs, a, l, c, w0⟩ blk h o n

@[equiv_unfold] theorem blockOf_parts_push {b : Nat} (h : b < bs.size) :
    blockOf ⟨bs.push blk, a, l, c, w0⟩ b = blockOf ⟨bs, a, l, c, w0⟩ b :=
  blockOf_push ⟨bs, a, l, c, w0⟩ blk h

/-! ## The last block pushed -/

@[equiv_unfold] theorem accessOk_parts_new {b : Nat} (h : b = bs.size) (off : Int) (n al : Nat)
    (w : Bool) : AccessOk ⟨bs.push blk, a, l, c, w0⟩ b off n al w ↔
      (blk.live = true ∧ 0 ≤ off ∧ off + n ≤ blk.data.size ∧ (w = true → blk.readonly = false) ∧
        (al ≤ 1 ∨ (off.toNat % al = 0 ∧ blk.align % al = 0))) := by
  subst h
  exact accessOk_push_new ⟨bs, a, l, c, w0⟩ blk off n al w

@[equiv_unfold] theorem addOk_parts_new {b : Nat} (h : b = bs.size) (off : Int) (es : Nat)
    (i : Int) : AddOk ⟨bs.push blk, a, l, c, w0⟩ b off es i ↔
      (blk.live = true ∧ 0 ≤ off + i * es ∧ off + i * es ≤ blk.data.size) := by
  subst h
  exact addOk_push_new ⟨bs, a, l, c, w0⟩ blk off es i

/-! ## A block that did not end -/

@[equiv_unfold] theorem run_add_parts_kill {k b : Nat} (h : k ≠ b) (off : Int) (es : Nat)
    (i : Int) :
    (Ptr.add (.obj b off) es i).run ⟨bs.modify k kill, a, l, c, w0⟩ =
      withMem ((Ptr.add (.obj b off) es i).run ⟨bs, a, l, c, w0⟩) ⟨bs.modify k kill, a, l, c, w0⟩ :=
  run_add_kill ⟨bs, a, l, c, w0⟩ h off es i

@[equiv_unfold] theorem run_load_parts_kill {α : Type} [CVal α] {k b : Nat} (h : k ≠ b)
    (off : Int) :
    (Mem.load α (.obj b off)).run ⟨bs.modify k kill, a, l, c, w0⟩ =
      withMem ((Mem.load α (.obj b off)).run ⟨bs, a, l, c, w0⟩) ⟨bs.modify k kill, a, l, c, w0⟩ :=
  run_load_kill ⟨bs, a, l, c, w0⟩ h off

@[equiv_unfold] theorem blockOf_parts_kill {k b : Nat} (h : k ≠ b) :
    blockOf ⟨bs.modify k kill, a, l, c, w0⟩ b = blockOf ⟨bs, a, l, c, w0⟩ b :=
  blockOf_local (kill_get_ne ⟨bs, a, l, c, w0⟩ h)

/-! ## The frame -/

/-- The start of the frame, with the blocks `ks` still to be made. -/
theorem except_parts_refl {m : Mem} {rs : List (Ptr × Nat)} {ks : List Nat}
    (h : ∀ k ∈ ks, m.blocks.size ≤ k) : UnchangedExcept m m rs ks := by
  obtain ⟨h1, h2, h3, -⟩ := except_refl m rs
  exact ⟨h1, h2, fun i hi hi' _ => h3 i hi hi' List.not_mem_nil, h⟩

/-- A block pushed that is one of those the function ends. -/
theorem except_parts_push {m : Mem} {rs : List (Ptr × Nat)} {ks : List Nat}
    (h : UnchangedExcept m ⟨bs, a, l, c, w0⟩ rs ks) (hk : bs.size ∈ ks) :
    UnchangedExcept m ⟨bs.push blk, a, l, c, w0⟩ rs ks := by
  obtain ⟨h1, h2, h3, -⟩ := except_push blk h
  refine ⟨h1, h2, fun i hi hi' hn => h3 i hi hi' fun hm => ?_, h.2.2.2⟩
  rcases List.mem_cons.mp hm with he | hm
  · exact hn (by rw [he]; exact hk)
  · exact hn hm

/-- A block ended. -/
theorem except_parts_kill {m : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {k : Nat}
    (h : UnchangedExcept m ⟨bs, a, l, c, w0⟩ rs (k :: ks)) :
    UnchangedExcept m ⟨bs.modify k kill, a, l, c, w0⟩ rs ks :=
  except_kill h

/-- `Unchanged` is the frame that names no region. -/
theorem several_unchanged {m m' : Mem} (h : UnchangedExcept m m' [] []) : Unchanged m m' := by
  obtain ⟨h1, h2, h3, -⟩ := h
  refine ⟨h1, fun i hi => ?_, fun i hi hi' => h3 i hi hi' List.not_mem_nil⟩
  obtain ⟨blk', hb, he, -, hj⟩ := h2 i hi
  have hd : blk'.data = m.blocks[i].data :=
    Array.ext_getElem? fun j => hj j fun r hr => absurd hr List.not_mem_nil
  rw [← hd] at he
  rw [hb]
  exact congrArg some he

/-- An access to a block, after a call that writes only in the regions
`rs`: it moves and ends no block of the memory it is given. -/
theorem accessOk_in {m m' : Mem} {rs : List (Ptr × Nat)} {b : Nat} {o : Int} {n al : Nat}
    {w : Bool} (hu : UnchangedIn m m' rs) (ha : AccessOk m b o n al w) :
    AccessOk m' b o n al w := by
  have hlt := accessOk_lt ha
  obtain ⟨-, h2, -⟩ := hu
  obtain ⟨blk', hb', he, hsz, -⟩ := h2 b hlt
  unfold AccessOk at ha ⊢
  rw [hb']
  rw [Array.getElem?_eq_getElem hlt] at ha
  obtain ⟨d, al', l, ro, k, p, dt⟩ := blk'
  simp only at he hsz ⊢
  rw [← he] at ha
  simp only at ha
  rw [hsz]
  exact ha

end

end Equiv

attribute [equiv_unfold] Achates.Mem.undefine Achates.Mem.fill Array.size_push

/-- The place of a block among those pushed: the last one, or below it. -/
macro "place_among" : tactic => `(tactic| first
  | rfl
  | (simp only [Array.size_push]; done)
  | omega_near
  | (simp only [Array.size_push]; wr_arith)
  -- Below the first block pushed: no push is left to count.
  | wr_arith)

/-- An access of a local or of a block of the caller's, through what was
pushed and written since. -/
macro "access_among" : tactic => `(tactic| (
  goal_is [Equiv.AccessOk]
  try wr_sizes
  repeat (first
    | (mem_form wr; refine (Equiv.accessOk_wr ..).mpr ?_)
    | (mem_form push; refine (Equiv.accessOk_parts_new _ (by place_among) _ _ _ _).mpr ?_)
    | (mem_form push; refine (Equiv.accessOk_parts_push _ (by place_among) _ _ _ _).mpr ?_))
  first
    | assumption
    | (simp only [Array.size_replicate]; decide)
    | (refine ⟨rfl, ?_, ?_, fun _ => rfl, ?_⟩ <;>
        first | decide | (simp only [Array.size_replicate]; omega) | omega)
    -- The last alternative of `first` runs with error recovery, which
    -- would log the `⟨..⟩` above on an access that is not known and admit
    -- the goal: this one only fails.
    | fail "access_among: the access is not known"))

macro_rules | `(tactic| wr_disch) => `(tactic| access_among)
macro_rules
  | `(tactic| wr_disch) => `(tactic| (simp only [Array.size_push]; first | done | wr_arith))

/-- The frame at the end, with the locals' blocks ended in any order. -/
macro "several_frame" : tactic => `(tactic| (
  first
    | (goal_is [Equiv.UnchangedIn]; refine Equiv.unchangedIn_of_except ?_)
    | (goal_is [Equiv.Unchanged]; refine Equiv.several_unchanged ?_)
  repeat (mem_form kill; refine Equiv.except_parts_kill ?_)
  try simp only [Equiv.mem_parts]
  repeat (first
    | (mem_form wr; refine Equiv.except_wr_new ?_ (by omega_near))
    | (mem_form wr; refine Equiv.except_wr_in ?_ (by covers_arith))
    | (mem_form push; refine Equiv.except_parts_push _ ?_ (by
        simp only [Array.size_push, List.mem_cons, true_or, or_true]))
    | refine Equiv.except_call ?_ (by assumption) (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨_, _, rfl, by omega⟩))
  refine Equiv.except_parts_refl ?_
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  omega))

macro_rules | `(tactic| struct_close) => `(tactic| several_frame)

namespace Equiv.Several
open Lean Elab Tactic Meta

/-- The room a contract asks for (`Writable`) in each local the goal's
next call is handed, wherever the local's block is among those pushed and
whatever was written since. -/
elab "room_among" : tactic => withMainContext do
  let g ← getMainGoal
  let some e := Equiv.Host.extCall? (← instantiateMVars (← g.getType))
    | throwError "room_among: no call at a known memory"
  let mem := e.getArg! 4
  let ptrs := (e.getArg! 3).getAppArgs.filter (·.isAppOfArity ``Achates.Ptr.obj 2)
  let asks ← Equiv.Locals.writableAsks
  let mut g := g
  let mut added := false
  for p in ptrs do
    for (n, al) in asks do
      let t := mkApp4 (mkConst ``Equiv.Host.Writable) mem p n al
      if (← Equiv.Host.hypOf? t).isSome then continue
      let mv ← mkFreshExprMVar t
      let ok ← try
          pure (← Tactic.run mv.mvarId! (evalTactic (← `(tactic|
            (refine ⟨_, _, rfl, ?_⟩; access_among))))).isEmpty
        catch _ => pure false
      unless ok do continue
      let (_, g') ← (← g.assert `hroom t (← instantiateMVars mv)).intro1P
      g := g'
      added := true
  unless added do throwError "room_among: nothing to add"
  replaceMainGoal [g]

end Equiv.Several

macro_rules | `(tactic| struct_step) => `(tactic| room_among)
