import Equiv.Struct
import Equiv.Tables
/-!
# A failed `assert` on the C side

glibc's `__assert_fail`, which `assert` calls where its condition is
false, reads its three strings (the condition, the file and the
function) before it stops the program. The C model does the same
(`Libc.«__assert_fail»`): it reads each with `Libc.cstr`, which is
`unsupported` on a byte that is no defined byte, and only then throws
`assertFail`. That stop agrees with the port's failure (`Stop`), but
`unsupported` agrees with nothing, so a theorem whose C side reaches a
failed `assert` needs the three strings at the call.

The three are string literals: blocks that `Statics.init` fills with the
literal's bytes and a NUL and makes read-only. Following `init` to one
block (`eff_run`) is the costly part, so the generator writes one module
for a selection with one theorem for each literal its `assert`s pass,
`<Statics>.cstr_<block> : StaticStr <Statics>.init <block>`, proved once
when the module is built. It writes the theorems in parts of at most 8
(`Strings/Part<k>.lean`), since each proof keeps its run in memory until
its module is written. A theorem then takes each string's fact from that
module:

* `StaticAt m b`: block `b` of `m` is live and read-only, and holds a C
  string from its start. It holds where `init` began the memory
  (`StaticStr.at`), and through what the struct tier's C side does to a
  memory: a write to another block (`StaticAt.wr`; a defined write
  reaches no read-only block, `StaticAt.ne_of_access`), a block pushed,
  a block ended that is not `b`, and a call of the world (`Unchanged`).
* `run_assert_fail`: with the three strings' `StaticAt`, the C side's
  `__assert_fail` stops with `assertFail`, whatever the strings say.
* `assert_step`, a step of the struct tier: at a call of `__assert_fail`
  on the C side, the C side becomes that stop, which agrees with exactly
  the port's failures (`agree_assert_fail`, `agree_assert_ok`).
-/
open Achates
namespace Equiv

/-- The bytes `l` start with a C string: defined bytes up to a NUL. -/
def cstrData : List MByte → Bool
  | .byte x :: rest => x == 0 || cstrData rest
  | _ => false

/-- Block `b` of `m` is live and read-only, and holds a C string from its
start. -/
def StaticAt (m : Mem) (b : Nat) : Prop :=
  ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = true ∧
    cstrData blk.data.toList = true

/-- The block `b` that `init` makes, run from the empty memory, is live and
read-only, and holds a C string from its start: a string literal. -/
def StaticStr (init : M Unit) (b : Nat) : Prop :=
  ∀ m0, init.run {} = .ok ((), m0) → StaticAt m0 b

/-- A string literal's fact from what `init` leaves in its block, as
`eff_run` follows it: the generated module proves each one so. -/
theorem StaticStr.intro {init : M Unit} {b : Nat} {Q : Unit → Prop} {blk : Block}
    (h : Eff b init Q none (some blk)) (hl : blk.live = true) (hr : blk.readonly = true)
    (hd : cstrData blk.data.toList = true) : StaticStr init b :=
  fun _ h0 => ⟨blk, Eff.init h h0, hl, hr, hd⟩

theorem StaticAt.lt {m : Mem} {b : Nat} (h : StaticAt m b) : b < m.blocks.size := by
  obtain ⟨_, hb, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-- In a memory that starts with what `init` leaves. -/
theorem StaticStr.at {init : M Unit} {b : Nat} {m : Mem} (h : StaticStr init b)
    (hs : StaticsReady init m) : StaticAt m b := by
  obtain ⟨m0, h0, hx⟩ := hs
  obtain ⟨blk, hb, hl, hr, hd⟩ := h m0 h0
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨blk, ?_, hl, hr, hd⟩
  rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]

/-- A defined write reaches no read-only block. -/
theorem StaticAt.ne_of_access {m : Mem} {b k : Nat} {o : Int} {n al : Nat} (h : StaticAt m b)
    (ha : AccessOk m k o n al true) : k ≠ b := by
  rintro rfl
  obtain ⟨blk, hb, -, hr, -⟩ := h
  unfold AccessOk at ha
  rw [hb] at ha
  exact absurd (ha.2.2.2.1 rfl) (by simp [hr])

theorem StaticAt.wr {m : Mem} {b k : Nat} {o : Int} {bs : Array MByte} (h : StaticAt m b)
    (hk : k ≠ b) : StaticAt (Equiv.wr m k o bs) b := by
  obtain ⟨blk, hb, hl, hr, hd⟩ := h
  refine ⟨blk, ?_, hl, hr, hd⟩
  rw [wr_getElem?, if_neg (fun h => hk h.2), hb]

theorem StaticAt.push {m : Mem} {b : Nat} (h : StaticAt m b) (blk : Block) :
    StaticAt { m with blocks := m.blocks.push blk } b := by
  obtain ⟨x, hb, hl, hr, hd⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨x, by rw [push_get_lt m blk hlt, hb], hl, hr, hd⟩

theorem StaticAt.kill {m : Mem} {b k : Nat} (h : StaticAt m b) (hk : k ≠ b) :
    StaticAt { m with blocks := m.blocks.modify k Equiv.kill } b := by
  obtain ⟨x, hb, hl, hr, hd⟩ := h
  exact ⟨x, by rw [kill_get_ne m hk, hb], hl, hr, hd⟩

/-- Through a call of the world, which keeps every block it was given. -/
theorem StaticAt.unchanged {m m' : Mem} {b : Nat} (h : StaticAt m b) (hu : Unchanged m m') :
    StaticAt m' b := by
  obtain ⟨x, hb, hl, hr, hd⟩ := h
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  refine ⟨x, ?_, hl, hr, hd⟩
  rw [hu.2.1 b hlt, ← hb, Array.getElem?_eq_getElem hlt]

/-! ## The C side's run -/

theorem cstr_go_static {m : Mem} {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) :
    ∀ (l : List MByte) (k i : Nat) (acc : List UInt8), blk.data.toList.drop i = l →
      cstrData l = true → l.length < k →
      ∃ r, (Libc.cstr.go (.obj b 0) k i acc).run m = .ok (r, m) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ h; simp [cstrData] at h
  | cons x rest ih =>
    intro k i acc hd hc hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hsz : i < blk.data.size := by
      have := congrArg List.length hd
      simp only [List.length_drop, Array.length_toList, List.length_cons] at this
      omega
    have hx : blk.data[i]? = some x := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    cases x with
    | byte v =>
      rw [Libc.cstr.go]
      simp only [StateT.run_bind]
      rw [run_add (off := 0) (es := 1) (i := (i : Int)) hb hl (by omega) (by omega)]
      simp only [Equiv.except_bind_ok]
      have ht : ((0 : Int) + (i : Int) * ((1 : Nat) : Int)).toNat = i := by omega
      rw [run_loadByte (off := (0 : Int) + (i : Int) * ((1 : Nat) : Int)) hb hl (by omega)
        (by omega) (by rw [ht]; exact hx)]
      simp only [Equiv.except_bind_ok]
      by_cases hv : v = 0
      · rw [if_pos hv]
        exact ⟨_, rfl⟩
      · rw [if_neg hv]
        have hc' : cstrData rest = true := by
          simp only [cstrData, Bool.or_eq_true, beq_iff_eq] at hc
          exact hc.resolve_left hv
        refine ih k (i + 1) (v :: acc) ?_ hc' (by simp at hk; omega)
        have := congrArg List.tail hd
        simpa [List.tail_drop] using this
    | _ => simp [cstrData] at hc

theorem run_cstr_static {m : Mem} {b : Nat} (h : StaticAt m b) :
    ∃ r, (Libc.cstr (.obj b 0)).run m = .ok (r, m) := by
  obtain ⟨blk, hb, hl, -, hd⟩ := h
  unfold Libc.cstr
  simp only [StateT.run_bind]
  rw [run_live (off := 0) hb hl]
  simp only [Equiv.except_bind_ok]
  exact cstr_go_static hb hl blk.data.toList _ 0 [] (by simp) hd (by simp)

theorem run_showCStr_static {m : Mem} {b : Nat} (h : StaticAt m b) :
    ∃ r, (Libc.showCStr (.obj b 0)).run m = .ok (r, m) := by
  obtain ⟨r, hr⟩ := run_cstr_static h
  unfold Libc.showCStr
  simp only [StateT.run_bind, hr, Equiv.except_bind_ok]
  exact ⟨_, rfl⟩

/-- `__assert_fail` of three string literals stops with `assertFail`. -/
theorem run_assert_fail {m : Mem} {e f fn : Ptr} {b1 b2 b3 : Nat} (line : U32)
    (he : e = .obj b1 0) (hf : f = .obj b2 0) (hfn : fn = .obj b3 0)
    (h1 : StaticAt m b1) (h2 : StaticAt m b2) (h3 : StaticAt m b3) :
    ∃ x y z, (Libc.«__assert_fail» e f line fn).run m = .error (.assertFail x y line.toNat z) := by
  subst he hf hfn
  obtain ⟨x, hx⟩ := run_showCStr_static h1
  obtain ⟨y, hy⟩ := run_showCStr_static h2
  obtain ⟨z, hz⟩ := run_showCStr_static h3
  refine ⟨x, y, z, ?_⟩
  unfold Libc.«__assert_fail»
  simp only [StateT.run_bind, hx, hy, hz, Equiv.except_bind_ok]
  rfl

/-- A stop at a failed `assert` agrees with every failure of the port. -/
@[equiv_unfold] theorem agree_assert_fail {α β : Type} (R : α → Mem → β → Prop) (x y : String)
    (l : Nat) (z : String) (f : Aeneas.Std.Error) :
    Agree R (.error (.assertFail x y l z)) (.fail f) ↔ True := by
  simp only [Agree, iff_true]
  exact .inr (.inr ⟨_, rfl, trivial, f, rfl⟩)

/-- ... and with no result of the port. -/
@[equiv_unfold] theorem agree_assert_ok {α β : Type} (R : α → Mem → β → Prop) (x y : String)
    (l : Nat) (z : String) (v : β) :
    Agree R (.error (.assertFail x y l z)) (.ok v) ↔ False := by
  simp [Agree, Undefined]

end Equiv

namespace Equiv.Assert
open Lean Elab Tactic Meta

/-- The block `b` of a pointer `.obj b 0`, a constant of the statics
unfolded where it is one. -/
def blockOf? (p : Expr) : MetaM (Option Nat) := do
  let p ← whnfD (← instantiateMVars p)
  unless p.isAppOfArity ``Achates.Ptr.obj 2 do return none
  let o ← whnfD (p.getArg! 1)
  unless o.isAppOfArity ``Int.ofNat 1 && (← (evalNat (o.getArg! 0)).run) == some 0 do return none
  (evalNat (p.getArg! 0)).run

/-- The memory `Mem.blocks m` projects, as an application or a projection. -/
def blocksOf? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Achates.Mem.blocks 1 then some e.appArg!
  else match e with
    | .proj ``Achates.Mem 0 m => some m
    | _ => none

/-- `k ≠ b` for the block `k` a step wrote or ended: two numbers, a
defined access of `k` (`StaticAt.ne_of_access`, from a hypothesis at one
of the memories `facts` names), or arithmetic on the sizes of those
memories, each of which has `b` below its size (`StaticAt.lt`). -/
def neProof (k b : Expr) (facts : List (Expr × Expr)) : TacticM Expr := do
  let ty ← mkAppM ``Ne #[k, b]
  -- two numbers
  if let some kv ← (evalNat k).run then
    if let some bv ← (evalNat b).run then
      if kv != bv then
        let mv ← mkFreshExprMVar ty
        let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| decide)))
        if gs.isEmpty then return ← instantiateMVars mv
  -- a defined write of `k` at one of the memories
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Equiv.AccessOk 6 && (t.getArg! 5).isConstOf ``Bool.true do continue
    unless ← withReducible (isDefEq (t.getArg! 1) k) do continue
    for (mem, h) in facts do
      if ← withReducible (isDefEq (t.getArg! 0) mem) then
        return ← mkAppM ``StaticAt.ne_of_access #[h, d.toExpr]
  -- arithmetic: `b` is below the size of each memory on the way
  let lts ← facts.mapM fun (_, h) => mkAppM ``StaticAt.lt #[h]
  let mut goalTy := ty
  for l in lts.reverse do
    goalTy ← mkArrow (← inferType l) goalTy
  let mv ← mkFreshExprMVar goalTy
  let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| (intros; omega))))
  unless gs.isEmpty do throwError "assert_step: no proof that block {k} is not {b}"
  return mkAppN (← instantiateMVars mv) lts.toArray

/-- A proof of `StaticAt mem b`: from the module's fact `lem` at the memory
`base` that the statics hypothesis `hs` names, carried up through `mem`'s
writes, blocks pushed and ended, and calls of the world. Also the facts at
each memory on the way, for `neProof`. -/
partial def staticAt (hs lem base b mem : Expr) : TacticM (Expr × List (Expr × Expr)) := do
  let mem := (← instantiateMVars mem).consumeMData
  if ← withReducible (isDefEq mem base) then
    let h ← mkAppM ``StaticStr.at #[lem, hs]
    return (h, [(mem, h)])
  if mem.isAppOfArity ``Equiv.wr 4 then
    let (h, facts) ← staticAt hs lem base b (mem.getArg! 0)
    let hk ← neProof (mem.getArg! 1) b facts
    let h' ← mkAppOptM ``StaticAt.wr #[none, none, none, mem.getArg! 2, mem.getArg! 3, h, hk]
    return (h', (mem, h') :: facts)
  if mem.isAppOfArity ``Achates.Mem.mk 4 then
    let bl := (mem.getArg! 0).consumeMData
    if bl.isAppOfArity ``Array.push 3 then
      if let some m' := blocksOf? (bl.getArg! 1) then
        let (h, facts) ← staticAt hs lem base b m'
        let h' ← mkAppM ``StaticAt.push #[h, bl.getArg! 2]
        return (h', (mem, h') :: facts)
    if bl.isAppOfArity ``Array.modify 4 && (bl.getArg! 3).isConstOf ``Equiv.kill then
      if let some m' := blocksOf? (bl.getArg! 1) then
        let (h, facts) ← staticAt hs lem base b m'
        let hk ← neProof (bl.getArg! 2) b facts
        let h' ← mkAppM ``StaticAt.kill #[h, hk]
        return (h', (mem, h') :: facts)
  -- a call of the world: a hypothesis `Unchanged m' mem`
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Equiv.Unchanged 2 do continue
    unless ← withReducible (isDefEq (t.getArg! 1) mem) do continue
    let (h, facts) ← staticAt hs lem base b (t.getArg! 0)
    let h' ← mkAppM ``StaticAt.unchanged #[h, d.toExpr]
    return (h', (mem, h') :: facts)
  throwError "assert_step: no way from the memory of the statics to {mem}"

/-- The statics hypothesis `StaticsReady init m`: the proof, `init`, `m`. -/
def staticsHyp : TacticM (Expr × Expr × Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``Equiv.StaticsReady 2 then
      return (d.toExpr, t.getArg! 0, t.getArg! 1)
  throwError "assert_step: no hypothesis `StaticsReady`"

/-- The generated fact of block `b`: `<Statics>.cstr_<b>`, where `init` is
`<Statics>.init`. -/
def cstrLemma (init : Expr) (b : Nat) : MetaM Expr := do
  let .const n _ := init.consumeMData | throwError "assert_step: `init` is no constant"
  let nm := n.getPrefix ++ Name.mkSimple s!"cstr_{b}"
  unless (← getEnv).contains nm do
    throwError "assert_step: no fact {nm}; is the selection's module of strings imported?"
  mkConstWithFreshMVarLevels nm

end Equiv.Assert

open Lean Elab Tactic Meta in
/-- A step of the struct tier: a call of `__assert_fail` on the C side, at
a memory the statics hypothesis reaches, is the stop `assertFail`
(`run_assert_fail`), whatever the three literals say. The port's side is
left as it is: the tier's `simp` closes its failures
(`agree_assert_fail`) and leaves `False` of its results
(`agree_assert_ok`). -/
elab "assert_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some e := t.find? fun e =>
      e.isAppOfArity ``StateT.run 5 && !e.hasLooseBVars &&
        (e.getArg! 3).isAppOfArity ``Achates.Libc.«__assert_fail» 4
    | throwError "assert_step: no call of `__assert_fail`"
  let act := e.getArg! 3
  let mem := e.getArg! 4
  let (hs, init, base) ← Equiv.Assert.staticsHyp
  let mut hyps : Array Expr := #[]
  let mut bs : Array Nat := #[]
  for i in [0, 1, 3] do
    let some b ← Equiv.Assert.blockOf? (act.getArg! i)
      | throwError "assert_step: argument {i} is no string literal"
    let lem ← Equiv.Assert.cstrLemma init b
    let (h, _) ← Equiv.Assert.staticAt hs lem base (mkNatLit b) mem
    hyps := hyps.push h
    bs := bs.push b
  -- The pointers' equations by `rfl`: each is a constant of the statics,
  -- or the literal pointer it unfolds to.
  let mut eqs : Array Expr := #[]
  for (i, b) in [(0, bs[0]!), (1, bs[1]!), (3, bs[2]!)] do
    let p := act.getArg! i
    let ty ← mkEq p (mkApp2 (mkConst ``Achates.Ptr.obj) (mkNatLit b) (← mkAppM ``Int.ofNat #[mkNatLit 0]))
    let mv ← mkFreshExprMVar ty
    let gs ← Tactic.run mv.mvarId! (evalTactic (← `(tactic| rfl)))
    unless gs.isEmpty do throwError "assert_step: argument {i} is not the literal's pointer"
    eqs := eqs.push (← instantiateMVars mv)
  let pf ← mkAppOptM ``Equiv.run_assert_fail
    #[mem, act.getArg! 0, act.getArg! 1, act.getArg! 3, mkNatLit bs[0]!, mkNatLit bs[1]!,
      mkNatLit bs[2]!, act.getArg! 2, eqs[0]!, eqs[1]!, eqs[2]!, hyps[0]!, hyps[1]!, hyps[2]!]
  let pfStx ← Term.exprToSyntax pf
  evalTactic (← `(tactic| (
    obtain ⟨_, _, _, h_af⟩ := $pfStx
    rw [h_af]
    clear h_af
    try simp only [Equiv.except_bind_error, Equiv.agree_assert_fail, Equiv.agree_assert_ok])))

/-- The struct tier takes the step before it splits: a split of the code
after the call would be made, and closed, once in each branch. -/
macro_rules | `(tactic| struct_case) => `(tactic| assert_step)

/-! ## Examples: the step on small goals -/

namespace Equiv.AssertExample
open Achates

/-- A memory of two string literals, `"ab"` and `"c"`. -/
def init : M Unit := do
  Mem.allocString 0 [97, 98] 3
  Mem.allocString 1 [99] 2

theorem cstr_0 : Equiv.StaticStr init 0 := by
  refine Equiv.StaticStr.intro (by eff_run) ?_ ?_ ?_ <;> decide +kernel

theorem cstr_1 : Equiv.StaticStr init 1 := by
  refine Equiv.StaticStr.intro (by eff_run) ?_ ?_ ?_ <;> decide +kernel

def str_0 : Ptr := .obj 0 0
def str_1 : Ptr := .obj 1 0

/-- At the memory the statics hypothesis names. -/
example (R : Unit → Mem → Unit → Prop) (m : Mem) (h_statics : Equiv.StaticsReady init m)
    (f : Aeneas.Std.Error) :
    Equiv.Agree R ((Libc.«__assert_fail» str_0 str_1 7 str_0).run m) (.fail f) := by
  assert_step

/-- After a block pushed, a write to it, and a call of the world. -/
example (R : Unit → Mem → Unit → Prop) (m m1 : Mem) (h_statics : Equiv.StaticsReady init m)
    (hu : Equiv.Unchanged m m1) (blk : Block) (bs : Array MByte) (K : Unit × Mem → Except Err (Unit × Mem))
    (f : Aeneas.Std.Error) :
    Equiv.Agree R
      ((Libc.«__assert_fail» (.obj 1 0) (.obj 0 0) 7 (.obj 1 0)).run
        (Equiv.wr { m1 with blocks := m1.blocks.push blk } m1.blocks.size 0 bs) >>= K) (.fail f) := by
  assert_step

/-- A write to a block the C side accessed for writing, and the port's
result, which the stop does not agree with. -/
example (R : Unit → Mem → Unit → Prop) (m : Mem) (h_statics : Equiv.StaticsReady init m)
    (k : Nat) (o : Int) (hk : Equiv.AccessOk m k o 4 4 true) (bs : Array MByte) :
    ¬ Equiv.Agree R ((Libc.«__assert_fail» str_0 str_1 7 str_0).run (Equiv.wr m k o bs))
      (.ok ()) := by
  assert_step
  exact id

/-- The step fails at once where the C side calls no `__assert_fail`. -/
example (m : Mem) (h_statics : Equiv.StaticsReady init m) :
    Equiv.Agree (fun _ _ _ => True) ((pure () : M Unit).run m) (.ok ()) := by
  fail_if_success assert_step
  exact .inl ⟨(), m, rfl, (), rfl, trivial⟩

end Equiv.AssertExample
