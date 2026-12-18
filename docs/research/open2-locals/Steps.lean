/-
Four steps tried on `stream_env_open2` in the lists round (`equiv-lists`).
They are not part of the library, and no theorem imports them. With them
the struct tier gets past the place where the args round's try stopped,
but the proof does not fit the tier's budget (`docs/equiv-report.md`,
"The lists round", `stream_env_open2`).

* `run_undefine_fresh`: a local that a callee declares without a value
  (`bstr0`'s compound literal) is a new block of undefined bytes, in a
  memory written as a structure (`⟨bs.push .., va, vl, vc⟩`), which is how
  the tier writes a memory after an earlier push. `run_undefine_new`
  takes only the form `{ m with .. }`.
* `strlen_step`: `strlen` of a C string that a hypothesis gives
  (`Region` or `IsCStr`), in a memory that kept every block of the memory
  of that hypothesis (`run_strlen_rg`). `kept_blocks` proves that the
  blocks were kept, through pushes, writes, ends and changed parents of
  later blocks. For a string literal, `static_strings` gives the
  `IsCStr`, which the struct tier's script does not run.
* `local_sizes`: the number of a block that a callee pushes is the count
  of blocks before it, and the tier writes that count as a different term
  at each push. As numbers (`wr_size`, `Array.size_push`,
  `Array.size_modify`, `reparent_size`), `omega` proves two such blocks
  equal or apart.
* `bytes_size`: a copy of a struct reads as many bytes as it asks for,
  from the access the C side made there, in the memory before the writes
  since (`size_bytesAt_of`, `accessOk_wr`).

To try them: in `equiv/`, put the imports of the theorem's module (as in
`equiv/stream/open/Open.lean`, with `Equiv.Locals`, `Equiv.CStrBack` and
`Equiv.Open2`), then this file's declarations, then the statement, with
`static_strings [Stream.Statics.str_311, Stream.Statics.str_312,
rmpv_stream.stream_env.open2]` before `equiv_struct [..]`, and run
`lake env lean FILE`.

What the lists round saw (Lean 4.36.0, one process):
* without these steps, the try stops at `Mem.undefine` of `bstr0`'s
  compound literal inside the inlined `bstr_eatstart0`;
* with the first three, it stops within the budget at the load of the
  prefix's length in the inlined `bstr_startswith` (164 s, 2.6 GB), where
  the copy's size is not proved;
* with all four, it runs out of the tier's 4,000,000 heartbeats at 204 s
  (2.94 GB); with 20,000,000 it passes the watchdog's 3 GB at 200 s.
  The goal printed there is about 13,800 lines: the relation of the
  stream's members and memory terms that repeat each earlier memory in
  their fields.
-/
import Equiv.Struct
import Equiv.Locals
import Equiv.CStrBack
import Equiv.Open2
import Equiv.RingSteps

namespace Equiv
open Achates

/-- A fresh local left undefined, pushed on any memory. -/
@[equiv_unfold] theorem run_undefine_fresh (bs : Array Block) (va : Array VaArgs)
    (vl : Array VaState) (vc : Nat) (n al : Nat) :
    (Mem.undefine (.obj bs.size 0) n).run
        ⟨bs.push { data := .replicate n .undef, align := al, kind := .stack }, va, vl, vc⟩ =
      .ok ((), ⟨bs.push { data := .replicate n .undef, align := al, kind := .stack }, va, vl, vc⟩) :=
  run_undefine_new ⟨bs, va, vl, vc⟩ n al

end Equiv

namespace Equiv.OpenLocals
open Lean Elab Tactic Meta

/-- The blocks of `m` are in `M` as they were: for a memory built from
`m` by pushes, writes to later blocks, ends of later blocks and changed
parents of later blocks, by cases on each. -/
macro "kept_blocks" : tactic => `(tactic| (
  intro i hi
  simp only [Equiv.wr_getElem?, Array.getElem?_push, Array.size_push, Array.getElem?_modify,
    Array.size_modify, Equiv.wr_size, Equiv.reparent_getElem?, Equiv.reparent_size]
  split_ifs <;> first | rfl | omega))

/-- `strlen` of a C string the memory before held, in a memory that keeps
its blocks (`run_strlen_rg`). -/
elab "strlen_step" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (args, mem) := Equiv.RingSteps.callAt? t ``Achates.Libc.strlen 1
    | throwError "strlen_step: no call of strlen"
  let some p := args[0]? | throwError "strlen_step: no argument"
  let mut hyp? : Option (Expr × Expr) := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let xs := ty.getAppArgs
    if (ty.isAppOf ``Equiv.Region || ty.isAppOf ``Equiv.IsCStr) && xs.size == 3 then
      if ← isDefEq xs[1]! p then
        hyp? := some (d.toExpr, xs[0]!)
  let some (h, m0) := hyp? | throwError "strlen_step: no region at {p}"
  let i := mkIdent `i
  let kty ← Term.elabTerm (← `(∀ $i:ident, $i < (Achates.Mem.blocks $(← Term.exprToSyntax m0)).size →
      (Achates.Mem.blocks $(← Term.exprToSyntax mem))[$i]? =
        (Achates.Mem.blocks $(← Term.exprToSyntax m0))[$i]?)) none
  let kmv ← mkFreshExprMVar kty
  let goals ← getGoals
  let left ← Open2Steps.runOn kmv.mvarId! (← `(tactic| kept_blocks))
  setGoals goals
  unless left.isEmpty do throwError "strlen_step: the blocks are not kept"
  let hk ← Term.exprToSyntax (← instantiateMVars kmv)
  let hs ← Term.exprToSyntax h
  evalTactic (← `(tactic| rw [Equiv.Loop.run_strlen_rg $hs $hk]))

end Equiv.OpenLocals

macro_rules | `(tactic| struct_case) => `(tactic| strlen_step)

/-- Block counts of a memory built by pushes, writes and ends, as numbers:
`omega` on what is left. -/
macro "local_sizes" : tactic => `(tactic| (simp only [Equiv.wr_size, Array.size_push,
  Array.size_modify, Equiv.reparent_size]; omega))
macro_rules | `(tactic| wr_disch) => `(tactic| local_sizes)

/-- The bytes a copy read are as many as it asked for: from the access the
C side made there, in the memory before the writes since. -/
macro "bytes_size" : tactic =>
  `(tactic| (apply Equiv.size_bytesAt_of; simp only [Equiv.accessOk_wr]; assumption))
macro_rules | `(tactic| wr_disch) => `(tactic| bytes_size)
