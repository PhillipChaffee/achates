import Equiv.OffsetsCalls

/-!
# The string literals of a large selection

`static_strings` (`Equiv/OffsetsCalls.lean`) runs `init` once for each pair
of a C object and a port's literal. A selection with hundreds of static
objects makes each run long, and most pairs do not match. `static_strings_once`
runs `init` once for each C object; the pairs compare the block it leaves.
The hypotheses it adds are the same.
-/

open Achates

/-- The block of a static object in the memory `init` leaves, which the
memory at hand extends. -/
theorem Equiv.static_block {init : Achates.M Unit} {b : Nat} {Q : Unit → Prop}
    {post : Option Block} {m : Mem} {p : Ptr} (_ : p = .obj b 0) (h : Eff b init Q none post) (hs : StaticsReady init m) :
    ∃ m0, m0.blocks[b]? = post ∧ Extends m0 m := by
  obtain ⟨m0, h0, hx⟩ := hs
  exact ⟨m0, Equiv.Eff.init h h0, hx⟩

open Lean Elab Tactic Meta in
/-- `static_strings`, with one run of `init` for each C object. -/
elab "static_strings_once" "[" xs:ident,* "]" : tactic => withMainContext do
  let mut ps : Array Ident := #[]
  let mut strs : Array Expr := #[]
  for x in xs.getElems do
    let n ← realizeGlobalConstNoOverload x
    let info ← getConstInfo n
    if info.type.isConstOf ``Achates.Ptr then ps := ps.push x
    else if let some v := info.value? then
      let acc : Array Expr := #[]
      let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
        if e.isAppOf ``Aeneas.Std.Array.to_slice && !e.hasLooseBVars then
          if acc.contains e then acc else acc.push e
        else match e with
          | .app f a => go a (go f acc)
          | .lam _ t b _ => go b (go t acc)
          | .forallE _ t b _ => go b (go t acc)
          | .letE _ t v b _ => go b (go v (go t acc))
          | .mdata _ b => go b acc
          | .proj _ _ b => go b acc
          | _ => acc
      for e in go v acc do
        unless strs.contains e do strs := strs.push e
  let h := mkIdent `h_statics
  let some hd := (← getLCtx).findFromUserName? `h_statics
    | throwError "static_strings_once: no `h_statics`"
  let hty ← whnfR (← instantiateMVars hd.type)
  unless hty.isAppOfArity ``Equiv.StaticsReady 2 do
    throwError "static_strings_once: `h_statics` is not `StaticsReady`"
  let m ← Term.exprToSyntax (hty.getArg! 1)
  let mut k := 0
  for p in ps do
    let hb := mkIdent `h_static_block
    let h0 := mkIdent `m_static_block
    evalTactic (← `(tactic|
      obtain ⟨$h0, $hb⟩ := Equiv.static_block (show $p = _ from rfl) (by clear * -; eff_run) $h))
    for c in strs do
      let hn := mkIdent (Name.mkSimple s!"h_static_{k}")
      let cs ← withMainContext <| Term.exprToSyntax c
      let saved ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $hn : Equiv.IsCStr $m $p $cs :=
            Equiv.Region.of_block (And.left $hb) (And.right $hb) (by clear * -; decide +kernel)))
        k := k + 1
      catch e =>
        if e.isRuntime then throw e
        saved.restore
    evalTactic (← `(tactic| clear $hb $h0))
