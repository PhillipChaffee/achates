import Equiv.Snapshot
import Equiv.OffsetsCalls

/-!
# The string literals of a function with many messages

`static_strings_once` (`Equiv/StaticOnce.lean`) follows `Statics.init` once
for each C object. In a selection with hundreds of static objects each walk is
long, and a function with a dozen messages passes the memory a search may use.
`static_texts` follows `init` once (`snapshot`) and reads every object's block
from that. The hypotheses it adds are the same: `h_static_k : IsCStr m p s` for
each C object `p` and each literal `s` with its bytes.
-/

open Achates

open Lean Elab Tactic Meta in
/-- `static_texts [p1, .., f1, ..]`: what `static_strings_once` proves, by one
walk of the initialiser. Literals are named slices, or those a port's function
holds. -/
elab "static_texts" "[" xs:ident,* "]" : tactic => withMainContext do
  let mut ps : Array (Ident × Nat) := #[]
  let mut strs : Array Expr := #[]
  for x in xs.getElems do
    let n ← realizeGlobalConstNoOverload x
    let info ← getConstInfo n
    let some v := info.value? | continue
    if info.type.isConstOf ``Achates.Ptr then
      let v ← whnfD v
      unless v.isAppOfArity ``Achates.Ptr.obj 2 do throwError "static_texts: `{n}` is no object"
      let b ← whnfD (v.getArg! 0)
      let some b := b.nat? <|> b.rawNatLit? <|> (v.getArg! 0).nat?
        | throwError "static_texts: no number for the block of `{n}`"
      ps := ps.push (x, b)
    else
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
      for e in go v #[] do
        unless strs.contains e do strs := strs.push e
  let h := mkIdent `h_statics
  let some hd := (← getLCtx).findFromUserName? `h_statics
    | throwError "static_texts: no `h_statics`"
  let hty ← whnfR (← instantiateMVars hd.type)
  unless hty.isAppOfArity ``Equiv.StaticsReady 2 do
    throwError "static_texts: `h_statics` is not `StaticsReady`"
  let m ← Term.exprToSyntax (hty.getArg! 1)
  let m0 := mkIdent `m_static0
  let h0 := mkIdent `h_static0
  let hx := mkIdent `h_staticx
  let hw := mkIdent `h_static_walk
  evalTactic (← `(tactic| obtain ⟨$m0, $h0, $hx⟩ := id $h))
  evalTactic (← `(tactic| snapshot $h0 as $hw))
  let mut k := 0
  for (p, b) in ps do
    let bn := Syntax.mkNumLit (toString b)
    for c in strs do
      let hn := mkIdent (Name.mkSimple s!"h_static_{k}")
      let cs ← withMainContext <| Term.exprToSyntax c
      let saved ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $hn : Equiv.IsCStr $m $p $cs :=
            Equiv.Region.of_block (Equiv.Walk.init $hw $h0 $bn (by block_of)) $hx
              (by clear * -; decide +kernel)))
        k := k + 1
      catch e =>
        if e.isRuntime then throw e
        saved.restore
  evalTactic (← `(tactic| clear $hw $hx $h0 $m0))
