import Lean

/-!
A callee's theorem inside its caller's file.

A proof of a whole function imports modules of its own, and some of those
add rules to the tactics the tiers' scripts are made of (`macro_rules`). The
theorem of a callee stands in the same file, and its script was made for the
tactics without those rules: an added rule is tried first, and one that fits
where the script did not expect it ends the script.

`own_rules [M, ..] => script` runs `script` without the macro rules of the
modules that this file has only through the imports `M, ..`: with the rules
the script had where it was made. It proves nothing itself; it only takes
alternatives away.
-/

namespace Equiv.OwnRules

open Lean

/-- The modules the module numbered `i` imports, itself too, added to `seen`. -/
partial def reach (env : Environment) (seen : Std.HashSet Nat) (i : Nat) : Std.HashSet Nat :=
  if seen.contains i then seen
  else
    (env.header.moduleData[i]?.elim #[] (·.imports)).foldl (init := seen.insert i) fun s im =>
      (env.getModuleIdx? im.module).elim s fun j => reach env s j.toNat

/-- The macro rules of the modules that the file has only through `through`. -/
def added (env : Environment) (through : Array Name) : Array Name := Id.run do
  let all := (env.header.imports.map (·.module)).filterMap (env.getModuleIdx? ·)
  let own := (env.header.imports.map (·.module)).filter (!through.contains ·)
    |>.filterMap (env.getModuleIdx? ·)
  let kept := own.foldl (init := {}) fun s i => reach env s i.toNat
  let every := all.foldl (init := {}) fun s i => reach env s i.toNat
  let mut out := #[]
  for i in every do
    unless kept.contains i do
      for n in (env.header.moduleData[i]?.elim #[] (·.constNames)) do
        if (Elab.macroAttribute.ext.getState env).declNames.contains n then out := out.push n
  return out

open Elab Tactic in
@[inherit_doc Equiv.OwnRules.added]
elab "own_rules " "[" ms:ident,* "]" " => " tac:tacticSeq : tactic => do
  let before := Elab.macroAttribute.ext.getState (← getEnv)
  for n in added (← getEnv) (ms.getElems.map (·.getId)) do
    Attribute.erase n `macro
  try
    evalTactic tac
  finally
    modifyEnv (Elab.macroAttribute.ext.modifyState · fun _ => before)

end Equiv.OwnRules
