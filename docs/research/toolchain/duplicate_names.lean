import Lean

/-!
# Names that two library modules declare

Lean refuses an import of two modules that declare one name, unless both
are theorems with one statement. No proof imports the whole library, so
such a clash shows only where `Equiv/Proved.lean` or
`StreamEquiv/Proved.lean` is built, after the full search. This file finds
them all at once, in a second, from what is built.

Run in `equiv/`, once the library's modules are built:
`lake env lean ../docs/research/toolchain/duplicate_names.lean`.
It reads every module of `Equiv` and `StreamEquiv` that has a source beside
this checkout, but not the proofs, and prints a line for each clash.
-/

open Lean

run_cmd do
  let mut seen : Std.HashMap Name (String × ConstantInfo) := {}
  let mut modules := 0
  for (dir, src) in [("Equiv", "Equiv"), ("StreamEquiv", "stream/StreamEquiv")] do
    for f in ← System.FilePath.readDir (System.FilePath.mk ".lake/build/lib/lean" / dir) do
      let some stem := f.path.fileStem | continue
      unless f.path.extension == some "olean" && stem != "Proved" do continue
      unless ← (System.FilePath.mk src / s!"{stem}.lean").pathExists do continue
      let (data, _) ← readModuleData f.path
      modules := modules + 1
      for name in data.constNames, info in data.constants do
        match seen[name]? with
        | none => seen := seen.insert name (s!"{dir}.{stem}", info)
        | some (other, first) =>
          unless first.isTheorem && info.isTheorem && first.type == info.type do
            unless name.isInternal do
              IO.println s!"{name}: {other} and {dir}.{stem}"
  IO.println s!"{modules} modules, {seen.size} names"
