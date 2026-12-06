import Lean
/-!
A selection whose port holds the misc crate inside its own (the stream
port's `rmpv_stream.rmpv_misc`) has a copy of each of the misc port's
library functions: Aeneas's translation of the same Rust, under another
name. The library's lemmas name the misc port's own (`strndup_ok`,
`cstr_at_eq`, the `strlen_loop` that `cstr_cases` states facts of).
`miscCopy` puts the original in the place of a copy of a `clib` function.
The two are equal by unfolding, which the kernel checks where the proof
uses the step.
-/
namespace Equiv

open Lean Meta in
/-- A copy of a function of the misc port's `clib`
(`rmpv_stream.rmpv_misc.clib.strndup`), as that function
(`rmpv_misc.clib.strndup`). -/
dsimproc ↓ miscCopy (_) := fun e => do
  let .const n us := e.getAppFn | return .continue
  match n.toString.splitOn ".rmpv_misc.clib." with
  | [p, f] =>
    if p.isEmpty then return .continue
    let orig := ("rmpv_misc.clib." ++ f).toName
    unless (← getEnv).contains orig do return .continue
    return .visit (mkAppN (mkConst orig us) e.getAppArgs)
  | _ => return .continue

end Equiv
