import Equiv.Tactic
import Equiv.Lemmas
import Equiv.OffsetsTactic
import Misc
import MiscRec

/-! The statement as `achates equiv` generates it, proved by the tier-2 script. -/

set_option maxRecDepth 8192
set_option maxErrors 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

namespace Equiv.Gen

equiv_budget 40000000 in
/-- `Misc.Misc.Bstr_c.bstr_splice` and `rmpv_misc.bstr.bstr_splice`. Shape: bstr and scalar arguments, bstr view result. -/
theorem bstr_splice (m : Achates.Mem) (str : Achates.Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : Equiv.IsBstr m str s_str) (start : Achates.I32) (v_end : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_splice fuel str start v_end) m
      (rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)) := by
  tier2_intro [Misc.Misc.Bstr_c.bstr_splice, rmpv_misc.bstr.bstr_splice]
  repeat' ((run_tac (do
      let g ← Lean.Elab.Tactic.getMainGoal
      let t := toString (← g.getTag)
      let n ← IO.monoMsNow
      let h ← (IO.FS.Handle.mk "/tmp/claude-0/-home-user/00acc159-06ff-5304-b020-3c2e71b0bdcd/scratchpad/offsets/glog.txt" IO.FS.Mode.append : IO _)
      (h.putStrLn s!"S {t} {n}" : IO _)
      (h.flush : IO _)
      pure ())); first | sym_step_ub | sym_step_memcmp | sym_step_eq | sym_step_off | sym_step_prune | sym_step_mem | sym_step_slice)
  all_goals ((run_tac (do
      let g ← Lean.Elab.Tactic.getMainGoal
      let t := toString (← g.getTag)
      let n ← IO.monoMsNow
      let h ← (IO.FS.Handle.mk "/tmp/claude-0/-home-user/00acc159-06ff-5304-b020-3c2e71b0bdcd/scratchpad/offsets/glog.txt" IO.FS.Mode.append : IO _)
      (h.putStrLn s!"LV {t} {n}" : IO _)
      (h.flush : IO _)
      let f ← Lean.Meta.ppGoal g
      (IO.FS.writeFile "/tmp/claude-0/-home-user/00acc159-06ff-5304-b020-3c2e71b0bdcd/scratchpad/offsets/lastleaf.txt" (toString f) : IO _))); try (first | leaf_same | leaf_view))
  all_goals try simp only [Equiv.drop_val]
  all_goals try off_canon
  all_goals (run_tac (do
      let g ← Lean.Elab.Tactic.getMainGoal
      let t := toString (← g.getTag)
      let n ← IO.monoMsNow
      let h ← (IO.FS.Handle.mk "/tmp/claude-0/-home-user/00acc159-06ff-5304-b020-3c2e71b0bdcd/scratchpad/offsets/glog.txt" IO.FS.Mode.append : IO _)
      (h.putStrLn s!"LC {t} {n}" : IO _)
      (h.flush : IO _)))
  leaf_close
  all_goals ((run_tac (do
      let g ← Lean.Elab.Tactic.getMainGoal
      let t := toString (← g.getTag)
      let n ← IO.monoMsNow
      let h ← (IO.FS.Handle.mk "/tmp/claude-0/-home-user/00acc159-06ff-5304-b020-3c2e71b0bdcd/scratchpad/offsets/glog.txt" IO.FS.Mode.append : IO _)
      (h.putStrLn s!"OA {t} {n}" : IO _)
      (h.flush : IO _))); off_arith)
#print axioms Equiv.Gen.bstr_splice

end Equiv.Gen
