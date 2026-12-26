import Equiv.Alloc
import Equiv.TreeMap

/-!
# The steps of the script of a map's adder

What the template of a function that adds a key and an element to a
node's map (`src/equiv/tree_map_add.rs`) needs besides the library's
theorem (`Equiv.Tree.equal_mapAdd`, `Equiv/TreeMap.lean`):

* `equiv_alloc_new`: `equiv_alloc` for the theorem of the function that
  copies the key, stated with the block of the copy: one the call made
  (`Equiv.Tree.NewBlk`).
* `cstr_key`: a C string in a block of its own is a key of the map
  wherever its address is stored, while that block is kept.
* `push_more`: the port's push of a key.
-/
open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

open Aeneas.Std Equiv in
/-- The port's push onto a vector shorter than `addBound`. -/
theorem push_more {α : Type} (v : alloc.vec.Vec α) (y : α) (h : v.val.length < addBound) :
    ∃ v', alloc.vec.Vec.push v y = .ok v' ∧ v'.val = v.val ++ [y] := by
  obtain ⟨v', i, h1, h2, -, -⟩ := push_index v y h
  exact ⟨v', h1, h2⟩

/-- A C string that starts a pointer `r` into the block `c` is the C
string behind any member that holds `r`, in a memory that keeps `c`. -/
theorem cstr_key {M M' : Mem} {r e : Ptr} {c : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr M r s) (hc : parentOf r = some c) (hk : KeptBut (fun j => j ≠ c) M M')
    (hf : FieldIs M' e 0 Ptr r) : CStrField M' e 0 s.val := by
  cases r with
  | null => cases hc
  | obj b o =>
    rw [parentOf_obj] at hc
    cases hc
    exact ⟨_, hf, region_keptBut hk (fun h => h rfl) h⟩
  | _ => cases hc

end Equiv.Tree

/-- A leaf where the C side returned what it allocated, with the block of
the result: `alloc_leaf`, and the block is one the call made. -/
macro "alloc_leaf_new" : tactic => `(tactic| (
  simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  refine ⟨?_, ?_, ?_⟩
  · grown_live
  · first | alloc_cstr | alloc_bstr
  · exact ⟨_, _, rfl, by (try simp only [Array.size_modify, Array.size_push]); omega⟩))

/-- `equiv_alloc` for a theorem that also says that the result is in a
block the call made (`Equiv.Tree.NewBlk`). -/
syntax "equiv_alloc_new" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_alloc_new [$xs,*]) => `(tactic| (
      tier2_intro [$xs,*, Equiv.strndup_ok, Equiv.strndup_body_ok, Equiv.miscCopy]
      all_goals try simp only [Equiv.to_vec_u8]
      repeat obj_region
      repeat' (sym_running; alloc_step)
      all_goals try alloc_leaf_new
      all_goals try (first | leaf_same | leaf_view | leaf_any)
      all_goals try simp only [Equiv.drop_val]
      all_goals try off_canon
      leaf_close
      all_goals off_arith))
