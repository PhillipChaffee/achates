import Equiv.BstrRef
import Equiv.LoopTactic
import Equiv.Write
/-!
A C string the function writes in place and gives back: the statement's
relation holds `UnchangedIn m m' [(p, s.length + 1)] ∧ IsCStr m' p y`.

Only the theorems of that shape import this module (`src/equiv/sides/modules.rs`),
so its rules enter only their cache keys. It adds to the loop tier's
`sym_step_loop` (`cstr_back_step`) and `loop_leaf` (`cstr_back_leaf`):

* `strlen` on both sides, at a string whose slice may hold a NUL before
  its end: the C model's `strlen` at the region `cstr_cases` names
  (`run_strlen_rg`) and the port's `strlen_loop` (`strlen_loop_cnt`) both
  give the length of `cnt s`, the bytes before the first NUL;
* the port's read of a byte of the slice as `cat`, the form the C side's
  `walk_load` gives (`index_cat`), and a byte the C side read as `char`
  and passed to `strchr` as an `int` (`c8_cI8`);
* a store into the caller's string, in its `_if` form
  (`run_storeBytes_if`): undefined where the block is not writable, as
  for a string literal, and against the port's `Slice.update`
  (`update_set`) where it is;
* the leaves: the string as the caller gave it, or with the byte stored
  (`cstr_back_wr`).
-/
open Achates
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv.Loop

/-- The C model's `strlen` at a region with a NUL after it: the length of
the content, the bytes before the first NUL. -/
theorem run_strlen_rg {m m' : Mem} {b : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Libc.strlen (.obj b o)).run m' = .ok (UInt.ofNat 64 (cnt s).length, m') := by
  unfold Libc.strlen
  simp only [StateT.run_bind]
  rw [run_cstr h hf]
  simp only [Equiv.except_bind_ok, List.length_map]
  rfl

theorem cnt_lt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    (cnt s.val).length < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits :=
  Nat.lt_of_le_of_lt (cnt_length_le s.val) (length_lt_usize s)

/-- The port's `strlen` at a slice: the length of its content. -/
theorem strlen_loop_cnt (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_misc.clib.strlen_loop s 0#usize =
      .ok (Aeneas.Std.UScalar.ofNatCore (cnt s.val).length (cnt_lt s)) := by
  refine Equiv.strlen_loop_ok s (cnt s.val) (s.val.dropWhile (fun x => x != 0#u8)) (cnt_split s.val)
    ?hc ?hr _ (Aeneas.Std.UScalar.ofNatCore_val_eq _) (cnt s.val).length 0#usize (by simp)
  case hc =>
    intro x hx h0
    exact cnt_nz s.val x hx (by rw [h0]; exact toU8_zero)
  case hr =>
    intro hne
    have := List.head_dropWhile_not (fun x => x != 0#u8) hne
    simpa using this

/-- The port's read of a byte of the slice, as `cat`, which is how the C
side's `walk_load` gives the byte. -/
theorem index_cat (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize)
    (h : i.val < s.val.length) : s.index_usize i = .ok (cat s.val i.val) := by
  rw [Equiv.index_ok s i h]
  simp [cat, List.getD, List.getElem?_eq_getElem h]

/-- The byte C's `strchr` looks for, when it was read as `char` and
passed as an `int`. -/
theorem c8_cI8 (x : Aeneas.Std.U8) :
    UInt8.ofNat (SInt.toU 8 (SInt.toS 32 (cI8 x))).toNat = toU8 x := by
  apply UInt8.eq_of_toBitVec_eq
  have h1 := toS_cI8_toInt x
  simp only [SInt.toU, UInt.toNat, UInt.ofInt, h1, toU8]
  apply BitVec.eq_of_toNat_eq
  simp

/-- The port's write of a byte inside the slice. -/
theorem update_set (s : Aeneas.Std.Slice Aeneas.Std.U8) (i : Aeneas.Std.Usize) (x : Aeneas.Std.U8)
    (h : i.val < s.val.length) : s.update i x = .ok (s.set i x) := by
  simp only [Aeneas.Std.Slice.update, Aeneas.Std.Slice.set, Aeneas.Std.Slice.setAtNat,
    List.getElem?_eq_getElem h]

theorem setSlice_one {l : List Aeneas.Std.U8} {i : Nat} (hi : i < l.length) (x z : Aeneas.Std.U8) :
    (l ++ [z]).setSlice! i [x] = l.set i x ++ [z] := by
  have h1 : min [x].length ((l ++ [z]).length - i) = 1 := by simp; omega
  simp only [List.setSlice!, h1]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.set_eq_take_append_cons_drop]
  simp [hi]

/-- A byte stored into the C string the caller gave: the memory is
unchanged outside the string, and the string holds the port's slice with
that byte set. -/
theorem cstr_back_wr {m : Mem} {b : Nat} {o o' : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Region m (.obj b o) (s.val ++ [⟨0⟩])) {i : Aeneas.Std.Usize} (hi : i.val < s.val.length)
    (ho : o' = o + (i.val : Int)) {bs : Array MByte} {x : Aeneas.Std.U8} (hx : bs = #[byte x]) :
    UnchangedIn m (wr m b o' bs) [(.obj b o, s.val.length + 1)] ∧
      IsCStr (wr m b o' bs) (.obj b o) (s.set i x) := by
  subst hx
  refine ⟨unchangedIn_wr_of (unchangedIn_refl m _) ?_, ?_⟩
  · simp [Covers]
    omega
  · have := region_wr_in (ds := [x]) i.val h ho (by simp; omega)
    unfold IsCStr
    rw [Aeneas.Std.Slice.set_val_eq, ← setSlice_one hi]
    simpa using this

end Equiv.Loop

open Lean Elab Tactic Meta in
/-- The applications `cnt l` in `e`, each once. -/
partial def Equiv.Loop.cntsIn (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc :=
    if e.isAppOfArity ``Equiv.Loop.cnt 1 && !e.hasLooseBVars && !acc.contains e then acc.push e
    else acc
  match e with
  | .app f a => Equiv.Loop.cntsIn a (Equiv.Loop.cntsIn f acc)
  | .lam _ t b _ | .forallE _ t b _ => Equiv.Loop.cntsIn b (Equiv.Loop.cntsIn t acc)
  | .letE _ t v b _ => Equiv.Loop.cntsIn b (Equiv.Loop.cntsIn v (Equiv.Loop.cntsIn t acc))
  | .mdata _ b | .proj _ _ b => Equiv.Loop.cntsIn b acc
  | _ => acc

open Lean Elab Tactic Meta in
/-- For each content `cnt l` the goal mentions, its bound
`(cnt l).length ≤ l.length` as a hypothesis, where none says so yet: the
arithmetic of an index below the length `strlen` gave needs it. -/
elab "add_cnt_bounds" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  for c in Equiv.Loop.cntsIn t #[] do
    let pf ← mkAppM ``Equiv.Loop.cnt_length_le #[c.getArg! 0]
    let ty ← inferType pf
    if (← findLocalDeclWithType? ty).isSome then continue
    liftMetaTactic fun g => do
      let g ← g.assert `h_cnt_le ty pf
      let (_, g) ← g.intro1P
      return [g]

/-- One step of a function that writes a C string it gives back: `strlen`
on either side, the port's read and write of a byte of the slice, the C
side's store in its `_if` form, and the byte `strchr` takes. -/
macro "cstr_back_step" : tactic => `(tactic| first
  | (rw [Equiv.Loop.run_strlen_rg ?r ?f]
     case r => assumption
     case f => loop_frame
     add_cnt_bounds)
  | (rw [Equiv.Loop.strlen_loop_cnt]; add_cnt_bounds)
  | (rw [Equiv.Loop.index_cat _ _ ?h]
     case h => loop_arith)
  | (rw [Equiv.Loop.update_set _ _ _ ?h]
     case h => loop_arith)
  | (goal_has Achates.Mem.storeBytes
     rw [Equiv.run_storeBytes_if])
  | fail_if_no_progress simp only [Equiv.Loop.c8_cI8, Aeneas.Std.UScalar.ofNatCore_val_eq,
      Equiv.except_bind_error])

/-- The loop tier's steps, with those of a C string given back, in
theorems that import this module. A function that gives a `struct bstr`
back, as a callee of theirs may, has steps of its own for all of these. -/
macro_rules
  | `(tactic| sym_step_loop) => `(tactic| (goal_lacks Equiv.BstrIn; cstr_back_step))

/-- Closes a leaf whose relation gives a C string back: undefined (the
store into a block that is not writable), the string as the caller gave
it, or with the byte the C side stored and the port set. -/
macro "cstr_back_leaf" : tactic => `(tactic| (
    goal_has Equiv.IsCStr
    simp only [Equiv.agree_ok_ok, Equiv.agree_ok_fail, Equiv.agree_err_ok,
      Equiv.agree_err_fail, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
      Equiv.except_bind_error, Equiv.Stop, Equiv.Undefined]
    first
      | done
      | exact ⟨Equiv.unchangedIn_refl _ _, by unfold Equiv.IsCStr; assumption⟩
      | exact Equiv.Loop.cstr_back_wr (by assumption) (by loop_arith) (by loop_arith) (by rfl)))

/-- `loop_leaf`, with the leaves of a C string given back. -/
macro_rules
  | `(tactic| loop_leaf) => `(tactic| cstr_back_leaf)
