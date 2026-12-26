import Equiv.SimNames
import Equiv.SimListed
import Equiv.Snapshot

/-!
# A static table of lists of strings

`static char **table[]`: an array of pointers to static arrays of
`char *`, each ending in NULL, against a port function that builds the
same table with pushes. `port_rows` runs the port's function and keeps
the strings of each row; `static_lists` reads the C side's from what
`Statics.init` wrote.
-/

namespace Equiv
open Achates

/-- The strings of a list. -/
def rowText (l : List NameVec) : List (List Aeneas.Std.U8) := l.map (·.val)

/-- The strings of a table's rows. -/
def rowsText (l : List (Aeneas.Std.alloc.vec.Vec NameVec)) : List (List (List Aeneas.Std.U8)) :=
  l.map fun r => rowText r.val

/-! ## The C side's table -/

/-- The pointer in the bytes `d` of a static block at place `i`. -/
def wordAt (d : Array MByte) (i : Nat) : Except Err Ptr :=
  CVal.decode (α := Ptr) (d.extract (8 * i) (8 * i + 8))

/-- Pointers written to a block, the last write first: from which place on,
and which. -/
def wordLook : List (Nat × List Ptr) → Nat → Option Ptr
  | [], _ => none
  | (j, ps) :: w, i => if j ≤ i ∧ i < j + ps.length then ps[i - j]? else wordLook w i

/-- A pointer that is read back as it was written. -/
def wordKept : Ptr → Bool
  | .addr _ => false
  | _ => true

theorem wordKept_decode {q : Ptr} (h : wordKept q = true) :
    CVal.decode (α := Ptr) (CVal.encode q) = .ok q := by
  cases q with
  | addr a => cases h
  | null => rfl
  | obj b o => exact CStr.decode_encode_obj b o
  | _ =>
    simp [CVal.decode, CVal.encode, Ptr.decode, List.range, List.range.loop]
    rfl

/-- The bytes `d` hold the pointers that were written as `w`. -/
structure Words (d : Array MByte) (n : Nat) (w : List (Nat × List Ptr)) : Prop where
  size : d.size = n
  get : ∀ i q, wordLook w i = some q → wordKept q = true → wordAt d i = .ok q

theorem Words.nil {d : Array MByte} : Words d d.size [] :=
  ⟨rfl, fun _ _ h => by cases h⟩

theorem encList_drop (ps : List Ptr) (k : Nat) (q : Ptr) (h : ps[k]? = some q) :
    ((encList ps).toList.drop (8 * k)).take 8 = (CVal.encode q).toList := by
  rw [encList_toList]
  induction ps generalizing k with
  | nil => cases h
  | cons p ps ih =>
    have h8 : (CVal.encode p).toList.length = 8 := by simp [CStr.size_encode_ptr]
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      cases h
      rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    | succ k =>
      rw [show 8 * (k + 1) = (CVal.encode p).toList.length + 8 * k by omega, List.drop_append,
        List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
      exact ih k h

theorem encList_size (ps : List Ptr) : (encList ps).size = 8 * ps.length := by
  rw [← Array.length_toList, encList_toList]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih, Array.length_toList, CStr.size_encode_ptr,
      List.length_cons]
    omega

theorem Words.write {d : Array MByte} {n : Nat} {w : List (Nat × List Ptr)} {off : Nat} (j : Nat)
    {ps : List Ptr} (hw : Words d n w) (hoff : off = 8 * j) (hn : 8 * (j + ps.length) ≤ n) :
    Words (Equiv.write d off (encList ps)) n ((j, ps) :: w) := by
  subst hoff
  have hs := encList_size ps
  have hd := hw.size
  have hl := write_toList d (8 * j) (encList ps) (by omega)
  refine ⟨by rw [← hd]; exact write_step_size _ _ _ _, fun i q hq hk => ?_⟩
  have hgoal : ∀ e : Array MByte, wordAt e i = CVal.decode (α := Ptr) ((e.toList.drop (8 * i)).take 8).toArray := by
    intro e
    unfold wordAt
    congr 1
    apply Array.ext'
    rw [Array.toList_extract]
    simp [List.extract_eq_take_drop]
  rw [hgoal, hl]
  have h1 : (List.take (8 * j) d.toList).length = 8 * j := by
    rw [List.length_take, Array.length_toList]
    omega
  have h2 : (encList ps).toList.length = 8 * ps.length := by rw [Array.length_toList, hs]
  simp only [wordLook] at hq
  split at hq
  · rename_i hr
    rw [List.append_assoc, List.drop_append, h1, List.drop_of_length_le (by omega), List.nil_append,
      List.drop_append, List.take_append_of_le_length (by
        rw [List.length_drop, h2]
        omega),
      show 8 * i - 8 * j = 8 * (i - j) by omega, encList_drop ps _ q hq]
    exact wordKept_decode hk
  · rename_i hr
    have h3 := hw.get i q hq hk
    rw [hgoal] at h3
    rcases Nat.lt_or_ge i j with hlt | hnl
    · rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega), List.drop_take, List.take_take,
        Nat.min_eq_left (by omega)]
      exact h3
    · rw [List.drop_append, List.drop_of_length_le (by
        rw [List.length_append]
        omega), List.nil_append, List.length_append, h1, h2, List.drop_drop, hs,
        show 8 * j + 8 * ps.length + (8 * i - (8 * j + 8 * ps.length)) = 8 * i by omega]
      exact h3

/-- One pointer stored. -/
theorem Words.store {d : Array MByte} {n : Nat} {w : List (Nat × List Ptr)} {off : Nat} (j : Nat)
    {p : Ptr} (hw : Words d n w) (hoff : off = 8 * j) (hn : 8 * (j + 1) ≤ n) :
    Words (Equiv.write d off (CVal.encode p)) n ((j, [p]) :: w) := by
  have h : encList [p] = CVal.encode p := by
    apply Array.ext'
    rw [encList_toList]
    simp
  rw [← h]
  exact hw.write j hoff hn

theorem static_field {m0 m : Mem} {b : Nat} {d al ro kd par dt} {n : Nat}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) (hsz : 8 * (n + 1) ≤ d.size) {i : Nat} {q : Ptr} (hi : i ≤ n)
    (hq : wordAt d i = .ok q) : FieldIs m (.obj b 0) ((8 * i : Nat) : Int) Ptr q := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  rw [strList_fieldIs_iff]
  constructor
  · unfold AddOk
    rw [hm]
    refine ⟨rfl, ?_, ?_⟩
    · push_cast
      omega
    · push_cast
      show _ ≤ (d.size : Int)
      omega
  · rw [run_load_if, if_pos (by
      unfold AccessOk
      rw [hm]
      refine ⟨rfl, by omega, ?_, by simp, .inr ⟨?_, hal⟩⟩
      · show _ + ((8 : Nat) : Int) ≤ (d.size : Int)
        omega
      · show _ % 8 = 0
        omega)]
    have hbo : bytesAt m b (0 + ((8 * i : Nat) : Int)) (CVal.size Ptr) =
        d.extract (8 * i) (8 * i + 8) := by
      have h0 : (0 + ((8 * i : Nat) : Int)).toNat = 8 * i := by omega
      simp only [bytesAt, blockOf, hm, h0]
      rfl
    rw [hbo]
    unfold wordAt at hq
    rw [hq]

theorem StrList.of_text {m0 m : Mem} {b : Nat} {d al ro kd par dt} {l : List NameVec}
    {t : List (List Aeneas.Std.U8)} (hl : rowText l = t)
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) {n : Nat} {w : List (Nat × List Ptr)} (hw : Words d n w)
    (hsz : 8 * (t.length + 1) ≤ n)
    (he : ∀ i (h : i < t.length), ∃ q, (wordLook w i = some q ∧ wordKept q = true) ∧
      Region m q (t.getD i [] ++ [⟨0⟩]))
    (hn : wordLook w t.length = some .null) : StrList m (.obj b 0) l := by
  subst hl
  rw [← hw.size] at hsz
  have hlen : (rowText l).length = l.length := List.length_map _
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨q, h1, h2⟩ := he i (by omega)
    refine ⟨q, static_field hb hx hal hsz (by omega) (hw.get _ _ h1.1 h1.2), ?_⟩
    have h3 : (rowText l).getD i [] = l[i].val := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [rowText]
    rw [h3] at h2
    exact h2
  · rw [← hlen]
    exact static_field hb hx hal hsz (Nat.le_refl _) (hw.get _ _ hn rfl)

theorem RowsAt.of_text {m0 m : Mem} {b : Nat} {d al ro kd par dt}
    {l : List (Aeneas.Std.alloc.vec.Vec NameVec)} {t : List (List (List Aeneas.Std.U8))}
    (hl : rowsText l = t)
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) {n : Nat} {w : List (Nat × List Ptr)} (hw : Words d n w)
    (hsz : 8 * (t.length + 1) ≤ n)
    (he : ∀ i (h : i < t.length), ∃ q, (wordLook w i = some q ∧ wordKept q = true) ∧
      ∀ r : List NameVec, rowText r = t.getD i [] → StrList m q r)
    (hn : wordLook w t.length = some .null) : RowsAt m (.obj b 0) l := by
  subst hl
  rw [← hw.size] at hsz
  have hlen : (rowsText l).length = l.length := List.length_map _
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨q, h1, h2⟩ := he i (by omega)
    exact ⟨q, static_field hb hx hal hsz (by omega) (hw.get _ _ h1.1 h1.2), h2 _ (by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [rowsText])⟩
  · rw [← hlen]
    exact static_field hb hx hal hsz (Nat.le_refl _) (hw.get _ _ hn rfl)

/-- Rows a copy loop can take: none is empty, all are short, and their
strings are C strings of fewer than 4096 bytes. -/
def RowsOk (l : List (Aeneas.Std.alloc.vec.Vec NameVec)) : Prop :=
  l.length < 2 ^ 20 ∧ ∀ r ∈ l, 0 < r.val.length ∧ r.val.length ≤ 4 ∧ Names 3 r.val

theorem RowsOk.of_text {l : List (Aeneas.Std.alloc.vec.Vec NameVec)}
    {t : List (List (List Aeneas.Std.U8))} (hl : rowsText l = t)
    (h : t.length < 2 ^ 20 ∧ ∀ r ∈ t, 0 < r.length ∧ r.length ≤ 4 ∧
      ∀ s ∈ r, s.length < 2 ^ 12 ∧ ∀ x ∈ s, x ≠ ⟨0⟩) : RowsOk l := by
  subst hl
  refine ⟨by simpa [rowsText] using h.1, fun r hr => ?_⟩
  have h1 := h.2 (rowText r.val) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  simp only [rowText, List.length_map] at h1
  have h2 : ∀ s ∈ r.val, s.val.length < 2 ^ 12 ∧ ∀ x ∈ s.val, x ≠ ⟨0⟩ :=
    fun s hs => h1.2.2 s.val (List.mem_map.mpr ⟨s, hs, rfl⟩)
  exact ⟨h1.1, h1.2.1, by omega, fun s hs => (h2 s hs).1, fun s hs => (h2 s hs).2⟩

/-! ## The port's table -/

section
variable {α β : Type} {Q : β → Prop} {k : α → Aeneas.Std.Result β}

theorem result_bind_end (x : Aeneas.Std.Result α) : x >>= Aeneas.Std.Result.ok = x := by
  exact bind_pure x

theorem value_ok {a : α} (h : ∃ y, k a = .ok y ∧ Q y) :
    ∃ y, (Aeneas.Std.Result.ok a >>= k) = .ok y ∧ Q y := by
  rw [result_bind_ok]
  exact h

theorem value_assoc {γ : Type} {x : Aeneas.Std.Result γ} {f : γ → Aeneas.Std.Result α}
    (h : ∃ y, (x >>= fun a => f a >>= k) = .ok y ∧ Q y) :
    ∃ y, ((x >>= f) >>= k) = .ok y ∧ Q y := by
  rw [result_bind_bind]
  exact h

theorem value_then {c : Prop} [Decidable c] {a b : Aeneas.Std.Result α} (hc : c)
    (h : ∃ y, (a >>= k) = .ok y ∧ Q y) :
    ∃ y, ((if c then a else b) >>= k) = .ok y ∧ Q y := by
  rw [if_pos hc]
  exact h

theorem value_else {c : Prop} [Decidable c] {a b : Aeneas.Std.Result α} (hc : ¬ c)
    (h : ∃ y, (b >>= k) = .ok y ∧ Q y) :
    ∃ y, ((if c then a else b) >>= k) = .ok y ∧ Q y := by
  rw [if_neg hc]
  exact h

theorem shl_i32 (a b : Aeneas.Std.I32) (h : 0 ≤ b.val ∧ b.val < 32) :
    a <<< b = Aeneas.Std.Result.ok ⟨a.bv.shiftLeft (Aeneas.Std.IScalar.toNat b)⟩ := by
  show Aeneas.Std.IScalar.shiftLeft_IScalar a b = _
  unfold Aeneas.Std.IScalar.shiftLeft_IScalar Aeneas.Std.IScalar.shiftLeft
  have h1 : Aeneas.Std.IScalar.toNat b < Aeneas.Std.IScalarTy.I32.numBits := by
    show b.val.toNat < 32
    omega
  rw [if_pos h.1, if_pos h1]

theorem value_shl {a b : Aeneas.Std.I32} {k : Aeneas.Std.I32 → Aeneas.Std.Result β}
    (h : 0 ≤ b.val ∧ b.val < 32)
    (hk : ∃ y, k ⟨a.bv.shiftLeft (Aeneas.Std.IScalar.toNat b)⟩ = .ok y ∧ Q y) :
    ∃ y, (a <<< b >>= k) = .ok y ∧ Q y := by
  rw [shl_i32 a b h, result_bind_ok]
  exact hk

theorem value_end {x : Aeneas.Std.Result β} (h : ∃ y, (x >>= Aeneas.Std.Result.ok) = .ok y ∧ Q y) :
    ∃ y, x = .ok y ∧ Q y := by
  rwa [result_bind_end] at h
end

theorem value_text {β : Type} {Q : β → Prop} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {k : NameVec → Aeneas.Std.Result β}
    (h : ∀ w : NameVec, w.val = s.val → ∃ y, k w = .ok y ∧ Q y) :
    ∃ y, (Aeneas.Std.alloc.slice.Slice.to_vec Aeneas.Std.core.clone.CloneU8 s >>= k) = .ok y ∧
      Q y := by
  rw [to_vec_u8, result_bind_ok]
  exact h _ rfl

theorem value_name {β : Type} {Q : β → Prop} {v : Aeneas.Std.alloc.vec.Vec NameVec} {x : NameVec}
    {t : List (List Aeneas.Std.U8)} {s : List Aeneas.Std.U8}
    {k : Aeneas.Std.alloc.vec.Vec NameVec → Aeneas.Std.Result β} (hv : rowText v.val = t)
    (hx : x.val = s) (hl : t.length < 2 ^ 20)
    (h : ∀ w : Aeneas.Std.alloc.vec.Vec NameVec, rowText w.val = t ++ [s] →
      ∃ y, k w = .ok y ∧ Q y) :
    ∃ y, (Aeneas.Std.alloc.vec.Vec.push v x >>= k) = .ok y ∧ Q y := by
  subst hv hx
  refine list_push rfl (by simp only [rowText, List.length_map] at hl; omega) fun w hw => h w ?_
  rw [hw]
  simp [rowText]

theorem value_row {β : Type} {Q : β → Prop}
    {v : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec NameVec)}
    {x : Aeneas.Std.alloc.vec.Vec NameVec}
    {t : List (List (List Aeneas.Std.U8))} {s : List (List Aeneas.Std.U8)}
    {k : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec NameVec) → Aeneas.Std.Result β}
    (hv : rowsText v.val = t) (hx : rowText x.val = s) (hl : t.length < 2 ^ 20)
    (h : ∀ w : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec NameVec),
      rowsText w.val = t ++ [s] → ∃ y, k w = .ok y ∧ Q y) :
    ∃ y, (Aeneas.Std.alloc.vec.Vec.push v x >>= k) = .ok y ∧ Q y := by
  subst hv hx
  refine list_push rfl (by simp only [rowsText, List.length_map] at hl; omega) fun w hw => h w ?_
  rw [hw]
  simp [rowsText]

end Equiv

open Lean Elab Tactic Meta in
/-- Runs a function of the port that builds a table: the goal is
`∃ y, f .. = .ok y ∧ Q y`, and what is left is `Q` of a table whose strings
are known (`hv : rowsText y.val = ..`). A function the table's calls is
unfolded where it stands. -/
elab "port_rows" : tactic => do
  let head : TacticM (Option (Expr × Bool)) := withMainContext do
    let ty ← instantiateMVars (← getMainTarget)
    let some (_, p) := ty.app2? ``Exists | return none
    lambdaTelescope p fun _ b => do
      let some (l, _) := b.app2? ``And | return none
      let some (_, l, _) := l.eq? | return none
      let l ← whnfCore l
      if l.isAppOfArity ``Bind.bind 6 then return some (l.getArg! 4, true)
      if l.isAppOfArity ``Aeneas.Std.bind 4 then return some (l.getArg! 2, true)
      return some (l, false)
  evalTactic (← `(tactic| refine Equiv.value_end ?_))
  repeat
    let some (x, bound) ← head | break
    unless bound do break
    let x ← withMainContext (whnfCore x)
    let f := x.getAppFn.constName?.getD .anonymous
    if f == ``Bind.bind || f == ``Aeneas.Std.bind then
      evalTactic (← `(tactic| refine Equiv.value_assoc ?_))
    else if f == ``ite then
      evalTactic (← `(tactic| first
        | refine Equiv.value_then (by decide +kernel) ?_
        | refine Equiv.value_else (by decide +kernel) ?_))
    else if f == ``Aeneas.Std.alloc.slice.Slice.to_vec then
      evalTactic (← `(tactic| refine Equiv.value_text fun _ _ => ?_))
    else if f == ``Aeneas.Std.alloc.vec.Vec.push then
      evalTactic (← `(tactic| first
        | refine Equiv.value_name (by first | assumption | exact rfl)
            (by first | assumption | exact rfl) (by decide +kernel) fun _ _ => ?_
        | refine Equiv.value_row (by first | assumption | exact rfl)
            (by first | assumption | exact rfl) (by decide +kernel) fun _ _ => ?_
        | refine Equiv.list_push (by first | assumption | exact rfl) (by decide +kernel) fun _ _ => ?_))
    else if f == ``HShiftLeft.hShiftLeft then
      evalTactic (← `(tactic| refine Equiv.value_shl (by decide +kernel) ?_))
    else if f == ``Aeneas.Std.Result.ok || f == ``Aeneas.Std.lift
        || f == ``Aeneas.Std.core.slice.Slice.is_empty then
      evalTactic (← `(tactic| refine Equiv.value_ok ?_))
      evalTactic (← `(tactic| try dsimp only))
    else
      let g ← getMainGoal
      let ty ← g.withContext do instantiateMVars (← g.getType)
      let ty' ← g.withContext <| deltaExpand ty (· == f)
      if ty == ty' then throwError "port_rows: no step at{indentExpr x}"
      replaceMainGoal [← g.replaceTargetDefEq ty']
  evalTactic (← `(tactic| refine ⟨_, rfl, ?_⟩))

open Lean Elab Tactic Meta in
/-- The value of a closed term, by the kernel's reduction to a
constructor. -/
def Equiv.kernelValue (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))

open Lean Elab Tactic Meta in
/-- `t` for each `i < n`, where `h : i < n` and `n` is closed. -/
elab "each_place " i:ident h:ident " => " t:tacticSeq : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, _, _, n) := ty.app4? ``LT.lt | throwError "each_place: no bound in{indentExpr ty}"
  let v ← Equiv.kernelValue n
  let some k := v.rawNatLit? <|> v.nat? | throwError "each_place: no value for{indentExpr n}"
  let ks := Syntax.mkNumLit (toString k)
  evalTactic (← `(tactic| have hlen : _ < $ks := Nat.lt_of_lt_of_eq $h (by decide +kernel)))
  for j in [0:k] do
    let js := Syntax.mkNumLit (toString j)
    evalTactic (← `(tactic| (
      by_cases hj : $i = $js
      · subst hj
        clear hlen
        ($t))))
  evalTactic (← `(tactic| (exfalso; omega)))

open Lean Elab Tactic Meta in
/-- `Words d ?n ?w` for bytes `d` that are a chain of writes of pointers. -/
elab "words_run" : tactic => do
  let mut bounds : List MVarId := []
  let mut g ← getMainGoal
  repeat
    let some (d, _, _) ← g.withContext do
        return (← instantiateMVars (← g.getType)).consumeMData.headBeta.app3? ``Equiv.Words
      | throwError "words_run: not the words of a block"
    unless d.isAppOfArity ``Equiv.write 3 do break
    let off ← g.withContext (Equiv.kernelValue (d.getArg! 1))
    let some k := off.rawNatLit? <|> off.nat? | throwError "words_run: no offset{indentExpr off}"
    let rule := if (d.getArg! 2).isAppOf ``Equiv.encList then ``Equiv.Words.write
      else ``Equiv.Words.store
    let e ← mkConstWithFreshMVarLevels rule
    let gs ← g.withContext do
      let (args, _, concl) ← forallMetaTelescope (← inferType e)
      let j := args[4]!
      j.mvarId!.assign (mkNatLit (k / 8))
      unless ← isDefEq concl (← g.getType) do
        throwError "words_run: no rule for the write{indentExpr (d.getArg! 2)}"
      g.assign (mkAppN e args)
      return args[args.size - 3:].toArray.map (·.mvarId!)
    g := gs[0]!
    bounds := gs[1]! :: gs[2]! :: bounds
  setGoals [g]
  evalTactic (← `(tactic| exact Equiv.Words.nil))
  setGoals bounds
  evalTactic (← `(tactic| all_goals decide +kernel))

open Lean Elab Tactic Meta in
/-- `∃ q, (wordLook w i = some q ∧ _) ∧ ..`: the pointer. -/
elab "static_word" : tactic => withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let some (_, p) := ty.app2? ``Exists | throwError "static_word: no pointer asked for"
  let q ← lambdaTelescope p fun _ b => do
    let some (l, _) := b.app2? ``And | throwError "static_word: no pointer asked for"
    let some (l, _) := l.app2? ``And | throwError "static_word: no pointer asked for"
    let some (_, l, _) := l.eq? | throwError "static_word: no pointer asked for"
    let v ← Equiv.kernelValue l
    let some (_, v) := v.app2? ``Option.some | throwError "static_word: no pointer at{indentExpr l}"
    let v ← Equiv.kernelValue v
    match v.getAppFnArgs with
    | (``Achates.Ptr.obj, #[b, _]) =>
      return mkApp2 (mkConst ``Achates.Ptr.obj) (← Equiv.kernelValue b) (toExpr (0 : Int))
    | _ => return v
  let qs ← Term.exprToSyntax q
  evalTactic (← `(tactic| refine ⟨$qs, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩))

/-- Proves `IsCStr m p s` for a string literal `p` from a `snapshot` `hw`,
`h0` of `m0` and `hx : Extends m0 m`. -/
macro "static_text " hw:ident h0:ident hx:ident : tactic => `(tactic| (
  try unfold Equiv.IsCStr
  refine Equiv.Region.of_block (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx ?_
  decide +kernel))

/-- Proves `StrList m p l` for a static `p` from a `snapshot` `hw`, `h0`
of `m0`, `hx : Extends m0 m` and `hl : rowText l = t`. -/
macro "static_row " hw:ident h0:ident hx:ident hl:ident : tactic => `(tactic| (
  refine Equiv.StrList.of_text $hl (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx
    (by decide +kernel) (by words_run) (by decide +kernel) ?_ (by decide +kernel)
  intro i hi
  each_place i hi =>
    static_word
    static_text $hw $h0 $hx))

/-- Proves `RowsAt m p l` for a static table from the same facts and
`hl : rowsText l = t`. -/
macro "static_lists " hw:ident h0:ident hx:ident hl:ident : tactic => `(tactic| (
  show Equiv.RowsAt _ (Achates.Ptr.obj _ 0) _
  refine Equiv.RowsAt.of_text $hl (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx
    (by decide +kernel) (by words_run) (by decide +kernel) ?_ (by decide +kernel)
  intro i hi
  each_place i hi =>
    static_word
    intro r hr
    static_row $hw $h0 $hx hr))
