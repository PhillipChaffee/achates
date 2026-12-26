import Equiv.StaticRows

/-!
# The members of a static struct

A static array of pointers to static structs, `struct x *table[]`, against
a port function that builds the same struct from a value of an enum. What
`Statics.init` wrote to a struct is a chain of stores of any width
(`WroteAt`); `static_member` reads one member from it.
-/

namespace Equiv
open Achates
variable {m M : Mem}

/-- The bytes at `o`, `k` of them, after the stores `w`, the last first:
where one store wrote all of them. -/
def wroteAt : List (Nat × Array MByte) → Nat → Nat → Option (Array MByte)
  | [], _, _ => none
  | (j, bs) :: w, o, k =>
    if j = o ∧ bs.size = k then some bs
    else if o + k ≤ j ∨ j + bs.size ≤ o then wroteAt w o k
    else none

/-- The bytes `d`, `n` of them, after the stores `w`. -/
structure WroteAt (d : Array MByte) (n : Nat) (w : List (Nat × Array MByte)) : Prop where
  size : d.size = n
  get : ∀ o k bs, wroteAt w o k = some bs → d.extract o (o + k) = bs

theorem WroteAt.nil {d : Array MByte} : WroteAt d d.size [] :=
  ⟨rfl, fun _ _ _ h => by cases h⟩

theorem write_extract_other (d bs : Array MByte) (j o k : Nat) (h : o + k ≤ j ∨ j + bs.size ≤ o) :
    (Equiv.write d j bs).extract o (o + k) = d.extract o (o + k) := by
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, Array.getElem?_extract, Loop.size_write]
  split
  · rw [Loop.write_get, if_neg (by omega)]
  · rfl

theorem WroteAt.write {d : Array MByte} {n : Nat} {w : List (Nat × Array MByte)} {off : Nat} (j : Nat)
    {bs : Array MByte} (hw : WroteAt d n w) (hoff : off = j) (hn : j + bs.size ≤ n) :
    WroteAt (Equiv.write d off bs) n ((j, bs) :: w) := by
  subst hoff
  refine ⟨by rw [Loop.size_write, hw.size], fun o k cs h => ?_⟩
  simp only [wroteAt] at h
  split at h
  · rename_i hc
    cases h
    rw [← hc.1, ← hc.2]
    exact write_extract d bs off (by rw [hw.size]; exact hn)
  · split at h
    · rename_i hc
      rw [write_extract_other d bs off o k hc]
      exact hw.get o k cs h
    · cases h

/-- A member of a static struct. -/
theorem FieldIs.of_wrote {α : Type} [CVal α] {m0 m : Mem} {b : Nat} {d al ro kd par dt} {n : Nat}
    {w : List (Nat × Array MByte)} {x : α} {o : Nat} {bs : Array MByte}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hw : WroteAt d n w) (hl : wroteAt w o (CVal.size α) = some bs)
    (hc : o + CVal.size α ≤ n ∧ (CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ al % CVal.align α = 0))
    (hv : CVal.decode (α := α) bs = .ok x) : FieldIs m (.obj b 0) (o : Int) α x := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  have hs := hw.size
  have h0 : (0 + (o : Int)).toNat = o := by omega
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
      refine ⟨rfl, by omega, ?_, by simp, ?_⟩
      · show _ + ((CVal.size α : Nat) : Int) ≤ (d.size : Int)
        omega
      · rw [h0]
        exact hc.2)]
    have hbo : bytesAt m b (0 + (o : Int)) (CVal.size α) = d.extract o (o + CVal.size α) := by
      simp only [bytesAt, blockOf, hm, h0]
      rfl
    rw [hbo, hw.get _ _ _ hl, hv]

/-- The bytes at `o` are those of `x`. -/
def wroteIs {α : Type} [CVal α] [DecidableEq α] (w : List (Nat × Array MByte)) (o : Nat) (x : α) :
    Bool :=
  match wroteAt w o (CVal.size α) with
  | some bs =>
    match CVal.decode (α := α) bs with
    | .ok y => decide (y = x)
    | .error _ => false
  | none => false

/-- A member whose value is known. -/
theorem FieldIs.of_wroteIs {α : Type} [CVal α] [DecidableEq α] {m0 m : Mem} {b : Nat}
    {d al ro kd par dt} {n : Nat} {w : List (Nat × Array MByte)} {x : α} (o : Nat)
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hw : WroteAt d n w)
    (hc : o + CVal.size α ≤ n ∧ (CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ al % CVal.align α = 0))
    (h : wroteIs w o x = true) : FieldIs m (.obj b 0) (o : Int) α x := by
  unfold wroteIs at h
  split at h
  · rename_i bs hl
    split at h
    · rename_i y hy
      cases of_decide_eq_true h
      exact .of_wrote hb hx hw hl hc hy
    · cases h
  · cases h

/-- A member that holds a pointer, whichever it is. -/
theorem FieldIs.ptr_of_wrote {m0 m : Mem} {b : Nat} {d al ro kd par dt} {n : Nat}
    {w : List (Nat × Array MByte)} {o : Nat} {R : Ptr → Prop}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hw : WroteAt d n w) (hc : o + 8 ≤ n ∧ o % 8 = 0 ∧ al % 8 = 0)
    (h : ∃ q, wroteIs w o q = true ∧ R q) : ∃ q, FieldIs m (.obj b 0) (o : Int) Ptr q ∧ R q := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, .of_wroteIs o hb hx hw ⟨hc.1, .inr hc.2⟩ h1, h2⟩

/-- A list of names of a static struct: NULL where the port has none, else
a static array of a few names. -/
def ListAt (m : Mem) (q : Ptr) : Option (Aeneas.Std.alloc.vec.Vec NameVec) → Prop
  | none => q = .null
  | some v => StrList m q v.val ∧ v.val.length ≤ 4 ∧ Names 3 v.val

theorem ListAt.frame {q : Ptr} {l : Option (Aeneas.Std.alloc.vec.Vec NameVec)} (h : ListAt m q l)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) : ListAt M q l := by
  cases l with
  | none => exact h
  | some v => exact ⟨h.1.frame hf, h.2⟩

theorem ListAt.of_text {q : Ptr} {v : Aeneas.Std.alloc.vec.Vec NameVec}
    {t : List (List Aeneas.Std.U8)} (hl : rowText v.val = t)
    (hs : rowText v.val = t → StrList m q v.val)
    (h : t.length ≤ 4 ∧ ∀ s ∈ t, s.length < 2 ^ 12 ∧ ∀ x ∈ s, x ≠ ⟨0⟩) : ListAt m q (some v) := by
  subst hl
  have h1 : (rowText v.val).length = v.val.length := List.length_map _
  have h2 : ∀ s ∈ v.val, s.val.length < 2 ^ 12 ∧ ∀ x ∈ s.val, x ≠ ⟨0⟩ :=
    fun s hs => h.2 s.val (List.mem_map.mpr ⟨s, hs, rfl⟩)
  exact ⟨hs rfl, by omega, by omega, fun s hs => (h2 s hs).1, fun s hs => (h2 s hs).2⟩

/-- The array of pointers at `p` against the port's list `rows`: `f` of an
entry is a value that `R` relates to the struct the pointer points to. -/
def StructsAt {ρ σ : Type} (m : Mem) (p : Ptr) (f : ρ → Aeneas.Std.Result σ)
    (R : Ptr → σ → Prop) (rows : List ρ) : Prop :=
  ∀ i (h : i < rows.length), ∃ q, FieldIs m p ((8 * i : Nat) : Int) Ptr q ∧
    ∃ y, f rows[i] = .ok y ∧ R q y

theorem StructsAt.nil {ρ σ : Type} {p : Ptr} {f : ρ → Aeneas.Std.Result σ} {R : Ptr → σ → Prop}
    {l : List ρ} (h : l = []) : StructsAt m p f R l := by
  subst h
  exact fun i hi => absurd hi (Nat.not_lt_zero i)

theorem StructsAt.snoc {ρ σ : Type} {p : Ptr} {f : ρ → Aeneas.Std.Result σ} {R : Ptr → σ → Prop}
    {l : List ρ} {x : ρ} (hs : StructsAt m p f R l)
    (h : ∃ q, FieldIs m p ((8 * l.length : Nat) : Int) Ptr q ∧ ∃ y, f x = .ok y ∧ R q y) :
    StructsAt m p f R (l ++ [x]) := by
  intro i hi
  rcases Nat.lt_or_ge i l.length with hlt | hnl
  · rw [List.getElem_append_left hlt]
    exact hs i hlt
  · obtain rfl : i = l.length := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using h

/-- A place of a static array of pointers. -/
theorem FieldIs.of_words {m0 m : Mem} {b : Nat} {d al ro kd par dt} {n : Nat}
    {w : List (Nat × List Ptr)} {i : Nat} {R : Ptr → Prop}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) (hw : Words d n w) (hsz : 8 * (i + 1) ≤ n)
    (h : ∃ q, (wordLook w i = some q ∧ wordKept q = true) ∧ R q) :
    ∃ q, FieldIs m (.obj b 0) ((8 * i : Nat) : Int) Ptr q ∧ R q := by
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨q, static_field hb hx hal (by rw [hw.size]; exact hsz) (Nat.le_refl i)
    (hw.get _ _ h1 h2), h3⟩

/-- Two members of a static struct against the port's values of them: a
pointer to a function at `kG` that `G` relates to the port's enum of such
functions, and a list of names at `kL`. -/
structure InfoAt {γ : Type} (m : Mem) (q : Ptr) (kG kL : Int) (G : Ptr → γ → Prop)
    (g : γ) (l : Option (Aeneas.Std.alloc.vec.Vec NameVec)) : Prop where
  get : ∃ f, FieldIs m q kG Ptr f ∧ G f g
  list : ∃ a, FieldIs m q kL Ptr a ∧ ListAt m a l

/-- C's test of a bit against the port's. -/
theorem band_nonzero_iff (a b : Aeneas.Std.I32) :
    (SInt.band (Tree.cI32 a) (Tree.cI32 b) != 0) = true ↔ ¬ a &&& b = 0#i32 := by
  have h : (a &&& b = 0#i32) ↔ a.bv &&& b.bv = 0 :=
    ⟨fun h => congrArg Aeneas.Std.IScalar.bv h, fun h => congrArg (Aeneas.Std.IScalar.mk (ty := .I32)) h⟩
  have h2 : (SInt.band (Tree.cI32 a) (Tree.cI32 b) = 0) ↔ a.bv &&& b.bv = 0 :=
    ⟨fun h => congrArg SInt.bv h, fun h => congrArg (SInt.mk (w := 32)) h⟩
  rw [h, ← h2]
  simp

end Equiv

open Lean Elab Tactic Meta in
/-- `WroteAt d ?n ?w` for bytes `d` that are a chain of writes. -/
elab "wrote_run" : tactic => do
  let mut bounds : List MVarId := []
  let mut g ← getMainGoal
  repeat
    let some (d, _, _) ← g.withContext do
        return (← instantiateMVars (← g.getType)).consumeMData.headBeta.app3? ``Equiv.WroteAt
      | throwError "wrote_run: not the bytes of a block"
    unless d.isAppOfArity ``Equiv.write 3 do break
    let off ← g.withContext (Equiv.kernelValue (d.getArg! 1))
    let some k := off.rawNatLit? <|> off.nat? | throwError "wrote_run: no offset{indentExpr off}"
    let e ← mkConstWithFreshMVarLevels ``Equiv.WroteAt.write
    let gs ← g.withContext do
      let (args, _, concl) ← forallMetaTelescope (← inferType e)
      args[4]!.mvarId!.assign (mkNatLit k)
      unless ← isDefEq concl (← g.getType) do
        throwError "wrote_run: no rule for the write{indentExpr (d.getArg! 2)}"
      g.assign (mkAppN e args)
      return args[args.size - 3:].toArray.map (·.mvarId!)
    g := gs[0]!
    bounds := gs[1]! :: gs[2]! :: bounds
  setGoals [g]
  evalTactic (← `(tactic| exact Equiv.WroteAt.nil))
  setGoals bounds
  evalTactic (← `(tactic| all_goals decide +kernel))

open Lean Elab Tactic Meta in
/-- `∃ q, wroteIs w o q = true ∧ ..`: the pointer, NULL where the store was
of zeros. -/
elab "wrote_ptr" : tactic => withMainContext do
  let ty := (← instantiateMVars (← getMainTarget)).consumeMData.headBeta
  let some (_, p) := ty.app2? ``Exists | throwError "wrote_ptr: no pointer asked for"
  let q ← lambdaTelescope p fun _ b => do
    let some (l, _) := b.app2? ``And | throwError "wrote_ptr: no pointer asked for"
    let some (_, l, _) := l.eq? | throwError "wrote_ptr: no pointer asked for"
    let (``Equiv.wroteIs, #[_, _, _, w, o, _]) := l.getAppFnArgs
      | throwError "wrote_ptr: no pointer asked for"
    let v ← Equiv.kernelValue (mkApp3 (mkConst ``Equiv.wroteAt) w o (mkNatLit 8))
    let some (_, v) := v.app2? ``Option.some | throwError "wrote_ptr: no store at{indentExpr o}"
    let some v ← withReducible (whnfUntil v ``Achates.CVal.encode)
      | return mkConst ``Achates.Ptr.null
    let v ← Equiv.kernelValue v.appArg!
    match v.getAppFnArgs with
    | (``Achates.Ptr.obj, #[b, _]) =>
      return mkApp2 (mkConst ``Achates.Ptr.obj) (← Equiv.kernelValue b) (toExpr (0 : Int))
    | _ => return v
  let qs ← Term.exprToSyntax q
  evalTactic (← `(tactic| refine ⟨$qs, by decide +kernel, ?_⟩))

/-- Proves `StructsAt m p f R l` for a static `p` and closed `l`, given `t`, which proves
`R q y` for a struct at `q` and the port's value `y`. -/
macro "static_structs " hw:ident h0:ident hx:ident " => " t:tacticSeq : tactic => `(tactic| (
  repeat
    refine Equiv.StructsAt.snoc ?_ ?_
    on_goal 2 =>
      refine Equiv.FieldIs.of_words (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx
        (by decide +kernel) (by words_run) (by decide +kernel) ?_
      static_word
      port_rows
      ($t)
  exact Equiv.StructsAt.nil rfl))

/-- Proves `FieldIs m q k T v` for a static `q`. -/
macro "static_member " hw:ident h0:ident hx:ident k:num : tactic => `(tactic|
  exact Equiv.FieldIs.of_wroteIs $k (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx (by wrote_run)
    (by decide +kernel) (by decide +kernel))

/-- Proves `InfoAt m q kG kL G g l` for a static `q`; `t` proves `G f g`
for the function `f` it leaves to find. -/
macro "static_info " hw:ident h0:ident hx:ident kG:num kL:num " => " t:tacticSeq : tactic => `(tactic| (
  refine ⟨⟨_, ?_, by ($t)⟩, ?_⟩
  · exact Equiv.FieldIs.of_wroteIs $kG (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx (by wrote_run)
      (by decide +kernel) (by decide +kernel)
  · refine Equiv.FieldIs.ptr_of_wrote (o := $kL) (Equiv.Walk.init $hw $h0 _ (by block_of)) $hx
      (by wrote_run) (by decide +kernel) ?_
    wrote_ptr
    first
      | exact rfl
      | refine Equiv.ListAt.of_text (by assumption) ?_ (by decide +kernel)
        intro hl
        static_row $hw $h0 $hx hl))
