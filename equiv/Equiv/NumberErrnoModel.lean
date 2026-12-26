import Equiv.NumberErrno
import Equiv.TreeBuild
import Equiv.Chain

/-!
# The contracts of `strtoll`, `strtod` and `errno` hold together

Theorems about `json_parse` assume `Equiv.Contract.strtoll`,
`Equiv.Contract.errnoWord` and `Equiv.Contract.numberErrno` of `strtoll`
and of `strtod`. A theorem under contracts that no functions meet says
nothing. `numberErrno_together` gives functions that meet all four at once
and return wherever the port's do. The number's function has no word of its
own to keep `errno` in, so it leaves a dead block that says whether the
number was out of range, and `__errno_location ()` reads that block.
-/

open Achates
namespace Equiv.Contract
open Equiv.Tree Equiv.Chain

/-- The dead block that the model of a number's function leaves behind, for the
model of `__errno_location ()`: whether the number was out of range. -/
private def mark (late : Bool) : Block :=
  { data := #[.byte (if late then 1 else 0)], align := 1, live := false, kind := .static }

private def pushed (m : Mem) (late : Bool) : Mem := { m with blocks := m.blocks.push (mark late) }

private theorem pushed_unchanged (m : Mem) (late : Bool) : Unchanged m (pushed m late) := by
  refine ⟨by simp [pushed], fun i h => ?_, fun i h h' => ?_⟩
  · simp [pushed, Array.getElem?_push, h, Nat.ne_of_lt h]
  · have : i = m.blocks.size := by simp [pushed] at h; omega
    subst this
    simp [pushed, mark]

open Classical in
/-- A model of a number's function: where `p` holds a string that `g` takes, the
port's number; the end pointer stored where `st` says; the mark left. -/
private noncomputable def numberOf {α S : Type} [Inhabited α] (R : α → S → Prop)
    (consumed : S → Aeneas.Std.Usize) (erange : S → Bool)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result S) (st : Prop) (p ep : Ptr) : M α :=
  fun m =>
    if h : ∃ s, IsCStr m p s then
      if h : ∃ y, g h.choose = .ok y then
        let y := h.choose
        let a := if h : ∃ a, R a y then h.choose else default
        let m1 := match ep with
          | .obj b o => if st then wr m b o (CVal.encode (found p (some (consumed y)))) else m
          | _ => m
        .ok (a, pushed m1 (erange y))
      else .error (.ub "")
    else .error (.ub "")

open Classical in
/-- The model of `__errno_location ()`: `errno`'s word takes its value where
the last block is a mark that says so. -/
private noncomputable def locOf (e : Ptr) : M Ptr := fun m =>
  match e with
  | .obj b o =>
    if m.blocks.back? = some (mark true) ∧ AccessOk m b o 4 4 true then
      .ok (e, wr m b o (CVal.encode (34 : I32)))
    else .ok (e, m)
  | _ => .ok (e, m)

private theorem errnoWord_locOf (e : Ptr) : errnoWord e (locOf e) := by
  intro m
  cases e with
  | obj b o =>
    unfold locOf
    simp only [StateT.run]
    split
    · exact ⟨_, rfl, unchangedIn_wr_of (unchangedIn_refl m _)
        (.inl ⟨rfl, Int.le_refl _, by rw [CStr.size_encode_sint]⟩)⟩
    · exact ⟨_, rfl, unchangedIn_refl m _⟩
  | null => exact ⟨_, rfl, unchangedIn_refl m _⟩
  | fn _ => exact ⟨_, rfl, unchangedIn_refl m _⟩
  | addr _ => exact ⟨_, rfl, unchangedIn_refl m _⟩

variable {α S : Type} [Inhabited α] {R : α → S → Prop} {consumed : S → Aeneas.Std.Usize}
  {erange : S → Bool} {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result S} {st : Prop}

open Classical in
private theorem numberOf_run
    (hg : ∀ m p s s', IsCStr m p s → IsCStr m p s' → g s = g s') (hR : ∀ y, ∃ a, R a y)
    {m : Mem} {p : Ptr} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hs : IsCStr m p s) :
    (∀ y, g s = .ok y → ∃ a, R a y ∧ (numberOf R consumed erange g st p (.obj b o)).run m =
      .ok (a, pushed (if st then wr m b o (CVal.encode (found p (some (consumed y)))) else m)
        (erange y))) ∧
    ((∀ y, g s ≠ .ok y) → (numberOf R consumed erange g st p (.obj b o)).run m =
      .error (.ub "")) := by
  have hex : ∃ s, IsCStr m p s := ⟨s, hs⟩
  have he : g hex.choose = g s := hg m p _ _ hex.choose_spec hs
  constructor
  · intro y hy
    have hey : ∃ y, g hex.choose = .ok y := ⟨y, he.trans hy⟩
    have hc : hey.choose = y := by
      have h1 := hey.choose_spec
      have h2 := (he.trans hy).symm.trans h1
      simpa using h2.symm
    refine ⟨(hR y).choose, (hR y).choose_spec, ?_⟩
    simp only [numberOf, StateT.run, dif_pos hex, dif_pos hey, hc, dif_pos (hR y)]
  · intro hy
    simp only [numberOf, StateT.run, dif_pos hex]
    rw [dif_neg]
    rintro ⟨y, h⟩
    exact hy y (he.symm.trans h)

private theorem frame_store (m : Mem) (b : Nat) (o : Int) (q : Ptr) :
    UnchangedIn m (wr m b o (CVal.encode q)) [(.obj b o, 8)] :=
  unchangedIn_wr_of (unchangedIn_refl m _)
    (.inl ⟨rfl, Int.le_refl _, by rw [CStr.size_encode_ptr]⟩)

private theorem holds_store {m : Mem} {b : Nat} {o : Int} (h : AccessOk m b o 8 8 true) {q : Ptr}
    (hq : ∃ b o, q = .obj b o) : FieldIs (wr m b o (CVal.encode q)) (.obj b o) 0 Ptr q :=
  fieldIs_wr_encode h rfl (by simp) (Int.le_refl _) (by simp [CVal.size])
    (.inr ⟨by decide, by simp [CVal.align], by simp⟩) (CStr.size_encode_ptr _)
    (by
      obtain ⟨b, o, rfl⟩ := hq
      exact Loop.decode_encode_obj b o)

private theorem found_obj {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m p s) (i : Aeneas.Std.Usize) : ∃ b o, found p (some i) = .obj b o := by
  obtain ⟨b, o, _, rfl, -⟩ := h
  exact ⟨_, _, rfl⟩

/-- The model of the number's function and that of `__errno_location ()` meet
the contract of the two calls. -/
private theorem numberErrno_numberOf (e : Ptr)
    (hg : ∀ m p s s', IsCStr m p s → IsCStr m p s' → g s = g s') (hR : ∀ y, ∃ a, R a y)
    (hle : ∀ s y, g s = .ok y → (consumed y).val ≤ s.length) :
    numberErrno R consumed erange e (numberOf R consumed erange g True) (locOf e) g := by
  intro m p ep s hp hep hew h1 h2 h3 h0
  obtain ⟨b, o, rfl, hb⟩ := hep
  obtain ⟨be, oe, rfl, hbe⟩ := hew
  refine ⟨0, fun _ _ => ?_⟩
  obtain ⟨hok, hno⟩ := numberOf_run (st := True) (consumed := consumed) (erange := erange) hg hR
    (b := b) (o := o) hp
  by_cases hy : ∃ y, g s = .ok y
  · obtain ⟨y, hy⟩ := hy
    obtain ⟨a, ha, hrun⟩ := hok y hy
    simp only [if_true] at hrun
    generalize hq : found p (some (consumed y)) = q at hrun
    have hU : UnchangedIn m (pushed (wr m b o (CVal.encode q)) (erange y)) [(.obj b o, 8)] :=
      unchangedIn_unchanged (frame_store m b o q) (pushed_unchanged _ _)
    have hF : FieldIs (pushed (wr m b o (CVal.encode q)) (erange y)) (.obj b o) 0 Ptr q :=
      fieldIs_push _ (holds_store hb (hq ▸ found_obj hp _))
    have hE := accessOk_past hU hbe
    have hE0 : FieldIs (pushed (wr m b o (CVal.encode q)) (erange y)) (.obj be oe) 0 I32 0 :=
      fieldIs_past hU (n := 4) (fun r hr => by
        rw [List.mem_singleton.mp hr]
        simp only [ApartAt] at h1 ⊢
        omega) (Int.le_refl _) (by simp [CVal.size]) h0
    have hlast : (pushed (wr m b o (CVal.encode q)) (erange y)).blocks.back? =
        some (mark (erange y)) := by simp [pushed]
    generalize pushed (wr m b o (CVal.encode q)) (erange y) = M at *
    left
    cases her : erange y with
    | false =>
      refine ⟨(a, .obj be oe), M, ?_, y, hy, ?_, ha, rfl, hle s y hy, hq ▸ hF, 0, hE0,
        by simp [her]⟩
      · have : (locOf (.obj be oe)).run M = .ok (.obj be oe, M) := by
          simp only [locOf, StateT.run, hlast, her]
          rw [if_neg]
          rintro ⟨h, -⟩
          rw [hlast, her] at h
          simp [mark] at h
        rw [StateT.run_bind, hrun, except_bind_ok, StateT.run_bind, this]
        rfl
      · exact unchangedIn_mono hU (fun r hr => by simp at hr ⊢; exact .inl hr)
    | true =>
      refine ⟨(a, .obj be oe), wr M be oe (CVal.encode (34 : I32)), ?_, y, hy, ?_, ha, rfl,
        hle s y hy, ?_, 34, ?_, by simp only [her, iff_true]; decide⟩
      · have : (locOf (.obj be oe)).run M =
            .ok (.obj be oe, wr M be oe (CVal.encode (34 : I32))) := by
          simp only [locOf, StateT.run, hlast, her]
          rw [if_pos ⟨trivial, hE⟩]
        rw [StateT.run_bind, hrun, except_bind_ok, StateT.run_bind, this]
        rfl
      · exact unchangedIn_wr_of (unchangedIn_mono hU (fun r hr => by simp at hr ⊢; exact .inl hr))
          (.inr (.inl ⟨rfl, Int.le_refl _, by rw [CStr.size_encode_sint]⟩))
      · rw [hq]
        refine fieldIs_wr_apart hF ?_
        rw [CStr.size_encode_sint]
        simp only [ApartAt, CVal.size] at h1 ⊢
        omega
      · exact fieldIs_wr_encode hE rfl (by simp) (Int.le_refl _) (by simp [CVal.size])
          (.inr ⟨by decide, by simp [CVal.align], by simp⟩)
          (by simp [CStr.size_encode_sint, CVal.size])
          (Loop.decode_encode_sint (by decide) _)
  · right; left
    refine ⟨.ub "", ?_, trivial⟩
    rw [StateT.run_bind, hno (fun y h => hy ⟨y, h⟩)]
    rfl

/-- The contracts of `strtoll`, which says that it writes `*endptr` alone,
and those of `errno` after `strtoll` and after `strtod`, about one `errno`
word, hold together, of functions that return wherever the port's do. Of the
port's two functions it takes that they read a string up to its first NUL
and that the bytes a number takes are the string's. -/
theorem numberErrno_together {S T : Type} (value : S → Aeneas.Std.I64)
    (consumed : S → Aeneas.Std.Usize) (erange : S → Bool)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → Aeneas.Std.Result S)
    (hg : ∀ base m p s s', IsCStr m p s → IsCStr m p s' → g s base = g s' base)
    (hle : ∀ s y, g s 0#i32 = .ok y → (consumed y).val ≤ s.length)
    {β : Type} [Inhabited β] (R : β → T → Prop) (hR : ∀ y, ∃ a, R a y)
    (consumed' : T → Aeneas.Std.Usize) (erange' : T → Bool)
    (g' : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result T)
    (hg' : ∀ m p s s', IsCStr m p s → IsCStr m p s' → g' s = g' s')
    (hle' : ∀ s y, g' s = .ok y → (consumed' y).val ≤ s.length) (e : Ptr) :
    ∃ (f : Ptr → Ptr → I32 → M I64) (f' : Ptr → Ptr → M β) (loc : M Ptr),
      errnoWord e loc ∧ strtoll value consumed f g ∧
      numberErrno (fun a y => value y = ⟨a.bv⟩) consumed erange e (fun p ep => f p ep 0) loc
        (fun s => g s 0#i32) ∧
      numberErrno R consumed' erange' e f' loc g' ∧
      (∀ m p b o base s y, IsCStr m p s → g s (i32 base) = .ok y →
        ∃ r, (f p (.obj b o) base).run m = .ok r) ∧
      ∀ m p b o s y, IsCStr m p s → g' s = .ok y → ∃ r, (f' p (.obj b o)).run m = .ok r := by
  have hV : ∀ y : S, ∃ a : I64, value y = ⟨a.bv⟩ := fun y => ⟨⟨(value y).bv⟩, rfl⟩
  refine ⟨fun p ep base => numberOf (fun (a : I64) y => value y = ⟨a.bv⟩) consumed erange
      (fun s => g s (i32 base)) (BaseOk base) p ep,
    numberOf R consumed' erange' g' True, locOf e, errnoWord_locOf e, ?_, ?_,
    numberErrno_numberOf e hg' hR hle', ?_, ?_⟩
  · rintro m p _ base s hp ⟨b, o, rfl, hb⟩
    refine ⟨0, fun _ _ => ?_⟩
    obtain ⟨hok, hno⟩ := numberOf_run (st := BaseOk base) (consumed := consumed) (erange := erange)
      (hg (i32 base)) hV (b := b) (o := o) hp
    by_cases hy : ∃ y, g s (i32 base) = .ok y
    · obtain ⟨y, hy⟩ := hy
      obtain ⟨a, ha, hrun⟩ := hok y hy
      refine .inl ⟨a, _, hrun, y, hy, ?_, ha, fun h => ?_, fun h => ?_⟩
      · split
        · exact unchangedIn_unchanged (frame_store m b o _) (pushed_unchanged _ _)
        · exact unchangedIn_unchanged (unchangedIn_refl m _) (pushed_unchanged _ _)
      · rw [if_pos h]
        exact fieldIs_push _ (holds_store hb (found_obj hp _))
      · rw [if_neg h]
        exact pushed_unchanged _ _
    · exact .inr (.inl ⟨.ub "", hno fun y h => hy ⟨y, h⟩, trivial⟩)
  · have h0 : BaseOk 0 := .inl rfl
    have := numberErrno_numberOf (R := fun (a : I64) y => value y = ⟨a.bv⟩) (consumed := consumed)
      (erange := erange) (g := fun s => g s 0#i32) e (hg 0#i32) hV hle
    have hz : i32 0 = 0#i32 := rfl
    simpa only [eq_true h0, hz] using this
  · intro m p b o base s y hp hy
    obtain ⟨a, -, h⟩ := (numberOf_run (st := BaseOk base) (consumed := consumed)
      (erange := erange) (hg (i32 base)) hV (b := b) (o := o) hp).1 y hy
    exact ⟨_, h⟩
  · intro m p b o s y hp hy
    obtain ⟨a, -, h⟩ := (numberOf_run (st := True) (consumed := consumed') (erange := erange')
      hg' hR (b := b) (o := o) hp).1 y hy
    exact ⟨_, h⟩

end Equiv.Contract
