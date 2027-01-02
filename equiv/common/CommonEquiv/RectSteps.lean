import CommonEquiv.Rect

/-!
# Rectangles copied, and branches that join

What the functions that turn and cut a rectangle need besides the steps of
`CommonEquiv/Rect`: a rectangle built in a local and copied whole, two
branches with the same rest, and the port's function in the same parts as
the C one.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Rect

/-! ## Two branches with one rest -/

section
variable {α β γ σ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {r : Aeneas.Std.Result γ}

/-- Both branches give the value `v` and go on with `k`. -/
theorem join {p : Prop} [Decidable p] {a b : Nat → M α} {k : Nat → β → M α} (v : β)
    (ht : ∀ z, z = v → p → Sim P (fun f => k f z) m r → Sim P a m r)
    (he : ∀ z, z = v → ¬p → Sim P (fun f => k f z) m r → Sim P b m r)
    (h : Sim P (fun f => k f v) m r) : Sim P (fun f => if p then a f else b f) m r := by
  by_cases hp : p
  · simp only [ite_eq_left hp]; exact ht v rfl hp h
  · simp only [ite_eq_right hp]; exact he v rfl hp h

/-- Both branches leave what `Q` says and go on with `k`. -/
theorem meet {p : Prop} [Decidable p] {a b : Nat → M α} {k : Nat → β → M α}
    (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    (ht : p → (∀ z M r, Q z M r → Sim P (fun f => k f z) M r) → Sim P a m r)
    (he : ¬p → (∀ z M r, Q z M r → Sim P (fun f => k f z) M r) → Sim P b m r)
    (h : ∀ z M r, Q z M r → Sim P (fun f => k f z) M r) : Sim P (fun f => if p then a f else b f) m r := by
  by_cases hp : p
  · simp only [ite_eq_left hp]; exact ht hp h
  · simp only [ite_eq_right hp]; exact he hp h
end

section
variable {m M M' : Mem} {n b b' : Nat} {o o' : Int} {f : Members} {rs rs' : List (Ptr × Nat)}
  {v : rmpv_common.common.MpRect}

/-! ## A rectangle copied whole -/

theorem none_cells (h : AccessOk M b o 16 4 true) : Cells M b o fun _ => none := fun k hk =>
  ⟨Tree.addOk_slot h (by omega) (by omega), fun _ hx => by cases hx⟩

/-- A local without a value again. -/
theorem undefined_again (h : AccessOk M b 0 16 4 true) :
    ∃ M', (Mem.undefine (.obj b 0) 16).run M = .ok ((), M') ∧ Stored M b 0 (fun _ => none) M' := by
  have h1 : AccessOk M b 0 (Array.replicate 16 MByte.undef).size 1 true := by
    rw [Array.size_replicate]
    unfold AccessOk at h ⊢
    split at h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, .inl (le_refl _)⟩
    · cases h
  have hin : UnchangedIn M (wr M b 0 (Array.replicate 16 .undef)) [(.obj b 0, 16)] := by
    have := wr_in (M := M) (b := b) (o := 0) (le_refl _) (Array.replicate 16 .undef)
    rwa [Array.size_replicate] at this
  have hkeep : ∀ n al, AccessOk M b 0 n al true → AccessOk (wr M b 0 (Array.replicate 16 .undef)) b 0 n al true :=
    fun n al => (PastIn.of_unchangedIn hin b).accessOk
  exact ⟨_, (run_storeBytes_if ..).trans (ite_eq_left h1), none_cells (hkeep _ _ h), hin, wr_size .., hkeep⟩

theorem read_ok (h : AccessOk M b o n 4 true) : AccessOk M b o n 4 false := by
  unfold AccessOk at h ⊢
  split at h
  · exact ⟨h.1, h.2.1, h.2.2.1, fun e => (by cases e), h.2.2.2.2⟩
  · cases h

/-- All of a rectangle read. -/
theorem read_all (h : AccessOk M b o 16 4 false) : (Mem.loadAgg (.obj b o) 16 4).run M = .ok (⟨bytesAt M b o 16⟩, M) :=
  (run_loadAgg_if ..).trans (ite_eq_left h)

/-- A rectangle whose members can be read can be read whole. -/
theorem Cells.whole (h : Cells M b o (full v)) : AccessOk M b o 16 4 false := by
  have h0 := (h 0 (by decide)).2 _ rfl
  have h3 := (h 3 (by decide)).2 _ rfl
  obtain ⟨blk, hb, h1, h2, -, h4, -⟩ := Tree.fieldIs_blk.mp h0
  obtain ⟨blk', hb', -, -, h5, -, -⟩ := Tree.fieldIs_blk.mp h3
  rw [hb] at hb'
  cases hb'
  unfold AccessOk
  rw [hb]
  simp only [CVal.size, CVal.align] at h2 h4 h5
  refine ⟨h1, by omega, by omega, fun e => (by cases e), .inr ?_⟩
  simpa using h4

/-- A rectangle stored whole. -/
theorem write_all (h : Cells M b o (full v)) :
    (∃ u M', (Mem.storeAgg (.obj b' o') ⟨bytesAt M b o 16⟩ 4).run M = .ok (u, M') ∧ Stored M b' o' (full v) M') ∨
    ∃ e, (Mem.storeAgg (.obj b' o') ⟨bytesAt M b o 16⟩ 4).run M = .error e ∧ Undefined e := by
  have hr := h.whole
  have hsz : (bytesAt M b o 16).size = 16 := size_bytesAt_of hr
  unfold Mem.storeAgg
  rw [run_storeBytes_if]
  by_cases hacc : AccessOk M b' o' (bytesAt M b o 16).size 4 true
  · left
    have h0 := (accessOk_facts hacc).1
    have hin : UnchangedIn M (wr M b' o' (bytesAt M b o 16)) [(.obj b' o', 16)] := by
      have := wr_in (M := M) (b := b') h0 (bytesAt M b o 16)
      rwa [hsz] at this
    rw [hsz] at hacc
    have hr1 : AccessOk M b o 16 1 false := by
      unfold AccessOk at hr ⊢
      split at hr
      · exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, .inl (le_refl _)⟩
      · cases hr
    refine ⟨(), _, ite_eq_left (by rw [hsz]; exact hacc), fun k hk => ?_, hin, wr_size .., fun n al =>
      (PastIn.of_unchangedIn hin b').accessOk⟩
    have key : ∀ x, full v k = some x → FieldIs (wr M b' o' (bytesAt M b o 16)) (.obj b' o') ((4 * k : Nat) : Int) I32 x :=
      fun x hx => Tree.fieldIs_wr_copy ((h k hk).2 x hx) hacc hr1 (by omega) (by simp only [CVal.size]; omega)
        (.inr ⟨by decide, by decide, by simp only [CVal.align]; omega⟩)
    refine ⟨?_, key⟩
    match k, hk with
    | 0, _ => exact ((fieldIs_obj_iff ..).mp (key _ rfl)).1
    | 1, _ => exact ((fieldIs_obj_iff ..).mp (key _ rfl)).1
    | 2, _ => exact ((fieldIs_obj_iff ..).mp (key _ rfl)).1
    | 3, _ => exact ((fieldIs_obj_iff ..).mp (key _ rfl)).1
  · exact .inr ⟨_, ite_eq_right hacc, trivial⟩

theorem Cells.same {f g : Members} (h : Cells M b o f) (hg : ∀ k, k < 4 → g k = f k) : Cells M b o g :=
  fun k hk => ⟨(h k hk).1, fun x hx => (h k hk).2 x (by rw [← hg k hk]; exact hx)⟩

/-- A rectangle with all four members is a rectangle of the port. -/
theorem Cells.at (h : Cells M b o f) (v : rmpv_common.common.MpRect)
    (hf : f 0 = some ⟨v.x0.bv⟩ ∧ f 1 = some ⟨v.y0.bv⟩ ∧ f 2 = some ⟨v.x1.bv⟩ ∧ f 3 = some ⟨v.y1.bv⟩) :
    Cells M b o (full v) := h.same fun k hk => by
  match k, hk with
  | 0, _ => exact hf.1.symm
  | 1, _ => exact hf.2.1.symm
  | 2, _ => exact hf.2.2.1.symm
  | 3, _ => exact hf.2.2.2.symm

theorem Cells.is (h : Cells M b o (full v)) : At M (.obj b o) v :=
  h.fields ⟨rfl, rfl, rfl, rfl⟩
end

/-! ## The port -/

open rmpv_common.common (MpRect mp_rect_intersection)
local notation "J32" => Aeneas.Std.I32

/-- The larger of two, and the smaller. -/
def big (a b : J32) : J32 := if a > b then a else b
def small (a b : J32) : J32 := if a > b then b else a

theorem max_eq (a b : J32) : rmpv_common.common.max a b = .ok (big a b) := by unfold rmpv_common.common.max big; split <;> rfl
theorem min_eq (a b : J32) : rmpv_common.common.min a b = .ok (small a b) := by unfold rmpv_common.common.min small; split <;> rfl

/-- What the intersection of two rectangles is. -/
def both (v w : MpRect) : MpRect :=
  { x0 := big v.x0 w.x0, y0 := big v.y0 w.y0, x1 := small v.x1 w.x1, y1 := small v.y1 w.y1 }

theorem intersection_eq (v w : MpRect) : mp_rect_intersection v w =
    .ok (decide ((both v w).x1 > (both v w).x0) && decide ((both v w).y1 > (both v w).y0), both v w) := by
  unfold mp_rect_intersection
  simp only [max_eq, min_eq, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
  split
  · rename_i h
    rw [show decide ((both v w).x1 > (both v w).x0) = true from decide_eq_true h, Bool.true_and]
    rfl
  · rename_i h
    rw [show decide ((both v w).x1 > (both v w).x0) = false from decide_eq_false h, Bool.false_and]
    rfl

/-- A `bool` through C's `int`. -/
theorem ofBool_test (b : Bool) : (SInt.ofBool 32 b != 0) = b := by cases b <;> decide

end Equiv.Rect

open Lean Meta Elab Tactic in
/-- The goal is `h`, whose rest of the function is not known yet and is the
goal's. -/
elab "rest_is " h:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← elabTerm h none
  unless ← withAssignableSyntheticOpaque (isDefEq (← inferType e) (← g.getType)) do
    throwError "rest_is: {← inferType e} is not the goal"
  g.assign e
  replaceMainGoal []

set_option hygiene false in
/-- The end of an arm that reads the member `f` and goes on with it, where
`h` is the rest, `hc` the arm's condition and `hz` says what is read. -/
macro "rect_arm" f:term:max h:term:max hc:term:max hz:term:max : tactic => `(tactic| (
  sim_by ($f (x := z) (by
    have hc := $hc
    rw [decide_eq_true_eq] at hc
    rw [$hz:term]
    first
      | exact congrArg some (congrArg Equiv.imI32 (ite_eq_left ((Equiv.img_sgt32 _ _).mp hc)).symm)
      | exact congrArg some (congrArg Equiv.imI32 (ite_eq_right (fun e => hc ((Equiv.img_sgt32 _ _).mpr e))).symm)))
  rest_is $h))

set_option hygiene false in
/-- The next `if` of the C side, whose branches give `v` and go on with the
same rest: `ht` and `he` are the branches. -/
macro "rect_join" v:term:max " ; " t:tactic " ; " e:tactic : tactic => `(tactic| (
  apply Equiv.Rect.join $v
  case ht => intro z hz hc h; $t
  case he => intro z hz hc h; $e
  case' h => beta_reduce))

set_option hygiene false in
/-- A store into the rectangle `hC`, apart from `hD`. -/
macro "rect_put" f:term:max hC:ident hD:ident hW:ident ha:term:max : tactic => `(tactic| (
  refine Equiv.Sim.step_or ($f _) ?_
  rintro - M hS
  replace $hW := Equiv.Rect.Work.write $hW hS.2.1 fun i _ => Equiv.Within.refl i _
  replace $hD := Equiv.Rect.Cells.other $hD hS.2.1 (by omega)
  replace $hC := hS.1
  clear hS
  sim_head))
