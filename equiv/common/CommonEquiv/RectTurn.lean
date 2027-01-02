import CommonEquiv.RectSteps

/-!
# A rectangle turned

`mp_rect_rotate` swaps, copies through a local and mirrors a rectangle in
place. `Turn` is its memory between two steps; `turned` and the functions
after it are the port's function cut at the same places.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Rect

/-- The function works on the rectangle at `b`, `o`, which holds `f`, with
one local of a rectangle's size, which holds `g`. -/
structure Turn (m : Mem) (b : Nat) (o : Int) (f g : Members) (M : Mem) : Prop where
  work : Work m 1 [(.obj b o, 16)] M
  lt : b < m.blocks.size
  rect : Cells M b o f
  copy : Cells M m.blocks.size 0 g
  room : AccessOk M m.blocks.size 0 16 4 true

section
variable {m M M' : Mem} {b : Nat} {o : Int} {f g f' g' : Members}

theorem Turn.start {v : rmpv_common.common.MpRect} (h : Cells m b o (full v)) :
    ∃ M, (Mem.alloca 16 4).run m = .ok (.obj m.blocks.size 0, M) ∧ Turn m b o (full v) (fun _ => none) M := by
  obtain ⟨M, h1, h2, -, h4, h5⟩ := Work.start (rs := [(.obj b o, 16)]).local rfl 16 (by decide)
  exact ⟨M, h1, h2, h.lt, h.kept (h4 b h.lt), none_cells h5, h5⟩

theorem Turn.put (h : Turn m b o f g M) (hS : Stored M b o f' M') : Turn m b o f' g M' := by
  have hne := Nat.ne_of_gt h.lt
  exact ⟨h.work.write hS.2.1 fun i _ => Within.refl i _, h.lt, hS.1, h.copy.other hS.2.1 (.inl hne),
    (PastIn.of_unchangedIn hS.2.1 _).accessOk h.room⟩

theorem Turn.note (h : Turn m b o f g M) (hS : Stored M m.blocks.size 0 g' M') : Turn m b o f g' M' :=
  ⟨h.work.write hS.2.1 fun i hi j hj r hr => by
      cases List.mem_singleton.mp hr
      exact .inl (Nat.ne_of_lt hi), h.lt, h.rect.other hS.2.1 (.inl (Nat.ne_of_lt h.lt)), hS.1, hS.2.2.2 _ _ h.room⟩

theorem Turn.done {v : rmpv_common.common.MpRect} (h : Turn m b o (full v) g M) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0]).run M = .ok ((), M') ∧ UnchangedIn m M' [(.obj b o, 16)] ∧
      At M' (.obj b o) v := by
  obtain ⟨M', h1, h2, h3⟩ := h.work.pop
  exact ⟨M', h1, h2, (h.rect.kept (h3 b h.lt)).is⟩
end

/-! ## The port in parts -/

open rmpv_common.common (MpRect)
local notation "J32" => Aeneas.Std.I32

def flipY (h : J32) (v : MpRect) (i i1 : J32) : Aeneas.Std.Result MpRect :=
  if v.y1 < v.y0 then do
    let i2 ← h - v.y0
    let i3 ← h - v.y1
    .ok { x0 := i, y0 := i2, x1 := i1, y1 := i3 }
  else .ok { v with x0 := i, x1 := i1 }

def flipX (w h : J32) (v : MpRect) : Aeneas.Std.Result MpRect :=
  if v.x1 < v.x0 then do
    let i2 ← w - v.x0
    let i3 ← w - v.x1
    flipY h v i2 i3
  else flipY h v v.x0 v.x1

/-- A quarter turn of a rectangle. -/
def quarter (v : MpRect) : MpRect := { x0 := v.y1, y0 := v.x0, x1 := v.y0, y1 := v.x1 }

def turned (w h : J32) (v : MpRect) (rotation : J32) : Aeneas.Std.Result MpRect :=
  flipX w h (if rotation = 90#i32 then quarter v else v)

/-- Two corners swapped. -/
def halfway (v : MpRect) : MpRect := { x0 := v.x1, y0 := v.y1, x1 := v.x0, y1 := v.y0 }

theorem rotate_eq (v : MpRect) (w h rotation : J32) : rmpv_common.common.mp_rect_rotate v w h rotation = (do
    let rotation1 ← rotation % 360#i32
    if rotation1 ≥ 180#i32 then do
      let rotation3 ← rotation1 - 180#i32
      turned w h (halfway v) rotation3
    else turned w h v rotation1) := by
  unfold rmpv_common.common.mp_rect_rotate
  congr 1
  funext rotation1
  simp only [port_ite_bind, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
  split
  · congr 1
    funext rotation3
    show (if rotation3 = 90#i32 then _ else _) = flipX w h (if rotation3 = 90#i32 then _ else _)
    by_cases h9 : rotation3 = 90#i32
    · rw [ite_eq_left h9, ite_eq_left h9]; rfl
    · rw [ite_eq_right h9, ite_eq_right h9]; rfl
  · show (if rotation1 = 90#i32 then _ else _) = flipX w h (if rotation1 = 90#i32 then _ else _)
    by_cases h9 : rotation1 = 90#i32
    · rw [ite_eq_left h9, ite_eq_left h9]; rfl
    · rw [ite_eq_right h9, ite_eq_right h9]; rfl

/-- `a % b` of C and of the port, for a `b` above zero. -/
theorem i32_rem {a b c : Achates.I32} (hb : 0 < b.toInt) (h : SInt.rem a b = .ok c) :
    (i32 a % i32 b : Aeneas.Std.Result J32) = .ok (i32 c) := by
  unfold SInt.rem at h
  rw [ite_eq_right (by omega), ite_eq_right (fun hx => absurd hx.2 (by omega))] at h
  cases h
  show Aeneas.Std.IScalar.rem _ _ = _
  unfold Aeneas.Std.IScalar.rem
  have hv : (i32 b).val ≠ 0 := show b.bv.toInt ≠ 0 from Int.ne_of_gt hb
  rw [ite_eq_left (by simpa using hv)]
  congr 1
  apply Aeneas.Std.IScalar.eq_of_val_eq
  show (BitVec.srem a.bv b.bv).toInt = (BitVec.ofInt 32 (Int.tmod a.bv.toInt b.bv.toInt)).toInt
  have hb' : 0 < b.bv.toInt := hb
  have h0 := Int.tmod_lt_of_pos a.bv.toInt hb'
  have h1 := Int.lt_tmod_of_pos a.bv.toInt hb'
  have h2 := BitVec.toInt_lt (x := b.bv)
  have h3 := BitVec.le_toInt (x := b.bv)
  rw [BitVec.toInt_srem, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

end Equiv.Rect

/-- The next step of the C side, where it reads the rectangle or the local of
`h`. -/
macro "turn_read" h:term:max : tactic => `(tactic| rect_read (Equiv.Rect.Turn.rect $h) (Equiv.Rect.Turn.copy $h))

set_option hygiene false in
/-- A store into the rectangle (`put`) or the local (`note`) of `hT`. -/
macro "turn_store" f:term:max step:ident hT:ident : tactic => `(tactic| (
  refine Equiv.Sim.step_or $f ?_
  rintro - M hS
  replace $hT := $step $hT hS
  clear hS
  sim_head))
