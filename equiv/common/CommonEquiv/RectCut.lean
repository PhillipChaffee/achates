import CommonEquiv.RectTurn
import Equiv.ArrayMember
import Equiv.SimPort
import Equiv.SimAvio
import Equiv.HexLen

/-!
# A rectangle less another

`mp_rect_subtract` writes up to four rectangles to its caller's array, each
built in a local of its own. `Cutting` is its memory after `n` of them;
`cut1` and the functions after it are the port's function cut at the same
places.
-/

open Achates
set_option linter.unusedVariables false
namespace Equiv.Rect
open rmpv_common.common (MpRect)
local notation "Four" => Aeneas.Std.Array MpRect 4#usize

/-- The caller's rectangle `v` is at `b1`, `o1`, the first local holds `c`,
and the array at `b`, `o` has the first `n` rectangles of `res`, whose
others are those of `r0`. Nothing else of the caller's has changed, and the
four other locals can be written. -/
structure Cutting (m : Mem) (b1 : Nat) (o1 : Int) (v : MpRect) (c : MpRect) (b : Nat) (o : Int) (n : Nat) (r0 res : Four) (M : Mem) : Prop where
  work : Work m 5 [(.obj b o, 16 * n)] M
  lt1 : b1 < m.blocks.size
  lt : b < m.blocks.size
  apart : b1 ≠ b ∨ o1 + 16 ≤ o ∨ o + 64 ≤ o1
  src : Cells M b1 o1 (full v)
  part : Cells M (m.blocks.size + 0) 0 (full c)
  room : ∀ j, 1 ≤ j → j < 5 → AccessOk M (m.blocks.size + j) 0 16 4 true
  made : ∀ k, k < n → ∀ x, res.val[k]? = some x → Cells M b (o + k * ((16 : Nat) : Int)) (full x)
  rest : ∀ k, n ≤ k → res.val[k]? = r0.val[k]?

section
variable {m M M' : Mem} {b1 b2 b n : Nat} {o1 o2 o : Int} {v w c : MpRect} {r0 res : Four} {f g : Members}

/-- The five locals, and the caller's rectangle still there to be read. -/
theorem cut_start (hv : Cells m b1 o1 (full v)) : ∃ M1 M2 M3 M4 M5,
    (Mem.alloca 16 4).run m = .ok (.obj (m.blocks.size + 0) 0, M1) ∧
    (Mem.alloca 16 4).run M1 = .ok (.obj (m.blocks.size + 1) 0, M2) ∧
    (Mem.alloca 16 4).run M2 = .ok (.obj (m.blocks.size + 2) 0, M3) ∧
    (Mem.alloca 16 4).run M3 = .ok (.obj (m.blocks.size + 3) 0, M4) ∧
    (Mem.alloca 16 4).run M4 = .ok (.obj (m.blocks.size + 4) 0, M5) ∧
    Work m 5 [(.obj b o, 16 * 0)] M5 ∧ (∀ i, i < m.blocks.size → M5.blocks[i]? = m.blocks[i]?) ∧
    (∀ j, j < 5 → AccessOk M5 (m.blocks.size + j) 0 16 4 true) := by
  have hz : 16 < Mem.allocLimit := by decide
  obtain ⟨M1, h1, w1, s1, k1, a1⟩ := Work.start (m := m) (rs := [(.obj b o, 16 * 0)]).local rfl 16 hz
  obtain ⟨M2, h2, w2, s2, k2, a2⟩ := w1.local s1 16 hz
  obtain ⟨M3, h3, w3, s3, k3, a3⟩ := w2.local s2 16 hz
  obtain ⟨M4, h4, w4, s4, k4, a4⟩ := w3.local s3 16 hz
  obtain ⟨M5, h5, w5, s5, k5, a5⟩ := w4.local s4 16 hz
  have keep : ∀ {A B : Mem} {i : Nat}, B.blocks[i]? = A.blocks[i]? → AccessOk A i 0 16 4 true → AccessOk B i 0 16 4 true :=
    fun h => (PastIn.of_eq (rs := []) h).accessOk
  refine ⟨M1, M2, M3, M4, M5, h1, h2, h3, h4, h5, w5, fun i hi => ?_, fun j hj => ?_⟩
  · rw [k5 i (by omega), k4 i (by omega), k3 i (by omega), k2 i (by omega), k1 i (by omega)]
  · match j, hj with
    | 0, _ => exact keep (k5 _ (by omega)) (keep (k4 _ (by omega)) (keep (k3 _ (by omega)) (keep (k2 _ (by omega)) a1)))
    | 1, _ => exact keep (k5 _ (by omega)) (keep (k4 _ (by omega)) (keep (k3 _ (by omega)) a2))
    | 2, _ => exact keep (k5 _ (by omega)) (keep (k4 _ (by omega)) a3)
    | 3, _ => exact keep (k5 _ (by omega)) a4
    | 4, _ => exact a5

/-- A write to one of the locals is none of the caller's. -/
theorem local_within (j : Nat) (rs : List (Ptr × Nat)) (i : Nat) (hi : i < m.blocks.size) :
    Within i [(.obj (m.blocks.size + j) 0, 16)] rs := fun _ _ r hr => by
  cases List.mem_singleton.mp hr
  exact .inl (by omega)

/-- Nothing is written yet, and the first local has the part in common. -/
theorem cut_first {M1 : Mem} (hw : Work m 5 [(.obj b o, 16 * 0)] M) (hk : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?)
    (hr : ∀ j, j < 5 → AccessOk M (m.blocks.size + j) 0 16 4 true) (hv : Cells m b1 o1 (full v)) (hb : b < m.blocks.size)
    (ha : b1 ≠ b ∨ o1 + 16 ≤ o ∨ o + 64 ≤ o1) (hS : Stored M (m.blocks.size + 0) 0 f M1)
    (hU : UnchangedIn M1 M' [(.obj (m.blocks.size + 0) 0, 16)])
    (hc : Cells M' (m.blocks.size + 0) 0 (full c)) : Cutting m b1 o1 v c b o 0 res res M' :=
  have hu := unchangedIn_trans hS.2.1 hU
  ⟨hw.write hu (local_within 0 _), hv.lt, hb, ha, (hv.kept (hk b1 hv.lt)).other hu (.inl (by have := hv.lt; omega)), hc,
    fun j h1 h5 => (PastIn.of_unchangedIn hu _).accessOk (hr j h5), fun k hk => absurd hk (Nat.not_lt_zero k), fun _ _ => rfl⟩

/-- A store to the local `j`. -/
theorem Cutting.note (h : Cutting m b1 o1 v c b o n r0 res M) {j : Nat} (hj : 1 ≤ j) (hS : Stored M (m.blocks.size + j) 0 g M') :
    Cutting m b1 o1 v c b o n r0 res M' :=
  have h1 := h.lt1
  have h2 := h.lt
  ⟨h.work.write hS.2.1 (local_within j _), h1, h2, h.apart, h.src.other hS.2.1 (.inl (by omega)),
    h.part.other hS.2.1 (.inl (by omega)), fun i h1 h5 => (PastIn.of_unchangedIn hS.2.1 _).accessOk (h.room i h1 h5),
    fun k hk x hx => (h.made k hk x hx).other hS.2.1 (.inl (by omega)), h.rest⟩

/-- One more rectangle written. -/
theorem Cutting.cut (h : Cutting m b1 o1 v c b o n r0 res M) (hn : n < 4) {res' : Four} (hr : res'.val = res.val.set n w)
    (hS : Stored M b (o + n * ((16 : Nat) : Int)) (full w) M') : Cutting m b1 o1 v c b o (n + 1) r0 res' M' := by
  have h1 := h.lt1
  have h2 := h.lt
  have h3 := h.apart
  have hmore : Work m 5 [(.obj b o, 16 * (n + 1))] M := by
    refine ⟨h.work.size, fun i hi => ?_, h.work.new⟩
    obtain ⟨blk', k1, k2, k3, k4⟩ := h.work.old i hi
    refine ⟨blk', k1, k2, k3, fun j hj => k4 j fun r hr => ?_⟩
    cases List.mem_singleton.mp hr
    have := hj _ (List.mem_singleton_self _)
    simp only [ApartAt] at this ⊢
    omega
  refine ⟨hmore.write hS.2.1 fun i _ => within_part (by omega) (by omega) i rfl, h1, h2, h3,
    h.src.other hS.2.1 (by omega), h.part.other hS.2.1 (.inl (by omega)),
    fun i h1 h5 => (PastIn.of_unchangedIn hS.2.1 _).accessOk (h.room i h1 h5), fun k hk x hx => ?_,
    fun k hk => by rw [hr, List.getElem?_set_ne (by omega)]; exact h.rest k (by omega)⟩
  rw [hr] at hx
  by_cases e : k = n
  · subst e
    have hlen : k < res.val.length := by rw [res.property]; exact hn
    rw [List.getElem?_set_self hlen] at hx
    cases hx
    exact hS.1
  · rw [List.getElem?_set_ne (Ne.symm e)] at hx
    exact (h.made k (by omega) x hx).other hS.2.1 (.inr (by omega))

theorem Cutting.done (h : Cutting m b1 o1 v c b o n r0 res M) :
    ∃ M', (Mem.popFrame [.obj (m.blocks.size + 0) 0, .obj (m.blocks.size + 1) 0, .obj (m.blocks.size + 2) 0,
        .obj (m.blocks.size + 3) 0, .obj (m.blocks.size + 4) 0]).run M = .ok ((), M') ∧
      UnchangedIn m M' [(.obj b o, 16 * n)] ∧
      ∀ k, k < n → ∀ x, res.val[k]? = some x → At M' (.obj b (o + k * ((16 : Nat) : Int))) x := by
  obtain ⟨M', h1, h2, h3⟩ := h.work.pop
  exact ⟨M', h1, h2, fun k hk x hx => ((h.made k hk x hx).kept (h3 b h.lt)).is⟩

/-- What the function leaves: `r` is the number of rectangles, the first `r`
of the array are the port's, its others are what they were on the port's side
and not written on the C side, and nothing else has changed. -/
def Pieces (m m' : Mem) (b : Nat) (o : Int) (r0 : Four) (r : Achates.I32) (y : Aeneas.Std.I32 × Four) : Prop :=
  y.1 = i32 r ∧ 0 ≤ r.toInt ∧ r.toInt ≤ 4 ∧ UnchangedIn m m' [(.obj b o, 16 * r.toInt.toNat)] ∧
    (∀ k, k < r.toInt.toNat → ∀ x, y.2.val[k]? = some x → At m' (.obj b (o + k * ((16 : Nat) : Int))) x) ∧
    ∀ k, r.toInt.toNat ≤ k → y.2.val[k]? = r0.val[k]?

theorem pieces {z : Achates.I32} {k : Aeneas.Std.Usize} (hz : z.toInt = k.val) (hk : k.val ≤ 4)
    (hU : UnchangedIn m M' [(.obj b o, 16 * k.val)])
    (hR : ∀ j, j < k.val → ∀ x, res.val[j]? = some x → At M' (.obj b (o + j * ((16 : Nat) : Int))) x)
    (hO : ∀ j, k.val ≤ j → res.val[j]? = r0.val[j]?) : Pieces m M' b o r0 z (Aeneas.Std.UScalar.hcast .I32 k, res) := by
  have hn : z.toInt.toNat = k.val := by omega
  refine ⟨?_, by omega, by omega, hn ▸ hU, hn ▸ hR, hn ▸ hO⟩
  apply Aeneas.Std.IScalar.eq_of_val_eq
  exact (Equiv.hcast_small (Nat.lt_of_le_of_lt hk (by decide))).trans hz.symm

/-- The place of the next rectangle. -/
theorem place (M : Mem) (b : Nat) (o : Int) (n : Nat) {z : Achates.I32} (hz : z.toInt = n) :
    (∃ p M', (Ptr.add (.obj b o) 16 (SInt.toInt z)).run M = .ok (p, M') ∧ p = .obj b (o + n * ((16 : Nat) : Int)) ∧ M' = M) ∨
    ∃ e, (Ptr.add (.obj b o) 16 (SInt.toInt z)).run M = .error e ∧ Undefined e := by
  rw [hz, run_add_if]
  by_cases h : AddOk M b o 16 n
  · exact .inl ⟨_, _, ite_eq_left h, rfl, rfl⟩
  · exact .inr ⟨_, ite_eq_right h, trivial⟩
end

/-! ## The port in parts -/

section
open Aeneas.Std (Usize)

/-- `w` put at `n` and `n` counted up, before `k`. -/
def adding (res : Four) (n : Usize) (w : MpRect) (k : Four → Usize → Aeneas.Std.Result (Aeneas.Std.I32 × Four)) :
    Aeneas.Std.Result (Aeneas.Std.I32 × Four) := do
  let a ← Aeneas.Std.Array.update res n w
  let n1 ← n + 1#usize
  k a n1

theorem adding_ok (res : Four) (n : Usize) (hn : n.val < 4) (w : MpRect) (k : Four → Usize → Aeneas.Std.Result (Aeneas.Std.I32 × Four)) :
    ∃ res' n', adding res n w k = k res' n' ∧ res'.val = res.val.set n.val w ∧ n'.val = n.val + 1 := by
  obtain ⟨n', h1, h2⟩ := Equiv.usize_add (a := n) (b := 1#usize) (by have : (1#usize : Usize).val = 1 := rfl; omega)
  have hl : (res.val.set n.val w).length = (4#usize : Usize).val := by rw [List.length_set]; exact res.property
  refine ⟨.from (res.val.set n.val w) hl, n', ?_, Aeneas.Std.Array.from_val _ _, h2⟩
  have hu : Aeneas.Std.Array.update res n w = .ok (.from (res.val.set n.val w) hl) := by
    have hi : n.val < res.val.length := by rw [res.property]; exact hn
    unfold Aeneas.Std.Array.update
    rw [Aeneas.Std.Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  unfold adding
  simp only [hu, h1, Aeneas.Std.bind_ok]

def cut5 (res : Four) (n : Usize) : Aeneas.Std.Result (Aeneas.Std.I32 × Four) := .ok (Aeneas.Std.UScalar.hcast .I32 n, res)

/-- No rectangle at all. -/
theorem none_eq (res : Four) : Aeneas.Std.Result.ok (0#i32, res) = cut5 res 0#usize := by
  have h : (0#i32 : Aeneas.Std.I32) = Aeneas.Std.UScalar.hcast .I32 (0#usize : Usize) :=
    Aeneas.Std.IScalar.eq_of_val_eq (Equiv.hcast_small (z := 0#usize) (by decide)).symm
  unfold cut5
  rw [← h]

def cut4 (v c : MpRect) (res : Four) (n : Usize) := if v.y1 > c.y1 then adding res n { v with y0 := c.y1 } cut5 else cut5 res n
def cut3 (v c : MpRect) (res : Four) (n : Usize) :=
  if v.x1 > c.x1 then adding res n { c with x0 := c.x1, x1 := v.x1 } (cut4 v c) else cut4 v c res n
def cut2 (v c : MpRect) (res : Four) (n : Usize) :=
  if v.x0 < c.x0 then adding res n { c with x0 := v.x0, x1 := c.x0 } (cut3 v c) else cut3 v c res n
def cut1 (v c : MpRect) (res : Four) (n : Usize) :=
  if v.y0 < c.y0 then adding res n { v with y1 := c.y0 } (cut2 v c) else cut2 v c res n

theorem subtract_eq (v w : MpRect) (res : Four) : rmpv_common.common.mp_rect_subtract v w res = (do
    let (b, c) ← rmpv_common.common.mp_rect_intersection v w
    if b then cut1 v c res 0#usize else .ok (0#i32, res)) := by
  unfold rmpv_common.common.mp_rect_subtract
  congr 1
  funext ⟨b, c⟩
  cases b
  · rfl
  unfold cut1 adding cut2 adding cut3 adding cut4 adding cut5
  simp only [port_ite_bind, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, Aeneas.Std.lift, ↓reduceIte,
    Aeneas.Std.uncurry_apply_pair]
end

end Equiv.Rect

/-- The next step of the C side, where it reads one of the rectangles of `hC`
or the local `hL` is about. -/
macro "cut_read" hC:ident hL:ident : tactic => `(tactic| first
  | rect_read (Equiv.Rect.Cutting.src $hC) (Equiv.Rect.Cutting.part $hC)
  | rect_read $hL $hL)

set_option hygiene false in
/-- A store into the local `j`, which `hL` is about, or the same local without
a value. -/
macro "cut_note" f:term:max hC:ident hL:ident : tactic => `(tactic| (
  refine Equiv.Sim.step_or $f ?_
  rintro - M hS
  replace $hC := Equiv.Rect.Cutting.note $hC (by decide) hS
  replace $hL := hS.1
  clear hS
  sim_head
  repeat cut_read $hC $hL))

set_option hygiene false in
/-- The branch of the C side that writes one more rectangle, `w`, built in
the local `j`: `hz` counts the rectangles, `hk` is the rest, and `t` is the
port's test, which is C's. -/
macro "cut_more" j:num w:term:max t:term:max : tactic => `(tactic| (
  intro hc hk
  rw [decide_eq_true_eq] at hc
  obtain ⟨res', n', h1, h2, h3⟩ := Equiv.Rect.adding_ok res n (by omega) $w _
  refine Equiv.Sim.port ((ite_eq_left ((iff_of_eq $t).mp hc)).trans h1) ?_
  obtain ⟨z', h4, h5⟩ := Equiv.Tags.count_succ hz (Nat.lt_of_le_of_lt hn (by decide))
  sim_by Equiv.run_lifted h4 _
  refine Equiv.Sim.step_or (Equiv.Rect.place _ b o n.val hz) ?_
  rintro _ _ ⟨rfl, rfl⟩
  sim_head
  obtain ⟨M8, h6, hS⟩ := Equiv.Rect.undefined_again (hC.room $j (by decide) (by decide))
  replace hC := hC.note (j := $j) (by decide) hS
  have hL := hS.1
  clear hS
  sim_by h6
  repeat cut_read hC hL
  cut_note (hL.put0 _) hC hL
  cut_note (hL.put4 _) hC hL
  cut_note (hL.put8 _) hC hL
  cut_note (hL.put12 _) hC hL
  have hq := hL.at $w ⟨rfl, rfl, rfl, rfl⟩
  sim_by Equiv.Rect.read_all hq.whole
  refine Equiv.Sim.step_or (Equiv.Rect.write_all hq) ?_
  rintro - M9 hS
  replace hC := hC.cut (by omega) h2 hS
  sim_head
  rest_is (hk z' _ _ ⟨n', res', rfl, h5.trans (by rw [h3]), by omega, h3 ▸ hC⟩)))

set_option hygiene false in
/-- The branch that writes none. -/
macro "cut_none" t:term:max : tactic => `(tactic| (
  intro hc hk
  rw [decide_eq_true_eq] at hc
  refine Equiv.Sim.port (ite_eq_right fun e => hc ((iff_of_eq $t).mpr e)) ?_
  exact hk _ _ _ ⟨n, res, rfl, hz, by omega, hC⟩))
