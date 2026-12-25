import Equiv.SimRegrow
import Equiv.SimFill
import Equiv.LocalCStrView
import Lean

/-!
# An escape taken off a `bstr` and appended to a talloc buffer

`mp_parse_escape (talloc_ctx, dst, code)` reads an escape at the start of
`*code`, appends the bytes it stands for to the buffer of `*dst`, and
moves `*code` past it. Its world is `Regrow` (`Equiv/SimRegrow.lean`).

The port's side is followed first. The statement's hypothesis that the
port returns a vector within the bound (`h_<dst>_room`) names what the
port returned, and the script takes that equation apart as the C side
goes: at a test, by the branch the C side took (`Sim.ite` and a lemma that
relates the two conditions); at a call, by the equation of the port's
call (`bind_ok_inv`), which is also what the callee's theorem needs to
know that the port's call returned (`Sim.call_ok`). So the C side steps
alone, and at the end the port's result is a term the state's world was
built for.
-/

namespace Equiv
open Achates

/-! ## The port's side, from its result -/

theorem ok_inj {α : Type} {a b : α} (h : (Aeneas.Std.Result.ok a) = .ok b) : a = b := by
  simp only [Aeneas.Std.Result.ok.injEq] at h
  exact h

/-- `sim_port` for the port's equation `h` in place of the goal. -/
macro "sim_port_at" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp -failIfUnchanged only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.result_bind_ok,
      Aeneas.Std.uncurry_apply_pair, Aeneas.Std.core.slice.Slice.is_empty, decide_eq_true_eq,
      Aeneas.Std.bind_assoc, Equiv.port_ite_bind, $xs,*] at $h:ident)

/-! ## Tests -/

/-- `s.len < 1`. -/
theorem len_empty_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    decide (UInt.ofNat 64 s.length < SInt.toU 64 (1 : I32)) = true ↔ s.length = 0 := by
  rw [decide_eq_true_iff]
  show (UInt.ofNat 64 s.length).toNat < (SInt.toU 64 (1 : I32)).toNat ↔ _
  rw [uint64_toNat (length_lt s)]
  have : (SInt.toU 64 (1 : I32)).toNat = 1 := by decide
  omega

/-- `s.len >= c` for a constant `c`. -/
theorem len_ge_test {s : Aeneas.Std.Slice Aeneas.Std.U8} {c : I32} {u : Aeneas.Std.Usize}
    (h : (SInt.toU 64 c).toNat = u.val) :
    decide (UInt.ofNat 64 s.length ≥ SInt.toU 64 c) = true ↔ Aeneas.Std.Slice.len s ≥ u := by
  rw [decide_eq_true_iff]
  show (SInt.toU 64 c).toNat ≤ (UInt.ofNat 64 s.length).toNat ↔ u.val ≤ (Aeneas.Std.Slice.len s).val
  rw [uint64_toNat (length_lt s), h, Loop.slice_len_val]

/-- A byte of a view against a character constant. -/
theorem byte_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    (UInt.toS 32 (Loop.cU8 x) == c) = decide (x = u) := by
  rw [c_sbeq, c_utoS, h]
  show decide (x.bv.setWidth 32 = u.bv.setWidth 32) = decide (x = u)
  congr 1
  refine propext ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  apply Aeneas.Std.UScalar.eq_of_val_eq
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_setWidth] at h2
  have hx := x.bv.isLt
  have hu := u.bv.isLt
  show x.bv.toNat = u.bv.toNat
  omega

/-- A local `char` against 0, as the port's byte against 0. -/
theorem char_ne_test {c : I8} {u : Aeneas.Std.U8} (h : u.bv = c.bv) :
    (c != 0) = (u != 0#u8) := by
  rw [c_sbne, r_ubne]
  show (!decide (c.bv = 0#8)) = !decide (u.bv = 0#8)
  rw [h]

/-- A byte of a view against a character constant, by `!=`. -/
theorem byte_ne_test (x u : Aeneas.Std.U8) (c : I32) (h : c.bv = u.bv.setWidth 32) :
    (UInt.toS 32 (Loop.cU8 x) != c) = (x != u) := by
  rw [bne, byte_test x u c h, bne, r_ubeq]
  congr 2
  exact r_ueq x u

/-- `if (s.len)`. -/
theorem slice_ne_test (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    (UInt.ofNat 64 s.length != 0) = true ↔ ¬ s.length = 0 := by
  rw [uint64_eq_zero (length_lt s)]
  simp

/-- Tests of a `uint32_t` against a constant, where the port has the value
as `c`. -/
theorem u32_gt_test {a : U32} {c : Aeneas.Std.U32} (hc : u32 a = c) (k : I32) (K : Aeneas.Std.U32)
    (h : (SInt.toU 32 k).bv = K.bv) : decide (a > SInt.toU 32 k) = true ↔ c > K := by
  subst hc
  rw [decide_eq_true_iff, c_ugt, r_ugt, h]
  rfl

theorem u32_ge_test {a : U32} {c : Aeneas.Std.U32} (hc : u32 a = c) (k : I32) (K : Aeneas.Std.U32)
    (h : (SInt.toU 32 k).bv = K.bv) : decide (a ≥ SInt.toU 32 k) = true ↔ c ≥ K := by
  subst hc
  rw [decide_eq_true_iff, c_uge, r_uge, h]
  rfl

theorem u32_le_test {a : U32} {c : Aeneas.Std.U32} (hc : u32 a = c) (k : I32) (K : Aeneas.Std.U32)
    (h : (SInt.toU 32 k).bv = K.bv) : decide (a ≤ SInt.toU 32 k) = true ↔ c ≤ K := by
  subst hc
  rw [decide_eq_true_iff, c_ule, r_ule, h]
  rfl

theorem u32_lt_test {a : U32} {c : Aeneas.Std.U32} (hc : u32 a = c) (k : I32) (K : Aeneas.Std.U32)
    (h : (SInt.toU 32 k).bv = K.bv) : decide (a < SInt.toU 32 k) = true ↔ c < K := by
  subst hc
  rw [decide_eq_true_iff, c_ult, r_ult, h]
  rfl

/-- Tests the C side joins with `||`, `&&` and `!`. -/
theorem or_test {a b : Bool} {p q : Prop} (ha : a = true ↔ p) (hb : b = true ↔ q) :
    (a || b) = true ↔ p ∨ q := by
  rw [Bool.or_eq_true, ha, hb]

theorem and_test {a b : Bool} {p q : Prop} (ha : a = true ↔ p) (hb : b = true ↔ q) :
    (a && b) = true ↔ p ∧ q := by
  rw [Bool.and_eq_true, ha, hb]

theorem not_test {a : Bool} {p : Prop} (ha : a = true ↔ p) : (!a) = true ↔ ¬p := by
  rw [Bool.not_eq_true', ← ha]
  cases a <;> simp

/-! ## The port's tests, merged

The port nests tests where the C side has one test of an `&&` or an `||`,
and repeats the branch they share. -/

theorem ite_and_same {α : Sort _} {p q : Prop} [Decidable p] [Decidable q] {a b : α} :
    (if p then (if q then a else b) else b) = if p ∧ q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_or_same {α : Sort _} {p q : Prop} [Decidable p] [Decidable q] {a b : α} :
    (if p then (if q then a else b) else a) = if ¬p ∨ q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_or {α : Sort _} {p q : Prop} [Decidable p] [Decidable q] {a b : α} :
    (if p then a else if q then a else b) = if p ∨ q then a else b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-! ## Casts -/

/-- `(uint32_t)` of a `long long`. -/
theorem hcast_u32 (t : I64) :
    Aeneas.Std.IScalar.hcast .U32 (i64 t) = u32 (SInt.toU 32 t) := rfl

/-- `(char)` of a `long long`, as the port's byte. -/
theorem hcast_char (t : I64) :
    (Aeneas.Std.IScalar.hcast .U8 (i64 t)).bv = (SInt.toS 8 t).bv := rfl

/-- The byte that a `switch` on a byte found: the `case` constant. -/
theorem byte_is {x : Aeneas.Std.U8} {c : I32} (h : (UInt.toS 32 (Loop.cU8 x) == c) = true) :
    x = ⟨c.bv.setWidth 8⟩ := by
  rw [c_sbeq, c_utoS, decide_eq_true_iff] at h
  apply Aeneas.Std.UScalar.eq_of_val_eq
  show x.bv.toNat = (c.bv.setWidth 8).toNat
  rw [← h]
  show x.bv.toNat = ((x.bv.setWidth 32).setWidth 8).toNat
  simp only [BitVec.toNat_setWidth]
  have hx := x.bv.isLt
  omega

/-! ## A `switch` that sets a local `char` -/

/-- The C side's `switch` on a byte `x` that stores a `char` in local `j`,
where the port calls a function `g` on the byte (`_hy`, the port's
equation, names both): what holds after it. -/
theorem Sim.cut_char {W : Mem → Prop} {k j : Nat} {fr : List Slot} {M : Mem} {α β γ δ ε : Type}
    {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
    {c : Nat → Achates.M β} {kc : Nat → β → Achates.M α} (_hS : St W k fr M) {x : δ}
    {g : δ → Aeneas.Std.Result Aeneas.Std.U8} {kp : Aeneas.Std.U8 → Aeneas.Std.Result ε}
    {y : Aeneas.Std.Result ε} (_hy : Aeneas.Std.bind (g x) kp = y)
    (h : Sim (fun _ M' _ => ∃ (cv : I8) (u : Aeneas.Std.U8),
      St W k (fr.set j (valS I8 (some cv))) M' ∧ g x = .ok u ∧ u.bv = cv.bv) c M r)
    (hk : ∀ a M' (cv : I8) (u : Aeneas.Std.U8), St W k (fr.set j (valS I8 (some cv))) M' →
      g x = .ok u → u.bv = cv.bv → Sim P (fun f => kc f a) M' r) :
    Sim P (fun f => c f >>= kc f) M r :=
  Sim.cut h fun a M' ⟨cv, u, h1, h2, h3⟩ => hk a M' cv u h1 h2 h3

open Lean Elab Tactic Meta in
/-- The port's function at the head of the left side of the equation `h`,
or of the goal, by its body. -/
elab "sim_port_open" h:(ppSpace colGt ident)? : tactic => withMainContext do
  let t ← match h with
    | some h => do instantiateMVars (← inferType (← elabTerm h none))
    | none => do instantiateMVars (← (← getMainGoal).getType)
  let some (_, lhs, _) := t.eq? | throwError "sim_port_open: not an equation{indentExpr t}"
  let some f := lhs.getAppFn.constName? |
    throwError "sim_port_open: no function at the head of{indentExpr lhs}"
  let f := mkIdent f
  match h with
  | some h => evalTactic (← `(tactic| unfold $f:ident at $h:ident))
  | none => evalTactic (← `(tactic| unfold $f:ident))

theorem bool_iff {a b : Bool} (h : a = b) : a = true ↔ b = true := by rw [h]

/-- What a failed test of `s.len < u` leaves. -/
theorem len_not_lt {s : Aeneas.Std.Slice Aeneas.Std.U8} {u : Aeneas.Std.Usize} {k : Nat}
    (h : ¬ Aeneas.Std.Slice.len s < u) (hk : u.val = k) : k ≤ s.val.length := by
  have h1 : ¬ (Aeneas.Std.Slice.len s).val < u.val := h
  rw [Loop.slice_len_val, hk] at h1
  omega

/-- What a passed test of `s.len >= u` leaves. -/
theorem len_ge {s : Aeneas.Std.Slice Aeneas.Std.U8} {u : Aeneas.Std.Usize} {k : Nat}
    (h : Aeneas.Std.Slice.len s ≥ u) (hk : u.val = k) : k ≤ s.val.length := by
  have h1 : u.val ≤ (Aeneas.Std.Slice.len s).val := h
  rw [Loop.slice_len_val, hk] at h1
  exact h1

/-- `p[i]` of a view, for an index that is a number. -/
theorem St.load_byte_at {W : Mem → Prop} {m : Mem} [Quiet W m] {k : Nat} {fr : List Slot} {M : Mem}
    (hS : St W k fr M) {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (hr : Region m (.obj b o) bs) (i : Nat) (hi : i < bs.length) :
    (Mem.load U8 (.obj b (o + (i : Int)))).run M = .ok (Loop.cU8 bs[i], M) := by
  have h := hS.load_byte hr (i := (i : Int)) (Int.natCast_nonneg i) (by simpa using hi)
  simpa only [Int.toNat_natCast] using h

/-! ## The port's arithmetic that returned -/

open Aeneas.Std in
theorem uadd_bv {ty} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = .ok z) :
    z.bv = x.bv + y.bv := by
  have h' := @UScalar.add_equiv ty x y
  rw [h, Result.match.ok] at h'
  exact h'.2.2

open Aeneas.Std in
theorem usub_bv {ty} {x y z : UScalar ty} (h : (x - y : Result (UScalar ty)) = .ok z) :
    z.bv = x.bv - y.bv := by
  have h' := @UScalar.sub_equiv ty x y
  rw [h, Result.match.ok] at h'
  exact h'.2.2

open Aeneas.Std in
theorem uadd_val {ty} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have h' := @UScalar.add_equiv ty x y
  rw [h, Result.match.ok] at h'
  exact h'.2.1

/-- A checked sum of two `int` constants that returned, as C's constant. -/
theorem i32_sum {a b c : Aeneas.Std.I32}
    (h : (a + b : Aeneas.Std.Result Aeneas.Std.I32) = .ok c) (k : I32)
    (hk : (i32 k).val = a.val + b.val) : c = i32 k :=
  Aeneas.Std.IScalar.eq_of_val_eq ((iadd_ok h).trans hk.symm)

/-- A checked sum of two `usize` constants that returned. -/
theorem usize_sum {a b c : Aeneas.Std.Usize}
    (h : (a + b : Aeneas.Std.Result Aeneas.Std.Usize) = .ok c) : c.val = a.val + b.val :=
  uadd_val h

/-- The code point of a surrogate pair: C's unsigned arithmetic gives what
the port's checked arithmetic returned. `cc` is the high surrogate and
`cc2` the low one. -/
theorem surrogate_join {cc cc2 : Achates.U32} {cp cp2 i5 i6 i7 i8 c1 : Aeneas.Std.U32}
    (hc : u32 cc = cp) (hc2 : u32 cc2 = cp2)
    (h5 : (cp - 55296#u32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok i5)
    (h6 : (i5 <<< 10#i32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok i6)
    (h7 : (i6 + 65536#u32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok i7)
    (h8 : (cp2 - 56320#u32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok i8)
    (h1 : (i7 + i8 : Aeneas.Std.Result Aeneas.Std.U32) = .ok c1) :
    UInt.shl (cc - SInt.toU 32 (55296 : I32)) (SInt.toInt (10 : I32)) = .ok ⟨i6.bv⟩ ∧
      c1 = u32 ((⟨i6.bv⟩ : Achates.U32) + SInt.toU 32 (65536 : I32) +
        (cc2 - SInt.toU 32 (56320 : I32))) := by
  subst hc hc2
  have e5 : i5.bv = cc.bv - 55296#32 := usub_bv h5
  have e6 : i6.bv = i5.bv <<< 10 := by
    have h : (i5 <<< 10#i32 : Aeneas.Std.Result Aeneas.Std.U32) = .ok ⟨i5.bv <<< 10⟩ := rfl
    rw [h] at h6
    exact (congrArg Aeneas.Std.UScalar.bv (ok_inj h6)).symm
  have e7 : i7.bv = i6.bv + 65536#32 := uadd_bv h7
  have e8 : i8.bv = cc2.bv - 56320#32 := usub_bv h8
  have e1 : c1.bv = i7.bv + i8.bv := uadd_bv h1
  refine ⟨?_, ?_⟩
  · unfold UInt.shl
    rw [ite_eq_right (by decide)]
    show Except.ok (⟨(cc.bv - 55296#32) <<< 10⟩ : Achates.U32) = .ok ⟨i6.bv⟩
    rw [e6, e5]
  · rw [r_ueq]
    exact e1.trans (by rw [e7, e8]; rfl)

/-! ## The view C makes of a local `char` -/

/-- `(bstr){&c, 1}` for a local `char` that holds the byte `u`: the port's
one-byte array as a slice. -/
theorem isBstr_char {M : Mem} {a : Agg} {p : Ptr} {u : Aeneas.Std.U8}
    {h1 : [u].length = (1#usize : Aeneas.Std.Usize).val}
    (hs : a.bytes.size = 16) (hp : Agg.get Ptr a 0 = .ok p)
    (hn : Agg.get U64 a 8 = .ok (SInt.toU 64 (1 : I32))) (hr : Region M p [u]) :
    IsBstr M a (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [u] h1)) :=
  ⟨hs, p, hp, hn, hr⟩

/-- The one-byte slice is below the bound a callee asks of what it
appends. -/
theorem char_slice_small {u : Aeneas.Std.U8} {h1 : [u].length = (1#usize : Aeneas.Std.Usize).val} :
    (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [u] h1)).length < allocBound := by
  show (1 : Nat) < allocBound
  decide

/-- A view of a local is apart from the buffer and from the `struct bstr`
that holds it. -/
theorem St.local_apart {m mb M : Mem} {n rb : Nat} {ro : Int} {p q q' : Ptr}
    {v : List Aeneas.Std.U8} {s : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot} {a : Agg}
    {j : Nat} {o : Int} (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) (hj : j < n)
    (ha : Agg.get Ptr a 0 = .ok (.obj (m.blocks.size + j) o)) : TaApart p q' a := by
  have hW := hS.world
  refine ⟨fun b o1 b' o' hp hv => ?_, fun b o1 b' o' hq hv => ?_⟩
  · rw [ha] at hv
    cases hv
    have := hW.head.lt b o1 hp
    rw [hW.bsize] at this
    omega
  · rw [ha] at hv
    cases hv
    subst hq
    have := hW.away b rfl
    omega

/-- A view of the caller's memory as it is now does not point into a
local. -/
theorem St.other_local_regrow {m mb M : Mem} {n rb : Nat} {ro : Int} {p q q' : Ptr}
    {v : List Aeneas.Std.U8} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot} {a : Agg}
    {j : Nat} (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) (h : IsBstr mb a t) :
    OtherView (.obj (m.blocks.size + j) 0) a := by
  have h1 := h.other_local (j := j)
  rwa [hS.world.bsize] at h1

open Lean Elab Tactic Meta in
/-- The first test `(a == b) = true` of an `if` in the goal, taken both
ways: `hsw` is the test where it holds, and its negation where it does
not, and the `if`s on it are decided. Fails where the goal has no such
`if`. -/
elab "sim_switch_split" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let found := t.find? fun e =>
    e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      (match (e.getArg! 1).eq? with
        | some (_, l, r) => l.isAppOf ``BEq.beq && r.isConstOf ``Bool.true
        | none => false)
  match found with
  | none => throwError "sim_switch_split: no test of a switch in the goal"
  | some e =>
    let c := e.getArg! 1
    let (pos, neg) ← g.byCases c `hsw
    replaceMainGoal [pos.mvarId, neg.mvarId]
    let hsw := mkIdent `hsw
    evalTactic (← `(tactic| focus (simp only [ite_eq_left $hsw])))
    let gs ← getGoals
    match gs with
    | [] => pure ()
    | p :: rest =>
      setGoals rest
      evalTactic (← `(tactic| focus (simp only [ite_eq_right $hsw])))
      setGoals (p :: (← getGoals))

open Lean Elab Tactic Meta in
/-- Closes a goal whose context holds the negation of a closed fact that
evaluates to true: a `case` of the port's `match` that the C side's
`switch` did not take. -/
elab "sim_switch_refute" : tactic => withMainContext do
  let g ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    match ty.not? with
    | some p =>
      if !p.hasFVar && !p.hasMVar then
        let dec ← mkDecide p
        if ← withDefault (isDefEq dec (mkConst ``Bool.true)) then
          let pr ← mkDecideProof p
          g.assign (← mkAbsurd (← g.getType) pr d.toExpr)
          replaceMainGoal []
          return
    | none => pure ()
  throwError "sim_switch_refute: no case of the switch to refute"

/-! ## The script's parts

The parts use the names the script gives: `hS` the state, `hy0` the port's
equation, `hroom` the bound of the vector the port returned, and the
callees' theorems and the statement's hypotheses under the names
`sim_escape` binds. -/

set_option hygiene false in
/-- A test of the C side that the port does too: `e` says that C's
condition is the port's. Each branch goes on with the port's equation at
the branch taken. -/
macro "sim_escape_if " e:term : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_) <;>
    [(have hq' := ($e).mp hq
      rw [ite_eq_left hq'] at hy0);
     (have hq' := fun h => hq (($e).mpr h)
      rw [ite_eq_right hq'] at hy0)]))

set_option hygiene false in
/-- The same where `e` says that C's condition is the negation of the
port's. -/
macro "sim_escape_ifn " e:term : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_) <;>
    [(have hq' := ($e).mp hq
      rw [ite_eq_right hq'] at hy0);
     (have hq' := Classical.not_not.mp fun h => hq (($e).mpr h)
      rw [ite_eq_left hq'] at hy0)]))

set_option hygiene false in
/-- The function returns with the buffer as the state has it. -/
macro "sim_escape_end" : tactic => `(tactic| (
  sim_norm
  cases Equiv.ok_inj hy0
  refine Equiv.Sim.leaf ?_
  exact Equiv.St.left_regrow hS rfl rfl (fun M' hG hB hV hT hF hQ => by
    first
      | exact ⟨hG, rfl, hB, _, hT, hF, hQ⟩
      | exact ⟨hG, rfl, hB, hV, _, hT, hF, hQ⟩)))

set_option hygiene false in
/-- `*code = bstr_cut(*code, n); return true;` where the port's cut
returned `s1` (`hs1`). -/
macro "sim_escape_cut" : tactic => `(tactic| (
  obtain ⟨a, hla, hasz, hagg, hacl⟩ := Equiv.St.code_agg hS
  refine Equiv.Sim.step hla ?_
  refine Equiv.Sim.call_ok (hcut _ a _ (hS.bstr hagg) _) (by sim_fuel_mono) hs1 ?_
  rintro t23 M2 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  obtain ⟨M3, hst, hS, -, -⟩ := Equiv.St.regrow_store hS rfl hvw.1 (hS.view hvw hsb hagg)
    (Equiv.Clear.same hacl hsb)
  refine Equiv.Sim.step hst ?_
  refine Equiv.Sim.leaf ?_
  exact Equiv.St.left_regrow hS rfl rfl (fun M' hG hB hV hT hF hQ => by
    first
      | exact ⟨hG, rfl, hB, _, hT, hF, hQ⟩
      | exact ⟨hG, rfl, hB, hV, _, hT, hF, hQ⟩)))

set_option hygiene false in
/-- `bstr_xappend(talloc_ctx, dst, (bstr){&c, 1})` for the local `char` in
slot `j`, which holds the port's byte (`hbv`), then the cut. -/
macro "sim_escape_char " j:num hbv:term : tactic => `(tactic| (
  obtain ⟨dst1, hdst1, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨s1, hs1, hy0⟩ := Equiv.r_bind_ok hy0
  cases Equiv.ok_inj hy0
  sim_line
  sim_line
  sim_line
  sim_line
  sim_line
  have hview := Equiv.isBstr_char (h1 := rfl) hv_size hv_ptr hv_len
    (Equiv.St.byte_view hS (j := $j) rfl $hbv)
  refine Equiv.Sim.call_ok (hxa _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ _
    hS.world.taBstr _ _ hview (Equiv.St.local_apart hS (j := $j) (by decide) hv_ptr) hS.world.fits
    hshort Equiv.char_slice_small ⟨_, hdst1, hroom⟩ hheap) (by sim_fuel_mono) hdst1 ?_
  rintro _ M1 ⟨hG, q1, hB, hF, hQ⟩
  replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
  sim_escape_cut))

set_option hygiene false in
/-- `num = bstr_splice(*code, 1, n); c = bstrtoll(num, &num, 16);` with
`num` the local in slot `j`: `tn` is what C's `bstrtoll` returned and `num`
the rest the port's left, which slot `j` holds. -/
macro "sim_escape_num " j:num : tactic => `(tactic| (
  obtain ⟨a, hla, hasz, hagg, hacl⟩ := Equiv.St.code_agg hS
  refine Equiv.Sim.step hla ?_
  obtain ⟨s, hs, hy0⟩ := Equiv.r_bind_ok hy0
  refine Equiv.Sim.call_ok (hspl _ a _ (hS.bstr hagg) _ _) (by sim_fuel_mono) hs ?_
  rintro tv M2 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  have hvs := hS.view hvw hsb hagg
  have hsz := hvw.1
  clear hvw hU hla
  sim_line
  sim_line
  obtain ⟨⟨value, num⟩, hbt, hy0⟩ := Equiv.r_bind_ok hy0
  refine Equiv.Sim.call_ok (htoll _ tv s (hS.bstr hvs) _ (Equiv.St.bstrSlot hS (j := $j) rfl) _
    (Equiv.St.other_local_regrow hS hvs) _ (by assumption)) (by sim_fuel_mono) hbt ?_
  rintro tn M3 ⟨hU, hval, hB, hV⟩
  obtain ⟨vnum, hS, hvnum⟩ := Equiv.St.call_out hS (j := $j) rfl hU hB hV hvs
  have hval' : value = Equiv.i64 tn := hval
  subst hval'
  obtain ⟨hnsz, np, hnp, hnn, hnr⟩ := id hvnum
  replace hS := hS.open_agg (j := $j) rfl hnp hnn
  simp only [List.set_cons_succ, List.set_cons_zero] at hS
  clear hU hB hV hbt hs hsb hsz hagg hacl hasz
  sim_port_at hy0 []))

set_option hygiene false in
/-- The value C's `bstrtoll` returned, as a `uint32_t`: the port's is `cp`
from here on, and `hcp` says that it is C's. -/
macro "sim_escape_u32 " cp:ident hcp:ident : tactic => `(tactic| (
  generalize $hcp:ident : Aeneas.Std.IScalar.hcast Aeneas.Std.UScalarTy.U32 (Equiv.i64 tn) = $cp:ident at hy0
  replace $hcp:ident : Equiv.u32 (Achates.SInt.toU 32 tn) = $cp:ident := $hcp:ident))

set_option hygiene false in
/-- `mp_append_utf8_bstr(talloc_ctx, dst, c)`, then the cut. `hstat` and
`hctx` are the facts for the caller's blocks as they are now. -/
macro "sim_escape_put" : tactic => `(tactic| (
  obtain ⟨dst1, hdst1, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨s1, hs1, hy0⟩ := Equiv.r_bind_ok hy0
  cases Equiv.ok_inj hy0
  sim_norm
  refine Equiv.Sim.call_ok (hput _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ _
    hS.world.taBstr _ hS.world.fits hshort ⟨_, hdst1, hroom⟩ hheap _ (by assumption))
    (by sim_fuel_mono) hdst1 ?_
  rintro _ M1 ⟨hG, q1, hB, hF, hQ⟩
  replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
  sim_escape_cut))

set_option hygiene false in
/-- `if (code->start[0] == c && code->len >= n)`, where the port tests
`xb = u ∧ code.len ≥ k` with `xb` the first byte (`hxb`). Three goals: the
case taken, with the port's equation at its branch and `hcase`, `hlen`;
the case with too few bytes, with `hcase`; and the other bytes, with
`hcase` the negation. -/
macro "sim_escape_case " u:term:max c:term:max k:term:max : tactic => `(tactic| (
  obtain ⟨-, -, sb, so, hptr, hreg⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hptr ?_
  refine Equiv.Sim.step (Equiv.St.add_view0 hS hreg) ?_
  refine Equiv.Sim.step (Equiv.St.load_byte0 hS hreg hpos) ?_
  clear hptr hreg sb so
  rw [hxb]
  sim_norm
  rw [Equiv.byte_test xb $u $c (by decide)]
  refine Equiv.Sim.ite (fun hcase => ?_) (fun hcase => ?_)
  on_goal 2 =>
    replace hcase : ¬ xb = $u := fun h => hcase (decide_eq_true h)
    rw [ite_eq_right (fun h => hcase h.1)] at hy0
  replace hcase := of_decide_eq_true hcase
  obtain ⟨hadd, hlen, -⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hadd ?_
  refine Equiv.Sim.step hlen ?_
  clear hadd hlen
  sim_norm
  refine Equiv.Sim.ite (fun hlen => ?_) (fun hlen => ?_)
  on_goal 2 =>
    rw [ite_eq_right (fun h => hlen ((Equiv.len_ge_test (u := $k) (by decide)).mpr h.2))] at hy0
  replace hlen := (Equiv.len_ge_test (u := $k) (by decide)).mp hlen
  rw [ite_eq_left ⟨hcase, hlen⟩] at hy0))

/-! ## The script -/

set_option hygiene false in
/-- `bool f(void *talloc_ctx, bstr *dst, bstr *code)`: an escape at the
start of `*code`, which the C side finds with a `switch` on the first byte
for the escapes of one character, and with a test of that byte and of the
length for `\\xNN` and `\\uNNNN`. It appends what the escape stands for to
the buffer of `*dst` and moves `*code` past the escape; it returns false,
with nothing appended, where there is no escape. A `\\uNNNN` of a high
surrogate takes the low surrogate after it, and `*code` is past the first
of the two where the second is not one.

`hd` is the buffer (`TaBstr`), with its hypotheses `hf`, `hsh`, `hr`, `hh`;
`hc` the `struct bstr` of the code and `s` its slice, `ha` that the two
are apart, `hch` that the code's `struct bstr` is no static object. The
callees are the append of a `bstr`, the cut, the splice, the number and
the append of a code point. -/
macro "sim_escape " hd:ident &" fits " hf:ident &" short " hsh:ident &" room " hr:ident
    &" heap " hh:ident &" code " hc:ident s:ident &" apart " ha:ident &" moved " hch:ident
    &" parent " hpar:ident &" statics " hst:ident &" xappend " h1:ident &" cut " h2:ident
    &" splice " h3:ident &" toll " h4:ident &" put " h5:ident : tactic => `(tactic| (
  have hstat := $hst
  have hctx := $hpar
  have hshort := $hsh
  have hheap := $hh
  have hxa := $h1
  have hcut := $h2
  have hspl := $h3
  have htoll := $h4
  have hput := $h5
  obtain ⟨cb, co, -, rfl, -⟩ := id $hc
  have hcheap := $hch
  obtain ⟨y0, hy0, hroom⟩ := $hr
  refine Equiv.Sim.equal ?_
  rw [hy0]
  sim_unfold
  sim_begin
  replace hS := Equiv.St.regrow hS rfl $hd $hf $hc $ha
  clear $h1 $h2 $h3 $h4 $h5
  sim_port_open hy0
  sim_port_at hy0 []
  obtain ⟨hadd, hlen, -⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hadd ?_
  refine Equiv.Sim.step hlen ?_
  clear hadd hlen
  -- No byte: no escape.
  sim_escape_if Equiv.len_empty_test $s
  · sim_escape_end
  have hpos : 0 < ($s).val.length := Nat.pos_of_ne_zero hq'
  sim_line
  obtain ⟨-, -, sb, so, hptr, hreg⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hptr ?_
  refine Equiv.Sim.step (Equiv.St.add_view0 hS hreg) ?_
  refine Equiv.Sim.step (Equiv.St.load_byte0 hS hreg hpos) ?_
  clear hptr hreg sb so
  rw [Equiv.index_at (k := 0) rfl hpos] at hy0
  sim_port_at hy0 []
  generalize hxb : (($s).val)[0] = xb at hy0 ⊢
  sim_norm
  -- The `switch`: each `case` is a case of the port's `match`.
  refine Equiv.Sim.cut_char hS (j := 0) hy0 ?_ ?_
  · refine Equiv.Sim.tail ?_
    refine Equiv.Sim.once ?_
    repeat' sim_switch_split
    all_goals sim_lines
    all_goals clear hy0 hxb
    all_goals first
      | (obtain rfl := Equiv.byte_is hsw; exact ⟨_, _, hS, rfl, rfl⟩)
      | skip
    refine ⟨_, 0#u8, hS, ?_, rfl⟩
    sim_port_open
    split
    all_goals first | rfl | sim_switch_refute
  intro _ M cv u hS hrep hbv
  simp only [List.set_cons_zero] at hS
  rw [hrep] at hy0
  sim_port_at hy0 [Equiv.ite_and_same]
  sim_line
  rw [Equiv.char_ne_test hbv]
  -- An escape of one character.
  sim_escape_if Iff.rfl
  · sim_escape_char 0 hbv
  -- `\xNN`.
  sim_escape_case 120#u8 120 3#usize
  · sim_port_open hy0
    sim_port_at hy0 []
    sim_escape_num 1
    sim_line
    sim_line
    sim_line
    sim_escape_ifn Equiv.slice_ne_test num
    · sim_escape_end
    sim_escape_char 2 (Equiv.hcast_char tn)
  · have hn117 : ¬ xb = 117#u8 := by
      rw [hcase]
      decide
    sim_escape_case 117#u8 117 5#usize
    · exact absurd hcase hn117
    · sim_escape_end
    · sim_escape_end
  -- `\uNNNN`.
  sim_escape_case 117#u8 117 5#usize
  on_goal 2 => sim_escape_end
  on_goal 2 => sim_escape_end
  sim_port_open hy0
  sim_port_at hy0 []
  sim_escape_num 3
  sim_escape_u32 cp hcp
  simp only [Equiv.ite_or_same, Equiv.ite_and_same] at hy0
  sim_line
  sim_line
  sim_escape_if Equiv.or_test (Equiv.slice_ne_test num) (Equiv.u32_gt_test hcp _ 1114111#u32 rfl)
  · sim_escape_end
  sim_escape_if Equiv.and_test (Equiv.u32_ge_test hcp _ 55296#u32 rfl)
    (Equiv.u32_le_test hcp _ 56319#u32 rfl)
  on_goal 2 =>
    subst hcp
    sim_escape_put
  -- A high surrogate: the low one follows as `\uNNNN`.
  sim_port_open hy0
  sim_port_at hy0 []
  obtain ⟨i1, hi1, hy0⟩ := Equiv.r_bind_ok hy0
  have hi1v : i1.val = 11 := Equiv.usize_sum hi1
  obtain ⟨hadd, hlen, -⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hadd ?_
  refine Equiv.Sim.step hlen ?_
  clear hadd hlen
  refine Equiv.Sim.lift_ok (a := 11) rfl ?_
  sim_escape_ifn Equiv.not_test (Equiv.len_lt_test (c := 11) (u := i1) (by rw [hi1v]; rfl))
  on_goal 2 => sim_escape_end
  have hl11 : 11 ≤ ($s).val.length := Equiv.len_not_lt hq' hi1v
  have hl5 : 5 < ($s).val.length := by omega
  have hl6 : 6 < ($s).val.length := by omega
  obtain ⟨-, -, sb, so, hptr, hreg⟩ := Equiv.St.code_members hS
  refine Equiv.Sim.step hptr ?_
  refine Equiv.Sim.step (Equiv.St.add_view hS hreg (i := 5) (by decide) (by omega)) ?_
  refine Equiv.Sim.step (Equiv.St.load_byte_at hS hreg 5 hl5) ?_
  rw [Equiv.index_at (k := 5) rfl hl5] at hy0
  sim_port_at hy0 []
  sim_escape_ifn Equiv.not_test (Equiv.bool_iff (Equiv.byte_ne_test _ 92#u8 92 (by decide)))
  on_goal 2 => sim_escape_end
  refine Equiv.Sim.step hptr ?_
  refine Equiv.Sim.step (Equiv.St.add_view hS hreg (i := 6) (by decide) (by omega)) ?_
  refine Equiv.Sim.step (Equiv.St.load_byte_at hS hreg 6 hl6) ?_
  rw [Equiv.index_at (k := 6) rfl hl6] at hy0
  sim_port_at hy0 []
  sim_escape_if Equiv.bool_iff (Equiv.byte_ne_test _ 117#u8 117 (by decide))
  · sim_escape_end
  clear hptr hreg sb so
  -- `*code` moves past the first of the two, and the caller's blocks change.
  obtain ⟨i4, hi4, hy0⟩ := Equiv.r_bind_ok hy0
  obtain rfl := Equiv.i32_sum hi4 6 rfl
  obtain ⟨code1, hcode1, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨a, hla, hasz, hagg, hacl⟩ := Equiv.St.code_agg hS
  refine Equiv.Sim.step hla ?_
  refine Equiv.Sim.lift_ok (a := 6) rfl ?_
  refine Equiv.Sim.call_ok (hcut _ a _ (hS.bstr hagg) 6) (by sim_fuel_mono) hcode1 ?_
  rintro t66 M2 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  obtain ⟨M3, hst, hS, hct, hsr⟩ := Equiv.St.regrow_store hS rfl hvw.1 (hS.view hvw hsb hagg)
    (Equiv.Clear.same hacl hsb)
  refine Equiv.Sim.step hst ?_
  replace hctx := hct _ hctx
  replace hstat := hsr _ hstat hcheap
  clear hU hvw hsb hla hagg hacl hasz hst hct hsr
  sim_escape_num 4
  sim_escape_u32 cp2 hcp2
  simp only [Equiv.ite_or, Equiv.ite_or_same] at hy0
  sim_line
  sim_line
  sim_escape_if (Equiv.or_test (Equiv.or_test (Equiv.slice_ne_test num)
    (Equiv.u32_lt_test hcp2 _ 56320#u32 rfl)) (Equiv.u32_gt_test hcp2 _ 57343#u32 rfl)).trans
    or_assoc
  · sim_escape_end
  obtain ⟨i5, hi5, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨i6, hi6, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨i7, hi7, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨i8, hi8, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨c1, hc1, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨hshl, rfl⟩ := Equiv.surrogate_join hcp hcp2 hi5 hi6 hi7 hi8 hc1
  refine Equiv.Sim.lift_ok hshl ?_
  sim_escape_put))

end Equiv
