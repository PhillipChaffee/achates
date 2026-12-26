import Equiv.Global
import Equiv.Host
import Equiv.SimKnown
import Equiv.Tree
import Equiv.SimScan
import Equiv.SimText
import Equiv.SimView

/-!
# The steps of a function that logs

mpv's functions log through `mp_msg`, which the port calls through its
outside world. The contract (`Equiv.Host.mpMsg`) says that a call writes no
byte of the model's memory, and asks for the format's bytes and the
arguments' (`Equiv.Host.ArgsAre`). `sim_msg` is the step.

The port's function may be two: one that finds the answer, of a crate that
logs nothing, and one that calls it and then takes the same tests again to
log what the C side logs on the way (`network.charset_guess`). The C side
does each call once. `Sim.known` takes it by the callee's theorem and leaves
the port's function whole; `Equal.also` gives the values of two calls of the
port for it, where the second has the same C string in other bytes (with
what follows its first NUL, or without). `sim_whole` then reduces the port's
function by all that is known.

`static_first` is a function that looks up its argument in static tables,
stated so that its result is not a local of the caller's.
-/

namespace Equiv
open Achates

variable {α β γ δ ε : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}

/-- `a || b` by the port's tests in their order: the second is asked where
the first is false. -/
theorem or_known {a b : Prop} (h : a ∨ b) : a ∨ ¬ a ∧ b := by
  by_cases ha : a
  · exact Or.inl ha
  · exact Or.inr ⟨ha, h.resolve_left ha⟩

/-- `!(a || b && c)` by the port's tests in their order. -/
theorem neither_known {a b c : Prop} (h : ¬ (a ∨ b ∧ c)) : ¬ a ∧ ¬ b ∨ ¬ a ∧ b ∧ ¬ c := by
  by_cases hb : b
  · exact Or.inr ⟨fun ha => h (Or.inl ha), hb, fun hc => h (Or.inr ⟨hb, hc⟩)⟩
  · exact Or.inl ⟨fun ha => h (Or.inl ha), hb⟩

/-- One C call by two theorems, each about a call of the port. -/
theorem Equal.also {R : β → Mem → δ → Prop} {R2 : β → Mem → ε → Prop} {c : Nat → M β}
    {rc : Aeneas.Std.Result δ} {rc2 : Aeneas.Std.Result ε} (h : Equal R c m rc)
    (h2 : Equal R2 c m rc2) :
    Equal (fun a m' y => R a m' y ∧ ∃ y2, rc2 = .ok y2 ∧ R2 a m' y2) c m rc := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨n2, hn2⟩ := h2
  refine ⟨max n n2, fun f hf => ?_⟩
  rcases hn f (by omega) with ⟨a, m', h1, y, h3, hR⟩ | h1 | h1
  · rcases hn2 f (by omega) with ⟨a2, m2, h4, y2, h5, hR2⟩ | ⟨e, h4, -⟩ | ⟨e, h4, -⟩ <;>
      rw [h1] at h4 <;> cases h4
    exact Or.inl ⟨a, m', h1, y, h3, hR, y2, h5, hR2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- A callee of the C side by its theorem, where the port stays as it is:
the rest has what the theorem says and the value of the port's call `rc`,
which the port may do later, or do twice. `hf` says that the port fails
where that call does. -/
theorem Sim.known {R : β → Mem → δ → Prop} {c : Nat → M β} {k : Nat → β → M α}
    {rc : Aeneas.Std.Result δ} {r : Aeneas.Std.Result γ} (h : Equal R c m rc)
    (hc : FuelMono c) (hf : ∀ e, rc = .fail e → ∃ e', r = .fail e')
    (hk : ∀ a m' y, rc = .ok y → R a m' y → Sim P (fun f => k f a) m' r) :
    Sim P (fun f => c f >>= k f) m r := by
  rcases Sim.of_equal hc h with ⟨n, a, m', hr, y, hy, hR⟩ | ⟨n, hr⟩ | ⟨n, hr, e, he⟩
  · refine Sim.cut (Q := fun a2 m2 _ => a2 = a ∧ m2 = m') (Or.inl ⟨n, a, m', hr, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact hk _ _ y hy hR
  · refine Or.inr (Or.inl ⟨n, fun f hf => ?_⟩)
    obtain ⟨e, h1, h2⟩ := hr f hf
    exact ⟨e, run_bind_of_err h1, h2⟩
  · refine Or.inr (Or.inr ⟨n, fun f hf => ?_, hf e he⟩)
    obtain ⟨e', h1, h2⟩ := hr f hf
    exact ⟨e', run_bind_of_err h1, h2⟩

/-- The first byte of a C string's content is the string's. -/
theorem cat_cnt_zero (l : List Aeneas.Std.U8) : Loop.cat (Loop.cnt l) 0 = Loop.cat l 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    by_cases h : a = 0#u8
    · subst h
      rfl
    · simp [Loop.cnt, Loop.cat, h]

/-- A `char` as an `int`, a given ASCII character. -/
theorem text_eq_test (x : Aeneas.Std.U8) {c : I32} {u : Aeneas.Std.U8}
    (h : SInt.toS 32 (Loop.cI8 u) = c) : (SInt.toS 32 (Loop.cI8 x) == c) = true ↔ x = u := by
  have h1 := text_ne_test x h
  rw [bne_iff_ne, not_iff_not] at h1
  rw [beq_iff_eq]
  exact h1

/-- The string after its first byte. -/
theorem IsCStr.rest {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m (.obj b o) s) (hs : 1 ≤ s.val.length) {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hy : y.val = s.val.drop 1) : IsCStr m (.obj b (o + 1)) y := by
  have h1 := Loop.region_drop h 1 (by simp only [List.length_append]; omega)
  rw [List.drop_append_of_le_length hs] at h1
  unfold IsCStr
  rw [hy]
  simpa using h1

/-- The port's slice of a string from its second byte. -/
theorem index_from_one (s : Aeneas.Std.Slice Aeneas.Std.U8) (h : 1 ≤ s.val.length) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s
        { start := 1#usize } = .ok y ∧ y.val = s.val.drop 1 := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  rw [ite_eq_left (by simpa using h)]
  exact ⟨_, rfl, by simp⟩

/-- A memory that keeps the blocks of one that keeps `m`'s keeps `m`'s. -/
theorem kept_trans {m M M' : Mem} (h : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?)
    (h' : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?) :
    ∀ i, i < m.blocks.size → M'.blocks[i]? = m.blocks[i]? := fun i hi => by
  have h1 := h i hi
  rw [Array.getElem?_eq_getElem hi] at h1
  exact (h' i (Array.getElem?_eq_some_iff.mp h1).1).trans (h i hi)

/-- The count after `i` in the C side's `int`. -/
theorem cI32u_next {i i' : Aeneas.Std.Usize} {c : I32} (h : SInt.add (cI32u i) 1 = .ok c)
    (hi : i.val < 2 ^ 30) (h' : i'.val = i.val + 1) : c = cI32u i' := by
  have h1 := toInt_cI32u i (by omega)
  have h2 := toInt_cI32u i' (by omega)
  have h3 : SInt.toInt (1 : I32) = 1 := by decide
  have h4 := (sadd_int h).1
  exact toInt_ext (by omega)

/-- The port's side of the goal, a call that is still whole, by all that is
known of the calls in it and of its tests. A branch that is not taken is
not looked at. -/
macro "sim_whole " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| conv =>
      arg 4
      simp only [↓reduceIte, Bool.false_eq_true, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Equiv.result_bind_ok, Aeneas.Std.bind_fail, bind, Equiv.Loop.cstr_at_eq,
        Equiv.cat_cnt_zero, $xs,*])

/-- A call `rf` of the port that is still whole fails where the call that
`Equiv.Sim.known` asks about does, by the same. -/
macro "sim_fails " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro e he
    exact ⟨e, by
      simp only [↓reduceIte, Bool.false_eq_true, Aeneas.Std.lift, Aeneas.Std.bind_ok,
        Equiv.result_bind_ok, Aeneas.Std.bind_fail, bind, Equiv.Loop.cstr_at_eq,
        Equiv.cat_cnt_zero, he, $xs,*]⟩))

open Lean in
set_option hygiene false in
/-- The call of `mp_msg` that both sides do next, by its contract `con`:
the format is a string literal, a static object of the C side. The port's
call is written out (`sim_port` with the functions that make it). `args`
proves that the arguments are the port's (`Equiv.Host.ArgsAre`). -/
macro "sim_msg " con:ident &" text " txt:ident &" args " t:tacticSeq : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.call_eq ($con _ _ _ _ _ _ _ _ _ ?_ ?_) (by sim_fuel_mono)
    (by with_unfolding_all rfl) ?_
  · exact hS.cstr $txt
  · ($t)
  rintro _ M h' - hU
  replace hS := hS.call hU
  sim_port []))

open Lean in
set_option hygiene false in
/-- A function that looks for the first string of a static table that its
`struct bstr` argument starts with, and returns the string at that place of
another static table, or NULL: `name : ∀ M, .. → Equal .. M ..`, for every
memory `M` that keeps the blocks of `m` and holds the argument `v`, a view
of `s`. Its own theorem says that the string is in the memory of the call,
where the caller's locals are; this one, that it is in `m`. `f` is the C
side, `r` and `rl` the port's function and its loop, `n` the tables'
length, `h_keys` and `h_values` the tables, and `test` the callee's
theorem. -/
macro "static_first " h0:ident &" of " v:ident s:ident &" fun " f:ident &" port " r:ident
    &" loop " rl:ident &" length " n:num &" keys " hk:ident &" values " hv:ident
    &" test " ht:ident : tactic => do
  let r1 := mkIdent (rl.getId ++ `eq_1)
  `(tactic|
    have $h0 : ∀ M : Achates.Mem,
        (∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) → Equiv.IsBstr M $v $s →
        Equiv.Equal (fun r M' y => Equiv.Unchanged M M' ∧ Equiv.OptCStr m r (y.map (·.val)))
          (fun fuel => $f fuel $v) M ($r $s) := by
      intro M0 hold hb
      refine Equiv.Sim.equal ?_
      sim_unfold
      obtain ⟨b1, hb1, -⟩ := id $hk
      obtain ⟨b2, hb2, -⟩ := id $hv
      rw [hb1, hb2]
      rw [hb1] at $hk:ident
      rw [hb2] at $hv:ident
      have hsz := And.left hb
      have hn31 : Achates.SInt.toInt ($n : Achates.I32) = $n := by decide
      sim_begin
      sim_step
      sim_norm
      sim_port [$r:ident]
      refine Equiv.Sim.loop_end (rf := fun i => $rl $s i) (s := 0#usize)
        (fun (b : Option Achates.Ptr × Achates.I32) M i => b = (none, Equiv.cI32u i) ∧ i.val ≤ $n ∧
          Equiv.St (Equiv.Still M0 1) M0.blocks.size [Equiv.aggS $v] M)
        (fun i => $n - i.val)
        (fun b M p => ∃ y, p = .ok y ∧ Equiv.OptCStr m (b.1.getD .null) (y.map (·.val)) ∧
          Equiv.St (Equiv.Still M0 1) M0.blocks.size [Equiv.aggS $v] M)
        ⟨rfl, Nat.zero_le _, hS⟩ ?_ ?_
      · clear hS
        rintro _ M i ⟨rfl, hi, hS⟩
        have hf := Equiv.kept_trans hold hS.old
        rw [$r1:ident]
        have hiv := Equiv.toInt_cI32u i (by omega)
        sim_norm
        refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
        · refine Equiv.Sim.port (ite_eq_right (?_ : ¬ _)) ?_
          · rw [Bool.not_eq_true', decide_eq_false_iff_not, Equiv.cI32u_lt i _ (by omega),
              hn31] at hc
            exact fun h => hc (by exact_mod_cast h)
          exact Equiv.Sim.leaf (Equiv.Round.done ⟨none, rfl, rfl, hS⟩)
        have hlt : i.val < $n := by
          rw [Bool.not_eq_true', decide_eq_false_iff_not, not_not, Equiv.cI32u_lt i _ (by omega),
            hn31] at hc
          exact_mod_cast hc
        refine Equiv.Sim.port (ite_eq_left (show i < _ from hlt)) ?_
        obtain ⟨s1, q1, hs1, hq1, hr1⟩ := ($hk).at i hlt
        obtain ⟨s2, q2, hs2, hq2, hr2⟩ := ($hv).at i hlt
        obtain ⟨i', hi', hiv'⟩ := Equiv.usize_next_lt hlt (by decide)
        sim_port [hs1, hs2, hi']
        refine Equiv.Sim.once ?_
        sim_step
        sim_step
        sim_norm
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.step (Equiv.tab_add ($hk) hf
          (Achates.SInt.toInt (Equiv.cI32u i)) (by omega) (by omega)) ?_
        sim_norm
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.step (Equiv.tab_load ($hk) hq1 hf hlt _ (by rw [hiv])) ?_
        sim_norm
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.call_eq ($ht _ _ _ (hS.bstr hb) _ _ (Equiv.region_frame hr1 hf))
          (by sim_fuel_mono) rfl ?_
        rintro t M _ - ⟨hU, rfl⟩
        replace hS := hS.call hU
        have hf := Equiv.kept_trans hold hS.old
        sim_if Iff.rfl
        · sim_norm
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (Equiv.tab_add ($hv) hf
            (Achates.SInt.toInt (Equiv.cI32u i)) (by omega) (by omega)) ?_
          sim_norm
          refine Equiv.Sim.assoc ?_
          refine Equiv.Sim.step (Equiv.tab_load ($hv) hq2 hf hlt _ (by rw [hiv])) ?_
          sim_norm
          sim_steps
          exact Equiv.Round.done ⟨some s2, rfl, hr2, hS⟩
        · sim_norm
          sim_steps
          obtain rfl := Equiv.cI32u_next hx (by omega) hiv'
          exact Equiv.Round.yield i' rfl ⟨rfl, by omega, hS⟩ (by omega)
      · rintro ⟨r, k⟩ M ⟨y, hy, hr, hS⟩
        sim_port [hy]
        cases r with
        | none =>
          sim_norm
          exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hr⟩)
        | some r =>
          sim_norm
          exact Equiv.Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hr⟩))

end Equiv
