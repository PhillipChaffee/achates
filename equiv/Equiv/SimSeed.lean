import Equiv.SimWords
import Equiv.Entropy
import Equiv.MatchPort

/-!
# A state of random bytes, or made from a seed

`sim_seed` is the script for `misc/random.c`'s `mp_rand_seed`. Where the
seed is 0 the state is the system's random bytes; the theorem assumes that
the system has some. Else the state's first integer is the seed and a
callee gives the others, one after the other: the loop is taken with one
invariant for both sides, so the number of its passes does not matter.
-/

namespace Equiv
open Achates

/-! ## The port of the seeding -/

section
open Aeneas.Std rmpv_misc

/-- What is left of the port once the first integer is stored. -/
theorem seed_from {γ : Type} (s : Aeneas.Std.U64) (k : random.MpRandState → Result γ) :
    Aeneas.Std.bind (random.mp_rand_seed_from s) k =
      Aeneas.Std.bind (random.mp_rand_seed_from_loop s
        (put (Array.repeat 4#usize 0#u64) 0 s) 1#usize) fun a => k { v := a } := by
  have h : random.mp_rand_seed_from s =
      Aeneas.Std.bind (random.mp_rand_seed_from_loop s
        (put (Array.repeat 4#usize 0#u64) 0 s) 1#usize) fun a => .ok { v := a } := by
    unfold random.mp_rand_seed_from
    show Aeneas.Std.bind (Array.update (Array.repeat 4#usize 0#u64) 0#usize s) _ = _
    rw [show Array.update (Array.repeat 4#usize 0#u64) 0#usize s =
      .ok (put (Array.repeat 4#usize 0#u64) 0 s) from update_put _ _ _ (by decide),
      Aeneas.Std.bind_ok]
  rw [h, Aeneas.Std.bind_assoc]
  simp only [Aeneas.Std.bind_ok]

theorem seed_end {s : Aeneas.Std.U64} {a : Aeneas.Std.Array Aeneas.Std.U64 4#usize} {i : Usize}
    (h : ¬ i.val < 4) : random.mp_rand_seed_from_loop s a i = .ok a := by
  rw [random.mp_rand_seed_from_loop]
  exact ite_eq_right h

theorem seed_round {s : Aeneas.Std.U64} {a : Aeneas.Std.Array Aeneas.Std.U64 4#usize} {i : Usize}
    (h : i.val < 4) : ∃ i' : Usize, i'.val = i.val + 1 ∧ random.mp_rand_seed_from_loop s a i =
      Aeneas.Std.bind (random.splitmix64 s) fun y =>
        random.mp_rand_seed_from_loop y.2 (put a i.val y.1) i' := by
  obtain ⟨i', hi, hv⟩ := usize_add (a := i) (b := 1#usize)
    (by have : (1#usize : Usize).val = 1 := rfl; omega)
  refine ⟨i', hv, ?_⟩
  rw [random.mp_rand_seed_from_loop]
  refine (ite_eq_left h).trans ?_
  congr 1
  funext y
  obtain ⟨x, s'⟩ := y
  show Aeneas.Std.bind (Array.update a i x) _ = _
  rw [update_put _ _ _ h, Aeneas.Std.bind_ok, hi]
  exact Aeneas.Std.bind_ok _ _

end

/-- C's test of the seed against 0. -/
theorem u64_zero_test (a : U64) : (a == SInt.toU 64 (0 : I32)) = true ↔ u64 a = 0#u64 := by
  have h0 : SInt.toU 64 (0 : I32) = (⟨0#64⟩ : U64) := by decide
  rw [h0, beq_iff_eq]
  cases a
  exact ⟨fun h => congrArg u64 h, fun h => congrArg UInt.mk (congrArg Aeneas.Std.UScalar.bv h)⟩


/-- The words of a state the system filled, by the contract of the call. -/
theorem seed_words {M : Mem} {p : Ptr} {v : Aeneas.Std.Array Aeneas.Std.U64 4#usize}
    (h0 : FieldIs M p 0 U64 ⟨(elt v 0).bv⟩) (h1 : FieldIs M p 8 U64 ⟨(elt v 1).bv⟩)
    (h2 : FieldIs M p 16 U64 ⟨(elt v 2).bv⟩) (h3 : FieldIs M p 24 U64 ⟨(elt v 3).bv⟩) :
    ∀ i x, (wordsOf v 4)[i]? = some x → FieldIs M p ((8 * i : Nat) : Int) U64 x := by
  intro i x hx
  have hi : i < 4 := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rwa [wordsOf_length (by decide)] at this
  rw [wordsOf_get hi (by decide)] at hx
  cases hx
  rcases i with _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- The end of both sides: the array is read whole, and its members are the
port's. -/
theorem St.seed_left {γ : Type} {R : Agg → Mem → γ → Prop} {m M : Mem} {x : Option U64}
    {a : Aeneas.Std.Array Aeneas.Std.U64 4#usize} {y : γ}
    (hS : St (Still m 2) m.blocks.size [valS U64 x, wordsS 4 (wordsOf a 4)] M)
    (hR : ∀ r M', Unchanged m M' → ValueIs r 0 U64 ⟨(elt a 0).bv⟩ → ValueIs r 8 U64 ⟨(elt a 1).bv⟩ →
      ValueIs r 16 U64 ⟨(elt a 2).bv⟩ → ValueIs r 24 U64 ⟨(elt a 3).bv⟩ → R r M' y) :
    Sim (Left [.obj (m.blocks.size + 0) 0, .obj (m.blocks.size + 1) 0] R)
      (fun _ => Mem.loadAgg (.obj (m.blocks.size + 1) 0) 32 8) M (.ok y) := by
  obtain ⟨r, hrun, hval⟩ := hS.load_words (n := 4) (j := 1) rfl rfl
  refine Sim.tail (Sim.step hrun (Sim.leaf (hS.left rfl rfl fun M' hU => hR r M' hU ?_ ?_ ?_ ?_)))
  · exact hval 0 _ (wordsOf_get (by decide) (by decide))
  · exact hval 1 _ (wordsOf_get (by decide) (by decide))
  · exact hval 2 _ (wordsOf_get (by decide) (by decide))
  · exact hval 3 _ (wordsOf_get (by decide) (by decide))

/-- The array before the loop: the seed is its first integer. -/
theorem St.seed_first {m M : Mem} {sd : U64}
    (hS : St (Still m 2) m.blocks.size [valS U64 (some sd), rawS 32 8] M) :
    ∃ M1, (Mem.store (.obj (m.blocks.size + 1) ((8 * 0 : Nat) : Int)) sd).run M = .ok ((), M1) ∧
      St (Still m 2) m.blocks.size [valS U64 (some ⟨(u64 sd).bv⟩), wordsS 4 (wordsOf (n := 4#usize)
        (put (Aeneas.Std.Array.repeat 4#usize 0#u64) 0 (u64 sd)) 1)] M1 := by
  obtain ⟨M1, hrun, hS1⟩ := (hS.words_nil (n := 4) (j := 1) rfl).store_word (x := sd) (j := 1) rfl
    (o := ((8 * 0 : Nat) : Int)) rfl (by decide)
  refine ⟨M1, hrun, ?_⟩
  rw [wordsOf_put (by decide)]
  exact hS1

/-- The state of the loop: `i` integers are made, and the local seed is the
port's. -/
def SeedInv (m : Mem) (i : I32) (M : Mem)
    (s : Aeneas.Std.U64 × Aeneas.Std.Array Aeneas.Std.U64 4#usize × Aeneas.Std.Usize) : Prop :=
  SInt.toInt i = s.2.2.val ∧ s.2.2.val ≤ 4 ∧
    St (Still m 2) m.blocks.size [valS U64 (some ⟨s.1.bv⟩), wordsS 4 (wordsOf s.2.1 s.2.2.val)] M

theorem seed_test {i : I32} {j : Nat} (h : SInt.toInt i = j) :
    (!decide (i < 4)) = true ↔ ¬ j < 4 := by
  have h4 : SInt.toInt (4 : I32) = 4 := by decide
  have h1 : i < 4 ↔ SInt.toInt i < SInt.toInt (4 : I32) := Iff.rfl
  rw [Bool.not_eq_true', decide_eq_false_iff_not, h1, h4, h]
  omega

set_option hygiene false in
/-- `m` is the memory of the call and `sd` its seed. `hr` says that the
system has random bytes where the seed is 0, `hb` is the contract of the
call for them, `hm` the theorem of the callee that gives the next integer,
and `rf` the port. -/
macro "sim_seed " m:ident sd:ident &" random " hr:ident &" bytes " hb:ident &" next " hm:ident
    &" port " rf:ident : tactic => `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_begin
  sim_lines
  sim_norm
  unfold $rf
  refine Equiv.Sim.ite_same (Equiv.u64_zero_test $sd) (fun hc hq => ?_) (fun hc hq => ?_)
  · obtain ⟨v, h', hv⟩ := $hr (congrArg (fun x : Aeneas.Std.U64 => x.bv.toNat) hq)
    rw [hv, Aeneas.Std.bind_ok]
    refine Equiv.Sim.call_ok ($hb _ _ _ (hS.writable8 rfl rfl))
      (Equiv.FuelMono.of_const fun _ _ => rfl) hv ?_
    rintro r M ⟨hU, rfl, h0, h1, h2, h3⟩
    replace hS := hS.words_in (n := 4) (l := Equiv.wordsOf v 4) rfl hU
      (Nat.le_of_eq (Equiv.wordsOf_length (by decide))) (Equiv.seed_words h0 h1 h2 h3)
    sim_norm
    exact hS.seed_left fun _ _ hU a b c d =>
      And.intro hU (And.intro a (And.intro b (And.intro c d)))
  · sim_norm
    rw [Equiv.seed_from]
    refine Equiv.Sim.step (hS.add_word (n := 4) (j := 1) (i' := 0) rfl (by decide) (by decide)) ?_
    sim_line
    obtain ⟨M1, hrun, hS1⟩ := hS.seed_first
    refine Equiv.Sim.step hrun ?_
    sim_norm
    refine Equiv.Sim.loop_both
      (rf := fun s : Aeneas.Std.U64 × Aeneas.Std.Array Aeneas.Std.U64 4#usize × Aeneas.Std.Usize =>
        rmpv_misc.random.mp_rand_seed_from_loop s.1 s.2.1 s.2.2)
      (Inv := Equiv.SeedInv $m) (μ := fun s => 4 - s.2.2.val)
      (Q := fun _ M a => ∃ x, Equiv.St (Equiv.Still $m 2) ($m).blocks.size
        [Equiv.valS Achates.U64 x, Equiv.wordsS 4 (Equiv.wordsOf a 4)] M)
      (s := (Equiv.u64 $sd, Equiv.put _ 0 (Equiv.u64 $sd), 1#usize))
      ⟨show Achates.SInt.toInt (1 : Achates.I32) = 1 by decide, show 1 ≤ 4 by decide, hS1⟩ ?_ ?_
    · rintro i M ⟨s, a, j⟩ ⟨hi, hj, hS⟩
      dsimp only at hi hj hS ⊢
      sim_norm
      refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
      · have hj4 := (Equiv.seed_test hi).mp hc
        rw [Equiv.seed_end hj4]
        sim_lines
        refine Equiv.Round.done ⟨a, rfl, some ⟨s.bv⟩, ?_⟩
        rwa [show j.val = 4 by omega] at hS
      · have hj4 : j.val < 4 := Decidable.not_not.mp (mt (Equiv.seed_test hi).mpr hc)
        obtain ⟨j', hj', hr⟩ := Equiv.seed_round (s := s) (a := a) hj4
        rw [hr]
        refine Equiv.Sim.once ?_
        refine Equiv.Sim.assoc (Equiv.Sim.step
          (hS.add_word (n := 4) (j := 1) (i' := j.val) rfl hi (by omega)) ?_)
        sim_norm
        refine Equiv.Sim.assoc (Equiv.Sim.call ($hm _ _ s (hS.field_local (j := 0) rfl))
          (by sim_fuel_mono) ?_)
        rintro r M ⟨x, s'⟩ - ⟨hU, hx, hs⟩
        dsimp only at hx hs ⊢
        replace hS := hS.val_local (j := 0) rfl hU hs
        simp only [List.set] at hS
        obtain ⟨M2, hrun, hS2⟩ := hS.store_word (x := r) (j := 1) rfl rfl
          (by rw [Equiv.wordsOf_length (Nat.le_of_lt hj4)]; exact hj4)
        rw [Equiv.wordsOf_length (Nat.le_of_lt hj4)] at hrun
        refine Equiv.Sim.assoc (Equiv.Sim.step hrun (Equiv.Sim.val ?_))
        refine Equiv.Sim.lift (x := Achates.SInt.add _ 1) (fun _ h => Equiv.checked_undef h)
          fun i' hi' => ?_
        sim_lines
        refine Equiv.Round.yield (s', Equiv.put a j.val x, j') rfl ⟨?_, ?_, ?_⟩ ?_
        · have := Equiv.succ_int hi'
          dsimp only
          omega
        · dsimp only
          omega
        · subst hx
          dsimp only
          rw [hj', Equiv.wordsOf_put hj4]
          exact hS2
        · dsimp only
          omega
    · rintro _ M a - ⟨x, hS⟩
      sim_norm
      exact hS.seed_left fun _ _ hU a b c d =>
        And.intro hU (And.intro a (And.intro b (And.intro c d)))))

end Equiv
