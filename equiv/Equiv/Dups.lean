import Equiv.Tags

/-!
# A function that ends with a copy of a string

`col_dup (ctx, src)` of `cookies.c` looks for the end of a column and
returns `talloc_strndup (ctx, src, n)`. Its theorem says what the string
is, and that it is under `ctx`, but not that it is in a block of its own:
its caller stores it in a struct and frees both with their parent, so it
must know that the string is not in one of its own locals.

`Dups f` says it of every run of `f` that returns: NULL, or the start of
the one block it added, which has no destructor. It is a fact about the C
function alone (`Equal.dups` adds it to the function's theorem), and holds
where all that `f` does before the copy is to read.
-/

namespace Equiv
open Achates

section
variable {α β : Type}

theorem Reads.pure (a : α) : Reads (Pure.pure a : M α) := fun _ _ _ h => by cases h; rfl

theorem Reads.bind {f : M α} {g : α → M β} (hf : Reads f) (hg : ∀ a, Reads (g a)) :
    Reads (f >>= g) := by
  intro M b M2 h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    exact (hg a M1 b M2 h).trans (hf M a M1 hfm)

theorem Reads.ite {p : Prop} [Decidable p] {f g : M α} (hf : Reads f) (hg : Reads g) :
    Reads (if p then f else g) := by
  split
  · exact hf
  · exact hg

theorem Reads.lift (e : Except Err α) : Reads (liftM e : M α) := fun _ _ _ h => by
  cases e with
  | error _ => cases h
  | ok a => cases h; rfl

theorem Reads.load [CVal α] (p : Ptr) : Reads (Mem.load α p) :=
  Reads.bind (reads_loadBytes _ _ _) fun _ => Reads.lift _

theorem Reads.never {f : M α} (h : ∀ M x, f.run M ≠ .ok x) : Reads f :=
  fun M a M' hr => absurd hr (h M (a, M'))

theorem Reads.loop {body : β → M (ForInStep β)} (h : ∀ b, Reads (body b)) :
    ∀ n b, Reads (Fuel.loop body n b) := by
  intro n
  induction n with
  | zero => exact fun _ => Reads.never fun _ _ hr => by cases hr
  | succ n ih =>
    intro b
    refine Reads.bind (h b) fun x => ?_
    cases x with
    | done b => exact Reads.pure b
    | yield b => exact ih b

theorem Reads.forIn_fuel {n : Nat} {init : β} {f : Unit → β → M (ForInStep β)}
    (h : ∀ u b, Reads (f u b)) : Reads (forIn (Fuel.mk n) init f) :=
  Reads.loop (h ()) n init

theorem Reads.add (p : Ptr) (es : Nat) (i : Int) : Reads (Ptr.add p es i) := by
  intro M a M' h
  cases p with
  | obj b off =>
    unfold Ptr.add at h
    simp only [StateT.run_bind] at h
    cases hl : (Ptr.live (.obj b off)).run M with
    | error e => rw [hl] at h; cases h
    | ok x =>
      obtain ⟨o, M1⟩ := x
      rw [hl] at h
      obtain rfl : M1 = M := (live_ok hl).1
      cases o with
      | none => cases h
      | some t =>
        simp only [except_bind_ok] at h
        split at h
        · cases h
        · cases h
          rfl
  | _ => cases h

theorem Reads.loadByte (p : Ptr) : Reads (Mem.loadByte p) := by
  unfold Mem.loadByte
  refine Reads.bind (reads_loadBytes _ _ _) fun bs => ?_
  split
  · exact Reads.pure _
  all_goals exact Reads.never fun _ _ h => by cases h

theorem Reads.strnBytes (s : Ptr) (n i : Nat) (acc : List UInt8) :
    Reads (Talloc.strnBytes s n i acc) := by
  induction n generalizing i acc with
  | zero => exact Reads.pure _
  | succ n ih =>
    unfold Talloc.strnBytes
    refine Reads.bind (Reads.add _ _ _) fun q => Reads.bind ?_ fun c => Reads.ite (Reads.pure _) (ih _ _)
    exact Reads.loadByte q

/-- Every run of `f` that returns gives NULL, or the start of the one block
it added, which has no destructor. -/
def Dups (f : M Ptr) : Prop := ∀ M a M', f.run M = .ok (a, M') →
  a = .null ∨ (a = .obj M.blocks.size 0 ∧ ∃ blk, M'.blocks = M.blocks.push blk ∧ blk.dtor = none)

theorem Dups.bind {f : M α} {g : α → M Ptr} (hf : Reads f) (hg : ∀ a, Dups (g a)) :
    Dups (f >>= g) := by
  intro M b M2 h
  simp only [StateT.run_bind] at h
  cases hfm : f.run M with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, M1⟩ := p
    rw [hfm] at h
    cases hf M a M1 hfm
    exact hg a M b M2 h

/-- What a run of `ta_xstrndup` does. -/
theorem ta_xstrndup_ok (ctx s : Ptr) (n : U64) : ∀ M a M', (Talloc.ta_xstrndup ctx s n).run M = .ok (a, M') →
    (a = .null ∧ M' = M) ∨ (a = .obj M.blocks.size 0 ∧ ∃ blk, M'.blocks = M.blocks.push blk ∧
      blk.dtor = none ∧ blk.parent = parentOf ctx) := by
  unfold Talloc.ta_xstrndup
  split
  · intro M a M' h
    cases h
    exact .inl ⟨rfl, rfl⟩
  intro M a M' h
  right
  simp only [StateT.run_bind] at h
  cases hb : (Talloc.strnBytes s n.toNat 0 []).run M with
  | error e => rw [hb] at h; cases h
  | ok p =>
  obtain ⟨bs, M0⟩ := p
  rw [hb] at h
  cases Reads.strnBytes _ _ _ _ M _ _ hb
  simp only [except_bind_ok] at h
  by_cases hs : (UInt.ofNat 64 (bs.length + 1)).toNat < Mem.allocLimit
  · rw [run_ta_alloc_size (tallocParent_null M) _ hs] at h
    simp only [except_bind_ok] at h
    generalize hx : ({ data := _, align := 16, kind := .talloc, parent := _ } : Block) = x at h
    have hxd : x.dtor = none ∧ x.live = true ∧ x.kind = .talloc := by rw [← hx]; exact ⟨rfl, rfl, rfl⟩
    cases h1 : (Mem.storeBytes (.obj M.blocks.size 0) ((bs ++ [0]).toArray.map .byte)).run
        { M with blocks := M.blocks.push x } with
    | error e => rw [h1] at h; cases h
    | ok p =>
      obtain ⟨u, M2⟩ := p
      rw [h1] at h
      simp only [except_bind_ok] at h
      have h2 := storeBytes_ok h1
      simp only [push_modify_size] at h2
      generalize hy : ({ x with data := _ } : Block) = y at h2
      have hyd : y.dtor = none ∧ y.live = true ∧ y.kind = .talloc := by rw [← hy]; exact hxd
      have hby : M2.blocks[M.blocks.size]? = some y := by rw [h2]; exact Array.getElem?_push_size
      unfold Talloc.ta_set_parent at h
      simp only [StateT.run_bind, run_block (.inr ⟨_, y, rfl, hby, hyd.2.1, hyd.2.2⟩),
        except_bind_ok] at h
      by_cases hc : TallocParent M2 ctx
      · simp only [parentOf, StateT.run_bind, run_block hc, except_bind_ok] at h
        cases h
        exact ⟨rfl, { y with parent := parentOf ctx }, by
          simp only [h2, push_modify_size]
          rfl, hyd.1, rfl⟩
      · obtain ⟨e, he⟩ := run_block_ub hc "ta_set_parent"
        simp only [parentOf, StateT.run_bind, he] at h
        cases h
  · unfold Talloc.ta_alloc_size at h
    simp only [StateT.run_bind, run_discard (run_block (tallocParent_null M) _), except_bind_ok] at h
    unfold Mem.alloc at h
    rw [ite_eq_left (Nat.le_of_not_lt hs)] at h
    cases h

theorem Dups.ta_xstrndup (ctx s : Ptr) (n : U64) : Dups (Talloc.ta_xstrndup ctx s n) := fun M a M' h =>
  (ta_xstrndup_ok ctx s n M a M' h).imp (·.1) fun ⟨h1, blk, h2, h3, _⟩ => ⟨h1, blk, h2, h3⟩

theorem KeepsKin.ta_xstrndup {par : Option Nat} {k : Nat} {ctx : Ptr} (hc : parentOf ctx = par) (s : Ptr)
    (n : U64) : KeepsKin par k (Talloc.ta_xstrndup ctx s n) :=
  ⟨fun _ M a M' _ h => by
    rcases ta_xstrndup_ok ctx s n M a M' h with ⟨-, rfl⟩ | ⟨-, blk, h2, h3, h4⟩
    · exact KinStep.refl _ _ _
    · exact KinStep.push h2 (fun _ => h4.trans hc) h3⟩

theorem Dups.done {f : M Ptr} (h : Dups f) : Dups (f >>= Pure.pure) := by
  rw [bind_pure]
  exact h

/-- A theorem of `f`'s with what every run of `f` does. -/
theorem Equal.dups {R : Ptr → Mem → β → Prop} {c : Nat → M Ptr} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hk : ∀ f, Dups (c f)) :
    Equal (fun a m' y => R a m' y ∧ (a = .null ∨ (a = .obj m.blocks.size 0 ∧
      ∃ blk, m'.blocks = m.blocks.push blk ∧ blk.dtor = none))) c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact .inl ⟨a, m', h1, y, h2, h3, hk f m a m' h1⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end

/-- `Dups` of a function's body, once its name is unfolded: binds of reads,
then the copy. -/
macro "dups_run" : tactic => `(tactic| (
  intros
  repeat first
    | exact Dups.ta_xstrndup _ _ _
    | exact Dups.done (Dups.ta_xstrndup _ _ _)
    | exact Reads.pure _
    | exact Reads.load _
    | exact Reads.loadByte _
    | exact Reads.add _ _ _
    | exact Reads.lift _
    | refine Dups.bind ?_ fun _ => ?_
    | refine Reads.forIn_fuel fun _ _ => ?_
    | refine Reads.ite ?_ ?_
    | refine Reads.bind ?_ fun _ => ?_))

end Equiv
