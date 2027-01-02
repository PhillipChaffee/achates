import Equiv.Closing
import Equiv.HostSeen
import Equiv.InwardMisc
import Equiv.KeepsSeen
import Equiv.QuietSeen
import Equiv.SimWorld
/-!
# Closing and freeing streams in a world that goes on between calls

What `Equiv/Closing.lean` says of `free_stream` and of the closing functions
that call it back, with how the world outside is seen after each call. The
rules for the C memory are those of that file and of `Equiv/Freed.lean`.

`talloc_free` is the C's own, which asks the world nothing, but a method of
the port's world (`Host.Seen.tallocFree`): its answer must leave the world
seen as it was.
-/

namespace Equiv
open Achates

/-- The port's `talloc_free` leaves the world seen as it was. The C's works on
its own memory alone. -/
def Host.Seen.tallocFree {H S : Type} (sees : Nat → H → Prop) (f : H → S → Aeneas.Std.Result H) : Prop :=
  ∀ n h s h1, sees n h → f h s = .ok h1 → sees n h1

theorem Host.Seen.tallocFree_still {H S : Type} (f : H → S → Aeneas.Std.Result H) : tallocFree Still f :=
  fun _ _ _ _ _ _ => trivial

/-- So does that of the world whose `talloc_free` always returns. -/
theorem Host.Seen.tallocFree_frees {H : Type} {sees : Nat → H → Prop} {inst : rmpv_stream.host.Host H}
    (hf : tallocFree sees inst.talloc_free) : tallocFree sees (frees inst).talloc_free := by
  intro n h s h1 hw he
  change Aeneas.Std.Result.ok (freedState inst h s) = .ok h1 at he
  simp only [Aeneas.Std.Result.ok.injEq] at he
  subst he
  change sees n (freedState inst h s)
  unfold freedState
  split
  · rename_i e
    exact hf n h s _ hw e.choose_spec
  · exact hw

/-! ## `ta_free_run` -/

/-- `ta_free_run` of a tree, where running a destructor leaves the world seen
as it was. -/
theorem KeepsSeen.ta_free_run {S : Nat → Prop} {run : Ptr → Ptr → M Unit} (hr : ∀ d s, KeepsSeen S (run d s))
    (p : Ptr) : KeepsSeen S (Talloc.ta_free_run run p) := by
  unfold Talloc.ta_free_run
  repeat' first
    | exact hr _ _
    | refine KeepsSeen.bind (hr _ _) (fun _ => ?_)
    | (with_reducible refine KeepsSeen.bind ?_ (fun _ => ?_))
    | split
    | exact Inward.keeps_seen (by inward)

/-- `ta_free_run` with a `run` that is known of `aesPrivDtor` alone: either it
is the same, or another destructor was to run. -/
theorem ta_free_run_or (run : Ptr → Ptr → M Unit) (p : Ptr) (m : Mem) :
    (Talloc.ta_free_run (fun d s => if d = aesPrivDtor then run d s else throw .outOfFuel) p).run m =
        (Talloc.ta_free_run run p).run m ∨
      (Talloc.ta_free_run (fun d s => if d = aesPrivDtor then run d s else throw .outOfFuel) p).run m =
        .error .outOfFuel := by
  unfold Talloc.ta_free_run
  simp only [StateT.run_bind]
  rcases (Talloc.block "ta_free" p).run m with e | ⟨_ | b, m1⟩
  · exact .inl rfl
  · exact .inl rfl
  · change (match Talloc.destructors m1 (Talloc.descendants m1 b) with
      | [] => _
      | [(i, d)] => _
      | _ => _ : M Unit).run m1 = (match Talloc.destructors m1 (Talloc.descendants m1 b) with
      | [] => _
      | [(i, d)] => _
      | _ => _ : M Unit).run m1 ∨ (match Talloc.destructors m1 (Talloc.descendants m1 b) with
      | [] => _
      | [(i, d)] => _
      | _ => _ : M Unit).run m1 = _
    rcases Talloc.destructors m1 (Talloc.descendants m1 b) with _ | ⟨⟨i, d⟩, _ | ⟨_, _⟩⟩
    · exact .inl rfl
    · by_cases hd : d = aesPrivDtor
      · subst hd
        exact .inl rfl
      · refine .inr ?_
        simp only [if_neg hd]
        rfl
    · exact .inl rfl

/-- `run_free_closed` in a world that goes on. -/
theorem run_free_closed_w {S : Nat → Prop} {m m1 : Mem} {b : Nat} {rs : List Nat} {run : Ptr → Ptr → M Unit}
    (ht : TaTree m b) (hc : Closed m m1 b rs)
    (hd : ∀ i, InTree m b i → ∀ r ∈ rs, ¬ InTree m r i)
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M))
    (hk : ∀ s, KeepsSeen S (run aesPrivDtor s)) (hs : S m1.world) :
    (∃ m', (Talloc.ta_free_run run (.obj b 0)).run m1 = .ok ((), m') ∧ Freed m m' (b :: rs) ∧ S m'.world) ∨
      ∃ e, (Talloc.ta_free_run run (.obj b 0)).run m1 = .error e ∧ Undefined e := by
  refine (run_free_closed ht hc hd hrun).imp_left fun ⟨m', h1, h2⟩ => ⟨m', h1, h2, ?_⟩
  have hk' : ∀ d s, KeepsSeen S (if d = aesPrivDtor then run d s else throw .outOfFuel) := fun d s => by
    split
    · rename_i h
      subst h
      exact hk s
    · exact (Inward.throw _).keeps_seen
  rcases ta_free_run_or run (.obj b 0) m1 with h | h
  · exact KeepsSeen.ta_free_run hk' _ m1 () m' hs (h.trans h1)
  · rcases run_free_closed (run := fun d s => if d = aesPrivDtor then run d s else throw .outOfFuel) ht hc hd
      (fun M i hi => by rw [if_pos rfl]; exact hrun M i hi) with ⟨_, h3, -⟩ | ⟨e, h3, hu⟩
    · cases h.symm.trans h3
    · cases h.symm.trans h3
      cases hu

/-! ## A stream and the streams it keeps -/

/-- `KidCalls` in a world that goes on: what the closing function of a struct may take of the calls on the structs
`ks` it keeps, from the memory `M`, where `m` is the memory the facts are
about: after the calls on those before place `k`, whatever the struct reads
itself is as it was (`keep`), and the call on the one at place `k` agrees with
the port's and frees its trees too (`call`). -/
structure KidCallsSeen {V σ : Type} (sees : Nat → σ → Prop) (m M : Mem) (own : Nat → Prop) (ks : List (Ptr × V))
    (rss : Nat → List Nat) (free : Ptr → Achates.M Unit)
    (close : σ → V → Aeneas.Std.Result σ) : Prop where
  keep : ∀ k, k ≤ ks.length → ∀ M', Freed M M' (rootsTo rss k) → KeepsIn m M' own
  call : ∀ k (h : k < ks.length) M', Freed M M' (rootsTo rss k) → ∀ s, sees M'.world s →
    Agree (fun _ m' y => Freed M m' (rootsTo rss (k + 1)) ∧ sees m'.world y) ((free (ks[k]'h).1).run M')
      (close s (ks[k]'h).2)

section
variable {V σ : Type} {sees : Nat → σ → Prop} {Node : Mem → Nat → V → (Nat → Prop) → List Nat → Prop}
  {Kids : Mem → (Nat → Prop) → Ptr → V → List (Ptr × V) → Prop}

/-- `wraps_calls` in a world that goes on: what the calls on the structs one struct keeps do, from what the theorem
says of each (`ih`). -/
theorem wraps_calls_w {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result σ}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    {m : Mem} {own us : Nat → Prop} {ks : List (Ptr × V)} {rss : Nat → List Nat}
    {uss : Nat → Nat → Prop}
    (hw : ∀ k (h : k < ks.length), Wraps Node Kids m (ks[k]'h).1 (ks[k]'h).2 (rss k) (uss k))
    (hs : ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree m r i →
      ¬ own i ∧ ∀ j, j < ks.length → j ≠ k → ¬ uss j i)
    (ho : ∀ i, own i → us i) (hu : ∀ k, k < ks.length → ∀ i, uss k i → us i)
    (ih : ∀ k (h : k < ks.length) M, KeepsIn m M (uss k) → ∀ fuel, (rss k).length < fuel → ∀ s, sees M.world s →
      Agree (fun _ m' y => Freed M m' (rss k) ∧ sees m'.world y) ((free fuel (ks[k]'h).1).run M) (close s (ks[k]'h).2))
    {M : Mem} (hK : KeepsIn m M us) {fuel : Nat} (hf : (rootsTo rss ks.length).length < fuel) :
    KidCallsSeen sees m M own ks rss (free fuel) close ∧ ks.length < fuel ∧ KeepsIn m M own ∧
      ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree M r i ↔ InTree m r i := by
  have hown : KeepsIn m M own := keeps_mono hK ho
  have htk : ∀ k (h : k < ks.length), ∀ r ∈ rss k, ∀ i, InTree m r i → uss k i :=
    fun k h => wraps_tree tree (hw k h)
  have hT : ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree M r i ↔ InTree m r i :=
    fun k h r hr => inTree_keeps (keeps_mono hK (hu k h)) (htk k h r hr)
  refine ⟨⟨fun k hk M' hF => ?_, fun k hk M' hF s hw1 => ?_⟩, ?_, hown, hT⟩
  · refine keeps_trans hown (keeps_freed hF fun i hi r hr ht => ?_)
    obtain ⟨j, hj, hr⟩ := mem_rootsTo.mp hr
    have hj' : j < ks.length := Nat.lt_of_lt_of_le hj hk
    exact (hs j hj' r hr i ((hT j hj' r hr i).mp ht)).1 hi
  · have hKk : KeepsIn m M' (uss k) := by
      refine keeps_trans (keeps_mono hK (hu k hk)) (keeps_freed hF fun i hi r hr ht => ?_)
      obtain ⟨j, hj, hr⟩ := mem_rootsTo.mp hr
      have hj' : j < ks.length := Nat.lt_trans hj hk
      exact (hs j hj' r hr i ((hT j hj' r hr i).mp ht)).2 k hk (Nat.ne_of_gt hj) hi
    refine agree_mono (ih k hk M' hKk fuel
      (Nat.lt_of_le_of_lt (length_rootsTo_le hk) hf) s hw1) fun _ m' _ ⟨hF', hw2⟩ => ?_
    rw [rootsTo_succ]
    refine ⟨?_, hw2⟩
    refine freed_trans hF hF' fun r hr i => ?_
    exact (inTree_keeps hKk (htk k hk r hr) i).trans (hT k hk r hr i).symm
  · exact Nat.lt_of_le_of_lt (le_length_rootsTo fun k hk => wraps_pos (hw k hk)) hf

/-- `wraps_agree` in a world that goes on: `step` is one struct's
call at one more fuel, with what the calls on those it keeps do. -/
theorem wraps_agree_w {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result σ}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    (step : ∀ (m M : Mem) (fuel b : Nat) (v : V) (own : Nat → Prop) (xs : List Nat)
      (ks : List (Ptr × V)) (rss : Nat → List Nat), Node m b v own xs → Kids m own (.obj b 0) v ks → KeepsIn m M own →
      ks.length < fuel → KidCallsSeen sees m M own ks rss (free fuel) close →
      (∀ i, InTree M b i → ∀ r ∈ rootsTo rss ks.length, ¬ InTree M r i) → ∀ s, sees M.world s →
      Agree (fun _ m' y => Freed M m' (b :: (xs ++ rootsTo rss ks.length)) ∧ sees m'.world y)
        ((free (fuel + 1) (.obj b 0)).run M) (close s v))
    {m : Mem} {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) :
    ∀ M, KeepsIn m M us → ∀ fuel, rs.length < fuel → ∀ s, sees M.world s →
      Agree (fun _ m' y => Freed M m' rs ∧ sees m'.world y) ((free fuel p).run M) (close s v) := by
  induction h with
  | @mk b v own us xs ks rss uss hn hk hw hs ho hu ih =>
    intro M hK fuel hf s hw1
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hf : xs.length + (rootsTo rss ks.length).length + 1 < fuel + 1 := by
      rw [List.length_cons, List.length_append] at hf
      exact hf
    obtain ⟨hc, hl, hown, hT⟩ := wraps_calls_w (free := free) (close := close) tree hw hs ho hu ih hK
      (fuel := fuel) (by omega)
    refine step m M fuel b v own xs ks rss hn hk hown hl hc (fun i hi r hr ht => ?_) s hw1
    obtain ⟨j, hj, hr⟩ := mem_rootsTo.mp hr
    exact (hs j hj r hr i ((hT j hj r hr i).mp ht)).1
      (tree hn b (by simp) i ((inTree_keeps hown (tree hn b (by simp)) i).mp hi))

/-- `wraps_closer` in a world that goes on: what the theorem of a closing function takes of `Wraps`: the struct's own
part, those it keeps, and what the calls on them do. -/
theorem wraps_closer_w {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result σ}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    {m : Mem}
    (all : ∀ {p v rs us}, Wraps Node Kids m p v rs us → ∀ M, KeepsIn m M us →
      ∀ fuel, rs.length < fuel → ∀ s, sees M.world s →
      Agree (fun _ m' y => Freed M m' rs ∧ sees m'.world y) ((free fuel p).run M) (close s v))
    {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) :
    ∃ b own xs ks rss, p = .obj b 0 ∧ rs = b :: (xs ++ rootsTo rss ks.length) ∧ Node m b v own xs ∧
      Kids m own (.obj b 0) v ks ∧ ∀ fuel, rs.length ≤ fuel →
        ks.length < fuel ∧ KidCallsSeen sees m m own ks rss (free fuel) close := by
  cases h with
  | @mk b v own us xs ks rss uss hn hk hw hs ho hu =>
    refine ⟨b, own, xs, ks, rss, rfl, rfl, hn, hk, fun fuel hf => ?_⟩
    have hf : xs.length + (rootsTo rss ks.length).length + 1 ≤ fuel := by
      rw [List.length_cons, List.length_append] at hf
      exact hf
    obtain ⟨hc, hl, -, -⟩ := wraps_calls_w (free := free) (close := close) tree hw hs ho hu
      (fun k hk M hK fuel hf s hw1 => all (hw k hk) M hK fuel hf s hw1) (keeps_refl m us)
      (fuel := fuel) (by omega)
    exact ⟨hl, hc⟩

end

/-! ## `free_stream` -/

/-- The destructor `freeField` leaves the world seen as it was, where the
function it calls does. -/
theorem KeepsSeen.freeField {S : Nat → Prop} {byte : Int} {free : Ptr → M Unit} (hf : ∀ p, KeepsSeen S (free p))
    (p : Ptr) : KeepsSeen S (Equiv.freeField byte free p) := by
  unfold Equiv.freeField
  keeps_seen

/-- `freeStruct_agree` in a world that goes on: a struct closed by the function its member holds, or by none, and freed. -/
theorem freeStruct_agree_w {β : Type} {S : Nat → β → Prop} {byte : Int} {call run : Ptr → Ptr → M Unit} {b : Nat}
    {m : Mem} {f : Ptr} {rs : List Nat} {r : Aeneas.Std.Result β}
    (hf : FieldIs m (.obj b 0) byte Ptr f) (ht : TaTree m b)
    (hd : ∀ i, InTree m b i → ∀ r ∈ rs, ¬ InTree m r i)
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M))
    (hk : ∀ y s, KeepsSeen (S · y) (run aesPrivDtor s))
    (hcall : (f = .null ∧ rs = [] ∧ ∃ y, r = .ok y ∧ S m.world y) ∨
      (f ≠ .null ∧ Agree (fun _ m1 y => Closed m m1 b rs ∧ S m1.world y) ((call f (.obj b 0)).run m) r)) :
    Agree (fun _ m' y => Freed m m' (b :: rs) ∧ S m'.world y) ((freeStruct byte call run (.obj b 0)).run m) r := by
  obtain ⟨q, hq, hl⟩ := hf
  have hrest : ∀ m1, Closed m m1 b rs → ∀ y : β, S m1.world y → Agree (fun _ m' y => Freed m m' (b :: rs) ∧ S m'.world y)
      ((do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run m1) (.ok y) := by
    intro m1 hc y hy
    rcases run_free_closed_w (S := (S · y)) ht hc hd hrun (hk _) hy with ⟨m', hm', hF⟩ | ⟨e, he, hue⟩
    · refine .inl ⟨(), m', ?_, y, rfl, hF⟩
      rw [StateT.run_bind, hm']
      rfl
    · refine .inr (.inl ⟨e, ?_, hue⟩)
      rw [StateT.run_bind, he]
      rfl
  rcases hcall with ⟨rfl, rfl, y, rfl, hy⟩ | ⟨hne, hc⟩
  · have h : (freeStruct byte call run (.obj b 0)).run m =
        (do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run m := by
      unfold freeStruct
      simp only [ptr_bne_null (Ptr.noConfusion : Ptr.obj b 0 ≠ .null), bne_iff_ne, ne_eq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hq, hl, except_bind_ok,
        not_true_eq_false]
    rw [h]
    exact hrest m (closed_of_freed (freed_refl m) (taTree_lt ht) (fun _ h => by cases h)) y hy
  · have h : (freeStruct byte call run (.obj b 0)).run m =
        (call f (.obj b 0)).run m >>= fun p =>
          (do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run p.2 := by
      unfold freeStruct
      simp only [ptr_bne_null (Ptr.noConfusion : Ptr.obj b 0 ≠ .null), bne_iff_ne, ne_eq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hq, hl, except_bind_ok,
        hne, not_false_eq_true]
    rw [h]
    exact agree_bind_left hc fun _ m1 y ⟨hc', hy⟩ => hrest m1 hc' y hy

/-- `agree_freed` in a world that goes on. -/
theorem agree_freed_w {α β γ : Type} {R : α → Mem → Prop} {S : Nat → β → Prop} {S' : Nat → γ → Prop}
    {x : Except Err (α × Mem)} {r : Aeneas.Std.Result β} {f : β → Aeneas.Std.Result γ}
    (h : Agree (fun a m' y => R a m' ∧ S m'.world y) x r)
    (hf : ∀ y, r = .ok y → ∃ z, f y = .ok z ∧ ∀ n, S n y → S' n z) :
    Agree (fun a m' z => R a m' ∧ S' m'.world z) x (r >>= f) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq, hs⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · obtain ⟨z, hz, hsz⟩ := hf y rfl
    exact .inl ⟨a, m', rfl, z, by rw [result_bind_ok]; exact hz, hq, hsz _ hs⟩
  · exact .inr (.inl ⟨e, rfl, hu⟩)
  · exact .inr (.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)

/-! ## The closing functions of the backends that wrap -/

/-- `OneClosed` with the state of the port's world in what it returns, `st`. -/
def OneClosedSeen {σ V γ : Type} (st : γ → σ) (close : σ → V → Aeneas.Std.Result σ) (s : σ) (x : Option V)
    (r : Aeneas.Std.Result γ) (Q : γ → Prop) : Prop :=
  match x with
  | none => ∃ y, r = .ok y ∧ Q y ∧ st y = s
  | some v => ∃ g : σ → Aeneas.Std.Result γ, r = (close s v >>= g) ∧ ∀ z, ∃ y, g z = .ok y ∧ Q y ∧ st y = z

section
variable {σ V γ : Type} {sees : Nat → σ → Prop} {st : γ → σ} {m M : Mem} {own : Nat → Prop} {p q : Ptr}
  {slot byte : Int} {x : Option V} {ks : List (Ptr × V)} {rss : Nat → List Nat} {free : Ptr → Achates.M Unit}
  {close : σ → V → Aeneas.Std.Result σ} {s : σ} {r : Aeneas.Std.Result γ} {Q : γ → Prop}

/-- `oneKid_agree` in a world that goes on: the call on the one struct a record keeps, or on NULL. -/
theorem oneKid_agree_w {i : Ptr} (hk : OneKid m q byte x ks) (hi : FieldIs m q byte Ptr i)
    (calls : KidCallsSeen sees m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosedSeen st close s x r Q) (hs : sees M.world s) :
    Agree (fun _ m1 y => (Freed M m1 (rootsTo rss ks.length) ∧ Q y) ∧ sees m1.world (st y))
      ((do free i; pure () : Achates.M Unit).run M) r := by
  have huniq : ∀ j, FieldIs m q byte Ptr j → i = j := by
    intro j hj
    obtain ⟨a, ha, hla⟩ := hi
    obtain ⟨a', ha', hla'⟩ := hj
    rw [ha] at ha'
    cases ha'
    rw [hla] at hla'
    cases hla'
    rfl
  cases x with
  | none =>
    obtain ⟨rfl, h0⟩ := hk
    obtain ⟨y, rfl, hy, rfl⟩ := hr
    cases huniq _ h0
    refine .inl ⟨(), M, ?_, y, rfl, ⟨?_, hy⟩, hs⟩
    · rw [StateT.run_bind, hnull]; rfl
    · exact freed_refl M
  | some v =>
    obtain ⟨j, rfl, hj⟩ := hk
    obtain ⟨g, rfl, hg⟩ := hr
    cases huniq _ hj
    have hc := calls.call 0 Nat.one_pos M (freed_refl M) s hs
    rw [StateT.run_bind]
    refine agree_bind hc fun _ m1 z ⟨hF, hw⟩ => ?_
    obtain ⟨y, hy, hq, rfl⟩ := hg z
    exact .inl ⟨(), m1, rfl, y, hy, ⟨hF, hq⟩, hw⟩

theorem closeAt_agree_w (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q)
    (hq : PtrIn own q) (hk : OneKid m q byte x ks) (calls : KidCallsSeen sees m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosedSeen st close s x r Q) (hs : sees M.world s) :
    Agree (fun _ m1 y => (Freed M m1 (rootsTo rss ks.length) ∧ Q y) ∧ sees m1.world (st y))
      ((closeAt slot byte free p).run M) r := by
  have ⟨i, hi⟩ : ∃ i, FieldIs m q byte Ptr i := by
    cases x with
    | none => exact ⟨_, hk.2⟩
    | some v => obtain ⟨i, -, hi⟩ := hk; exact ⟨i, hi⟩
  obtain ⟨a, ha, hla⟩ := fieldIs_keeps hM hp hslot
  obtain ⟨a', ha', hla'⟩ := fieldIs_keeps hM hq hi
  have h : (closeAt slot byte free p).run M = (do free i; pure () : Achates.M Unit).run M := by
    unfold closeAt
    simp only [StateT.run_bind, ha, hla, ha', hla', except_bind_ok]
  rw [h]
  exact oneKid_agree_w hk hi calls hnull hr hs

theorem closeFirst_agree_w (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q)
    (hq : PtrIn own q) (hk : OneKid m q 0 x ks) (calls : KidCallsSeen sees m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosedSeen st close s x r Q) (hs : sees M.world s) :
    Agree (fun _ m1 y => (Freed M m1 (rootsTo rss ks.length) ∧ Q y) ∧ sees m1.world (st y))
      ((closeFirst slot free p).run M) r := by
  have ⟨i, hi⟩ : ∃ i, FieldIs m q 0 Ptr i := by
    cases x with
    | none => exact ⟨_, hk.2⟩
    | some v => obtain ⟨i, -, hi⟩ := hk; exact ⟨i, hi⟩
  obtain ⟨a, ha, hla⟩ := fieldIs_keeps hM hp hslot
  have hla' := (fieldIs_zero.mp (fieldIs_keeps hM hq hi)).2
  have h : (closeFirst slot free p).run M = (do free i; pure () : Achates.M Unit).run M := by
    unfold closeFirst
    simp only [StateT.run_bind, ha, hla, hla', except_bind_ok]
  rw [h]
  exact oneKid_agree_w hk hi calls hnull hr hs

end

/-! ### The loop over an array -/

/-- `EachLoop` where the loop's result is the state after it. -/
structure EachLoopSeen {σ I V : Type} (free : σ → V → Aeneas.Std.Result σ)
    (go : I → σ → Aeneas.Std.Result σ) (elems : I → List V) (Q : σ → Prop) : Prop where
  step : ∀ s it x l, elems it = x :: l →
    ∃ it1, elems it1 = l ∧ go it s = (free s x >>= fun s1 => go it1 s1)
  stop : ∀ s it, elems it = [] → go it s = .ok s ∧ Q s

/-- The port's loop over the structs of a vector as Aeneas writes it, from its
equation (`h`). -/
theorem EachLoopSeen.of_eq {σ V : Type} {free : σ → Option V → Aeneas.Std.Result σ}
    {go : Aeneas.Std.alloc.vec.into_iter.IntoIter V → σ → Aeneas.Std.Result σ}
    (h : ∀ it s, go it s = do
      let (o, it1) ← Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next it
      match o with
      | none => .ok s
      | some _ =>
        let s1 ← free s o
        go it1 s1) :
    EachLoopSeen (fun s x => free s (some x)) go toCome (fun _ => True) where
  step := (EachLoop.of_eq h).step
  stop := by
    intro s it hl
    have hn : Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next it = .ok (none, it) := by
      unfold Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i hd tl hn
        cases hl.symm.trans hn
    refine ⟨?_, trivial⟩
    rw [h, hn, Aeneas.Std.bind_ok]
    rfl

section
variable {σ I V : Type} {sees : Nat → σ → Prop} {m M : Mem} {own : Nat → Prop} {p q : Ptr} {slot count : Int}
  {l : List V} {ks : List (Ptr × V)} {rss : Nat → List Nat} {free : Ptr → Achates.M Unit}
  {close : σ → V → Aeneas.Std.Result σ}
  {go : I → σ → Aeneas.Std.Result σ} {elems : I → List V} {Q : σ → Prop}

/-- `eachLoop_agree` in a world that goes on: the loop from place `k`: the structs before it are freed, and `it` has
those from it on. -/
theorem eachLoop_agree_w (hk : ArrayKids m own q 0 count l ks) (hq : PtrIn own q)
    (calls : KidCallsSeen sees m M own ks rss free close) (hgo : EachLoopSeen close go elems Q) :
    ∀ (j k : Nat), k + j = ks.length → ∀ (fuel : Nat), j < fuel → ∀ (M' : Mem),
      Freed M M' (rootsTo rss k) → ∀ (s : σ) (it : I), elems it = l.drop k → sees M'.world s →
      Agree (fun _ m1 y => (Freed M m1 (rootsTo rss ks.length) ∧ Q y) ∧ sees m1.world y)
        ((Fuel.loop (eachBody count free q) fuel (SInt.ofInt 32 (k : Int))).run M') (go it s) := by
  obtain ⟨hl, hlt, hcount, a, harr, hain, helem⟩ := hk
  have hlen : l.length = ks.length := by rw [← hl, List.length_map]
  intro j
  induction j with
  | zero =>
    intro k hkj fuel hf M' hF s it hit hw
    obtain rfl : k = ks.length := by omega
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hK := calls.keep _ (Nat.le_refl _) M' hF
    obtain ⟨hy, hq'⟩ := hgo.stop s it (by rw [hit]; exact List.drop_of_length_le (by omega))
    refine .inl ⟨SInt.ofInt 32 (ks.length : Int), M', ?_, s, hy, ⟨hF, hq'⟩, hw⟩
    unfold Fuel.loop
    rw [StateT.run_bind, run_eachBody_done (fieldIs_keeps hK hq hcount) (by
      change ¬ (SInt.ofInt 32 _).toInt < (SInt.ofInt 32 _).toInt; omega), except_bind_ok]
    rfl
  | succ j ih =>
    intro k hkj fuel hf M' hF s it hit hw
    have hklt : k < ks.length := by omega
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hK := calls.keep k (Nat.le_of_lt hklt) M' hF
    rw [List.drop_eq_getElem_cons (by omega)] at hit
    obtain ⟨it1, hit1, hgo'⟩ := hgo.step s it _ _ hit
    have hx : l[k]'(by omega) = (ks[k]'hklt).2 := by
      subst hl
      rw [List.getElem_map]
    rw [hgo', hx]
    unfold Fuel.loop
    rw [StateT.run_bind, run_eachBody_yield (fieldIs_keeps hK hq hcount) (fieldIs_keeps hK hq harr)
      (fieldIs_keeps hK hain (helem k hklt)) (by
        change (SInt.ofInt 32 _).toInt < (SInt.ofInt 32 _).toInt
        rw [close_toInt (by omega), close_toInt hlt]; omega) (by omega)]
    have hc := calls.call k hklt M' hF s hw
    rw [show ∀ (x : Except Err (Unit × Mem)) (f : Unit × Mem → Except Err (ForInStep I32 × Mem))
      (g : ForInStep I32 × Mem → Except Err (I32 × Mem)), (x >>= f) >>= g = x >>= fun a => f a >>= g
      from fun x f g => by cases x <;> rfl]
    refine agree_bind hc fun _ m1 y ⟨hF1, hw1⟩ => ?_
    rw [except_bind_ok]
    exact ih (k + 1) (by omega) fuel (by omega) m1 hF1 y it1 hit1 hw1

theorem closeEach_agree_w {fuel : Nat} {s : σ} {it : I} {ρ : Type}
    {f : σ → Aeneas.Std.Result ρ} {st : ρ → σ} {Q' : ρ → Prop} (hf : ∀ y, Q y → ∃ z, f y = .ok z ∧ Q' z ∧ st z = y)
    (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q) (hq : PtrIn own q)
    (hk : ArrayKids m own q 0 count l ks) (calls : KidCallsSeen sees m M own ks rss free close)
    (hfuel : ks.length < fuel) (hgo : EachLoopSeen close go elems Q) (hv : elems it = l)
    (hs : sees M.world s) :
    Agree (fun _ m1 z => (Freed M m1 (rootsTo rss ks.length) ∧ Q' z) ∧ sees m1.world (st z))
      ((closeEach slot count fuel free p).run M) (go it s >>= f) := by
  obtain ⟨a, ha, hla⟩ := fieldIs_keeps hM hp hslot
  have h : (closeEach slot count fuel free p).run M =
      ((Fuel.loop (eachBody count free q) fuel (0 : I32)).run M >>= fun r => .ok ((), r.2)) := by
    rw [closeEach_eq]
    simp only [StateT.run_bind, ha, hla, except_bind_ok]
    rfl
  rw [h]
  have hloop := eachLoop_agree_w hk hq calls hgo ks.length 0 (by omega) fuel hfuel M (freed_refl M) s it
    (by rw [hv]; rfl) hs
  exact agree_bind hloop fun _ m1 y ⟨⟨hF, hy⟩, hw⟩ => by
    obtain ⟨z, hz, hq', rfl⟩ := hf y hy
    exact .inl ⟨(), m1, rfl, z, hz, ⟨hF, hq'⟩, hw⟩

end

end Equiv
