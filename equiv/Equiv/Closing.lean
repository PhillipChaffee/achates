import Equiv.Frees
import Equiv.Keeps
import Equiv.AvioClose
import Equiv.Host
import Equiv.Loop
import Equiv.Chain
/-!
# Closing and freeing a stream and every stream it wraps

`free_stream` calls a stream's `close` function and frees the stream with
`talloc_free`. The closing functions of the backends that wrap other streams
(`stream_slice.c`, `stream_aes_ctr.c`, `stream_concat.c`) call `free_stream`
on those. Each stream is the root of a talloc tree of its own.

* `wraps_agree`: the induction over `Wraps` (`Equiv/Wraps.lean`). A step for
  one stream, given what the calls on the streams it keeps do (`KidCalls`),
  gives `free_stream` on all of them, at any fuel above their number.
* `freeStruct`, `closeAt`, `closeFirst`, `closeEach`, `freeField`: the C code
  of `free_stream`, of the three closing functions and of the destructor, with
  the functions they call left open; each emitted function is one of them by
  `rfl`. The lemmas named `.._agree` run them against the port's.

Only the proofs of the functions that free a stream import this module.
-/

namespace Equiv
open Achates

/-- `stream_aes_ctr.c`'s `priv_destructor`: `av_free` on the pointer member at
byte `byte` of the record it is given. -/
def freeField (byte : Int) (free : Ptr → M Unit) (ptr : Ptr) : M Unit := do
  let mut ptr_v : Ptr := ptr
  let mut p_1 : Ptr := ptr_v
  let t1 : Ptr ← Ptr.add p_1 1 byte
  let t2 : Ptr ← Mem.load Ptr t1
  free t2
  pure ()

theorem run_freeField {free : Ptr → M Unit} {byte : Int} {M : Mem} {p : Ptr} (hf : Host.avFree free)
    (h : ∃ x, FieldIs M p byte Ptr x ∧ Outside x) : QuietRun M ((freeField byte free p).run M) := by
  obtain ⟨x, ⟨q, hq, hl⟩, hout⟩ := h
  have hrun : (freeField byte free p).run M =
      (free x).run M >>= fun r => (pure () : Achates.M Unit).run r.2 := by
    unfold freeField
    simp only [StateT.run_bind, hq, hl, except_bind_ok]
  rw [hrun]
  rcases hf M x hout with ⟨M', hM', hu⟩ | ⟨e, he, hue⟩
  · exact .inl ⟨M', by rw [hM']; rfl, hu⟩
  · exact .inr ⟨e, by rw [he]; rfl, hue⟩

/-! ## The contexts of the world that closing functions free -/

/-- An open context that is kept is still one. -/
theorem CtxAt.keeps {m M : Mem} {U : Nat → Prop} {i : Nat} (h : CtxAt m i) (hK : KeepsIn m M U) (hi : U i) :
    CtxAt M i :=
  ⟨by rw [hK.2.1 i h.lt hi]; exact h.1, fun j blk hb hl => h.2 j blk (hK.2.2 j blk hb hl) hl⟩

/-- A context is in no talloc tree. -/
theorem apart_contexts {M : Mem} {b : Nat} {xs rs : List Nat} (ht : TaTree M b) (hx : ∀ x ∈ xs, CtxAt M x)
    (hd : ∀ i, InTree M b i → ∀ r ∈ rs, ¬ InTree M r i) :
    ∀ i, InTree M b i → ∀ r ∈ xs ++ rs, ¬ InTree M r i := by
  intro i hi r hr h
  rcases List.mem_append.mp hr with hr | hr
  · obtain rfl := (hx r hr).alone h
    obtain ⟨x, h1, -, h2⟩ := inTree_block ht.1 hi
    obtain ⟨⟨y, h1', -, h3, -⟩, -⟩ := hx i hr
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    rw [h3.1] at h2; cases h2
  · exact hd i hi r hr h

/-! ## A stream and the streams it keeps -/

/-- The roots of the structs `ks` before place `k`. -/
abbrev rootsTo (rss : Nat → List Nat) (k : Nat) : List Nat := (List.range k).flatMap rss

theorem rootsTo_succ (rss : Nat → List Nat) (k : Nat) :
    rootsTo rss (k + 1) = rootsTo rss k ++ rss k := by
  simp [rootsTo, List.range_succ]

theorem mem_rootsTo {rss : Nat → List Nat} {k r : Nat} :
    r ∈ rootsTo rss k ↔ ∃ j, j < k ∧ r ∈ rss j := by
  simp [rootsTo]

/-- What the closing function of a struct may take of the calls on the structs
`ks` it keeps, from the memory `M`, where `m` is the memory the facts are
about: after the calls on those before place `k`, whatever the struct reads
itself is as it was (`keep`), and the call on the one at place `k` agrees with
the port's and frees its trees too (`call`). -/
structure KidCalls {V β σ : Type} (m M : Mem) (own : Nat → Prop) (ks : List (Ptr × V))
    (rss : Nat → List Nat) (free : Ptr → Achates.M Unit)
    (close : σ → V → Aeneas.Std.Result β) : Prop where
  keep : ∀ k, k ≤ ks.length → ∀ M', Freed M M' (rootsTo rss k) → KeepsIn m M' own
  call : ∀ k (h : k < ks.length) M', Freed M M' (rootsTo rss k) → ∀ s,
    Agree (fun _ m' _ => Freed M m' (rootsTo rss (k + 1))) ((free (ks[k]'h).1).run M')
      (close s (ks[k]'h).2)

section
variable {V β σ : Type} {Node : Mem → Nat → V → (Nat → Prop) → List Nat → Prop}
  {Kids : Mem → (Nat → Prop) → Ptr → V → List (Ptr × V) → Prop}

theorem wraps_pos {m : Mem} {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) : 0 < rs.length := by
  cases h; exact Nat.succ_pos _

/-- Every tree the calls free is in what the structs read. -/
theorem wraps_tree (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    {m : Mem} {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) : ∀ r ∈ rs, ∀ i, InTree m r i → us i := by
  induction h with
  | mk hn _ _ _ ho hu ih =>
    intro r hr i hi
    rw [← List.cons_append] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ho i (tree hn r hr i hi)
    · obtain ⟨j, hj, hr⟩ := mem_rootsTo.mp hr
      exact hu j hj i (ih j hj r hr i hi)

theorem length_rootsTo_le {rss : Nat → List Nat} {k n : Nat} (hk : k < n) :
    (rss k).length ≤ (rootsTo rss n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rootsTo_succ, List.length_append]
    by_cases h : k = n
    · subst h; omega
    · have := ih (by omega); omega

theorem le_length_rootsTo {rss : Nat → List Nat} {n : Nat} (h : ∀ k, k < n → 0 < (rss k).length) :
    n ≤ (rootsTo rss n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rootsTo_succ, List.length_append]
    have := ih fun k hk => h k (by omega)
    have := h n (by omega)
    omega

/-- What the calls on the structs one struct keeps do, from what the theorem
says of each (`ih`). -/
theorem wraps_calls {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result β}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    {m : Mem} {own us : Nat → Prop} {ks : List (Ptr × V)} {rss : Nat → List Nat}
    {uss : Nat → Nat → Prop}
    (hw : ∀ k (h : k < ks.length), Wraps Node Kids m (ks[k]'h).1 (ks[k]'h).2 (rss k) (uss k))
    (hs : ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree m r i →
      ¬ own i ∧ ∀ j, j < ks.length → j ≠ k → ¬ uss j i)
    (ho : ∀ i, own i → us i) (hu : ∀ k, k < ks.length → ∀ i, uss k i → us i)
    (ih : ∀ k (h : k < ks.length) M, KeepsIn m M (uss k) → ∀ fuel, (rss k).length < fuel → ∀ s,
      Agree (fun _ m' _ => Freed M m' (rss k)) ((free fuel (ks[k]'h).1).run M) (close s (ks[k]'h).2))
    {M : Mem} (hK : KeepsIn m M us) {fuel : Nat} (hf : (rootsTo rss ks.length).length < fuel) :
    KidCalls m M own ks rss (free fuel) close ∧ ks.length < fuel ∧ KeepsIn m M own ∧
      ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree M r i ↔ InTree m r i := by
  have hown : KeepsIn m M own := keeps_mono hK ho
  have htk : ∀ k (h : k < ks.length), ∀ r ∈ rss k, ∀ i, InTree m r i → uss k i :=
    fun k h => wraps_tree tree (hw k h)
  have hT : ∀ k, k < ks.length → ∀ r ∈ rss k, ∀ i, InTree M r i ↔ InTree m r i :=
    fun k h r hr => inTree_keeps (keeps_mono hK (hu k h)) (htk k h r hr)
  refine ⟨⟨fun k hk M' hF => ?_, fun k hk M' hF s => ?_⟩, ?_, hown, hT⟩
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
      (Nat.lt_of_le_of_lt (length_rootsTo_le hk) hf) s) fun _ m' _ hF' => ?_
    rw [rootsTo_succ]
    refine freed_trans hF hF' fun r hr i => ?_
    exact (inTree_keeps hKk (htk k hk r hr) i).trans (hT k hk r hr i).symm
  · exact Nat.lt_of_le_of_lt (le_length_rootsTo fun k hk => wraps_pos (hw k hk)) hf

/-- `free` on a struct and each it keeps, by induction: `step` is one struct's
call at one more fuel, with what the calls on those it keeps do. -/
theorem wraps_agree {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result β}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    (step : ∀ (m M : Mem) (fuel b : Nat) (v : V) (own : Nat → Prop) (xs : List Nat)
      (ks : List (Ptr × V)) (rss : Nat → List Nat), Node m b v own xs → Kids m own (.obj b 0) v ks → KeepsIn m M own →
      ks.length < fuel → KidCalls m M own ks rss (free fuel) close →
      (∀ i, InTree M b i → ∀ r ∈ rootsTo rss ks.length, ¬ InTree M r i) → ∀ s,
      Agree (fun _ m' _ => Freed M m' (b :: (xs ++ rootsTo rss ks.length)))
        ((free (fuel + 1) (.obj b 0)).run M) (close s v))
    {m : Mem} {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) :
    ∀ M, KeepsIn m M us → ∀ fuel, rs.length < fuel → ∀ s,
      Agree (fun _ m' _ => Freed M m' rs) ((free fuel p).run M) (close s v) := by
  induction h with
  | @mk b v own us xs ks rss uss hn hk hw hs ho hu ih =>
    intro M hK fuel hf s
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hf : xs.length + (rootsTo rss ks.length).length + 1 < fuel + 1 := by
      rw [List.length_cons, List.length_append] at hf
      exact hf
    obtain ⟨hc, hl, hown, hT⟩ := wraps_calls (free := free) (close := close) tree hw hs ho hu ih hK
      (fuel := fuel) (by omega)
    refine step m M fuel b v own xs ks rss hn hk hown hl hc (fun i hi r hr ht => ?_) s
    obtain ⟨j, hj, hr⟩ := mem_rootsTo.mp hr
    exact (hs j hj r hr i ((hT j hj r hr i).mp ht)).1
      (tree hn b (by simp) i ((inTree_keeps hown (tree hn b (by simp)) i).mp hi))

/-- What the theorem of a closing function takes of `Wraps`: the struct's own
part, those it keeps, and what the calls on them do. -/
theorem wraps_closer {free : Nat → Ptr → M Unit} {close : σ → V → Aeneas.Std.Result β}
    (tree : ∀ {m b v own xs}, Node m b v own xs → ∀ r ∈ b :: xs, ∀ i, InTree m r i → own i)
    {m : Mem}
    (all : ∀ {p v rs us}, Wraps Node Kids m p v rs us → ∀ M, KeepsIn m M us →
      ∀ fuel, rs.length < fuel → ∀ s,
      Agree (fun _ m' _ => Freed M m' rs) ((free fuel p).run M) (close s v))
    {p : Ptr} {v : V} {rs : List Nat} {us : Nat → Prop}
    (h : Wraps Node Kids m p v rs us) :
    ∃ b own xs ks rss, p = .obj b 0 ∧ rs = b :: (xs ++ rootsTo rss ks.length) ∧ Node m b v own xs ∧
      Kids m own (.obj b 0) v ks ∧ ∀ fuel, rs.length ≤ fuel →
        ks.length < fuel ∧ KidCalls m m own ks rss (free fuel) close := by
  cases h with
  | @mk b v own us xs ks rss uss hn hk hw hs ho hu =>
    refine ⟨b, own, xs, ks, rss, rfl, rfl, hn, hk, fun fuel hf => ?_⟩
    have hf : xs.length + (rootsTo rss ks.length).length + 1 ≤ fuel := by
      rw [List.length_cons, List.length_append] at hf
      exact hf
    obtain ⟨hc, hl, -, -⟩ := wraps_calls (free := free) (close := close) tree hw hs ho hu
      (fun k hk M hK fuel hf s => all (hw k hk) M hK fuel hf s) (keeps_refl m us)
      (fuel := fuel) (by omega)
    exact ⟨hl, hc⟩

end

/-! ## `free_stream` -/

/-- `free_stream`'s code: a call through the pointer member at byte `byte`,
when it is not NULL, and `talloc_free`; `call` is what the emitted function
does at the pointer, and `run` what `ta_free_run` runs a destructor with. -/
def freeStruct (byte : Int) (call run : Ptr → Ptr → M Unit) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  if (!(s_v != Ptr.null)) then
    return ()
  let t1 : Ptr ← Ptr.add s_v 1 byte
  let t2 : Ptr ← Mem.load Ptr t1
  if (t2 != Ptr.null) then
    let t3 : Ptr ← Ptr.add s_v 1 byte
    let t4 : Ptr ← Mem.load Ptr t3
    call t4 s_v
  Talloc.ta_free_run run s_v
  pure ()

theorem run_freeStruct_null (byte : Int) (call run : Ptr → Ptr → M Unit) (m : Mem) :
    (freeStruct byte call run .null).run m = .ok ((), m) := rfl

theorem ptr_bne_null {f : Ptr} (h : f ≠ .null) : (f != Ptr.null) = true := by
  simpa using h

/-- A struct closed by the function its member holds, or by none, and freed. -/
theorem freeStruct_agree {β : Type} {byte : Int} {call run : Ptr → Ptr → M Unit} {b : Nat}
    {m : Mem} {f : Ptr} {rs : List Nat} {r : Aeneas.Std.Result β}
    (hf : FieldIs m (.obj b 0) byte Ptr f) (ht : TaTree m b)
    (hd : ∀ i, InTree m b i → ∀ r ∈ rs, ¬ InTree m r i)
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M))
    (hcall : (f = .null ∧ rs = [] ∧ ∃ y, r = .ok y) ∨
      (f ≠ .null ∧ Agree (fun _ m1 _ => Closed m m1 b rs) ((call f (.obj b 0)).run m) r)) :
    Agree (fun _ m' _ => Freed m m' (b :: rs)) ((freeStruct byte call run (.obj b 0)).run m) r := by
  obtain ⟨q, hq, hl⟩ := hf
  have hrest : ∀ m1, Closed m m1 b rs → ∀ y : β, Agree (fun _ m' _ => Freed m m' (b :: rs))
      ((do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run m1) (.ok y) := by
    intro m1 hc y
    rcases run_free_closed ht hc hd hrun with ⟨m', hm', hF⟩ | ⟨e, he, hue⟩
    · refine .inl ⟨(), m', ?_, y, rfl, hF⟩
      rw [StateT.run_bind, hm']
      rfl
    · refine .inr (.inl ⟨e, ?_, hue⟩)
      rw [StateT.run_bind, he]
      rfl
  rcases hcall with ⟨rfl, rfl, y, rfl⟩ | ⟨hne, hc⟩
  · have h : (freeStruct byte call run (.obj b 0)).run m =
        (do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run m := by
      unfold freeStruct
      simp only [ptr_bne_null (Ptr.noConfusion : Ptr.obj b 0 ≠ .null), bne_iff_ne, ne_eq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hq, hl, except_bind_ok,
        not_true_eq_false]
    rw [h]
    exact hrest m (closed_of_freed (freed_refl m) (taTree_lt ht) (fun _ h => by cases h)) y
  · have h : (freeStruct byte call run (.obj b 0)).run m =
        (call f (.obj b 0)).run m >>= fun p =>
          (do Talloc.ta_free_run run (.obj b 0); pure () : M Unit).run p.2 := by
      unfold freeStruct
      simp only [ptr_bne_null (Ptr.noConfusion : Ptr.obj b 0 ≠ .null), bne_iff_ne, ne_eq,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hq, hl, except_bind_ok,
        hne, not_false_eq_true]
    rw [h]
    exact agree_bind_left hc fun _ m1 y hc' => hrest m1 hc' y

/-- `free_stream` against the port's, which frees the stream after its closing
function: where that call returns, the port returns as well. -/
theorem agree_freed {α β γ : Type} {R : α → Mem → Prop} {x : Except Err (α × Mem)}
    {r : Aeneas.Std.Result β} {f : β → Aeneas.Std.Result γ}
    (h : Agree (fun a m' _ => R a m') x r) (hf : ∀ y, r = .ok y → ∃ z, f y = .ok z) :
    Agree (fun a m' _ => R a m') x (r >>= f) := by
  rcases h with ⟨a, m', rfl, y, rfl, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', rfl⟩
  · obtain ⟨z, hz⟩ := hf y rfl
    exact .inl ⟨a, m', rfl, z, by rw [result_bind_ok]; exact hz, hq⟩
  · exact .inr (.inl ⟨e, rfl, hu⟩)
  · exact .inr (.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)

/-! ## The closing functions of the backends that wrap -/

/-- `stream_slice.c`'s `s_close`: `free` on the struct the record at the
pointer member `slot` keeps at byte `byte`. -/
def closeAt (slot byte : Int) (free : Ptr → M Unit) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 slot
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 byte
  let t4 : Ptr ← Mem.load Ptr t3
  free t4
  pure ()

/-- `stream_aes_ctr.c`'s `s_close`: the same, at the record's first byte. -/
def closeFirst (slot : Int) (free : Ptr → M Unit) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 slot
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr p_1
  free t3
  pure ()

/-- `stream_concat.c`'s `s_close`: `free` on each struct of the array the
record points to at its first byte, whose length is its `int` at byte
`count`. -/
def closeEach (slot count : Int) (fuel : Nat) (free : Ptr → M Unit) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 slot
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add p_1 1 count
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (n_2 < t4)) then break
    for _ in Once.mk do
      let t5 : Ptr ← Mem.load Ptr p_1
      let t6 : Ptr ← Ptr.add t5 8 (SInt.toInt n_2)
      let t7 : Ptr ← Mem.load Ptr t6
      free t7
    let t8 : I32 := n_2
    let t9 : I32 ← SInt.add t8 1
    n_2 := t9
  pure ()

/-- What the port's closing function returns for the struct its record keeps:
`r`, from the port's value of that struct and what `close` gives for it;
`Q` is what the theorem says of the value it returns. -/
def OneClosed {σ V β γ : Type} (close : σ → V → Aeneas.Std.Result β) (s : σ) (x : Option V)
    (r : Aeneas.Std.Result γ) (Q : γ → Prop) : Prop :=
  match x with
  | none => ∃ y, r = .ok y ∧ Q y
  | some v => ∃ g : β → Aeneas.Std.Result γ, r = (close s v >>= g) ∧ ∀ z, ∃ y, g z = .ok y ∧ Q y

section
variable {σ V β γ : Type} {m M : Mem} {own : Nat → Prop} {p q : Ptr} {slot byte : Int}
  {x : Option V} {ks : List (Ptr × V)} {rss : Nat → List Nat} {free : Ptr → Achates.M Unit}
  {close : σ → V → Aeneas.Std.Result β} {s : σ} {r : Aeneas.Std.Result γ} {Q : γ → Prop}

/-- The call on the one struct a record keeps, or on NULL. -/
theorem oneKid_agree {i : Ptr} (hk : OneKid m q byte x ks) (hi : FieldIs m q byte Ptr i)
    (calls : KidCalls m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosed close s x r Q) :
    Agree (fun _ m1 y => Freed M m1 (rootsTo rss ks.length) ∧ Q y)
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
    obtain ⟨y, rfl, hy⟩ := hr
    cases huniq _ h0
    refine .inl ⟨(), M, ?_, y, rfl, ?_, hy⟩
    · rw [StateT.run_bind, hnull]; rfl
    · exact freed_refl M
  | some v =>
    obtain ⟨j, rfl, hj⟩ := hk
    obtain ⟨g, rfl, hg⟩ := hr
    cases huniq _ hj
    have hc := calls.call 0 Nat.one_pos M (freed_refl M) s
    rw [StateT.run_bind]
    refine agree_bind hc fun _ m1 z hF => ?_
    obtain ⟨y, hy, hq⟩ := hg z
    exact .inl ⟨(), m1, rfl, y, hy, hF, hq⟩

theorem closeAt_agree (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q)
    (hq : PtrIn own q) (hk : OneKid m q byte x ks) (calls : KidCalls m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosed close s x r Q) :
    Agree (fun _ m1 y => Freed M m1 (rootsTo rss ks.length) ∧ Q y)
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
  exact oneKid_agree hk hi calls hnull hr

theorem closeFirst_agree (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q)
    (hq : PtrIn own q) (hk : OneKid m q 0 x ks) (calls : KidCalls m M own ks rss free close)
    (hnull : ∀ M', (free .null).run M' = .ok ((), M')) (hr : OneClosed close s x r Q) :
    Agree (fun _ m1 y => Freed M m1 (rootsTo rss ks.length) ∧ Q y)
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
  exact oneKid_agree hk hi calls hnull hr

end

/-! ### The loop over an array -/

theorem close_toInt {k : Nat} (h : k < 2 ^ 31) : (SInt.ofInt 32 (k : Int)).toInt = k := by
  unfold SInt.ofInt SInt.toInt
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem close_add {k : Nat} (h : k + 1 < 2 ^ 31) :
    SInt.add (SInt.ofInt 32 (k : Int)) 1 = .ok (SInt.ofInt 32 ((k + 1 : Nat) : Int)) := by
  have h1 : (1 : I32).toInt = 1 := by decide
  unfold SInt.add SInt.checked
  rw [close_toInt (by omega), h1, if_pos (by constructor <;> omega)]
  rfl

theorem fieldIs_scale {m : Mem} {p q : Ptr} {k : Nat} (h : FieldIs m p (8 * k) Ptr q) :
    ∃ a, (Ptr.add p 8 k).run m = .ok (a, m) ∧ (Mem.load Ptr a).run m = .ok (q, m) := by
  obtain ⟨a, ha, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj ha
  have he : off + (8 * (k : Int)) * ((1 : Nat) : Int) = off + (k : Int) * ((8 : Nat) : Int) := by
    push_cast; ring
  have hok' : AddOk m b off 8 k := by
    unfold AddOk at hok ⊢
    split at hok
    · rename_i blk hb
      rw [he] at hok
      exact hok
    · exact hok
  rw [he] at hl
  exact ⟨_, s_add hok', hl⟩

/-- The port's loop over the structs of a vector it was given: `go it s`,
where `elems it` are the ones to come and `s` is the state of the world. -/
structure EachLoop {σ I V γ : Type} (free : σ → V → Aeneas.Std.Result σ)
    (go : I → σ → Aeneas.Std.Result γ) (elems : I → List V) (Q : γ → Prop) : Prop where
  step : ∀ s it x l, elems it = x :: l →
    ∃ it1, elems it1 = l ∧ go it s = (free s x >>= fun s1 => go it1 s1)
  stop : ∀ s it, elems it = [] → ∃ y, go it s = .ok y ∧ Q y

/-- The structs a vector's own iterator has still to give. -/
def toCome {V : Type} (it : Aeneas.Std.alloc.vec.into_iter.IntoIter V) : List V :=
  Aeneas.Std.alloc.vec.Vec.val (α := V) it

/-- `next` of a vector's own iterator, when a struct is left. -/
theorem intoIter_next {V : Type} {it : Aeneas.Std.alloc.vec.into_iter.IntoIter V} {x : V}
    {l : List V} (h : toCome it = x :: l) :
    ∃ it1 : Aeneas.Std.alloc.vec.into_iter.IntoIter V, toCome it1 = l ∧
      Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next it = .ok (some x, it1) := by
  unfold Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i hn
    cases h.symm.trans hn
  · rename_i hd tl hn
    obtain ⟨rfl, rfl⟩ := List.cons.inj (h.symm.trans hn)
    exact ⟨_, Aeneas.Std.alloc.vec.Vec.from_val _ _, rfl⟩

/-- The port's loop over the structs of a vector as Aeneas writes it, from its
equation (`h`). -/
theorem EachLoop.of_eq {σ V : Type} {free : σ → Option V → Aeneas.Std.Result σ}
    {go : Aeneas.Std.alloc.vec.into_iter.IntoIter V → σ → Aeneas.Std.Result σ}
    (h : ∀ it s, go it s = do
      let (o, it1) ← Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next it
      match o with
      | none => .ok s
      | some _ =>
        let s1 ← free s o
        go it1 s1) :
    EachLoop (fun s x => free s (some x)) go toCome (fun _ => True) where
  step := by
    intro s it x l hl
    obtain ⟨it1, h1, hn⟩ := intoIter_next hl
    refine ⟨it1, h1, ?_⟩
    rw [h, hn, Aeneas.Std.bind_ok]
    rfl
  stop := by
    intro s it hl
    refine ⟨s, ?_, trivial⟩
    have hn : Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next it = .ok (none, it) := by
      unfold Aeneas.Std.alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i hd tl hn
        cases hl.symm.trans hn
    rw [h, hn, Aeneas.Std.bind_ok]
    rfl

section
variable {σ I V γ : Type} {m M : Mem} {own : Nat → Prop} {p q : Ptr} {slot count : Int}
  {l : List V} {ks : List (Ptr × V)} {rss : Nat → List Nat} {free : Ptr → Achates.M Unit}
  {close : σ → V → Aeneas.Std.Result σ}
  {go : I → σ → Aeneas.Std.Result γ} {elems : I → List V} {Q : γ → Prop}

/-- One turn of the emitted loop, at the counter `n_2`. -/
def eachBody (count : Int) (free : Ptr → Achates.M Unit) (p_1 : Ptr) (n_2 : I32) :
    Achates.M (ForInStep I32) := do
  let t3 : Ptr ← Ptr.add p_1 1 count
  let t4 : I32 ← Mem.load I32 t3
  if !(decide (n_2 < t4)) then
    pure (.done n_2)
  else do
    for _ in Once.mk do
      let t5 : Ptr ← Mem.load Ptr p_1
      let t6 : Ptr ← Ptr.add t5 8 (SInt.toInt n_2)
      let t7 : Ptr ← Mem.load Ptr t6
      free t7
    let t9 : I32 ← SInt.add n_2 1
    pure (.yield t9)

/-- The code of `closeEach`, with its loop written out: the same by definition. -/
theorem closeEach_eq (slot count : Int) (fuel : Nat) (free : Ptr → Achates.M Unit) (s : Ptr) :
    closeEach slot count fuel free s = (do
      let t1 : Ptr ← Ptr.add s 1 slot
      let t2 : Ptr ← Mem.load Ptr t1
      let _ ← Fuel.loop (eachBody count free t2) fuel (0 : I32)
      pure ()) := rfl

theorem run_eachBody_done {n t : I32} (hc : FieldIs M q count I32 t) (h : ¬ n < t) :
    (eachBody count free q n).run M = .ok (.done n, M) := by
  obtain ⟨a, ha, hla⟩ := hc
  unfold eachBody
  simp only [StateT.run_bind, ha, hla, except_bind_ok, h, decide_false, Bool.not_false, ↓reduceIte]
  rfl

theorem run_eachBody_yield {k : Nat} {t : I32} {a i : Ptr} (hc : FieldIs M q count I32 t)
    (ha : FieldIs M q 0 Ptr a) (hi : FieldIs M a (8 * k) Ptr i)
    (h : SInt.ofInt 32 (k : Int) < t) (hk : k + 1 < 2 ^ 31) :
    (eachBody count free q (SInt.ofInt 32 (k : Int))).run M =
      ((free i).run M >>= fun r => .ok (.yield (SInt.ofInt 32 ((k + 1 : Nat) : Int)), r.2)) := by
  obtain ⟨c, hc1, hc2⟩ := hc
  have ha' := (fieldIs_zero.mp ha).2
  obtain ⟨e, he1, he2⟩ := fieldIs_scale hi
  unfold eachBody
  simp only [StateT.run_bind, hc1, hc2, except_bind_ok, h, decide_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, once_run, ha', he1, he2, close_toInt (show k < 2 ^ 31 by omega),
    close_add hk]
  rcases (free i).run M with e | ⟨u, m1⟩ <;> rfl

/-- The loop from place `k`: the structs before it are freed, and `it` has
those from it on. -/
theorem eachLoop_agree (hk : ArrayKids m own q 0 count l ks) (hq : PtrIn own q)
    (calls : KidCalls m M own ks rss free close) (hgo : EachLoop close go elems Q) :
    ∀ (j k : Nat), k + j = ks.length → ∀ (fuel : Nat), j < fuel → ∀ (M' : Mem),
      Freed M M' (rootsTo rss k) → ∀ (s : σ) (it : I), elems it = l.drop k →
      Agree (fun _ m1 y => Freed M m1 (rootsTo rss ks.length) ∧ Q y)
        ((Fuel.loop (eachBody count free q) fuel (SInt.ofInt 32 (k : Int))).run M') (go it s) := by
  obtain ⟨hl, hlt, hcount, a, harr, hain, helem⟩ := hk
  have hlen : l.length = ks.length := by rw [← hl, List.length_map]
  intro j
  induction j with
  | zero =>
    intro k hkj fuel hf M' hF s it hit
    obtain rfl : k = ks.length := by omega
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hK := calls.keep _ (Nat.le_refl _) M' hF
    obtain ⟨y, hy, hq'⟩ := hgo.stop s it (by rw [hit]; exact List.drop_of_length_le (by omega))
    refine .inl ⟨SInt.ofInt 32 (ks.length : Int), M', ?_, y, hy, hF, hq'⟩
    unfold Fuel.loop
    rw [StateT.run_bind, run_eachBody_done (fieldIs_keeps hK hq hcount) (by
      change ¬ (SInt.ofInt 32 _).toInt < (SInt.ofInt 32 _).toInt; omega), except_bind_ok]
    rfl
  | succ j ih =>
    intro k hkj fuel hf M' hF s it hit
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
    have hc := calls.call k hklt M' hF s
    rw [show ∀ (x : Except Err (Unit × Mem)) (f : Unit × Mem → Except Err (ForInStep I32 × Mem))
      (g : ForInStep I32 × Mem → Except Err (I32 × Mem)), (x >>= f) >>= g = x >>= fun a => f a >>= g
      from fun x f g => by cases x <;> rfl]
    refine agree_bind hc fun _ m1 y hF1 => ?_
    rw [except_bind_ok]
    exact ih (k + 1) (by omega) fuel (by omega) m1 hF1 y it1 hit1

theorem closeEach_agree {fuel : Nat} {s : σ} {it : I} {ρ : Type}
    {f : γ → Aeneas.Std.Result ρ} {Q' : ρ → Prop} (hf : ∀ y, Q y → ∃ z, f y = .ok z ∧ Q' z)
    (hM : KeepsIn m M own) (hp : PtrIn own p) (hslot : FieldIs m p slot Ptr q) (hq : PtrIn own q)
    (hk : ArrayKids m own q 0 count l ks) (calls : KidCalls m M own ks rss free close)
    (hfuel : ks.length < fuel) (hgo : EachLoop close go elems Q) (hv : elems it = l) :
    Agree (fun _ m1 z => Freed M m1 (rootsTo rss ks.length) ∧ Q' z)
      ((closeEach slot count fuel free p).run M) (go it s >>= f) := by
  obtain ⟨a, ha, hla⟩ := fieldIs_keeps hM hp hslot
  have h : (closeEach slot count fuel free p).run M =
      ((Fuel.loop (eachBody count free q) fuel (0 : I32)).run M >>= fun r => .ok ((), r.2)) := by
    rw [closeEach_eq]
    simp only [StateT.run_bind, ha, hla, except_bind_ok]
    rfl
  rw [h]
  have hloop := eachLoop_agree hk hq calls hgo ks.length 0 (by omega) fuel hfuel M (freed_refl M) s it
    (by rw [hv]; rfl)
  exact agree_bind hloop fun _ m1 y ⟨hF, hy⟩ => by
    obtain ⟨z, hz, hq'⟩ := hf y hy
    exact .inl ⟨(), m1, rfl, z, hz, hF, hq'⟩

end

end Equiv
