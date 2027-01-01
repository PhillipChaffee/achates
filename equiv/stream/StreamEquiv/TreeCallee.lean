import StreamEquiv.TreeRead
import StreamEquiv.TreeFuel

/-! # A stream's functions that call one another

The theorem of a function that takes a stream says two things: what its
results are, and that the stream at `s` is the one the port returns, with
only its own blocks and the caller's bytes `W` written (`After`).
`Held.fn` steps over a call of such a function in one that calls it.
-/

namespace Equiv
open Achates

theorem Equal.imp {α β : Type} {R R' : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R c m r) (hR : ∀ x m' y, R x m' y → R' x m' y) :
    Equal R' c m r := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun f hf => (h f hf).imp (fun ⟨a, m', h1, b, h2, h3⟩ => ⟨a, m', h1, b, h2, hR _ _ _ h3⟩) id⟩

namespace StreamGen
open rmpv_stream

/-- After a function that was handed the stream at `s`, whose blocks were
`N`: the stream at `s` is `v'`, and of what the caller has only the bytes
`W` may have changed. -/
def After (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (s : Ptr) (N : List Nat)
    (W : Nat → Nat → Prop) (m' : Mem) (v' : stream_h.Stream) : Prop :=
  ∃ N', Tree wd K d m' s v' N' ∧ Moved m m' N N' W

/-- The bytes the ring has past the stream's position, as both sides count
them. -/
def avail (v : stream_h.Stream) : Aeneas.Std.U32 := Aeneas.Std.core.num.U32.wrapping_sub v.buf_end v.buf_cur

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W W' W1 : Nat → Nat → Prop} {b r : Nat} {pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums} {buf : List Aeneas.Std.U8} {e k : Nat}

/-- `After` of the stream the port returns. -/
theorem Held.after (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {v' : stream_h.Stream}
    (hv : v' = withNums v n v'.buffer) (hb : v'.buffer.val = buf) (he : e = n.stop.val)
    (hk : k = n.mask.val) : After wd K d m0 (.obj b 0) N0 W m v' :=
  ⟨_, h.tree_of hv hb he hk, h.moved⟩

theorem Held.after_self (h : Held init wd K d m0 N0 W b r pp P v (numsOf v) v.buffer.val v.buf_end.val
    v.buffer_mask.val m) : After wd K d m0 (.obj b 0) N0 W m v :=
  ⟨_, h.tree_self, h.moved⟩

/-- A call of a function whose theorem gives `After`, and that writes no byte
of the caller's: `Q` is what it says of the results and `f` the stream among
the port's. -/
theorem Held.fn {α β γ δ : Type} (hS : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {Q : β → Mem → δ → Prop} {f : δ → stream_h.Stream}
    {c : Nat → Achates.M β} {g : Aeneas.Std.Result δ} {kc : Nat → β → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => Q x m' y ∧ After wd K d m (.obj b 0) (b :: r :: P) Nowhere m' (f y)) c m g)
    (hmono : FuelMono c)
    (hk : ∀ M y r' pp' P' x, Q x M y →
      Held init wd K d m0 N0 W b r' pp' P' (f y) (numsOf (f y)) (f y).buffer.val (f y).buf_end.val
        (f y).buffer_mask.val M → Sim P0 (fun fu => kc fu x) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind g rk) := by
  refine Sim.call h hmono ?_
  rintro x M y - ⟨hq, N', hT, hm⟩
  obtain ⟨r', pp', P', -, hS'⟩ := hS.call hT hm (fun _ _ h => h.elim) (fun _ _ h => h) (fun _ _ h => h.elim)
  exact hk M y r' pp' P' x hq hS'

/-- The state with whatever ring and blocks the stream `v` has now: what a
loop over calls keeps. -/
def Runs (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (N0 : List Nat)
    (W : Nat → Nat → Prop) (b : Nat) (v : stream_h.Stream) (m : Mem) : Prop :=
  ∃ r pp P, Held init wd K d m0 N0 W b r pp P v (numsOf v) v.buffer.val v.buf_end.val v.buffer_mask.val m

theorem Held.runs (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {v' : stream_h.Stream}
    (hv : v' = withNums v n v'.buffer) (hb : v'.buffer.val = buf) (he : e = n.stop.val)
    (hk : k = n.mask.val) : Runs init wd K d m0 N0 W b v' m := by
  obtain ⟨b', r', pp', P', h1, h2, h3⟩ := (h.tree_of hv hb he hk).held h.kept Nowhere
  cases h1
  cases h2
  exact ⟨r, pp', P, h3.struct, h3.ring, h3.back, h3.nodup, h3.apart, h3.kept, h.moved⟩

/-- What a read of the caller's buffer of `len` bytes at `p` says: the port's
number `x'` is C's, not negative, and the first `x'` bytes are the port's. -/
def Got (p : Ptr) (len : Int) (t : List Aeneas.Std.U8) (x : Achates.I32) (m' : Mem)
    (x' : Aeneas.Std.I32) (t' : List Aeneas.Std.U8) : Prop :=
  x' = i32 x ∧ 0 ≤ SInt.toInt x ∧ BufFilled m' p len (SInt.toInt x) t t'

/-- The state once a callee wrote the first `x` of the caller's bytes: from
here on the function writes only the stream's own blocks. -/
structure Wrote (K : Nat → Prop) (m0 : Mem) (N0 : List Nat) (p : Ptr) (len : Int)
    (t : List Aeneas.Std.U8) (M : Mem) (N : List Nat) (x : Int) (t' : List Aeneas.Std.U8) : Prop where
  moved : Moved m0 M N0 N (Span p x.toNat)
  filled : BufFilled M p len x t t'
  out : Outside K N p
  nonneg : 0 ≤ x

/-- `Held.fn_bytes` for a callee that says more, `S`, of the memory after it and the
port's results: how the world is seen. -/
theorem Held.fn_bytes_seen {α γ δ : Type} (hS : Held init wd K d m0 N0 Nowhere b r pp P v n buf e k m)
    {f : δ → stream_h.Stream} {p : Ptr} {len : Int} {s : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t : δ → List Aeneas.Std.U8} {S : Mem → δ → Prop}
    {c : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => (Got p len s x m' (fx y) (t y) ∧ S m' y) ∧
      After wd K d m (.obj b 0) (b :: r :: P) (Span p (SInt.toInt x).toNat) m' (f y)) c m g)
    (hmono : FuelMono c) {l : Nat} (hw : Host.Writable m p l 1) (ho : Outside K (b :: r :: P) p)
    (hk : ∀ M y r' pp' P', Wrote K m0 N0 p len s M (b :: r' :: P') (fx y).val (t y) →
      Held init wd K d M (b :: r' :: P') Nowhere b r' pp' P' (f y) (numsOf (f y)) (f y).buffer.val
        (f y).buf_end.val (f y).buffer_mask.val M → S M y → Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind g rk) := by
  refine Sim.call h hmono ?_
  rintro x M y - ⟨⟨⟨h1, h2, h3⟩, hs⟩, N', hT, hm⟩
  have hx : x = imI32 (fx y) := by rw [h1]; exact (imI32_i32 x).symm
  have hv : SInt.toInt x = (fx y).val := by rw [h1]; rfl
  obtain ⟨r', pp', P', rfl, hS'⟩ := hS.call hT hm (fun _ _ h => (span_outside ho h).2)
    (fun _ _ h => h.elim) (fun _ _ h => h)
  rw [hv] at h2 h3 hS'
  rw [hx]
  exact hk M y r' pp' P' ⟨hS'.moved, h3, ho.moved hm hw, h2⟩ hS'.root hs

/-- A call of a function that also fills the caller's buffer (`Got`). -/
theorem Held.fn_bytes {α γ δ : Type} (hS : Held init wd K d m0 N0 Nowhere b r pp P v n buf e k m)
    {f : δ → stream_h.Stream} {p : Ptr} {len : Int} {s : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t : δ → List Aeneas.Std.U8}
    {c : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => Got p len s x m' (fx y) (t y) ∧
      After wd K d m (.obj b 0) (b :: r :: P) (Span p (SInt.toInt x).toNat) m' (f y)) c m g)
    (hmono : FuelMono c) {l : Nat} (hw : Host.Writable m p l 1) (ho : Outside K (b :: r :: P) p)
    (hk : ∀ M y r' pp' P', Wrote K m0 N0 p len s M (b :: r' :: P') (fx y).val (t y) →
      Held init wd K d M (b :: r' :: P') Nowhere b r' pp' P' (f y) (numsOf (f y)) (f y).buffer.val
        (f y).buf_end.val (f y).buffer_mask.val M → Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind g rk) :=
  Held.fn_bytes_seen hS (S := fun _ _ => True) (h.imp fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩) hmono hw ho
    fun M y r' pp' P' h1 h2 _ => hk M y r' pp' P' h1 h2

/-- The state after a read of the stream without its ring into a caller's
bytes, which left the ring and its numbers. -/
theorem Held.read (h : Held init wd K d m0 N0 W b r pp P v (numsOf v) v.buffer.val v.buf_end.val
      v.buffer_mask.val m) {p : Ptr} {x : Nat} {v' : stream_h.Stream}
    (hb : Bare wd K d m' (.obj b 0) (.obj r 0) v' N) (hm : Moved m m' (b :: P) N (Span p x))
    (ho : Outside K (b :: r :: P) p) (hs : SameRing v v') (h1 : ∀ i j, W i j → W1 i j)
    (h2 : ∀ i j, Span p x i j → W1 i j) :
    ∃ pp' P', N = b :: P' ∧ Held init wd K d m0 N0 W1 b r pp' P' v' (numsOf v') v'.buffer.val
      v'.buf_end.val v'.buffer_mask.val m' := by
  have hro := (h.outside 0) r 0 rfl
  have hW : ∀ c j, Span p x c j → ¬ K c := fun c j hj => (span_outside ho hj).2
  have hk := h.kept.moved hm (fun i hi => (h.apart i (by simp at hi ⊢; exact hi.imp id .inr)).2) hW
  have hr := h.ring.moved hm hro.1 fun j hj => (span_outside ho hj).1 (by simp)
  have hrN : r ∉ N := fun hc => (hm.own r hc).elim hro.1 fun h1 => by
    have := (h.apart r (by simp)).1; omega
  obtain ⟨⟨b', pp', P', he, rfl, g1, g2⟩, g4, g5⟩ := hb
  cases he
  obtain ⟨-, -, s3, s4, s5⟩ := hs
  simp only [List.nodup_cons, List.mem_cons, not_or] at g4 hrN
  refine ⟨pp', P', rfl, g1, by rw [s3, s4, s5]; exact hr, g2, ?_, fun c hc => ?_, hk, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun h => hrN.1 h.symm, g4.1⟩, hrN.2, g4.2⟩
  · simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact g5 _ (by simp)
    · exact ⟨hm.lt (h.apart _ (by simp)).1, hro.2⟩
    · exact g5 _ (by simp [hc])
  · refine Moved.trans (h.moved.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h)
      (fun _ h _ => h) (fun i j h => .inr (h1 i j h))) (hm.widen ?_ ?_ ?_ ?_ ?_)
    · simp only [List.mem_cons]; exact fun i hi => hi.imp id .inr
    · simp only [List.mem_cons]; exact fun i hi => hi.imp id .inr
    · simp only [List.mem_cons]
      rintro c (rfl | rfl | hc)
      · exact .inl (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inl (.inr hc)
    · simp only [List.mem_cons, not_or]
      rintro c (rfl | rfl | hc) h1
      · exact absurd rfl h1.1
      · exact absurd rfl h1.2.1
      · exact .inr hc
    · exact fun i j hj => .inr (h2 i j hj)

/-- As `After`, for a function that is handed the stream without its ring,
which `q` is. -/
def AfterBare (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (s q : Ptr) (N : List Nat)
    (W : Nat → Nat → Prop) (m' : Mem) (v' : stream_h.Stream) : Prop :=
  ∃ N', Bare wd K d m' s q v' N' ∧ Moved m m' N N' W

/-- `Held.fn_bare` for a callee that says more, `S`, of the memory after it and the
port's results: how the world is seen. -/
theorem Held.fn_bare_seen {α γ δ : Type}
    (hS : Held init wd K d m0 N0 Nowhere b r pp P v (numsOf v) v.buffer.val v.buf_end.val
      v.buffer_mask.val m)
    {f : δ → stream_h.Stream} {p : Ptr} {len : Int} {s : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t : δ → List Aeneas.Std.U8} {S : Mem → δ → Prop}
    {c : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => ((Got p len s x m' (fx y) (t y) ∧ SameRing v (f y)) ∧ S m' y) ∧
      AfterBare wd K d m (.obj b 0) (.obj r 0) (b :: P) (Span p (SInt.toInt x).toNat) m' (f y)) c m g)
    (hmono : FuelMono c) {l : Nat} (hw : Host.Writable m p l 1) (ho : Outside K (b :: r :: P) p)
    (hk : ∀ M y r' pp' P', Wrote K m0 N0 p len s M (b :: r' :: P') (fx y).val (t y) →
      Held init wd K d M (b :: r' :: P') Nowhere b r' pp' P' (f y) (numsOf (f y)) (f y).buffer.val
        (f y).buf_end.val (f y).buffer_mask.val M → S M y → Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind g rk) := by
  refine Sim.call h hmono ?_
  rintro x M y - ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, hs⟩, N', hT, hm⟩
  have hx : x = imI32 (fx y) := by rw [h1]; exact (imI32_i32 x).symm
  have hv : SInt.toInt x = (fx y).val := by rw [h1]; rfl
  obtain ⟨pp', P', hN', hS'⟩ := hS.read hT hm ho h4 (fun _ _ h => h.elim) (fun _ _ h => h)
  rw [hv] at h2 h3 hS'
  rw [hx]
  obtain ⟨pp2, P2, hN2, hS2⟩ := hS.root.read hT hm ho h4 (fun _ _ h => h.elim) (fun _ _ h => h)
  have he : P' = P2 := (List.cons.inj (hN'.symm.trans hN2)).2
  exact hk M y r pp' P' ⟨hS'.moved, h3, he ▸ ho.moved hS2.moved hw, h2⟩ hS'.root hs

/-- `Held.fn_bytes` for a callee that needs no ring and leaves it as it is. -/
theorem Held.fn_bare {α γ δ : Type}
    (hS : Held init wd K d m0 N0 Nowhere b r pp P v (numsOf v) v.buffer.val v.buf_end.val
      v.buffer_mask.val m)
    {f : δ → stream_h.Stream} {p : Ptr} {len : Int} {s : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t : δ → List Aeneas.Std.U8}
    {c : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => (Got p len s x m' (fx y) (t y) ∧ SameRing v (f y)) ∧
      AfterBare wd K d m (.obj b 0) (.obj r 0) (b :: P) (Span p (SInt.toInt x).toNat) m' (f y)) c m g)
    (hmono : FuelMono c) {l : Nat} (hw : Host.Writable m p l 1) (ho : Outside K (b :: r :: P) p)
    (hk : ∀ M y r' pp' P', Wrote K m0 N0 p len s M (b :: r' :: P') (fx y).val (t y) →
      Held init wd K d M (b :: r' :: P') Nowhere b r' pp' P' (f y) (numsOf (f y)) (f y).buffer.val
        (f y).buf_end.val (f y).buffer_mask.val M → Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind g rk) :=
  Held.fn_bare_seen hS (S := fun _ _ => True) (h.imp fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩) hmono hw ho
    fun M y r' pp' P' h1 h2 _ => hk M y r' pp' P' h1 h2

end
end StreamGen
end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs fuelFun)

/-- The body of the C function the C side calls next, in place of the call. -/
elab "tree_into" : tactic => do
  simNorm
  withMainContext do
    let args ← goalArgs
    let c' ← lambdaBoundedTelescope (fuelFun args[3]!) 1 fun xs b => do
      unless b.isAppOfArity ``Bind.bind 6 do throwError "tree_into: no call"
      let some x ← delta? (b.getArg! 4).consumeMData | throwError "tree_into: no definition"
      mkLambdaFVars xs (← bodyNorm false (mkApp2 (b.getBoundedAppFn 2) x.headBeta (b.getArg! 5)))
    replaceMainGoal [← (← getMainGoal).replaceTargetDefEq (mkAppN (mkConst ``Equiv.Sim) (args.set! 3 c'))]

set_option hygiene false in
/-- The stream of a call as the state has it, whatever of its ring its
numbers still count. -/
macro "held_tree" : tactic => `(tactic| first
  | exact hS.tree_self
  | exact hS.tree_of rfl rfl rfl rfl
  | exact (hS.stop (.inl (Nat.zero_le _))).tree_of rfl rfl rfl rfl)

end Equiv.TreeTactic
