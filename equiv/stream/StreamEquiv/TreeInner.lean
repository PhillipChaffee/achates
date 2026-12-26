import StreamEquiv.TreeSize

/-! # The streams that a stream wraps

`stream_slice.c`, `stream_aes_ctr.c` and `stream_concat.c` keep other streams
in their `priv` and pass a read or a seek on to them. `Inner` is one of these
streams next to the one that wraps it: which of the wrapper's blocks are its
own, and what the wrapper's backend is once a call changed it. `Loose.inner`
is the call of a function on it: the wrapper is as it was, but for that
stream in its `priv`.
-/

namespace Equiv
open Achates

/-- Blocks of a list replaced by others: some of the same, or new ones. -/
theorem nodup_put {A N B N' : List Nat} (h : (A ++ N ++ B).Nodup) (hN : N'.Nodup)
    (hi : ∀ i ∈ N', i ∈ N ∨ i ∉ A ++ B) : (A ++ N' ++ B).Nodup := by
  simp only [List.nodup_append, List.mem_append] at h hi ⊢
  grind

/-- C's `INT64_MAX`, as the port has it. -/
theorem i64_max : Aeneas.Std.core.num.I64.MAX = 9223372036854775807#i64 := by
  apply Aeneas.Std.IScalar.eq_of_val_eq
  rfl

@[img] theorem img_i64_max : (9223372036854775807 : Achates.I64) = imI64 9223372036854775807#i64 := rfl

/-- An `int` through `int64_t` and back. -/
@[img] theorem i32_long (x : Aeneas.Std.I32) :
    Aeneas.Std.IScalar.cast .I32 (Aeneas.Std.IScalar.cast .I64 x) = x := by
  apply Aeneas.Std.IScalar.eq_of_val_eq
  have := ImageOmega.i32_in x
  rw [ImageOmega.i32_i64 _ (by rw [ImageOmega.i64_i32]; exact this), ImageOmega.i64_i32]

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N N' A B P : List Nat} {W W' : Nat → Nat → Prop} {b : Nat} {q pp ip : Ptr}
  {v iv iv' : stream_h.Stream} {n : Nums} {put : stream_h.Stream → backend.Priv}
  {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn}

/-- The stream `iv` at `ip`, wrapped by the one whose struct is in the block
`b` and whose backend, at `pp`, has the blocks `P`: the blocks `N` of them
are the wrapped stream's. Once a call left the stream `iv'` there, in the
blocks `N'`, the wrapper's `priv` is `put iv'`. -/
structure Inner (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (b : Nat) (pp : Ptr) (P : List Nat)
    (f : backend.FillBufferFn) (s : backend.SeekFn) (g : backend.GetSizeFn) (ip : Ptr)
    (iv : stream_h.Stream) (A N B : List Nat) (put : stream_h.Stream → backend.Priv) : Prop where
  split : P = A ++ N ++ B
  tree : Tree wd K d m ip iv N
  back : ∀ {m' : Mem} {iv' : stream_h.Stream} {N' : List Nat} {W' : Nat → Nat → Prop},
    Moved m m' N N' W' → Off K m N W' → (∀ i ∈ b :: P, ∀ j, ¬ W' i j) → Tree wd K d m' ip iv' N' →
    Backing wd K m' (d + 1) pp f s g (put iv') (A ++ N' ++ B)

theorem At.withPriv (h : At wd.names K m b v n q pp) (p : backend.Priv) :
    At wd.names K m b (withPriv v p) n q pp := ⟨h.struct, h.fixed, h.nums, h.buffer, h.priv, h.ask⟩

theorem Loose.offInner (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hI : Inner wd K d m b pp P f s g ip iv A N B put) (hW : ∀ i j, W' i j → ¬ K i) : Off K m N W' :=
  h.kept.off (fun i hi => (h.apart i (by rw [hI.split]; simp [hi])).2) hW

/-- The wrapper after a call that changed the stream it wraps. -/
theorem Loose.wrap (h : Loose init wd K (d + 1) m0 N0 Nowhere b q pp P v n m)
    (hI : Inner wd K d m b pp P v.fill_buffer v.seek v.get_size ip iv A N B put)
    (hm : Moved m m' N N' W') (hW : ∀ i j, W' i j → i ∉ b :: P ∧ ¬ K i)
    (hT : Tree wd K d m' ip iv' N') :
    Loose init wd K (d + 1) m0 N0 W' b q pp (A ++ N' ++ B) (withPriv v (put iv')) n m' := by
  have hoff := h.offInner hI (fun i j h => (hW i j h).2)
  have hw : ∀ i ∈ b :: P, ∀ j, ¬ W' i j := fun i hi j hj => (hW i j hj).1 hi
  have hnd := h.nodup
  have hap := h.apart
  have hmv := h.moved
  have hbk := hI.back hm hoff hw hT
  have hs := hI.split
  subst hs
  have hbN : b ∉ N := fun hc => by simp at hnd; tauto
  have hNA : ∀ i ∈ N, i ∉ (b :: A) ++ B := fun i hi hc => by
    have : ((b :: A) ++ N ++ B).Nodup := by simpa using hnd
    simp only [List.nodup_append, List.mem_append] at this hc
    grind
  have hin : ∀ i ∈ b :: (A ++ N' ++ B), i ∈ N' ∨ i ∈ (b :: A) ++ B := by
    intro i hi; simp at hi ⊢; tauto
  have hN' : ∀ i ∈ N', i ∈ N ∨ i ∉ (b :: A) ++ B := fun i hi => (hm.own i hi).imp id
    fun hc hh => by
      have := (hap i (by simp at hh ⊢; tauto)).1
      omega
  refine ⟨(h.struct.moved hm hoff hbN (hw b (by simp))).withPriv _, hbk, ?_, fun i hi => ?_,
    h.kept.moved hm (fun i hi => (hap i (by simp [hi])).2) (fun i j h => (hW i j h).2), ?_⟩
  · have := nodup_put (A := b :: A) (B := B) (N := N) (by simpa using hnd) hT.nodup hN'
    simpa using this
  · rcases hin i hi with h1 | h1
    · exact hT.apart i h1
    · have := hap i (by simp at h1 ⊢; tauto)
      exact ⟨hm.lt this.1, this.2⟩
  · refine (hmv.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
      (fun _ _ h => h.elim)).trans (hm.widen (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun i hi hn => ?_) (fun _ _ h => .inr h))
    · simp [hi]
    · simp [hi]
    · refine (hin i hi).imp id fun h1 => ?_
      simp at h1 ⊢; tauto
    · simp at hi hn; tauto

/-- A call of a function on a wrapped stream. `Q` is what its theorem says of
the results, `f'` the stream among the port's, and `U` the caller's bytes it
may write. -/
theorem Loose.inner {α β γ δ : Type} (h : Loose init wd K (d + 1) m0 N0 Nowhere b q pp P v n m)
    (hI : Inner wd K d m b pp P v.fill_buffer v.seek v.get_size ip iv A N B put)
    {Q : β → Mem → δ → Prop} {f' : δ → stream_h.Stream} {U : β → Nat → Nat → Prop}
    {c : Nat → Achates.M β} {r : Aeneas.Std.Result δ} {kc : Nat → β → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (he : Equal (fun x m' y => Q x m' y ∧ After wd K d m ip N (U x) m' (f' y)) c m r)
    (hmono : FuelMono c) (hU : ∀ x i j, U x i j → i ∉ b :: P ∧ ¬ K i)
    (hk : ∀ M y x N', Q x M y →
      Loose init wd K (d + 1) m0 N0 (U x) b q pp (A ++ N' ++ B) (withPriv v (put (f' y))) n M →
      Sim P0 (fun fu => kc fu x) M (rk y)) :
    Sim P0 (fun fu => c fu >>= kc fu) m (Aeneas.Std.bind r rk) := by
  refine Sim.call he hmono ?_
  rintro x M y - ⟨h1, N', h2, h3⟩
  exact hk M y x N' h1 (h.wrap hI h3 (hU x) h2)

/-- What the caller's bytes were is what they are, where a call wrote none. -/
theorem Loose.none (h : Loose init wd K d m0 N0 W b q pp P v n m) (hW : ∀ i j, ¬ W i j) :
    Loose init wd K d m0 N0 Nowhere b q pp P v n m :=
  ⟨h.struct, h.back, h.nodup, h.apart, h.kept, h.moved.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j hj => absurd hj (hW i j))⟩

/-- A caller's buffer holds no byte of the stream's own blocks, nor of `K`. -/
theorem Outside.span {p : Ptr} (h : Outside K N p) (l : Nat) :
    ∀ i j, Span p l i j → i ∉ N ∧ ¬ K i := by
  intro i j hs
  cases p with
  | obj c o => obtain ⟨rfl, -⟩ := hs; exact h _ _ rfl
  | null => exact hs.elim
  | fn s => exact hs.elim
  | addr n => exact hs.elim

/-- A list of a node's own. -/
theorem Node.tree {p : Ptr} (h : Node (Backing wd K m d) wd K m p v N) (hN : N.Nodup)
    (ha : ∀ i ∈ N, i < m.blocks.size ∧ ¬ K i) : Tree wd K d m p v N := ⟨h, hN, ha⟩

/-- The `priv` of `stream_slice.c`, and the stream it wraps. -/
theorem Loose.slice (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hf : v.fill_buffer = .SliceFillBuffer ∨ v.seek = .SliceSeek ∨ v.get_size = .SliceGetSize) :
    ∃ (c : Nat) (start stop : Aeneas.Std.I64) (ip : Ptr) (iv : stream_h.Stream) (N : List Nat),
      v.priv_ = .Slicing ⟨start, stop, some iv⟩ ∧ pp = .obj c 0 ∧ StructAt m c 24 ∧
      FieldIs m (.obj c 0) 0 Achates.I64 (imI64 start) ∧ FieldIs m (.obj c 0) 8 Achates.I64 (imI64 stop) ∧
      FieldIs m (.obj c 0) 16 Ptr ip ∧
      Inner wd K d m b (.obj c 0) P v.fill_buffer v.seek v.get_size ip iv [c] N []
        (fun i => .Slicing ⟨start, stop, some i⟩) := by
  have hb := h.back
  have hnd := h.nodup
  have hap := h.apart
  rcases hb with hb | ⟨c, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, h5, ⟨g1, g2⟩, h7, h8, h9⟩ |
    ⟨c, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ | ⟨c, w, ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, -⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;>
      (rcases hf with hf | hf | hf <;> simp [hf] at h1 h2 h3)
  · obtain ⟨start, stop, inner⟩ := w
    cases h8
    refine ⟨c, start, stop, ip, iv, N, h1, rfl, h5, g1, g2, h7, by simp, ?_, ?_⟩
    · refine Node.tree h9 ?_ fun i hi => hap i (by simp [hi])
      simp at hnd; tauto
    · intro m' iv' N' W' hm hoff hW hT
      have hs := hm.same h5.lt (fun hc => by simp at hnd; tauto) (hW c (by simp))
      exact .inr (.inl ⟨c, ⟨start, stop, some iv'⟩, ip, iv', N', rfl, by simp, rfl, h2, h3, h4, h5.same hs,
        ⟨fieldIs_of_block hs g1, fieldIs_of_block hs g2⟩, fieldIs_of_block hs h7, rfl, hT.node⟩)
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4

/-- The `priv` of `stream_aes_ctr.c`, and the stream it wraps. -/
theorem Loose.aes (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hf : v.fill_buffer = .AesCtrFillBuffer ∨ v.seek = .AesCtrSeek ∨ v.get_size = .AesCtrGetSize) :
    ∃ (c : Nat) (w : stream_aes_ctr.Priv) (ip : Ptr) (iv : stream_h.Stream) (N : List Nat),
      v.priv_ = .AesCtr w ∧ w.inner = some iv ∧ pp = .obj c 0 ∧ StructAt m c 32 ∧
      FieldIs m (.obj c 0) 0 Ptr ip ∧
      Inner wd K d m b (.obj c 0) P v.fill_buffer v.seek v.get_size ip iv [c] N []
        (fun i => .AesCtr ⟨some i, w.aes, w.iv⟩) := by
  have hb := h.back
  have hnd := h.nodup
  have hap := h.apart
  rcases hb with hb | ⟨c, w, ip, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ |
    ⟨c, w, ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
    ⟨c, w, ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, -⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;>
      (rcases hf with hf | hf | hf <;> simp [hf] at h1 h2 h3)
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4
  · refine ⟨c, w, ip, iv, N, h1, h10, rfl, h5, h6, by simp, ?_, ?_⟩
    · refine Node.tree h11 ?_ fun i hi => hap i (by simp [hi])
      simp at hnd; tauto
    · intro m' iv' N' W' hm hoff hW hT
      have hc : c ∉ N := fun hc => by simp at hnd; tauto
      have hs := hm.same h5.lt hc (hW c (by simp))
      exact .inr (.inr (.inl ⟨c, ⟨some iv', w.aes, w.iv⟩, ip, a, iv', N', rfl, by simp, rfl, h2, h3, h4,
        h5.same hs, fieldIs_of_block hs h6, fieldIs_of_block hs h7, h8,
        hm.region hc (hW c (by simp)) h9, rfl, hT.node⟩))
  · exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h2 h3 h4

/-- A stream with its ring as the wrapper of others, and back. -/
theorem Tree.loose {p : Ptr} (h : Tree wd K d m p v N) (hk : KeptIn init K m) :
    ∃ b r pp P, p = .obj b 0 ∧ N = b :: r :: P ∧
      Loose init wd K d m (b :: P) Nowhere b (.obj r 0) pp P v (numsOf v) m ∧
      ∀ {pp' : Ptr} {P' : List Nat} {v1 v' : stream_h.Stream} {n' : Nums} {m' : Mem},
        Loose init wd K d m (b :: P) Nowhere b (.obj r 0) pp' P' v1 n' m' → v' = withNums v1 n' v.buffer →
        n'.stop = v.buf_end → n'.mask = v.buffer_mask → After wd K d m p N Nowhere m' v' := by
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h.held hk Nowhere
  have hnd := hS.nodup
  have hr : r ∉ b :: P := fun hc => by simp at hnd hc; tauto
  refine ⟨b, r, pp, P, rfl, rfl, ⟨hS.struct, hS.back, ?_, fun i hi => hS.apart i ?_, hk, Moved.refl _ _ _⟩, ?_⟩
  · simp at hnd ⊢; tauto
  · simp at hi ⊢; tauto
  intro pp' P' v1 v' n' m' h' hv h1 h2
  have hsm := h'.moved.same (hS.apart r (by simp)).1 hr (fun _ h => h)
  have hr' : r ∉ b :: P' := fun hc => (h'.moved.own r hc).elim hr fun hc =>
    absurd (hS.apart r (by simp)).1 (by omega)
  subst hv
  refine ⟨b :: r :: P', ⟨⟨b, r, pp', P', rfl, rfl, h'.struct.withNums _ _, ?_, h'.back⟩, ?_, ?_⟩, ?_⟩
  · have := hS.ring.moved h'.moved hr (fun _ h => h)
    change Ring m' r v.buffer.val n'.stop.val n'.mask.val
    rw [h1, h2]; exact this
  · have := h'.nodup
    simp at this hr' ⊢; tauto
  · intro i hi
    by_cases hir : i = r
    · subst hir
      exact ⟨h'.moved.lt (hS.apart i (by simp)).1, (hS.apart i (by simp)).2⟩
    · exact h'.apart i (by simp at hi ⊢; tauto)
  · refine h'.moved.widen (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i hi hn => ?_)
      (fun _ _ h => h.elim)
    · simp at hi ⊢; tauto
    · simp at hi ⊢; tauto
    · simp at hi ⊢; tauto
    · simp at hi hn ⊢; tauto

/-- The end of a backend's `fill_buffer`: what `Fills` says of a read of
`r` bytes, or of an error. -/
theorem Loose.read_end {v0 v1 v2 : stream_h.Stream} {W : Nat → Nat → Prop} {buf : Ptr} {l : Int}
    {t t' : List Aeneas.Std.U8} {r : Achates.I32} {x : Aeneas.Std.I32} {len' : Achates.I32}
    (h : Loose init wd K d m0 N0 W b q pp P v1 n m) (hx : x = i32 r)
    (hF : Filled m buf l (SInt.toInt r) t t') (hl : l ≤ SInt.toInt len')
    (hW : ∀ i j, W i j → Span buf (SInt.toInt r).toNat i j)
    (hv : v2 = withNums v1 n v2.buffer) (hp : v2 = withPriv v0 v2.priv_) :
    ReadOf wd K d m0 (.obj b 0) q N0 buf len' t r m x v2 t' ∧ v2 = withPriv v0 v2.priv_ :=
  ⟨⟨hx, ⟨hF.le.trans hl, hF.length, hF.region, hF.rest⟩, _, h.bare hv, h.moved.widen (fun _ h => h)
    (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h) (fun i j hj => .inr (hW i j hj))⟩, hp⟩

/-- Fewer of the bytes a caller lets a function write. -/
theorem _root_.Equiv.Host.Writable.less {m : Mem} {p : Ptr} {k l : Nat} (h : Host.Writable m p l 1)
    (hk : k ≤ l) : Host.Writable m p k 1 := by
  obtain ⟨c, o, rfl, -⟩ := id h
  simpa using h.sub (k := 0) (l := k) (by omega)

end StreamGen
end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs nextOp)

/-- What a theorem about a wrapped stream asks. -/
macro "inner_side" : tactic => `(tactic| first
  | exact ($(mkIdent `hI)).tree
  | exact ($(mkIdent `hS)).kept
  | assumption
  | exact ($(mkIdent `h_buf)).less (by simp only [img] at *; img_omega)
  | exact fun b o h => ⟨fun hc => (($(mkIdent `h_buf_off)) b o h).1 (by
      rw [($(mkIdent `hI)).split]; simp [hc]), (($(mkIdent `h_buf_off)) b o h).2⟩
  | (simp only [img] at *; img_omega))

/-- The arguments of the C side's next call as images of the port's values. -/
def imgArgs : TacticM Unit := do
  repeat
    let some (h : Term) ← withMainContext do
        let some x ← nextOp | return none
        for a in x.getAppArgs do
          if a.hasLooseBVars then continue
          unless (← whnfR (← inferType a)).isAppOf ``Achates.SInt do continue
          let r ← imgSimp a
          if r.expr != a then
            return some (← Term.exprToSyntax (← mkExpectedTypeHint (← r.getProof) (← mkEq a r.expr)))
        return none
      | return
    evalTactic (← `(tactic| rw [$h:term]))

/-- A call of a function on the wrapped stream `hI`. -/
elab "inner_call" : tactic => do
  simNorm
  imgHead
  imgArgs
  portNorm
  let some x ← withMainContext nextOp | throwError "inner_call: no operation"
  let some op := x.getAppFn.constName? | throwError "inner_call: no function{indentExpr x}"
  let thm ← calleeThm op
  unless ← hasCallee op do throwError "inner_call: no theorem of {op}"
  let r := (← goalArgs)[5]!.consumeMData
  unless r.isAppOfArity ``Aeneas.Std.bind 4 do
    evalTactic (← `(tactic| refine Equiv.Sim.port (Equiv.bind_ok_self _).symm ?_))
  let δ ← withMainContext do return (← goalArgs)[5]!.consumeMData.getArg! 0
  let hS := (← theState).fvarId
  let some hI ← withMainContext do
      return (← getLCtx).decls.toList.reduceOption.find? fun h => h.type.isAppOf ``Equiv.StreamGen.Inner
    | throwError "inner_call: no wrapped stream"
  let hI := hI.fvarId
  let g ← getMainGoal
  let pat ← g.withContext <| pairPat δ
  let (h, holes, t) ← g.withContext do
    let (xs, _, t) ← forallMetaTelescope (← inferType (← mkConstWithFreshMVarLevels thm))
    return (mkAppN (← mkConstWithFreshMVarLevels thm) xs, xs, t.consumeMData)
  let gs ← g.withContext do
    let e ← ruleAt ``Equiv.StreamGen.Loose.inner hS
    let .forallE _ dom _ _ ← whnf (← inferType e) | throwError "inner_call"
    unless ← isDefEq dom (← inferType (mkFVar hI)) do throwError "inner_call: {dom}"
    g.apply (← instantiateMVars (.app e (mkFVar hI)))
  let some gh ← gs.findM? fun g' => do
      return (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Equiv.Equal 6
    | throwError "inner_call: no theorem"
  gh.withContext do
    let u := (← instantiateMVars (← gh.getType)).consumeMData
    let (a, b) := ((u.getArg! 5).consumeMData, (t.getArg! 5).consumeMData)
    discard <| isDefEq (u.getArg! 4) (t.getArg! 4)
    if a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      for (x, y) in a.getAppArgs.zip b.getAppArgs do
        -- A number is the C side's, by the next step.
        unless y.isAppOf ``Equiv.i32 || y.isAppOf ``Equiv.i64 do discard <| isDefEq x y
    for i in [3, 4, 5, 2] do
      unless ← isDefEq (u.getArg! i) (t.getArg! i) do
        throwError "inner_call: {thm} has{indentExpr (t.getArg! i)}\nand the call{indentExpr (u.getArg! i)}"
    gh.assign h
  for hole in holes do
    if let .mvar id := ← instantiateMVars hole then
      if (← isProp (← id.getType)) && !(← id.isAssigned) then
        setGoals [id]
        try evalTactic (← `(tactic| inner_side))
        catch _ => id.withContext do
          throwError "inner_call: {thm} asks{indentExpr (← instantiateMVars (← id.getType))}"
  let mut rest := []
  for g' in gs do
    if ← g'.isAssigned then continue
    setGoals [g']
    let u := (← instantiateMVars (← g'.getType)).consumeMData
    if u.isAppOf ``Equiv.FuelMono then evalTactic (← `(tactic| tree_mono))
    else if (u.find? (·.isConstOf ``Equiv.Sim)).isSome then
      let hs := mkIdent `hS
      let hq := mkIdent `hq
      evalTactic (← `(tactic| (
        clear $hs $(mkIdent `hI)
        rintro $(mkIdent `M):ident $pat:rcasesPat x N' $hq $hs
        dsimp only at $hq:ident $hs:ident
        first
          | (have hb : Bool := x; clear hb
             cases x <;> first
              | subst $hq:ident
              | (simp at $hq:ident; done)
              | (simp at $hq:ident; subst $hq))
          | (obtain ⟨x', hx'⟩ := Equiv.ex_i32 x; subst hx'; simp only [Equiv.i32_imI32] at $hq:ident)
          | skip)))
      rest := rest ++ (← getGoals)
    else if ← isProp u then
      evalTactic (← `(tactic| first
        | exact fun _ _ _ h => h.elim
        | exact fun _ => ($(mkIdent `h_buf_off)).span _))
  setGoals rest

/-- The port's stream after a call, as the state has it. -/
macro "inner_same" : tactic => `(tactic| first
  | rfl
  | (simp only [Equiv.StreamGen.withNums, Equiv.StreamGen.withPriv, $(mkIdent `hpv):ident]; done)
  | (simp only [Equiv.StreamGen.withNums, Equiv.StreamGen.withPriv, $(mkIdent `hpv):ident]; rfl))

/-- The end of a function of a wrapper's backend. -/
macro "inner_leaf" : tactic => `(tactic| (
  subst $(mkIdent `hP)
  first
    | exact Equiv.Sim.leaf ⟨_, rfl, by tree_said, $(mkIdent `h_end) $(mkIdent `hS) (by inner_same) rfl rfl⟩
    | (refine Equiv.Sim.leaf ⟨_, rfl, ?h_l⟩
       case h_l =>
         dsimp only
         first
           | exact ($(mkIdent `hS)).read_end rfl (Equiv.Filled.none' $(mkIdent `h_buf)
               (by simp only [img] at *; img_omega) (by simp only [img]; decide) _)
               (Int.le_refl (Achates.SInt.toInt _)) (fun _ _ h => h.elim) (by inner_same) (by inner_same)
           | (obtain ⟨hx, h0, hF⟩ := $(mkIdent `hq)
              exact ($(mkIdent `hS)).read_end hx hF (by simp only [img] at *; img_omega)
                (fun _ _ h => h) (by inner_same) (by inner_same)))))

/-- One step of a function of a wrapper's backend. -/
elab "inner_run1" : tactic => Tactic.withoutRecover do
  let s ← saveState
  let next ← cNext
  s.restore
  match next with
  | .leaf =>
    portNorm
    let r := (← goalArgs)[5]!.consumeMData
    if r.isAppOf ``Aeneas.Std.bind || r.isAppOf ``ite then portStep
    else evalTactic (← `(tactic| inner_leaf))
  | .call | .tail => evalTactic (← `(tactic| first | inner_call | tree_run1))
  | .step => evalTactic (← `(tactic| first
      | refine Equiv.Sim.step (Equiv.StreamGen.StructAt.add (by assumption) _ (by decide)) ?_
      | refine Equiv.Sim.step (Equiv.FieldIs.load (by assumption)) ?_
      | tree_run1))
  | _ => evalTactic (← `(tactic| tree_run1))

/-- The proof of a function of a wrapper's backend. -/
macro "inner_run" : tactic => `(tactic| repeat' inner_run1)

end Equiv.TreeTactic
