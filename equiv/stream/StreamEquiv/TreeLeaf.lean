import StreamEquiv.TreeWrap
import StreamEquiv.TreeLocals
import StreamEquiv.TreeContext

/-! # A backend's function that reads from outside

`stream_file.c`, `stream_lavf.c` and `stream_cb.c` hand the caller's buffer
to the operating system, FFmpeg or a client, whose contract says what it
reads (`Host.ReadInto`). `Loose.file`, `Loose.lavf` and `Loose.cb` open the
`priv` of each, and `Loose.host_read` is the state after such a call;
`Loose.ctx_read` where the call wrote the stream's `AVIOContext` too.
-/

namespace Equiv.StreamGen
open Achates rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 : List Nat} {W : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums}

/-- The backend of a stream whose `fill_buffer` is that of a stream that
wraps none. -/
theorem Backing.leaf {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn}
    {pv : backend.Priv} (h : Backing wd K m d pp f s g pv P)
    (hf : f = .FileFillBuffer ∨ f = .LavfFillBuffer ∨ f = .CbFillBuffer) : Leaf wd K m pp f s g pv P := by
  cases d with
  | zero => exact h
  | succ d =>
    rcases h with h | ⟨_, _, _, _, _, -, -, -, h, -⟩ | ⟨_, _, _, _, _, _, -, -, -, h, -⟩ |
      ⟨_, _, _, _, _, -, -, -, h, -⟩
    · exact h
    all_goals (exfalso; rcases hf with hf | hf | hf <;> simp [hf] at h)

/-- The `priv` of `stream_lavf.c`. -/
theorem Loose.lavf (h : Loose init wd K d m0 N0 W b q pp P v n m) (hf : v.fill_buffer = .LavfFillBuffer) :
    ∃ i k, pp = .obj i 0 ∧ P = [i] ∧ v.priv_ = .Lavf k ∧ wd.names pp k.id := by
  rcases h.back.leaf (.inr (.inl hf)) with ⟨h1, -⟩ | ⟨_, _, _, _, -, -, -, h1, -⟩ |
    ⟨_, _, _, -, -, -, h1, -⟩ | ⟨i, k, rfl, rfl, h2, h1, -, -, -, h3⟩ | ⟨_, _, -, -, -, h1, -⟩
  case inr.inr.inr.inl => exact ⟨i, k, rfl, rfl, h2, h3⟩
  all_goals (exfalso; simp [hf] at h1)

/-- The `priv` of `stream_cb.c`. -/
theorem Loose.cb (h : Loose init wd K d m0 N0 W b q pp P v n m) (hf : v.fill_buffer = .CbFillBuffer) :
    ∃ c i k, pp = .obj c 0 ∧ v.priv_ = .Cb ⟨i, k⟩ ∧ StructAt m c 56 ∧ Host.CbInfoAt wd.cbs m (.obj c 0) i := by
  rcases h.back.leaf (.inr (.inr hf)) with ⟨h1, -⟩ | ⟨_, _, _, _, -, -, -, h1, -⟩ |
    ⟨_, _, _, -, -, -, h1, -⟩ | ⟨_, _, -, -, -, h1, -⟩ | ⟨c, ⟨i, k⟩, rfl, h1, h2, h3, -, -, h4, h5⟩
  case inr.inr.inr.inr => exact ⟨c, i, k, rfl, h2, h4, h5⟩
  all_goals (exfalso; simp [hf] at h1)

/-- After a call that read `x` bytes into the caller's buffer. -/
theorem Loose.host_read (h : Loose init wd K d m0 N0 Nowhere b q pp P v n m) {p : Ptr} {l x : Int}
    {t t' : List Aeneas.Std.U8} (hr : Host.ReadInto m m' p l x t t') (hw : Host.Writable m p l.toNat 1)
    (hp : ∀ c o, p = .obj c o → c ∉ b :: P ∧ ¬ K c) :
    Loose init wd K d m0 N0 (Span p x.toNat) b q pp P v n m' ∧ BufFilled m' p l x t t' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  obtain ⟨c, o, rfl, -⟩ := hw
  exact ⟨h.wrote (fun A => (moved_unchangedIn h3 [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h)) (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hp _ _ rfl) _
    (fun _ _ h => h.elim) (fun _ _ h => h), ⟨h1, h2, h4, h5⟩⟩

/-- As `Loose.host_read`, for a call that wrote the context before. -/
theorem Loose.ctx_read (h : Loose init wd K d m0 N0 Nowhere b q pp P v n m) {pb : avio.AvioContext} (hv : v.priv_ = .Lavf pb)
    {k : Nat} {p : Ptr} {l x : Int} {t t' : List Aeneas.Std.U8}
    (hr : ∃ m1, UnchangedIn m m1 [(pp, k)] ∧ Host.ReadInto m1 m' p l x t t') (hw : Host.Writable m p l.toNat 1)
    (hp : ∀ c o, p = .obj c o → c ∉ b :: P ∧ ¬ K c) :
    Loose init wd K d m0 N0 (Span p x.toNat) b q pp P v n m' ∧ BufFilled m' p l x t t' := by
  obtain ⟨m1, hU, h1, h2, h3, h4, h5⟩ := hr
  obtain ⟨c, o, rfl, -⟩ := hw
  exact ⟨(h.ctx_wrote hv hU).wrote (fun A => (moved_unchangedIn h3 [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h)) (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hp _ _ rfl) _
    (fun _ _ h => h.elim) (fun _ _ h => h), ⟨h1, h2, h4, h5⟩⟩

/-- The context is one of the stream's blocks, and the buffer is not. -/
theorem context_apart {i : Nat} {o : Int} {p : Ptr} (h : ∀ c o, p = .obj c o → c ∉ [b, i] ∧ ¬ K c) :
    ∀ b1 o1 b2 o2, Ptr.obj i o = .obj b1 o1 → p = .obj b2 o2 → b1 ≠ b2 := by
  rintro _ _ b2 o2 ⟨⟩ hp rfl
  exact (h _ _ hp).1 (by simp)

/-- An error for another, or for nothing read. -/
theorem _root_.Equiv.BufFilled.error {p : Ptr} {l x : Int} {t t' : List Aeneas.Std.U8} (h : BufFilled m p l x t t')
    (hx : x ≤ 0) {y : Int} (hy : y ≤ 0) (hl : y ≤ l) : BufFilled m p l y t t' := by
  have h1 := h.region
  have h2 := h.rest
  rw [show x.toNat = 0 by omega] at h1 h2
  exact ⟨hl, h.length, by rw [show y.toNat = 0 by omega]; exact h1, by rw [show y.toNat = 0 by omega]; exact h2⟩

/-- The first `l` of the port's bytes, handed out and put back. -/
theorem port_first {t : Aeneas.Std.Slice Aeneas.Std.U8} {l : Aeneas.Std.I32} (h0 : 0 ≤ l.val)
    (hl : l.val ≤ (t.length : Int)) :
    ∃ s1 back, Aeneas.Std.core.slice.index.Slice.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) t
        { «end» := Aeneas.Std.IScalar.hcast .Usize l } = .ok (s1, back) ∧
      s1.val = t.val.take l.val.toNat ∧ s1.length = l.val.toNat ∧
      ∀ s2 : Aeneas.Std.Slice Aeneas.Std.U8, s2.length = s1.length →
        (back s2).val = s2.val ++ t.val.drop l.val.toNat := by
  have hu := usize_i32 h0
  have hs : l.val.toNat ≤ t.val.length := by have : t.length = t.val.length := rfl; omega
  have h1 : t.val.slice 0 (Aeneas.Std.IScalar.hcast .Usize l : Aeneas.Std.Usize).val = t.val.take l.val.toNat := by
    rw [hu]; simp [List.slice]
  have hlen : ∀ {l : List Aeneas.Std.U8} (h : l.length ≤ Aeneas.Std.Usize.max),
      (Aeneas.Std.Slice.from l h).length = l.length := fun h => by
    change (Aeneas.Std.Slice.from _ h).val.length = _
    rw [Aeneas.Std.Slice.from_val]
  have h5 : (t.val.take l.val.toNat).length = l.val.toNat := by rw [List.length_take]; omega
  refine ⟨_, _, port_index_mut_to (by rw [hu]; exact hs), by rw [Aeneas.Std.Slice.from_val, h1],
    by rw [hlen, h1, h5], fun s2 hs2 => ?_⟩
  rw [hlen, h1, h5] at hs2
  have h2 : s2.val.length = l.val.toNat := hs2
  rw [Aeneas.Std.Slice.from_val]
  have h3 := take_setSlice (s := t.val) (d := s2.val) (k := 0) rfl (by omega)
  have h4 := drop_setSlice (s := t.val) (d := s2.val) (k := 0) rfl (by omega)
  rw [← List.take_append_drop (0 + s2.val.length) (t.val.setSlice! 0 s2.val), h3, h4, h2]
  simp

/-- `port_first`, as a step of the port's. -/
theorem port_firsts {α γ : Type} {R : α → Mem → Aeneas.Std.Result γ → Prop} {c : Nat → Achates.M α}
    {t : Aeneas.Std.Slice Aeneas.Std.U8} {l : Aeneas.Std.I32}
    {k : _ → Aeneas.Std.Result γ} (h0 : 0 ≤ l.val) (hl : l.val ≤ (t.length : Int))
    (hk : ∀ s1 back, s1.val = t.val.take l.val.toNat → s1.length = l.val.toNat →
      (∀ s2 : Aeneas.Std.Slice Aeneas.Std.U8, s2.length = s1.length →
        (back s2).val = s2.val ++ t.val.drop l.val.toNat) → Sim R c m (k (s1, back))) :
    Sim R c m (Aeneas.Std.bind (Aeneas.Std.core.slice.index.Slice.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) t
        { «end» := Aeneas.Std.IScalar.hcast .Usize l }) k) := by
  obtain ⟨s1, back, h1, h2, h3, h4⟩ := port_first h0 hl
  exact Sim.port (bind_ok_of h1 _) (hk s1 back h2 h3 h4)

/-- What a read into the first `l` of the port's bytes did to all of them. -/
theorem _root_.Equiv.Host.ReadInto.within {p : Ptr} {l x : Int} {t s1 s2 t' : List Aeneas.Std.U8}
    (h : Host.ReadInto m m' p l x s1 s2) (h1 : s1 = t.take l.toNat) (hl : l.toNat ≤ t.length)
    (h2 : t' = s2 ++ t.drop l.toNat) : Host.ReadInto m m' p l x t t' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  have hs1 : s1.length = l.toNat := by rw [h1, List.length_take]; omega
  subst h2
  refine ⟨g1, ?_, g3, ?_, ?_⟩
  · simp only [List.length_append, List.length_drop]; omega
  · rw [List.take_append_of_le_length (by omega)]; exact g4
  · rw [List.drop_append_of_le_length (by omega), g5, h1, ← List.drop_append_of_le_length (by rw [← h1]; omega),
      List.take_append_drop]

theorem _root_.Equiv.Host.ReadInto.first {p : Ptr} {l : Aeneas.Std.I32} {x : Int} {t s1 s2 t' : List Aeneas.Std.U8}
    (h : Host.ReadInto m m' p (l.val.toNat : Int) x s1 s2) (h0 : 0 ≤ l.val) (h1 : s1 = t.take l.val.toNat)
    (hl : l.val ≤ (t.length : Int)) (h2 : s2.length = s1.length → t' = s2 ++ t.drop l.val.toNat) :
    Host.ReadInto m m' p (SInt.toInt (imI32 l)) x t t' := by
  have h3 : (l.val.toNat : Int) = SInt.toInt (imI32 l) := by simp only [img]; omega
  have h4 := h.within (t := t) (by rw [Int.toNat_natCast]; exact h1) (by omega)
    (t' := t') (by rw [Int.toNat_natCast]; exact h2 h.2.1)
  rw [h3] at h4
  exact h4

/-- A count above 0 as a `size_t`. -/
theorem count_nat {l : Aeneas.Std.I32} (h : 0 ≤ l.val) :
    (Achates.SInt.toU 64 (imI32 l)).toNat = l.val.toNat := by
  have h1 : (Achates.SInt.toU 64 (imI32 l)).toNat = (l.bv.signExtend 64).toNat := rfl
  have h2 : (l.bv.signExtend 64).toInt = l.bv.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have h3 : l.bv.toInt = l.val := rfl
  have h4 := BitVec.toInt_eq_toNat_cond (l.bv.signExtend 64)
  have h5 := (l.bv.signExtend 64).isLt
  rw [h1]
  split at h4 <;> omega

/-- A `long` a count was read as, for the `int` it is kept as. -/
theorem i64_kept {y : Aeneas.Std.I64} {l : Int} (h1 : -1 ≤ y.val) (h2 : y.val ≤ l) (hl : l < 2 ^ 31) :
    (Aeneas.Std.IScalar.cast .I32 y).val = y.val := by
  rw [Aeneas.Std.IScalar.cast_val_eq]
  exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)

end Equiv.StreamGen

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (goalArgs)

/-- The call through a pointer `v` that may be NULL, which is undefined there. -/
elab "host_ptr" : tactic => withMainContext do
  let some x ← Equiv.SimTactic.nextOp | throwError "host_ptr: no operation"
  let some mi ← matchMatcherApp? x | throwError "host_ptr: no call through a pointer"
  let some d := mi.discrs[0]? | throwError "host_ptr: no pointer"
  unless (← whnfR (← inferType d)).isConstOf ``Achates.Ptr do throwError "host_ptr: no pointer"
  let d ← Term.exprToSyntax d
  evalTactic (← `(tactic| (
    obtain ⟨p0, $(mkIdent `h_ptr)⟩ : ∃ p0, p0 = $d := ⟨_, rfl⟩
    rw [← $(mkIdent `h_ptr)]
    cases p0 <;> first
      | exact Equiv.Sim.undef (Equiv.Host.run_ub _ _) trivial
      | (dsimp only; rw [$(mkIdent `h_ptr):ident]))))

/-- What a contract with the outside world asks. -/
macro "host_side" : tactic => `(tactic| first
  | assumption
  | exact Equiv.StreamGen.context_apart $(mkIdent `h_buf_off)
  | exact ($(mkIdent `hS)).kept.1 _ (by assumption)
  | exact ($(mkIdent `h_buf)).less (by simp only [img] at *; img_omega)
  | (rw [Equiv.StreamGen.count_nat (by simp only [img] at *; img_omega)]
     first
       | exact ($(mkIdent `h_buf)).less (by simp only [img] at *; img_omega)
       | (simp only [img] at *; img_omega))
  | (simp only [img] at *; assumption)
  | (simp only [img] at *; img_omega))

/-- A call of a function outside, by the contract with it. -/
elab "host_call" : tactic => do
  simNorm
  portNorm
  let r := (← goalArgs)[5]!.consumeMData
  unless r.isAppOfArity ``Aeneas.Std.bind 4 do
    evalTactic (← `(tactic| refine Equiv.Sim.port (Equiv.bind_ok_self _).symm ?_))
  let hs ← withMainContext do
    return (← getLCtx).decls.toList.reduceOption.filter fun h =>
      "contract_".isPrefixOf h.userName.toString
  let s ← saveState
  let mut why := m!""
  for h in hs do
    s.restore
    try
      let g ← getMainGoal
      let (gs, holes) ← g.withContext do
        let some t ← unfoldDefinition? h.type | throwError "host_call: no contract"
        let (xs, _, t) ← forallMetaTelescope t
        let t := t.consumeMData
        let gs ← g.apply (← mkConstWithFreshMVarLevels ``Equiv.Sim.call)
        let some gh ← gs.findM? fun g' => do
            return (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Equiv.Equal 6
          | throwError "host_call: no theorem"
        let u := (← instantiateMVars (← gh.getType)).consumeMData
        -- The C side's arguments first: a number of the port's is the image of one.
        for i in [4, 3, 5, 2] do
          if i == 5 then
            for (x, y) in (u.getArg! 5).consumeMData.getAppArgs.zip (t.getArg! 5).consumeMData.getAppArgs do
              let y ← instantiateMVars y
              -- One the C side does not hand on is known by the port's.
              if y.isAppOfArity ``Equiv.i32 1 && y.appArg!.isMVar then
                discard <| isDefEq y.appArg! (mkApp (mkConst ``Equiv.imI32) x)
          unless ← isDefEq (u.getArg! i) (t.getArg! i) do
            throwError "host_call: the contract has{indentExpr (← instantiateMVars (t.getArg! i))}\nand the call{indentExpr (← instantiateMVars (u.getArg! i))}"
        gh.assign (mkAppN (.fvar h.fvarId) xs)
        let mut holes := []
        for x in xs do
          if let .mvar id := ← instantiateMVars x then holes := holes ++ [id]
        return (gs, holes)
      let gs := holes ++ gs
      let mut rest := []
      for g' in gs do
        if ← g'.isAssigned then continue
        setGoals [g']
        let u := (← instantiateMVars (← g'.getType)).consumeMData
        if u.isAppOf ``Equiv.FuelMono then evalTactic (← `(tactic| tree_mono))
        else if (u.find? (·.isConstOf ``Equiv.Sim)).isSome then rest := rest ++ [g']
        else if ← isProp u then evalTactic (← `(tactic| host_side))
      setGoals rest
      return
    catch e => why := why ++ m!"\n{e.toMessageData}"
  s.restore
  throwError "host_call: no contract for the next call{why}"

/-- What comes after a call that read into the caller's buffer. -/
macro "host_got" : tactic => `(tactic| (
  first
    | (clear $(mkIdent `h_sees)
       rintro x M ⟨y, h1, t'⟩ - ⟨⟨$(mkIdent `hx), $(mkIdent `hR)⟩, $(mkIdent `h_sees)⟩
       dsimp only at $(mkIdent `h_sees):ident)
    | rintro x M ⟨y, h1, t'⟩ - ⟨$(mkIdent `hx), $(mkIdent `hR)⟩
  dsimp only at $(mkIdent `hx):ident $(mkIdent `hR):ident
  obtain ⟨x', hx'⟩ := Equiv.ex_i32 x
  subst hx'
  rw [Equiv.i32_imI32] at $(mkIdent `hx):ident
  subst $(mkIdent `hx)
  first
    | strict obtain ⟨$(mkIdent `hS), $(mkIdent `hF)⟩ := ($(mkIdent `hS)).host_read $(mkIdent `hR) $(mkIdent `h_buf) $(mkIdent `h_buf_off)
    | strict obtain ⟨$(mkIdent `hS), $(mkIdent `hF)⟩ := ($(mkIdent `hS)).ctx_read $(mkIdent `hpv) $(mkIdent `hR) $(mkIdent `h_buf) $(mkIdent `h_buf_off)
  try dsimp only))

/-- What comes after a call that returned a `long` and read into the
caller's buffer, all of it or the part the port handed out. -/
macro "host_got_long" : tactic => `(tactic| (
  first
    | (clear $(mkIdent `h_sees)
       rintro x M ⟨y, h1, t'⟩ - ⟨⟨$(mkIdent `hx), $(mkIdent `hlo), $(mkIdent `hR)⟩, $(mkIdent `h_sees)⟩
       dsimp only at $(mkIdent `h_sees):ident)
    | rintro x M ⟨y, h1, t'⟩ - ⟨$(mkIdent `hx), $(mkIdent `hlo), $(mkIdent `hR)⟩
  dsimp only at $(mkIdent `hx):ident $(mkIdent `hR):ident
  obtain ⟨x', hx'⟩ := Equiv.ex_i64 x
  subst hx'
  try rw [Equiv.StreamGen.count_nat (by simp only [img] at *; img_omega)] at $(mkIdent `hR):ident
  simp only [img, Equiv.i32_imI32, Equiv.i64_imI64] at $(mkIdent `hx):ident $(mkIdent `hlo):ident $(mkIdent `hR):ident ⊢
  subst $(mkIdent `hx)
  try dsimp only at $(mkIdent `hR):ident ⊢
  have h_kept := Equiv.StreamGen.i64_kept $(mkIdent `hlo) ($(mkIdent `hR)).1 (by simp only [img] at *; img_omega)
  rw [← h_kept] at $(mkIdent `hR):ident
  try
    have h_all := ($(mkIdent `hR)).first (by simp only [img] at *; img_omega) (by exact $(mkIdent `h_s1):ident)
      (by simp only [img] at *; img_omega) (by exact ($(mkIdent `h_back)) _)
    clear $(mkIdent `hR)
    have $(mkIdent `hR) := h_all
  obtain ⟨$(mkIdent `hS), $(mkIdent `hF)⟩ := ($(mkIdent `hS)).host_read $(mkIdent `hR) $(mkIdent `h_buf) $(mkIdent `h_buf_off)))

/-- The end of a backend's function that read from outside. -/
macro "host_leaf" : tactic => `(tactic| (
  subst $(mkIdent `hP)
  try simp only [img]
  first
    | rw [if_pos (by simp only [img, decide_eq_true_eq] at *; img_omega)]
    | rw [if_neg (by simp only [img, decide_eq_true_eq] at *; img_omega)]
    | skip
  refine Equiv.Sim.leaf ⟨_, rfl, ?h_l⟩
  case h_l =>
    dsimp only
    try refine ⟨?_, $(mkIdent `h_sees)⟩
    first
      | exact ($(mkIdent `hS)).read_end rfl $(mkIdent `hF) (Int.le_refl _) (fun _ _ h => h) (by inner_same) (by inner_same)
      | exact ($(mkIdent `hS)).read_end rfl (($(mkIdent `hF)).error (by simp only [img] at *; img_omega)
          (by simp only [img]; decide) (by simp only [img] at *; img_omega)) (Int.le_refl _)
          (fun i j h => (Equiv.StreamGen.Span.zero _ (by simp only [img] at *; img_omega) i j h).elim) (by inner_same) (by inner_same)))

/-- One step of a backend's function that reads from outside. -/
macro "leaf_run1" : tactic => `(tactic| first
  | (tree_port; host_leaf)
  | host_ptr
  | (host_call; first | host_got | host_got_long)
  | (tree_port
     refine Equiv.StreamGen.port_firsts (by simp only [img] at *; img_omega) (by simp only [img] at *; img_omega) ?_
     rintro s1 back $(mkIdent `h_s1) h_s1l $(mkIdent `h_back)
     try dsimp only)
  | inner_run1)

/-- The proof of a backend's function that reads from outside. -/
macro "leaf_run" : tactic => `(tactic| repeat' leaf_run1)

end Equiv.TreeTactic
