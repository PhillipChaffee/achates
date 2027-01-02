import Equiv.BstrRef
/-!
# Where a returned view lies, and a length stored alone

* `BstrIn.store_len_sub`: a store of the `len` member alone into the 16
  bytes of a `struct bstr` through a pointer (`bstr_eatend`'s
  `s->len -= prefix.len`). The start stays, so the slot then holds the
  first bytes of the view it held.
* `rust_guard`: what a Rust callee's result says of its tests. Where the
  run has `f .. = .ok v` from a call, and the facts on the path decide
  which branch of `f`'s first test gives `v`, the test's outcome becomes
  a hypothesis (a true `bstr_endswith` had a suffix no longer than the
  string).
* `TailFrom`, `Tail`, `TailAt`: where a view a function returns lies in
  its `bstr` argument, the end of it from byte `k` on, for a caller that
  measures pointers from the argument's start (`split_ext`). The
  generator adds one to a callee's theorem as such a caller states it.
  At the callee's leaves, `tail_close` (after `leaf_any`) and `tail_leaf`
  (after `call_leaf`) prove it; at the caller's calls, `tail_split`
  takes it apart before `call_facts`.
* The sizes of a memory with five locals, compared, and a `bstr` loaded
  whole from a local taken as the value stored there before a call is
  matched against it (`sym_step_loop`).
-/
open Achates
namespace Equiv

/-- The bytes of a `bstr` value with its `len` member written. -/
theorem extract_write_len (d : Array MByte) (o : Nat) (x : Array MByte) (hx : x.size = 8)
    (hd : o + 16 ≤ d.size) :
    (write d (o + 8) x).extract o (o + 16) = write (d.extract o (o + 16)) 8 x := by
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_extract, Loop.size_write, Loop.write_get, Array.size_extract, hx]
  by_cases h1 : j < 8
  · simp [show ¬ (o + 8 ≤ o + j) by omega, show ¬ (8 ≤ j) by omega,
      show j < min (o + 16) d.size - o by omega]
  · by_cases h2 : j < 16
    · simp [show o + 8 ≤ o + j by omega, show o + j < o + 8 + 8 by omega,
        show o + j < d.size by omega, show 8 ≤ j by omega, show j < 8 + 8 by omega,
        show j < min (o + 16) d.size - o by omega, show o + j - (o + 8) = j - 8 by omega]
    · simp [show ¬ (j < min (o + 16) d.size - o) by omega]

/-- The start of a `bstr` value whose `len` member was written. -/
theorem get_ptr_write_len (v : Agg) (x : Array MByte) :
    Agg.get Ptr ⟨write v.bytes 8 x⟩ 0 = Agg.get Ptr v 0 :=
  Loop.agg_get_write_other Ptr v.bytes 8 x 0 (Or.inl (by decide))

/-- The `len` member of a `bstr` value, written. -/
theorem get_len_write_len (v : Agg) (x : Array MByte) (hx : x.size = 8) (hv : v.bytes.size = 16)
    (n : Nat) (hn : x = CVal.encode (UInt.ofNat 64 n)) :
    Agg.get U64 ⟨write v.bytes 8 x⟩ 8 = .ok (UInt.ofNat 64 n) := by
  rw [Loop.agg_get_write, Loop.extract_write_same _ _ _ _ (by rw [hx]; rfl) (by rw [hv]; decide), hn]
  exact CStr.decode_encode_u64 _

/-- A store of the `len` member alone, as the run's normal form has it:
`len - k` for the `len` the 16 bytes held. They then hold the first
`len - k` bytes of the view, at the same start. -/
theorem BstrIn.store_len_sub {X : Array Block} {va : Array VaArgs} {vl : Array VaState}
    {vc w0 : Nat} {b : Nat} {o : Int} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat}
    (h : BstrIn ⟨X, va, vl, vc, w0⟩ (.obj b o) s) (hk : k ≤ s.length)
    (ht : t.val = s.val.take (s.length - k)) :
    BstrIn ⟨X.modify b fun blk => { blk with
        data := write blk.data (o + 8).toNat (CVal.encode (UInt.ofNat 64 s.length - UInt.ofNat 64 k)) },
      va, vl, vc, w0⟩ (.obj b o) t := by
  obtain ⟨b', o', v, hp, ha, hby, ⟨hsz, q, hq, hl, hr⟩, hov⟩ := h
  cases hp
  have h0 : 0 ≤ o := (accessOk_facts ha).1
  have hlen : s.length < 2 ^ 64 := by
    have := Equiv.length_lt s
    simp only [Aeneas.Std.Slice.length] at this ⊢
    omega
  have hsub : UInt.ofNat 64 s.length - UInt.ofNat 64 k = UInt.ofNat 64 (s.length - k) := by
    show (⟨BitVec.ofNat 64 s.length - BitVec.ofNat 64 k⟩ : UInt 64) = ⟨BitVec.ofNat 64 _⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub]
  generalize hxdef : CVal.encode (UInt.ofNat 64 (s.length - k)) = x
  have hx : x.size = 8 := by rw [← hxdef]; exact CStr.size_encode_uint _
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data (o + 8).toNat x }, va, vl,
      vc, w0⟩ : Mem) = wr ⟨X, va, vl, vc, w0⟩ b (o + 8) x := by
    simp [wr, show 0 ≤ o + 8 by omega]
  rw [hw]
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  have hne : b ≠ qb := hov b o qb qo rfl hq
  have htl : t.length = s.length - k := by
    simp only [Aeneas.Std.Slice.length, ht, List.length_take] at *
    omega
  refine ⟨b, o, ⟨write v.bytes 8 x⟩, rfl, (accessOk_wr _ b (o + 8) x b o 16 8 true).mpr ha, ?_,
    ⟨by simp [Loop.size_write, hsz], .obj qb qo, by rw [get_ptr_write_len]; exact hq,
      by rw [htl]; exact get_len_write_len v x hx hsz _ hxdef.symm, ?_⟩, ?_⟩
  · -- The 16 bytes: the old ones with the `len` member written.
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨-, -, hn, -, -⟩ := ha
      simp only [bytesAt, blockOf] at hby
      simp only [bytesAt, blockOf, wr_getElem?, show 0 ≤ o + 8 by omega, true_and, ite_true,
        hb, Option.map_some, Option.getD_some] at hby ⊢
      rw [show (o + 8).toNat = o.toNat + 8 by omega, extract_write_len _ _ _ hx (by omega), hby]
    · exact ha.elim
  · -- The bytes, the first ones of the region, in a block the store missed.
    rw [ht]
    refine region_wr_apart (Loop.region_take hr _) ?_
    simp only [ApartAt]
    exact Or.inl (Ne.symm hne)
  · intro b1 o1 b2 o2 h1 h2
    cases h1
    rw [get_ptr_write_len] at h2
    exact hov _ _ _ _ rfl h2

/-- Where a view lies in its argument: the `bstr` value `r` (the port's
`y`) is the end of the `bstr` value `a` (the port's `s`) from byte `k` on.
If `s` is shorter than 2^31 bytes, so that C's `int` positions in it are
exact, `r` starts `k` bytes after `a`, in `a`'s block, and `y` is `s`
without its first `k` bytes (empty if `k` is past its end); where `j` is
a position in `s`, `k` is `j`. -/
def TailFrom (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) (j : Int) : Prop :=
  s.length < 2 ^ 31 → ∃ (b : Nat) (o : Int) (k : Nat), Agg.get Ptr a 0 = .ok (.obj b o) ∧
    Agg.get Ptr r 0 = .ok (.obj b (o + k)) ∧ y.val = s.val.drop k ∧
    (0 ≤ j → j ≤ s.length → (k : Int) = j)

/-- `TailFrom` with no position given. -/
abbrev Tail (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  TailFrom a s r y (-1)

/-- An argument returned as it came is its own end. -/
theorem TailFrom.self {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat} {o : Int}
    (ha : Agg.get Ptr a 0 = .ok (.obj b o)) : TailFrom a s a s 0 :=
  fun _ => ⟨b, o, 0, ha, by simpa using ha, by simp, fun _ _ => rfl⟩

/-- An end from a given position is an end. -/
theorem TailFrom.tail {a r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {j : Int}
    (h : TailFrom a s r y j) : Tail a s r y := by
  intro hs
  obtain ⟨b, o, k, ha, hr, hy, -⟩ := h hs
  exact ⟨b, o, k, ha, hr, hy, fun h _ => absurd h (by decide)⟩

/-- The end of an end of `p` is an end of `p`. -/
theorem TailFrom.trans {p a r : Agg} {sp sa y : Aeneas.Std.Slice Aeneas.Std.U8} {j1 j2 : Int}
    (h1 : TailFrom p sp a sa j1) (h2 : TailFrom a sa r y j2) : Tail p sp r y := by
  intro hp
  obtain ⟨b, o, k1, hpa, hpr, hy1, -⟩ := h1 hp
  have h_sa : sa.length < 2 ^ 31 := by
    simp only [Aeneas.Std.Slice.length, hy1, List.length_drop] at hp ⊢
    omega
  obtain ⟨b', o', k2, hpa', hpr', hy2, -⟩ := h2 h_sa
  rw [hpr] at hpa'
  injection hpa' with hpa'
  injection hpa' with hb ho
  subst hb
  refine ⟨b, o, k1 + k2, hpa, ?_, by rw [hy2, hy1, List.drop_drop], fun h _ => absurd h (by decide)⟩
  rw [hpr', ← ho]
  congr 2
  push_cast
  ring

/-- `TailFrom` for a call whose end argument `e` is the length of `s`
(`bstr_splice(x, a, x.len)`): what a callee's theorem says of its view,
for any end, at no cost to a caller that passes another. -/
def TailAt (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) (r : Agg)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) (j : Int) (e : I32) : Prop :=
  e = UInt.toS 32 (UInt.ofNat 64 s.length) → TailFrom a s r y j

/-- `TailFrom` of a `bstr` value the C side built `X` bytes into `a`. -/
theorem tailFrom_lit {a : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {d : Array MByte}
    (hd : d.size = 16) {b : Nat} {o X : Int} {x : U64} {j : Int}
    (ha : Agg.get Ptr a 0 = .ok (.obj b o))
    (h : s.length < 2 ^ 31 → 0 ≤ X ∧ y.val = s.val.drop X.toNat ∧ (0 ≤ j → j ≤ s.length → X = j)) :
    TailFrom a s ⟨write (write d 0 (CVal.encode (Ptr.obj b (o + X)))) 8 (CVal.encode x)⟩ y j := by
  intro hs
  obtain ⟨h0, hy, hj⟩ := h hs
  refine ⟨b, o, X.toNat, ha, ?_, hy, fun h1 h2 => by have := hj h1 h2; omega⟩
  rw [get_ptr_lit hd]
  congr 2
  omega

/-- `TailFrom` of an argument returned as it came. -/
theorem tailFrom_same {m : Mem} {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {p : Ptr} {j : Int}
    (ha : Agg.get Ptr a 0 = .ok p) (hp : Region m p s.val)
    (hj : s.length < 2 ^ 31 → 0 ≤ j → j ≤ s.length → j = 0) :
    TailFrom a s ⟨a.bytes⟩ s j := by
  obtain ⟨b, o, rfl⟩ := region_obj hp
  exact fun hs => ⟨b, o, 0, ha, by simpa using ha, by simp, fun h1 h2 => by
    have := hj hs h1 h2; omega⟩

/-- Two ends of a list past its length are the same, empty. -/
theorem drop_beyond {l : List Aeneas.Std.U8} {i k : Nat} (hi : l.length ≤ i) (hk : l.length ≤ k) :
    l.drop i = l.drop k := by
  rw [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le hk]

/-- `&s[i..j]` with `j` at or past the end is the end of `s` from `i`. -/
theorem take_drop_eq {l : List Aeneas.Std.U8} {i k n : Nat} (hi : i = k) (hn : l.length - i ≤ n) :
    (l.drop i).take n = l.drop k := by
  subst hi
  exact List.take_of_length_le (by rw [List.length_drop]; omega)

/-- The last two members of a theorem stated for use as a step of a
caller: the block the result points into, and where it lies in it. -/
theorem and_last2 {a b c d e : Prop} (h : a ∧ b ∧ c) (hd : d) (he : e) : a ∧ b ∧ c ∧ d ∧ e :=
  ⟨h.1, h.2.1, h.2.2, hd, he⟩

/-- Marks a Rust call whose tests `rust_guard` has taken. -/
def Guarded {α : Type} (_ : α) : Prop := True

/-- The sizes of a memory with five locals pushed, compared (the steps
have them for three and four): a store into the first local evaluates. -/
theorem eq_add_one_four (a : Nat) : (a = a + 1 + 1 + 1 + 1) = False := eq_false (by omega)
theorem add_one_four_eq (a : Nat) : (a + 1 + 1 + 1 + 1 = a) = False := eq_false (by omega)
theorem lt_add_one_four (a : Nat) : (a < a + 1 + 1 + 1 + 1) = True := eq_true (by omega)

attribute [equiv_loop] eq_add_one_four add_one_four_eq lt_add_one_four

end Equiv

open Lean Elab Tactic Meta in
/-- What a Rust callee's result says of its first test: for a hypothesis
`f .. = .ok v` (`f` a definition, as `call_step` leaves it), a copy with
`f` unfolded, split at that test. A branch whose result cannot be `v` on
this path closes (its result is another constructor or literal than the
facts give `v`); where exactly one branch is left, its test's outcome is
a hypothesis and the call is marked `Guarded`. Fails where nothing is
learned. -/
elab "rust_guard" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut done : Array Expr := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Equiv.Guarded 2 then done := done.push (ty.getArg! 1)
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOfArity ``Aeneas.Std.Result.ok 2 do continue
    let some f := lhs.getAppFn.constName? | continue
    unless (← getEnv).find? f matches some (.defnInfo _) do continue
    if done.contains lhs then continue
    let saved ← saveState
    try
      let h ← Term.exprToSyntax d.toExpr
      let l ← Term.exprToSyntax lhs
      Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
        have hg := $h
        unfold $(mkIdent f):ident at hg
        try dsimp only at hg
        split at hg
        all_goals try (first
          | (simp only [Aeneas.Std.Result.ok.injEq, reduceCtorEq] at hg; done)
          | (simp only [Aeneas.Std.Result.ok.injEq] at hg; subst hg; contradiction)
          | (simp only [Aeneas.Std.Result.ok.injEq] at hg; rw [← hg] at *; contradiction)))))
      unless (← getGoals).length == 1 do throwError "rust_guard: the result decides no test"
      evalTactic (← `(tactic| have : Equiv.Guarded $l := trivial))
      return
    catch e =>
      if e.isRuntime then throw e
      saved.restore
  throwError "rust_guard: no call whose result decides a test"

/-- `BstrIn` where the run stored the `len` member alone (`len - k`). -/
macro_rules
  | `(tactic| slot_bstr) => `(tactic| (
      refine Equiv.BstrIn.store_len_sub (by assumption) ?_ ?_
      · scalar_tac
      · simp only [Aeneas.Std.Slice.length] at *
        first | rfl | (congr 1; scalar_tac) | simp_all))

/-- The run of a function with a `bstr` through a pointer (`slot_run`),
taken on where a callee's result decides one of the callee's tests
(`rust_guard`). -/
macro "views_slot_run" : tactic => `(tactic| (
    slot_run
    all_goals repeat (rust_guard; slot_run)))

open Lean in
/-- Whether `e` is one of the relations that say where a view lies. -/
def Equiv.saysWhere (e : Expr) : Bool :=
  e.isConstOf ``Equiv.TailFrom || e.isConstOf ``Equiv.Tail || e.isConstOf ``Equiv.TailAt

open Lean Elab Tactic Meta in
/-- Succeeds when the goal says where a view lies (`Equiv.saysWhere`). -/
elab "tail_goal" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? Equiv.saysWhere).isSome do
    throwError "tail_goal: the goal says nothing of where a view lies"

/-- Where the view a function returns lies, at a leaf of its own run: an
argument as it came (`tailFrom_same`), or a `bstr` value the C side built
`X` bytes into it, whose Rust counterpart is the argument's bytes from an
offset the run's arithmetic shows to be `X` (`tailFrom_lit`). -/
macro "tail_close" : tactic => `(tactic| (
    unfold Equiv.TailAt
    intro hv
    subst hv
    first
      | (with_reducible refine Equiv.tailFrom_same (by assumption) (by assumption) ?_
         intro hs h1 h2
         simp only [Aeneas.Std.Slice.length, decide_eq_true_eq] at *
         omega)
      | (with_reducible refine Equiv.tailFrom_lit (by assumption) (by assumption) ?_
         intro hs
         refine ⟨?_, ?_, ?_⟩
         · off_arith
         · simp only [Equiv.subslice_val, Equiv.drop_val]
           first
             | (refine Equiv.take_drop_eq ?_ ?_ <;> off_arith)
             | (refine Equiv.drop_beyond ?_ ?_ <;> off_arith)
         · intro h1 h2
           off_arith)))

/-- `leaf_any` for a theorem that also says where its view lies. -/
macro_rules | `(tactic| leaf_any) => `(tactic| (
    tail_goal
    block_leaf
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok,
      Equiv.drop_val, Equiv.subslice_val, and_assoc]
    refine Equiv.and_last2 ?_ ?blk ?tl
    case blk => same_block
    case tl => tail_close
    first | leaf_same_core | leaf_view_core))

open Lean Meta in
/-- `R` with its premise taken, where `R` is a `TailAt` whose end is, as
written, the length: the proof `pc` of `R` applied to `rfl`. -/
def Equiv.tailAtTaken (c pc : Expr) : MetaM (Expr × Expr) := do
  unless c.isAppOfArity ``Equiv.TailAt 6 do return (c, pc)
  let some u ← unfoldDefinition? c | return (c, pc)
  let .forallE _ prem body _ := u | return (c, pc)
  let some (_, e, want) := prem.eq? | return (c, pc)
  unless ← withReducible (isDefEq e want) do return (c, pc)
  let p ← mkEqRefl e
  return (body.instantiate1 p, mkApp pc p)

open Lean Elab Tactic Meta in
/-- A callee's result `IsBstr .. ∧ SameBlock .. ∧ R`, where `R` says
where the view lies: `R` apart as `htail` (`TailAt`'s premise taken
where the end passed is the length), the rest as `hres` for
`call_facts`. -/
elab "tail_split" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.isAppOfArity ``And 2 && (ty.getArg! 0).isAppOf ``Equiv.IsBstr do continue
    let rest := (ty.getArg! 1).consumeMData
    unless rest.isAppOfArity ``And 2 do continue
    let c := rest.getArg! 1
    unless (c.find? Equiv.saysWhere).isSome do continue
    let a := ty.getArg! 0
    let b := rest.getArg! 0
    let h := d.toExpr
    let pr := mkApp3 (mkConst ``And.right) a rest h
    let pab := mkApp4 (mkConst ``And.intro) a b (mkApp3 (mkConst ``And.left) a rest h)
      (mkApp3 (mkConst ``And.left) b c pr)
    let (tc, pc) ← Equiv.tailAtTaken c (mkApp3 (mkConst ``And.right) b c pr)
    let (_, g) ← (← getMainGoal).assertHypotheses
      #[{ userName := `hres, type := mkAnd a b, value := pab },
        { userName := `htail, type := tc, value := pc }]
    replaceMainGoal [← g.clear d.fvarId]
    return
  throwError "tail_split: no result that says where its view lies"

/-- `call_facts` of a result that also says where its view lies. -/
macro_rules | `(tactic| call_facts) => `(tactic| (tail_split; call_facts))

open Lean Elab Tactic Meta in
/-- Succeeds when the goal mentions `SameBlock`. -/
elab "block_goal" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless (tgt.find? (·.isConstOf ``Equiv.SameBlock)).isSome do
    throwError "block_goal: the goal has no `SameBlock`"

/-- Where a view a function returns lies, at a leaf of a run of calls: an
argument as it came, what a callee returned, or an end of what a callee
returned. -/
macro "tail_leaf" : tactic => `(tactic| first
  | (with_reducible refine Equiv.tailFrom_same (by assumption) (by assumption) ?_
     intro hs h1 h2
     simp only [Aeneas.Std.Slice.length, decide_eq_true_eq] at *
     omega)
  | exact Equiv.TailFrom.tail (by assumption)
  | exact Equiv.TailFrom.trans (by assumption) (by assumption))

/-- `call_leaf` for a theorem stated for use as a step of a caller: the
block its result points into (`SameBlock`), and where the view lies in
it where the theorem says so. -/
macro_rules | `(tactic| call_leaf) => `(tactic| (
    block_goal
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
    refine Equiv.and_of_left ?u ?b
    case u =>
      first
        | exact Equiv.Loop.unchanged_pop1 (by unchanged_from_start)
        | exact Equiv.Loop.unchanged_pop2 (by unchanged_from_start)
        | pop_frame
    case b =>
      intro hUf
      first
        | (with_reducible refine And.intro ?bs (And.intro ?blk ?tl)
           case tl => tail_leaf)
        | with_reducible refine And.intro ?bs ?blk
      case blk => first | (with_reducible assumption) | same_block
      case bs =>
        first
          | bstr_result
          | (refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
             case hr => assumption
             case hs => assumption
             case hargs =>
               intro a ha
               simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
               subst ha
               exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
             case f1 => loop_frame
             case f2 => exact Equiv.unchanged_frame hUf)))

/-- A step of the loop tier's run that comes first where this module is
imported: a `struct bstr` value loaded whole from a local is the value
stored there (`extract_all`, its 16 bytes all of the local's), before a
call is matched against it. Matching the loaded bytes against the stored
value instead unfolds `Array.extract`. -/
macro_rules | `(tactic| sym_step_loop) => `(tactic| (
    rw [Equiv.extract_all]
    on_goal 2 => (with_reducible assumption)))
