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
    {vc : Nat} {b : Nat} {o : Int} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat}
    (h : BstrIn ⟨X, va, vl, vc⟩ (.obj b o) s) (hk : k ≤ s.length)
    (ht : t.val = s.val.take (s.length - k)) :
    BstrIn ⟨X.modify b fun blk => { blk with
        data := write blk.data (o + 8).toNat (CVal.encode (UInt.ofNat 64 s.length - UInt.ofNat 64 k)) },
      va, vl, vc⟩ (.obj b o) t := by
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
      vc⟩ : Mem) = wr ⟨X, va, vl, vc⟩ b (o + 8) x := by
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

/-- Marks a Rust call whose tests `rust_guard` has taken. -/
def Guarded {α : Type} (_ : α) : Prop := True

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
