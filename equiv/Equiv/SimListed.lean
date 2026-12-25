import Equiv.SimGrown
import Equiv.StrListLoop
import Equiv.Global
import Equiv.Fill

/-!
# A URL written another way where its scheme is one of a list's

`normalize_url (ta_parent, filename)`: the scheme of the URL is compared
with each string of a static array of `char *` that ends in NULL; at the
first equal to it the function returns what a callee makes of the URL, and
after the last the URL itself. The port builds the list as a vector and
searches it in a function of its own.
-/

namespace Equiv
open Achates

/-! ## A static list of strings -/

/-- An array of `char *` in a static block of `m0` whose entries point to
the strings of `l` and whose last is NULL, in every memory that extends
`m0`. -/
theorem StrList.of_block {m0 m : Mem} {b : Nat} {d al ro kd par dt}
    {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) (hsz : d.size = 8 * (l.length + 1))
    (he : ∀ i, i < l.length → ∃ q v, l[i]? = some v ∧
      CVal.decode (α := Ptr) (d.extract (8 * i) (8 * i + 8)) = .ok q ∧
      Region m q (v.val ++ [⟨0⟩]))
    (hn : CVal.decode (α := Ptr) (d.extract (8 * l.length) (8 * l.length + 8)) = .ok .null) :
    StrList m (.obj b 0) l := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩ := by
    rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  have hf : ∀ i q, i ≤ l.length →
      CVal.decode (α := Ptr) (d.extract (8 * i) (8 * i + 8)) = .ok q →
      FieldIs m (.obj b 0) ((8 * i : Nat) : Int) Ptr q := by
    intro i q hi hq
    rw [strList_fieldIs_iff]
    constructor
    · unfold AddOk
      rw [hm]
      refine ⟨rfl, ?_, ?_⟩
      · push_cast
        omega
      · push_cast
        show _ ≤ (d.size : Int)
        omega
    · rw [run_load_if, if_pos (by
        unfold AccessOk
        rw [hm]
        refine ⟨rfl, by omega, ?_, by simp, .inr ⟨?_, hal⟩⟩
        · show _ + ((8 : Nat) : Int) ≤ (d.size : Int)
          omega
        · show _ % 8 = 0
          omega)]
      have hbo : bytesAt m b (0 + ((8 * i : Nat) : Int)) (CVal.size Ptr) =
          d.extract (8 * i) (8 * i + 8) := by
        have h0 : (0 + ((8 * i : Nat) : Int)).toNat = 8 * i := by omega
        simp only [bytesAt, blockOf, hm, h0]
        rfl
      rw [hbo, hq]
  refine ⟨fun i hi => ?_, hf _ _ (Nat.le_refl _) hn⟩
  obtain ⟨q, v, hv, hq, hr⟩ := he i hi
  rw [List.getElem?_eq_getElem hi] at hv
  cases hv
  exact ⟨q, hf i q (Nat.le_of_lt hi) hq, hr⟩

open Lean Elab Tactic Meta in
/-- The entries of a static list of strings: for each place, the kernel
computes the pointer `Statics.init` wrote there and the bytes it points
to. -/
elab "strlist_entries " h0:ident hx:ident : tactic => withMainContext do
  evalTactic (← `(tactic| intro i hi))
  let ty ← instantiateMVars (← getMainTarget)
  let some enc := ty.find? (·.isAppOfArity ``Equiv.encList 3)
    | throwError "strlist_entries: no list of pointers written to the object"
  let some (_, ps) := (enc.getArg! 2).listLit?
    | throwError "strlist_entries: the pointers are not a list literal"
  for j in [0:ps.length - 1] do
    let some p := ps[j]? | continue
    let ps' ← Term.exprToSyntax p
    let js := Syntax.mkNumLit (toString j)
    evalTactic (← `(tactic| (
      by_cases hj : i = $js
      · subst hj
        refine ⟨$ps', _, rfl, by decide +kernel, ?_⟩
        region_of_init $h0 $hx)))
  evalTactic (← `(tactic| (exfalso; simp only [List.length_append, List.length_cons, List.length_nil] at hi; omega)))

/-- Proves `StrList m p l` for a static array of strings `p` and a list
`l` of literals, from `h : StaticsReady init m`. -/
macro "static_strlist " h:ident : tactic => `(tactic| (
  obtain ⟨m0, h0, hx⟩ := $h
  show Equiv.StrList _ (Achates.Ptr.obj _ 0) _
  refine Equiv.StrList.of_block (Equiv.Eff.init (by eff_run) h0) hx (by decide +kernel)
    (by decide +kernel) ?_ (by decide +kernel)
  strlist_entries h0 hx))

/-- A list the port builds by pushing its strings one by one: a push, and
what it gives. -/
theorem list_push {α β : Type} {v : Aeneas.Std.alloc.vec.Vec α} {x : α} {l : List α}
    {k : Aeneas.Std.alloc.vec.Vec α → Aeneas.Std.Result β} {Q : β → Prop} (hv : v.val = l)
    (hl : l.length + 1 ≤ 4294967295)
    (h : ∀ w : Aeneas.Std.alloc.vec.Vec α, w.val = l ++ [x] → ∃ y, k w = .ok y ∧ Q y) :
    ∃ y, (Aeneas.Std.alloc.vec.Vec.push v x >>= k) = .ok y ∧ Q y := by
  subst hv
  obtain ⟨w, hw, hwv⟩ := fill_push v x hl
  obtain ⟨y, hy, hq⟩ := h w hwv
  exact ⟨y, by simp only [hw, result_bind_ok, hy], hq⟩

theorem list_push_end {α : Type} {v : Aeneas.Std.alloc.vec.Vec α} {x : α} {l : List α}
    {Q : Aeneas.Std.alloc.vec.Vec α → Prop} (hv : v.val = l) (hl : l.length + 1 ≤ 4294967295)
    (h : ∀ w : Aeneas.Std.alloc.vec.Vec α, w.val = l ++ [x] → Q w) :
    ∃ y, Aeneas.Std.alloc.vec.Vec.push v x = .ok y ∧ Q y := by
  subst hv
  obtain ⟨w, hw, hwv⟩ := fill_push v x hl
  exact ⟨w, hw, h w hwv⟩


theorem result_bind_bind {α β γ : Type} (x : Aeneas.Std.Result α) (f : α → Aeneas.Std.Result β)
    (g : β → Aeneas.Std.Result γ) : x >>= f >>= g = x >>= fun a => f a >>= g :=
  Aeneas.Std.bind_assoc x f g

theorem result_bind_eq {α β : Type} (x : Aeneas.Std.Result α) (f : α → Aeneas.Std.Result β) :
    Aeneas.Std.bind x f = x >>= f := rfl

/-- The port with its first call at its head: a call, an `if` and a value
that are the start of a `let` are taken out of it. -/
macro "sim_flat" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| conv =>
      arg 4
      simp -failIfUnchanged only [Aeneas.Std.lift, Equiv.result_bind_eq, Equiv.result_bind_ok,
        Aeneas.Std.uncurry_apply_pair, Equiv.result_ite_bind, Equiv.result_bind_bind,
        Bool.false_eq_true, if_false, if_true, $xs,*])

/-- A loop whose port is a call that the port goes on after: each end of
the C side's loop is met by the port's whole rest. -/
theorem Sim.loop_bind {σ γ δ α β : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {rg : σ → Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ}
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (Q : β → Mem → Aeneas.Std.Result γ → Prop)
    {body : Nat → Unit → β → M (ForInStep β)} {k : Nat → β → M α} {b : β} {s : σ}
    (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round Q (fun s => rg s >>= rk) Inv μ (μ s)) (fun f => body f () b) m
        (rg s >>= rk))
    (hk : ∀ b m', Q b m' (rg s >>= rk) →
      Sim P (fun f => k f b) m' (rg s >>= rk)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (rg s >>= rk) :=
  Sim.loop_end (rf := fun s => rg s >>= rk) Inv μ Q hI hbody hk

/-- `list + n`, for an `n` up to the NULL's place. -/
theorem StrList.add_at {m M : Mem} {b : Nat} {o : Int}
    {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : StrList m (.obj b o) l)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {q : I32} {n : Nat}
    (hq : SInt.toInt q = (n : Int)) (hn : n ≤ l.length) :
    (Ptr.add (.obj b o) 8 (SInt.toInt q)).run M = .ok (.obj b (o + (n : Int) * 8), M) := by
  rw [hq]
  exact h.add hf n (by omega) (by omega)

theorem StrList.load_at {m M : Mem} {b : Nat} {o : Int}
    {l : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} (h : StrList m (.obj b o) l)
    (hf : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) {n : Nat} (hn : n ≤ l.length) :
    (Mem.load Ptr (.obj b (o + (n : Int) * 8))).run M = .ok (strAt m (.obj b o) n, M) :=
  h.load hf n (by omega) (by omega)

/-- C's test for the list's NULL, and the port's for the vector's end. -/
theorem StrList.end_test {m : Mem} {p : Ptr}
    {V : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : StrList m p V.val) {n : Aeneas.Std.Usize} (hn : n.val ≤ V.val.length) :
    (!(strAt m p n.val != Ptr.null)) = true ↔ ¬ n < Aeneas.Std.alloc.vec.Vec.len V := by
  rw [h.bne_null _ hn]
  have h1 : (n < Aeneas.Std.alloc.vec.Vec.len V) ↔ n.val < V.val.length := by
    have h2 : (Aeneas.Std.alloc.vec.Vec.len V).val = V.val.length := by simp
    rw [← h2]
    exact Iff.rfl
  rw [h1]
  simp

theorem list_index {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) (i : Aeneas.Std.Usize)
    (h : i.val < v.val.length) :
    Aeneas.Std.alloc.vec.Vec.index (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice α) v i =
      .ok v.val[i.val] := by
  rw [Aeneas.Std.alloc.vec.Vec.index_slice_index]
  obtain ⟨z, hz, hzv⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.index_usize_spec v i h)
  rw [hz, hzv]

open Aeneas.Std in
theorem usize_next {α : Type} (v : alloc.vec.Vec α) {n : Usize} (h : n.val < v.val.length) :
    ∃ n1 : Usize, (n + 1#usize : Result Usize) = .ok n1 ∧ n1.val = n.val + 1 := by
  have h2 : (alloc.vec.Vec.len v).val = v.val.length := by simp
  have h3 : (alloc.vec.Vec.len v).val < 2 ^ UScalarTy.Usize.numBits := (alloc.vec.Vec.len v).hBounds
  exact ⟨_, Loop.usize_succ n (by omega), UScalar.ofNatCore_val_eq _⟩

theorem i32_next {q : I32} {n : Nat} (hq : SInt.toInt q = (n : Int)) (h : n + 1 < 2 ^ 31) :
    ∃ q1, SInt.add q 1 = .ok q1 ∧ SInt.toInt q1 = ((n + 1 : Nat) : Int) := by
  have h1 : (BitVec.ofInt 32 ((n : Int) + 1)).toInt = (n : Int) + 1 :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  refine ⟨⟨BitVec.ofInt 32 ((n : Int) + 1)⟩, sadd_of_toInt ?_, ?_⟩
  · show (BitVec.ofInt 32 ((n : Int) + 1)).toInt = _
    rw [h1, hq]
    rfl
  · show (BitVec.ofInt 32 ((n : Int) + 1)).toInt = _
    rw [h1]
    exact (Int.natCast_succ n).symm

theorem zero_ne_test {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : s.length ≠ 0) :
    (UInt.ofNat 64 0 != UInt.ofNat 64 s.length) = true := by
  rw [bne_iff_ne]
  intro he
  exact h ((zero_eq_test s).1 (beq_iff_eq.mpr he))

theorem len_ne_empty {s w : Aeneas.Std.Slice Aeneas.Std.U8} (h : s.val = []) (hw : w.length ≠ 0) :
    (Aeneas.Std.Slice.len s != Aeneas.Std.Slice.len w) = true := by
  rw [bne_iff_ne]
  intro he
  have h1 : (Aeneas.Std.Slice.len s).val = (Aeneas.Std.Slice.len w).val := by rw [he]
  rw [Loop.slice_len_val, Loop.slice_len_val, h] at h1
  exact hw h1.symm

/-! ## The script's states -/

/-- The search so far: `n` strings differ from the scheme `proto`, which
the local holds. The C side has returned nothing. -/
structure Listed (par : Option Nat) (m : Mem) (t : Agg) (proto : Aeneas.Std.Slice Aeneas.Std.U8)
    (N : Nat) (p : Option Ptr × I32) (M : Mem) (n : Aeneas.Std.Usize) : Prop where
  none : p.1 = .none
  count : SInt.toInt p.2 = (n.val : Int)
  le : n.val ≤ N
  view : IsBstrOrNull M t proto
  st : St (World (Kin par) m 1) m.blocks.size [aggS t] M

/-- After the search: the port returns `y`; the C side has returned what
its callee gave at the string found, or goes on to return the URL `s`. -/
def Listed.Done (par : Option Nat) (m : Mem) (t : Agg) (c : Aeneas.Std.Slice Aeneas.Std.U8)
    (p : Option Ptr × I32) (M : Mem)
    (r : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  St (World (Kin par) m 1) m.blocks.size [aggS t] M ∧ ∃ y, r = .ok y ∧
    ((p.1 = .none ∧ y.slice = c) ∨
      ∃ q, p.1 = some q ∧ IsCStr M q y.slice ∧ ∃ b o, q = .obj b o ∧ m.blocks.size + 1 ≤ b)

/-- The end of the function's body where it returns a string that a callee
made. -/
theorem St.left_new {par : Option Nat} {m M : Mem} {n : Nat} {fr : List Slot} {ps : List Ptr}
    {ctx q : Ptr} {r : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {R : Ptr → Mem → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Prop}
    (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y) (hc : parentOf ctx = par)
    (hq : ∃ b o, q = .obj b o ∧ m.blocks.size + n ≤ b) (hB : IsCStr M q y.slice)
    (h : ∀ M', Grown m M' ctx → IsCStr M' q y.slice → R q M' y) :
    Left ps R q M r := by
  subst hps
  obtain ⟨b, o, rfl, hb⟩ := hq
  obtain ⟨M', hrun, hG, hK⟩ := hS.pop_grown hc
  exact ⟨y, hr, M', hrun, h M' hG (hK _ _ _ hb hB)⟩

/-- The end of the function's body where it returns its argument. -/
theorem St.left_own {par : Option Nat} {m M : Mem} {n : Nat} {fr : List Slot} {ps : List Ptr}
    {ctx q : Ptr} {r : Aeneas.Std.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {R : Ptr → Mem → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Prop}
    (hS : St (World (Kin par) m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y) (hc : parentOf ctx = par)
    (hB : IsCStr m q y.slice) (h : ∀ M', Grown m M' ctx → IsCStr M' q y.slice → R q M' y) :
    Left ps R q M r := by
  subst hps
  obtain ⟨M', hrun, hG, -⟩ := hS.pop_grown hc
  exact ⟨y, hr, M', hrun, h M' hG (region_frame hB fun i hi => by
    rw [hG.2.1 i hi, Array.getElem?_eq_getElem hi])⟩

open Lean in
set_option hygiene false in
/-- A URL written another way where its scheme equals one of a static
list's strings. `h` is the URL's hypothesis, `s` the port's slice, `hl`
that it is short enough to copy, `hp` that of the talloc parent `ctx`, and
`hst` that of the static objects. `whole`, `split`, `same` and `rewrite`
are the callees' theorems: the view of a whole string, the URL taken
apart, the comparison and what is returned at the first string equal to
the scheme. `list` is the C side's list. The rest are functions of the
port: `r` the function itself, `r0` and `cmp` its view and comparison,
`inner` that of two slices, `rlist` its list, and `test` the search in it,
whose loop is `rloop`. -/
macro "sim_listed " h:ident url:ident s:ident &" short " hl:ident &" parent " ctx:ident hp:ident
    &" statics " hst:ident &" whole " whole:ident r0:ident &" split " split:ident
    &" same " same:ident cmp:ident &" inner " inner:ident &" rewrite " rewrite:ident
    &" list " list:ident rlist:ident &" test " test:ident &" loop " rloop:ident
    &" port " r:ident : tactic => do
  let loopEq := mkIdent (rloop.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    have hS := Equiv.Begin.nil m
    refine Equiv.Sim.step_ex (hS.blank (j := 0) rfl (by decide)) (fun M hS => ?_)
    replace hS : Equiv.St (Equiv.World (Equiv.Kin (Equiv.parentOf $ctx)) m 1) m.blocks.size [Equiv.slotS 16 8 Equiv.Blank] M :=
      (hS.st (n := 1) rfl).kin rfl _
    refine Equiv.Sim.body ?_
    sim_norm
    obtain ⟨c, hc, hcv⟩ := Equiv.bstr0_ok $s
    have hcl : c.length ≤ ($s).length := by
      rw [Aeneas.Std.Slice.length, hcv]
      exact Equiv.Loop.cnt_length_le _
    have h_c := ($h).content hc
    have hc' : $r0 $s = .ok c := by
      rw [show @$r0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
      exact hc
    obtain ⟨e, he, hev⟩ := Equiv.index_from_end c
    obtain ⟨V, hV, h_list, h_first, h_count⟩ : ∃ V, $rlist = .ok V ∧ Equiv.StrList m $list V.val ∧ (∀ v ∈ V.val, Equiv.Loop.cnt v.deref.val ≠ []) ∧ V.val.length < 2 ^ 31 := by
      unfold $rlist
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Equiv.to_vec_u8]
      refine Equiv.list_push (l := []) rfl (by simp) fun _ _ => ?_
      repeat refine Equiv.list_push (by assumption) (by simp) fun _ _ => ?_
      refine Equiv.list_push_end (by assumption) (by simp) fun V hV => ?_
      rw [hV]
      refine ⟨?_, by decide +kernel, by decide +kernel⟩
      clear * - $hst:ident
      static_strlist $hst
    sim_port [$r:ident, $test:ident, hc', he, hV]
    have h1 := $whole M $url $s (hS.cstr $h)
    rw [hc'] at h1
    refine Equiv.Sim.call_ok h1 (by sim_fuel_mono) rfl ?_
    clear h1
    rintro t1 M1 ⟨hU, hB⟩
    replace hS := hS.call hU
    sim_norm
    refine Equiv.Sim.call ($split _ (hS.statics $hst) _ _ hB _ (Nat.lt_of_le_of_lt hcl (Nat.lt_trans $hl (by decide)))) (by sim_fuel_mono) ?_
    rintro t M2 ⟨proto, rest⟩ - ⟨hU, hr⟩
    replace hS := hS.call hU
    have hts : t.bytes.size = 16 := hr.elim (·.1) (·.1)
    refine Equiv.Sim.step_ex (hS.fill rfl hts) (fun M3 h => ?_)
    obtain ⟨hS, hF⟩ := h
    replace hr : Equiv.IsBstrOrNull M3 t proto := hr.imp (·.of_region hF) id
    replace hS : Equiv.St (Equiv.World (Equiv.Kin (Equiv.parentOf $ctx)) m 1) m.blocks.size [Equiv.aggS t] M3 := hS
    sim_norm
    generalize $list = L at h_list ⊢
    obtain ⟨lb, lo, rfl⟩ := h_list.obj
    refine Equiv.Sim.loop_bind
      (rg := fun n => $rloop proto V false n) (s := 0#usize)
      (Equiv.Listed (Equiv.parentOf $ctx) m t proto V.val.length)
      (fun n => V.val.length - n.val)
      (Equiv.Listed.Done (Equiv.parentOf $ctx) m t c)
      ⟨rfl, rfl, Nat.zero_le _, hr, hS⟩ ?_ ?_
    · rintro ⟨r, q⟩ M n ⟨rfl, hq', hn, hr, hS⟩
      simp only [] at hq'
      rw [$loopEq:ident proto V false n]
      sim_norm
      refine Equiv.Sim.step (h_list.add_at hS.old hq' hn) ?_
      sim_norm
      refine Equiv.Sim.step (h_list.load_at hS.old hn) ?_
      sim_norm
      sim_flat []
      sim_if h_list.end_test hn
      · simp only [Aeneas.Std.bind, Equiv.to_vec_u8, Bool.false_eq_true, if_false]
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨hS, _, rfl, .inl ⟨rfl, rfl⟩⟩)
      have hlt : n.val < V.val.length := by simpa using hq
      have h_item := h_list.cstr hS.old n.val n.val rfl hlt
      sim_flat [Equiv.list_index V n hlt]
      sim_step
      sim_step
      sim_step
      sim_norm
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.step (h_list.add_at hS.old hq' hn) ?_
      sim_norm
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.step (h_list.load_at hS.old hn) ?_
      sim_norm
      refine Equiv.Sim.assoc ?_
      refine Equiv.Sim.call (R := fun r m' y => Equiv.Unchanged M m' ∧ y = r) (?_ : Equiv.Equal _ _ _ _) (by sim_fuel_mono) ?_
      · rcases hr with hr | hr
        · exact $same _ M t proto hr _ _ h_item
        have hne : Equiv.Loop.cnt V.val[n.val].deref.val ≠ [] := h_first _ (List.getElem_mem hlt)
        obtain ⟨w, hw, hwv⟩ := Equiv.bstr0_ok V.val[n.val].deref
        replace hw : $r0 V.val[n.val].deref = .ok w := by
          rw [show @$r0 = @rmpv_misc.bstr.bstr0 by with_unfolding_all rfl]
          exact hw
        replace hwv : w.length ≠ 0 := by
          rw [Aeneas.Std.Slice.length, hwv]
          exact fun h => hne (List.length_eq_zero_iff.mp h)
        clear hS
        refine Equiv.Sim.equal ?_
        sim_unfold
        obtain ⟨hsz, hp, hl, hs⟩ := hr
        sim_begin
        sim_steps
        sim_port [$cmp:ident, hw]
        have h1 := $whole _ _ _ (hS.cstr h_item)
        rw [hw] at h1
        refine Equiv.Sim.call_ok h1 (by sim_fuel_mono) rfl ?_
        rintro a M1 ⟨hU, hb⟩
        replace hS := hS.call hU
        refine Equiv.Sim.tail ?_
        sim_norm
        refine Equiv.Sim.call_end (R := fun r m' y => Equiv.Unchanged M1 m' ∧ y = r) (?_ : Equiv.Equal _ _ _ _) (by sim_fuel_mono) rfl ?_
        · clear hS
          obtain ⟨hbz, q, hbp, hbl, hbr⟩ := hb
          refine Equiv.Sim.equal ?_
          sim_unfold
          sim_begin
          sim_steps
          · refine hS.left rfl (?_ : _ = Aeneas.Std.Result.ok false) fun _ hU => ⟨hU, rfl⟩
            unfold $inner
            simp only [Equiv.len_ne_empty hs hwv, if_true]
          · exact absurd (Equiv.zero_ne_test hwv) (by assumption)
        · rintro a M1 y - ⟨hU, rfl⟩
          sim_norm
          exact Equiv.Sim.leaf ((hS.call hU).left rfl rfl fun M' hU => ⟨hU, rfl⟩)
      rintro t8 M1 b - ⟨hU, rfl⟩
      replace hS := hS.call hU
      replace hr : Equiv.IsBstrOrNull M1 t proto := hr.imp (·.still hU) id
      obtain ⟨n1, hn1, hn1v⟩ := Equiv.usize_next V hlt
      sim_if Iff.rfl
      · sim_flat [hn1, $loopEq:ident proto V true n1]
        refine Equiv.Sim.assoc ?_
        refine Equiv.Sim.call_end ($rewrite _ (hS.statics $hst) _ (hS.tallocParent $hp) _ _ (hS.cstr h_c) _ (some _) (hS.cstr (by assumption)) (Nat.lt_of_le_of_lt hcl $hl)) (by sim_fuel_mono) rfl ?_
        rintro p M5 y - ⟨hG, hp, b, o, rfl, hb⟩
        have hsize := hS.world.size
        replace hS := hS.grown rfl rfl hG
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.done ⟨hS, y, rfl, .inr ⟨_, rfl, hp, _, _, rfl, by omega⟩⟩)
      · sim_flat [hn1]
        refine Equiv.Sim.val ?_
        sim_norm
        obtain ⟨q1, hq1, hq1v⟩ := Equiv.i32_next hq' (by omega)
        refine Equiv.Sim.lift_ok hq1 ?_
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.yield n1 rfl ⟨rfl, by rw [hq1v, hn1v], by omega, hr, hS⟩ (by omega))
    · rintro ⟨r, q⟩ M ⟨hS, y, hy, h⟩
      rw [hy]
      rcases h with ⟨h1, h2⟩ | ⟨p, h1, h2, h3⟩
      · simp only [] at h1
        subst h1
        sim_norm
        refine Equiv.Sim.leaf (hS.left_own rfl rfl rfl (by rw [h2]; exact h_c) fun _ hG hB => ⟨hG, hB⟩)
      · simp only [] at h1
        subst h1
        sim_norm
        exact Equiv.Sim.leaf (hS.left_new rfl rfl rfl h3 h2 fun _ hG hB => ⟨hG, hB⟩)))

end Equiv
