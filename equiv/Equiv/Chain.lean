import Equiv.Locals
import Equiv.Dispatch
import Equiv.StructFrame
import Equiv.Ring

/-! # A struct that wraps another of its kind

The struct tier's steps for a C function whose backend wraps another
stream: `stream_aes_ctr.c`'s and `stream_slice.c`'s `get_size` call
`stream_get_size` on the inner stream their `struct priv` points to, and
`stream_get_size` calls them back through the outer stream's `get_size`
member. The generator states such a cycle once for the dispatcher, as a
chain of streams each wrapping the next (`Chain_<fn>`, in the relations),
and proves it by induction over the chain, a step for each kind of link
(see `docs/equiv-report.md`, "A stream that wraps another"). The steps
here are what each link's proof needs on top of the struct tier's:

* the inner call writes the inner stream's bytes and what it wraps
  (`UnchangedIn m m1 rs`), so every relation of the outer stream that an
  apartness keeps apart from those regions holds after the call:
  `chain_carry` carries it, member by member (`fieldIs_past` and the
  others below), and `keep_apart` keeps the apartness whole until then;
* the call may sit in a block (an early `return`, as in `stream_slice.c`'s
  `get_size`): `callee_assoc` brings it to the front for `callee_call`;
* the frame at the end names more regions than the call wrote
  (`chain_frame`, `unchangedIn_mono`).

Only the proofs of such chains import this module: its steps are tried
first by the struct tier wherever it is imported. -/

namespace Equiv
open Achates

/-! ## Facts across a call that writes only given regions -/

theorem extract_same {a a' : Array MByte} (hs : a'.size = a.size) {lo hi : Nat}
    (h : ∀ j, lo ≤ j → j < hi → a'[j]? = a[j]?) : a'.extract lo hi = a.extract lo hi := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract, hs]
  split
  · exact h _ (by omega) (by omega)
  · rfl

theorem unchangedIn_some {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size ∧
      ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj b j) 1 r.1 r.2) → blk'.data[j]? = blk.data[j]? := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hmb : m.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hb; exact Option.some.inj hb
  obtain ⟨blk', h1, h2, h3, h4⟩ := hu.2.1 b hlt
  rw [hmb] at h2 h3 h4
  exact ⟨blk', h1, h2, h3, h4⟩

theorem block_with_data {blk blk' : Block} {d : Array MByte} (he : { blk' with data := d } = blk) :
    blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align := by
  subst he; exact ⟨rfl, rfl, rfl⟩

theorem apartAt_byte {b : Nat} {off : Int} {n : Nat} {q : Ptr} {k : Nat}
    (h : ApartAt (.obj b off) n q k) {j : Nat} (h0 : 0 ≤ off) (h1 : off.toNat ≤ j)
    (h2 : j < off.toNat + n) : ApartAt (.obj b j) 1 q k := by
  have he : (off.toNat : Int) = off := Int.toNat_of_nonneg h0
  cases q <;> simp only [ApartAt] at h ⊢
  omega

theorem apartAt_sub {b : Nat} {off o : Int} {n k : Nat} {q : Ptr} {kq : Nat}
    (h : ApartAt (.obj b off) n q kq) (h0 : 0 ≤ o) (hn : o + k ≤ n) :
    ApartAt (.obj b (off + o)) k q kq := by
  cases q <;> simp only [ApartAt] at h ⊢
  omega

theorem accessOk_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b : Nat}
    {off : Int} {n al : Nat} {w : Bool} (h : AccessOk m b off n al w) :
    AccessOk m' b off n al w := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', he, hs, -⟩ := unchangedIn_some hu hb
    obtain ⟨hl, hr, ha⟩ := block_with_data he
    simp only [hb', hl, hr, ha, hs]; exact h
  · exact h.elim

theorem addOk_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b : Nat}
    {off : Int} {es : Nat} {i : Int} (h : AddOk m b off es i) : AddOk m' b off es i := by
  unfold AddOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', he, hs, -⟩ := unchangedIn_some hu hb
    obtain ⟨hl, -, -⟩ := block_with_data he
    simp only [hb', hl, hs]; exact h
  · exact h.elim

theorem add_past {m m' m0 : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p q : Ptr}
    {es : Nat} {i : Int} (h : (Ptr.add p es i).run m = .ok (q, m0)) :
    (Ptr.add p es i).run m' = .ok (q, m') := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  exact s_add (addOk_past hu hok)

theorem loadBytes_past {m m' m0 : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} {off : Int} {n al : Nat} (ha : ∀ r ∈ rs, ApartAt (.obj b off) n r.1 r.2)
    {bs : Array MByte} (h : (Mem.loadBytes (.obj b off) n al).run m = .ok (bs, m0)) :
    (Mem.loadBytes (.obj b off) n al).run m' = .ok (bs, m') := by
  rw [run_loadBytes_if] at h
  split at h
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [run_loadBytes_if, accessOk_past hu hok, ↓reduceIte]
    unfold bytesAt
    unfold AccessOk at hok
    split at hok
    · rename_i blk hb
      obtain ⟨-, h0, -⟩ := hok
      obtain ⟨blk', hb', -, hs, hd⟩ := unchangedIn_some hu hb
      rw [blockOf_eq hb, blockOf_eq hb', extract_same hs fun j h1 h2 =>
        hd j fun r hr => apartAt_byte (ha r hr) h0 h1 h2]
    · exact hok.elim
  · cases h

theorem load_past {α : Type} [CVal α] {m m' m0 : Mem} {rs : List (Ptr × Nat)}
    (hu : UnchangedIn m m' rs) {b : Nat} {off : Int} {x : α}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) (CVal.size α) r.1 r.2)
    (h : (Mem.load α (.obj b off)).run m = .ok (x, m0)) :
    (Mem.load α (.obj b off)).run m' = .ok (x, m') := by
  unfold Mem.load at h ⊢
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    have hc := loadBytes_past hu ha (show (Mem.loadBytes _ _ _).run m = _ from hb)
    simp only [StateT.run] at hc
    rw [hb] at h
    rw [hc]
    simp only [Except.bind, MonadLift.monadLift, liftM, monadLift] at h ⊢
    revert h
    cases CVal.decode (α := α) bs <;>
      simp (config := { contextual := true }) [StateT.lift, bind, Except.bind, pure, Except.pure]

theorem loadBits_past {m m' m0 : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b : Nat}
    {off : Int} {shift width n : Nat}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) (Mem.bitBytes shift width) r.1 r.2)
    (h : (Mem.loadBits (.obj b off) shift width).run m = .ok (n, m0)) :
    (Mem.loadBits (.obj b off) shift width).run m' = .ok (n, m') := by
  have hrest : ∀ bs : Array MByte, Equiv.Host.Frozen (do
      let n ← bs.foldrM (init := 0) fun b acc => do pure (acc * 256 + (← Mem.bitByte b))
      pure ((n >>> shift) % 2 ^ width) : M Nat) := by
    intro bs
    refine Equiv.Host.frozen_bind ?_ (fun _ => Equiv.Host.frozen_pure _)
    rw [← Array.foldrM_toList]
    exact Equiv.Host.frozen_foldrM (fun x y => Equiv.Host.frozen_bind
      (Equiv.Host.frozen_bitByte x) (fun _ => Equiv.Host.frozen_pure _)) 0 _
  unfold Mem.loadBits at h ⊢
  rw [StateT.run_bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (Mem.bitBytes shift width) 1).run m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    rw [hb] at h
    rw [loadBytes_past hu ha hb]
    exact (hrest bs m1 n m0 h).2 m'

theorem region_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p : Ptr}
    {bs : List Aeneas.Std.U8} (ha : ∀ r ∈ rs, ApartAt p bs.length r.1 r.2) (h : Region m p bs) :
    Region m' p bs := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  obtain ⟨blk', hb', he, hs, hdd⟩ := unchangedIn_some hu hb
  have he' : (off.toNat : Int) = off := Int.toNat_of_nonneg h0
  refine ⟨b, off, blk', rfl, hb', (block_with_data he).1.trans hl, h0, by omega, fun i hi => ?_⟩
  rw [hdd _ (fun r hr => apartAt_byte (ha r hr) h0 (by omega) (by omega))]
  exact hd i hi

/-! ## Members of a struct across such a call -/

theorem fieldIs_past {α : Type} [CVal α] {m m' : Mem} {rs : List (Ptr × Nat)}
    (hu : UnchangedIn m m' rs) {p : Ptr} {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int}
    (h0 : 0 ≤ o) (hn : o + CVal.size α ≤ n) {x : α} (h : FieldIs m p o α x) : FieldIs m' p o α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  refine ⟨_, add_past hu hq, load_past hu (fun r hr => ?_) hl⟩
  simpa only [Nat.cast_one, Int.mul_one] using apartAt_sub (ha r hr) h0 hn

theorem bitsAre_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p : Ptr}
    {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int} {shift width k : Nat} (h0 : 0 ≤ o)
    (hn : o + Mem.bitBytes shift width ≤ n) (h : BitsAre m p o shift width k) :
    BitsAre m' p o shift width k := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  refine ⟨_, add_past hu hq, loadBits_past hu (fun r hr => ?_) hl⟩
  simpa only [Nat.cast_one, Int.mul_one] using apartAt_sub (ha r hr) h0 hn

theorem cStrField_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p : Ptr}
    {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int} (h0 : 0 ≤ o) (hn : o + 8 ≤ n)
    {s : List Aeneas.Std.U8} (hf : ∀ r ∈ rs, FieldApart m p o (s.length + 1) r.1 r.2)
    (h : CStrField m p o s) : CStrField m' p o s := by
  obtain ⟨q, hq, hr⟩ := h
  exact ⟨q, fieldIs_past hu ha h0 hn hq,
    region_past hu (fun r hr' => by simpa using hf r hr' q hq) hr⟩

theorem optCStrField_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {p : Ptr} {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int} (h0 : 0 ≤ o)
    (hn : o + 8 ≤ n) {s : Option (List Aeneas.Std.U8)}
    (hf : ∀ r ∈ rs, FieldApart m p o (optLen s) r.1 r.2) (h : OptCStrField m p o s) :
    OptCStrField m' p o s := by
  cases s with
  | none => exact fieldIs_past hu ha h0 hn h
  | some s => exact cStrField_past hu ha h0 hn hf h

theorem bytesField_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {p : Ptr} {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int} (h0 : 0 ≤ o)
    (hn : o + 8 ≤ n) {s : List Aeneas.Std.U8}
    (hf : ∀ r ∈ rs, FieldApart m p o s.length r.1 r.2) (h : BytesField m p o s) :
    BytesField m' p o s := by
  obtain ⟨b, hq, hr, hsz⟩ := h
  refine ⟨b, fieldIs_past hu ha h0 hn hq, region_past hu (fun r hr' => hf r hr' _ hq) hr, ?_⟩
  obtain ⟨b', o', blk, he, hb, -⟩ := hr
  simp only [Ptr.obj.injEq] at he
  obtain ⟨rfl, -⟩ := he
  obtain ⟨blk', hb', -, hs, -⟩ := unchangedIn_some hu hb
  rw [blockOf_eq hb'] at *
  rw [blockOf_eq hb] at hsz
  rw [hs]; exact hsz

/-- A ring member past the call: its pointer as `fieldIs_past` carries
it, the ring as `ringAt_unchangedIn` does, apart from `rs` as the
member's `FieldApart` says. -/
theorem ringField_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {p : Ptr} {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int} (h0 : 0 ≤ o)
    (hn : o + 8 ≤ n) {s : List Aeneas.Std.U8} {e k : Nat}
    (hf : ∀ r ∈ rs, FieldApart m p o s.length r.1 r.2) (h : RingField m p o s e k) :
    RingField m' p o s e k := by
  obtain ⟨b, hq, hr⟩ := h
  exact ⟨b, fieldIs_past hu ha h0 hn hq, ringAt_unchangedIn hu (fun r hr' => hf r hr' _ hq) hr⟩

/-- A call that may write the regions `rs` may write any regions among
which they are. -/
theorem unchangedIn_mono {m m' : Mem} {rs rs' : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    (hs : ∀ r ∈ rs, r ∈ rs') : UnchangedIn m m' rs' := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨h1, fun i hi => ?_, h3⟩
  obtain ⟨blk', hb, he, hsz, hd⟩ := h2 i hi
  exact ⟨blk', hb, he, hsz, fun j hj => hd j fun r hr => hj r (hs r hr)⟩

end Equiv

namespace Equiv.Chain
open Lean Elab Tactic Meta

/-- The body of `∀ r ∈ rs, P r.1 r.2` once its binders are taken: `P`'s head
and its arguments. -/
def memBody? (ty : Expr) : MetaM (Option (Name × Array Expr)) :=
  forallTelescope ty fun xs b => do
    unless xs.size == 2 do return none
    let some c := b.getAppFn.constName? | return none
    let args := b.getAppArgs
    unless args.size ≥ 2 do return none
    let pre := args.extract 0 (args.size - 2)
    if pre.any (·.containsFVar xs[0]!.fvarId!) then return none
    return some (c, pre)

/-- The lemma that carries a member predicate past the call. -/
def pastLemma? : Name → Option Name
  | ``Equiv.FieldIs => some ``Equiv.fieldIs_past
  | ``Equiv.BitsAre => some ``Equiv.bitsAre_past
  | ``Equiv.CStrField => some ``Equiv.cStrField_past
  | ``Equiv.OptCStrField => some ``Equiv.optCStrField_past
  | ``Equiv.BytesField => some ``Equiv.bytesField_past
  | ``Equiv.RingField => some ``Equiv.ringField_past
  | _ => none

/-- `Rel_<tag> m' p v` from `Rel_<tag> m p v`, through a call whose memory
`m'` keeps all but the regions `rs` (`hu`), which `ha` keeps apart from the
struct and every region a member of it points to: each member's
predicate carried on its own (`fieldIs_past` and the others), each with
the facts it needs named, so that no premise is searched for. -/
syntax "rel_past " ident ident term:max term:max term:max : tactic
elab_rules : tactic
  | `(tactic| rel_past $rel $apart $hu $ha $h) => do
    evalTactic (← `(tactic| (
      have ha' := $ha
      have h' := $h
      simp only [$rel:ident] at h' ⊢
      simp only [$apart:ident, imp_and, forall_and] at ha'
      casesm* _ ∧ _
      and_intros)))
    let huE ← withMainContext do elabTerm hu none
    let some (m0, _, _) := (← instantiateMVars (← inferType huE)).app3? ``Equiv.UnchangedIn
      | throwError "rel_past: no frame"
    for g in ← getGoals do
      g.withContext do
        let t ← instantiateMVars (← g.getType)
        let some c := t.getAppFn.constName? | throwError "rel_past: {t}"
        let some lem := pastLemma? c | throwError "rel_past: no lemma for {c}"
        let args := t.getAppArgs
        let p := args[1]!
        let o := args[2]!
        let old := mkAppN t.getAppFn (args.set! 0 m0)
        let mut fact? : Option Expr := none
        let mut whole? : Option Expr := none
        let mut field? : Option Expr := none
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty ← instantiateMVars d.type
          if ty == old then fact? := some d.toExpr
          let some (hc, pre) ← memBody? ty | continue
          if hc == ``Equiv.ApartAt && pre.size == 2 && pre[0]! == p then whole? := some d.toExpr
          if hc == ``Equiv.FieldApart && pre.size == 4 && pre[1]! == p && pre[2]! == o then
            field? := some d.toExpr
        let some fact := fact? | throwError "rel_past: no fact {old}"
        let some whole := whole? | throwError "rel_past: no apartness of the struct"
        let factS ← Term.exprToSyntax fact
        let wholeS ← Term.exprToSyntax whole
        let lemS := mkIdent lem
        setGoals [g]
        if c == ``Equiv.FieldIs || c == ``Equiv.BitsAre then
          evalTactic (← `(tactic| exact $lemS $hu $wholeS (by decide) (by decide) $factS))
        else
          let some field := field? | throwError "rel_past: no apartness of the member at {o}"
          let fieldS ← Term.exprToSyntax field
          evalTactic (← `(tactic| exact $lemS $hu $wholeS (by decide) (by decide) $fieldS $factS))
    setGoals []

end Equiv.Chain

namespace Equiv
open Achates

/-- A theorem whose C side does not take the fuel, at one run. -/
theorem agree_of_equal_const {α β : Type} {R : α → Mem → β → Prop} {c : M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : Equal R (fun _ => c) m r) : Agree R (c.run m) r := by
  obtain ⟨n, hn⟩ := h
  exact hn n (Nat.le_refl n)

end Equiv

namespace Equiv.Chain
open Lean Elab Tactic Meta

/-- `∀ r ∈ rs, Apart_<tag> m p v r.1 r.2`: the name `Apart_<tag>`, its arguments
before `r.1 r.2`, and `rs`. -/
def apartAll? (ty : Expr) : MetaM (Option (Name × Array Expr × Expr)) :=
  forallTelescope ty fun xs b => do
    unless xs.size == 2 do return none
    let some c := b.getAppFn.constName? | return none
    let .str _ s := c | return none
    unless s.startsWith "Apart_" do return none
    let memTy ← inferType xs[1]!
    let some rs := memTy.getAppArgs[3]? | return none
    if rs.containsFVar xs[0]!.fvarId! then return none
    let args := b.getAppArgs
    unless args.size ≥ 2 do return none
    let pre := args.extract 0 (args.size - 2)
    if pre.any (·.containsFVar xs[0]!.fvarId!) then return none
    return some (c, pre, rs)

/-- The relation `Apart_<tag>` keeps apart: `Rel_<tag>`. -/
def relOf (c : Name) : Option Name :=
  match c with
  | .str pre s => if s.startsWith "Apart_" then some (.str pre ("Rel_" ++ (s.drop 6).toString))
    else none
  | _ => none

/-- Each apartness kept for a chain's call (`∀ r ∈ rs, Apart_<tag> ..`, in
`PLift`), wrapped so that the tier's `simp` leaves it whole. -/
elab "keep_apart" : tactic => withMainContext do
  let mut hs : Array Hypothesis := #[]
  let mut gone : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    let some _ ← apartAll? ty | continue
    let v ← mkAppM ``PLift.up #[d.toExpr]
    hs := hs.push { userName := d.userName.appendAfter "_keep", type := ← inferType v, value := v }
    gone := gone.push d.fvarId
  let (_, g) ← (← getMainGoal).assertHypotheses hs
  replaceMainGoal [← g.tryClearMany gone]

/-- After a call whose theorem says it writes only the regions `rs`
(`UnchangedIn m m1 rs`): each relation of the memory before it that a kept
apartness keeps apart from `rs`, for `m1`, then taken apart as the tier
takes the theorem's own relations. -/
elab "chain_carry" : tactic => withMainContext do
  let mut found : Array (Expr × Expr × Name × Name × Array Expr × FVarId) := #[]
  for hu in ← getLCtx do
    if hu.isImplementationDetail then continue
    let ut ← instantiateMVars hu.type
    unless ut.isAppOfArity ``Equiv.UnchangedIn 3 do continue
    let m0 := ut.getArg! 0
    let m1 := ut.getArg! 1
    let rs := ut.getArg! 2
    for ha in ← getLCtx do
      if ha.isImplementationDetail then continue
      let aty ← instantiateMVars ha.type
      unless aty.isAppOfArity ``PLift 1 do continue
      let some (c, pre, rs') ← apartAll? aty.appArg! | continue
      unless rs' == rs && pre.size ≥ 3 && pre[pre.size - 3]! == m0 do continue
      let some rel := relOf c | continue
      let relTy := mkAppN (mkConst rel) (pre.set! (pre.size - 3) m0)
      for hr in ← getLCtx do
        if hr.isImplementationDetail then continue
        let rt ← instantiateMVars hr.type
        unless rt.isAppOfArity ``PLift 1 do continue
        unless ← withReducible (isDefEq rt.appArg! relTy) do continue
        found := found.push (hu.toExpr, m1, rel, c, #[ha.toExpr, hr.toExpr], ha.fvarId)
        break
  if found.isEmpty then throwError "chain_carry: no relation to carry"
  let g ← getMainGoal
  let mut hs : Array Hypothesis := #[]
  for (hu, m1, rel, c, hk, _) in found do
    let ha ← mkAppM ``PLift.down #[hk[0]!]
    let hr ← mkAppM ``PLift.down #[hk[1]!]
    let hrTy ← inferType hr
    let ty := mkAppN hrTy.getAppFn (hrTy.getAppArgs.set! (hrTy.getAppNumArgs - 3) m1)
    let mv ← mkFreshExprSyntheticOpaqueMVar ty
    let saved ← getGoals
    setGoals [mv.mvarId!]
    let huS ← Term.exprToSyntax hu
    let haS ← Term.exprToSyntax ha
    let hrS ← Term.exprToSyntax hr
    evalTactic (← `(tactic| rel_past $(mkIdent rel) $(mkIdent c) $huS $haS $hrS))
    let rest ← getGoals
    setGoals saved
    unless rest.isEmpty do throwError "chain_carry: {rel} not carried"
    hs := hs.push { userName := `carried_rel, type := ty, value := ← instantiateMVars mv }
  let (_, g) ← g.assertHypotheses hs
  let g ← g.tryClearMany (found.map (·.2.2.2.2.2))
  replaceMainGoal [g]
  evalTactic (← `(tactic| open_rels))

/-- The frame of a step of a chain: the regions the call may write are among
those the statement names. -/
elab "chain_frame" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Equiv.UnchangedIn 3 do throwError "chain_frame: not a frame"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
    unless ty.getArg! 0 == t.getArg! 0 && ty.getArg! 1 == t.getArg! 1 do continue
    let s ← saveState
    try
      let hS ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| exact Equiv.unchangedIn_mono $hS (fun r hr => by simp [hr])))
      return
    catch _ => s.restore
  throwError "chain_frame: no frame gives it"

/-- The C side's call of a callee whose theorem the proof has, in a block (an
early `return` leaves one), brought to the front (`agree_assoc`), where
`callee_call` takes it. -/
elab "callee_assoc" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``Equiv.Agree 5 do throwError "callee_assoc: no Agree"
  let c := t.getArg! 3
  unless c.isAppOfArity ``Bind.bind 6 do throwError "callee_assoc: no bind"
  let inner := c.getArg! 4
  unless inner.isAppOfArity ``Bind.bind 6 do throwError "callee_assoc: no block"
  let x := inner.getArg! 4
  unless x.isAppOfArity ``StateT.run 5 && !x.hasLooseBVars do throwError "callee_assoc: no call"
  let some f := (x.getArg! 3).getAppFn.constName? | throwError "callee_assoc: no call"
  let mut found := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``PLift 1 do continue
    let ok ← forallTelescopeReducing ty.appArg! fun _ b => do
      unless b.isAppOfArity ``Equiv.Equal 6 do return false
      let .lam _ _ cb _ := b.getArg! 3 | return false
      return cb.getAppFn.constName? == some f
    if ok then
      found := true
      break
  unless found do throwError "callee_assoc: no theorem of the call"
  evalTactic (← `(tactic| refine Equiv.agree_assoc _ _ _ _ ?_))

end Equiv.Chain

macro_rules | `(tactic| struct_step) => `(tactic| callee_assoc)
macro_rules | `(tactic| struct_step) => `(tactic| (callee_call; try chain_carry))
macro_rules | `(tactic| struct_close) => `(tactic| chain_frame)
