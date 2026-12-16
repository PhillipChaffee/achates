import Equiv.TaGrow
import Equiv.Tables
/-!
Calls in a row on one talloc buffer (`Equiv/TaBuf.lean`): what a caller
of `bstr_xappend`, in a loop or not, knows between two calls.

A callee's theorem asks for `StaticsReady` of the memory it starts
from, and a call that grows the buffer changes the 16 bytes of the
`struct bstr` and may move talloc's children (`TaGrown`). The static
objects survive it where the `struct bstr` is not one of them
(`NotStatic`, a hypothesis) and where no static object is a talloc
allocation or has a parent: what `Statics.init` makes.

* `Plain`, `Keeps`, `keeps_run`: every block `Statics.init` makes is a
  static object with no parent, found by following the initialiser rule
  by rule, as `eff_run` follows it on one block (`Equiv/Tables.lean`).
* `staticsReady_taGrown`: `StaticsReady` after a growth.
-/
open Achates
namespace Equiv

/-! ## What `Statics.init` makes -/

/-- Every block is a static object with no parent. -/
def Plain (bs : Array Block) : Prop :=
  ∀ i (h : i < bs.size), bs[i].kind = .static ∧ bs[i].parent = none

/-- If `f` succeeds from a memory whose blocks are `Plain`, they are
afterwards. -/
structure Keeps {α : Type} (f : M α) : Prop where
  out : ∀ m a m', f.run m = .ok (a, m') → Plain m.blocks → Plain m'.blocks

theorem plain_push {bs : Array Block} (h : Plain bs) {x : Block} (hk : x.kind = .static)
    (hp : x.parent = none) : Plain (bs.push x) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases he : i = bs.size
  · subst he; simp only [Array.getElem_push_eq]; exact ⟨hk, hp⟩
  · rw [Array.getElem_push_lt (by omega)]; exact h i (by omega)

theorem plain_modify {bs : Array Block} (h : Plain bs) (j : Nat) (f : Block → Block)
    (hf : ∀ x, (f x).kind = x.kind ∧ (f x).parent = x.parent) : Plain (bs.modify j f) := by
  intro i hi
  rw [Array.size_modify] at hi
  have hg : (bs.modify j f)[i]? = (bs.modify j f)[i] := Array.getElem?_eq_getElem (by simpa using hi)
  rw [Array.getElem?_modify] at hg
  split_ifs at hg with he
  · rw [Array.getElem?_eq_getElem hi] at hg
    simp only [Option.map_some, Option.some.injEq] at hg
    rw [← hg, (hf _).1, (hf _).2]
    exact h i hi
  · rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hg
    rw [← hg]
    exact h i hi

theorem Keeps.bind {α β : Type} {f : M α} {k : α → M β} (hf : Keeps f) (hk : ∀ a, Keeps (k a)) :
    Keeps (f >>= k) := by
  refine ⟨fun m r m' h hp => ?_⟩
  simp only [StateT.run_bind] at h
  cases hfm : f.run m with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, m1⟩ := p
    rw [hfm] at h
    exact (hk a).out m1 r m' h (hf.out m a m1 hfm hp)

theorem Keeps.pure {α : Type} (a : α) : Keeps (Pure.pure a : M α) :=
  ⟨fun _ _ _ h hp => by cases h; exact hp⟩

theorem Keeps.allocStatic (e size align : Nat) : Keeps (Mem.allocStatic e size align) :=
  ⟨fun _ _ _ h hp => by
    rw [(allocStatic_ok h).2]
    exact plain_push hp rfl rfl⟩

theorem Keeps.setReadonly (e : Nat) : Keeps (Mem.setReadonly e) :=
  ⟨fun _ _ _ h hp => by
    rw [setReadonly_ok h]
    exact plain_modify hp e _ fun _ => ⟨rfl, rfl⟩⟩

theorem Keeps.storeBytes (p : Ptr) (bs : Array MByte) (al : Nat) : Keeps (Mem.storeBytes p bs al) := by
  refine ⟨fun m u m' h hp => ?_⟩
  cases p with
  | obj b off =>
    rw [storeBytes_ok h]
    exact plain_modify hp b _ fun _ => ⟨rfl, rfl⟩
  | _ =>
    unfold Mem.storeBytes at h
    simp only [StateT.run_bind] at h
    cases ha : (Mem.access _ bs.size al true).run m with
    | error e => rw [ha] at h; cases h
    | ok x =>
      obtain ⟨_, b, off, hpb, _⟩ := access_ok ha
      cases hpb

theorem Keeps.storeList {α : Type} [CVal α] (p : Ptr) (vs : List α) : Keeps (Mem.storeList p vs) :=
  ⟨fun m u m' h hp => (Keeps.storeBytes p _ _).out m u m' (storeList_ok h) hp⟩

theorem Keeps.store {α : Type} [CVal α] (p : Ptr) (v : α) : Keeps (Mem.store p v) :=
  ⟨fun m u m' h hp => (Keeps.storeBytes p _ _).out m u m' (store_ok h) hp⟩

theorem Keeps.storeRaw (p : Ptr) (bytes : List Nat) : Keeps (Mem.storeRaw p bytes) :=
  Keeps.storeBytes p _ _

theorem Keeps.zero (p : Ptr) (n : Nat) : Keeps (Mem.zero p n) :=
  Keeps.storeBytes p _ _

theorem Keeps.allocString (e : Nat) (bytes : List Nat) (size : Nat) :
    Keeps (Mem.allocString e bytes size) :=
  Keeps.bind (Keeps.allocStatic e size 1) fun _ =>
    Keeps.bind (Keeps.storeBytes _ _ _) fun _ => Keeps.setReadonly e

theorem Keeps.allocOpaque (e size align : Nat) : Keeps (Mem.allocOpaque e size align) :=
  Keeps.bind (Keeps.allocStatic e size align) fun _ => Keeps.storeBytes _ _ _

theorem Keeps.add (e : Nat) (off : Int) (es : Nat) (i : Int) : Keeps (Ptr.add (.obj e off) es i) :=
  ⟨fun _ _ _ h hp => by obtain ⟨rfl, -⟩ := add_ok h; exact hp⟩

theorem Keeps.lift {α : Type} (e : Except Err α) : Keeps (liftM e : M α) := by
  refine ⟨fun m r m' h hp => ?_⟩
  cases e with
  | error _ => cases h
  | ok a => cases h; exact hp

/-- The blocks `init` makes from the empty memory. -/
theorem plain_init {init : M Unit} (hk : Keeps init) {m0 : Mem} (h0 : init.run {} = .ok ((), m0)) :
    Plain m0.blocks :=
  hk.out {} () m0 h0 fun _ h => absurd h (Nat.not_lt_zero _)

/-- The object at `p` is none of the static objects `init` makes: a
local or an allocation, not a file-scope variable or a literal. -/
def NotStatic (init : M Unit) (p : Ptr) : Prop :=
  ∀ m0, init.run {} = .ok ((), m0) → ∀ b o, p = .obj b o → m0.blocks.size ≤ b

/-- The static objects after a buffer grew, where the `struct bstr` at `p`
is not one of them: none is the buffer (a talloc allocation) or has a
parent, and the bytes of the `struct bstr` are in another block. -/
theorem staticsReady_taGrown {init : M Unit} {m m' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8}
    (hs : StaticsReady init m) (hk : Keeps init) (hp : NotStatic init p) (hq : TaBuf m q v)
    (hg : TaGrown m m' p q) : StaticsReady init m' := by
  obtain ⟨m0, h0, hx⟩ := hs
  have hpl := plain_init hk h0
  refine ⟨m0, h0, Nat.le_trans hx.1 hg.1, fun i hi => ?_⟩
  have him : i < m.blocks.size := Nat.lt_of_lt_of_le hi hx.1
  have e0 : m.blocks[i] = m0.blocks[i] := by
    have := hx.2 i hi
    rw [Array.getElem?_eq_getElem him] at this
    exact Option.some.inj this
  obtain ⟨hk0, hp0⟩ := hpl i hi
  have hqi : parentOf q ≠ some i := by
    intro he
    rcases hq with ⟨rfl, -⟩ | ⟨⟨b, blk, rfl, hb, -, hkb, -⟩, -⟩
    · cases he
    · cases he
      rw [Array.getElem?_eq_getElem him, e0] at hb
      cases hb
      rw [hk0] at hkb
      cases hkb
  obtain ⟨blk', hb', l, r, a, k, d, -, x, par⟩ := hg.2.1 i him hqi
  rw [hb']
  congr 1
  rw [e0] at l r a k d x par
  have hpar : blk'.parent = m0.blocks[i].parent := by
    rcases par with h | ⟨hsm, h⟩ | ⟨j, h, -⟩
    · exact h
    · rw [hp0] at h; rw [← h] at hsm; cases hsm
    · rw [hp0] at h; cases h
  have hdata : blk'.data = m0.blocks[i].data := by
    apply Array.ext_getElem?
    intro j
    apply x j
    cases p with
    | obj pb po =>
      have := hp m0 h0 pb po rfl
      simp only [ApartAt]
      omega
    | _ => simp [ApartAt]
  revert l r a k d hpar hdata
  generalize m0.blocks[i] = B
  intro l r a k d hpar hdata
  cases blk'
  cases B
  simp only at l r a k d hpar hdata
  rw [l, r, a, k, d, hpar, hdata]

/-! ## A call that leaves the caller's blocks as they were

`bstr0` between two growths: the memory after has every block of the
memory before, unchanged (`Unchanged`), and what a caller knows of its
buffer holds there. -/

/-- Every block of `m` is in `m'`, as it was. -/
def SameOld (m m' : Mem) : Prop := ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?

theorem sameOld_of_unchanged {m m' : Mem} (h : Unchanged m m') : SameOld m m' := fun i hi => by
  rw [h.2.1 i hi, Array.getElem?_eq_getElem hi]

theorem sameOld_get {m m' : Mem} (h : SameOld m m') {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) : m'.blocks[b]? = some blk := by
  rw [h b (Array.getElem?_eq_some_iff.mp hb).1, hb]

theorem accessOk_same {m m' : Mem} (h : SameOld m m') {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (ha : AccessOk m b o n al w) : AccessOk m' b o n al w := by
  unfold AccessOk at ha ⊢
  cases hb : m.blocks[b]? with
  | none => rw [hb] at ha; exact ha.elim
  | some blk => rw [sameOld_get h hb]; rw [hb] at ha; exact ha

theorem fieldIs_same {α : Type} [CVal α] {m m' : Mem} (h : SameOld m m') {b : Nat} {o k : Int}
    {x : α} (hf : FieldIs m (.obj b o) k α x) : FieldIs m' (.obj b o) k α x := by
  obtain ⟨q, hq, hl⟩ := hf
  obtain ⟨_, _, he, rfl, hok⟩ := run_add_ok_obj hq
  cases he
  have hok' : AddOk m' b o 1 k := by
    unfold AddOk at hok ⊢
    cases hb : m.blocks[b]? with
    | none => rw [hb] at hok; exact hok.elim
    | some blk => rw [sameOld_get h hb]; rw [hb] at hok; exact hok
  refine ⟨_, s_add hok', ?_⟩
  rw [run_load_if] at hl ⊢
  split at hl
  · rename_i ha
    have hbo : bytesAt m' b (o + k * ((1 : Nat) : Int)) (CVal.size α) =
        bytesAt m b (o + k * ((1 : Nat) : Int)) (CVal.size α) := by
      unfold AccessOk at ha
      cases hb : m.blocks[b]? with
      | none => rw [hb] at ha; exact ha.elim
      | some blk => simp only [bytesAt, blockOf, sameOld_get h hb, hb]
    simp only [accessOk_same h ha, ↓reduceIte, hbo]
    split at hl
    · cases hl
      rfl
    · cases hl
  · cases hl

theorem region_sameOld {m m' : Mem} (h : SameOld m m') {p : Ptr} {bs : List Aeneas.Std.U8}
    (hr : Region m p bs) : Region m' p bs := by
  obtain ⟨b, off, blk, hp, hb, rest⟩ := hr
  exact ⟨b, off, blk, hp, sameOld_get h hb, rest⟩

theorem taBuf_same {m m' : Mem} (h : SameOld m m') {q : Ptr} {v : List Aeneas.Std.U8}
    (hq : TaBuf m q v) : TaBuf m' q v := by
  rcases hq with hn | ⟨⟨b, blk, hq, hb, rest⟩, hr⟩
  · exact .inl hn
  · exact .inr ⟨⟨b, blk, hq, sameOld_get h hb, rest⟩, region_sameOld h hr⟩

theorem taBstr_same {m m' : Mem} (h : SameOld m m') {p q : Ptr} {v : List Aeneas.Std.U8}
    (hb : TaBstr m p q v) : TaBstr m' p q v := by
  obtain ⟨⟨b, o, rfl, ha⟩, h0, h8, hq, ho⟩ := hb
  exact ⟨⟨b, o, rfl, accessOk_same h ha⟩, fieldIs_same h h0, fieldIs_same h h8, taBuf_same h hq, ho⟩

theorem taFits_same {m m' : Mem} (h : SameOld m m') {q : Ptr} {v : List Aeneas.Std.U8} {n : Nat}
    (hq : TaBuf m q v) (hf : TaFits m q n) : TaFits m' q n := by
  intro b blk he hb
  rcases hq with ⟨rfl, -⟩ | ⟨⟨b', blk', rfl, hb', -⟩, -⟩
  · cases he
  · cases he
    rw [sameOld_get h hb'] at hb
    exact hf _ _ rfl (hb ▸ hb')

theorem staticsReady_unchanged {init : M Unit} {m m' : Mem} (hs : StaticsReady init m)
    (hu : Unchanged m m') : StaticsReady init m' := by
  obtain ⟨m0, h0, hx⟩ := hs
  refine ⟨m0, h0, Nat.le_trans hx.1 hu.1, fun i hi => ?_⟩
  rw [sameOld_of_unchanged hu i (Nat.lt_of_lt_of_le hi hx.1), hx.2 i hi]

theorem taGrown_unchanged {m m1 m2 : Mem} {p q : Ptr} (h : TaGrown m m1 p q) (hu : Unchanged m1 m2) :
    TaGrown m m2 p q := by
  obtain ⟨hsz, hold, hnew⟩ := h
  refine ⟨Nat.le_trans hsz hu.1, fun i hi hq => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', rest⟩ := hold i hi hq
    exact ⟨blk', sameOld_get (sameOld_of_unchanged hu) hb', rest⟩
  · by_cases h1 : i < m1.blocks.size
    · have e : m2.blocks[i] = m1.blocks[i] :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem h1];
                            exact sameOld_of_unchanged hu i h1)
      rw [e] at hl ⊢
      exact hnew i h1 hc hl
    · rw [hu.2.2 i hi (by omega)] at hl
      cases hl

theorem taFresh_trans {m m1 : Mem} {q q1 q2 : Ptr} (h1 : TaFresh m q q1)
    (hs : m.blocks.size ≤ m1.blocks.size) (h2 : TaFresh m1 q1 q2) : TaFresh m q q2 := by
  rcases h2 with rfl | h2
  · exact h1
  · exact .inr fun b o he => Nat.le_trans hs (h2 b o he)

/-! ## Calls in a row

`TaChain init m m' p q q' v`: from `m`, where the buffer of the `struct
bstr` at `p` was at `q`, calls grew it to `q'` in `m'`, holding `v`: what
a caller's theorem says of its buffer at the end, and what the next call
needs. -/

/-- The buffer of the `struct bstr` at `p`, at `q` in `m`, after calls
that may have grown it: at `q'` in `m'`, holding `v`, within its bound,
the static objects as they were. -/
def TaChain (init : M Unit) (m m' : Mem) (p q q' : Ptr) (v : List Aeneas.Std.U8) : Prop :=
  StaticsReady init m' ∧ TaGrown m m' p q ∧ TaBstr m' p q' v ∧ TaFits m' q' v.length ∧
    TaFresh m q q'

theorem taChain_start {init : M Unit} {m : Mem} {p q : Ptr} {v : List Aeneas.Std.U8}
    (hs : StaticsReady init m) (hb : TaBstr m p q v) (hf : TaFits m q v.length) :
    TaChain init m m p q q v :=
  ⟨hs, taGrown_refl hb.2.2.2.1, hb, hf, taFresh_self m q⟩

theorem taChain_unchanged {init : M Unit} {m m1 m2 : Mem} {p q q1 : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m m1 p q q1 v) (hu : Unchanged m1 m2) : TaChain init m m2 p q q1 v := by
  obtain ⟨hs, hg, hb, hf, hr⟩ := h
  have ho := sameOld_of_unchanged hu
  exact ⟨staticsReady_unchanged hs hu, taGrown_unchanged hg hu, taBstr_same ho hb,
    taFits_same ho hb.2.2.2.1 hf, hr⟩

/-- One more call, which grew the buffer from `q1` to `q2` (the callee's
theorem), where the `struct bstr` is not a static object. -/
theorem taChain_step {init : M Unit} {m m1 m2 : Mem} {p q q1 q2 : Ptr}
    {v w : List Aeneas.Std.U8} (h : TaChain init m m1 p q q1 v) (hk : Keeps init)
    (hp : NotStatic init p) (hg : TaGrown m1 m2 p q1) (hb : TaBstr m2 p q2 w)
    (hf : TaFits m2 q2 w.length) (hr : TaFresh m1 q1 q2) : TaChain init m m2 p q q2 w := by
  obtain ⟨hs1, hg1, hb1, -, hr1⟩ := h
  exact ⟨staticsReady_taGrown hs1 hk hp hb1.2.2.2.1 hg, taGrown_trans hg1 hg hr1, hb, hf,
    taFresh_trans hr1 hg1.1 hr⟩

/-- What a caller's theorem says at the end. -/
theorem taChain_end {init : M Unit} {m m' : Mem} {p q q' : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m m' p q q' v) :
    TaGrown m m' p q ∧ ∃ q', TaBstr m' p q' v ∧ TaFits m' q' v.length ∧ TaFresh m q q' :=
  ⟨h.2.1, q', h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end Equiv

open Lean Elab Tactic Meta in
/-- One rule of `Keeps` of a static initialiser, chosen by the head of the
computation, as `eff_rule` chooses: a bind, a `pure`, one of the runtime's
operations, an integer operation lifted into `M`, or a constant of
`Statics`, which is unfolded. -/
elab "keeps_rule" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    evalTactic (← `(tactic| intro _))
    return
  unless t.isAppOfArity ``Equiv.Keeps 2 do throwError "keeps_rule: not a Keeps goal"
  let f := t.getArg! 1
  if f.isConst then
    let some f' ← delta? f | throwError "keeps_rule: cannot unfold {f}"
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! 1 f'))]
  else if f.isAppOfArity ``Bind.bind 6 then
    let e ← mkConstWithFreshMVarLevels ``Equiv.Keeps.bind
    let (args, _, concl) ← forallMetaTelescope (← inferType e)
    unless ← isDefEq concl t do throwError "keeps_rule: the bind rule does not apply"
    g.assign (mkAppN e args)
    replaceMainGoal [args[args.size - 2]!.mvarId!, args[args.size - 1]!.mvarId!]
  else if f.isAppOfArity ``Pure.pure 4 then
    evalTactic (← `(tactic| exact Equiv.Keeps.pure _))
  else if f.isAppOfArity ``Achates.Mem.allocStatic 3 then
    evalTactic (← `(tactic| exact Equiv.Keeps.allocStatic _ _ _))
  else if f.isAppOfArity ``Achates.Mem.allocString 3 then
    evalTactic (← `(tactic| exact Equiv.Keeps.allocString _ _ _))
  else if f.isAppOfArity ``Achates.Mem.allocOpaque 3 then
    evalTactic (← `(tactic| exact Equiv.Keeps.allocOpaque _ _ _))
  else if f.isAppOfArity ``Achates.Mem.setReadonly 1 then
    evalTactic (← `(tactic| exact Equiv.Keeps.setReadonly _))
  else if f.isAppOfArity ``Achates.Mem.storeList 4 then
    evalTactic (← `(tactic| exact Equiv.Keeps.storeList _ _))
  else if f.isAppOfArity ``Achates.Mem.store 4 then
    evalTactic (← `(tactic| exact Equiv.Keeps.store _ _))
  else if f.isAppOfArity ``Achates.Mem.storeRaw 2 then
    evalTactic (← `(tactic| exact Equiv.Keeps.storeRaw _ _))
  else if f.isAppOfArity ``Achates.Mem.zero 2 then
    evalTactic (← `(tactic| exact Equiv.Keeps.zero _ _))
  else if f.isAppOfArity ``Achates.Mem.storeBytes 3 then
    evalTactic (← `(tactic| exact Equiv.Keeps.storeBytes _ _ _))
  else if f.isAppOfArity ``Achates.Ptr.add 3 then
    evalTactic (← `(tactic| exact Equiv.Keeps.add _ _ _ _))
  else if f.isAppOfArity ``liftM 5 then
    evalTactic (← `(tactic| exact Equiv.Keeps.lift _))
  else throwError "keeps_rule: no rule for {f.getAppFn}"

open Lean Elab Tactic in
/-- `Keeps` of a static initialiser: `keeps_rule` until done. -/
elab "keeps_run" : tactic => do Equiv.runRules (← `(tactic| keeps_rule))
