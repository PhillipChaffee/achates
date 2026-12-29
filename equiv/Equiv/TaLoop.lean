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
* `SameOld`: a call that leaves the caller's blocks as they were
  (`bstr0`), and the buffer's facts that hold after it.
* `TaChain`: what the caller knows of its buffer between two calls,
  from the start (`taChain_start`) past each call (`taChain_unchanged`,
  `taChain_step`) to the statement's result (`taChain_end`).
* `taApart_static`: a `bstr` on a string literal lies apart from the
  buffer, as a callee that grows it needs (`TaApart`).
* The tactics of the loop tier's template for a caller that grows its
  buffer by calls (`src/equiv/taloop.rs`): `ta_replay`, `ta_run`,
  `known_call_step`, `ta_arg`, `ta_after`, `ta_strings`, `ta_grows_fn`,
  `ta_grows_loop`, `ta_count` and `ta_leaf`.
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
    rcases par with h | ⟨hsm, h, -⟩ | ⟨j, h, -⟩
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

theorem TaChain.statics {init : M Unit} {m m' : Mem} {p q q' : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m m' p q q' v) : StaticsReady init m' := h.1

theorem TaChain.bstr {init : M Unit} {m m' : Mem} {p q q' : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m m' p q q' v) : TaBstr m' p q' v := h.2.2.1

theorem TaChain.fits {init : M Unit} {m m' : Mem} {p q q' : Ptr} {v : List Aeneas.Std.U8}
    (h : TaChain init m m' p q q' v) : TaFits m' q' v.length := h.2.2.2.1

/-- A `bstr` into a block `init` leaves read-only (a string literal) is
apart from a `struct bstr` the C side may write and from its talloc
buffer. The literal's block comes first (`ht`), so that `init`'s effect on
it (`hk`, `eff_run`) is asked of a known block. -/
theorem taApart_static {init : M Unit} {m' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8}
    {t : Agg} {k : Nat} {o : Int} (ht : PtrBlock [.obj k o] t) (hs : StaticsReady init m')
    (hb : TaBstr m' p q v)
    (hk : ∀ m0, init.run {} = .ok ((), m0) →
      ∃ d al kd par dt, m0.blocks[k]? = some ⟨d, al, true, true, kd, par, dt⟩) :
    TaApart p q t := by
  obtain ⟨m0, h0, hx⟩ := hs
  obtain ⟨d, al, kd, par, dt, hk⟩ := hk m0 h0
  obtain ⟨k', o1, o', hm, hg⟩ := ht
  simp only [List.mem_singleton, Ptr.obj.injEq] at hm
  obtain ⟨rfl, -⟩ := hm
  obtain ⟨⟨b, ob, rfl, ha⟩, -, -, hq, -⟩ := hb
  refine ⟨fun b1 o2 b' o3 he hv => ?_, fun b1 o2 b' o3 he hv => ?_⟩
  · cases he
    rw [hg] at hv; cases hv
    exact ne_of_readonly hk hx ha
  · rw [hg] at hv; cases hv
    rcases hq with ⟨rfl, -⟩ | ⟨⟨bq, blk, rfl, hbq, -, -, hro⟩, -⟩
    · cases he
    · cases he
      rintro rfl
      have hlt : b1 < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hk).1
      rw [hx.2 b1 hlt] at hbq
      rw [Array.getElem?_eq_getElem hlt] at hk
      rw [← Option.some.inj hbq, Option.some.inj hk] at hro
      cases hro

/-- `extend_from_slice` only appends. -/
theorem extend_grows {v w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8 v s = .ok w) :
    v.val.length ≤ w.val.length := by
  unfold Aeneas.Std.alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨s', _, h⟩ := Equiv.bind_eq_ok h
    cases Aeneas.Std.Result.ok_injective h
    simp
  · exact absurd h Aeneas.Std.fail_not_ok

/-- A function's port side that returned, followed to what it returned
(`h`): the goal's side is that result. -/
theorem agree_rust_eq {α β : Type} {Q : α → Mem → β → Prop} {x : Except Err (α × Mem)}
    {r r' : Aeneas.Std.Result β} (h : r = r') (hg : Agree Q x r') : Agree Q x r := h ▸ hg

/-- `agree_rust_eq` in one pass of a loop. -/
theorem pass_rust_eq {β γ σ : Type} {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
    {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat} {c : Except Err (ForInStep β × Mem)}
    {r r' : Aeneas.Std.Result γ} (h : r = r') (hp : Pass rf Inv μ Q bound c r') :
    Pass rf Inv μ Q bound c r := h ▸ hp

/-- `pass_yield` where the port's side is what the Rust loop function
returns from the next state (`hr`), not the call itself. -/
theorem pass_yield_of {β γ σ : Type} {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
    {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat} {b' : β} {m' : Mem}
    {r : Aeneas.Std.Result γ} (s' : σ) (hr : rf s' = r) (h : Inv b' m' s') (hμ : μ s' < bound) :
    Pass rf Inv μ Q bound (.ok (.yield b', m')) r :=
  hr ▸ pass_yield s' h hμ

/-- C's `<` between a count the port holds and an `int` the caller passed,
as the port's. -/
theorem cI32_lt_i32 (n : Aeneas.Std.I32) (x : Achates.I32) :
    (Equiv.Loop.cI32 n < x) = (n < Equiv.i32 x) := rfl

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

/-! ## The template of a caller

A caller of functions that grow its talloc buffer (`add_indent`) is proved
with the port's side followed first: from the hypothesis that the port
returns (`h_<b>_room`), the script names what it returned (`z`) and
follows the port's body along that equation (`ta_replay`), so that each
call the port makes is an equation of the context and every vector on the
way is a part of `z` (`ta_grows`), within `TaRoom`. The C side then runs
alone (`ta_run`): each call is a step by the callee's theorem
(`known_call_step`), whose hypotheses come from the context, from the
buffer's chain `h_chain` and from the static objects (`ta_arg`), and the
chain moves on past it (`ta_after`). A loop that counts is a loop rule
(`ta_count`) whose invariant is the chain and the port's loop returning
`z`. -/

open Lean Elab Tactic Meta in
/-- Adds `a.val.length ≤ b.val.length` for each equation `f .. a .. = .ok b`
of the context that `extend_grows` or a lemma `h_grows..` of the context
applies to: the port's calls that only append. -/
elab "ta_grows" : tactic => withMainContext do
  let mut gs : Array Expr := #[mkConst ``Equiv.extend_grows]
  let mut eqs : Array LocalDecl := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if d.userName.toString.startsWith "h_grows" then gs := gs.push d.toExpr
    else if ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isAppOf ``Aeneas.Std.Result.ok then
      eqs := eqs.push d
  let mut facts : Array Expr := #[]
  for g in gs do
    for e in eqs do
      let r ← observing? do
        let (xs, _, _) ← forallMetaTelescopeReducing (← inferType g)
        let some last := xs.back? | throwError "no premise"
        let lt ← instantiateMVars (← inferType last)
        let et ← instantiateMVars e.type
        -- The same function on both sides, before any unfolding.
        unless (lt.getArg! 1).getAppFn == (et.getArg! 1).getAppFn do throwError "other call"
        unless ← isDefEq lt et do throwError "no match"
        last.mvarId!.assign e.toExpr
        let pf ← instantiateMVars (mkAppN g xs)
        if pf.hasExprMVar then throwError "not all known"
        return pf
      if let some pf := r then facts := facts.push pf
  liftMetaTactic fun goal => do
    let mut goal := goal
    for pf in facts do
      let (_, g') ← goal.note `h_len pf
      goal := g'
    return [goal]

/-- `TaRoom` of a vector the port builds on the way to its result, whose
`TaRoom` is `h_room`. -/
macro "ta_room" : tactic => do
  let hr := Lean.mkIdent `h_room
  `(tactic| (
    ta_grows
    have hroom := $hr
    simp only [Equiv.TaRoom, Equiv.allocBound, Nat.reducePow, Nat.reduceMul] at hroom ⊢
    omega))

/-- `TaApart` of a `bstr` on a string literal (`PtrBlock` of a hypothesis
of the context) and the chain's buffer. The literal's block is followed
through the static initialiser in a context of its own: in a caller's
whole context, `eff_run`'s hundreds of steps took more than 3 GB, and
alone they take seconds. -/
macro "ta_apart" : tactic => do
  let hc := Lean.mkIdent `h_chain
  `(tactic| (
    refine Equiv.taApart_static (by assumption) (Equiv.TaChain.statics $hc)
      (Equiv.TaChain.bstr $hc) ?_
    intro m0 h0
    clear * - h0
    exact ⟨_, _, _, _, _, Equiv.Eff.init (by eff_run) h0⟩))

open Lean Elab Tactic Meta in
/-- A hypothesis of a callee's theorem that the buffer's chain
(`h_chain`), the static objects or the port's equations give, by the
hypothesis's head. -/
elab "ta_arg" : tactic => withMainContext do
  let tgt ← whnfR (← instantiateMVars (← getMainTarget))
  let hc := mkIdent `h_chain
  let tac ← match tgt.getAppFn.constName? with
    | some ``Equiv.TallocParent => `(tactic| exact Or.inl rfl)
    | some ``Equiv.StaticsReady => `(tactic| exact Equiv.TaChain.statics $hc)
    | some ``Equiv.TaBstr => `(tactic| exact Equiv.TaChain.bstr $hc)
    | some ``Equiv.TaFits => `(tactic| exact Equiv.TaChain.fits $hc)
    | some ``Equiv.TaApart => `(tactic| ta_apart)
    | some ``Equiv.TaRoom => `(tactic| ta_room)
    | some ``Exists => `(tactic| (refine ⟨_, by assumption, ?_⟩; ta_room))
    | some ``LT.lt =>
      `(tactic| (simp only [Equiv.allocBound, Aeneas.Std.Slice.length, Nat.reducePow]; decide))
    | some ``Equiv.IsCStr => do
      let mut alts : Array (TSyntax ``Lean.Parser.Tactic.tacticSeq) := #[]
      for d in ← getLCtx do
        if d.userName.toString.startsWith "h_tstr" then
          alts := alts.push (← `(Lean.Parser.Tactic.tacticSeq|
            exact $(mkIdent d.userName) _ (Equiv.TaChain.statics $hc)))
      `(tactic| first $[| $alts]*)
    | _ => throwError "ta_arg: no rule for {tgt}"
  evalTactic tac

/-- What a callee's theorem says after its call (`hq`): the buffer's
chain at the memory after, by `taChain_unchanged` where the callee left
the caller's blocks as they were, or by `taChain_step` where it grew the
buffer. -/
macro "ta_after" : tactic => do
  let hc := Lean.mkIdent `h_chain
  let hq := Lean.mkIdent `hq
  `(tactic| (
    obtain ⟨hU, hres⟩ := $hq
    first
      | (replace $hc := Equiv.taChain_unchanged $hc hU
         clear hU
         try (obtain ⟨hres, hres'⟩ := hres))
      | (obtain ⟨q2, hb2, hf2, hr2⟩ := hres
         replace $hc := Equiv.taChain_step $hc ‹Equiv.Keeps _› ‹Equiv.NotStatic _ _› hU hb2 hf2 hr2
         clear hU hb2 hf2 hr2)))

open Lean Elab Tactic Meta in
/-- A call the C side makes whose result on the port's side is known: the
callee has a theorem in the context, and the port's call returned (an
equation of the context, or `bstr0` on a literal, `bstr0_lit`). The C side
steps alone; the theorem's hypotheses come from the context first, then
from `ta_arg`. The holes have names of their own: a name an earlier step
gave a hole (`eff_run`'s, or this tactic's at the call before) would
stand for that hole. -/
elab "known_call_step" : tactic => withMainContext do
  evalTactic (← `(tactic| try simp only [bind_assoc]))
  withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  let isPass := goal.isAppOfArity ``Equiv.Pass 10
  unless goal.isAppOfArity ``Equiv.Agree 5 || isPass do
    throwError "known_call_step: not an Agree or Pass goal"
  let mut c := if isPass then goal.getArg! 8 else goal.getArg! 3
  for _ in [0:64] do
    if c.isAppOfArity ``Bind.bind 6 then c := c.getArg! 4
  unless c.isAppOfArity ``StateT.run 5 do throwError "known_call_step: no call"
  let some cf := (c.getArg! 3).getAppFn.constName? | throwError "known_call_step: no call"
  Equiv.Loop.fuelFree "known_call_step" cf
  let mut why : MessageData := m!""
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let body := ty.getForallBody
    unless body.isAppOfArity ``Equiv.Equal 6 do continue
    let hc := body.getArg! 3
    unless hc.isLambda && hc.bindingBody!.getAppFn.constName? == some cf do continue
    let h := mkIdent d.userName
    let props ← forallTelescope ty fun xs _ => xs.mapM fun x => do
      return (← inferType (← inferType x)).isProp
    let mut args : Array (TSyntax `term) := #[]
    let mut names : Array Ident := #[]
    for p in props do
      if p then
        let nm := mkIdent (← mkFreshUserName `harg)
        names := names.push nm
        args := args.push (← `(?$nm))
      else args := args.push (← `(_))
    let hy := mkIdent (← mkFreshUserName `hy)
    let hk := mkIdent (← mkFreshUserName `hk)
    let saved ← saveState
    try
      if isPass then
        evalTactic (← `(tactic|
          refine' Equiv.pass_call (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?$hy ?$hk))
      else
        evalTactic (← `(tactic|
          refine' Equiv.agree_call (Equiv.equal_any_fuel (by intros; rfl) ($h $args*) _) ?$hy ?$hk))
      for nm in names do
        let mut tyMsg : MessageData := m!""
        for g in ← getGoals do
          if (← g.getTag) == nm.getId then tyMsg := m!"{← instantiateMVars (← g.getType)}"
        try
          withAssignableSyntheticOpaque <| withoutRecover <| evalTactic (← `(tactic|
            case $nm:ident => first | assumption | ta_arg))
        catch e =>
          throwError m!"{tyMsg}: {e.toMessageData}"
      withAssignableSyntheticOpaque <| withoutRecover <| evalTactic (← `(tactic|
        case $hy:ident => first | exact Equiv.bstr0_lit _ (by decide) | assumption))
      let hq := mkIdent `hq
      evalTactic (← `(tactic| case' $hk:ident => intro _ _ $hq:ident))
      withoutRecover <| evalTactic (← `(tactic| ta_after))
      return
    catch e =>
      if e.isRuntime then throw e
      let msg := e.toMessageData
      saved.restore
      why := why ++ m!"\n{d.userName}: {msg}"
  throwError m!"known_call_step: no theorem in the context applies{why}"

open Lean Elab Tactic Meta in
/-- The string literals of the C side as C strings of the port's literals,
in every memory the static objects are ready in: `h_tstr_<k> : ∀ M,
StaticsReady init M → IsCStr M p s`, for the memories a buffer's growth
leads to. As `static_strings`: each constant of type `Achates.Ptr` of the
list is a C object, each other one a port function, whose slice literals
(in its value, and in its unfolding equation, where a loop's body is) are
tried against each object. -/
elab "ta_strings" "[" xs:ident,* "]" : tactic => withMainContext do
  let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
    if e.isAppOf ``Aeneas.Std.Array.to_slice && !e.hasLooseBVars then
      if acc.contains e then acc else acc.push e
    else match e with
      | .app f a => go a (go f acc)
      | .lam _ t b _ => go b (go t acc)
      | .forallE _ t b _ => go b (go t acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b => go b acc
      | .proj _ _ b => go b acc
      | _ => acc
  let mut ps : Array Ident := #[]
  let mut strs : Array Expr := #[]
  for x in xs.getElems do
    let n ← realizeGlobalConstNoOverload x
    let info ← getConstInfo n
    if info.type.isConstOf ``Achates.Ptr then ps := ps.push x
    else
      if let some v := info.value? then strs := go v strs
      if let some eq ← getUnfoldEqnFor? n (nonRec := true) then
        strs := go (← getConstInfo eq).type strs
  let some hd := (← getLCtx).findFromUserName? `h_statics
    | throwError "ta_strings: no `h_statics`"
  let hty ← whnfR (← instantiateMVars hd.type)
  unless hty.isAppOfArity ``Equiv.StaticsReady 2 do
    throwError "ta_strings: `h_statics` is not `StaticsReady`"
  let init ← Term.exprToSyntax (hty.getArg! 0)
  let mut k := 0
  for p in ps do
    for c in strs do
      let hn := mkIdent (Name.mkSimple s!"h_tstr_{k}")
      let cs ← Term.exprToSyntax c
      let saved ← saveState
      try
        Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic|
          have $hn : ∀ M, Equiv.StaticsReady $init M → Equiv.IsCStr M $p $cs := by
            intro M hM
            clear * - hM
            static_region hM))
        k := k + 1
      catch e =>
        if e.isRuntime then throw e
        saved.restore

open Lean Meta in
/-- After `split at h`: the equation back under the name `h` (`split`
gives an `if`'s equation back last, without its name), and the test it
split on, the last hypothesis with a name of its making, named `hsplit`,
as `split_contra` finds the C side's tests. (`rename_i` would take the
names of the caller's context for inaccessible ones.) -/
def Equiv.nameSplit (g : MVarId) (h : Name) : MetaM MVarId := g.withContext do
  let mut g := g
  let lctx ← getLCtx
  let eq? := match lctx.findFromUserName? h with
    | some d => some d
    | none => lctx.lastDecl
  let some eqd := eq? | return g
  if eqd.userName != h then g ← g.rename eqd.fvarId h
  let mut test : Option LocalDecl := none
  for d in lctx do
    if d.isImplementationDetail || d.fvarId == eqd.fvarId then continue
    if d.userName.hasMacroScopes then test := some d
  if let some d := test then g ← g.rename d.fvarId `hsplit
  return g

open Lean Elab Tactic Meta in
/-- Follows the port's side along `h : e = .ok z` on every goal: a test
(`if`, `match`) is split (the test named `hsplit`, as the C side's tests
are, for `split_contra`), a bind's first step becomes an equation of its
own (an `i32` count's `+ 1` the value without overflow), a result is
`z`, and a call ends the walk. -/
partial def Equiv.taReplay (h : Ident) : TacticM Unit := do
  let mut out : List MVarId := []
  for g in ← getGoals do
    if ← g.isAssigned then continue
    setGoals [g]
    evalTactic (← `(tactic| try simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at $h:ident))
    let some g := (← getGoals).head? | continue
    let next ← g.withContext do
      let some d := (← getLCtx).findFromUserName? h.getId | return none
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``Eq 3 do return none
      let lhs := (ty.getArg! 1).consumeMData
      if lhs.isAppOf ``ite || lhs.isAppOf ``dite || (← isMatcherApp lhs) then
        return some 0
      if lhs.isAppOfArity ``Bind.bind 6 || lhs.isAppOfArity ``Aeneas.Std.bind 4 then
        return some 1
      if lhs.isAppOf ``Aeneas.Std.Result.ok then return some 2
      if lhs.isAppOf ``Aeneas.Std.Result.fail then return some 3
      return none
    match next with
    | some 0 =>
      evalTactic (← `(tactic| split at $h:ident))
      for g' in ← getGoals do
        setGoals [← Equiv.nameSplit g' h.getId]
        Equiv.taReplay h
        out := out ++ (← getGoals)
    | some 1 =>
      let a := mkIdent (← mkFreshUserName `r)
      let hx := mkIdent (← mkFreshUserName `hr)
      let hb := mkIdent (← mkFreshUserName `hb)
      evalTactic (← `(tactic| (
        have $hb := Equiv.bind_eq_ok $h
        clear $h:ident
        obtain ⟨$a, $hx, $h⟩ := $hb)))
      -- An `i32` count's `+ 1`: its value, where it does not overflow.
      let saved ← saveState
      try
        evalTactic (← `(tactic| rw [Equiv.Loop.iadd_one] at $hx:ident))
        evalTactic (← `(tactic| split at $hx:ident))
        let [g1, g2] ← getGoals | throwError "ta_replay: not two cases"
        setGoals [g1]
        evalTactic (← `(tactic| exact absurd $hx Aeneas.Std.fail_not_ok))
        setGoals [← Equiv.nameSplit g2 hx.getId]
        evalTactic (← `(tactic| cases Aeneas.Std.Result.ok_injective $hx))
      catch _ =>
        saved.restore
      Equiv.taReplay h
      out := out ++ (← getGoals)
    | some 2 =>
      evalTactic (← `(tactic| cases Aeneas.Std.Result.ok_injective $h))
      out := out ++ (← getGoals)
    | some 3 =>
      evalTactic (← `(tactic| exact absurd $h Aeneas.Std.fail_not_ok))
    | _ => out := out ++ [g]
  setGoals out

elab "ta_replay " h:ident : tactic => Equiv.taReplay h

/-- The C side's steps, a callee's theorem at each call, up to the
function's end or its loop (where a step would unroll the loop). -/
macro "ta_run" : tactic => `(tactic|
  repeat' (first | ((fail_if_success at_loop); sym_step_loop) | known_call_step))

/-- The end of the function: the buffer's chain is the result. -/
macro "ta_leaf" : tactic => do
  let hc := Lean.mkIdent `h_chain
  `(tactic| (simp only [Equiv.agree_ok_ok]; exact Equiv.taChain_end $hc))

/-- That a port function only appends to its vector, `∀ .., f v .. =
.ok w → v.val.length ≤ w.val.length`, from its definition, for the
equation `h` the binders were introduced with. -/
macro "ta_grows_fn " f:ident h:ident : tactic => `(tactic| (
    unfold $f at $h:ident
    ta_replay $h
    all_goals ((try simp only []); ta_grows; omega)))

/-- That a Rust loop function only appends to the vector of its state:
`h : f .. = .ok w` with the state `s0`, by the loop's measure. -/
syntax "ta_grows_loop" "(" &"rf" ":=" term ")" "(" &"measure" ":=" term ")"
  "(" &"eq" ":=" term ")" "(" &"start" ":=" term ")" "(" &"next" ":=" term ")" ident : tactic
macro_rules
  | `(tactic| ta_grows_loop (rf := $rf) (measure := $mu) (eq := $eq) (start := $s0)
      (next := $s1) $h) => `(tactic| (
      refine Equiv.result_range $rf $mu (fun s => ($s0).1.val.length ≤ s.1.val.length)
        (fun y => ($s0).1.val.length ≤ y.val.length) ?_ $s0 (Nat.le_refl _) _ $h
      intro s hI ih y hy
      destruct_prod s
      simp only at hI hy
      rw [$eq:term] at hy
      ta_replay hy
      all_goals first
        | exact ih $s1 (by simp only; ta_grows; omega) (by simp only; loop_arith) y hy
        | ((try simp only []); ta_grows; omega)))

/-- The loop rule at a loop that counts, where the buffer's chain and the
port's loop returning `z` are the invariant: `rf` is the Rust loop
function of its state, `cst` the C loop's state for a Rust state, `next` a
state of `_` to unify with the Rust loop's next call, `eq` unfolds `rf`
once, `init` builds the static objects, `p` and `q` are the `struct bstr`
and its buffer at the start. The steps of a pass, its leaves and the rest
of the function are run here. -/
syntax "ta_count" "(" &"rf" ":=" term ")" "(" &"cst" ":=" term ")" "(" &"measure" ":=" term ")"
  "(" &"next" ":=" term ")" "(" &"eq" ":=" term ")" "(" &"init" ":=" term ")"
  "(" &"p" ":=" term ")" "(" &"q" ":=" term ")" : tactic
macro_rules
  | `(tactic| ta_count (rf := $rf) (cst := $cst) (measure := $mu) (next := $s1) (eq := $eq)
      (init := $init) (p := $p) (q := $q)) => do
    let hc := Lean.mkIdent `h_chain
    let hz := Lean.mkIdent `hz
    let z := Lean.mkIdent `z
    let m := Lean.mkIdent `m
    `(tactic| (
      refine Equiv.agree_rust_eq ($hz).symm ?_
      loop_apply (rf := $rf)
        (inv := fun c M s => c = $cst s ∧ (∃ q', Equiv.TaChain $init $m M $p $q q' s.1.val) ∧
          $rf s = .ok $z)
        (post := fun _ M y => ∃ q', Equiv.TaChain $init $m M $p $q q' y.val)
        (measure := $mu) (start := $s1)
      case init => exact ⟨rfl, ⟨_, $hc⟩, $hz⟩
      case fuel => loop_arith
      case' rest =>
        intro _ _ y hpost
        obtain ⟨q', $hc⟩ := hpost
        ta_run
        all_goals ta_leaf
      case step =>
        intro c M s hinv
        destruct_prod s
        try simp only [] at hinv
        obtain ⟨hc, ⟨q', $hc⟩, hloop⟩ := hinv
        subst hc
        try simp only [] at hloop ⊢
        refine Equiv.pass_rust_eq hloop ?_
        rw [$eq:term] at hloop
        ta_replay hloop
        all_goals (
          try simp only [StateT.run_bind, Equiv.except_bind_ok, Equiv.cI32_lt_i32]
          ta_run
          all_goals first
            | (refine Equiv.pass_yield_of $s1 hloop ?_ ?_
               · exact ⟨rfl, ⟨_, $hc⟩, hloop⟩
               · loop_arith)
            | exact Equiv.pass_done ⟨_, $hc⟩)))
