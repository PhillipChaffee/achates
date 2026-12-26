import Equiv.SimWriteStr
import Equiv.TreeOutside
import Equiv.JsonTree
import Equiv.Trees

/-!
# A tree written as JSON

The template of a function that calls itself for the elements of a list
(`misc/json.c`'s `json_append`). The text of the tree is known from the
port (`Json.append_inv`), so the script follows the C side alone: by
induction on the depth of the tree, a call appends the text of the node
it is given (`TreeWriter`).
-/

namespace Equiv
open Achates

/-- The values the C side's `printf` is modelled for: every one but a NaN
with its sign set, which glibc writes `-nan`. The C model's `double` is
Lean's `Float`, which has one NaN and no sign for it. -/
def Json.Printed : rmpv_misc.node.MpvNode → Prop
  | .Double x => ¬ 0xfff0000000000000 < x.val
  | _ => True

theorem Json.deep_of_rel {P : rmpv_misc.node.MpvNode → Prop} {B : Mem} : ∀ {d : Nat} {p : Ptr}
    {v : rmpv_misc.node.MpvNode}, Gen.Rel_mpv_node P d B p v → Json.Deep d v := by
  intro d
  induction d with
  | zero => intro p v h; exact h.elim
  | succ d ih =>
    have list : ∀ {q : Ptr} {l : rmpv_misc.node.MpvNodeList} {n : Nat},
        Tree.ArrayAt (Gen.Rel_mpv_node P d) B q 16 n l.values.val →
        ∀ x ∈ l.values.val, Json.Deep d x := by
      rintro q l n (⟨-, h⟩ | ⟨-, h⟩) x hx
      · rw [h] at hx; cases hx
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨e, -, he⟩ := h i hi
        exact ih he
    intro p v h
    cases v with
    | NodeArray l =>
      obtain ⟨-, -, q, -, -, -, ⟨q1, -, h⟩, -⟩ := h
      exact list h
    | NodeMap l =>
      obtain ⟨-, -, q, -, -, -, ⟨q1, -, h⟩, -⟩ := h
      exact list h
    | _ => trivial

/-- `c` appends the text of any node of a tree at most `d` deep that lies
outside the buffer of `p`. -/
def TreeWriter (init : Achates.M Unit) (m : Mem) (p q : Ptr)
    (c : Nat → Ptr → Ptr → I32 → Achates.M I32) (d : Nat) : Prop :=
  ∀ (e : Ptr) (v : rmpv_misc.node.MpvNode) (ind : I32) (u t : List Aeneas.Std.U8) (M : Mem),
    Gen.Rel_mpv_node Json.Printed d (memWithout m p q) e v → Json.Writes d v (i32 ind) u →
    HeldText init m p q [] t M → (t ++ u).length < 2 * allocBound → u.length < allocBound →
    Equal (fun r M' (_ : Unit) => Json.code v = i32 r ∧ HeldText init m p q [] (t ++ u) M')
      (fun f => c f p e ind) M (.ok ())

/-- The theorem from the induction. -/
theorem TreeWriter.end {init : Achates.M Unit} {m : Mem} {p q src : Ptr}
    {c : Nat → Ptr → Ptr → I32 → Achates.M I32} (h : ∀ d, TreeWriter init m p q c d)
    (hs : StaticsReady init m) {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hb : TaBstr m p q v.val) (hf : TaFits m q v.val.length) {x : rmpv_misc.node.MpvNode}
    (hsrc : Tree.Holds (Gen.Rel_mpv_node Json.Printed) (memWithout m p q) src x) {ind : I32}
    (hr : ∃ y, rmpv_misc.json.json_append v x (i32 ind) = .ok y ∧ TaRoom y.2.val)
    (hsm : ∀ y, rmpv_misc.json.json_append v x (i32 ind) = .ok y →
      y.2.val.length < v.val.length + allocBound) :
    Equal (fun r m' y => TaGrown m m' p q ∧ y.1 = i32 r ∧
        ∃ q', TaBstr m' p q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q')
      (fun f => c f p src ind) m (rmpv_misc.json.json_append v x (i32 ind)) := by
  obtain ⟨y, hy, hroom⟩ := hr
  obtain ⟨d, hd⟩ := hsrc
  obtain ⟨u, hu, hyv, hc⟩ := Json.append_inv d x (Json.deep_of_rel hd) _ _ _ hy
  have hH : HeldText init m p q [] v.val m :=
    ⟨q, v, rfl, ⟨⟨hs, Nat.le_refl _, by
      have : popped m.blocks.size 0 m = m := by
        have h := run_popFrame_popped m.blocks.size 0 m
        exact (congrArg Prod.snd (Except.ok.inj h)).symm
      show TaChain init m (popped m.blocks.size 0 m) p q q v.val
      rw [this]
      exact taChain_start hs hb hf⟩, fun j s hj => by simp at hj, fun M j f hj => by simp at hj⟩⟩
  obtain ⟨n, hn⟩ := h d src x ind u v.val m hd hu hH (by rw [← hyv]; exact hroom)
    (by have := hsm y hy; rw [hyv, List.length_append] at this; omega)
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, _, -, h2, h3⟩ | h1 | ⟨e, -, -, e', h1⟩
  · rw [← hyv] at h3
    exact .inl ⟨a, m', h1, y, hy, h3.grown.1, hc.trans h2, h3.grown.2⟩
  · exact .inr (.inl h1)
  · simp at h1

/-! ## Steps -/

section
variable {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
  {M : Mem} {p : Prop} [Decidable p]

theorem Sim.pick {a b : Nat → Achates.M α} (hp : p) (h : Sim P a M r) :
    Sim P (fun f => if p then a f else b f) M r := Sim.ite (fun _ => h) (fun h' => (h' hp).elim)

theorem Sim.skip {a b : Nat → Achates.M α} (hp : ¬ p) (h : Sim P b M r) :
    Sim P (fun f => if p then a f else b f) M r := Sim.ite (fun h' => (hp h').elim) (fun _ => h)

theorem Sim.pick_bind {a b : Nat → Achates.M β} {k : Nat → β → Achates.M α} (hp : p)
    (h : Sim P (fun f => a f >>= k f) M r) :
    Sim P (fun f => (if p then a f else b f) >>= k f) M r :=
  Sim.ite_bind (fun _ => h) (fun h' => (h' hp).elim)

theorem Sim.skip_bind {a b : Nat → Achates.M β} {k : Nat → β → Achates.M α} (hp : ¬ p)
    (h : Sim P (fun f => b f >>= k f) M r) :
    Sim P (fun f => (if p then a f else b f) >>= k f) M r :=
  Sim.ite_bind (fun h' => (hp h').elim) (fun _ => h)

/-- A member at the start of an object, read through the object's own
pointer. -/
theorem fieldIs_start {α : Type} [CVal α] {e : Ptr} {v : α} (h : FieldIs M e 0 α v) :
    (Mem.load α e).run M = .ok (v, M) := by
  obtain ⟨q, hq, hl⟩ := h
  rwa [(add_zero_run hq).1] at hl

end

/-- An `if` of the C side whose condition the tag of the node settles. -/
macro "tag_if" : tactic => `(tactic| (
  sim_norm
  first
    | refine Equiv.Sim.pick (by decide) ?_
    | refine Equiv.Sim.skip (by decide) ?_
    | refine Equiv.Sim.pick_bind (by decide) ?_
    | refine Equiv.Sim.skip_bind (by decide) ?_))

end Equiv
