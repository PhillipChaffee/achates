import Equiv.WriteTreeSteps

/-!
# The loop of a function that writes a tree as JSON

The elements of an array or an object, by `Json.Items`: before each round
the buffer holds what the elements before it are, and the rest is still
to come.
-/

namespace Equiv
open Achates

/-! ## A counter below 2^31 -/

theorem idx_int {n : Nat} (h : n < 2 ^ 31) : (SInt.ofInt 32 (n : Int)).toInt = n := by
  simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt, Int.bmod]
  omega

theorem idx_more {n k : Nat} (hn : n < 2 ^ 31) (hk : k < 2 ^ 31) :
    (!decide (SInt.ofInt 32 (n : Int) < SInt.ofInt 32 (k : Int))) = true ↔ ¬ n < k := by
  rw [Bool.not_eq_true', decide_eq_false_iff_not, c_slt, BitVec.slt_iff_toInt_lt]
  change ¬ (SInt.ofInt 32 (n : Int)).toInt < (SInt.ofInt 32 (k : Int)).toInt ↔ _
  rw [idx_int hn, idx_int hk]
  omega

theorem idx_first {n : Nat} (hn : n < 2 ^ 31) :
    (SInt.ofInt 32 (n : Int) != (0 : I32)) = true ↔ ¬ n = 0 := by
  have h0 : SInt.toInt (0 : I32) = 0 := rfl
  have := idx_int hn
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq]
  refine not_congr ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
  rw [h, h0] at this
  omega

theorem idx_next {n : Nat} (hn : n + 1 < 2 ^ 31) {M : Mem} :
    (liftM (SInt.add (SInt.ofInt 32 (n : Int)) 1) : Achates.M I32).run M =
      .ok (SInt.ofInt 32 ((n + 1 : Nat) : Int), M) := by
  have h1 : SInt.toInt (1 : I32) = 1 := rfl
  have h2 := idx_int (n := n) (by omega)
  have : SInt.add (SInt.ofInt 32 (n : Int)) (1 : I32) =
      .ok (SInt.ofInt 32 ((n + 1 : Nat) : Int)) := by
    unfold SInt.add SInt.checked
    rw [h1, h2, ite_eq_left (by omega)]
    rfl
  rw [this]
  rfl

theorem idx_elem {α : Type} {R : Mem → Ptr → α → Prop} {B : Mem} {q : Ptr} {es n : Nat}
    {xs : List α} (h : Tree.ArrayAt R B q es n xs) {i : Nat} (hi : i < xs.length) (hn : i < 2 ^ 31)
        :
    ∃ e, (Ptr.add q es (SInt.toInt (SInt.ofInt 32 (i : Int)))).run B = .ok (e, B) ∧ R B e xs[i] :=
        by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · subst h; simp at hi
  · rw [idx_int hn]; exact h i hi

theorem keyText_key {l : rmpv_misc.node.MpvNodeList} {n : Nat} (h : n < l.keys.val.length) :
    Json.keyText true l n = Json.strText (Loop.cnt l.keys.val[n].val) ++ [58#u8] := by
  unfold Json.keyText
  rw [ite_eq_left rfl, List.getElem?_eq_getElem h]
  rfl

/-! ## The loop -/

theorem HeldText.liveKept {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot}
    {t : List Aeneas.Std.U8} (h : HeldText init m p q fr t M) : LiveKept (memWithout m p q) M := by
  obtain ⟨_, _, _, hS⟩ := h
  exact hS.world.liveKept

theorem HeldText.cast {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot}
    {t t' : List Aeneas.Std.U8} (h : HeldText init m p q fr t M) (e : t = t') :
    HeldText init m p q fr t' M := e ▸ h

theorem next_unique {ind a b : Aeneas.Std.I32} (h : Json.Next ind a) (h' : Json.Next ind b) :
    a = b := Aeneas.Std.IScalar.eq_of_val_eq (h.trans h'.symm)

section
variable {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot} {t w : List Aeneas.Std.U8}
  {α δ γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
  {W : rmpv_misc.node.MpvNode → List Aeneas.Std.U8 → Prop} {key : Bool}
  {l : rmpv_misc.node.MpvNodeList} {g z : List Aeneas.Std.U8}
  {fx : Nat → Ptr → Ptr → Agg → Achates.M Unit} {f0 : Nat → Ptr → Achates.M Agg}

/-- The indent of the elements: one more, or -1 for a text on one line. -/
theorem Sim.next_indent {ind : I32} {k : Nat → I32 → Achates.M δ} {K : Nat → δ → Achates.M α}
    (h : ∀ x, Json.Next (i32 ind) (i32 x) → Sim P (fun f => k f x >>= K f) M r) :
    Sim P (fun f => (if decide (ind ≥ (0 : I32)) = true then
      (liftM (SInt.add ind (1 : I32)) : Achates.M I32) >>= k f
      else k f (SInt.ofInt 32 (-1))) >>= K f) M r := by
  have h0 : SInt.toInt (0 : I32) = 0 := rfl
  have h1 : SInt.toInt (1 : I32) = 1 := rfl
  refine Sim.ite_bind (fun hc => ?_) (fun hc => ?_)
  · refine Sim.assoc (Sim.lift sadd_undef fun x hx => h x ?_)
    have h2 : (0 : I32) ≤ ind := of_decide_eq_true hc
    rw [c_sle, BitVec.sle_iff_toInt_le] at h2
    show (i32 x).val = _
    rw [ite_eq_left (show 0 ≤ (i32 ind).val from h2)]
    show x.toInt = ind.toInt + 1
    rw [(sadd_int hx).1, h1]
  · refine h _ ?_
    have h2 : ¬ (0 : I32) ≤ ind := fun h => hc (decide_eq_true h)
    rw [c_sle, BitVec.sle_iff_toInt_le] at h2
    show (i32 _).val = _
    rw [ite_eq_right (show ¬ 0 ≤ (i32 ind).val from h2)]
    decide

/-- A literal that is appended if `c`, and what comes after it. -/
theorem Sim.append_lit_if {c : Prop} [Decidable c] {k : Nat → Unit → Achates.M δ}
    {K : Nat → δ → Achates.M α} (hx : XappendSpec init fx) (h0 : Bstr0Spec f0) (hF : Fixed init p)
    (hL : Loose fr) (h : HeldText init m p q fr t M) {a : Ptr} {l l' : List Aeneas.Std.U8}
    (hc : Literal init a l) (hl : c → l' = l) (hl' : ¬ c → l' = []) (hs : l.length < allocBound)
    (hroom : (t ++ l').length < 2 * allocBound)
    (hf0 : FuelMono fun f => f0 f a) (hfm : ∀ a, FuelMono fun f => fx f .null p a)
    (hk : ∀ M', HeldText init m p q fr (t ++ l') M' → Sim P (fun f => k f () >>= K f) M' r) :
    Sim P (fun f => (if c then f0 f a >>= fun s => fx f .null p s >>= k f else k f ()) >>= K f)
      M r := by
  refine Sim.ite_bind (fun h1 => ?_) (fun h1 => ?_)
  · rw [hl h1] at hroom hk
    exact Sim.assoc (Sim.assoc_next (Sim.append_lit hx h0 hF hL h hc hs hroom hf0 hfm hk))
  · rw [hl' h1, List.append_nil] at hk
    exact hk M h

/-- What the loop holds before the round `n`: the text so far, and what the
elements from `n` on are. -/
def ItemsInv (init : Achates.M Unit) (m : Mem) (p q : Ptr) (fr : List Slot)
    (W : rmpv_misc.node.MpvNode → List Aeneas.Std.U8 → Prop) (key : Bool)
    (l : rmpv_misc.node.MpvNodeList) (g t z : List Aeneas.Std.U8) (b : I32) (M : Mem) (n : Nat) :
    Prop :=
  b = SInt.ofInt 32 (n : Int) ∧ n ≤ l.values.val.length ∧ ∃ t' u, Json.Items W key l g n u ∧
    HeldText init m p q fr t' M ∧ z = t' ++ u ∧ t.length ≤ t'.length

/-- What it leaves. -/
def ItemsEnd (init : Achates.M Unit) (m : Mem) (p q : Ptr) (fr : List Slot)
    (z : List Aeneas.Std.U8) (_ : I32) (M : Mem) (_ : Aeneas.Std.Result γ) : Prop :=
  HeldText init m p q fr z M

/-- The loop over the elements, by its rounds. -/
theorem Sim.write_items (hH : HeldText init m p q fr t M) (hit : Json.Items W key l g 0 w)
    {body : Nat → Unit → I32 → Achates.M (ForInStep I32)} {k : Nat → I32 → Achates.M α}
    (hstop : ∀ M, HeldText init m p q fr (t ++ w) M →
      Sim (Round (ItemsEnd init m p q fr (t ++ w)) (fun _ => r)
        (ItemsInv init m p q fr W key l g t (t ++ w)) (fun i => l.values.val.length - i) 0)
        (fun f => body f () (SInt.ofInt 32 (l.values.val.length : Int))) M r)
    (hbody : ∀ M n t' w1 u (hn : n < l.values.val.length), W l.values.val[n] w1 →
      (key = true → n < l.keys.val.length) → Json.Items W key l g (n + 1) u →
      HeldText init m p q fr t' M → t.length ≤ t'.length →
      t ++ w = t' ++ ((if n = 0 then [] else [44#u8]) ++
        (g ++ (Json.keyText key l n ++ (w1 ++ u)))) →
      Sim (Round (ItemsEnd init m p q fr (t ++ w)) (fun _ => r)
        (ItemsInv init m p q fr W key l g t (t ++ w)) (fun i => l.values.val.length - i)
        (l.values.val.length - n))
        (fun f => body f () (SInt.ofInt 32 (n : Int))) M r)
    (hk : ∀ M b, HeldText init m p q fr (t ++ w) M → Sim P (fun f => k f b) M r) :
    Sim P (fun f => forIn (Fuel.mk f) (0 : I32) (body f) >>= k f) M r := by
  refine Sim.loop_alone (ItemsInv init m p q fr W key l g t (t ++ w))
    (fun i => l.values.val.length - i) (ItemsEnd init m p q fr (t ++ w)) (s := 0)
    ⟨rfl, Nat.zero_le _, t, w, hit, hH, rfl, Nat.le_refl _⟩ ?_ (fun b M' h => hk M' b h)
  rintro _ M1 n ⟨rfl, hn, t', u, hu, hH', hz, ht⟩
  cases hu with
  | done =>
    rw [List.append_nil] at hz
    rw [← hz] at hH'
    rw [Nat.sub_self]
    exact hstop M1 hH'
  | next hlt hw hky hu => exact hbody M1 n t' _ _ hlt hw hky hu hH' ht hz

theorem items_stop {b : Nat} {i : I32} (h : HeldText init m p q fr z M) :
    Round (ItemsEnd init m p q fr z) (fun _ => r) (ItemsInv init m p q fr W key l g t z)
      (fun i => l.values.val.length - i) b (.done i) M r := h

theorem items_next {n : Nat} {t' u : List Aeneas.Std.U8} (hn : n < l.values.val.length)
    (h : HeldText init m p q fr t' M) (hu : Json.Items W key l g (n + 1) u) (hz : z = t' ++ u)
    (ht : t.length ≤ t'.length) :
    Round (ItemsEnd init m p q fr z) (fun _ => r) (ItemsInv init m p q fr W key l g t z)
      (fun i => l.values.val.length - i) (l.values.val.length - n)
      (.yield (SInt.ofInt 32 ((n + 1 : Nat) : Int))) M r :=
  ⟨n + 1, rfl, ⟨rfl, hn, t', u, hu, h, hz, ht⟩, by dsimp only; omega⟩

end

end Equiv
