import Equiv.Loop
import Equiv.LoopStore
import Equiv.LoopRegion
/-!
A loop whose body calls functions that have frames of their own. What such
a call leaves is not a memory the caller can name: the blocks it found are
as they were, and after them there are dead blocks, as many as the call
made. So the memory inside the loop is known only through `Unchanged m₀ m'`,
where `m₀` is the memory in normal form at the loop's start (the caller's
blocks and the function's locals).

The steps on a local read `m₀`'s block; the callee theorems keep
`Unchanged`, which composes; where the function ends, its locals die and
the whole is `Unchanged` from the caller's memory.
-/
open Achates
namespace Equiv.Loop

theorem unchanged_get {m₀ m' : Mem} (h : Unchanged m₀ m') {b : Nat} {blk : Block}
    (hb : m₀.blocks[b]? = some blk) : m'.blocks[b]? = some blk := by
  have hlt : b < m₀.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  rw [h.2.1 b hlt]
  rw [Array.getElem?_eq_getElem hlt] at hb
  exact hb

theorem unchanged_access {m₀ m' : Mem} (h : Unchanged m₀ m') {b : Nat} {off : Int} {n al : Nat}
    {w : Bool} (ha : AccessOk m₀ b off n al w) : AccessOk m' b off n al w := by
  unfold AccessOk at ha ⊢
  split at ha
  · rename_i blk hb
    rw [unchanged_get h hb]
    exact ha
  · exact ha.elim

theorem unchanged_blockOf {m₀ m' : Mem} (h : Unchanged m₀ m') {b : Nat} {off : Int} {n al : Nat}
    {w : Bool} (ha : AccessOk m₀ b off n al w) : blockOf m' b = blockOf m₀ b := by
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    rw [blockOf_eq hb, blockOf_eq (unchanged_get h hb)]
  · exact ha.elim

/-- A load from a block of `m₀`, in a memory that keeps `m₀`'s blocks. -/
theorem u_load {α : Type} [CVal α] {m₀ m' : Mem} {b : Nat} {off : Int} (h : Unchanged m₀ m')
    (ha : AccessOk m₀ b off (CVal.size α) (CVal.align α) false) :
    (Mem.load α (.obj b off)).run m' =
      match CVal.decode (α := α) ((blockOf m₀ b).data.extract off.toNat (off.toNat + CVal.size α)) with
      | .ok v => .ok (v, m')
      | .error e => .error e := by
  have := s_load (unchanged_access h ha)
  rw [unchanged_blockOf h ha] at this
  exact this

theorem u_loadAgg {m₀ m' : Mem} {b : Nat} {off : Int} {n al : Nat} (h : Unchanged m₀ m')
    (ha : AccessOk m₀ b off n al false) :
    (Mem.loadAgg (.obj b off) n al).run m' =
      .ok (⟨(blockOf m₀ b).data.extract off.toNat (off.toNat + n)⟩, m') := by
  rw [s_loadAgg (unchanged_access h ha), unchanged_blockOf h ha]

theorem u_add {m₀ m' : Mem} {b : Nat} {off : Int} {es : Nat} {i : Int} (h : Unchanged m₀ m')
    (ha : AddOk m₀ b off es i) :
    (Ptr.add (.obj b off) es i).run m' = .ok (.obj b (off + i * es), m') := by
  apply s_add
  unfold AddOk at ha ⊢
  split at ha
  · rename_i blk hb
    rw [unchanged_get h hb]
    exact ha
  · exact ha.elim

/-- The caller's blocks, in a memory that keeps the blocks of one that
kept them. -/
theorem frame_unchanged {m m₀ m' : Mem} (h : Unchanged m₀ m')
    (hf : ∀ i, i < m.blocks.size → m₀.blocks[i]? = m.blocks[i]?) :
    ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]? := by
  intro i hi
  have h0 := hf i hi
  rw [Array.getElem?_eq_getElem hi] at h0
  rw [unchanged_get h h0, Array.getElem?_eq_getElem hi]

/-- Where a function with one local ends: the local dies, and the memory
is the caller's with dead blocks after it. -/
theorem unchanged_pop1 {m m' : Mem} {b0 : Block}
    (h : Unchanged { m with blocks := m.blocks.push b0 } m') :
    Unchanged m { m' with blocks := m'.blocks.modify m.blocks.size kill } := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Array.size_push] at h1 h2 h3
  refine ⟨by simp only [Array.size_modify]; omega, ?_, ?_⟩
  · intro i hi
    have := h2 i (by omega)
    simp only [Array.getElem_push_lt hi] at this
    simp only [Array.getElem?_modify, show ¬ m.blocks.size = i by omega, ↓reduceIte, this]
  · intro i hi hk
    simp only [Array.size_modify] at hi
    show (m'.blocks.modify m.blocks.size kill)[i].live = false
    rw [Array.getElem_modify]
    split
    · rfl
    · exact h3 i hi (by omega)

/-- `unchanged_pop1` for two locals. -/
theorem unchanged_pop2 {m m' : Mem} {b0 b1 : Block}
    (h : Unchanged { m with blocks := (m.blocks.push b0).push b1 } m') :
    Unchanged m
      { m' with blocks := (m'.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill } := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Array.size_push] at h1 h2 h3
  refine ⟨by simp only [Array.size_modify]; omega, ?_, ?_⟩
  · intro i hi
    have := h2 i (by omega)
    simp only [Array.getElem_push_lt (show i < (m.blocks.push b0).size by simp; omega),
      Array.getElem_push_lt hi] at this
    simp only [Array.getElem?_modify, show ¬ m.blocks.size = i by omega,
      show ¬ m.blocks.size + 1 = i by omega, ↓reduceIte, this]
  · intro i hi hk
    simp only [Array.size_modify] at hi
    show ((m'.blocks.modify m.blocks.size kill).modify (m.blocks.size + 1) kill)[i].live = false
    rw [Array.getElem_modify]
    split
    · rfl
    · rw [Array.getElem_modify]
      split
      · rfl
      · exact h3 i hi (by omega)

/-- A `size_t` length passed as an `int`, as the port passes it. -/
theorem i32_toS_len {α : Type} (s : Aeneas.Std.Slice α) :
    Equiv.i32 (UInt.toS 32 (UInt.ofNat 64 s.val.length)) =
      Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len s) := by
  have hlen : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  have hb := (Aeneas.Std.Slice.len s).bv.isLt
  show (⟨(BitVec.ofNat 64 s.val.length).setWidth 32⟩ : Aeneas.Std.I32) =
    ⟨(Aeneas.Std.Slice.len s).bv.setWidth 32⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hlen]
  omega

end Equiv.Loop

namespace Equiv
variable {α α' β β' γ σ δ : Type}

/-- `agree_bind_eq` where the Rust step is the theorem's only after
rewriting its arguments. -/
theorem agree_bind_eqr {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {r r' : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (he : r = r') (h : Agree Q x r')
    (hk : ∀ a m' y, r = .ok y → Q a m' y → Agree R (f (a, m')) (g y)) :
    Agree R (x >>= f) (r >>= g) := by
  subst he
  exact agree_bind_eq h hk

theorem pass_bind_eqr {rf : σ → Aeneas.Std.Result γ} {Inv : β → Mem → σ → Prop}
    {μ : σ → Nat} {Q : β → Mem → γ → Prop} {bound : Nat} {Q' : α → Mem → δ → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (ForInStep β × Mem)}
    {r r' : Aeneas.Std.Result δ} {g : δ → Aeneas.Std.Result γ}
    (he : r = r') (h : Agree Q' x r')
    (hk : ∀ a m' y, r = .ok y → Q' a m' y → Pass rf Inv μ Q bound (f (a, m')) (g y)) :
    Pass rf Inv μ Q bound (x >>= f) (r >>= g) := by
  subst he
  exact pass_bind_eq h hk

/-! ## A callee that has a loop

Its theorem holds from a fuel the caller cannot name before it knows the
callee's arguments, and those come out of the steps before the call. So
the steps before such a call are taken under the caller's own
`∃ n, ∀ fuel ≥ n`, and the caller's bound is chosen at the call: the
callee's, and what the rest of the function needs (`N`). -/

/-- A term the steps must not look into: the right side of the equation
`ev_congr` asks for is not known until the steps on the left side are
done, and no step may close the equation before. -/
@[irreducible] def Hold {α : Type} (x : α) : α := x

theorem hold_rfl {α : Type} (x : α) : x = Hold x := by
  unfold Hold
  rfl

/-- Steps of the C side that do not depend on the Rust side, under the
fuel bound. -/
theorem ev_congr {R : α → Mem → β → Prop} {C C' : Nat → Except Err (α × Mem)}
    {r : Aeneas.Std.Result β} (h : ∀ fuel, C fuel = Hold (C' fuel))
    (h' : ∃ n, ∀ fuel, n ≤ fuel → Agree R (C' fuel) r) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R (C fuel) r := by
  obtain ⟨n, hn⟩ := h'
  exact ⟨n, fun fuel hf => by rw [h fuel, ← hold_rfl]; exact hn fuel hf⟩

/-- A call of a function without a loop, under the fuel bound. -/
theorem ev_bind_any {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop} {c : Nat → M α}
    {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)}
    {r r' : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (hc : ∀ a b, c a = c b) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ a m' y, r = .ok y → Q a m' y →
      ∃ n, ∀ fuel, n ≤ fuel → Agree R (f fuel (a, m')) (g y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) (r >>= g) := by
  subst he
  rcases equal_any_fuel hc h 0 with ⟨a, m', hx, y, rfl, hq⟩ | ⟨e, hx, hu⟩ | ⟨e, hx, he, f', rfl⟩
  · obtain ⟨n, hn⟩ := hk a m' y rfl hq
    refine ⟨n, fun fuel hf => ?_⟩
    rw [hc fuel 0, hx]
    simpa only [except_bind_ok, result_bind_ok] using hn fuel hf
  · exact ⟨0, fun fuel _ => by rw [hc fuel 0, hx]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)⟩
  · exact ⟨0, fun fuel _ => by
      rw [hc fuel 0, hx]; exact Or.inr (Or.inr ⟨e, rfl, he, f', result_bind_fail _ _⟩)⟩

/-- A call of a function with a loop: the caller's bound is the callee's
and `N`, which the rest of the caller needs. -/
theorem ev_bind_fuel {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop} {c : Nat → M α}
    {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)}
    {r r' : Aeneas.Std.Result β} {g : β → Aeneas.Std.Result β'}
    (N : Nat) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ fuel, N ≤ fuel → ∀ a m' y, r = .ok y → Q a m' y →
      Agree R (f fuel (a, m')) (g y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) (r >>= g) := by
  subst he
  obtain ⟨n, hn⟩ := h
  exact ⟨max n N, fun fuel hf =>
    agree_bind_eq (hn fuel (by omega)) (hk fuel (by omega))⟩

/-- `ev_bind_any` where the Rust side ends with the call. -/
theorem ev_bind_any_left {Q : α → Mem → β → Prop} {R : α' → Mem → β → Prop} {c : Nat → M α}
    {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)} {r r' : Aeneas.Std.Result β}
    (hc : ∀ a b, c a = c b) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ a m' y, r = .ok y → Q a m' y →
      ∃ n, ∀ fuel, n ≤ fuel → Agree R (f fuel (a, m')) (.ok y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) r := by
  subst he
  rcases equal_any_fuel hc h 0 with ⟨a, m', hx, y, rfl, hq⟩ | ⟨e, hx, hu⟩ | ⟨e, hx, he, f', rfl⟩
  · obtain ⟨n, hn⟩ := hk a m' y rfl hq
    refine ⟨n, fun fuel hf => ?_⟩
    rw [hc fuel 0, hx]
    simpa only [except_bind_ok] using hn fuel hf
  · exact ⟨0, fun fuel _ => by rw [hc fuel 0, hx]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)⟩
  · exact ⟨0, fun fuel _ => by
      rw [hc fuel 0, hx]; exact Or.inr (Or.inr ⟨e, rfl, he, f', rfl⟩)⟩

/-- `ev_bind_fuel` where the Rust side ends with the call. -/
theorem ev_bind_fuel_left {Q : α → Mem → β → Prop} {R : α' → Mem → β → Prop} {c : Nat → M α}
    {m₁ : Mem} {f : Nat → α × Mem → Except Err (α' × Mem)} {r r' : Aeneas.Std.Result β}
    (N : Nat) (he : r = r') (h : Equal Q c m₁ r')
    (hk : ∀ fuel, N ≤ fuel → ∀ a m' y, r = .ok y → Q a m' y →
      Agree R (f fuel (a, m')) (.ok y)) :
    ∃ n, ∀ fuel, n ≤ fuel → Agree R ((c fuel).run m₁ >>= f fuel) r := by
  subst he
  obtain ⟨n, hn⟩ := h
  refine ⟨max n N, fun fuel hf => ?_⟩
  rcases hn fuel (by omega) with ⟨a, m', hx, y, rfl, hq⟩ | ⟨e, hx, hu⟩ | ⟨e, hx, he, f', rfl⟩
  · rw [hx]
    simpa only [except_bind_ok] using hk fuel (by omega) a m' y rfl hq
  · rw [hx]; exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · rw [hx]; exact Or.inr (Or.inr ⟨e, rfl, he, f', rfl⟩)

end Equiv
