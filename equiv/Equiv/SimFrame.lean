import Equiv.Sim
import Equiv.Offsets

/-!
# A C function's locals, by what a read of each gives

`Sim` (`Equiv/Sim.lean`) takes one step of a C function at a time and must
know the memory at each. The memory is a variable here, never a term: `St`
says what holds of it.

* A `Slot` is a fact about one block. `aggS v` is a local `struct bstr`
  that holds the value `v`, `bstrS p n` one whose members are `p` and `n`
  as far as each is known, `valS x` a local of a scalar type.
* `St W k fr M`: the function's locals are the blocks from `k` on, and the
  slots `fr` hold of them one by one; `W` holds of the rest of the memory.
* `World D m n` is the `W` of a function that writes none of its caller's
  blocks (`m` is the memory at the call, `n` the number of locals); `D`
  says what the blocks past the locals may be. `Still m n` is the one of a
  function that leaves its caller's memory as it is: what `Unchanged` asks
  once the locals have ended (`St.pop`). The rules for callees and for the
  caller's bytes hold in every world that is `Quiet`.

Each step of the C side on a local has a rule here: which slot it needs,
the value it gives, the slot it leaves. A local is `.obj (k + j) 0` and its
second member `.obj (k + j) 8` in every rule, so a rule applies by
unification alone. A fact about the caller's bytes (`Region m p bs`) is
about `m`, which does not change, so no step has to carry it along.
-/

namespace Equiv
open Achates

/-! ## Slots -/

/-- What a proof knows of one block of memory. -/
abbrev Slot := Block → Prop

/-- A live block of `n` bytes at alignment `al` that the function may
write, whose bytes `Q` holds of. -/
def slotS (n al : Nat) (Q : Array MByte → Prop) : Slot := fun blk =>
  blk.live = true ∧ blk.readonly = false ∧ blk.align = al ∧ blk.data.size = n ∧ Q blk.data

/-- A local of `n` bytes that holds nothing yet. -/
def rawS (n al : Nat) : Slot := slotS n al fun _ => True

/-- A local of 16 bytes that holds the struct value `v`. -/
def aggS (v : Agg) : Slot := slotS 16 8 fun d => d = v.bytes

/-- A local `struct bstr` by its two members, as far as each is known. -/
def bstrS (p : Option Ptr) (n : Option U64) : Slot := slotS 16 8 fun d =>
  (∀ x, p = some x → Agg.get Ptr ⟨d⟩ 0 = .ok x) ∧ (∀ x, n = some x → Agg.get U64 ⟨d⟩ 8 = .ok x)

/-- A local of the scalar type `α`, by its value where it has one. -/
def valS (α : Type) [CVal α] (v : Option α) : Slot :=
  slotS (CVal.size α) (CVal.align α) fun d => ∀ x, v = some x → CVal.decode d = .ok x

/-! ## The state of a function -/

/-- The memory `M` inside a function: `W` holds of it, and the slot `fr[j]`
of its block `k + j`, the function's local `j`. A write into a local, which
changes the bytes of its block and nothing else of it, keeps `W`. -/
structure St (W : Mem → Prop) (k : Nat) (fr : List Slot) (M : Mem) : Prop where
  world : W M
  slots : ∀ (j : Nat) (s : Slot), fr[j]? = some s → ∃ blk, M.blocks[k + j]? = some blk ∧ s blk
  keep : ∀ (M : Mem) (j : Nat) (f : Block → Block), j < fr.length →
    (∀ blk, M.blocks[k + j]? = some blk → { f blk with data := blk.data } = blk) → W M →
    W { M with blocks := M.blocks.modify (k + j) f }

section
variable {W : Mem → Prop} {k : Nat} {fr : List Slot} {M : Mem} {j : Nat} {s s' : Slot}

/-- A write into a local: the others are as they were. -/
theorem St.update (hS : St W k fr M) (hj : fr[j]? = some s) {f : Block → Block}
    (hd : ∀ blk, M.blocks[k + j]? = some blk → { f blk with data := blk.data } = blk)
    (hf : ∀ blk, s blk → s' (f blk)) :
    St W k (fr.set j s') { M with blocks := M.blocks.modify (k + j) f } := by
  have hlt : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨hS.keep _ _ _ hlt hd hS.world, fun i t hi => ?_, fun M' i g h =>
    hS.keep M' i g (by simpa using h)⟩
  rw [List.getElem?_set] at hi
  simp only [Array.getElem?_modify]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left hlt] at hi
    cases hi
    obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    exact ⟨f blk, by rw [ite_eq_left rfl, hb]; rfl, hf blk hs⟩
  · rw [ite_eq_right h] at hi
    obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
    exact ⟨blk, by rw [ite_eq_right (by omega)]; exact hb, hs⟩

/-- Another fact about a local, from what is known of it. -/
theorem St.retype (hS : St W k fr M) (hj : fr[j]? = some s)
    (hs : ∀ blk, M.blocks[k + j]? = some blk → s blk → s' blk) : St W k (fr.set j s') M := by
  have hlt : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨hS.world, fun i t hi => ?_, fun M' i g h => hS.keep M' i g (by simpa using h)⟩
  rw [List.getElem?_set] at hi
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left hlt] at hi
    cases hi
    obtain ⟨blk, hb, h1⟩ := hS.slots j s hj
    exact ⟨blk, hb, hs blk hb h1⟩
  · rw [ite_eq_right h] at hi
    exact hS.slots i t hi

theorem St.access {n al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) {off : Int} {sz a : Nat} {w : Bool} (h0 : 0 ≤ off)
    (h1 : off + sz ≤ n) (ha : a ≤ 1 ∨ (off.toNat % a = 0 ∧ al % a = 0)) :
    AccessOk M (k + j) off sz a w := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, by rw [hsz]; exact h1, fun _ => hro, by rw [hal]; exact ha⟩

theorem St.load {α : Type} [CVal α] {n al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) {off : Int} {x : α} (h0 : 0 ≤ off)
    (h1 : off + CVal.size α ≤ n)
    (ha : CVal.align α ≤ 1 ∨ (off.toNat % CVal.align α = 0 ∧ al % CVal.align α = 0))
    (hx : ∀ d : Array MByte, d.size = n → Q d →
      CVal.decode (d.extract off.toNat (off.toNat + CVal.size α)) = .ok x) :
    (Mem.load α (.obj (k + j) off)).run M = .ok (x, M) := by
  obtain ⟨blk, hb, hl, -, hal, hsz, hQ⟩ := hS.slots _ _ hj
  exact run_load hb hl h0 (by rw [hsz]; exact h1) (by rw [hal]; exact ha) (hx _ hsz hQ)

theorem St.store {n al : Nat} {Q Q' : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) {off : Int} {bs : Array MByte} {a : Nat} (h0 : 0 ≤ off)
    (h1 : off + bs.size ≤ n) (ha : a ≤ 1 ∨ (off.toNat % a = 0 ∧ al % a = 0))
    (hQ : ∀ d : Array MByte, d.size = n → Q d → Q' (write d off.toNat bs)) :
    ∃ M', (Mem.storeBytes (.obj (k + j) off) bs a).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS n al Q')) M' := by
  refine ⟨_, s_storeBytes (hS.access hj h0 h1 ha), ?_⟩
  refine hS.update hj (fun _ _ => rfl) fun blk hs => ?_
  obtain ⟨hl, hro, hal, hsz, h⟩ := hs
  exact ⟨hl, hro, hal, (size_write _ _ _).trans hsz, hQ _ hsz h⟩

/-! ### Members of a `struct bstr` -/

theorem agg_get {α : Type} [CVal α] (d : Array MByte) (off : Nat) :
    Agg.get α ⟨d⟩ off = CVal.decode (d.extract off (off + CVal.size α)) := rfl

theorem get_ptr_store {d : Array MByte} (hd : d.size = 16) {x : Ptr}
    (hx : CVal.decode (CVal.encode x) = .ok x) :
    Agg.get Ptr ⟨write d 0 (CVal.encode x)⟩ 0 = .ok x := by
  rw [agg_get, extract_write_same _ _ _ (CVal.size Ptr) (CStr.size_encode_ptr x)
    (by rw [hd]; exact (by decide : 0 + 8 ≤ 16)), hx]

theorem get_len_store_ptr {d : Array MByte} (x : Ptr) :
    Agg.get U64 ⟨write d 0 (CVal.encode x)⟩ 8 = Agg.get U64 ⟨d⟩ 8 := by
  rw [agg_get, agg_get, extract_write_other _ _ _ _ _ (Or.inr (by rw [CStr.size_encode_ptr]))]

theorem get_ptr_store_len {d : Array MByte} (bs : Array MByte) :
    Agg.get Ptr ⟨write d 8 bs⟩ 0 = Agg.get Ptr ⟨d⟩ 0 := by
  rw [agg_get, agg_get, extract_write_other _ _ _ _ _ (Or.inl (by decide))]

theorem get_len_store {d bs : Array MByte} (hd : d.size = 16) (hs : bs.size = CVal.size U64) :
    Agg.get U64 ⟨write d 8 bs⟩ 8 = CVal.decode bs := by
  rw [agg_get, extract_write_same _ _ _ _ hs (by rw [hd]; exact (by decide : 8 + 8 ≤ 16))]

theorem decode_encode_null : CVal.decode (α := Ptr) (CVal.encode Ptr.null) = .ok .null := rfl

/-! ### The steps on a local -/

/-- The struct value a local holds, by its members. -/
theorem St.open_agg {v : Agg} {p : Ptr} {n : U64} (hS : St W k fr M) (hj : fr[j]? = some (aggS v))
    (hp : Agg.get Ptr v 0 = .ok p) (hn : Agg.get U64 v 8 = .ok n) :
    St W k (fr.set j (bstrS (some p) (some n))) M :=
  hS.retype hj fun blk _ ⟨hl, hro, hal, hsz, h⟩ => by
    have hv : (⟨blk.data⟩ : Agg) = v := congrArg Agg.mk h
    refine ⟨hl, hro, hal, hsz, fun x hx => ?_, fun x hx => ?_⟩
    · cases hx
      exact (congrArg (Agg.get Ptr · 0) hv).trans hp
    · cases hx
      exact (congrArg (Agg.get U64 · 8) hv).trans hn

theorem St.load_ptr {p : Ptr} {n : Option U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS (some p) n)) :
    (Mem.load Ptr (.obj (k + j) 0)).run M = .ok (p, M) :=
  hS.load hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩) fun _ _ h => h.1 p rfl

theorem St.load_len {p : Option Ptr} {n : U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS p (some n))) :
    (Mem.load U64 (.obj (k + j) 8)).run M = .ok (n, M) :=
  hS.load hj (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) fun _ _ h => h.2 n rfl

theorem St.load_ptr_agg {v : Agg} {p : Ptr} (hS : St W k fr M) (hj : fr[j]? = some (aggS v))
    (hp : Agg.get Ptr v 0 = .ok p) : (Mem.load Ptr (.obj (k + j) 0)).run M = .ok (p, M) :=
  hS.load hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩) fun _ _ h => by subst h; exact hp

theorem St.load_len_agg {v : Agg} {n : U64} (hS : St W k fr M) (hj : fr[j]? = some (aggS v))
    (hn : Agg.get U64 v 8 = .ok n) : (Mem.load U64 (.obj (k + j) 8)).run M = .ok (n, M) :=
  hS.load hj (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩) fun _ _ h => by subst h; exact hn

theorem St.load_val {α : Type} [CVal α] {x : α} (hS : St W k fr M)
    (hj : fr[j]? = some (valS α (some x))) :
    (Mem.load α (.obj (k + j) 0)).run M = .ok (x, M) :=
  hS.load hj (le_refl _) (by simp) (Or.inr ⟨Nat.zero_mod _, Nat.mod_self _⟩) fun d hd h => by
    rw [Int.toNat_zero, Nat.zero_add, extract_all d _ hd]
    exact h x rfl

theorem St.loadAgg {v : Agg} (hS : St W k fr M) (hj : fr[j]? = some (aggS v)) :
    (Mem.loadAgg (.obj (k + j) 0) 16 8).run M = .ok (v, M) := by
  obtain ⟨blk, hb, -, -, -, hsz, h⟩ := hS.slots _ _ hj
  rw [s_loadAgg (hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)), blockOf_eq hb]
  rw [show blk.data.extract (0 : Int).toNat ((0 : Int).toNat + 16) = blk.data from
    extract_all _ _ hsz, h]

/-- A local `struct bstr` read whole: a value with those members, which the
local then holds. -/
theorem St.loadAgg_bstr {p : Ptr} {n : U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS (some p) (some n))) :
    ∃ v M', (Mem.loadAgg (.obj (k + j) 0) 16 8).run M = .ok (v, M') ∧
      St W k (fr.set j (aggS v)) M' ∧ v.bytes.size = 16 ∧ Agg.get Ptr v 0 = .ok p ∧
      Agg.get U64 v 8 = .ok n := by
  obtain ⟨blk, hb, -, -, -, hsz, hp, hn⟩ := hS.slots _ _ hj
  have hS' : St W k (fr.set j (aggS ⟨blk.data⟩)) M :=
    hS.retype hj fun blk' hb' ⟨hl, hro, hal, hsz', _⟩ => by
      rw [hb] at hb'
      cases hb'
      exact ⟨hl, hro, hal, hsz', rfl⟩
  refine ⟨⟨blk.data⟩, M, ?_, hS', hsz, hp p rfl, hn n rfl⟩
  refine hS'.loadAgg (j := j) ?_
  rw [List.getElem?_set, ite_eq_left rfl, ite_eq_left (List.getElem?_eq_some_iff.mp hj).1]

theorem St.add8 {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS 16 8 Q)) :
    (Ptr.add (.obj (k + j) 0) 1 8).run M = .ok (.obj (k + j) 8, M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  exact run_add hb hl (by decide) (by rw [hsz]; decide)

theorem St.storeAgg {Q : Array MByte → Prop} {v : Agg} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 16 8 Q)) (hv : v.bytes.size = 16) :
    ∃ M', (Mem.storeAgg (.obj (k + j) 0) v 8).run M = .ok ((), M') ∧
      St W k (fr.set j (aggS v)) M' :=
  hS.store hj (le_refl _) (by rw [hv]; decide) (Or.inr ⟨rfl, rfl⟩) fun d hd _ =>
    Loop.write_all d v.bytes (by rw [hv, hd])

theorem St.store_ptr {p : Option Ptr} {n : Option U64} {x : Ptr} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS p n)) (hx : CVal.decode (CVal.encode x) = .ok x) :
    ∃ M', (Mem.store (.obj (k + j) 0) x).run M = .ok ((), M') ∧
      St W k (fr.set j (bstrS (some x) n)) M' := by
  rw [Equiv.store_ptr]
  refine hS.store hj (le_refl _) (by rw [CStr.size_encode_ptr]; decide) (Or.inr ⟨rfl, rfl⟩) ?_
  rintro d hd ⟨-, hn⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · cases hy
    exact get_ptr_store hd hx
  · exact (get_len_store_ptr x).trans (hn y hy)

theorem St.store_len {p : Option Ptr} {n : Option U64} {x : U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS p n)) :
    ∃ M', (Mem.store (.obj (k + j) 8) x).run M = .ok ((), M') ∧
      St W k (fr.set j (bstrS p (some x))) M' := by
  rw [store_uint]
  refine hS.store hj (by decide) (by rw [CStr.size_encode_uint]; decide) (Or.inr ⟨rfl, rfl⟩) ?_
  rintro d hd ⟨hp, -⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · exact (get_ptr_store_len _).trans (hp y hy)
  · cases hy
    exact (get_len_store hd (CStr.size_encode_uint x)).trans (CStr.decode_encode_u64 x)

theorem St.zero_len {p : Option Ptr} {n : Option U64} (hS : St W k fr M)
    (hj : fr[j]? = some (bstrS p n)) :
    ∃ M', (Mem.zero (.obj (k + j) 8) 8).run M = .ok ((), M') ∧
      St W k (fr.set j (bstrS p (some 0))) M' := by
  refine hS.store hj (by decide) (by simp) (Or.inl (le_refl _)) ?_
  rintro d hd ⟨hp, -⟩
  refine ⟨fun y hy => (get_ptr_store_len _).trans (hp y hy), fun y hy => ?_⟩
  cases hy
  exact (get_len_store hd (by rw [Array.size_replicate]; rfl)).trans rfl

theorem St.undefine {n al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) :
    ∃ M', (Mem.undefine (.obj (k + j) 0) n).run M = .ok ((), M') ∧
      St W k (fr.set j (rawS n al)) M' :=
  hS.store hj (le_refl _) (by simp) (Or.inl (le_refl _)) fun _ _ _ => trivial

/-- A local nothing was stored in yet, as a `struct bstr`. -/
theorem St.raw_bstr {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 16 8 Q)) : St W k (fr.set j (bstrS none none)) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz,
    And.intro (fun _ h => nomatch h) (fun _ h => nomatch h)⟩

/-- Any local as one that holds nothing: a loop's next round does not read
what the last one left there. -/
theorem St.forget {n al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS n al Q)) : St W k (fr.set j (rawS n al)) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz, trivial⟩

/-- A local nothing was stored in yet, as one of a scalar type. -/
theorem St.raw_val (α : Type) [CVal α] {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS (CVal.size α) (CVal.align α) Q)) :
    St W k (fr.set j (valS α none)) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz, fun _ h => by cases h⟩

theorem St.store_val {α : Type} [CVal α] {v : Option α} {x : α} (hS : St W k fr M)
    (hj : fr[j]? = some (valS α v)) (hn : CVal.noBytes x = none)
    (hsz : (CVal.encode x).size = CVal.size α) (hx : CVal.decode (CVal.encode x) = .ok x) :
    ∃ M', (Mem.store (.obj (k + j) 0) x).run M = .ok ((), M') ∧
      St W k (fr.set j (valS α (some x))) M' := by
  have he : Mem.store (.obj (k + j) 0) x =
      Mem.storeBytes (.obj (k + j) 0) (CVal.encode x) (CVal.align α) := by
    unfold Mem.store
    rw [hn]
  rw [he]
  refine hS.store hj (le_refl _) (by rw [hsz]; simp) (Or.inr ⟨Nat.zero_mod _, Nat.mod_self _⟩) ?_
  intro d hd _ y hy
  cases hy
  rw [Int.toNat_zero, Loop.write_all _ _ (by rw [hsz, hd]), hx]

end

/-! ## A function that writes none of its caller's blocks -/

/-- The memory `M` inside a function called at `m`, with `n` locals, that
writes none of its caller's blocks: they are as they were, and `D` holds of
each block past the locals, which the function or its callees made. A dead
block is always such a one. -/
structure World (D : Block → Prop) (m : Mem) (n : Nat) (M : Mem) : Prop where
  size : m.blocks.size + n ≤ M.blocks.size
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  past : ∀ i blk, m.blocks.size + n ≤ i → M.blocks[i]? = some blk → D blk
  dead : ∀ blk, blk.live = false → D blk

/-- The world of a function that leaves its caller's memory as it is: the
blocks past its locals are dead. -/
abbrev Still (m : Mem) (n : Nat) : Mem → Prop := World (fun blk => blk.live = false) m n

section
variable {D : Block → Prop} {m M M' : Mem} {n j : Nat}

theorem World.modify (h : World D m n M) (hj : j < n) (f : Block → Block) :
    World D m n { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine ⟨by simpa only [Array.size_modify] using h.size, fun i hi => ?_, fun i blk hi hb => ?_,
    h.dead⟩
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact h.old i hi
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)] at hb
    exact h.past i blk hi hb

/-- `World` after a callee that leaves its caller's memory as it is. -/
theorem World.trans (h : World D m n M) (hU : Unchanged M M') : World D m n M' := by
  obtain ⟨h1, h2, h3⟩ := hU
  have hold : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [h2 i hi, Array.getElem?_eq_getElem hi]
  refine ⟨Nat.le_trans h.size h1, fun i hi => ?_, fun i blk hi hb => ?_, h.dead⟩
  · rw [hold i (by have := h.size; omega), h.old i hi]
  · by_cases hlt : i < M.blocks.size
    · exact h.past i blk hi ((hold i hlt).symm.trans hb)
    · obtain ⟨hlt', rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      exact h.dead _ (h3 i hlt' (by omega))

end

/-- What a callee and a read of the caller's bytes need of the world `W` of
a function called at `m`: the caller's blocks are as they were at the call,
and a callee that leaves its caller's memory as it is keeps `W`. -/
class Quiet (W : Mem → Prop) (m : outParam Mem) : Prop where
  size : ∀ {M}, W M → m.blocks.size ≤ M.blocks.size
  old : ∀ {M}, W M → ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  call : ∀ {M M'}, W M → Unchanged M M' → W M'

instance {D : Block → Prop} {m : Mem} {n : Nat} : Quiet (World D m n) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.size, fun h => h.old, fun h hU => h.trans hU⟩

/-! ### The locals pushed at the start -/

/-- The memory of a function called at `m` that has made the locals `fr`
and nothing else. -/
structure Begin (m : Mem) (fr : List Slot) (M : Mem) : Prop where
  size : M.blocks.size = m.blocks.size + fr.length
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  slots : ∀ (j : Nat) (s : Slot), fr[j]? = some s →
    ∃ blk, M.blocks[m.blocks.size + j]? = some blk ∧ s blk
  bare : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk →
    blk.parent = none
  /-- No byte of a local has a value yet. -/
  blank : ∀ (i : Nat) (blk : Block), m.blocks.size ≤ i → M.blocks[i]? = some blk →
    ∀ (j : Nat) (x : MByte), blk.data[j]? = some x → x = .undef

theorem Begin.nil (m : Mem) : Begin m [] m :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h => by simp at h, fun i blk hi hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega, fun i blk hi hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega⟩

theorem Begin.alloca {m M : Mem} {fr : List Slot} (h : Begin m fr M) {j : Nat}
    (hj : fr.length = j) {n al : Nat} (hn : n < Mem.allocLimit) :
    ∃ M', (Mem.alloca n al).run M = .ok (.obj (m.blocks.size + j) 0, M') ∧
      Begin m (fr ++ [rawS n al]) M' := by
  subst hj
  refine ⟨_, by rw [s_alloca n al M hn, h.size], ?_, fun i hi => ?_, fun i s hs => ?_,
    fun i blk hi hb => ?_, fun i blk hi hb q x hx => ?_⟩
  · simp only [Array.size_push, List.length_append, List.length_singleton, h.size]
    omega
  · simp only [Array.getElem?_push, h.size, ite_eq_right (show ¬ i = m.blocks.size + fr.length by omega)]
    exact h.old i hi
  · simp only [Array.getElem?_push, h.size]
    by_cases hi : i < fr.length
    · rw [List.getElem?_append_left hi] at hs
      rw [ite_eq_right (by omega)]
      exact h.slots i s hs
    · have hi' : i = fr.length := by
        have := (List.getElem?_eq_some_iff.mp hs).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst hi'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hs
      cases hs
      rw [ite_eq_left rfl]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp, trivial⟩
  · simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      rfl
    · exact h.bare i blk hi hb
  · simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      simp only [Array.getElem?_replicate] at hx
      split at hx
      · exact (Option.some.inj hx).symm
      · cases hx
    · exact h.blank i blk hi hb q x hx

/-- The state of a function that leaves its caller's memory as it is, once
its locals are made. -/
theorem Begin.st {m M : Mem} {fr : List Slot} (h : Begin m fr M) {n : Nat} (hn : fr.length = n) :
    St (Still m n) m.blocks.size fr M := by
  subst hn
  refine ⟨⟨Nat.le_of_eq h.size.symm, h.old, fun i blk hi hb => ?_, fun _ h => h⟩, h.slots,
    fun M' j f hj _ hW => hW.modify hj f⟩
  have := (Array.getElem?_eq_some_iff.mp hb).1
  have := h.size
  omega

/-! ### Callees -/

section
variable {W : Mem → Prop} {m M M' : Mem} {k : Nat} {fr : List Slot} [Quiet W m]

/-- The state after a callee that leaves its caller's memory as it is. -/
theorem St.call {m : Mem} [Quiet W m] (hS : St W k fr M) (hU : Unchanged M M') :
    St W k fr M' := by
  refine ⟨Quiet.call hS.world hU, fun j s hj => ?_, hS.keep⟩
  obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
  exact ⟨blk, Loop.unchanged_get hU hb, hs⟩

/-- The caller's blocks, inside the function. -/
theorem St.old (hS : St W k fr M) (i : Nat) (hi : i < m.blocks.size) :
    M.blocks[i]? = m.blocks[i]? := Quiet.old hS.world i hi

/-- A fact about the caller's bytes, inside the function. -/
theorem St.region (hS : St W k fr M) {p : Ptr} {bs : List Aeneas.Std.U8} (h : Region m p bs) :
    Region M p bs := region_frame h hS.old

theorem St.bstr (hS : St W k fr M) {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m v s) : IsBstr M v s := by
  obtain ⟨hsz, p, hp, hl, hr⟩ := h
  exact ⟨hsz, p, hp, hl, hS.region hr⟩

/-- A region the function's memory holds in a block of the caller's. -/
theorem St.region_back (hS : St W k fr M) {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : Region M (.obj b o) bs) (hb : b < m.blocks.size) : Region m (.obj b o) bs := by
  obtain ⟨_, _, blk, he, hblk, rest⟩ := h
  cases he
  exact ⟨b, o, blk, rfl, by rw [← hS.old b hb]; exact hblk, rest⟩

/-- A view a callee returned that points into the block of an argument, as
a view of the caller's memory. -/
theorem St.view (hS : St W k fr M) {v r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr M r y) (hb : SameBlock [v] r) (hv : IsBstr m v s) : IsBstr m r y := by
  obtain ⟨hsz, p, hp, hl, hr⟩ := h
  obtain ⟨a, ha, b, o, o', hag, hrg⟩ := hb
  obtain rfl : a = v := by simpa using ha
  obtain ⟨-, q, hq, -, hqr⟩ := hv
  obtain rfl : p = .obj b o' := by rw [hp] at hrg; exact Except.ok.inj hrg
  obtain rfl : q = .obj b o := by rw [hq] at hag; exact Except.ok.inj hag
  refine ⟨hsz, _, hp, hl, hS.region_back hr ?_⟩
  obtain ⟨_, _, _, he, hb', -⟩ := hqr
  cases he
  exact (Array.getElem?_eq_some_iff.mp hb').1

end

/-! ### The end -/

/-- The locals of a frame, each by its pointer: what `Mem.popFrame` is
given. -/
def localsOf (k n : Nat) : List Ptr := (List.range n).map fun j => .obj (k + j) 0

theorem localsOf_succ (k n : Nat) : localsOf k (n + 1) = localsOf k n ++ [.obj (k + n) 0] := by
  simp [localsOf, List.range_succ]

theorem run_popFrame (M : Mem) (k n : Nat) :
    ∃ M', (Mem.popFrame (localsOf k n)).run M = .ok ((), M') ∧
      M'.blocks.size = M.blocks.size ∧ ∀ i : Nat, M'.blocks[i]? =
        if k ≤ i ∧ i < k + n then (M.blocks[i]?).map kill else M.blocks[i]? := by
  refine ⟨_, s_popFrame _ _, ?_⟩
  simp only
  induction n with
  | zero => exact ⟨rfl, fun i => by rw [ite_eq_right (by omega)]; rfl⟩
  | succ n ih =>
    rw [localsOf_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Array.size_modify]; exact ih.1, fun i => ?_⟩
    rw [Array.getElem?_modify, ih.2 i]
    by_cases h1 : k + n = i
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k ≤ i ∧ i < k + n
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- The end of a function that left its caller's memory as it is. -/
theorem St.pop {m M : Mem} {n : Nat} {fr : List Slot} (hS : St (Still m n) m.blocks.size fr M) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ Unchanged m M' := by
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  refine ⟨M', hrun, ?_, fun i hi => ?_, fun i hi hk => ?_⟩
  · have := hS.world.size
    omega
  · rw [hget, ite_eq_right (by omega), hS.world.old i hi, Array.getElem?_eq_getElem hi]
  · have hb : M'.blocks[i]? = some M'.blocks[i] := Array.getElem?_eq_getElem hi
    have hg := hget i
    rw [hb] at hg
    by_cases h : m.blocks.size ≤ i ∧ i < m.blocks.size + n
    · rw [ite_eq_left h] at hg
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hg; cases hg
      | some blk =>
        rw [hM] at hg
        simp only [Option.map_some, Option.some.injEq] at hg
        rw [hg]
        rfl
    · rw [ite_eq_right h] at hg
      exact hS.world.past i _ (by omega) hg.symm

/-! ## The function as a body between its locals' start and end -/

section
variable {α γ : Type}

/-- What the body of a function has to leave: the port has returned, and
once the locals `ps` have ended, `R` holds. -/
def Left (ps : List Ptr) (R : α → Mem → γ → Prop) (a : α) (M : Mem) (r : Aeneas.Std.Result γ) :
    Prop := ∃ y, r = .ok y ∧ ∃ M', (Mem.popFrame ps).run M = .ok ((), M') ∧ R a M' y

/-- A function: its body, then the end of its locals. -/
theorem Sim.body {R : α → Mem → γ → Prop} {ps : List Ptr} {c : Nat → M α} {M : Mem}
    {r : Aeneas.Std.Result γ} (h : Sim (Left ps R) c M r) :
    Sim (Ret R) (fun f => c f >>= fun a => Mem.popFrame ps >>= fun _ => (pure a : Achates.M α)) M r := by
  refine Sim.cut h ?_
  rintro a M' ⟨y, hy, M'', hrun, hR⟩
  exact Sim.step hrun (Sim.leaf ⟨y, hy, hR⟩)

/-- The end of a function's body: its locals end, and what it leaves is
what the caller's memory holds. -/
theorem St.left {R : α → Mem → γ → Prop} {m M : Mem} {n : Nat} {fr : List Slot} {ps : List Ptr}
    {a : α} {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Still m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', Unchanged m M' → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hU⟩ := hS.pop
  exact ⟨y, hr, M', hrun, h M' hU⟩

/-- The end of a function with no locals. -/
theorem St.ret {R : α → Mem → γ → Prop} {m M : Mem} {fr : List Slot} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Still m 0) m.blocks.size fr M) (hr : r = .ok y)
    (h : Unchanged m M → R a M y) : Ret R a M r := by
  refine ⟨y, hr, h ⟨hS.world.size, fun i hi => ?_, fun i hi hk => ?_⟩⟩
  · rw [hS.world.old i hi, Array.getElem?_eq_getElem hi]
  · exact hS.world.past i _ hk (Array.getElem?_eq_getElem hi)

end

/-! ## Views of the caller's memory after the function -/

theorem Region.still {m M : Mem} (hU : Unchanged m M) {p : Ptr} {bs : List Aeneas.Std.U8}
    (h : Region m p bs) : Region M p bs :=
  region_frame h fun i hi => by rw [hU.2.1 i hi, Array.getElem?_eq_getElem hi]

theorem IsBstr.still {m M : Mem} (hU : Unchanged m M) {v : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m v s) : IsBstr M v s := by
  obtain ⟨hsz, p, hp, hl, hr⟩ := h
  exact ⟨hsz, p, hp, hl, hr.still hU⟩

end Equiv
