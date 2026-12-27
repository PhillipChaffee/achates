import Equiv.SimOut
import Equiv.SimPort
import Equiv.Host
import Equiv.ArrayMember
import Equiv.ByValue

/-!
# A local array of 64-bit integers, filled one after the other

`misc/random.c`'s `mp_rand_seed` makes a `struct mp_rand_state`, an array
of four `uint64_t`, in a local, and returns it by value. `wordsS n l` is
the slot of such a local: `n` integers long, the first ones known to be
those of `l`. A store of the next one makes `l` one longer (`St.store_word`),
a callee that fills the whole array gives all of them (`St.words_in`), and
a load of the local gives a value whose members are the integers
(`St.load_words`, `ValueIs`).
-/

namespace Equiv
open Achates

/-- A local array of `n` 64-bit integers, of which the first are `l`. -/
def wordsS (n : Nat) (l : List U64) : Slot := slotS (8 * n) 8 fun d =>
  ∀ i x, l[i]? = some x → Agg.get U64 ⟨d⟩ (8 * i) = .ok x

section
variable {W : Mem → Prop} {m M M' : Mem} {k j n : Nat} {fr : List Slot} {l : List U64}

/-- A callee that wrote nothing but the function's local `j`: what is known
of its bytes after the call is what the callee says. -/
theorem St.call_local [Quiet W m] {sz al : Nat} {Q Q' : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS sz al Q)) (hU : UnchangedIn M M' [(.obj (k + j) 0, sz)])
    (hQ : ∀ blk, M'.blocks[k + j]? = some blk → blk.data.size = sz → Q' blk.data) :
    St W k (fr.set j (slotS sz al Q')) M' := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, hsz', hU'⟩ := unchanged_of_in hlt (by rw [hblk]; exact hsz) hU
  rw [hblk] at he
  refine St.call (m := m) (hS.update hj (f := fun _ => blk') (fun blk0 hb0 => ?_)
    fun blk0 hs0 => ?_) hU'
  · rw [hb] at hb0
    cases hb0
    exact he
  · exact ⟨(congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
      (congrArg Block.align he).trans hal, hsz', hQ _ hb' hsz'⟩

/-- A member of a local that a callee wrote, as the callee's theorem gives
it. -/
theorem field_get {b sz o : Nat} {blk : Block} {x : U64} (hb : M.blocks[b]? = some blk)
    (hsz : blk.data.size = sz) (ho : o + 8 ≤ sz) (h : FieldIs M (.obj b 0) (o : Nat) U64 x) :
    Agg.get U64 ⟨blk.data⟩ o = .ok x := by
  have h1 : ValueIs ⟨bytesAt M b 0 sz⟩ o U64 x := valueIs_field (le_refl _) ho h
  have h2 : bytesAt M b 0 sz = blk.data := by
    simp only [bytesAt, blockOf_eq hb, Int.toNat_zero, Nat.zero_add]
    exact extract_all _ _ hsz
  rw [h2] at h1
  exact h1

/-- The local as a place for a callee to write the array in. -/
theorem St.writable8 {sz al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS sz al Q)) (ha : al = 8) :
    Host.Writable M (.obj (k + j) 0) sz 8 :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by simp) (Or.inr ⟨rfl, by rw [ha]⟩)⟩

/-- A 64-bit integer the function holds in a local, as a callee gets it by
its address. -/
theorem St.field_local {x : U64} (hS : St W k fr M) (hj : fr[j]? = some (valS U64 (some x))) :
    FieldIs M (.obj (k + j) 0) 0 U64 x := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  refine ⟨.obj (k + j) 0, ?_, hS.load_val hj⟩
  exact run_add hb hl (le_refl _) (by simp)

/-- The local after a callee that wrote it. -/
theorem St.val_local [Quiet W m] {x : U64} {v : Option U64} (hS : St W k fr M)
    (hj : fr[j]? = some (valS U64 v)) (hU : UnchangedIn M M' [(.obj (k + j) 0, 8)])
    (hx : FieldIs M' (.obj (k + j) 0) 0 U64 x) : St W k (fr.set j (valS U64 (some x))) M' := by
  refine hS.call_local (sz := 8) (al := 8) hj hU fun blk hb hsz y hy => ?_
  cases hy
  have h := field_get hb hsz (o := 0) (by decide) hx
  rw [agg_get, Nat.zero_add] at h
  rwa [show blk.data.extract 0 (CVal.size U64) = blk.data from extract_all _ _ hsz] at h

/-- The array after a callee that filled it. -/
theorem St.words_in [Quiet W m] {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS (8 * n) 8 Q))
    (hU : UnchangedIn M M' [(.obj (k + j) 0, 8 * n)]) (hn : l.length ≤ n)
    (hx : ∀ i x, l[i]? = some x → FieldIs M' (.obj (k + j) 0) ((8 * i : Nat) : Int) U64 x) :
    St W k (fr.set j (wordsS n l)) M' := by
  refine hS.call_local hj hU fun blk hb hsz i x hi => ?_
  have := (List.getElem?_eq_some_iff.mp hi).1
  exact field_get hb hsz (by omega) (hx i x hi)

/-- The array before anything is stored in it. -/
theorem St.words_nil {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS (8 * n) 8 Q)) : St W k (fr.set j (wordsS n [])) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz, fun _ _ h => by simp at h⟩

/-- `&a[i]`. -/
theorem St.add_word {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS (8 * n) 8 Q)) {i : Int} {i' : Nat} (hi : i = i') (hn : i' ≤ n) :
    (Ptr.add (.obj (k + j) 0) 8 i).run M = .ok (.obj (k + j) ((8 * i' : Nat) : Int), M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  have h := run_add (off := 0) (es := 8) (i := i) hb hl (by omega) (by rw [hsz]; omega)
  rw [h]
  congr 3
  omega

/-- `a[i] = x`, where the first `i` are known. -/
theorem St.store_word {x : U64} (hS : St W k fr M) (hj : fr[j]? = some (wordsS n l)) {o : Int}
    (ho : o = ((8 * l.length : Nat) : Int)) (hl : l.length < n) :
    ∃ M', (Mem.store (.obj (k + j) o) x).run M = .ok ((), M') ∧
      St W k (fr.set j (wordsS n (l ++ [x]))) M' := by
  subst ho
  rw [store_uint]
  refine hS.store hj (by omega) (by rw [CStr.size_encode_uint]; omega)
    (Or.inr ⟨by omega, rfl⟩) ?_
  intro d hd h i y hy
  rw [Int.toNat_natCast, agg_get]
  have hs := CStr.size_encode_uint x
  have h8 : CVal.size U64 = 8 := rfl
  by_cases hi : i < l.length
  · rw [List.getElem?_append_left hi] at hy
    rw [extract_write_other _ _ _ _ _ (Or.inl (by rw [h8]; omega))]
    exact h i y hy
  · have hi' : i = l.length := by
      have := (List.getElem?_eq_some_iff.mp hy).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    subst hi'
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hy
    cases hy
    rw [extract_write_same _ _ _ (CVal.size U64) hs (by rw [hd, h8]; omega)]
    exact CStr.decode_encode_u64 x

/-- The array read whole: its members are the integers. -/
theorem St.load_words {sz : Nat} (hS : St W k fr M) (hj : fr[j]? = some (wordsS n l))
    (hsz : sz = 8 * n) :
    ∃ v, (Mem.loadAgg (.obj (k + j) 0) sz 8).run M = .ok (v, M) ∧
      ∀ i x, l[i]? = some x → ValueIs v (8 * i) U64 x := by
  subst hsz
  obtain ⟨blk, hb, -, -, -, hsz, h⟩ := hS.slots _ _ hj
  refine ⟨⟨blk.data⟩, ?_, h⟩
  rw [s_loadAgg (hS.access hj (le_refl _) (by simp) (Or.inr ⟨rfl, rfl⟩)), blockOf_eq hb]
  rw [Int.toNat_zero, Nat.zero_add, extract_all _ _ hsz]

end

/-! ## The port's array -/

open Aeneas.Std in
/-- The first `i` integers of a Rust array, as C's. -/
def wordsOf {n : Usize} (a : Aeneas.Std.Array Aeneas.Std.U64 n) (i : Nat) : List Achates.U64 :=
  (a.val.take i).map fun x => ⟨x.bv⟩

section
open Aeneas.Std
variable {n : Usize} {a : Aeneas.Std.Array Aeneas.Std.U64 n}

theorem wordsOf_length {i : Nat} (h : i ≤ n.val) : (wordsOf a i).length = i := by
  have := a.property
  simp only [wordsOf, List.length_map, List.length_take]
  omega

/-- The array with its `i`th element replaced holds the first `i` and the
new one. -/
theorem wordsOf_put {i : Nat} (h : i < n.val) (x : Aeneas.Std.U64) :
    wordsOf (put a i x) (i + 1) = wordsOf a i ++ [⟨x.bv⟩] := by
  have ha : i < a.val.length := by rw [a.property]; exact h
  simp only [wordsOf, put_val]
  rw [List.take_add_one, List.take_set_of_le (le_refl _), List.getElem?_set_self ha,
    List.map_append]
  rfl

theorem wordsOf_get {i k : Nat} (hk : k < i) (hi : i ≤ n.val) :
    (wordsOf a i)[k]? = some ⟨(elt a k).bv⟩ := by
  have ha : k < a.val.length := by rw [a.property]; omega
  simp only [wordsOf, List.getElem?_map, List.getElem?_take, hk, if_true,
    List.getElem?_eq_getElem ha, elt, List.getD_eq_getElem?_getD, Option.map_some,
    Option.getD_some]

end

end Equiv
