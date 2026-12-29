import Equiv.TreeKey
import Equiv.CallSteps

/-!
# A function that calls the adder of a map

What the templates of the callers of a function that adds a key and an
element to a node's map need (`src/equiv/tree_map_add.rs`):

* `equal_imp`, `equal_fails`: a theorem with more in its result, or with
  any result where the port fails.
* `ownArr_kept`, `ownMap_kept`: a node owns its arrays in a memory that
  keeps every block.
* `bstrOut_view`, `mapGrown_unchanged`: the hypothesis and the result of
  the adder's theorem, across a call that leaves the memory as it was.
* `keyAddC`, `equal_keyAdd`: the function that takes the key as a C
  string, makes a `struct bstr` of it and calls the adder.
-/
open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-! ## Theorems with another result -/

theorem equal_imp {α β : Type} {Q Q' : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (h : ∀ a m' y, r = .ok y → Q a m' y → Q' a m' y)
    (he : Equal Q c m r) : Equal Q' c m r := by
  obtain ⟨n, hn⟩ := he
  refine ⟨n, fun fuel hf => ?_⟩
  rcases hn fuel hf with ⟨a, m', h1, y, h2, h3⟩ | h' | h'
  · exact .inl ⟨a, m', h1, y, h2, h a m' y h2 h3⟩
  · exact .inr (.inl h')
  · exact .inr (.inr h')

/-- Where the port fails, the C side stops, whatever the theorem says of
a result. -/
theorem equal_fails {α β : Type} {Q Q' : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} (hf : ∃ f, r = .fail f) (he : Equal Q c m r) : Equal Q' c m r := by
  refine equal_imp (fun a m' y hy _ => ?_) he
  obtain ⟨f, hf⟩ := hf
  rw [hf] at hy
  exact absurd hy Aeneas.Std.fail_not_ok

/-! ## A memory that keeps every block -/

theorem kept_of_unchanged {m m' : Mem} (h : Unchanged m m') : CStr.Kept m.blocks m'.blocks :=
  fun i hi => by rw [h.2.1 i hi, Array.getElem?_eq_getElem hi]

theorem keptBut_of_kept (X : Nat → Prop) {m m' : Mem} (h : CStr.Kept m.blocks m'.blocks) :
    KeptBut X m m' :=
  fun i blk _ hb =>
    ⟨blk, by rw [h i (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl⟩

theorem kept_get {m m' : Mem} (h : CStr.Kept m.blocks m'.blocks) {b : Nat} {blk : Block}
    (hb : m.blocks[b]? = some blk) : m'.blocks[b]? = some blk := by
  rw [h b (Array.getElem?_eq_some_iff.mp hb).1]; exact hb

theorem taBlk_kept {m m' : Mem} (h : CStr.Kept m.blocks m'.blocks) {b : Nat} (ht : TaBlk m b) :
    TaBlk m' b := by
  obtain ⟨blk, hb, r⟩ := ht
  exact ⟨blk, kept_get h hb, r⟩

theorem apart_kept {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X Y : Nat → Prop}
    {m m' : Mem} {b : Nat} {o : Int} {v : α} {blk : Block} (hk : CStr.Kept m.blocks m'.blocks)
    (hxy : ∀ j, j < m.blocks.size → Y j → X j)
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ o)
    (hn : o + n ≤ blk.data.size) (ha : o.toNat % al = 0) (hal : blk.align % al = 0)
    (h : Apart R n al X m (.obj b o) v) : Apart R n al Y m' (.obj b o) v :=
  h.move (keptBut_of_kept X hk)
    ⟨b, o, blk, b, o, blk, rfl, hb, h0, hn, rfl, kept_get hk hb, hl, h0, hn, ha, hal,
      fun _ _ => rfl⟩
    hxy

theorem arrOf_kept {α : Type} {R : Mem → Ptr → α → Prop} {E : Nat} {X Y : Nat → Prop}
    {m m' : Mem} {bp bl : Nat} {q : Ptr} {xs : List α} (hE : E = 8 ∨ E = 16)
    (hk : CStr.Kept m.blocks m'.blocks) (hxy : ∀ j, j < m.blocks.size → Y j → X j)
    (h : ArrOf R E X m bp bl q xs) : ArrOf R E Y m' bp bl q xs := by
  rcases h with h | ⟨bv, rfl, h1, h2, ht, hsz, helm⟩
  · exact .inl h
  · obtain ⟨blk, hb, hl, -, -, hal⟩ := id ht
    rw [blockOf_eq hb] at hsz
    refine .inr ⟨bv, rfl, h1, h2, taBlk_kept hk ht, by rw [blockOf_eq (kept_get hk hb)]; exact hsz,
      fun i hi => ?_⟩
    have hEi : E * i + E ≤ E * xs.length := by
      have : E * (i + 1) ≤ E * xs.length := Nat.mul_le_mul_left E hi
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    exact apart_kept hk hxy hb hl (Int.natCast_nonneg _) (by omega)
      (by rw [Int.toNat_natCast]; rcases hE with rfl | rfl <;> omega) hal (helm i hi)

/-- A node that owns its two arrays owns them in a memory that keeps
every block. Its elements and keys depend on no block of `Z`, and on none
made since. -/
theorem ownMap_kept {α κ : Type} {Z Z' : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m m' : Mem} {p : Ptr} {xs : List α} {ks : List κ}
    (hk : CStr.Kept m.blocks m'.blocks) (hz : ∀ j, j < m.blocks.size → Z' j → Z j)
    (h : OwnMap Z R K tag m p xs ks) : OwnMap Z' R K tag m' p xs ks := by
  obtain ⟨bp, op, bl, q, k, rfl, hne, htag, hlist, hbl, hnum, hlen, hklen, hvals, hkeys, hdist, hv,
    hkv⟩ := h
  exact ⟨bp, op, bl, q, k, rfl, hne, kept_fieldIs hk htag, kept_fieldIs hk hlist, taBlk_kept hk hbl,
    kept_fieldIs hk hnum, hlen, hklen, kept_fieldIs hk hvals, kept_fieldIs hk hkeys, hdist,
    arrOf_kept (.inr rfl) hk (fun j hj => .imp_left (hz j hj)) hv,
    arrOf_kept (.inl rfl) hk (fun j hj => .imp_left (hz j hj)) hkv⟩

/-- A node that owns its array of elements owns it in a memory that keeps
every block. -/
theorem ownArr_kept {α : Type} {R : Mem → Ptr → α → Prop} {tag : U32} {m m' : Mem} {p : Ptr}
    {xs : List α} (hk : CStr.Kept m.blocks m'.blocks) (h : OwnArr R tag m p xs) :
    OwnArr R tag m' p xs := by
  obtain ⟨bp, op, bl, q, rfl, hne, htag, hlist, hbl, hnum, hlen, hvals, hkeys, hv⟩ := h
  refine ⟨bp, op, bl, q, rfl, hne, kept_fieldIs hk htag, kept_fieldIs hk hlist, taBlk_kept hk hbl,
    kept_fieldIs hk hnum, hlen, kept_fieldIs hk hvals, kept_fieldIs hk hkeys, ?_⟩
  rcases hv with h | ⟨bv, rfl, h1, h2, ht, hsz, helm⟩
  · exact .inl h
  · obtain ⟨blk, hb, hl, -, -, hal⟩ := id ht
    rw [blockOf_eq hb] at hsz
    refine .inr ⟨bv, rfl, h1, h2, taBlk_kept hk ht, by rw [blockOf_eq (kept_get hk hb)]; exact hsz,
      fun i hi => ?_⟩
    exact apart_kept hk (fun _ _ h => h) hb hl (by omega) (by omega) (by omega) hal (helm i hi)

/-! ## The adder's theorem after a call that leaves the memory as it was -/

/-- A `struct bstr` that points into the block of a pointer outside the
map's blocks lies outside them, in a memory that keeps every block. -/
theorem bstrOut_view {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32}
    {m m' : Mem} {p key : Ptr} {a : Agg} {xs : List α} {ks : List κ}
    (hown : OwnMap Z R K tag m p xs ks) (hk : CStr.Kept m.blocks m'.blocks) (hout : MapOut m p key)
    (hb : PtrBlock [key] a) : BstrOut m' p a := by
  obtain ⟨bp, op, bl, q0, k0, rfl, -, -, hlist, -, -, -, -, hvals, hkeys, -⟩ := hown
  obtain ⟨b0, o, o', hmem, hget⟩ := hb
  simp only [List.mem_singleton] at hmem
  subst hmem
  intro s hs l q k b hl hq hkk hsb
  rw [hget] at hs
  cases hs
  obtain rfl := fieldIs_inj (kept_fieldIs hk hlist) hl
  obtain rfl := fieldIs_inj (kept_fieldIs hk hvals) hq
  obtain rfl := fieldIs_inj (kept_fieldIs hk hkeys) hkk
  exact hout _ _ _ b hlist hvals hkeys hsb

/-- What the adder did to the memory a call left as it was, it did to the
memory before that call. -/
theorem mapGrown_unchanged {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop}
    {tag : U32} {m m' m'' : Mem} {p : Ptr} {xs : List α} {ks : List κ}
    (hown : OwnMap Z R K tag m p xs ks) (hu : Unchanged m m') (hg : MapGrown m' m'' p) :
    MapGrown m m'' p := by
  have hk := kept_of_unchanged hu
  obtain ⟨bp, op, bl, q0, k0, rfl, -, -, hlist, hbl, -, -, -, hvals, hkeys, -, hv, hkv⟩ := hown
  intro l q k hl hq hkk
  obtain rfl := fieldIs_inj hlist hl
  obtain rfl := fieldIs_inj hvals hq
  obtain rfl := fieldIs_inj hkeys hkk
  obtain ⟨hsz, hkept, hnew, hwhere⟩ := hg _ _ _ (kept_fieldIs hk hlist) (kept_fieldIs hk hvals)
    (kept_fieldIs hk hkeys)
  have hold : ∀ i, (parentOf (Ptr.obj bl 0) = some i ∨ parentOf q0 = some i ∨
      parentOf k0 = some i) → i < m.blocks.size := by
    have ht : ∀ b, TaBlk m b → b < m.blocks.size := fun b ⟨blk, hb, _⟩ =>
      (Array.getElem?_eq_some_iff.mp hb).1
    rintro i (e | e | e)
    · rw [parentOf_obj] at e; cases e; exact ht _ hbl
    · rcases hv with ⟨rfl, -⟩ | ⟨bv, rfl, -, -, hbv, -⟩
      · cases e
      · rw [parentOf_obj] at e; cases e; exact ht _ hbv
    · rcases hkv with ⟨rfl, -⟩ | ⟨bv, rfl, -, -, hbv, -⟩
      · cases e
      · rw [parentOf_obj] at e; cases e; exact ht _ hbv
  refine ⟨Nat.le_trans hu.1 hsz, (keptOut_of_kept hk).trans hkept (fun _ _ h => h) (fun _ h => h),
    fun i blk hi hb hlive => ?_,
    fun l2 q2 k2 b hl2 hq2 hk2 hb => hwhere l2 q2 k2 b hl2 hq2 hk2 (Nat.lt_of_lt_of_le hb hu.1)⟩
  by_cases hi' : m'.blocks.size ≤ i
  · exact hnew i blk hi' hb hlive
  · have hlt : i < m'.blocks.size := by omega
    have hdead := hu.2.2 i hlt hi
    obtain ⟨blk', hb', e, -⟩ := hkept i _ (fun hx => by have := hold i hx; omega)
      (Array.getElem?_eq_getElem hlt)
    rw [hb'] at hb
    cases hb
    obtain ⟨-, e2, -⟩ := block_but_parent e
    rw [e2] at hlive
    rw [hdead] at hlive
    cases hlive

/-! ## The adder that takes the key as a C string -/

theorem isCStr_ne_null {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m p s) : p ≠ .null := by
  obtain ⟨b, o, blk, rfl, -⟩ := h
  exact fun e => by cases e

/-- A slice that holds the bytes of `s` before its first NUL is no longer
than `s`: what the copy of the key may ask talloc for. -/
theorem cnt_small {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : y.val = Loop.cnt s.val)
    (hs : s.length < allocBound) : y.length < allocBound := by
  have := Loop.cnt_length_le s.val
  simp only [Aeneas.Std.Slice.length, h] at hs ⊢
  omega

/-- The C side of a function that adds an element to a node's map under a
key it takes as a C string: it stops at an `assert` where the key is
NULL, has `cview` make a `struct bstr` of the key and calls the adder
`cadd` with it. The strings and the line are the `assert`'s. -/
def keyAddC (cview : Nat → Ptr → M Agg) (cadd : Nat → Ptr → Agg → I32 → M Ptr) (s1 s2 : Ptr)
    (line : I32) (s3 : Ptr) (fuel : Nat) (dst key : Ptr) (format : I32) : M Ptr := do
  let mut dst_v : Ptr := dst
  let mut key_v : Ptr := key
  let mut format_v : I32 := format
  let mut t1 : Unit := default
  if (key_v != Ptr.null) then
    t1 := ()
  else
    Libc.«__assert_fail» s1 s2 (SInt.toU 32 line) s3
    t1 := ()
  let t2 : Agg ← cview fuel key_v
  let t3 : Ptr ← cadd fuel dst_v t2 format_v
  return t3

/-- A function that takes a key as a C string that is not NULL, makes a
`struct bstr` of it (`cview`, whose theorem is `hview`; it runs the same
at every greater fuel) and calls the adder, whose theorem `hadd` holds in
the memory and for the `struct bstr` the first call left; the port does
the same two steps. -/
theorem equal_keyAdd {γ β : Type} {V : Agg → Mem → γ → Prop} {Q : Ptr → Mem → β → Prop}
    {cview : Nat → Ptr → M Agg} {cadd : Nat → Ptr → Agg → I32 → M Ptr} {m : Mem} {dst key : Ptr}
    {format line : I32} {s1 s2 s3 : Ptr} {rview : Aeneas.Std.Result γ}
    {radd : γ → Aeneas.Std.Result β} {r : Aeneas.Std.Result β}
    (hnn : key ≠ .null) (hmono : FuelMono (fun fuel => cview fuel key))
    (hview : Equal V (fun fuel => cview fuel key) m rview)
    (hadd : ∀ a m' y, rview = .ok y → V a m' y →
      Equal Q (fun fuel => cadd fuel dst a format) m' (radd y))
    (hr : r = rview >>= radd) :
    Equal Q (fun fuel => keyAddC cview cadd s1 s2 line s3 fuel dst key format) m r := by
  subst hr
  obtain ⟨n, hn⟩ := ev_bind_mono (R := Q)
    (f := fun fuel am => (cadd fuel dst am.1 format).run am.2) (g := radd) hmono rfl hview
    (fun a m' y hy hq => hadd a m' y hy hq)
  refine ⟨n, fun fuel hf => ?_⟩
  have e : (keyAddC cview cadd s1 s2 line s3 fuel dst key format).run m =
      ((cview fuel key).run m >>= fun am => (cadd fuel dst am.1 format).run am.2) := by
    unfold keyAddC
    simp only [bne_iff_ne, ne_eq, hnn, not_false_eq_true, ite_true, StateT.run_bind,
      StateT.run_pure, pure_bind]
  show Agree Q ((keyAddC cview cadd s1 s2 line s3 fuel dst key format).run m) _
  rw [e]
  exact hn fuel hf

end Equiv.Tree
