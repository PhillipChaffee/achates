import Equiv.ReadStr
import Equiv.TreeMap

/-!
# A list a reader fills while it reads on

`json.c`'s `read_sub` makes a list with two arrays, reads each element in
place in the first and puts each key's pointer in the second, and grows
both as it goes. Each element was `Stays` when it was read
(`Equiv/Read.lean`): what holds of it depends on its own bytes, on the
text before the cursor and on blocks no later step touches.

* `Stays.step`: a value that stays, moved on to a later memory.
* `Arr`: an array of values that stay.
* `ListAt`: the list, its two arrays, and which blocks the values do not
  depend on (`Own`): those the caller has, a local, the list and the
  arrays themselves.
* The steps on it: a memory that keeps the list's blocks (`ListAt.move`),
  an array grown (`grow_vals`, `grow_keys`), a key put in (`put_key`), an
  element read in place (`put_val`).
* `ListAt.node`: a node that points to the list, for the return.
-/

namespace Equiv.Read
open Achates Equiv.Tree

/-! ## Values that stay, later -/

section
variable {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X Y : Nat → Prop} {b : Nat} {o : Int}
  {k k' : Nat} {m m' M M' : Mem} {p p' : Ptr} {v : α}

theorem keptBut_mono (h : KeptBut X m m') (hxy : ∀ i, i < m.blocks.size → X i → Y i) :
    KeptBut Y m m' :=
  fun i blk hy hb => h i blk (fun hx => hy (hxy i (Array.getElem?_eq_some_iff.mp hb).1 hx)) hb

/-- The first bytes of a range that is the same. -/
theorem sameBytes_le (h : Tree.SameBytes k' al m p m' p') (hk : k ≤ k') :
    Tree.SameBytes k al m p m' p' := by
  obtain ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, by omega, h5, h6, h7, h8, by omega, h10, h11,
    fun i hi => h12 i (by omega)⟩

/-- The text's first bytes, where both memories hold a text at `.obj b o`
and the two begin alike. -/
theorem text_same {s s' : List Aeneas.Std.U8} (h : Region m (.obj b o) (s ++ [⟨0⟩]))
    (h' : Region m' (.obj b o) (s' ++ [⟨0⟩])) (hs : s'.take k = s.take k) (hk : k ≤ s.length)
    (hk' : k ≤ s'.length) : Tree.SameBytes k 1 m (.obj b o) m' (.obj b o) := by
  obtain ⟨b1, o1, blk1, he1, hb1, hl1, h01, hsz1, hd1⟩ := h
  obtain ⟨b2, o2, blk2, he2, hb2, hl2, h02, hsz2, hd2⟩ := h'
  cases he1
  cases he2
  simp only [List.length_append, List.length_singleton] at hsz1 hsz2
  refine ⟨_, _, blk1, _, _, blk2, rfl, hb1, h01, by omega, rfl, hb2, hl2, h02, by omega,
    Nat.mod_one _, Nat.mod_one _, fun i hi => ?_⟩
  rw [hd2 i (by simp; omega), hd1 i (by simp; omega), List.getElem_append_left (by omega),
    List.getElem_append_left (by omega)]
  congr 2
  have h1 : (s'.take k)[i]? = (s.take k)[i]? := by rw [hs]
  rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi,
    List.getElem?_eq_getElem (show i < s'.length by omega),
    List.getElem?_eq_getElem (show i < s.length by omega)] at h1
  exact Option.some.inj h1

/-- A value that stays, in a later memory that kept what it depends on:
it still stays, now whatever happens to the blocks made in between. -/
theorem Stays.step (h : Stays R n al X b o k M p v) (hk : KeptBut X M M')
    (hs : Tree.SameBytes n al M p M' p') (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o))
    (hkk : k ≤ k') (hY : ∀ i, i < M.blocks.size → Y i → X i) : Stays R n al Y b o k' M' p' v :=
  fun m' p2 hk' hs' ht' => h m' p2 (hk.trans hk' hY) (hs.trans hs')
      (ht.trans (sameBytes_le ht' hkk))

/-- What stays is there, in a block that holds it. -/
theorem Stays.now (h : Stays R n al X b o k M p v) (hs : Tree.SameBytes n al M p M p)
    (ht : Tree.SameBytes k 1 M (.obj b o) M (.obj b o)) : R M p v :=
  h M p (keptBut_refl _ _) hs ht

/-- The string `x` is at `q`, and is in every memory that keeps the blocks
not in `X` and the text's first `k` bytes. -/
def Held (X : Nat → Prop) (b : Nat) (o : Int) (k : Nat) (M : Mem) (q : Ptr)
    (x : List Aeneas.Std.U8) : Prop :=
  ∀ M', KeptBut X M M' → Tree.SameBytes k 1 M (.obj b o) M' (.obj b o) → Region M' q (x ++ [⟨0⟩])

theorem Held.step {q : Ptr} {x : List Aeneas.Std.U8} (h : Held X b o k M q x) (hk : KeptBut X M M')
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) (hkk : k ≤ k')
    (hY : ∀ i, i < M.blocks.size → Y i → X i) : Held Y b o k' M' q x :=
  fun M2 hk' ht' => h M2 (hk.trans hk' hY) (ht.trans (sameBytes_le ht' hkk))

/-- The string that a node which stays points to is where it was, for any
later memory: the node's own bytes need not be anywhere. -/
theorem Stays.string {kb : Nat} {x : List Aeneas.Std.U8} {q : Ptr}
    (h : Stays R 16 8 X b o k M (.obj kb 0) v) (hR : ∀ m p, R m p v → CStrField m p 0 x)
    (hf : FieldIs M (.obj kb 0) 0 Ptr q) (ha : AccessOk M kb 0 16 8 true)
    (hT : Tree.SameBytes k 1 M (.obj b o) M (.obj b o)) : Held X b o k M q x := by
  intro M' hk ht
  unfold AccessOk at ha
  split at ha
  swap
  · exact ha.elim
  rename_i blk hb
  obtain ⟨hl, -, hn, -, hal⟩ := ha
  have hal : blk.align % 8 = 0 := by
    rcases hal with h | h
    · omega
    · exact h.2
  have h0 : Region M q (x ++ [⟨0⟩]) := by
    obtain ⟨q', hq', hr⟩ := hR _ _ (h.now (sameBytes_refl hb hl (Int.le_refl _) (by simpa using hn)
      rfl hal) hT)
    rwa [fieldIs_inj hf hq']
  obtain ⟨c, oc, cb, rfl, hcb, -⟩ := id h0
  have hc := (Array.getElem?_eq_some_iff.mp hcb).1
  -- a memory with the node's bytes in a block past all others
  obtain ⟨pad, hpad⟩ : ∃ pad : Array Block, pad = Array.replicate M.blocks.size
    { data := #[], align := 1, live := false, kind := .talloc } := ⟨_, rfl⟩
  have hps : pad.size = M.blocks.size := by rw [hpad]; simp
  let M3 : Mem := { M' with blocks := (M'.blocks ++ pad).push blk }
  have hold : ∀ i, i < M'.blocks.size → M3.blocks[i]? = M'.blocks[i]? := fun i hi => by
    show ((M'.blocks ++ pad).push blk)[i]? = _
    rw [Array.getElem?_push, ite_eq_right (by simp; omega), Array.getElem?_append_left hi]
  have hnew : M3.blocks[M'.blocks.size + M.blocks.size]? = some blk := by
    show ((M'.blocks ++ pad).push blk)[_]? = _
    rw [Array.getElem?_push, ite_eq_left (by simp [hps])]
  have hsame : ∀ i blk', M'.blocks[i]? = some blk' → M3.blocks[i]? = some blk' := fun i blk' h => by
    rw [hold i (Array.getElem?_eq_some_iff.mp h).1]
    exact h
  have hs : Tree.SameBytes 16 8 M (.obj kb 0) M3 (.obj (M'.blocks.size + M.blocks.size) 0) :=
    ⟨_, _, blk, _, _, blk, rfl, hb, Int.le_refl _, by simpa using hn, rfl, hnew, hl, Int.le_refl _,
      by simpa using hn, rfl, hal, fun _ _ => rfl⟩
  have ht3 : Tree.SameBytes k 1 M (.obj b o) M3 (.obj b o) := by
    obtain ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, h4, h5, h6, h7⟩ := ht
    exact ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, h4, h5, hsame _ _ h6, h7⟩
  have hk3 : KeptBut X M M3 := fun i blk' hx hb' => by
    obtain ⟨blk2, h1, h2⟩ := hk i blk' hx hb'
    exact ⟨blk2, hsame _ _ h1, h2⟩
  obtain ⟨q', hq', hr⟩ := hR _ _ (h M3 _ hk3 hs ht3)
  have := fieldIs_inj (Tree.fieldIs_same hs hf (Int.le_refl _) (by decide) (by decide)) hq'
  subst this
  by_cases hlt : c < M'.blocks.size
  · exact region_frame_at hr fun _ => (hold c hlt).symm
  · obtain ⟨c', oc', cb', he, hcb', hlc, -⟩ := hr
    cases he
    have : M3.blocks[c]? = pad[c - M'.blocks.size]? := by
      show ((M'.blocks ++ pad).push blk)[c]? = _
      rw [Array.getElem?_push, ite_eq_right (by simp [hps]; omega),
        Array.getElem?_append_right (by omega)]
    rw [this, hpad] at hcb'
    simp only [Array.getElem?_replicate] at hcb'
    split at hcb'
    · cases hcb'
      cases hlc
    · cases hcb'

end

/-! ## An array of values that stay -/

/-- The array at `q` of the values `xs`, `E` bytes each: NULL for none, or
the start of a talloc allocation made at the block `lo` or after, with at
least their bytes, where each stays. -/
def Arr {α : Type} (R : Mem → Ptr → α → Prop) (E : Nat) (X : Nat → Prop) (b : Nat) (o : Int)
    (k lo : Nat) (M : Mem) (q : Ptr) (xs : List α) : Prop :=
  (q = .null ∧ xs = []) ∨ ∃ c, q = .obj c 0 ∧ lo ≤ c ∧ TaBlk M c ∧
    E * xs.length ≤ (blockOf M c).data.size ∧
    ∀ i (h : i < xs.length), Stays R E 8 X b o k M (.obj c ((E * i : Nat) : Int)) xs[i]

section
variable {α : Type} {R : Mem → Ptr → α → Prop} {E : Nat} {X Y : Nat → Prop} {b : Nat} {o : Int}
  {k k' lo : Nat} {M M' : Mem} {q : Ptr} {xs : List α}

theorem slot_lt {i n E : Nat} (h : i < n) : E * i + E ≤ E * n := by
  have := Nat.mul_le_mul_left E (show i + 1 ≤ n from h)
  rwa [Nat.mul_succ] at this

/-- The bytes of a slot of an array that is kept. -/
theorem slot_same {c i n : Nat} (hE : E % 8 = 0) (hk : ∀ blk, M.blocks[c]? = some blk →
      ∃ blk', M'.blocks[c]? = some blk' ∧ blk'.live = blk.live ∧ blk'.align = blk.align ∧
        blk.data.size = blk'.data.size ∧ ∀ j, j < E * n → blk'.data[j]? = blk.data[j]?)
    (hb : TaBlk M c) (hs : E * n ≤ (blockOf M c).data.size) (hi : i < n) :
    Tree.SameBytes E 8 M (.obj c ((E * i : Nat) : Int)) M' (.obj c ((E * i : Nat) : Int)) := by
  obtain ⟨blk, h1, h2, h3, h4, h5⟩ := hb
  rw [blockOf_eq h1] at hs
  obtain ⟨blk', h1', h2', h3', h4', h5'⟩ := hk blk h1
  have hle := slot_lt (E := E) hi
  have h8 : (E * i) % 8 = 0 := by rw [Nat.mul_mod, hE]; simp
  exact ⟨c, _, blk, c, _, blk', rfl, h1, Int.natCast_nonneg _, by omega, rfl, h1', h2'.trans h2,
    Int.natCast_nonneg _, by omega, by rw [Int.toNat_natCast]; exact h8, by rw [h3']; exact h5,
    fun j hj => h5' _ (by rw [Int.toNat_natCast]; omega)⟩

/-- An array through a step that keeps its bytes. -/
theorem Arr.step (h : Arr R E X b o k lo M q xs) (hE : E % 8 = 0) (hk : KeptBut X M M')
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) (hkk : k ≤ k')
    (hY : ∀ i, i < M.blocks.size → Y i → X i)
    (hq : ∀ c, q = .obj c 0 → ∀ blk, M.blocks[c]? = some blk →
      ∃ blk', M'.blocks[c]? = some blk' ∧
        { blk' with data := blk.data, parent := blk.parent } = blk ∧
        blk'.data.size = blk.data.size ∧
        ∀ j, j < E * xs.length → blk'.data[j]? = blk.data[j]?) :
    Arr R E Y b o k' lo M' q xs := by
  rcases h with h | ⟨c, rfl, hlo, hb, hs, he⟩
  · exact .inl h
  · refine .inr ⟨c, rfl, hlo, ?_, ?_, fun i hi => (he i hi).step hk ?_ ht hkk hY⟩
    · obtain ⟨blk, h1, h2, h3, h4, h5⟩ := hb
      obtain ⟨blk', h1', e, -⟩ := hq c rfl blk h1
      obtain ⟨e1, e2, e3, e4, -⟩ := block_but e
      exact ⟨blk', h1', e1.trans h2, e4.trans h3, e2.trans h4, by rw [e3]; exact h5⟩
    · obtain ⟨blk, h1, -⟩ := id hb
      obtain ⟨blk', h1', -, e, -⟩ := hq c rfl blk h1
      rw [blockOf_eq h1] at hs
      rw [blockOf_eq h1', e]
      exact hs
    · refine slot_same hE (fun blk h1 => ?_) hb hs hi
      obtain ⟨blk', h1', e, h2, h3⟩ := hq c rfl blk h1
      exact ⟨blk', h1', (block_but e).1, (block_but e).2.2.1, h2.symm, h3⟩

/-- What a block that is kept but for its parent says to `Arr.step`. -/
theorem kept_block {X' : Nat → Prop} (hk : KeptBut X' M M') {c : Nat} (hc : ¬ X' c) {n : Nat} :
    ∀ blk, M.blocks[c]? = some blk → ∃ blk', M'.blocks[c]? = some blk' ∧
      { blk' with data := blk.data, parent := blk.parent } = blk ∧
      blk'.data.size = blk.data.size ∧ ∀ j, j < n → blk'.data[j]? = blk.data[j]? := by
  intro blk hb
  obtain ⟨blk', h1, e⟩ := hk c blk hc hb
  have hd := (block_but_parent e).1
  refine ⟨blk', h1, ?_, by rw [hd], fun j _ => by rw [hd]⟩
  rw [← hd]
  exact e

/-- An array that grew. -/
theorem Arr.grow {l b1 : Nat} {off : Int} (h : Arr R E X b o k lo M q xs) (hE : E % 8 = 0)
    (hg : Grew M M' l off E xs.length q b1) (hlo : lo ≤ M.blocks.size)
    (hX : X l ∧ ∀ c, parentOf q = some c → X c)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o))
    (hY : ∀ i, i < M.blocks.size → Y i → X i) : Arr R E Y b o k lo M' (.obj b1 0) xs := by
  have hk : KeptBut X M M' := keptBut_mono hg.kept.keptBut fun i _ h => by
    rcases h with rfl | h
    · exact hX.1
    · exact hX.2 i h
  have hroom := hg.room
  rw [Nat.mul_succ] at hroom
  refine .inr ⟨b1, rfl, ?_, hg.blk, by omega, fun i hi => ?_⟩
  · rcases hg.how with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases h with ⟨h, -⟩ | ⟨c, h, h', -⟩
      · cases h
      · cases h
        exact h'
    · exact hlo
  · rcases h with ⟨-, rfl⟩ | ⟨c, rfl, -, hb, hs, he⟩
    · cases hi
    refine (he i hi).step hk ?_ ht (Nat.le_refl _) hY
    obtain ⟨blk, h1, h2, -, -, h5⟩ := id hb
    rw [blockOf_eq h1] at hs
    have hle := slot_lt (E := E) hi
    have h8 : (E * i) % 8 = 0 := by rw [Nat.mul_mod, hE]; simp
    obtain ⟨blk', h1', h2', -, -, h5'⟩ := hg.blk
    rw [blockOf_eq h1'] at hroom
    refine ⟨c, _, blk, b1, _, blk', rfl, h1, Int.natCast_nonneg _, by omega, rfl, h1', h2',
      Int.natCast_nonneg _, by omega, by rw [Int.toNat_natCast]; exact h8, h5', fun j hj => ?_⟩
    rw [Int.toNat_natCast]
    rcases hg.how with ⟨h, rfl⟩ | ⟨-, h⟩
    · cases h
      rw [h1] at h1'
      cases h1'
      rfl
    · have := h c blk rfl h1 (E * i + j) (by omega) (by omega)
      rwa [blockOf_eq h1'] at this

/-- One more value after the others. -/
theorem Arr.snoc {c : Nat} {x : α} (h : Arr R E X b o k lo M (.obj c 0) xs)
    (hs : E * (xs.length + 1) ≤ (blockOf M c).data.size)
    (hx : Stays R E 8 X b o k M (.obj c ((E * xs.length : Nat) : Int)) x) :
    Arr R E X b o k lo M (.obj c 0) (xs ++ [x]) := by
  rcases h with ⟨h, -⟩ | ⟨c', h, h1, h2, -, he⟩
  · cases h
  cases h
  refine .inr ⟨c, rfl, h1, h2, by simpa using hs, fun i hi => ?_⟩
  by_cases hi' : i < xs.length
  · rw [List.getElem_append_left hi']
    exact he i hi'
  · have : i = xs.length := by simp at hi; omega
    subst this
    simpa using hx

/-- The array as the relation of a tree reads it. -/
theorem Arr.elems (h : Arr R E X b o k lo M q xs) (hE : E % 8 = 0)
    (ht : Tree.SameBytes k 1 M (.obj b o) M (.obj b o)) :
    (q = .null ∧ xs = []) ∨ ∃ c, q = .obj c 0 ∧ ∀ i (hi : i < xs.length),
      (Ptr.add q E (i : Int)).run M = .ok (.obj c ((E * i : Nat) : Int), M) ∧
      R M (.obj c ((E * i : Nat) : Int)) xs[i] := by
  rcases h with h | ⟨c, rfl, -, hb, hs, he⟩
  · exact .inl h
  refine .inr ⟨c, rfl, fun i hi => ⟨?_, (he i hi).now ?_ ht⟩⟩
  · obtain ⟨blk, h1, h2, -⟩ := hb
    rw [blockOf_eq h1] at hs
    have := slot_lt (E := E) hi
    exact run_slot h1 h2 (by omega)
  · exact slot_same hE (fun blk h => ⟨blk, h, rfl, rfl, rfl, fun _ _ => rfl⟩) hb hs hi

end

/-! ## The list -/

/-- The blocks no value of a list depends on: those before `lo`, the
caller's; the local `kb`; the list `l`; and its two arrays. -/
def Own (lo kb l : Nat) (vp kp : Ptr) (j : Nat) : Prop :=
  j < lo ∨ j = kb ∨ j = l ∨ parentOf vp = some j ∨ parentOf kp = some j

/-- The list in block `l`, made since the memory had `lo` blocks: the count
of the values `vs`, the pointers `vp` and `kp` to the two arrays, and the
arrays, of the values and of the keys `ks`. The blocks of the list, of
the arrays and of the local `kb` are four. -/
structure ListAt {α κ : Type} (R : Mem → Ptr → α → Prop) (K : Mem → Ptr → κ → Prop) (M : Mem)
    (lo kb : Nat) (b : Nat) (o : Int) (k l : Nat) (vp kp : Ptr) (vs : List α) (ks : List κ) :
    Prop where
  lo_l : lo ≤ l
  lo_kb : lo ≤ kb
  kb_lt : kb < M.blocks.size
  l_kb : l ≠ kb
  list : TaBlk M l
  size : 24 ≤ (blockOf M l).data.size
  num : FieldIs M (.obj l 0) 0 I32 (SInt.ofInt 32 vs.length)
  vptr : FieldIs M (.obj l 0) 8 Ptr vp
  kptr : FieldIs M (.obj l 0) 16 Ptr kp
  vals : Arr R 16 (Own lo kb l vp kp) b o k lo M vp vs
  keys : Arr K 8 (Own lo kb l vp kp) b o k lo M kp ks
  vne : ∀ c, parentOf vp = some c → c ≠ l ∧ c ≠ kb ∧ parentOf kp ≠ some c
  kne : ∀ c, parentOf kp = some c → c ≠ l ∧ c ≠ kb

section
variable {α κ : Type} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {M M' : Mem}
  {lo kb : Nat} {b : Nat} {o : Int} {k k' l : Nat} {vp kp : Ptr} {vs : List α} {ks : List κ}

theorem Arr.ptr {E : Nat} {X : Nat → Prop} {q : Ptr} {xs : List α}
    (h : Arr R E X b o k lo M q xs) : q = .null ∨ ∃ c, q = .obj c 0 ∧ lo ≤ c ∧ TaBlk M c := by
  rcases h with ⟨h, -⟩ | ⟨c, h, h1, h2, -⟩
  · exact .inl h
  · exact .inr ⟨c, h, h1, h2⟩

/-- Where the list's array may be. -/
theorem ListAt.growable (h : ListAt R K M lo kb b o k l vp kp vs ks) :
    (vp = .null ∨ ∃ c, vp = .obj c 0 ∧ c ≠ l ∧ TaBlk M c) ∧
      (kp = .null ∨ ∃ c, kp = .obj c 0 ∧ c ≠ l ∧ TaBlk M c) := by
  constructor
  · rcases h.vals.ptr with h1 | ⟨c, rfl, -, h2⟩
    · exact .inl h1
    · exact .inr ⟨c, rfl, (h.vne c rfl).1, h2⟩
  · rcases h.keys.ptr with h1 | ⟨c, rfl, -, h2⟩
    · exact .inl h1
    · exact .inr ⟨c, rfl, (h.kne c rfl).1, h2⟩

theorem ListAt.l_lt (h : ListAt R K M lo kb b o k l vp kp vs ks) : l < M.blocks.size := by
  obtain ⟨blk, h1, -⟩ := h.list
  exact (Array.getElem?_eq_some_iff.mp h1).1

theorem taBlk_lt {c : Nat} (h : TaBlk M c) : c < M.blocks.size := by
  obtain ⟨blk, h1, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp h1).1

/-- Every block of `Own` is there. -/
theorem ListAt.own_lt (h : ListAt R K M lo kb b o k l vp kp vs ks) {j : Nat}
    (hj : Own lo kb l vp kp j) : j < M.blocks.size := by
  have h1 := h.l_lt
  have h2 := h.lo_l
  have h3 := h.kb_lt
  rcases hj with hj | hj | hj | hj | hj
  · omega
  · omega
  · omega
  · rcases h.vals.ptr with rfl | ⟨c, rfl, -, hc⟩
    · cases hj
    · cases hj
      exact taBlk_lt hc
  · rcases h.keys.ptr with rfl | ⟨c, rfl, -, hc⟩
    · cases hj
    · cases hj
      exact taBlk_lt hc

theorem size_keptBut {X : Nat → Prop} {c : Nat} (hk : KeptBut X M M') (hx : ¬ X c) (hb : TaBlk M c)
    :
    (blockOf M' c).data.size = (blockOf M c).data.size := by
  obtain ⟨blk, h1, -⟩ := hb
  rw [blockOf_keptBut hk hx h1, blockOf_eq h1]

/-- The list, through a step that keeps every block made since the
memory had `lo` blocks, but for the local's bytes. -/
theorem ListAt.move (h : ListAt R K M lo kb b o k l vp kp vs ks)
    (hk : KeptBut (fun j => j < lo ∨ j = kb) M M') (hs : M.blocks.size ≤ M'.blocks.size)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) (hkk : k ≤ k') :
    ListAt R K M' lo kb b o k' l vp kp vs ks := by
  have hl : ¬ (l < lo ∨ l = kb) := by
    have := h.lo_l
    have := h.l_kb
    omega
  have hO : KeptBut (Own lo kb l vp kp) M M' := keptBut_mono hk fun i _ hi => by
    rcases hi with hi | hi
    · exact .inl hi
    · exact .inr (.inl hi)
  refine
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := Nat.lt_of_lt_of_le h.kb_lt hs, l_kb := h.l_kb
      list := taBlk_keptBut hk hl h.list
      size := by rw [size_keptBut hk hl h.list]; exact h.size
      num := fieldIs_keptBut hk hl h.num
      vptr := fieldIs_keptBut hk hl h.vptr
      kptr := fieldIs_keptBut hk hl h.kptr
      vals := h.vals.step (by decide) hO ht hkk (fun _ _ hi => hi) fun c hc =>
        kept_block hk fun hx => ?_
      keys := h.keys.step (by decide) hO ht hkk (fun _ _ hi => hi) fun c hc =>
        kept_block hk fun hx => ?_
      vne := h.vne, kne := h.kne }
  · subst hc
    have h1 := h.vne c rfl
    rcases h.vals.ptr with h2 | ⟨c', h2, h3, -⟩
    · cases h2
    · cases h2
      omega
  · subst hc
    have h1 := h.kne c rfl
    rcases h.keys.ptr with h2 | ⟨c', h2, h3, -⟩
    · cases h2
    · cases h2
      omega

/-- The local may be written, and may be another. -/
theorem ListAt.text (h : ListAt R K M lo kb b o k l vp kp vs ks) (hM : M.blocks.size ≤
    M'.blocks.size)
    (hk : ∀ i, lo ≤ i → i ≠ kb → i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) (hkk : k ≤ k') :
    ListAt R K M' lo kb b o k' l vp kp vs ks :=
  h.move (fun i blk hi hb => ⟨blk, by
    rw [hk i (by omega) (by omega) (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl⟩) hM ht hkk

theorem own_vals {b1 : Nat} (hhow : (vp = .obj b1 0 ∧ M' = M) ∨ b1 = M.blocks.size) {i : Nat}
    (hi : i < M.blocks.size) (h : Own lo kb l (.obj b1 0) kp i) : Own lo kb l vp kp i := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · cases h
    rcases hhow with ⟨rfl, -⟩ | rfl
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact absurd hi (Nat.lt_irrefl _)
  · exact .inr (.inr (.inr (.inr h)))

theorem own_keys {b1 : Nat} (hhow : (kp = .obj b1 0 ∧ M' = M) ∨ b1 = M.blocks.size) {i : Nat}
    (hi : i < M.blocks.size) (h : Own lo kb l vp (.obj b1 0) i) : Own lo kb l vp kp i := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · cases h
    rcases hhow with ⟨rfl, -⟩ | rfl
    · exact .inr (.inr (.inr (.inr rfl)))
    · exact absurd hi (Nat.lt_irrefl _)

/-- The array of the values after it grew: room for one more. -/
theorem ListAt.grow_vals {b1 : Nat} (h : ListAt R K M lo kb b o k l vp kp vs ks)
    (hg : Grew M M' l 8 16 vs.length vp b1)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) :
    ListAt R K M' lo kb b o k l (.obj b1 0) kp vs ks := by
  have hlo : lo ≤ M.blocks.size := Nat.le_trans h.lo_l (Nat.le_of_lt h.l_lt)
  have hb1 : lo ≤ b1 ∧ b1 ≠ kb ∧ parentOf kp ≠ some b1 := by
    rcases hg.how with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · refine ⟨?_, (h.vne _ rfl).2⟩
      rcases h.vals.ptr with h1 | ⟨c, h1, h2, -⟩
      · cases h1
      · cases h1
        exact h2
    · refine ⟨hlo, fun h1 => ?_, fun h1 => ?_⟩
      · have := h.kb_lt
        omega
      · have := h.own_lt (.inr (.inr (.inr (.inr h1))))
        omega
  have hY : ∀ i, i < M.blocks.size → Own lo kb l (.obj b1 0) kp i → Own lo kb l vp kp i :=
    fun i hi => own_vals (hg.how.imp id And.left) hi
  have hX : Own lo kb l vp kp l ∧ ∀ c, parentOf vp = some c → Own lo kb l vp kp c :=
    ⟨.inr (.inr (.inl rfl)), fun c hc => .inr (.inr (.inr (.inl hc)))⟩
  refine
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := Nat.lt_of_lt_of_le h.kb_lt hg.size_le
      l_kb := h.l_kb, list := hg.list
      size := by rw [hg.size]; exact h.size
      num := hg.flds I32 0 _ (.inl (by decide)) h.num
      vptr := hg.ptr
      kptr := hg.flds Ptr 16 _ (.inr (by decide)) h.kptr
      vals := h.vals.grow (by decide) hg hlo hX ht hY
      keys := h.keys.step (by decide) (keptBut_mono hg.kept.keptBut fun i _ hi => ?_) ht
        (Nat.le_refl _) hY fun c hc => kept_block hg.kept.keptBut fun hx => ?_
      vne := fun c hc => by cases hc; exact ⟨hg.nebl, hb1.2⟩
      kne := h.kne }
  · rcases hi with rfl | hi
    · exact hX.1
    · exact hX.2 i hi
  · subst hc
    rcases hx with hx | hx
    · exact (h.kne c rfl).1 hx
    · exact (h.vne c hx).2.2 rfl

/-- The array of the keys after it grew. -/
theorem ListAt.grow_keys {b1 : Nat} (h : ListAt R K M lo kb b o k l vp kp vs ks)
    (hg : Grew M M' l 16 8 ks.length kp b1)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) :
    ListAt R K M' lo kb b o k l vp (.obj b1 0) vs ks := by
  have hlo : lo ≤ M.blocks.size := Nat.le_trans h.lo_l (Nat.le_of_lt h.l_lt)
  have hb1 : lo ≤ b1 ∧ b1 ≠ kb ∧ parentOf vp ≠ some b1 := by
    rcases hg.how with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · refine ⟨?_, (h.kne _ rfl).2, fun h1 => (h.vne _ h1).2.2 rfl⟩
      rcases h.keys.ptr with h1 | ⟨c, h1, h2, -⟩
      · cases h1
      · cases h1
        exact h2
    · refine ⟨hlo, fun h1 => ?_, fun h1 => ?_⟩
      · have := h.kb_lt
        omega
      · have := h.own_lt (.inr (.inr (.inr (.inl h1))))
        omega
  have hY : ∀ i, i < M.blocks.size → Own lo kb l vp (.obj b1 0) i → Own lo kb l vp kp i :=
    fun i hi => own_keys (hg.how.imp id And.left) hi
  have hX : Own lo kb l vp kp l ∧ ∀ c, parentOf kp = some c → Own lo kb l vp kp c :=
    ⟨.inr (.inr (.inl rfl)), fun c hc => .inr (.inr (.inr (.inr hc)))⟩
  refine
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := Nat.lt_of_lt_of_le h.kb_lt hg.size_le
      l_kb := h.l_kb, list := hg.list
      size := by rw [hg.size]; exact h.size
      num := hg.flds I32 0 _ (.inl (by decide)) h.num
      vptr := hg.flds Ptr 8 _ (.inl (by decide)) h.vptr
      kptr := hg.ptr
      vals := h.vals.step (by decide) (keptBut_mono hg.kept.keptBut fun i _ hi => ?_) ht
        (Nat.le_refl _) hY fun c hc => kept_block hg.kept.keptBut fun hx => ?_
      keys := h.keys.grow (by decide) hg hlo hX ht hY
      vne := fun c hc => ⟨(h.vne c hc).1, (h.vne c hc).2.1, fun h1 => by
        cases h1; exact hb1.2.2 hc⟩
      kne := fun c hc => by cases hc; exact ⟨hg.nebl, hb1.2.1⟩ }
  · rcases hi with rfl | hi
    · exact hX.1
    · exact hX.2 i hi
  · subst hc
    rcases hx with hx | hx
    · exact (h.vne c rfl).1 hx
    · exact (h.vne c rfl).2.2 hx

/-- The text's first bytes in one memory. -/
theorem text_here {s : List Aeneas.Std.U8} (h : Region M (.obj b o) (s ++ [⟨0⟩]))
    (hk : k ≤ s.length) :
    Tree.SameBytes k 1 M (.obj b o) M (.obj b o) := text_same h h rfl hk hk

theorem sameBytes_right {n al : Nat} {p p' : Ptr} (h : Tree.SameBytes n al M p M' p') :
    Tree.SameBytes n al M' p' M' p' := by
  obtain ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨b1, o1, blk1, b1, o1, blk1, h5, h6, h8, h9, h5, h6, h7, h8, h9, h10, h11, fun _ _ => rfl⟩

/-- The text through a write to another block. -/
theorem text_wr {c : Nat} {x : Int} {bs : Array MByte} (ht : Tree.SameBytes k 1 M (.obj b o) M
    (.obj b o))
    (hc : c ≠ b) : Tree.SameBytes k 1 M (.obj b o) (wr M c x bs) (.obj b o) := by
  obtain ⟨b, o, blk, b1, o1, blk1, h1, h2, h3, h4, h5, h6, h7⟩ := ht
  cases h1
  cases h5
  refine ⟨_, _, blk, _, _, blk1, rfl, h2, h3, h4, rfl, ?_, h7⟩
  rw [wr_getElem?, ite_eq_right (fun h => hc h.2)]
  exact h6

/-- The values and their count, stored. -/
theorem ListAt.count {vs' : List α} (h : ListAt R K M lo kb b o k l vp kp vs ks)
    (hv : Arr R 16 (Own lo kb l vp kp) b o k lo M vp vs') (hb : b < lo)
    (ht : Tree.SameBytes k 1 M (.obj b o) M (.obj b o)) :
    (Mem.store (.obj l 0) (SInt.ofInt 32 (vs'.length : Int) : I32)).run M =
        .ok ((), wr M l 0 (CVal.encode (SInt.ofInt 32 (vs'.length : Int) : I32))) ∧
      ListAt R K (wr M l 0 (CVal.encode (SInt.ofInt 32 (vs'.length : Int) : I32))) lo kb b o k l vp
          kp
        vs' ks := by
  obtain ⟨x, hx⟩ : ∃ x : I32, x = SInt.ofInt 32 (vs'.length : Int) := ⟨_, rfl⟩
  rw [← hx]
  have h4 : (CVal.encode x).size = 4 := CStr.size_encode_sint _
  obtain ⟨blk, h1, h2, h3, h5, h6⟩ := id h.list
  have hsz := h.size
  rw [blockOf_eq h1] at hsz
  have hacc : AccessOk M l 0 24 8 true := by
    unfold AccessOk
    rw [h1]
    exact ⟨h2, Int.le_refl _, by omega, fun _ => h5, .inr ⟨rfl, h6⟩⟩
  have hacc4 : AccessOk M l 0 4 4 true := by
    unfold AccessOk
    rw [h1]
    exact ⟨h2, Int.le_refl _, by omega, fun _ => h5, .inr ⟨rfl, by omega⟩⟩
  have hk : KeptBut (fun i => i = l) M (wr M l 0 (CVal.encode x)) :=
    (keptOut_wr (Y := fun _ => False) _ _ _ _).keptBut
  have hO : KeptBut (Own lo kb l vp kp) M (wr M l 0 (CVal.encode x)) :=
    keptBut_mono hk fun i _ hi => .inr (.inr (.inl hi))
  have hl : (wr M l 0 (CVal.encode x)).blocks[l]? =
      some { blk with data := write blk.data 0 (CVal.encode x) } := by
    rw [wr_getElem?, ite_eq_left ⟨Int.le_refl _, rfl⟩, h1]
    rfl
  have hlo := h.lo_l
  have ht' := text_wr (x := 0) (bs := CVal.encode x) ht (show l ≠ b by omega)
  refine ⟨?_,
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := by simpa using h.kb_lt, l_kb := h.l_kb
      list := ⟨_, hl, h2, h3, h5, h6⟩
      size := by rw [blockOf_eq hl]; simpa only [Loop.size_write] using hsz
      num := fieldIs_wr_encode hacc hx rfl (Int.le_refl _) (by decide) (by decide) h4
        (Loop.decode_encode_sint (by decide) x)
      vptr := fieldIs_wr_apart h.vptr (.inr (.inr (by rw [h4]; decide)))
      kptr := fieldIs_wr_apart h.kptr (.inr (.inr (by rw [h4]; decide)))
      vals := hv.step (by decide) hO ht' (Nat.le_refl _) (fun _ _ hi => hi) fun c hc =>
        kept_block hk (by subst hc; exact (h.vne c rfl).1)
      keys := h.keys.step (by decide) hO ht' (Nat.le_refl _) (fun _ _ hi => hi) fun c hc =>
        kept_block hk (by subst hc; exact (h.kne c rfl).1)
      vne := h.vne, kne := h.kne }⟩
  rw [run_store_if _ _ _ _ rfl, ite_eq_left]
  rw [h4]
  exact hacc4

/-- A key: the bytes at the pointer. -/
def KeyAt (m : Mem) (e : Ptr) (x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  CStrField m e 0 x.val

/-- A key's pointer put after the others, for a string that stays
(`Stays.string`). -/
theorem ListAt.put_key {ck : Nat} {ks : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {c : Nat} {oc : Int}
    (h : ListAt R KeyAt M lo kb b o k l vp (.obj ck 0) vs ks)
    (hr : 8 * (ks.length + 1) ≤ (blockOf M ck).data.size) (hb : b < lo)
    (ht : Tree.SameBytes k 1 M (.obj b o) M (.obj b o))
    (hq : Held (Own lo kb l vp (.obj ck 0)) b o k M (.obj c oc) x.val) :
    (Mem.store (.obj ck ((8 * ks.length : Nat) : Int)) (Ptr.obj c oc)).run M =
        .ok ((), wr M ck ((8 * ks.length : Nat) : Int) (CVal.encode (Ptr.obj c oc))) ∧
      ListAt R KeyAt (wr M ck ((8 * ks.length : Nat) : Int) (CVal.encode (Ptr.obj c oc))) lo kb b o
          k l
        vp (.obj ck 0) vs (ks ++ [x]) := by
  have h8 : (CVal.encode (Ptr.obj c oc)).size = 8 := CStr.size_encode_ptr _
  rcases h.keys.ptr with hc | ⟨c', hc, hlo, hck⟩
  · cases hc
  cases hc
  obtain ⟨M', hM'⟩ : ∃ M', M' = wr M ck ((8 * ks.length : Nat) : Int) (CVal.encode (Ptr.obj c oc))
      :=
    ⟨_, rfl⟩
  rw [← hM']
  obtain ⟨blk, h1, h2, h3, h5, h6⟩ := id hck
  rw [blockOf_eq h1] at hr
  have hacc : AccessOk M ck ((8 * ks.length : Nat) : Int) 8 8 true := by
    unfold AccessOk
    rw [h1]
    exact ⟨h2, Int.natCast_nonneg _, by omega, fun _ => h5,
      .inr ⟨by rw [Int.toNat_natCast]; omega, h6⟩⟩
  have hk : KeptBut (fun i => i = ck) M M' :=
    hM' ▸ (keptOut_wr (Y := fun _ => False) _ _ _ _).keptBut
  have hO : KeptBut (Own lo kb l vp (.obj ck 0)) M M' :=
    keptBut_mono hk fun i _ hi => .inr (.inr (.inr (.inr (by rw [hi]; rfl))))
  have hl : M'.blocks[ck]? =
      some { blk with data := write blk.data (8 * ks.length) (CVal.encode (Ptr.obj c oc)) } := by
    rw [hM', wr_getElem?, ite_eq_left ⟨Int.natCast_nonneg _, rfl⟩, h1, Int.toNat_natCast]
    rfl
  have ht' : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o) := hM' ▸ text_wr ht
      (show ck ≠ b by omega)
  have hkeys : Arr KeyAt 8 (Own lo kb l vp (.obj ck 0)) b o k lo M' (.obj ck 0) ks := by
    refine h.keys.step (by decide) hO ht' (Nat.le_refl _) (fun _ _ hi => hi) fun c' hc' blk' hb' =>
        ?_
    cases hc'
    rw [h1] at hb'
    cases hb'
    refine ⟨_, hl, rfl, by simp only [Loop.size_write], fun j hj => ?_⟩
    dsimp only
    rw [Loop.write_get, ite_eq_right (by omega)]
  have hnew : FieldIs M' (.obj ck ((8 * ks.length : Nat) : Int)) 0 Ptr (.obj c oc) :=
    hM' ▸ fieldIs_wr_encode hacc rfl (by omega) (Int.le_refl _) (by decide) (by decide) h8
      (CStr.decode_encode_obj c oc)
  refine ⟨?_,
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := by rw [hM']; simpa using h.kb_lt, l_kb := h.l_kb
      list := taBlk_keptBut hk (Ne.symm (h.kne ck rfl).1) h.list
      size := by rw [size_keptBut hk (Ne.symm (h.kne ck rfl).1) h.list]; exact h.size
      num := fieldIs_keptBut hk (Ne.symm (h.kne ck rfl).1) h.num
      vptr := fieldIs_keptBut hk (Ne.symm (h.kne ck rfl).1) h.vptr
      kptr := fieldIs_keptBut hk (Ne.symm (h.kne ck rfl).1) h.kptr
      vals := h.vals.step (by decide) hO ht' (Nat.le_refl _) (fun _ _ hi => hi) fun c hc =>
        kept_block hk (by subst hc; rintro rfl; exact (h.vne _ rfl).2.2 rfl)
      keys := hkeys.snoc (by rw [blockOf_eq hl]; simpa only [Loop.size_write] using hr)
        fun m' p' hk' hs' hT => ⟨_, Tree.fieldIs_same hs' hnew (by decide) (by decide) (by decide),
          hq m' (hO.trans hk' fun _ _ hi => hi) (ht'.trans hT)⟩
      vne := h.vne, kne := h.kne }⟩
  rw [run_store_if _ _ _ _ rfl, ite_eq_left, hM']
  rw [h8]
  exact hacc

/-- The list, and the value read into the slot after its last one: `hg` is
the frame of the reader, `n` the count so far. -/
theorem ListAt.put_val {cv : Nat} {v : α} {rs : List (Ptr × Nat)}
    (h : ListAt R K M lo kb b o k l (.obj cv 0) kp vs ks)
    (hr : 16 * (vs.length + 1) ≤ (blockOf M cv).data.size) (hg : GrownBy M M' rs)
    (hrs : ∀ i j : Nat, lo ≤ i → (i ≠ cv ∨ j < 16 * vs.length) →
      ∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2)
    (ht : Tree.SameBytes k 1 M (.obj b o) M' (.obj b o)) (hkk : k ≤ k')
    (hv : Stays R 16 8 (fun j => j < M.blocks.size) b o k' M'
      (.obj cv ((16 * vs.length : Nat) : Int)) v) :
    ListAt R K M' lo kb b o k' l (.obj cv 0) kp vs ks ∧
      Arr R 16 (Own lo kb l (.obj cv 0) kp) b o k' lo M' (.obj cv 0) (vs ++ [v]) := by
  have hk : KeptBut (fun j => j < lo ∨ j = cv) M M' := fun i blk hi hb => by
    obtain ⟨blk', h1, h2, h3, h4, -⟩ := hg.2.1 i blk hb
    have hd : blk'.data = blk.data := Array.ext_getElem? fun j =>
      h4 j (hrs i j (by omega) (.inl (by omega)))
    refine ⟨blk', h1, ?_⟩
    rw [← h2]
    simp only [hd]
  have hO : KeptBut (Own lo kb l (.obj cv 0) kp) M M' := keptBut_mono hk fun i _ hi => by
    rcases hi with hi | rfl
    · exact .inl hi
    · exact .inr (.inr (.inr (.inl rfl)))
  have hl : ¬ (l < lo ∨ l = cv) := by
    have := h.lo_l
    have := (h.vne cv rfl).1
    omega
  rcases h.vals.ptr with hc | ⟨c', hc, hlo, hcv⟩
  · cases hc
  cases hc
  have hvb : ∀ c, Ptr.obj cv 0 = .obj c 0 → ∀ blk, M.blocks[c]? = some blk →
      ∃ blk', M'.blocks[c]? = some blk' ∧
        { blk' with data := blk.data, parent := blk.parent } = blk ∧
        blk'.data.size = blk.data.size ∧
        ∀ j, j < 16 * vs.length → blk'.data[j]? = blk.data[j]? := fun c hc blk hb => by
    cases hc
    obtain ⟨blk', h1, h2, h3, h4, -⟩ := hg.2.1 cv blk hb
    exact ⟨blk', h1, h2, h3, fun j hj => h4 j (hrs cv j hlo (.inr hj))⟩
  have hvals : Arr R 16 (Own lo kb l (.obj cv 0) kp) b o k' lo M' (.obj cv 0) vs :=
    h.vals.step (by decide) hO ht hkk (fun _ _ hi => hi) hvb
  have hkeys : Arr K 8 (Own lo kb l (.obj cv 0) kp) b o k' lo M' kp ks := by
    refine h.keys.step (by decide) hO ht hkk (fun _ _ hi => hi) fun c hc => kept_block hk fun hx =>
        ?_
    subst hc
    have h1 := h.vne cv rfl
    rcases h.keys.ptr with h2 | ⟨c', h2, h3, -⟩
    · cases h2
    · cases h2
      rcases hx with hx | rfl
      · omega
      · exact h1.2.2 rfl
  refine ⟨
    { lo_l := h.lo_l, lo_kb := h.lo_kb, kb_lt := Nat.lt_of_lt_of_le h.kb_lt hg.1, l_kb := h.l_kb
      list := taBlk_keptBut hk hl h.list
      size := by rw [size_keptBut hk hl h.list]; exact h.size
      num := fieldIs_keptBut hk hl h.num
      vptr := fieldIs_keptBut hk hl h.vptr
      kptr := fieldIs_keptBut hk hl h.kptr
      vals := hvals, keys := hkeys, vne := h.vne, kne := h.kne },
    hvals.snoc ?_ fun m' p' hk' hs' ht' => hv m' p' (keptBut_mono hk' fun i _ hi => ?_) hs' ht'⟩
  · obtain ⟨blk, h1, -⟩ := id hcv
    obtain ⟨blk', h1', -, h3, -⟩ := hvb cv rfl blk h1
    rw [blockOf_eq h1] at hr
    rw [blockOf_eq h1', h3]
    exact hr
  · exact h.own_lt hi

/-- The list just made: no value, no array. -/
theorem listAt_new {x : Block} (hd : x.data = Array.replicate 24 (.byte 0)) (hal : x.align = 16)
    (hl : x.live = true) (hro : x.readonly = false) (hkd : x.kind = .talloc) (hlo : lo ≤ kb)
        (hkb : kb < M.blocks.size) :
    ListAt R K { M with blocks := M.blocks.push x } lo kb b o k M.blocks.size .null .null [] [] :=
        by
  have hn : ({ M with blocks := M.blocks.push x } : Mem).blocks[M.blocks.size]? = some x :=
    Array.getElem?_push_size
  have hf : ∀ {β : Type} [CVal β] (o : Int) (y : β), 0 ≤ o → o + CVal.size β ≤ 24 →
      (CVal.align β ≤ 1 ∨ (o.toNat % CVal.align β = 0 ∧ 16 % CVal.align β = 0)) →
      CVal.decode (α := β) ((Array.replicate 24 (MByte.byte 0)).extract o.toNat
        (o.toNat + CVal.size β)) = .ok y →
      FieldIs { M with blocks := M.blocks.push x } (.obj M.blocks.size 0) o β y := by
    intro β _ o y h0 h1 h2 h3
    refine fieldIs_push_new M x o y hl h0 ?_ ?_ ?_
    · rw [hd]
      simpa using h1
    · rw [hal]
      exact h2
    · rw [hd]
      exact h3
  exact
    { lo_l := by omega, lo_kb := hlo, kb_lt := by simp; omega, l_kb := by omega
      list := ⟨x, hn, hl, hkd, hro, by rw [hal]⟩
      size := by rw [blockOf_eq hn, hd]; simp
      num := hf 0 _ (by decide) (by decide) (by decide) rfl
      vptr := hf 8 _ (by decide) (by decide) (by decide) rfl
      kptr := hf 16 _ (by decide) (by decide) (by decide) rfl
      vals := .inl ⟨rfl, rfl⟩
      keys := .inl ⟨rfl, rfl⟩
      vne := nofun
      kne := nofun }

end

section
variable {α κ β : Type} {S : Nat → Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {M : Mem}
  {lo kb : Nat} {b : Nat} {o : Int} {k l : Nat} {vp kp : Ptr} {vs : List α} {ks : List κ}

theorem arrayAt_of {γ : Type} {T : Mem → Ptr → γ → Prop} {E n : Nat} {X : Nat → Prop} {q : Ptr}
    {xs : List γ} (h : Arr T E X b o k lo M q xs) (hE : E % 8 = 0) (hn : xs = [] ∨ xs.length = n)
    (ht : Tree.SameBytes k 1 M (.obj b o) M (.obj b o)) (h0 : xs = [] → q = .null) :
    ArrayAt T M q E n xs := by
  rcases h.elems hE ht with h | ⟨c, rfl, h⟩
  · exact .inl h
  rcases hn with rfl | hn
  · cases h0 rfl
  · exact .inr ⟨hn, fun i hi => ⟨_, h i hi⟩⟩

/-- A node that points to the list stays: `Rv` is what the tag, the
pointer and the list say. -/
theorem ListAt.node {Rv : Mem → Ptr → β → Prop} {v : β} {t : U32} {p : Ptr}
    (h : ListAt (Tree.Holds S) K M lo kb b o k l vp kp vs ks)
    (mono : ∀ d d' m p v, d ≤ d' → S d m p v → S d' m p v)
    (h8 : FieldIs M p 8 U32 t) (h0 : FieldIs M p 0 Ptr (.obj l 0))
    (hn : ks = [] ∨ ks.length = vs.length) (hvn : vs = [] → vp = .null) (hkn : ks = [] → kp = .null)
    (hR : ∀ d m p q V Q, FieldIs m p 8 U32 t → FieldIs m p 0 Ptr q →
      FieldIs m q 0 I32 (SInt.ofInt 32 vs.length) → FieldIs m q 8 Ptr V →
      ArrayAt (S d) m V 16 vs.length vs → FieldIs m q 16 Ptr Q → ArrayAt K m Q 8 vs.length ks →
      Rv m p v) :
    Stays Rv 16 8 (fun j => j < lo) b o k M p v := by
  intro m' p' hk hs ht
  have hl : ¬ l < lo := Nat.not_lt.mpr h.lo_l
  have hO : KeptBut (Own lo kb l vp kp) M m' := keptBut_mono hk fun i _ hi => .inl hi
  have hT := sameBytes_right ht
  have hvals : Arr (Tree.Holds S) 16 (Own lo kb l vp kp) b o k lo m' vp vs :=
    h.vals.step (by decide) hO ht (Nat.le_refl _) (fun _ _ hi => hi) fun c hc => kept_block hk fun
        hx => by
      subst hc
      rcases h.vals.ptr with h2 | ⟨c', h2, h3, -⟩
      · cases h2
      · cases h2
        omega
  have hkeys : Arr K 8 (Own lo kb l vp kp) b o k lo m' kp ks :=
    h.keys.step (by decide) hO ht (Nat.le_refl _) (fun _ _ hi => hi) fun c hc => kept_block hk fun
        hx => by
      subst hc
      rcases h.keys.ptr with h2 | ⟨c', h2, h3, -⟩
      · cases h2
      · cases h2
        omega
  obtain ⟨d, hd⟩ : ∃ d, ArrayAt (S d) m' vp 16 vs.length vs := by
    rcases hvals.elems (by decide) hT with h | ⟨c, rfl, he⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨D, hD⟩ := holds_uniform mono (fun i => .obj c ((16 * i : Nat) : Int)) vs
        fun i hi => (he i hi).2
      exact ⟨D, .inr ⟨rfl, fun i hi => ⟨_, (he i hi).1, hD i hi⟩⟩⟩
  exact hR d m' p' _ _ _ (Tree.fieldIs_same hs h8 (by decide) (by decide) (by decide))
    (Tree.fieldIs_same hs h0 (by decide) (by decide) (by decide))
    (fieldIs_keptBut hk hl h.num) (fieldIs_keptBut hk hl h.vptr) hd (fieldIs_keptBut hk hl h.kptr)
    (arrayAt_of hkeys (by decide) hn hT hkn)

end

end Equiv.Read
