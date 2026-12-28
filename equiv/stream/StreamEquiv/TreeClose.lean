import StreamEquiv.Tree
import StreamEquiv.Closings

/-!
# A stream that has been read can be freed

`free_stream`'s theorem takes a stream and each stream it keeps as
`Chain_free_stream` says: what each one's closing function and `talloc_free`
read of it, and that their talloc trees share no block. `Tree` has all of
that, so what a read or a seek gives back can be freed.
-/

namespace Equiv
open Achates

section
variable {m : Mem} {r r' i j : Nat}

/-- A member holds one value. -/
theorem member_inj {α : Type} [CVal α] {p : Ptr} {k : Int} {x y : α}
    (h1 : FieldIs m p k α x) (h2 : FieldIs m p k α y) : x = y := by
  obtain ⟨q1, a1, l1⟩ := h1
  obtain ⟨q2, a2, l2⟩ := h2
  cases a1.symm.trans a2
  cases l1.symm.trans l2
  rfl

/-- The block `i` is a live talloc allocation. -/
def Tal (m : Mem) (i : Nat) : Prop := ∃ blk, m.blocks[i]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc

/-- The block `i` is a live talloc allocation with no parent. -/
def Root (m : Mem) (i : Nat) : Prop :=
  ∃ blk, m.blocks[i]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.parent = none

theorem Root.tal (h : Root m i) : Tal m i := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h
  exact ⟨blk, h1, h2, h3⟩

/-- What lived in the trees of the blocks a call was handed, and lives after
it, is in the trees of those it left. A block it was handed is a talloc
allocation or has nothing under it. -/
theorem _root_.Equiv.Moved.follow {m m' : Mem} {N N' : List Nat} (hm : Moved m m' N N' Nowhere)
    (hN : ∀ r ∈ N, Tal m r ∨ ∀ i, InTree m r i → i = r) {r i : Nat} (hr : r ∈ N) (h : InTree m r i) (hi : i < m'.blocks.size) (hl : m'.blocks[i].live = true) :
    ∃ r' ∈ N', InTree m' r' i := by
  rcases (hN r hr).symm with h1 | hrt
  · obtain rfl := h1 i h
    by_cases hc : i ∈ N'
    · exact ⟨i, hc, .root⟩
    · rw [hm.lost i hr hc hi] at hl; cases hl
  have key : ∀ i, InTree m r i → Tal m i ∧ ∀ hi : i < m'.blocks.size, m'.blocks[i].live = true → ∃ r' ∈ N', InTree m' r' i := by
    intro i h
    have hin : i ∈ N → ∀ hi : i < m'.blocks.size, m'.blocks[i].live = true → ∃ r' ∈ N', InTree m' r' i := fun hiN hi hl => by
      by_cases hc : i ∈ N'
      · exact ⟨i, hc, .root⟩
      · rw [hm.lost i hiN hc hi] at hl; cases hl
    induction h with
    | root => exact ⟨hrt, hin hr⟩
    | @child i j blk hb hl hk hp h ih =>
      refine ⟨⟨blk, hb, hl, hk⟩, fun hi' hl' => ?_⟩
      by_cases hiN : i ∈ N
      · exact hin hiN hi' hl'
      · obtain ⟨⟨bj, k1, k2, k3⟩, ih⟩ := ih fun hc hi hl => by
          by_cases hc' : j ∈ N'
          · exact ⟨j, hc', .root⟩
          · rw [hm.lost j hc hc' hi] at hl; cases hl
        obtain ⟨hi0, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        obtain ⟨hj0, rfl⟩ := Array.getElem?_eq_some_iff.mp k1
        have hj' := hm.lt hj0
        have hjl : m'.blocks[j].live = true := by
          by_contra hc
          rw [hm.kin i j hi0 hj0 hp hk k2 k3 hi' hj' (by simpa using hc)] at hl'
          cases hl'
        obtain ⟨r', h1, h2⟩ := ih hj' hjl
        exact ⟨r', h1, .child ((hm.same hi0 hiN fun _ h => h).trans hb) hl hk hp h2⟩
  exact (key i h).2 hi hl

theorem InTree.tal (h : InTree m r i) (hr : Root m r) : Tal m i := by
  cases h with
  | root => exact hr.tal
  | child hb hl hk => exact ⟨_, hb, hl, hk⟩

/-- A block is in the tree of one root. -/
theorem InTree.root_eq (h : InTree m r i) (hr : Root m r) (hr' : Root m r') (h' : InTree m r' i) : r = r' := by
  induction h with
  | root =>
    cases h' with
    | root => rfl
    | child hb _ _ hp =>
      obtain ⟨blk, h1, -, -, h2⟩ := hr
      cases h1.symm.trans hb
      rw [h2] at hp
      cases hp
  | child hb _ _ hp _ ih =>
    cases h' with
    | root =>
      obtain ⟨blk, h1, -, -, h2⟩ := hr'
      cases h1.symm.trans hb
      rw [h2] at hp
      cases hp
    | child hb' _ _ hp' h' =>
      cases hb.symm.trans hb'
      cases hp.symm.trans hp'
      exact ih h'

end

namespace StreamGen
open rmpv_stream

section
variable {wd : World} {K : Nat → Prop} {m : Mem} {d b i : Nat} {p pp q : Ptr} {v : stream_h.Stream} {N xs : List Nat}

/-- The block `i` is one no call here frees: it is of `K` (the program's
strings) or freed already, and no live talloc allocation. -/
def Inert (K : Nat → Prop) (m : Mem) (i : Nat) : Prop :=
  (K i ∨ ∃ blk, m.blocks[i]? = some blk ∧ blk.live = false) ∧ ¬ Tal m i

/-- What closing the stream in the block `b` may read: its talloc tree, what
no call here frees, and the context it frees, in `xs`. -/
def OwnOf (K : Nat → Prop) (m : Mem) (b : Nat) (xs : List Nat) (i : Nat) : Prop :=
  InTree m b i ∨ Inert K m i ∨ i ∈ xs

theorem Clan.is_root (h : Clan m b v q pp) (hs : StructAt m b 224) : Root m b := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h.root
  obtain ⟨blk', h1', -, -, -, -, h4⟩ := hs
  cases h1.symm.trans h1'
  exact ⟨blk, h1, h2, h4, h3⟩

theorem HeldBy.under {c : Nat} (h : HeldBy m (.obj c 0) i) (hc : InTree m b c) : InTree m b i ∨ ¬ Tal m i := by
  by_cases ht : Tal m i
  · obtain ⟨blk, h1, h2⟩ := h
    obtain ⟨blk', h1', h3, h4⟩ := ht
    cases h1.symm.trans h1'
    obtain ⟨_, _, he, h5⟩ := h2 h3 h4
    cases he
    exact .inl (.child h1 h3 h4 h5 hc)
  · exact .inr ht

/-- A block right under the struct is in its tree, or freed. -/
theorem Kid.inert (h : Kid m b i) : InTree m b i ∨ Inert K m i := by
  obtain ⟨blk, h1, h2⟩ := h
  by_cases hl : blk.live = true
  · exact .inl (.child h1 hl (h2 hl).1 (h2 hl).2 .root)
  · refine .inr ⟨.inr ⟨blk, h1, by simpa using hl⟩, fun ⟨x, g1, g2, _⟩ => ?_⟩
    cases h1.symm.trans g1
    exact hl g2

/-- A live block right under the struct is in its tree. -/
theorem Kid.under {n : Nat} (h : Kid m b i) (hs : StructAt m i n) : InTree m b i := by
  obtain ⟨blk, h1, h2, -, -, -, h3⟩ := hs
  exact ((h.held 0).under .root).resolve_right fun hn => hn ⟨blk, h1, h2, h3⟩

theorem StrIn.field {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m p o s) : CStrField m p o s := by
  obtain ⟨b, i, h1, h2, -⟩ := h
  exact ⟨_, h1, h2⟩

theorem OptStrIn.field {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m p o s) :
    OptCStrField m p o s := by
  cases s with
  | none => exact h
  | some s => exact StrIn.field h

/-- A text's bytes are none of a block that is not the stream's own. -/
theorem StrIn.off {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m (.obj b 0) o s) (hi : ¬ OwnOf K m b xs i)
    (n : Nat) (o' : Int) (k : Nat) : FieldApart m (.obj b 0) o n (.obj i o') k := by
  obtain ⟨c, j, h1, -, hK, h2⟩ := h
  intro r hr
  obtain rfl := member_inj hr h1
  exact .inl fun hc => hi (hc ▸ (h2.under .root).imp_right fun hn => .inl ⟨.inl hK, hn⟩)

theorem OptStrIn.off {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m (.obj b 0) o s)
    (hi : ¬ OwnOf K m b xs i) (n : Nat) (o' : Int) (k : Nat) : FieldApart m (.obj b 0) o n (.obj i o') k := by
  cases s with
  | none =>
    intro r hr
    obtain rfl := member_inj hr h
    trivial
  | some s => exact StrIn.off h hi n o' k

/-- Nor are they the struct's, or the ring's: both are no blocks of `K`. -/
theorem StrIn.apart {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m p o s) (hi : ¬ K i)
    (n : Nat) (o' : Int) (k : Nat) : FieldApart m p o n (.obj i o') k := by
  obtain ⟨c, j, h1, -, h2, -⟩ := h
  intro r hr
  obtain rfl := member_inj hr h1
  exact .inl fun hc => hi (hc ▸ h2)

theorem OptStrIn.apart {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m p o s)
    (hi : ¬ K i) (n : Nat) (o' : Int) (k : Nat) : FieldApart m p o n (.obj i o') k := by
  cases s with
  | none =>
    intro r hr
    obtain rfl := member_inj hr h
    trivial
  | some s => exact StrIn.apart h hi n o' k

theorem apart_ring {o : Int} {n k r : Nat} (h : FieldApart m p o n (.obj r 0) k) (hq : FieldIs m p 216 Ptr (.obj r 0)) :
    RingApart m p o n 216 k := by
  intro x y hx hy
  obtain rfl := member_inj hy hq
  exact h x hx

/-- What `free_stream` takes of the stream itself. -/
theorem At.closes {r : Nat} (h : At wd.names K m b v (numsOf v) (.obj r 0) pp)
    (hR : Ring m r v.buffer.val v.buf_end.val v.buffer_mask.val) (hb : ¬ K b) (hr : ¬ K r) (hbr : b ≠ r)
    (hrt : InTree m b r) (hpt : ∀ c j, pp = .obj c j → InTree m b c ∨ Inert K m c ∨ c ∈ xs)
    (haes : ∀ w, v.priv_ = .AesCtr w → ∃ a, FieldIs m pp 8 Ptr a ∧ Equiv.Outside a)
    (hcb : v.close = .CbClose → Backend_stream_cb wd.cbs m (.obj b 0) v)
    (hfile : v.close = .FileClose → Backend_stream_file m (.obj b 0) v)
    (hctx : ∀ x ∈ xs, CtxAt m x)
    (hlavf : v.close = .LavfCloseF → ∃ c, xs = [c] ∧ FieldIs m (.obj b 0) 80 Ptr (.obj c 0) ∧
      Backend_stream_lavf wd.names m (.obj b 0) v)
    (hxs : v.close ≠ .LavfCloseF → xs = []) :
    Closes_stream wd.names wd.cbs m b v (OwnOf K m b xs) xs := by
  have hC := h.clan
  have hroot := hC.is_root h.struct
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, b1, b2, b3, b4, b5,
    b6, b7, b8, b9, b10, h16, -⟩, ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, hq, hp, ha, -⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, n1, n2, h7, h8, h9.field, h10.field, h11.field, h12.field, h13.field,
      h14.field, h15.field, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, n3, n4, h16, n5, n6, n7, n8, r, hq, hR.1⟩,
    ?_, fun i hi o k => ?_, ⟨hroot.tal, fun i j bi bj hi hj hbi hbj di dj => ?_, fun i blk e hi hbi he => ?_⟩,
    fun i hi => .inl hi, fun x hx => ?_, hctx, hcb, hfile, hlavf, hxs⟩
  · exact ⟨h9.apart hb _ _ _, h10.apart hb _ _ _, h11.apart hb _ _ _, h12.apart hb _ _ _, h13.apart hb _ _ _,
      h14.apart hb _ _ _, h15.apart hb _ _ _,
      fun x hx => by obtain rfl := member_inj hx hq; exact .inl (Ne.symm hbr),
      apart_ring (h9.apart hr _ _ _) hq, apart_ring (h10.apart hr _ _ _) hq, apart_ring (h11.apart hr _ _ _) hq,
      apart_ring (h12.apart hr _ _ _) hq, apart_ring (h13.apart hr _ _ _) hq, apart_ring (h14.apart hr _ _ _) hq,
      apart_ring (h15.apart hr _ _ _) hq⟩
  · exact ⟨.inl fun hc => hi (hc ▸ .inl .root), h9.off hi _ _ _, h10.off hi _ _ _, h11.off hi _ _ _,
      h12.off hi _ _ _, h13.off hi _ _ _, h14.off hi _ _ _, h15.off hi _ _ _,
      fun x hx => by
        obtain rfl := member_inj hx hq
        exact .inl fun hc => hi (hc ▸ .inl hrt)⟩
  · obtain ⟨e1, he1⟩ := Option.isSome_iff_exists.mp di
    obtain ⟨e2, he2⟩ := Option.isSome_iff_exists.mp dj
    have k1 := (hC.heirs i bi e1 hi hbi he1).2.1
    have k2 := (hC.heirs j bj e2 hj hbj he2).2.1
    cases k1.symm.trans k2
    rfl
  · obtain ⟨k1, k2, w, k3⟩ := hC.heirs i blk e hi hbi he
    refine ⟨fun hc => ?_, k1, ?_⟩
    · subst hc
      obtain ⟨x, g1, -, -, g2⟩ := hC.root
      cases g1.symm.trans hbi
      rw [g2] at he
      cases he
    · obtain ⟨a, g1, g2⟩ := haes w k3
      exact ⟨a, k2 ▸ g1, g2⟩
  · obtain rfl := member_inj hx hp
    exact hpt

/-- What `free_stream` may read of the streams with the roots `rs`. -/
def UsOf (K : Nat → Prop) (m : Mem) (rs : List Nat) (i : Nat) : Prop := (∃ r ∈ rs, InTree m r i) ∨ Inert K m i

/-- A stream and those it keeps, as `free_stream` takes them, and what it
frees: the roots of their talloc trees, and the open contexts. Every live
block of `N` that is a talloc allocation or a context is in one of them. -/
def Closable (wd : World) (K : Nat → Prop) (m : Mem) (p : Ptr) (v : stream_h.Stream) (N rs : List Nat) : Prop :=
  (∀ r ∈ rs, r ∈ N ∧ (Root m r ∨ CtxAt m r)) ∧ (∀ i ∈ N, Tal m i ∨ CtxAt m i → ∃ r ∈ rs, InTree m r i) ∧
    Wraps (Closes_stream wd.names wd.cbs) Kept_stream m p v rs (UsOf K m rs)

theorem _root_.Equiv.CtxAt.not_tal (h : CtxAt m i) : ¬ Tal m i := by
  obtain ⟨⟨x, h1, -, h2, -⟩, -⟩ := h
  rintro ⟨y, h1', -, h3⟩
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  rw [h2.1] at h3; cases h3

/-- A block is in the tree of one of the blocks a call frees. -/
theorem freed_unique {r r' : Nat} (hr : Root m r ∨ CtxAt m r) (hr' : Root m r' ∨ CtxAt m r') (h : InTree m r i)
    (h' : InTree m r' i) : r = r' := by
  rcases hr with hr | hr <;> rcases hr' with hr' | hr'
  · exact h.root_eq hr hr' h'
  · obtain rfl := hr'.alone h'; exact absurd (h.tal hr) hr'.not_tal
  · obtain rfl := hr.alone h; exact absurd (h'.tal hr') hr.not_tal
  · exact (hr.alone h).symm.trans (hr'.alone h')

/-- A stream, from those its record keeps, and the context it frees. -/
theorem Closable.wrap {r : Nat} {P : List Nat} {ks : List (Ptr × stream_h.Stream)} {Ns : Nat → List Nat}
    (hn : Closes_stream wd.names wd.cbs m b v (OwnOf K m b xs) xs) (hroot : Root m b)
    (hk : Kept_stream m (OwnOf K m b xs) (.obj b 0) v ks) (hr : InTree m b r)
    (hks : ∀ k (h : k < ks.length), ∃ rs, Closable wd K m ks[k].1 ks[k].2 (Ns k) rs)
    (hN : ∀ k, k < ks.length → ∀ i ∈ Ns k, i ∈ P)
    (hxs : ∀ x ∈ xs, x ∈ P ∧ CtxAt m x ∧ ∀ k, k < ks.length → x ∉ Ns k)
    (hP : ∀ i ∈ P, InTree m b i ∨ i ∈ xs ∨ ∃ k, k < ks.length ∧ i ∈ Ns k)
    (hb : b ∉ P) (hKP : ∀ i ∈ P, ¬ K i) (hdis : ∀ j k, j < ks.length → k < ks.length → j ≠ k → ∀ i ∈ Ns j, i ∉ Ns k) :
    ∃ rs, Closable wd K m (.obj b 0) v (b :: r :: P) rs := by
  classical
  let rss : Nat → List Nat := fun k => if h : k < ks.length then (hks k h).choose else []
  have hrss : ∀ k (h : k < ks.length), Closable wd K m ks[k].1 ks[k].2 (Ns k) (rss k) := fun k h => by
    simp only [rss, h, dif_pos]
    exact (hks k h).choose_spec
  -- what is in the tree of a block a kept stream's close frees is not inert
  have hout : ∀ {x i}, x ∈ P → Root m x ∨ CtxAt m x → InTree m x i → ¬ Inert K m i := by
    intro x i hx hR hxi hK
    rcases hR with hR | hR
    · exact hK.2 (hxi.tal hR)
    · obtain rfl := hR.alone hxi
      rcases hK.1 with hK | ⟨blk, h1, h2⟩
      · exact hKP _ hx hK
      · obtain ⟨⟨blk', h1', h2', -⟩, -⟩ := hR
        cases h1.symm.trans h1'
        rw [h2] at h2'; cases h2'
  refine ⟨b :: (xs ++ (List.range ks.length).flatMap rss), ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp, .inl hroot⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨by simp [(hxs x hx).1], .inr (hxs x hx).2.1⟩
    · obtain ⟨k, hk1, hk2⟩ := List.mem_flatMap.mp hx
      have hk1 := List.mem_range.mp hk1
      have := (hrss k hk1).1 x hk2
      exact ⟨by simp [hN k hk1 x this.1], this.2⟩
  · intro i hi ht
    have hown : InTree m b i → ∃ r ∈ b :: (xs ++ (List.range ks.length).flatMap rss), InTree m r i := fun h =>
      ⟨b, by simp, h⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨i, by simp, .root⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hown hr
      · rcases hP i hi with h | h | ⟨k, hk1, hk2⟩
        · exact hown h
        · exact ⟨i, by simp [h], .root⟩
        · obtain ⟨x, hx, hxi⟩ := (hrss k hk1).2.1 i hk2 ht
          exact ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk1, hx⟩)), hxi⟩
  · refine .mk (own := OwnOf K m b xs) (uss := fun k => UsOf K m (rss k)) hn hk (fun k h => (hrss k h).2.2) ?_ ?_ ?_
    · intro k hk1 x hx i hxi
      obtain ⟨hxN, hxR⟩ := (hrss k hk1).1 x hx
      have hxP := hN k hk1 _ hxN
      refine ⟨fun ho => ?_, fun j hj hjk hu => ?_⟩
      · rcases ho with ho | ho | ho
        · obtain rfl := freed_unique (.inl hroot) hxR ho hxi
          exact hb hxP
        · exact hout hxP hxR hxi ho
        · obtain ⟨-, h1, h2⟩ := hxs i ho
          obtain rfl := freed_unique (.inr h1) hxR .root hxi
          exact h2 k hk1 hxN
      · rcases hu with ⟨y, hy, hyi⟩ | hu
        · obtain ⟨hyN, hyR⟩ := (hrss j hj).1 y hy
          obtain rfl := freed_unique hyR hxR hyi hxi
          exact hdis j k hj hk1 hjk _ hyN hxN
        · exact hout hxP hxR hxi hu
    · rintro i (h | h | h)
      · exact .inl ⟨b, by simp, h⟩
      · exact .inr h
      · exact .inl ⟨i, by simp [h], .root⟩
    · rintro k hk1 i (⟨x, hx, hxi⟩ | hi)
      · exact .inl ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk1, hx⟩)), hxi⟩
      · exact .inr hi

/-- The `close` of a stream whose record keeps no other. -/
theorem kept_none {own : Nat → Prop} (hf : CloseFits v.close v.priv_)
    (hs : ∀ w, v.priv_ ≠ .Slicing w) (ha : ∀ w, v.priv_ ≠ .AesCtr w) (hc : ∀ w, v.priv_ ≠ .Concat w) :
    Kept_stream m own p v [] := by
  unfold Kept_stream
  revert hf
  cases v.close <;> cases hv : v.priv_ <;> intro hf <;>
    first | exact hf.elim | rfl | exact absurd hv (hs _) | exact absurd hv (ha _) | exact absurd hv (hc _)

theorem _root_.Equiv.StructAt.tal {n : Nat} (h : StructAt m b n) : Tal m b := by
  obtain ⟨blk, h1, h2, -, -, -, h3⟩ := h
  exact ⟨blk, h1, h2, h3⟩

theorem Ring.tal {r : Nat} {s : List Aeneas.Std.U8} {n k : Nat} (h : Ring m r s n k) : Tal m r := by
  obtain ⟨⟨⟨_, _, blk, he, h1, h2, -⟩, -, -, -, h3, -⟩, -⟩ := h
  cases he
  rw [blockOf_eq h1] at h3
  exact ⟨blk, h1, h2, h3⟩

/-- The ring is in the stream's tree. -/
theorem Clan.ring_in {r j : Nat} (h : Clan m b v (.obj r j) pp) (ht : Tal m r) : InTree m b r :=
  (((h.ring r j rfl).held 0).under .root).resolve_right fun hn => hn ht

/-- So is the record, where it is an allocation of talloc's. -/
theorem Clan.priv_in {c j : Nat} (h : Clan m b v q (.obj c j)) (ht : Tal m c) : InTree m b c :=
  ((h.priv c j rfl).held.under .root).resolve_right fun hn => hn ht

theorem Leaf.closable {r : Nat} {P : List Nat} (hA : At wd.names K m b v (numsOf v) (.obj r 0) pp)
    (hR : Ring m r v.buffer.val v.buf_end.val v.buffer_mask.val)
    (hB : Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P) (hnd : (b :: r :: P).Nodup)
    (hK : ∀ i ∈ b :: r :: P, ¬ K i) : ∃ rs, Closable wd K m (.obj b 0) v (b :: r :: P) rs := by
  have hC := hA.clan
  have hbr : b ≠ r := fun hc => by simp [hc] at hnd
  have hbP : b ∉ P := fun hc => by simp [hc] at hnd
  have hfits := hC.fits
  have hrt := hC.ring_in hR.tal
  have hroot := hC.is_root hA.struct
  have hb := hK b (by simp)
  have hr := hK r (by simp)
  have hKP : ∀ i ∈ P, ¬ K i := fun i hi => hK i (by simp [hi])
  have hKept : ∀ {own}, (∀ w, v.priv_ ≠ .Slicing w) → (∀ w, v.priv_ ≠ .AesCtr w) → (∀ w, v.priv_ ≠ .Concat w) →
      Kept_stream m own (.obj b 0) v [] := kept_none hfits
  rcases hB with ⟨-, -, -, rfl, h⟩ | ⟨c, _, _, w, rfl, rfl, h, -, -, -, h1, -⟩ | ⟨c, _, w, rfl, rfl, h, -, -, -, h1, h2, -⟩ |
    ⟨c, k, rfl, rfl, h, -, -, -, h1, h2⟩ | ⟨c, w, rfl, rfl, h, -, -, -, h1, h2⟩
  case inr.inr.inr.inl =>
    have hcl : v.close = .LavfCloseF := by
      rw [h] at hfits
      revert hfits
      cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
    refine Closable.wrap (xs := [c]) (ks := []) (Ns := fun _ => [])
      (hA.closes hR hb hr hbr hrt (fun _ _ he => by cases he; exact .inr (.inr (by simp))) (fun w' h' => by rw [h] at h'; cases h')
        (fun h' => by rw [hcl] at h'; cases h') (fun h' => by rw [hcl] at h'; cases h')
        (fun x hx => by cases List.mem_singleton.mp hx; exact h1)
        (fun _ => ⟨c, rfl, hA.priv, _, k, h, hA.priv, nofun, h2⟩) (fun hn => absurd hcl hn)) hroot
      (hKept (by rw [h]; exact nofun) (by rw [h]; exact nofun) (by rw [h]; exact nofun)) hrt (fun k hk => nomatch hk)
      (fun k hk => nomatch hk) (fun x hx => ⟨hx, by cases List.mem_singleton.mp hx; exact h1, fun k hk => nomatch hk⟩)
      (fun i hi => .inr (.inl hi)) hbP hKP (fun j k hj => nomatch hj)
  all_goals
    have hncl : v.close ≠ .LavfCloseF := fun hc => by rw [h, hc] at hfits; exact hfits
    refine Closable.wrap (xs := []) (ks := []) (Ns := fun _ => [])
      (hA.closes hR hb hr hbr hrt (fun _ _ he => ?_) (fun w' h' => by rw [h] at h'; cases h')
        (fun hc => ?_) (fun hc => ?_) (fun x hx => nomatch hx) (fun hc => absurd hc hncl) (fun _ => rfl)) hroot
      (hKept (by rw [h]; exact nofun) (by rw [h]; exact nofun) (by rw [h]; exact nofun)) hrt (fun k hk => nomatch hk)
      (fun k hk => nomatch hk) (fun x hx => nomatch hx)
      (fun i hi => ?_) hbP hKP (fun j k hj => nomatch hj)
    all_goals
      first
        | (cases List.mem_singleton.mp hi; exact .inl (hC.priv_in h1.tal))
        | (cases he; exact .inl (hC.priv_in h1.tal))
        | exact absurd hi List.not_mem_nil
        | (rw [h, hc] at hfits; exact hfits.elim)
        | exact ⟨_, w, h, hA.priv, h2⟩
        | exact ((hA.clan.priv _ _ he).kid hncl).inert.imp_right .inl

theorem Node.closable : ∀ {d : Nat} {p : Ptr} {v : stream_h.Stream} {N : List Nat},
    Node (Backing wd K m d) wd K m p v N → N.Nodup → (∀ i ∈ N, ¬ K i) →
      ∃ rs, Closable wd K m p v N rs := by
  intro d
  induction d with
  | zero =>
    rintro p v N ⟨b, r, pp, P, rfl, rfl, hA, hR, hB⟩ hnd hK
    exact Leaf.closable hA hR hB hnd hK
  | succ d ih =>
    rintro p v N ⟨b, r, pp, P, rfl, rfl, hA, hR, hB⟩ hnd hK
    have hC := hA.clan
    have hroot := hC.is_root hA.struct
    have hb := hK b (by simp)
    have hr := hK r (by simp)
    have hbr : b ≠ r := fun hc => by simp [hc] at hnd
    have hrt := hC.ring_in hR.tal
    have hbP : b ∉ P := fun hc => by simp [hc] at hnd
    have hfits := hC.fits
    rcases hB with hB | ⟨c, w, ip, iv, Ni, rfl, rfl, h1, -, -, -, h5, h6, h7, h8, h9⟩ |
      ⟨c, w, ip, a, iv, Ni, rfl, rfl, h1, -, -, -, h5, h6, h7, h8, -, h10, h11⟩ |
      ⟨c, w, ab, ps, Ns, rfl, rfl, h1, -, -, -, h5, -, h7, h8, -, -, h11, h12, h13, h14, h15⟩
    · exact Leaf.closable hA hR hB hnd hK
    · have hin := hC.priv_in h5.tal
      have hcl : v.close = .SliceClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hki : ∃ rs, Closable wd K m ip iv Ni rs :=
        ih h9 (by simp at hnd; tauto) fun i hi => hK i (by simp [hi])
      refine Closable.wrap (ks := [(ip, iv)]) (Ns := fun _ => Ni)
        (hA.closes (xs := []) hR hb hr hbr hrt (fun _ _ he => by cases he; exact .inl hin) (fun w' h => by rw [h1] at h; cases h) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun x hx => nomatch hx) (fun h => by rw [hcl] at h; cases h) (fun _ => rfl)) hroot ?_
        hrt (fun k hk => ?_) (fun k _ i hi => by simp [hi]) (fun x hx => nomatch hx) (fun i hi => ?_) hbP
        (fun i hi => hK i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
        (fun j k hj hk hjk => absurd (by simp at hj hk; omega) hjk)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_⟩
        rw [h8]
        exact ⟨ip, rfl, h7⟩
      · obtain rfl : k = 0 := by simpa using hk
        exact hki
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl hin
        · exact .inr (.inr ⟨0, by simp, hi⟩)
    · have hin := hC.priv_in h5.tal
      have hcl : v.close = .AesCtrClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hki : ∃ rs, Closable wd K m ip iv Ni rs :=
        ih h11 (by simp at hnd; tauto) fun i hi => hK i (by simp [hi])
      refine Closable.wrap (ks := [(ip, iv)]) (Ns := fun _ => Ni)
        (hA.closes (xs := []) hR hb hr hbr hrt (fun _ _ he => by cases he; exact .inl hin) (fun w' h => ⟨a, h7, h8.2⟩) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun x hx => nomatch hx) (fun h => by rw [hcl] at h; cases h) (fun _ => rfl)) hroot ?_
        hrt (fun k hk => ?_) (fun k _ i hi => by simp [hi]) (fun x hx => nomatch hx) (fun i hi => ?_) hbP
        (fun i hi => hK i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
        (fun j k hj hk hjk => absurd (by simp at hj hk; omega) hjk)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_⟩
        rw [h10]
        exact ⟨ip, rfl, h6⟩
      · obtain rfl : k = 0 := by simpa using hk
        exact hki
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl hin
        · exact .inr (.inr ⟨0, by simp, hi⟩)
    · have hin := hC.priv_in h5.tal
      have hcl : v.close = .ConcatClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hlen : (ps.zip w.streams.val).length = w.streams.val.length := by simp [h13]
      have hNf : Ns.flatten.Nodup := by simp at hnd; tauto
      have hmem : ∀ k (hk : k < Ns.length), ∀ i ∈ Ns[k], i ∈ Ns.flatten := fun k hk i hi =>
        List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hi⟩
      have hNk : ∀ k, k < Ns.length → (Ns[k]?).getD [] = Ns[k]?.getD [] := fun _ _ => rfl
      refine Closable.wrap (ks := ps.zip w.streams.val) (Ns := fun k => Ns[k]?.getD [])
        (hA.closes (xs := []) hR hb hr hbr hrt (fun _ _ he => by cases he; exact .inl hin) (fun w' h => by rw [h1] at h; cases h) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun x hx => nomatch hx) (fun h => by rw [hcl] at h; cases h) (fun _ => rfl)) hroot ?_
        hrt (fun k hk => ?_) (fun k hk i hi => ?_) (fun x hx => nomatch hx) (fun i hi => ?_) hbP
        (fun i hi => hK i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))
        (fun j k hj hk hjk i hi hi' => ?_)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_, by rw [hlen]; omega, by rw [hlen]; exact h11, .obj ab 0, h7, ?_, fun k hk => ?_⟩
        · rw [List.map_snd_zip (by omega)]
        · intro x o hx
          cases hx
          exact (h8.2.under hin).imp_right fun hn => .inl ⟨.inl h8.1, hn⟩
        · rw [hlen] at hk
          rw [List.getElem_zip]
          exact (h15 k hk (by omega) (by omega)).1
      · rw [hlen] at hk
        have hk' : k < Ns.length := by omega
        rw [List.getElem_zip]
        simp only [List.getElem?_eq_getElem hk', Option.getD_some]
        exact ih (h15 k hk (by omega) hk').2 ((List.nodup_flatten.mp hNf).1 _ (List.getElem_mem hk'))
          fun i hi => hK i (by simp only [List.mem_cons]; exact .inr (.inr (.inr (hmem k hk' i hi))))
      · rw [hlen] at hk
        have hk' : k < Ns.length := by omega
        simp only [List.getElem?_eq_getElem hk', Option.getD_some] at hi
        exact List.mem_cons_of_mem _ (hmem k hk' i hi)
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl hin
        · obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp hi
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
          exact .inr (.inr ⟨k, by rw [hlen]; omega, by simpa only [List.getElem?_eq_getElem hk, Option.getD_some] using hi⟩)
      · rw [hlen] at hj hk
        have hj' : j < Ns.length := by omega
        have hk' : k < Ns.length := by omega
        simp only [List.getElem?_eq_getElem hj', Option.getD_some] at hi
        simp only [List.getElem?_eq_getElem hk', Option.getD_some] at hi'
        have := (List.nodup_flatten.mp hNf).2
        rw [List.pairwise_iff_getElem] at this
        rcases Nat.lt_or_gt_of_ne hjk with hl | hl
        · exact this j k hj' hk' hl hi hi'
        · exact this k j hk' hj' hl hi' hi

/-- A stream that a read or a seek gives back is one that `free_stream` can
free: `rs` are the first blocks of it and of each stream it keeps, with the
open contexts, and every live talloc allocation and context of `N` is in one
of their trees. -/
theorem Tree.closable (h : Tree wd K d m p v N) :
    ∃ rs, (∀ r ∈ rs, r ∈ N ∧ (Root m r ∨ CtxAt m r)) ∧ (∀ i ∈ N, Tal m i ∨ CtxAt m i → ∃ r ∈ rs, InTree m r i) ∧
      Chain_free_stream wd.names wd.cbs m p (some v) rs := by
  obtain ⟨rs, h1, h2, h3⟩ := h.node.closable h.nodup fun i hi => (h.apart i hi).2
  exact ⟨rs, h1, h2, _, h3⟩

end
end StreamGen
end Equiv
