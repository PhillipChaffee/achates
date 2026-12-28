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
variable {wd : World} {K : Nat → Prop} {m : Mem} {d b i : Nat} {p pp q : Ptr} {v : stream_h.Stream} {N : List Nat}

/-- What closing the stream in the block `b` may read: its talloc tree, and
what is no live talloc allocation. -/
def OwnOf (m : Mem) (b i : Nat) : Prop := InTree m b i ∨ ¬ Tal m i

theorem Clan.is_root (h : Clan m b v q pp) (hs : StructAt m b 224) : Root m b := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h.root
  obtain ⟨blk', h1', -, -, -, -, h4⟩ := hs
  cases h1.symm.trans h1'
  exact ⟨blk, h1, h2, h4, h3⟩

theorem HeldBy.own {c : Nat} (h : HeldBy m (.obj c 0) i) (hc : InTree m b c) : OwnOf m b i := by
  by_cases ht : Tal m i
  · obtain ⟨blk, h1, h2⟩ := h
    obtain ⟨blk', h1', h3, h4⟩ := ht
    cases h1.symm.trans h1'
    obtain ⟨_, _, he, h5⟩ := h2 h3 h4
    cases he
    exact .inl (.child h1 h3 h4 h5 hc)
  · exact .inr ht

theorem Kid.own (h : Kid m b i) : OwnOf m b i := (h.held 0).own .root

/-- A live block right under the struct is in its tree. -/
theorem Kid.under {n : Nat} (h : Kid m b i) (hs : StructAt m i n) : InTree m b i := by
  obtain ⟨blk, h1, h2, -, -, -, h3⟩ := hs
  exact h.own.resolve_right fun hn => hn ⟨blk, h1, h2, h3⟩

theorem StrIn.field {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m p o s) : CStrField m p o s := by
  obtain ⟨b, i, h1, h2, -⟩ := h
  exact ⟨_, h1, h2⟩

theorem OptStrIn.field {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m p o s) :
    OptCStrField m p o s := by
  cases s with
  | none => exact h
  | some s => exact StrIn.field h

/-- A text's bytes are none of a block that is not the stream's own. -/
theorem StrIn.off {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m (.obj b 0) o s) (hi : ¬ OwnOf m b i)
    (n : Nat) (o' : Int) (k : Nat) : FieldApart m (.obj b 0) o n (.obj i o') k := by
  obtain ⟨c, j, h1, -, -, h2⟩ := h
  intro r hr
  obtain rfl := member_inj hr h1
  exact .inl fun hc => hi (hc ▸ h2.own .root)

theorem OptStrIn.off {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m (.obj b 0) o s)
    (hi : ¬ OwnOf m b i) (n : Nat) (o' : Int) (k : Nat) : FieldApart m (.obj b 0) o n (.obj i o') k := by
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
    (haes : ∀ w, v.priv_ = .AesCtr w → ∃ a, FieldIs m pp 8 Ptr a ∧ Equiv.Outside a)
    (hcb : v.close = .CbClose → Backend_stream_cb wd.cbs m (.obj b 0) v)
    (hfile : v.close = .FileClose → Backend_stream_file m (.obj b 0) v)
    (hlavf : v.close = .LavfCloseF → Backend_stream_lavf wd.names m (.obj b 0) v) :
    Closes_stream wd.names wd.cbs m b v (OwnOf m b) := by
  have hC := h.clan
  have hroot := hC.is_root h.struct
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, b1, b2, b3, b4, b5,
    b6, b7, b8, b9, b10, h16, -⟩, ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩, hq, hp, ha, -⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, h6, n1, n2, h7, h8, h9.field, h10.field, h11.field, h12.field, h13.field,
      h14.field, h15.field, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, n3, n4, h16, n5, n6, n7, n8, r, hq, hR.1⟩,
    ?_, fun i hi o k => ?_, ⟨hroot.tal, fun i j bi bj hi hj hbi hbj di dj => ?_, fun i blk e hi hbi he => ?_⟩,
    fun i hi => .inl hi, fun x hx => ?_, hcb, hfile, hlavf⟩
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
        exact .inl fun hc => hi (hc ▸ (hC.ring r 0 rfl).own)⟩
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
    exact fun c j hc => (hC.priv c j hc).held.own .root

/-- What `free_stream` may read of the streams with the roots `rs`. -/
def UsOf (m : Mem) (rs : List Nat) (i : Nat) : Prop := (∃ r ∈ rs, InTree m r i) ∨ ¬ Tal m i

/-- A stream and those it keeps, as `free_stream` takes them, and the roots
of their talloc trees. -/
def Closable (wd : World) (m : Mem) (p : Ptr) (v : stream_h.Stream) (N rs : List Nat) : Prop :=
  (∀ r ∈ rs, r ∈ N ∧ Root m r) ∧ (∀ i ∈ N, Tal m i → ∃ r ∈ rs, InTree m r i) ∧
    Wraps (Closes_stream wd.names wd.cbs) Kept_stream m p v rs (UsOf m rs)

/-- A stream, from those its record keeps. -/
theorem Closable.wrap {r : Nat} {P : List Nat} {ks : List (Ptr × stream_h.Stream)} {Ns : Nat → List Nat}
    (hn : Closes_stream wd.names wd.cbs m b v (OwnOf m b)) (hroot : Root m b)
    (hk : Kept_stream m (OwnOf m b) (.obj b 0) v ks) (hr : OwnOf m b r)
    (hks : ∀ k (h : k < ks.length), ∃ rs, Closable wd m ks[k].1 ks[k].2 (Ns k) rs)
    (hN : ∀ k, k < ks.length → ∀ i ∈ Ns k, i ∈ P)
    (hP : ∀ i ∈ P, OwnOf m b i ∨ ∃ k, k < ks.length ∧ i ∈ Ns k)
    (hb : b ∉ P) (hdis : ∀ j k, j < ks.length → k < ks.length → j ≠ k → ∀ i ∈ Ns j, i ∉ Ns k) :
    ∃ rs, Closable wd m (.obj b 0) v (b :: r :: P) rs := by
  classical
  let rss : Nat → List Nat := fun k => if h : k < ks.length then (hks k h).choose else []
  have hrss : ∀ k (h : k < ks.length), Closable wd m ks[k].1 ks[k].2 (Ns k) (rss k) := fun k h => by
    simp only [rss, h, dif_pos]
    exact (hks k h).choose_spec
  refine ⟨b :: (List.range ks.length).flatMap rss, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp, hroot⟩
    · obtain ⟨k, hk1, hk2⟩ := List.mem_flatMap.mp hx
      have hk1 := List.mem_range.mp hk1
      have := (hrss k hk1).1 x hk2
      exact ⟨by simp [hN k hk1 x this.1], this.2⟩
  · intro i hi ht
    have hown : OwnOf m b i → ∃ r ∈ b :: (List.range ks.length).flatMap rss, InTree m r i := fun h =>
      ⟨b, by simp, h.resolve_right fun hn => hn ht⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨i, by simp, .root⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hown hr
      · rcases hP i hi with h | ⟨k, hk1, hk2⟩
        · exact hown h
        · obtain ⟨x, hx, hxi⟩ := (hrss k hk1).2.1 i hk2 ht
          exact ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk1, hx⟩), hxi⟩
  · refine .mk (own := OwnOf m b) (uss := fun k => UsOf m (rss k)) hn hk (fun k h => (hrss k h).2.2) ?_ ?_ ?_
    · intro k hk1 x hx i hxi
      obtain ⟨hxN, hxR⟩ := (hrss k hk1).1 x hx
      have ht := hxi.tal hxR
      refine ⟨fun ho => ?_, fun j hj hjk hu => ?_⟩
      · obtain rfl := (ho.resolve_right fun hn => hn ht).root_eq hroot hxR hxi
        exact hb (hN k hk1 _ hxN)
      · obtain ⟨y, hy, hyi⟩ := hu.resolve_right fun hn => hn ht
        obtain ⟨hyN, hyR⟩ := (hrss j hj).1 y hy
        obtain rfl := hyi.root_eq hyR hxR hxi
        exact hdis j k hj hk1 hjk _ hyN hxN
    · exact fun i hi => hi.imp (fun h => ⟨b, by simp, h⟩) id
    · rintro k hk1 i (⟨x, hx, hxi⟩ | hi)
      · exact .inl ⟨x, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk1, hx⟩), hxi⟩
      · exact .inr hi

/-- The `close` of a stream whose record keeps no other. -/
theorem kept_none {own : Nat → Prop} (hf : CloseFits v.close v.priv_)
    (hs : ∀ w, v.priv_ ≠ .Slicing w) (ha : ∀ w, v.priv_ ≠ .AesCtr w) (hc : ∀ w, v.priv_ ≠ .Concat w) :
    Kept_stream m own p v [] := by
  unfold Kept_stream
  revert hf
  cases v.close <;> cases hv : v.priv_ <;> intro hf <;>
    first | exact hf.elim | rfl | exact absurd hv (hs _) | exact absurd hv (ha _) | exact absurd hv (hc _)

theorem Leaf.closable {r : Nat} {P : List Nat} (hA : At wd.names K m b v (numsOf v) (.obj r 0) pp)
    (hR : Ring m r v.buffer.val v.buf_end.val v.buffer_mask.val)
    (hB : Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P) (hnd : (b :: r :: P).Nodup)
    (hK : ∀ i ∈ b :: r :: P, ¬ K i) : ∃ rs, Closable wd m (.obj b 0) v (b :: r :: P) rs := by
  have hC := hA.clan
  have hbr : b ≠ r := fun hc => by simp [hc] at hnd
  have hno : (∀ w, v.priv_ ≠ .Slicing w) ∧ (∀ w, v.priv_ ≠ .AesCtr w) ∧ (∀ w, v.priv_ ≠ .Concat w) ∧
      ∀ i ∈ P, OwnOf m b i := by
    rcases hB with ⟨-, -, -, rfl, h⟩ | ⟨_, _, _, _, rfl, rfl, h, -⟩ | ⟨_, _, _, rfl, rfl, h, -⟩ |
      ⟨_, _, rfl, rfl, h, -⟩ | ⟨_, _, rfl, rfl, h, -⟩ <;>
    · rw [h]
      refine ⟨nofun, nofun, nofun, fun i hi => ?_⟩
      first
        | (obtain rfl := List.mem_singleton.mp hi; exact (hC.priv i 0 rfl).held.own .root)
        | cases hi
  have hfits := hC.fits
  refine Closable.wrap (ks := []) (Ns := fun _ => [])
    (hA.closes hR (hK b (by simp)) (hK r (by simp)) hbr (fun w h => absurd h (hno.2.1 w)) (fun h => ?_)
      (fun h => ?_) (fun h => ?_)) (hC.is_root hA.struct)
    (kept_none hfits hno.1 hno.2.1 hno.2.2.1) (hC.ring r 0 rfl).own (fun k hk => nomatch hk)
    (fun k hk => nomatch hk) (fun i hi => .inl (hno.2.2.2 i hi)) (fun hc => by simp [hc] at hnd)
    (fun j k hj => nomatch hj)
  all_goals
    rw [h] at hfits
    rcases hB with ⟨-, -, -, -, h'⟩ | ⟨_, _, _, _, -, -, h', -⟩ | ⟨_, _, w, -, -, h', -, -, -, -, h1, -⟩ |
      ⟨_, k, rfl, -, h', -, -, -, -, h2⟩ | ⟨_, w, -, -, h', -, -, -, -, h1⟩ <;> rw [h'] at hfits <;>
    first
      | exact hfits.elim
      | exact ⟨_, w, h', hA.priv, h1⟩
      | exact ⟨_, k, h', hA.priv, nofun, h2⟩

theorem Node.closable : ∀ {d : Nat} {p : Ptr} {v : stream_h.Stream} {N : List Nat},
    Node (Backing wd K m d) wd K m p v N → N.Nodup → (∀ i ∈ N, ¬ K i) →
      ∃ rs, Closable wd m p v N rs := by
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
    have hbP : b ∉ P := fun hc => by simp [hc] at hnd
    have hfits := hC.fits
    rcases hB with hB | ⟨c, w, ip, iv, Ni, rfl, rfl, h1, -, -, -, h5, h6, h7, h8, h9⟩ |
      ⟨c, w, ip, a, iv, Ni, rfl, rfl, h1, -, -, -, h5, h6, h7, h8, -, h10, h11⟩ |
      ⟨c, w, ab, ps, Ns, rfl, rfl, h1, -, -, -, h5, -, h7, h8, -, -, h11, h12, h13, h14, h15⟩
    · exact Leaf.closable hA hR hB hnd hK
    · have hcl : v.close = .SliceClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hki : ∃ rs, Closable wd m ip iv Ni rs :=
        ih h9 (by simp at hnd; tauto) fun i hi => hK i (by simp [hi])
      refine Closable.wrap (ks := [(ip, iv)]) (Ns := fun _ => Ni)
        (hA.closes hR hb hr hbr (fun w' h => by rw [h1] at h; cases h) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun h => by rw [hcl] at h; cases h)) hroot ?_
        (hC.ring r 0 rfl).own (fun k hk => ?_) (fun k _ i hi => by simp [hi]) (fun i hi => ?_) hbP
        (fun j k hj hk hjk => absurd (by simp at hj hk; omega) hjk)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_⟩
        rw [h8]
        exact ⟨ip, rfl, h7⟩
      · obtain rfl : k = 0 := by simpa using hk
        exact hki
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl ((hC.priv i 0 rfl).held.own .root)
        · exact .inr ⟨0, by simp, hi⟩
    · have hcl : v.close = .AesCtrClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hki : ∃ rs, Closable wd m ip iv Ni rs :=
        ih h11 (by simp at hnd; tauto) fun i hi => hK i (by simp [hi])
      refine Closable.wrap (ks := [(ip, iv)]) (Ns := fun _ => Ni)
        (hA.closes hR hb hr hbr (fun w' h => ⟨a, h7, h8.2⟩) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun h => by rw [hcl] at h; cases h)) hroot ?_
        (hC.ring r 0 rfl).own (fun k hk => ?_) (fun k _ i hi => by simp [hi]) (fun i hi => ?_) hbP
        (fun j k hj hk hjk => absurd (by simp at hj hk; omega) hjk)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_⟩
        rw [h10]
        exact ⟨ip, rfl, h6⟩
      · obtain rfl : k = 0 := by simpa using hk
        exact hki
      · rcases List.mem_cons.mp hi with rfl | hi
        · exact .inl ((hC.priv i 0 rfl).held.own .root)
        · exact .inr ⟨0, by simp, hi⟩
    · have hcl : v.close = .ConcatClose := by
        rw [h1] at hfits
        revert hfits
        cases v.close <;> first | exact fun h => h.elim | exact fun _ => rfl
      have hlen : (ps.zip w.streams.val).length = w.streams.val.length := by simp [h13]
      have hNf : Ns.flatten.Nodup := by simp at hnd; tauto
      have hmem : ∀ k (hk : k < Ns.length), ∀ i ∈ Ns[k], i ∈ Ns.flatten := fun k hk i hi =>
        List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hi⟩
      have hNk : ∀ k, k < Ns.length → (Ns[k]?).getD [] = Ns[k]?.getD [] := fun _ _ => rfl
      refine Closable.wrap (ks := ps.zip w.streams.val) (Ns := fun k => Ns[k]?.getD [])
        (hA.closes hR hb hr hbr (fun w' h => by rw [h1] at h; cases h) (fun h => by rw [hcl] at h; cases h)
          (fun h => by rw [hcl] at h; cases h) (fun h => by rw [hcl] at h; cases h)) hroot ?_
        (hC.ring r 0 rfl).own (fun k hk => ?_) (fun k hk i hi => ?_) (fun i hi => ?_) hbP
        (fun j k hj hk hjk i hi hi' => ?_)
      · unfold Kept_stream
        rw [hcl]
        refine ⟨_, w, h1, hA.priv, ?_, by rw [hlen]; omega, by rw [hlen]; exact h11, .obj ab 0, h7, ?_, fun k hk => ?_⟩
        · rw [List.map_snd_zip (by omega)]
        · intro x o hx
          cases hx
          exact h8.2.own (((hC.priv c 0 rfl).kid (by rw [hcl]; exact nofun)).under h5)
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
        · exact .inl ((hC.priv i 0 rfl).held.own .root)
        · obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp hi
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
          exact .inr ⟨k, by rw [hlen]; omega, by simpa only [List.getElem?_eq_getElem hk, Option.getD_some] using hi⟩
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
free: `rs` are the first blocks of it and of each stream it keeps, and every
live block of `N` is in the talloc tree of one of them. -/
theorem Tree.closable (h : Tree wd K d m p v N) :
    ∃ rs, (∀ r ∈ rs, r ∈ N ∧ Root m r) ∧ (∀ i ∈ N, Tal m i → ∃ r ∈ rs, InTree m r i) ∧
      Chain_free_stream wd.names wd.cbs m p (some v) rs := by
  obtain ⟨rs, h1, h2, h3⟩ := h.node.closable h.nodup fun i hi => (h.apart i hi).2
  exact ⟨rs, h1, h2, _, h3⟩

end
end StreamGen
end Equiv
