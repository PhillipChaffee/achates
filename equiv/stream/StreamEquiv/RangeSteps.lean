import StreamEquiv.SplitOver
import StreamEquiv.RangePort
import Equiv.CtrPort

/-!
# A step of an open that already has its `priv`

`stream_slice.c`'s `open2` allocates its `struct priv` and calls
`parse_slice_range`, which reads the stream's URL, sets its path and stores
two numbers in the `priv`. `Backed` is what such a function is handed, the
stream with the allocation its `priv` points to, and `BackedLeft` what it
leaves. The views into the URL are held as facts of the caller's memory
(`UrlView`), which no step of the open changes.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The stream at the block `b` while its backend opens it: as `Newborn`, but
its `priv` is the allocation `q` under it, of `z` bytes with the members `cs`. -/
structure Backed (init : M Unit) (wd : World) (K : Nat → Prop) (m : Mem) (b q z : Nat) (cs : List Cell)
    (c : CStream) (ip gp : Ptr) (v : stream_h.Stream) : Prop where
  kept : KeptIn init K m
  parents : ParentsIn m
  holds : ∃ blk, m.blocks[b]? = some blk ∧ streamS c (headCells ip gp) blk
  priv : ∃ blk, m.blocks[q]? = some blk ∧ objS (some b) z cs blk
  apart : ¬ K b ∧ ¬ K q
  fits : StreamFits wd.names K m b c v
  global : GlobalArg wd K m gp v.global
  url_len : v.url.val.length < allocBound
  at_priv : c.priv = .obj q 0

/-- The two allocations such a function may write. -/
abbrev privRim (b q : Nat) : Rim := ⟨[b, q], fun _ => False, fun _ => False⟩

/-- What it leaves at `m'`: the stream `v'` in the C struct `c'`, its `priv`
with the members `cs`, and all it allocated under the stream. `K'` are the
blocks of `K` and the new ones that hold what is only read. -/
def BackedLeft (init : M Unit) (wd : World) (K : Nat → Prop) (m : Mem) (b q z : Nat) (cs : List Cell)
    (c' : CStream) (ip gp : Ptr) (m' : Mem) (v' : stream_h.Stream) : Prop :=
  Heap m 0 b (privRim b q) [(b, streamS c' (headCells ip gp)), (q, objS (some b) z cs)] m' ∧
    ∃ K', KeptIn init K' m' ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧
      StreamFits wd.names K' m' b c' v'

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {m M M' : Mem} {n b q z : Nat} {cs : List Cell}
  {c c' : CStream} {ip gp : Ptr} {v v' : stream_h.Stream} {fr : List Slot} {R : Rim} {E : List (Nat × Slot)}

theorem Backed.ne (h : Backed init wd K m b q z cs c ip gp v) : b ≠ q := by
  rintro rfl
  obtain ⟨x, hx, hs⟩ := h.holds
  obtain ⟨y, hy, ht⟩ := h.priv
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  have h1 := hs.2.2.2.2.2.2.1
  rw [ht.2.2.2.2.2.2.1] at h1
  cases h1

theorem Backed.begin (h : Backed init wd K m b q z cs c ip gp v) (hB : Begin m fr M) (hn : fr.length = n) :
    St (Heap m n b (privRim b q) [(b, streamS c (headCells ip gp)), (q, objS (some b) z cs)])
      m.blocks.size fr M := by
  obtain ⟨x, hx, hs⟩ := h.holds
  obtain ⟨y, hy, ht⟩ := h.priv
  refine hB.heap hn (fun e he => ?_) (by simpa using h.ne) (by simp) (fun i hi => ?_) (fun _ h => h) h.parents
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by simp, x, hx, hs⟩
    · exact ⟨by simp, y, hy, ht⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨.root, x, hx, hs.2.2.2.2.1, .inl hs.2.2.2.2.2.1⟩
    · exact ⟨.child hy ht.1 ht.2.2.2.2.1 ht.2.2.2.2.2.2.1 .root, y, hy, ht.2.2.2.2.1, .inl ht.2.2.2.2.2.1⟩

theorem Backed.same (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) {i : Nat} (hi : K i) : M.blocks[i]? = m.blocks[i]? :=
  hW.old i (h.kept.1 i hi) fun hb => by
    rw [hR] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h.apart.1 hi
    · exact h.apart.2 hi

theorem Backed.statics (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) : StaticsReady init M := by
  obtain ⟨-, m0, h0, h1, h2⟩ := h.kept
  refine ⟨m0, h0, Nat.le_trans h1.1 (Nat.le_trans (Nat.le_add_right _ _) hW.size), fun i hi => ?_⟩
  rw [h.same hW hR (h2 i hi)]
  exact h1.2 i hi

theorem Backed.url0 (h : Backed init wd K m b q z cs c ip gp v) :
    IsCStr m c.url (Aeneas.Std.alloc.vec.Vec.deref v.url) := by
  obtain ⟨i, o, h1, h2, -⟩ := h.fits.url
  rw [h1, IsCStr, Tree.deref_val]
  exact h2

/-- `a` is a view of `s` into the block of the stream's URL. -/
def UrlView (K : Nat → Prop) (m : Mem) (url : Ptr) (a : Agg) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  IsBstr m a s ∧ ∃ i o o', url = .obj i o ∧ K i ∧ i < m.blocks.size ∧ Agg.get Ptr a 0 = .ok (.obj i o')

theorem Backed.url (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) : IsCStr M c.url (Aeneas.Std.alloc.vec.Vec.deref v.url) := by
  obtain ⟨i, o, h1, h2, h3⟩ := h.fits.url
  rw [h1, IsCStr, Tree.deref_val]
  exact region_eq (h.same hW hR h3) h2

/-- What a callee made of the URL's own pointer. -/
theorem Backed.view_of (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (ha : IsBstr M a s)
    (hp : PtrBlock [c.url] a) : UrlView K m c.url a s := by
  obtain ⟨i, o, h1, -, h3⟩ := h.fits.url
  obtain ⟨i', o1, o2, h4, h5⟩ := hp
  rw [List.mem_singleton, h1] at h4
  cases h4
  obtain ⟨hz, p, hq, hl, hr⟩ := ha
  rw [h5] at hq
  cases hq
  exact ⟨⟨hz, _, h5, hl, region_eq (h.same hW hR h3).symm hr⟩, _, _, _, h1, h3, h.kept.1 _ h3, h5⟩

/-- A view, in the memory at hand. -/
theorem Backed.view (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (ha : UrlView K m c.url a s) :
    IsBstr M a s := by
  obtain ⟨⟨hz, p, hq, hl, hr⟩, i, o, o', -, h3, -, h5⟩ := ha
  rw [h5] at hq
  cases hq
  exact ⟨hz, _, h5, hl, region_eq (h.same hW hR h3) hr⟩

theorem UrlView.other {url : Ptr} {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : UrlView K m url a s)
    {k j : Nat} (hk : m.blocks.size ≤ k) : OtherView (.obj (k + j) 0) a := by
  obtain ⟨-, i, o, o', -, -, h1, h2⟩ := h
  intro x y x' y' h3 h4
  cases h3
  rw [h2] at h4
  cases h4
  omega

/-- What a callee left in a local: a view into the block of one of the
views it was handed. -/
theorem Backed.view_out (h : Backed init wd K m b q z cs c ip gp v) {l : Nat} {u : Agg}
    {s x : Aeneas.Std.Slice Aeneas.Std.U8} (hu : UrlView K m c.url u x)
    (hsame : ∀ i, K i → M'.blocks[i]? = m.blocks[i]?)
    (hr : ∃ blk, M'.blocks[l]? = some blk ∧ rawS 16 8 blk) (hB : BstrIn M' (.obj l 0) s)
    (hV : SlotView M' (.obj l 0) [u]) :
    ∃ a, (∃ blk, M'.blocks[l]? = some blk ∧ aggS a blk) ∧ UrlView K m c.url a s := by
  obtain ⟨i, o, o', h1, h2, h3, h4⟩ := hu.2
  obtain ⟨b1, o1, a, he, hacc, hby, ⟨hz, p, hq, hl, hrg⟩, -⟩ := hB
  cases he
  obtain ⟨b2, o2, he, -, w, hw, i1, o3, o4, h5, h6⟩ := hV
  cases he
  obtain rfl := List.mem_singleton.mp hw
  rw [h4] at h5
  cases h5
  rw [hby] at h6
  rw [h6] at hq
  cases hq
  obtain ⟨blk, hb, hs1, hs2, hs3, hs4, -⟩ := hr
  refine ⟨a, ⟨blk, hb, hs1, hs2, hs3, hs4, ?_⟩, ⟨hz, _, h6, hl, region_eq (hsame _ h2).symm hrg⟩,
    _, o, o4, h1, h2, h3, h6⟩
  rw [← hby]
  simp only [bytesAt, blockOf_eq hb]
  exact (Array.extract_eq_self_of_le (by rw [hs4]; decide)).symm

/-! ### What is left -/

theorem withPath_self (v : stream_h.Stream) : withPath v v.path = v := by cases v; rfl

theorem Backed.kept_after (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m 0 b R E M')
    (hR : R.own = [b, q]) {K' : Nat → Prop} (h1 : ∀ i, K i → K' i) (h2 : ∀ i, K' i → i < M'.blocks.size) :
    KeptIn init K' M' := by
  obtain ⟨-, m0, h0, -, h4⟩ := h.kept
  obtain ⟨m1, h0', h5⟩ := h.statics hW hR
  obtain rfl : m1 = m0 := by
    rw [h0] at h0'
    cases h0'
    rfl
  exact ⟨h2, m1, h0, h5, fun i hi => h1 i (h4 i hi)⟩

theorem Backed.heap_two {s1 s2 : Slot} (hW : Heap m 0 b (privRim b q) ((b, s1) :: (q, s2) :: E) M') :
    Heap m 0 b (privRim b q) [(b, s1), (q, s2)] M' :=
  { hW with
    ents := fun e he => hW.ents e (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
      tauto)
    apart := hW.apart.sublist (by simp) }

/-- The stream's own members as they were. -/
theorem Backed.left (h : Backed init wd K m b q z cs c ip gp v) {cs' : List Cell}
    (hW : Heap m 0 b (privRim b q) ((b, streamS c (headCells ip gp)) :: (q, objS (some b) z cs') :: E) M') :
    BackedLeft init wd K m b q z cs' c ip gp M' v :=
  ⟨Backed.heap_two hW, K, h.kept_after hW rfl (fun _ h => h) (fun i hi => by
      have := h.kept.1 i hi
      have := hW.size
      omega), fun _ h => h, fun _ h => .inl h, h.fits.mono (fun _ h => h) fun _ hi => h.same hW rfl hi⟩

/-- The stream with a new path. -/
theorem Backed.left_path (h : Backed init wd K m b q z cs c ip gp v) {cs' : List Cell} {nb : Nat}
    {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hW : Heap m 0 b (privRim b q) ((b, streamS { c with path := .obj nb 0 } (headCells ip gp)) ::
      (q, objS (some b) z cs') :: (nb, txtS (some b) (w.val ++ [⟨0⟩])) :: E) M') :
    BackedLeft init wd K m b q z cs' { c with path := .obj nb 0 } ip gp M' (withPath v w) := by
  obtain ⟨⟨hn, -⟩, blk, hb, hs⟩ := hW.ents (nb, txtS (some b) (w.val ++ [⟨0⟩])) (by simp)
  have hnd := hW.apart
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  have hn' : m.blocks.size ≤ nb := by
    rcases hn with hn | hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact absurd rfl hnd.1.2.1
      · exact absurd rfl hnd.2.1.1
    · omega
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hf := h.fits.mono (K' := fun i => K i ∨ i = nb) (m' := M') (fun _ h => .inl h)
    fun _ hi => h.same hW rfl hi
  refine ⟨Backed.heap_two hW, fun i => K i ∨ i = nb, h.kept_after hW rfl (fun _ h => .inl h) (fun i hi => ?_),
    fun _ h => .inl h, fun i hi => hi.imp_right (by omega), ?_⟩
  · rcases hi with hi | rfl
    · have := h.kept.1 i hi
      have := hW.size
      omega
    · exact hlt
  · exact { hf with
      path := ⟨nb, 0, rfl, hs.region hb, .inr rfl⟩
      held := held_set (j := 1) hf.held rfl fun _ _ he => by cases he; exact heldBy_of_txtS ⟨_, hb, hs⟩ }

end

/-! ### A callee that wrote one member of an allocation -/

section
variable {m M M' : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot} {j j' i t z : Nat}
  {par : Option Nat} {cs : List Cell}

theorem _root_.Equiv.St.obj_wrote {α : Type} [CVal α] (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hn : fr.length = n) (hj : E[j]? = some (i, objS par t cs)) {o : Nat} {x y : α}
    (hc : cs[j']? = some (valC o x)) (hU : UnchangedIn M M' [(.obj i o, CVal.size α)])
    (hy : FieldIs M' (.obj i 0) o α y) (ha : apartBut (places cs) j' o (CVal.size α) = true) :
    St (Heap m n b R (E.set j (i, objS par t (cs.set j' (valC o y))))) m.blocks.size fr M' := by
  obtain ⟨blk, hb, h⟩ := hS.world.ent hj
  obtain ⟨hlt, hblk⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', he, hsz, hd⟩ := hU.2.1 i hlt
  rw [hblk] at he hsz hd
  have hb2 : blk' = { blk with data := blk'.data } := by
    rw [← he]
  have hnew : objS par t (cs.set j' (valC o y)) { blk with data := blk'.data } := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨h1, h2, h3, hsz.trans h4, h5, h6, h7, fun e hem => ?_⟩
    obtain ⟨a, ha_a, rfl⟩ := List.getElem_of_mem hem
    rw [List.length_set] at ha_a
    rw [List.getElem_set]
    split
    · exact valC_of_field (hb'.trans (congrArg some hb2)) hy
    · rename_i hne
      have hap := apartBut_get ha a (cs[a].off, cs[a].size) (by omega) (by simp [places, ha_a])
      have hex : blk'.data.extract cs[a].off (cs[a].off + cs[a].size) =
          blk.data.extract cs[a].off (cs[a].off + cs[a].size) := by
        refine Array.ext_getElem? fun w => ?_
        rw [Array.getElem?_extract, Array.getElem?_extract, hsz]
        split
        · refine hd _ fun r hr => ?_
          obtain rfl := List.mem_singleton.mp hr
          refine .inr ?_
          dsimp only at hap ⊢
          omega
        · rfl
      show cs[a].is (blk'.data.extract _ _)
      rw [hex]
      exact h8 _ (List.getElem_mem ha_a)
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hjv := (List.getElem?_eq_some_iff.mp hj).2
  have hW := hS.world
  have hN : Heap m n b R (E.set j (i, fun x => x = blk)) M :=
    { hW with
      ents := fun e he => by
        rcases List.mem_or_eq_of_mem_set he with he | rfl
        · exact hW.ents e he
        · exact ⟨hW.ent_at hj, blk, hb, rfl⟩
      apart := by
        rw [List.map_set]
        have : (E.map Prod.fst).set j i = E.map Prod.fst := by
          have h1 : (E.map Prod.fst)[j]? = some i := by simp [hj]
          obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp h1
          rw [← he]
          exact List.set_getElem_self hlt
        rw [this]
        exact hW.apart }
  have hS1 := (hS.heap hn hN fun _ _ _ => rfl).heap_put hn (j := j) (i := i) (s := fun x => x = blk)
    (s' := objS par t (cs.set j' (valC o y))) (d := fun _ => blk'.data)
    (by rw [List.getElem?_set_self hjl]) (by rintro _ rfl; exact hnew)
  rw [List.set_set] at hS1
  refine hS1.heap_grew hn (HeapGrew.of_same ?_ (fun a ha' => ?_) fun a x ha' hx hl => ?_)
  · simpa only [Array.size_modify] using hU.1
  · simp only [Array.size_modify] at ha'
    rw [Array.getElem?_modify]
    split
    · rename_i hia
      subst hia
      rw [hb', hb, Option.map_some, ← hb2]
    · rename_i hia
      exact unchangedIn_other hU ha' fun r hr => by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨_, _, rfl, hia⟩
  · simp only [Array.size_modify] at ha'
    obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    rw [hU.2.2 a h1 ha'] at hl
    cases hl

/-! ### The option handed to `m_option_parse` -/

/-- The first `k` bytes of the `struct m_option` that C's initialiser fills:
the pointer `ty` at byte 8, and 0 elsewhere, but for the padding at 26 and 27. -/
def OptBytes (ty : Ptr) (k : Nat) (d : Array MByte) : Prop :=
  (8 < k → d.extract 8 16 = CVal.encode ty) ∧
    ∀ i, i < k → (i < 8 ∨ 16 ≤ i) → i ≠ 26 → i ≠ 27 → d[i]? = some (.byte 0)

variable {W : Mem → Prop} {k : Nat} {ty : Ptr}

theorem _root_.Equiv.St.opt_zero (hS : St W k fr M) (o w e : Nat)
    (hj : fr[j]? = some (slotS 88 8 (OptBytes ty e))) (hz : o + w ≤ 88)
    (hg : e ≤ o ∧ (o + w ≤ 8 ∨ 16 ≤ o ∧ 16 ≤ e) ∧ ∀ i, e ≤ i → i < o → i = 26 ∨ i = 27) :
    ∃ M', (Mem.zero (.obj (k + j) o) w).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS 88 8 (OptBytes ty (o + w)))) M' := by
  refine hS.store hj (by omega) (by simp; omega) (.inl (le_refl _)) fun d hd h => ⟨fun h8 => ?_, fun i hi h1 h2 h3 => ?_⟩
  · rw [Int.toNat_natCast, extract_write_other _ _ _ _ _ (by simp; omega)]
    exact h.1 (by omega)
  · rw [Int.toNat_natCast, getElem?_write]
    by_cases hin : o ≤ i
    · rw [ite_eq_left ⟨hin, by simp; omega, by omega⟩]
      have : i - o < w := by omega
      simp [this]
    · rw [ite_eq_right (by omega)]
      exact h.2 i (by by_contra hc; have := hg.2.2 i (by omega) (by omega); omega) h1 h2 h3

theorem _root_.Equiv.St.opt_type (hS : St W k fr M) (hj : fr[j]? = some (slotS 88 8 (OptBytes ty 8))) :
    ∃ M', (Mem.store (.obj (k + j) (8 : Nat)) ty).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS 88 8 (OptBytes ty 16))) M' := by
  have he : Mem.store (.obj (k + j) (8 : Nat)) ty = Mem.storeBytes (.obj (k + j) (8 : Nat)) (CVal.encode ty) 8 := by
    cases ty <;> rfl
  rw [he]
  have hz : (CVal.encode ty).size = 8 := CStr.size_encode_ptr ty
  generalize hbs : CVal.encode ty = bs at hz ⊢
  refine hS.store hj (Q' := OptBytes ty 16) (by omega) (by rw [hz]; decide) (.inr ⟨rfl, rfl⟩) fun d hd h => ?_
  constructor
  · intro _
    rw [hbs]
    have := extract_write_same d 8 bs 8 hz (by rw [hd]; decide)
    exact this
  · intro i hi h1 h2 h3
    have hne : ¬ (8 ≤ i ∧ i < 8 + bs.size ∧ i < d.size) := by rw [hz]; omega
    show (write d 8 bs)[i]? = _
    rw [getElem?_write, ite_eq_right hne]
    exact h.2 i (by omega) h1 h2 h3

/-- A member of a local struct, as a fact of the memory. -/
theorem _root_.Equiv.St.slot_field {α : Type} [CVal α] {al : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z al Q)) {o : Nat} {x : α} (h1 : o + CVal.size α ≤ z)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ al % CVal.align α = 0)
    (h : ∀ d : Array MByte, d.size = z → Q d → CVal.decode (d.extract o (o + CVal.size α)) = .ok x) :
    FieldIs M (.obj (k + j) 0) o α x :=
  ⟨_, hS.add_slot hj (by omega) (by omega), hS.load hj (by omega) (by exact_mod_cast h1) (by simpa using ha)
    fun d hd hQ => h d hd hQ⟩

/-- The option, as `m_option_parse`'s contract takes it. -/
theorem _root_.Equiv.St.opt_ready (hS : St W k fr M) (hj : fr[j]? = some (slotS 88 8 (OptBytes ty 88)))
    (hty : CVal.decode (CVal.encode ty) = .ok ty) : Host.ByteSizeOption M (.obj (k + j) 0) ty := by
  have key : ∀ (o : Nat), o + 8 ≤ 88 → 28 ≤ o ∨ o = 16 → o % 8 = 0 → ∀ (d : Array MByte), d.size = 88 → OptBytes ty 88 d →
      d.extract o (o + 8) = Array.replicate 8 (.byte 0) := by
    intro o ho h1 h8 d hd h
    refine Array.ext_getElem? fun i => ?_
    rw [Array.getElem?_extract]
    by_cases hi : i < 8
    · rw [ite_eq_left (by omega), h.2 _ (by omega) (by omega) (by omega) (by omega)]
      simp [hi]
    · rw [ite_eq_right (by omega)]
      simp [hi]
  have zero : ∀ (o : Nat), o + 8 ≤ 88 → 28 ≤ o ∨ o = 16 → o % 8 = 0 →
      FieldIs M (.obj (k + j) 0) o U64 (UInt.ofNat 64 0) ∧ FieldIs M (.obj (k + j) 0) o Ptr .null :=
    fun o ho h1 h8 => ⟨hS.slot_field hj ho (.inr ⟨h8, rfl⟩) fun d hd h => by
        show CVal.decode (d.extract o (o + 8)) = _
        rw [key o ho h1 h8 d hd h]
        rfl, hS.slot_field hj ho (.inr ⟨h8, rfl⟩) fun d hd h => by
        show CVal.decode (d.extract o (o + 8)) = _
        rw [key o ho h1 h8 d hd h]
        rfl⟩
  exact ⟨hS.slot_field (o := 8) hj (show 8 + 8 ≤ 88 by decide) (.inr ⟨rfl, rfl⟩) fun d _ h => by
      show CVal.decode (d.extract 8 16) = _
      rw [h.1 (by decide)]
      exact hty,
    (zero 16 (by decide) (.inr rfl) rfl).1, (zero 72 (by decide) (.inl (by decide)) rfl).2,
    (zero 80 (by decide) (.inl (by decide)) rfl).2⟩

/-- A local nothing was stored in yet, before the option's first member. -/
theorem _root_.Equiv.St.raw_opt {Q : Array MByte → Prop} (hS : St W k fr M) (hj : fr[j]? = some (slotS 88 8 Q))
    (ty : Ptr) : St W k (fr.set j (slotS 88 8 (OptBytes ty 0))) M :=
  hS.retype hj fun _ _ ⟨hl, hro, hal, hsz, _⟩ => ⟨hl, hro, hal, hsz,
    And.intro (fun h => absurd h (by decide)) (fun _ h => absurd h (Nat.not_lt_zero _))⟩

end

/-! ### Callees that wrote one or two locals -/

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {m M M' : Mem} {n b q z : Nat} {cs : List Cell}
  {c : CStream} {ip gp : Ptr} {v : stream_h.Stream} {fr : List Slot} {R : Rim} {E : List (Nat × Slot)}
  {i j zi zj : Nat} {s1 s2 s0 s0' : Slot}

theorem _root_.Equiv.St.heap_outs1 (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hi : fr[i]? = some s0) (hU : UnchangedIn M M' [(.obj (m.blocks.size + i) 0, zi)])
    (h1 : ∃ blk, M'.blocks[m.blocks.size + i]? = some blk ∧ s1 blk) :
    St (Heap m n b R E) m.blocks.size (fr.set i s1) M' := by
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  refine hS.heap_many hU [i] (by simp; omega) (fun r hr => ?_) (by simpa using hn) fun a s' ha => ?_
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨i, by simp, 0, rfl⟩
  · rw [List.getElem?_set] at ha
    split at ha
    · rename_i h
      subst h
      first
        | (cases ha; exact .inr h1)
        | (split at ha <;> cases ha; exact .inr h1)
    · rename_i h
      exact .inl ⟨by simpa using Ne.symm h, ha⟩

theorem _root_.Equiv.St.heap_outs2 (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hi : fr[i]? = some s0) (hj : fr[j]? = some s0') (hij : i ≠ j)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + i) 0, zi), (.obj (m.blocks.size + j) 0, zj)])
    (h1 : ∃ blk, M'.blocks[m.blocks.size + i]? = some blk ∧ s1 blk)
    (h2 : ∃ blk, M'.blocks[m.blocks.size + j]? = some blk ∧ s2 blk) :
    St (Heap m n b R E) m.blocks.size ((fr.set i s1).set j s2) M' := by
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  refine hS.heap_many hU [i, j] (by simp; omega) (fun r hr => ?_) (by simpa using hn) fun a s' ha => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨i, by simp, 0, rfl⟩
    · exact ⟨j, by simp, 0, rfl⟩
  · rw [List.getElem?_set, List.length_set] at ha
    split at ha
    · rename_i h
      subst h
      first
        | (cases ha; exact .inr h2)
        | (split at ha <;> cases ha; exact .inr h2)
    · rename_i h
      rw [List.getElem?_set] at ha
      split at ha
      · rename_i h'
        subst h'
        first
          | (cases ha; exact .inr h1)
          | (split at ha <;> cases ha; exact .inr h1)
      · rename_i h'
        exact .inl ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨Ne.symm h', Ne.symm h⟩, ha⟩

/-- What the open only reads is as it was after a callee that wrote locals. -/
theorem Backed.same_out (h : Backed init wd K m b q z cs c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b, q]) {rs : List (Ptr × Nat)} (hU : UnchangedIn M M' rs)
    (hr : ∀ r ∈ rs, ∃ j o, r.1 = Ptr.obj (m.blocks.size + j) o) (i : Nat) (hi : K i) :
    M'.blocks[i]? = m.blocks[i]? := by
  have hlt := h.kept.1 i hi
  have hsz := hW.size
  refine (unchangedIn_other hU (by omega) fun r h1 => ?_).trans (h.same hW hR hi)
  obtain ⟨j, o, he⟩ := hr r h1
  exact ⟨_, _, he, by omega⟩

/-- A local that holds a view, as a place whose view is known. -/
theorem _root_.Equiv.St.slotView {W : Mem → Prop} {k : Nat} (hS : St W k fr M) {a : Agg} {url : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hj : fr[j]? = some (aggS a)) (hv : UrlView K m url a s) :
    SlotView M (.obj (k + j) 0) [a] := by
  obtain ⟨-, i, o, o', -, -, -, h2⟩ := hv
  obtain ⟨h1, h3⟩ := hS.agg_at hj
  exact ⟨_, _, rfl, accessOk_lt h1, a, by simp, i, o', o', h2, by rw [h3]; exact h2⟩

end

/-! ### A member as the first of what lies at its address -/

theorem fieldIs_at {m : Mem} {b o : Nat} {α : Type} [CVal α] {x : α} (h : FieldIs m (.obj b 0) o α x) :
    FieldIs m (.obj b o) 0 α x := by
  rw [fieldIs_obj_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, by simpa using h2⟩
  unfold AddOk at h1 ⊢
  split at h1
  · simpa using h1
  · exact h1.elim

/-- And back, after a callee that wrote there. -/
theorem fieldIs_base {m m' : Mem} {b o : Nat} {α : Type} [CVal α] {x y : α} {rs : List (Ptr × Nat)}
    (h : FieldIs m (.obj b 0) o α x) (hU : UnchangedIn m m' rs) (hy : FieldIs m' (.obj b o) 0 α y) :
    FieldIs m' (.obj b 0) o α y := by
  rw [fieldIs_obj_iff] at h hy ⊢
  refine ⟨?_, by simpa using hy.2⟩
  have h1 := h.1
  unfold AddOk at h1 ⊢
  cases hb : m.blocks[b]? with
  | none => rw [hb] at h1; exact h1.elim
  | some blk =>
    rw [hb] at h1
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', he, hsz, -⟩ := hU.2.1 b hlt
    rw [hb']
    dsimp only at h1 ⊢
    have hl : blk'.live = m.blocks[b].live := (congrArg Block.live he :)
    rw [hsz, hl]
    exact h1

/-- The arguments of the message on two ends in the wrong order. -/
theorem order_args {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (x y : I64) (h : IsCStr m p s) :
    Host.ArgsAre m [VArg.sint "long" x, VArg.sint "long" y, VArg.ptr "char" p]
      (Aeneas.Std.Array.make 3#usize [rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 x),
        rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 y),
        rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)]).to_slice.val := by
  rw [show (Aeneas.Std.Array.make 3#usize [rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 x),
        rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 y),
        rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)]).to_slice.val =
      [rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 x), rmpv_stream.rmpv_misc.cprintf.CArg.Long (i64 y),
        rmpv_stream.rmpv_misc.cprintf.CArg.Str (some s)] by simp]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h, trivial⟩

/-! ### Literals and 64-bit numbers -/

theorem ex_i64 (x : Aeneas.Std.I64) : ∃ y : I64, x = i64 y := ⟨⟨x.bv⟩, by cases x; rfl⟩

theorem i64_max : Aeneas.Std.core.num.I64.MAX = i64 (9223372036854775807 : I64) := by
  first | rfl | decide

theorem port_lit (s : Aeneas.Std.Slice Aeneas.Std.U8) (h : ∀ x ∈ s.val, x ≠ 0#u8) {α : Type}
    (r : Aeneas.Std.Result α) : r = Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 s) fun _ => r := by
  rw [show rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok s from (congrFun LavfPort.bstr0_eq s).trans (bstr0_lit s h),
    Aeneas.Std.bind_ok]

theorem port_lit_eq {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : ∀ x ∈ s.val, x ≠ 0#u8)
    (hy : rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok y) : y = s := by
  rw [show rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok s from (congrFun LavfPort.bstr0_eq s).trans (bstr0_lit s h)] at hy
  exact (Aeneas.Std.Result.ok_injective hy).symm

theorem sub64 (a b : I64) : (∃ e, SInt.sub a b = .error e ∧ Undefined e) ∨
    ∃ c, SInt.sub a b = .ok c ∧ (i64 a - i64 b : Aeneas.Std.Result Aeneas.Std.I64) = .ok (i64 c) := by
  cases h : SInt.sub a b with
  | error e => exact .inl ⟨e, rfl, ssub_undef e h⟩
  | ok c =>
    rw [c_ssub] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      exact .inr ⟨_, rfl, by
        rw [r_isub, ite_eq_right (show ¬ (i64 a).bv.ssubOverflow (i64 b).bv = true from hn)]
        rfl⟩

theorem add64 (a b : I64) : (∃ e, SInt.add a b = .error e ∧ Undefined e) ∨
    ∃ c, SInt.add a b = .ok c ∧ (i64 a + i64 b : Aeneas.Std.Result Aeneas.Std.I64) = .ok (i64 c) := by
  cases h : SInt.add a b with
  | error e => exact .inl ⟨e, rfl, sadd_undef e h⟩
  | ok c =>
    rw [c_sadd] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      exact .inr ⟨_, rfl, by
        rw [r_iadd, ite_eq_right (show ¬ (i64 a).bv.saddOverflow (i64 b).bv = true from hn)]
        rfl⟩

theorem i64_gt_test (a b : I64) : decide (a > b) = true ↔ i64 a > i64 b := decide_eq_true_iff.trans Iff.rfl
theorem i64_lt_test (a b : I64) : decide (a < b) = true ↔ i64 a < i64 b := decide_eq_true_iff.trans Iff.rfl
theorem i64_ne_test (a : I64) : (a != 0) = true ↔ i64 a ≠ 0#i64 := by
  rw [bne_iff_ne, ne_eq, ne_eq, r_ieq, c_seq]
  exact Iff.rfl

end Equiv.StreamGen
