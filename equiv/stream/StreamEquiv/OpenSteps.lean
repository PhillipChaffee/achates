import StreamEquiv.BstrOpen
import Equiv.SimOut
import Equiv.SimUtf8
import Equiv.InRange
import Equiv.CallSteps
import Equiv.SimTactic

/-!
# The steps of a backend's open

The world of an `open` (`Heap`, with the stream's block `b` as the one block
of the caller it may write), from what it is handed (`Newborn`, `ArgsAt`),
and what `OpenLeft` says from what that world holds at the end.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The rim of an open: the stream's block alone. -/
abbrev openRim (b : Nat) : Rim := ⟨[b], fun _ => False, fun _ => False⟩

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {n b : Nat} {c c' : CStream}
  {ip gp : Ptr} {v v' : stream_h.Stream} {fr : List Slot} {R : Rim} {E : List (Nat × Slot)}

theorem Newborn.begin (h : Newborn init wd K m b c ip gp v) (hB : Begin m fr M)
    (hn : fr.length = n) :
    St (Heap m n b (openRim b) [(b, streamS c (headCells ip gp))]) m.blocks.size fr M :=
  hB.heap_one hn h.holds (fun _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩) h.parents

/-- What is in a block of `K` is as it was at the call. -/
theorem Newborn.same (h : Newborn init wd K m b c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b]) {i : Nat} (hi : K i) : M.blocks[i]? = m.blocks[i]? :=
  hW.old i (h.kept.1 i hi) fun hb => by
    rw [hR] at hb
    exact h.apart (List.mem_singleton.mp hb ▸ hi)

/-- The program's static objects are as they were. -/
theorem Newborn.statics (h : Newborn init wd K m b c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b]) : StaticsReady init M := by
  obtain ⟨-, m0, h0, h1, h2⟩ := h.kept
  refine ⟨m0, h0, Nat.le_trans h1.1 (Nat.le_trans (Nat.le_add_right _ _) hW.size), fun i hi => ?_⟩
  rw [h.same hW hR (h2 i hi)]
  exact h1.2 i hi

/-- They are there at the call. -/
theorem Newborn.ready (h : Newborn init wd K m b c ip gp v) : StaticsReady init m :=
  let ⟨_, m0, h0, h1, _⟩ := h.kept
  ⟨m0, h0, h1⟩

theorem fieldIs_lt {α : Type} [CVal α] {m : Mem} {b : Nat} {o : Int} {x : α} (h : FieldIs m (.obj b 0) o α x) :
    b < m.blocks.size := by
  obtain ⟨i, o', he, hok⟩ := fieldIs_block h
  cases he
  exact addOk_lt hok

/-- The stream's `info`: an object that the call does not write, whose `stream_origin` is the port's. -/
theorem Newborn.info_at (h : Newborn Stream.Statics.init wd K m b c ip gp v) :
    ∃ i si, ip = .obj i 0 ∧ K i ∧ backend.stream_info v.info = .ok si ∧ FieldIs m ip (44 : Nat) I32 (imI32 si.stream_origin) := by
  obtain ⟨-, m0, h0, -, h2⟩ := h.kept
  obtain ⟨i, hi⟩ := infoPtr_obj v.info
  obtain ⟨si, h3, h4⟩ := info_is h.ready v.info
  obtain ⟨_, -, h5⟩ := info_is ⟨m0, h0, Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩ v.info
  refine ⟨i, si, h.info.trans hi, h2 i ?_, h3, by rw [h.info]; exact h4.origin⟩
  have h6 := h5.origin
  rw [hi] at h6
  exact fieldIs_lt h6

theorem Newborn.url_len (h : Newborn init wd K m b c ip gp v) : v.url.val.length < allocBound :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) h.url_room

theorem Newborn.path_len (h : Newborn init wd K m b c ip gp v) : v.path.val.length < allocBound :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ 8) h.path_room

/-- The stream's URL at the call. -/
theorem Newborn.url0 (h : Newborn init wd K m b c ip gp v) :
    IsCStr m c.url (Aeneas.Std.alloc.vec.Vec.deref v.url) := by
  obtain ⟨i, o, h1, h2, -⟩ := h.fits.url
  rw [h1, IsCStr, Tree.deref_val]
  exact h2

/-- The stream's URL. -/
theorem Newborn.url (h : Newborn init wd K m b c ip gp v) (hW : Heap m n b R E M)
    (hR : R.own = [b]) : IsCStr M c.url (Aeneas.Std.alloc.vec.Vec.deref v.url) := by
  obtain ⟨i, o, h1, h2, h3⟩ := h.fits.url
  rw [h1, IsCStr, Tree.deref_val]
  exact region_eq (h.same hW hR h3) h2

/-- The state with fewer of the allocations it knows. -/
theorem _root_.Equiv.St.heap_fewer {E' : List (Nat × Slot)} (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hn : fr.length = n) (hE : E'.Sublist E) : St (Heap m n b R E') m.blocks.size fr M :=
  hS.heap hn { hS.world with
    ents := fun e he => hS.world.ents e (hE.subset he)
    apart := hS.world.apart.sublist (hE.map _) } fun _ _ _ => rfl

/-- A message without arguments. -/
theorem no_args (M : Mem) : Host.ArgsAre M []
    (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg)).val := by
  rw [show (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg)).val = [] by
    simp [Aeneas.Std.Array.empty]]
  trivial

/-- The stream as what an allocation goes under. -/
theorem _root_.Equiv.St.stream_parent (hS : St (Heap m n b R E) m.blocks.size fr M) {j i : Nat}
    (hj : E[j]? = some (i, streamS c (headCells ip gp))) : TallocParent M (.obj i 0) := by
  obtain ⟨blk, hb, h1⟩ := hS.world.ent hj
  exact .inr ⟨i, blk, rfl, hb, h1.1, h1.2.2.2.2.1⟩

/-- A local that holds a view, as a `struct bstr` a callee gets by its
address. -/
theorem _root_.Equiv.St.heap_bstrIn {j : Nat} (hS : St (Heap m n b R E) m.blocks.size fr M) {a : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hj : fr[j]? = some (aggS a)) (hv : IsBstr M a s)
    (ho : OtherView (.obj (m.blocks.size + j) 0) a) :
    BstrIn M (.obj (m.blocks.size + j) 0) s := by
  obtain ⟨blk, hb, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨_, _, a, rfl, hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), ?_, hv, ho⟩
  simp only [bytesAt, blockOf_eq hb]
  rw [← hd]
  exact Array.extract_eq_self_of_le (by rw [hsz]; decide)

/-- The state after a callee that wrote the `struct bstr` `a'` over a local. -/
theorem _root_.Equiv.St.heap_wrote_at {j : Nat} (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hn : fr.length = n) {a a' : Agg} (hj : fr[j]? = some (aggS a))
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 16)])
    (hby : bytesAt M' (m.blocks.size + j) 0 16 = a'.bytes) :
    St (Heap m n b R E) m.blocks.size (fr.set j (aggS a')) M' := by
  refine hS.heap_grew_in hn hj (HeapGrew.unchangedIn hU) fun blk hb => ?_
  obtain ⟨blk0, hb0, h1, h2, h3, h4, -⟩ := hS.slots _ _ hj
  obtain ⟨blk', hb', he, hsz, -⟩ := hU.2.1 _ (Array.getElem?_eq_some_iff.mp hb0).1
  obtain rfl := Option.some.inj (hb'.symm.trans hb)
  rw [(Array.getElem?_eq_some_iff.mp hb0).2] at he hsz
  refine ⟨?_, ?_, ?_, hsz.trans h4, ?_⟩
  · exact (congrArg Block.live he).trans h1
  · exact (congrArg Block.readonly he).trans h2
  · exact (congrArg Block.align he).trans h3
  · rw [← hby]
    simp only [bytesAt, blockOf_eq hb]
    exact (Array.extract_eq_self_of_le (by rw [hsz.trans h4]; decide)).symm

/-- As `heap_wrote_at`, where the callee says what it wrote as a view. -/
theorem _root_.Equiv.St.heap_wrote {j : Nat} (hS : St (Heap m n b R E) m.blocks.size fr M)
    (hn : fr.length = n) {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (hj : fr[j]? = some (aggS a))
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + j) 0, 16)])
    (hB : BstrIn M' (.obj (m.blocks.size + j) 0) s) :
    ∃ a', IsBstr M' a' s ∧ OtherView (.obj (m.blocks.size + j) 0) a' ∧
      St (Heap m n b R E) m.blocks.size (fr.set j (aggS a')) M' := by
  obtain ⟨i, o, a', he, hacc, hby, hv, ho⟩ := hB
  cases he
  exact ⟨a', hv, ho, hS.heap_wrote_at hn hj hU hby⟩

/-- A local that holds a view, as `eatstart0_end` takes it. -/
theorem _root_.Equiv.St.agg_at {W : Mem → Prop} {k j : Nat} (hS : St W k fr M) {a : Agg}
    (hj : fr[j]? = some (aggS a)) :
    AccessOk M (k + j) 0 16 8 true ∧ bytesAt M (k + j) 0 16 = a.bytes := by
  obtain ⟨blk, hb, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨hS.access hj (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩), ?_⟩
  simp only [bytesAt, blockOf_eq hb]
  rw [← hd]
  exact Array.extract_eq_self_of_le (by rw [hsz]; decide)

/-- An allocation the open has just made is no block's parent, also after a
callee that made none but the world's. -/
theorem no_kids {M0 : Mem} {nb : Nat} {s : Slot} (hP : ParentsIn M0) (h1 : OneMade (fun _ => False) M0 M nb s)
    (hs : ∀ blk, s blk → blk.parent ≠ some nb)
    (hsame : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = some M.blocks[i])
    (hnew : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none) (k : Nat) (blk : Block) (hb : M'.blocks[k]? = some blk)
    (hl : blk.live = true) : blk.parent ≠ some nb := by
  by_cases hk : k < M.blocks.size
  · have hb1 : M.blocks[k]? = some blk := by
      rw [Array.getElem?_eq_getElem hk, ← hsame k hk, hb]
    by_cases h0 : k < M0.blocks.size
    · intro hp
      rw [h1.same k h0 id] at hb1
      obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp hb1
      have := hP k h0 hl _ hp
      have := h1.at_new
      omega
    · by_cases hn : k = nb
      · subst hn
        obtain ⟨blk', hb', h'⟩ := h1.holds
        obtain rfl := Option.some.inj (hb'.symm.trans hb1)
        exact hs _ h'
      · have := h1.dead k blk (by omega) hn hb1
        rw [this] at hl
        cases hl
  · rw [(hnew k blk (by omega) hb hl).2]
    exact nofun

/-- A view into a block that is not a local is no view of a local. -/
theorem other_of {j : Nat} {a : Agg} (h : ∀ i o, Agg.get Ptr a 0 = .ok (.obj i o) → i < m.blocks.size) :
    OtherView (.obj (m.blocks.size + j) 0) a := by
  intro i o i' o' h1 h2
  cases h1
  have := h _ _ h2
  omega

theorem StructAt.of_objS {i k : Nat} {par : Option Nat} {cs : List Cell}
    (h : ∃ blk, M.blocks[i]? = some blk ∧ objS par k cs blk) : StructAt M i k := by
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨blk, hb, h1, h4, h3, h2, h5⟩

theorem fits_bstr {q : Ptr} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (h : StreamFits wd.names K m b c v) : StreamFits wd.names K m b (bstrC c q) (bstrV v w) :=
  { h with
    fill := rfl, seek := rfl, size := rfl
    bits0 := flagsAre_set (f := true) h.bits0 (by decide) (by simp [flags0]) rfl }

/-- `stream_bstr_open2`'s stream, opened. -/
theorem Newborn.opened_bstr (h : Newborn init wd K m b c ip gp v) {d q : Nat} {par : Option Nat}
    {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {E : List (Nat × Slot)}
    (hW : Heap m 0 b R ((b, streamS (bstrC c (.obj q 0)) (headCells ip gp)) :: (d, txtS par w.val) ::
      (q, objS (some b) 16 [valC 0 (Ptr.obj d 0), valC 8 (UInt.ofNat 64 w.val.length)]) :: E) M')
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i) :
    OpenLeft init wd K G m b c ip gp v 1 M' (bstrV v w) := by
  have hall := hW.ents
  simp only [List.forall_mem_cons] at hall
  obtain ⟨-, ⟨⟨h1, -⟩, blk1, hb1, hs1⟩, ⟨⟨h2, -⟩, blk2, hb2, hs2⟩, -⟩ := hall
  have hnd := hW.apart
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [hR] at h1 h2
  replace h1 := h1.resolve_left fun h => hnd.1.1 (List.mem_singleton.mp h).symm
  replace h2 := h2.resolve_left fun h => hnd.1.2.1 (List.mem_singleton.mp h).symm
  have hl1 := (Array.getElem?_eq_some_iff.mp hb1).1
  have hl2 := (Array.getElem?_eq_some_iff.mp hb2).1
  have hsame : ∀ i, K i → M'.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW hR hi
  refine ⟨R, bstrC c (.obj q 0), hR, ?_, ⟨fun i _ hi => absurd hi (hd i), hd b,
    fun i _ _ hi => absurd hi (hd i)⟩, fun _ => hf, fun _ => ⟨h.no_ring, rfl, rfl,
    fun i => K i ∨ i = d, 0, [q], ?_, fun i hi => .inl hi, fun i hi => hi.imp_right (by omega),
    (fits_bstr h.fits).mono (fun i hi => .inl hi) hsame, ?_, by simp, fun i hi => ?_,
    ⟨?_, ?_, fun i o he => ?_, fun i hi => absurd hi (hd i)⟩, fun i hi => absurd hi (hf i)⟩⟩
  · exact { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }
  · obtain ⟨-, m0, h0, h3, h4⟩ := h.kept
    refine ⟨fun i hi => ?_, m0, h0, ?_, fun i hi => .inl (h4 i hi)⟩
    · rcases hi with hi | rfl
      · have := h.kept.1 i hi
        have := hW.size
        omega
      · exact hl1
    · obtain ⟨m1, h0', h5⟩ := h.statics hW hR
      obtain rfl : m1 = m0 := by
        rw [h0] at h0'
        cases h0'
        rfl
      exact h5
  · refine .inr (.inl ⟨q, d, 0, { data := w }, rfl, rfl, rfl, .inr rfl, .inr rfl, .inr rfl,
      StructAt.of_objS ⟨blk2, hb2, hs2⟩, ?_, ?_, hs1.region hb1, .inr rfl⟩)
    · exact hs2.field hb2 (j := 0) rfl (by decide) (by decide)
    · exact hs2.field hb2 (j := 1) rfl (by decide) (by decide)
  · obtain rfl := List.mem_singleton.mp hi
    refine ⟨.inl (by omega), hl2, fun hk => hk.elim (fun hk => ?_) fun hk => hnd.2.1.1 hk.symm⟩
    have := h.kept.1 _ hk
    omega
  · change CloseFits v.close _
    rw [h.plain.2.2.2.2.2.1]
    trivial
  · change WriteFits v.write_buffer _
    rw [h.plain.2.1]
    trivial
  · cases he
    exact .inl (kid_of_objS ⟨blk2, hb2, hs2⟩)

/-- An open that failed and left the stream's struct. -/
theorem Newborn.opened_failed (h : Newborn init wd K m b c ip gp v) {r : I32} (hr : r ≠ 1)
    (hW : Heap m 0 b R ((b, streamS c' (headCells ip gp)) :: E) M')
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i) :
    OpenLeft init wd K G m b c ip gp v r M' v' :=
  ⟨R, c', hR, { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp },
    ⟨fun i _ hi => absurd hi (hd i), hd b, fun i _ _ hi => absurd hi (hd i)⟩, fun _ => hf,
    fun h => absurd h hr⟩

/-- An open that ends with `stream_bstr_open2`, of the copy `d` it made. -/
theorem open_bstr_end {H : Type} {h1 : H} (h : Newborn init wd K m b c ip gp v) {a : Agg} {d : Nat}
    {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {args : Ptr} {v_a : stream_h.StreamOpenArgs}
    (hS : St (Heap m 1 b (openRim b) ((b, streamS c (headCells ip gp)) :: (d, txtS (some b) w.val) :: E))
      m.blocks.size fr M) (hn : fr.length = 1) (hv : ViewOf a d w.val.length) :
    Sim (Left [Ptr.obj (m.blocks.size + 0) 0] fun r m' (y : Aeneas.Std.I32 × H × stream_h.Stream × _) =>
        y.1 = i32 r ∧ y.2.2.2 = v_a ∧ OpenLeft init wd K G m b c ip gp v r m' y.2.2.1)
      (fun f => Stream.Stream.Stream_bstr_c.stream_bstr_open2 f (.obj b 0) args a) M
      (Aeneas.Std.bind (stream_bstr.stream_bstr_open2 v v_a w) fun y => .ok (y.1, h1, y.2, v_a)) := by
  obtain ⟨blk0, hb0, h0⟩ := hS.world.ent (j := 0) rfl
  obtain ⟨blk1, hb1, h2⟩ := hS.world.ent (j := 1) rfl
  refine Sim.tail (Sim.call (bstr_open_made M hS.world.parents b d c ip gp ⟨blk0, hb0, h0⟩ args a
    w.val ⟨blk1, hb1, h2⟩ hv (Ne.symm (hS.world.ent_ne (j := 0) (j' := 1) rfl rfl (by decide)))
    v v_a w) (by sim_fuel_mono) ?_)
  rintro _ M' _ - ⟨rfl, rfl, q', hW1⟩
  have hq := (hS.world.ent_at (j := 1) rfl).1
  replace hS := hS.heap_call (E' := []) hn hW1 (fun i hi => ⟨?_, fun h => h⟩) (List.nil_sublist _) (by simp)
  · exact Sim.leaf (hS.heap_left rfl rfl fun M' hW => ⟨rfl, rfl,
      h.opened_bstr hW rfl (fun _ h => h.elim id id) (fun _ h => h.elim id id)⟩)
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl (List.mem_singleton.mpr rfl)
    · exact (List.mem_singleton.mp hi) ▸ hq

end

/-! ## What the caller handed over -/

section
variable {wd : World} {K : Nat → Prop} {G : List Nat} {m M : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)}

/-- A text that was there at the call is in no local. -/
theorem other_text {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) (j : Nat) :
    OtherBlock (.obj (m.blocks.size + j) 0) p := by
  obtain ⟨i, o, blk, rfl, hb, -⟩ := h
  have := (Array.getElem?_eq_some_iff.mp hb).1
  intro i1 o1 i2 o2 h1 h2
  cases h1
  cases h2
  omega

/-- A view into such a text: where it is. -/
theorem view_of_text {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {a : Agg} (h : IsCStr m p s)
    (hp : PtrBlock [p] a) : ∃ i o o', p = .obj i o ∧ Agg.get Ptr a 0 = .ok (.obj i o') ∧ i < m.blocks.size := by
  obtain ⟨i, o, o', h1, h2⟩ := hp
  obtain ⟨i', o'', blk, he, hb, -⟩ := h
  rw [List.mem_singleton] at h1
  rw [he] at h1
  cases h1
  exact ⟨_, _, _, he, h2, (Array.getElem?_eq_some_iff.mp hb).1⟩

/-- It is no view of a local. -/
theorem other_ptr {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {a : Agg} (h : IsCStr m p s)
    (hp : PtrBlock [p] a) (j : Nat) : OtherView (.obj (m.blocks.size + j) 0) a := by
  obtain ⟨i, o, o', -, h1, h2⟩ := view_of_text h hp
  refine other_of fun i1 o1 h3 => ?_
  rw [h1] at h3
  cases h3
  exact h2

/-- A view whose block a step left as it was. -/
theorem view_same {M' : Mem} {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M a s)
    (hs : ∀ i o, Agg.get Ptr a 0 = .ok (.obj i o) → M'.blocks[i]? = M.blocks[i]?) : IsBstr M' a s := by
  obtain ⟨h1, p, h2, h3, h4⟩ := h
  obtain ⟨i, o, rfl⟩ := region_obj h4
  exact ⟨h1, _, h2, h3, region_eq (hs i o h2) h4⟩

/-- A member of the arguments, read in an open. -/
theorem ArgsAt.read {p : Ptr} {a : stream_h.StreamOpenArgs} (h : ArgsAt wd K G m b p a)
    (hW : Heap m n b R E M) (hR : R.own = [b]) {α : Type} [CVal α] {o : Int} {x : α}
    (hx : FieldIs m p o α x) : ∃ t, (Ptr.add p 1 o).run M = .ok (t, M) ∧ (Mem.load α t).run M = .ok (x, M) := by
  obtain ⟨ab, _, _, _, _, _, rfl, hne, -⟩ := h
  obtain ⟨i, o', he, hok⟩ := fieldIs_block hx
  cases he
  exact fieldIs_of_block (hW.old ab (addOk_lt hok) (by rw [hR]; simpa using hne)) hx

/-- `special_arg` as it is in an open: the pointer, and what it points to. -/
theorem ArgsAt.special {p : Ptr} {a : stream_h.StreamOpenArgs} (h : ArgsAt wd K G m b p a)
    (hW : Heap m n b R E M) (hR : R.own = [b]) :
    ∃ sp t, (Ptr.add p 1 40).run M = .ok (t, M) ∧ (Mem.load Ptr t).run M = .ok (sp, M) ∧
      match a.special_arg with
      | .Null => sp = .null
      | .Bstr v => (∃ i o, sp = .obj i o) ∧ v.val.length < allocBound ∧
          ∃ w, (Mem.loadAgg sp 16 8).run M = .ok (w, M) ∧ IsBstr M w (Aeneas.Std.alloc.vec.Vec.deref v) ∧
            ∀ i o, Agg.get Ptr w 0 = .ok (.obj i o) → i < m.blocks.size
      | .Concat _ => True := by
  have h0 := h
  obtain ⟨ab, _, _, _, _, sp, rfl, hne, -, -, -, -, -, -, -, -, -, hs, hsp⟩ := h
  obtain ⟨t, h1, h2⟩ := h0.read hW hR hs
  refine ⟨sp, t, h1, h2, ?_⟩
  revert hsp
  cases a.special_arg with
  | Null => exact fun h => h.1
  | Concat _ => exact fun _ => trivial
  | Bstr v =>
    rintro ⟨-, i, o, w, rfl, hi, hacc, hby, hv, hne', hl⟩
    have hsame := hW.old i (accessOk_lt hacc) (by rw [hR]; simpa using hi)
    refine ⟨⟨i, o, rfl⟩, hl, w, ?_, view_same hv fun i' o' hg => ?_, fun i' o' hg => ?_⟩
    · rw [run_loadAgg_if, if_pos ((accessOk_local hsame _ _ _ _).mpr hacc), bytesAt_local hsame, hby]
    · obtain ⟨-, q, hq, -, i2, o2, blk, rfl, hb, -⟩ := hv
      rw [hg] at hq
      cases hq
      exact hW.old _ (Array.getElem?_eq_some_iff.mp hb).1
        (by rw [hR]; simpa using hne' _ _ hg)
    · obtain ⟨-, q, hq, -, i2, o2, blk, rfl, hb, -⟩ := hv
      rw [hg] at hq
      cases hq
      exact (Array.getElem?_eq_some_iff.mp hb).1

end

/-! ## The port's texts are no longer than those they are cut from -/

section
open Aeneas.Std (Slice)

theorem port_bstr0_len {s y : Slice Aeneas.Std.U8} (h : rmpv_stream.rmpv_misc.bstr.bstr0 s = .ok y) :
    y.val.length ≤ s.val.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr0 rmpv_stream.rmpv_misc.clib.cstr at h
  obtain ⟨i, -, h⟩ := r_bind_ok h
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp
  · simp at h

theorem port_cut_len {s y : Slice Aeneas.Std.U8} {n : Aeneas.Std.I32}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_cut s n = .ok y) : y.val.length ≤ s.val.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_cut at h
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  obtain ⟨_, _, h⟩ := r_bind_ok h
  have := index_from_len h
  omega

theorem port_eatstart0_len {s p y : Slice Aeneas.Std.U8} {f : Bool}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 s p = .ok (f, y)) : y.val.length ≤ s.val.length := by
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart0 at h
  obtain ⟨p', -, h⟩ := r_bind_ok h
  unfold rmpv_stream.rmpv_misc.bstr.bstr_eatstart at h
  obtain ⟨f', -, h⟩ := r_bind_ok h
  cases f' with
  | false =>
    simp only [Bool.false_eq_true, if_false, Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]
  | true =>
    simp only [if_true, Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
    obtain ⟨s1, hc, h⟩ := r_bind_ok h
    simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact port_cut_len hc

end

end Equiv.StreamGen
