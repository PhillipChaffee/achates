import Equiv.SlotView
import Equiv.NullView
import Equiv.Copy
/-!
# A callee given one of its caller's own locals

A caller that hands a callee the address of one of its own locals, for a
`struct bstr` the callee may write (`mp_strip_ext`'s `&root`, which holds
`(bstr){0}`), reads the local after the call and then pops it. The steps
here:

* the local's facts at the call: a block the caller made, which holds
  `(bstr){0}` (`NullBstrIn`, `NullBstrIn.of_block`), in another block
  than every view the caller has (`OtherView.fresh`);
* the callee's theorem, as the caller states it again for such a local
  (`blocks.rs`'s `at_local`): the callee leaves there a view that points
  into the block of one of its `bstr` arguments, or `(bstr){0}` as it was
  (`SlotOrNull`); the callee's own proof takes the local apart
  (`null_in_cases`) and ends at that fact (`null_slot_leaf`);
* the caller's reads after the call: of the local (`slot_s_add`,
  `BstrIn.s_load_len`, `NullBstrIn.s_load_len`, `slot_s_loadAgg`), and of
  its other locals, which the call does not write
  (`UnchangedIn.get_other` with `Equiv/Copy.lean`'s `run_*_local`);
* the caller's leaf: the call wrote only the local, which the pop ends, so
  the caller's memory is `Unchanged` (`unchanged_of_butIn`).

Only the theorems of such callers import this module: its steps are tried
first where it is imported.
-/

namespace Equiv
open Achates

/-- The 16 bytes at `p` hold `(bstr){0}`, which the port has as the empty
slice `s`, and the C side may write them: a local its caller zeroed. -/
def NullBstrIn (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  ∃ b o v, p = .obj b o ∧ AccessOk m b o 16 8 true ∧ bytesAt m b o 16 = v.bytes ∧ NullBstr v s

/-- What a callee given 16 bytes that hold `(bstr){0}` leaves there: a view
that points into the block of one of `args`, or `(bstr){0}` as it was. -/
def SlotOrNull (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (args : List Agg) :
    Prop :=
  (BstrIn m p s ∧ SlotView m p args) ∨ NullBstrIn m p s

theorem AccessOk.read {m : Mem} {b : Nat} {o : Int} {n al : Nat} (h : AccessOk m b o n al true) :
    AccessOk m b o n al false := by
  unfold AccessOk at h ⊢
  cases hb : m.blocks[b]? with
  | none => rw [hb] at h; exact h.elim
  | some blk =>
    rw [hb] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun hf => absurd hf (by decide), h.2.2.2.2⟩

/-! ## The local at the call -/

/-- A block the caller made and zeroed, as `NullBstrIn` has it. -/
theorem NullBstrIn.of_block {m : Mem} {b : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
      blk.data.size = 16 ∧ blk.align % 8 = 0 ∧ Agg.get Ptr ⟨blk.data⟩ 0 = .ok .null ∧
      Agg.get U64 ⟨blk.data⟩ 8 = .ok (UInt.ofNat 64 0))
    (hs : s.val = []) : NullBstrIn m (.obj b 0) s := by
  obtain ⟨blk, hb, hl, hro, hsz, hal, hp, hn⟩ := h
  refine ⟨b, 0, ⟨blk.data⟩, rfl, ?_, ?_, hsz, hp, hn, hs⟩
  · unfold AccessOk
    rw [hb]
    exact ⟨hl, le_refl _, by omega, fun _ => hro, Or.inr ⟨by decide, hal⟩⟩
  · unfold bytesAt blockOf
    rw [hb]
    simp only [Option.getD_some]
    rw [show (0 : Int).toNat + 16 = blk.data.size by omega]
    exact Array.extract_size

/-- A block made after the region a view points into is another block
than the view's. -/
theorem OtherView.fresh {m : Mem} {v : Agg} {b' : Nat} {o' : Int} {xs : List Aeneas.Std.U8}
    (hv : Agg.get Ptr v 0 = .ok (.obj b' o')) (hr : Region m (.obj b' o') xs)
    {b : Nat} (hb : m.blocks.size ≤ b) (o : Int) : OtherView (.obj b o) v := by
  intro b1 o1 b2 o2 hp hv'
  cases hp
  rw [hv] at hv'
  cases hv'
  have := region_lt hr
  omega

/-- The 16 bytes of a `BstrIn` are a slot a callee may fill. -/
theorem BstrIn.toSlot {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m p s) : BstrSlot m p := by
  obtain ⟨b, o, _, hp, ha, -⟩ := h
  exact ⟨b, o, hp, ha⟩

/-- A local the caller made, as 16 bytes a callee may fill whatever they
hold, in a memory a call left `Unchanged` from one where the block is
known. -/
theorem BstrSlot.of_unchanged {M m : Mem} {b : Nat} (hU : Unchanged M m)
    (h : ∃ blk, M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
      blk.data.size = 16 ∧ blk.align % 8 = 0) : BstrSlot m (.obj b 0) := by
  obtain ⟨blk, hb, hl, hro, hsz, hal⟩ := h
  have hlt : b < M.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hm : m.blocks[b]? = some blk := by
    rw [hU.2.1 b hlt, ← hb, Array.getElem?_eq_getElem hlt]
  refine ⟨b, 0, rfl, ?_⟩
  unfold AccessOk
  rw [hm]
  exact ⟨hl, le_refl _, by omega, fun _ => hro, Or.inr ⟨by decide, hal⟩⟩

/-- A block made after the region of a C string is another block than
the string's. -/
theorem OtherBlock.fresh_cstr {m : Mem} {q : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hq : IsCStr m q s) {b : Nat} (hb : m.blocks.size ≤ b) (o : Int) :
    OtherBlock (.obj b o) q := by
  intro b1 o1 b2 o2 hp hq'
  cases hp
  subst hq'
  have := region_lt hq
  omega

/-- A block written to is another block than a read-only static object's,
which the initial memory holds and every memory that extends it. `h0` has
the static block's fields as `eff_run` leaves them (`static_region`). -/
theorem OtherBlock.static {m0 m : Mem} {b b' : Nat} {blk : Block}
    (h0 : ∃ d al' lv kd par dt, m0.blocks[b']? = some ⟨d, al', lv, true, kd, par, dt⟩)
    (hx : Extends m0 m) (hb : m.blocks[b]? = some blk) (hro : blk.readonly = false)
    (o o' : Int) : OtherBlock (.obj b o) (.obj b' o') := by
  obtain ⟨d, al', lv, kd, par, dt, h0⟩ := h0
  intro b1 o1 b2 o2 hp hq
  cases hp
  cases hq
  intro he
  subst he
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp h0).1
  have h1 := hx.2 b hlt
  rw [← Array.getElem?_eq_getElem hlt, h0, hb] at h1
  cases h1
  cases hro

/-- The block of a `BstrIn` may be written. -/
theorem BstrIn.writable {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m (.obj b o) s) : ∃ blk, m.blocks[b]? = some blk ∧ blk.readonly = false := by
  obtain ⟨b1, o1, v, hp, ha, -⟩ := h
  cases hp
  unfold AccessOk at ha
  split at ha
  · exact ⟨_, by assumption, ha.2.2.2.1 rfl⟩
  · exact ha.elim

/-! ## The local in the callee -/

theorem NullBstrIn.elim {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : NullBstrIn m p s) :
    ∃ b o v blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ b < m.blocks.size ∧
      blk.live = true ∧ 0 ≤ o ∧ o + 16 ≤ blk.data.size ∧ blk.readonly = false ∧
      o.toNat % 8 = 0 ∧ blk.align % 8 = 0 ∧ blk.data.extract o.toNat (o.toNat + 16) = v.bytes ∧
      CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = Agg.get Ptr v 0 ∧
      CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
        Agg.get U64 v 8 ∧
      NullBstr v s := by
  obtain ⟨b, o, v, hp, ha, hby, hv⟩ := h
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    obtain ⟨hl, h0, hn, hro, hal⟩ := ha
    have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [bytesAt, blockOf_eq hb] at hby
    have hal' : o.toNat % 8 = 0 ∧ blk.align % 8 = 0 := by
      rcases hal with hal | hal
      · omega
      · exact hal
    have h8 : (o + 8).toNat = o.toNat + 8 := by omega
    refine ⟨b, o, v, blk, hp, hb, hlt, hl, h0, hn, hro rfl, hal'.1, hal'.2, hby, ?_, ?_, hv⟩
    · show _ = CVal.decode (v.bytes.extract 0 (0 + 8))
      rw [← hby, extract_extract16 _ _ 0 8 (by omega)]
      simp only [Nat.add_zero]
    · show _ = CVal.decode (v.bytes.extract 8 (8 + 8))
      rw [← hby, extract_extract16 _ _ 8 8 (by omega), h8]
  · exact ha.elim

theorem NullBstrIn.access {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : NullBstrIn m (.obj b o) s) : AccessOk m b o 16 8 true := by
  obtain ⟨b', o', v, hp, ha, -⟩ := h
  cases hp
  exact ha

/-- The 16 bytes are a slot the callee may write a `bstr` into. -/
theorem NullBstrIn.slot {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : NullBstrIn m p s) : BstrSlot m p := by
  obtain ⟨b, o, v, hp, ha, -⟩ := h
  exact ⟨b, o, hp, ha⟩

theorem NullBstrIn.nil {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : NullBstrIn m p s) : s.length = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs⟩ := h
  simp only [Aeneas.Std.Slice.length, hs, List.length_nil]

/-- `NullBstrIn` in a memory that keeps the caller's blocks. -/
theorem NullBstrIn.frame {m m' : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : NullBstrIn m p s) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    NullBstrIn m' p s := by
  obtain ⟨b, o, v, hp, ha, hby, hv⟩ := h
  have hlt := accessOk_lt ha
  refine ⟨b, o, v, hp, ?_, ?_, hv⟩
  · unfold AccessOk at ha ⊢
    rw [hf b hlt]
    exact ha
  · simp only [bytesAt, blockOf, hf b hlt] at hby ⊢
    exact hby

theorem SlotOrNull.frame {m m' : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {args : List Agg} (h : SlotOrNull m p s args)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : SlotOrNull m' p s args := by
  rcases h with ⟨hin, hv⟩ | hn
  · exact .inl ⟨BstrIn.frame hin hf, SlotView.frame hv hf⟩
  · exact .inr (NullBstrIn.frame hn hf)

/-! ## The caller's reads after the call -/

/-- An address in the 16 bytes. -/
theorem slot_s_add {m : Mem} {b : Nat} {o : Int} {es : Nat} {i : Int}
    (ha : AccessOk m b o 16 8 true) (h0 : 0 ≤ i * es) (h16 : i * es ≤ 16) :
    (Ptr.add (.obj b o) es i).run m = .ok (.obj b (o + i * es), m) := by
  refine s_add ?_
  unfold AccessOk at ha
  unfold AddOk
  cases hb : m.blocks[b]? with
  | none => rw [hb] at ha; exact ha.elim
  | some blk =>
    rw [hb] at ha
    exact ⟨ha.1, by omega, by omega⟩

/-- The 16 bytes, as a `bstr` value. -/
theorem slot_s_loadAgg {m : Mem} {b : Nat} {o : Int} (ha : AccessOk m b o 16 8 true) :
    (Mem.loadAgg (.obj b o) 16 8).run m = .ok (⟨bytesAt m b o 16⟩, m) :=
  s_loadAgg (AccessOk.read ha)

/-- The `len` member of a view in the 16 bytes. -/
theorem BstrIn.s_load_len {m : Mem} {b : Nat} {o o' : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m (.obj b o) s) (ho : o' = o + 8) :
    (Mem.load U64 (.obj b o')).run m = .ok (UInt.ofNat 64 s.length, m) := by
  obtain ⟨b', o1, v, blk, hp, hb, -, hl, h0, hn, -, hal, hbal, -, -, hf8, hv, -⟩ :=
    BstrIn.elim h
  cases hp
  subst ho
  obtain ⟨-, q, -, hlen, -⟩ := hv
  refine run_load hb hl (by omega) (by show o + 8 + 8 ≤ _; omega) (.inr ⟨?_, ?_⟩) ?_
  · show (o + 8).toNat % 8 = 0
    omega
  · exact hbal
  · show CVal.decode (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) = _
    rw [hf8, hlen]

/-- The `len` member of `(bstr){0}` in the 16 bytes. -/
theorem NullBstrIn.s_load_len {m : Mem} {b : Nat} {o o' : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : NullBstrIn m (.obj b o) s) (ho : o' = o + 8) :
    (Mem.load U64 (.obj b o')).run m = .ok (UInt.ofNat 64 0, m) := by
  obtain ⟨b', o1, v, blk, hp, hb, -, hl, h0, hn, -, hal, hbal, -, -, hf8, hv⟩ :=
    NullBstrIn.elim h
  cases hp
  subst ho
  obtain ⟨-, -, hlen, -⟩ := hv
  refine run_load hb hl (by omega) (by show o + 8 + 8 ≤ _; omega) (.inr ⟨?_, ?_⟩) ?_
  · show (o + 8).toNat % 8 = 0
    omega
  · exact hbal
  · show CVal.decode (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) = _
    rw [hf8, hlen]

/-- The view a `BstrIn` holds, read whole. -/
theorem BstrIn.isBstr_at {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m (.obj b o) s) : IsBstr m ⟨bytesAt m b o 16⟩ s := by
  obtain ⟨b', o', v, hp, -, hby, hv, -⟩ := h
  cases hp
  rw [hby]
  exact hv

theorem SlotView.sameBlock {m : Mem} {b : Nat} {o : Int} {args : List Agg}
    (h : SlotView m (.obj b o) args) : SameBlock args ⟨bytesAt m b o 16⟩ := by
  obtain ⟨b', o', hp, -, hs⟩ := h
  cases hp
  exact hs

/-- A block the call does not write in: every region it may write is in
another block. -/
theorem UnchangedIn.get_other {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} (hb : b < m.blocks.size) (ha : ∀ r ∈ rs, ∃ b' o', r.1 = .obj b' o' ∧ b ≠ b') :
    m'.blocks[b]? = m.blocks[b]? := by
  obtain ⟨-, h2, -⟩ := hu
  obtain ⟨blk', hb', he, -, hd⟩ := h2 b hb
  rw [hb', Array.getElem?_eq_getElem hb]
  have hdata : blk'.data = m.blocks[b].data := by
    apply Array.ext_getElem?
    intro j
    refine hd j fun r hr => ?_
    obtain ⟨b', o', h1, h2⟩ := ha r hr
    rw [h1]
    exact Or.inl h2
  congr 1
  rw [← he, ← hdata]

/-- What a callee given the 16 bytes writes there: a compound literal
`(bstr){p, n}` whose `p` points into the block of one of `args`. -/
theorem lit_get_ptr {b' : Nat} {o' : Int} (x : Array MByte) :
    Agg.get Ptr ⟨CVal.encode (Ptr.obj b' o') ++ x⟩ 0 = .ok (.obj b' o') := by
  show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj b' o') ++ x).extract 0 (0 + 8)) = _
  rw [CStr.extract_append_left _ _ _ (CStr.size_encode_ptr _), CStr.decode_encode_obj]

theorem SlotView.store_lit {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc w0 : Nat}
    {b b' : Nat} {o o' ao : Int} {x : Array MByte} {args : List Agg} {a : Agg}
    (ha : AccessOk ⟨X, va, vl, vc, w0⟩ b o 16 8 true) (hx : x.size = 8) (hm : a ∈ args)
    (hab : Agg.get Ptr a 0 = .ok (.obj b' ao)) :
    SlotView ⟨X.modify b fun blk =>
        { blk with data := write blk.data o.toNat (CVal.encode (Ptr.obj b' o') ++ x) }, va, vl,
      vc, w0⟩ (.obj b o) args :=
  SlotView.store (v := ⟨CVal.encode (Ptr.obj b' o') ++ x⟩) ha
    (by show (CVal.encode (Ptr.obj b' o') ++ x).size = 16
        rw [Array.size_append, CStr.size_encode_ptr, hx])
    ⟨a, hm, b', ao, o', hab, lit_get_ptr x⟩

/-- `IsBstr` in a memory that keeps the caller's blocks. -/
theorem IsBstr.frame_blocks {m m' : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m v s) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    IsBstr m' v s := by
  obtain ⟨hs, p, hp, hl, hr⟩ := h
  exact ⟨hs, p, hp, hl, region_frame hr hf⟩

/-- Another local of the caller's, read after the call: the call writes
only in other blocks. -/
theorem UnchangedIn.s_loadAgg {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} {off : Int} {n al : Nat} (ha : ∀ r ∈ rs, ∃ b' o', r.1 = .obj b' o' ∧ b ≠ b')
    (h : AccessOk m b off n al false) :
    (Mem.loadAgg (.obj b off) n al).run m' =
      .ok (⟨(blockOf m b).data.extract off.toNat (off.toNat + n)⟩, m') := by
  have hg := UnchangedIn.get_other hu (accessOk_lt h) ha
  have h' : AccessOk m' b off n al false := by
    unfold AccessOk at h ⊢
    rw [hg]
    exact h
  rw [Equiv.s_loadAgg h']
  simp only [blockOf, hg]

/-! ## The caller's leaf -/

/-- The callee's frame past the caller's pop, where all the callee wrote is
in the caller's locals: the caller's memory is as it was. -/
theorem unchanged_of_butIn {m m' : Mem} {rs : List (Ptr × Nat)}
    (h : UnchangedInBut m m' rs [])
    (hrs : ∀ r ∈ rs, ∃ b o, r.1 = .obj b o ∧ m.blocks.size ≤ b) : Unchanged m m' := by
  have hu := unchangedIn_of_butIn h
  refine ⟨hu.1, fun i hi => ?_, hu.2.2⟩
  have := UnchangedIn.get_other hu hi fun r hr => by
    obtain ⟨b, o, h1, h2⟩ := hrs r hr
    exact ⟨b, o, h1, by omega⟩
  rw [this, Array.getElem?_eq_getElem hi]

/-- The caller's normal form in a memory a call left as it was
(`Unchanged`, as after `store_under`): the locals not in `L` are still
dead. -/
theorem but_unchanged {m M w : Mem} {L : List Nat} (h : Loop.UnchangedBut m M L)
    (hU : Unchanged M w) : Loop.UnchangedBut m w L := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨u1, u2, u3⟩ := hU
  refine ⟨by omega, fun i hi => ?_, fun i hi hk hL => ?_⟩
  · have hiM : i < M.blocks.size := by omega
    have h4 := h2 i hi
    rw [Array.getElem?_eq_getElem hiM] at h4
    rw [u2 i hiM, h4]
  · by_cases hiM : i < M.blocks.size
    · have h4 := u2 i hiM
      rw [Array.getElem?_eq_getElem hi] at h4
      rw [Option.some.inj h4]
      exact h3 i hiM hk hL
    · exact u3 i hi (by omega)

/-- A callee's frame for the caller: a region the callee may write in one
of the caller's locals is no part of the caller's frame. -/
theorem butIn_weaken {m m' : Mem} {rs rs' : List (Ptr × Nat)} {L : List Nat}
    (h : UnchangedInBut m m' rs' L)
    (hrs : ∀ r ∈ rs', r ∈ rs ∨ ∃ b o, r.1 = .obj b o ∧ m.blocks.size ≤ b) :
    UnchangedInBut m m' rs L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun i hi => ?_, h3⟩
  obtain ⟨blk', hb, he, hs, hd⟩ := h2 i hi
  refine ⟨blk', hb, he, hs, fun j hj => hd j fun r hr => ?_⟩
  rcases hrs r hr with hin | ⟨b, o, hp, hb'⟩
  · exact hj r hin
  · rw [hp]
    exact Or.inl (by omega)

theorem forall_mem_cons' {α : Type} {p : α → Prop} {a : α} {l : List α} (ha : p a)
    (hl : ∀ x ∈ l, p x) : ∀ x ∈ a :: l, p x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

theorem forall_mem_nil' {α : Type} (p : α → Prop) : ∀ x ∈ ([] : List α), p x := by
  intro x hx
  cases hx

end Equiv

/-! ## Steps -/

/-- The local's facts at the call: the 16 bytes the caller made and
zeroed hold `(bstr){0}`, which the port has as `&s[..0]`; a block the
caller made is another block than every view's, than a C string's and
than a `BstrIn` of the caller's; and both are 16 bytes a callee may fill
(`BstrSlot`). A block the caller may write is another block than a
read-only static object's. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| first
      | (target_is Equiv.NullBstrIn
         refine Equiv.NullBstrIn.of_block ?_ (by simp [List.slice])
         simp only [Array.getElem?_push, Array.size_push]
         simp
         refine ⟨?_, ?_, ?_⟩ <;> rfl)
      | (target_is Equiv.OtherView
         exact Equiv.OtherView.fresh (by assumption) (by assumption) (by omega) _)
      | (target_is Equiv.BstrSlot
         refine Equiv.BstrSlot.of_unchanged (by assumption) ?_
         simp only [Array.getElem?_push, Array.size_push]
         simp
         done)
      | (target_is Equiv.BstrSlot
         refine Equiv.BstrSlot.frame (m := $(Lean.mkIdent `m))
           (Equiv.BstrIn.toSlot (by assumption)) ?_
         loop_frame)
      | (target_is Equiv.OtherBlock
         exact Equiv.OtherBlock.fresh_cstr (by assumption) (by omega) _)
      | (target_is Equiv.OtherBlock
         obtain ⟨_m0, _h0, _hx⟩ := id $(Lean.mkIdent `h_statics)
         first
           | refine Equiv.OtherBlock.static ?_ _hx (by assumption) (by assumption) _ _
           | (obtain ⟨_blk, _hb, _hro⟩ := Equiv.BstrIn.writable (by assumption)
              refine Equiv.OtherBlock.static ?_ _hx _hb _hro _ _)
         clear * - _h0
         exact ⟨_, _, _, _, _, _, Equiv.Eff.init (by eff_run) _h0⟩)
      | (target_is Equiv.ApartAt
         exact Or.inl (by omega)))

/-- Takes a `NullBstrIn` hypothesis `h` apart, as `bstr_in_cases` does a
`BstrIn` one: the block `h_b`, offset `h_o` and the facts of the block,
the block as none of the locals, the slot (`h_slot`) the callee may
write, and the facts of `(bstr){0}`. `h_keep` keeps the whole. -/
macro "null_in_cases " h:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (h.getId.toString ++ s))
  `(tactic| (
      have $(mk "_keep") := $h:ident
      have $(mk "_slot") := Equiv.NullBstrIn.slot $h:ident
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_v"), $(mk "_blk"), $(mk "_eq"), $(mk "_get"),
        $(mk "_lt"), $(mk "_live"), $(mk "_o0"), $(mk "_osz"), $(mk "_ro"), $(mk "_al"),
        $(mk "_bal"), $(mk "_bytes"), $(mk "_f0"), $(mk "_f8"), $(mk "_null")⟩ :=
        Equiv.NullBstrIn.elim $h:ident
      subst $(mk "_eq")
      obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts $(mk "_lt")
      obtain ⟨_, _, _, _⟩ := $(mk "_null")))

open Lean Elab Tactic Meta in
/-- `measure_leaf` for a callee given 16 bytes that hold `(bstr){0}`
(`SlotOrNull`): `(bstr){0}` as it was, or the compound literal stored
(`BstrIn.store_lit`, `SlotView.store_lit`). Fails at once where the goal
has no `SlotOrNull`. -/
elab "null_measure_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless (goal.find? (·.isConstOf ``Equiv.SlotOrNull)).isSome do
      throwError "null_measure_leaf: no `SlotOrNull` in the goal"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "null_measure_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "null_measure_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 5 do throwError "null_measure_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => measure_written
      case hrest =>
        intro hf
        repeat' (first
          | (target_is Equiv.SlotOrNull
             refine Equiv.SlotOrNull.frame ?_ hf
             first
               | exact Or.inr (by assumption)
               | (refine Or.inl ⟨?_, ?_⟩
                  · refine Equiv.BstrIn.store_lit ?ha ?hr ?hz ?hn ?hne
                    case ha => exact Equiv.BstrSlot.access (by assumption)
                    case hr =>
                      simp only [Aeneas.Std.Slice.from_val]
                      exact Equiv.Loop.region_take (by assumption) _
                    case hz => measure_len
                    case hn => measure_len
                    case hne => assumption
                  · refine Equiv.SlotView.store_lit ?ha ?hx (List.mem_singleton.mpr rfl)
                      (by assumption)
                    case ha => exact Equiv.BstrSlot.access (by assumption)
                    case hx => simp [Equiv.Loop.size_encode_uint]))
          | (target_is Equiv.IsBstrOrNull
             first
               | exact Or.inr (Equiv.nullBstr_mk (by
                   simp only [Aeneas.Std.Slice.from_val, List.take_zero]))
               | (refine Or.inl ?_
                  view_isbstr))
          | (target_is Equiv.SameBlockOrNull
             first
               | exact Or.inl rfl
               | (refine Or.inr ?_
                  same_block))
          | (target_is And
             refine And.intro ?_ ?_))
        done)))

macro_rules | `(tactic| slot_leaf) => `(tactic| null_measure_leaf)

open Lean Elab Tactic Meta in
/-- A callee's facts about the caller's local after the call
(`SlotOrNull`), taken apart: the conjunction they are in, and the two
cases, each with its facts named (`hin`, `hsv`; `hnull` and the slice's
length 0), and the slice's length below `2 ^ 64`. Fails where there are
none. -/
elab "slot_or_null_facts" : tactic => withMainContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``And 2 && (ty.find? (·.isConstOf ``Equiv.SlotOrNull)).isSome then
      let h := mkIdent d.userName
      evalTactic (← `(tactic| obtain ⟨_, _⟩ := $h:ident))
      return
    if ty.isAppOfArity ``Equiv.SlotOrNull 4 then
      let h := mkIdent d.userName
      let y ← Term.exprToSyntax (ty.getArg! 2)
      evalTactic (← `(tactic| (
        have hylen := Equiv.length_lt $y
        simp only [Aeneas.Std.Slice.length, Nat.reducePow] at hylen
        rcases $h:ident with ⟨hin, hsv⟩ | hnull
        on_goal 1 =>
          have hbs := Equiv.BstrIn.isBstr_at hin
          have hsb := Equiv.SlotView.sameBlock hsv
        on_goal 2 => have hlen0 := Equiv.NullBstrIn.nil hnull)))
      return
  throwError "slot_or_null_facts: no `SlotOrNull` to take apart"

macro_rules | `(tactic| call_facts) => `(tactic| slot_or_null_facts)

/-- The conjuncts of `e`. -/
partial def Equiv.Slot.conjuncts (e : Lean.Expr) : List Lean.Expr :=
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else [e]

open Lean Elab Tactic Meta in
/-- A callee's facts about the 16 bytes it wrote (`BstrIn`, `SlotView`),
taken out of the conjunction they are in: each, with the view it holds read
whole (`BstrIn.isBstr_at`), the slice's length below `2 ^ 64` and the block
the view points into (`SlotView.sameBlock`). Fails where there are none. -/
elab "written_slot_facts" : tactic => do
  let slot (e : Expr) : Bool :=
    e.isAppOfArity ``Equiv.BstrIn 3 || e.isAppOfArity ``Equiv.SlotView 3
  let before ← withMainContext do return (← getLCtx).getFVarIds
  let mut split := false
  repeat
    let some h ← withMainContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty := (← instantiateMVars d.type).consumeMData
          unless ty.isAppOfArity ``And 2 do continue
          let cs := Equiv.Slot.conjuncts ty
          unless cs.any slot do continue
          if cs.any (·.isAppOf ``Equiv.SlotOrNull) then continue
          if (ty.getArg! 0).isAppOf ``Equiv.IsBstr then continue
          return some d.fvarId
        return none
      | break
    let g ← getMainGoal
    let gs ← g.cases h
    replaceMainGoal (gs.map (·.mvarId)).toList
    split := true
  unless split do throwError "written_slot_facts: no callee's facts about the 16 bytes it wrote"
  withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail || before.contains d.fvarId then continue
      let ty := (← instantiateMVars d.type).consumeMData
      let h ← Term.exprToSyntax d.toExpr
      if ty.isAppOfArity ``Equiv.BstrIn 3 && (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        let y ← Term.exprToSyntax (ty.getArg! 2)
        evalTactic (← `(tactic| (
          have := Equiv.BstrIn.isBstr_at $h
          have hylen := Equiv.length_lt $y
          simp only [Aeneas.Std.Slice.length, Nat.reducePow] at hylen)))
      else if ty.isAppOfArity ``Equiv.SlotView 3 &&
          (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        evalTactic (← `(tactic| have := Equiv.SlotView.sameBlock $h))

macro_rules | `(tactic| call_facts) => `(tactic| written_slot_facts)

open Lean Elab Tactic Meta in
/-- The pair the port's call returned, taken apart where the port's side
takes it apart (`let (_, root) ← ..`, an `uncurry` or a `match`), so that
its test after the call is the port's next step. Fails where there is
none. -/
elab "pair_facts" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← whnfR (← instantiateMVars d.type)
    unless ty.isAppOfArity ``Prod 2 do continue
    let matched := goal.find? fun e =>
      (e.isAppOf ``Aeneas.Std.uncurry && e.getAppArgs.back? == some d.toExpr) ||
        ((e.getAppFn.constName?.map (Lean.Meta.isMatcherCore env)).getD false &&
          e.getAppArgs.contains d.toExpr)
    unless matched.isSome do continue
    let gs ← (← getMainGoal).cases d.fvarId
    replaceMainGoal (gs.map (·.mvarId)).toList
    evalTactic (← `(tactic| try simp only [Aeneas.Std.uncurry_apply_pair] at *))
    return
  throwError "pair_facts: no pair the port's side matches on"

macro_rules | `(tactic| call_facts) => `(tactic| pair_facts)


/-- Each region the callee may write is in another block than `b`: the
callee was given another local. -/
macro "blocks_apart" : tactic => `(tactic| (
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨_, _, rfl, by first | omega | (simp only [Array.size_push]; omega)⟩))

/-- The 16 bytes are a slot: a `BstrIn`, `NullBstrIn` or `BstrSlot`
hypothesis says so. -/
macro "slot_access" : tactic => `(tactic| first
    | exact Equiv.BstrIn.access (by assumption)
    | exact Equiv.NullBstrIn.access (by assumption)
    | exact Equiv.BstrSlot.access (by assumption))

/-- A step of the caller's around the call: `Mem.zero`, which the zeroed
local starts with; a read of the local after the call, by the callee's
facts about it; a read of another local, which the call does not write.
`sym_step_mem` tries it first where this module is imported. -/
macro "local_slot_step" : tactic => `(tactic| first
      | (goal_has Achates.Mem.zero
         simp only [Achates.Mem.zero, Achates.Mem.fill])
      | (rw [Equiv.slot_s_add ?ha ?h0 ?h16]
         case ha => slot_access
         case h0 => omega
         case h16 => omega)
      | (rw [Equiv.BstrIn.s_load_len ?h ?ho]
         case h => assumption
         case ho => omega)
      | (rw [Equiv.NullBstrIn.s_load_len ?h ?ho]
         case h => assumption
         case ho => omega)
      | (rw [Equiv.slot_s_loadAgg ?ha]
         case ha => slot_access)
      | (rw [Equiv.UnchangedIn.s_loadAgg ?hu ?ha ?hok]
         case hu => assumption
         case ha => blocks_apart
         case hok => (simp only [equiv_mem, equiv_loop, *] <;> omega)))

-- `sym_step_mem` has two definitions (`Equiv/Lemmas.lean`,
-- `Equiv/LoopTactic.lean`); the step goes first in each.
macro_rules (kind := tacticSym_step_mem) | `(tactic| sym_step_mem) => `(tactic| local_slot_step)
macro_rules (kind := tacticSym_step_mem_1) | `(tactic| sym_step_mem) => `(tactic| local_slot_step)

open Lean Elab Tactic Meta in
/-- The caller's leaf after a call that wrote only its local, which the
pop ends: the caller's memory is `Unchanged` (the callee's frame past the
kills, `unchanged_of_butIn`), a view the callee left in the local points
into the block of one of the callee's arguments, which the pop keeps
(`IsBstr.keep`), and an argument's view is as it was. Fails at once
without a callee's `UnchangedIn` on a memory the kills leave. -/
elab "local_pop_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    if (goal.find? (·.isConstOf ``Equiv.UnchangedIn)).isSome then
      throwError "local_pop_leaf: a function that writes through a pointer"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some un := goal.find? (·.isAppOfArity ``Equiv.Unchanged 2)
      | throwError "local_pop_leaf: no `Unchanged` in the goal"
    let mem := un.getArg! 1
    unless (mem.find? (·.isConstOf ``Equiv.kill)).isSome do
      throwError "local_pop_leaf: no pop"
    let mut found : Option (Expr × Expr × Expr) := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
      let m2 := ty.getArg! 1
      unless m2.isFVar do continue
      if (mem.find? (· == m2)).isSome then found := some (d.toExpr, m2, ty.getArg! 2)
    let some (hU, m2, rs) := found | throwError "local_pop_leaf: no callee frame"
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := Equiv.region_lt $h))
    let hUs ← Term.exprToSyntax hU
    let m2s ← Term.exprToSyntax m2
    let rss ← Term.exprToSyntax rs
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      refine Equiv.and_of_left ?hin ?hrest
      case hin =>
        refine Equiv.unchanged_of_butIn (rs := $rss) ?_ ?_
        · repeat (refine Equiv.butIn_kill ?_ (by first | omega | (simp only [Array.size_modify]; omega)))
          refine Equiv.butIn_trans ?_ $hUs
          locals_peel
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr
          exact ⟨_, _, rfl, by first | omega | (simp only [Array.size_push]; omega)⟩
      case hrest =>
        intro hUf
        repeat' (first
          | (target_is Equiv.IsBstr
             first
               | (refine Equiv.IsBstr.keep (m := $m2s) (by assumption) (by assumption) ?_
                  args_kept)
               | (refine Equiv.isBstr_at (m := $(mkIdent `m)) (by assumption)
                    (by with_reducible assumption) (by assumption) (by assumption) fun h => ?_
                  exact Equiv.unchanged_frame hUf _ h))
          | (target_is And
             refine And.intro ?_ ?_))
        done)))

macro_rules | `(tactic| slot_leaf) => `(tactic| local_pop_leaf)

open Lean Elab Tactic Meta in
/-- The caller's leaf after a callee that wrote one of the caller's locals
and a `bstr` through the caller's own pointer, where the caller then pops
its locals: the callee's frame past the kills, without the regions in the
locals (`butIn_weaken`), from the caller's normal form, or from a memory a
call left as it was after it (`but_unchanged`); the views the callee left,
kept (`IsBstr.keep`, `BstrIn.keep`). Fails at once without a callee's
`UnchangedIn` on a memory the kills leave. -/
elab "local_view_pop_leaf" : tactic => do
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    unless (goal.find? (·.isConstOf ``Equiv.UnchangedIn)).isSome do
      throwError "local_view_pop_leaf: no `UnchangedIn` in the goal"
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "local_view_pop_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    unless (mem.find? (·.isConstOf ``Equiv.kill)).isSome do
      throwError "local_view_pop_leaf: no pop"
    let mut found : Option (Expr × Expr × Expr × Expr) := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.UnchangedIn 3 do continue
      let m2 := ty.getArg! 1
      unless m2.isFVar do continue
      if (mem.find? (· == m2)).isSome then found := some (d.toExpr, ty.getArg! 0, m2, ty.getArg! 2)
    let some (hU, m0, m2, rs) := found | throwError "local_view_pop_leaf: no callee frame"
    let mut pre : Option Expr := none
    if m0.isFVar then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty := (← instantiateMVars d.type).consumeMData
        if ty.isAppOfArity ``Equiv.Unchanged 2 && ty.getArg! 1 == m0 then pre := some d.toExpr
      if pre.isNone then throwError "local_view_pop_leaf: no memory before the call"
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty.isAppOfArity ``Equiv.Region 3 && (ty.getArg! 1).isAppOfArity ``Achates.Ptr.obj 2 then
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := Equiv.region_lt $h))
    let hUs ← Term.exprToSyntax hU
    let m2s ← Term.exprToSyntax m2
    let rss ← Term.exprToSyntax rs
    let peel ← match pre with
      | some p => do
        let ps ← Term.exprToSyntax p
        `(tactic| (refine Equiv.but_unchanged ?_ $ps; locals_peel))
      | none => `(tactic| locals_peel)
    Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
      refine And.intro ?hin ?hrest
      case hin =>
        refine Equiv.unchangedIn_of_butIn ?_
        repeat (refine Equiv.butIn_kill ?_ (by first | omega | (simp only [Array.size_modify]; omega)))
        refine Equiv.butIn_weaken (rs' := $rss) (Equiv.butIn_trans ?_ $hUs) ?_
        · ($peel:tactic)
        · repeat (refine Equiv.forall_mem_cons' ?_ ?_
                  first
                    | exact Or.inr ⟨_, _, rfl, by first | omega | (simp only [Array.size_push]; omega)⟩
                    | exact Or.inl (by simp))
          exact Equiv.forall_mem_nil' _
      case hrest =>
        try casesm* _ ∧ _
        repeat' (first
          | (target_is Equiv.IsBstrOrNull
             refine Or.inl ?_)
          | (target_is Equiv.IsBstr
             refine Equiv.IsBstr.keep (m := $m2s) (by assumption) (by assumption) ?_
             args_kept)
          | (target_is Equiv.BstrIn
             refine Equiv.BstrIn.keep (m := $m2s) (by assumption) (by assumption) (by block_simp) ?_
             args_kept)
          | (target_is And
             refine And.intro ?_ ?_)
          | rfl)
        done)))

macro_rules | `(tactic| slot_leaf) => `(tactic| local_view_pop_leaf)
