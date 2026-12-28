import StreamEquiv.Backends
import StreamEquiv.FileSteps
import Equiv.CStrMoved
import Equiv.MetaPort
import Equiv.MadeHost

/-!
# The state of `stream_create_instance`

What the function is handed (`ArgsAt`) stays as it is while it makes its
stream (`ArgsAt.moved`), though the blocks that are only read (`K`) become
more: the texts of the new stream join them (`Tree.mono`). `Heap.moved` is
the step from the world of a function that made a struct (`Heap`) to what the
relations of `Tree.lean` take of a call (`Moved`).
-/

set_option maxRecDepth 8192

namespace Equiv
open Achates

/-- From `m`, where a function was called that may change no block, to the
world where it has made its struct: every new block is its own, and those
that were there are as they were. -/
theorem Heap.moved {m M : Mem} {b : Nat} {R : Rim} {E : List (Nat × Slot)} (h : Heap m 0 b R E M) (ho : R.own = [])
    (hp : ParentsIn m) (hd : ∀ i, ¬ R.dt i) (hf : ∀ i, ¬ R.far i)
    (hb : ∀ blk, M.blocks[b]? = some blk → blk.parent = none) (A : List Nat) :
    ∃ A', (∀ i ∈ A, i ∈ A') ∧ Moved m M A A' Nowhere := by
  have hsame : ∀ i (hi : i < m.blocks.size), M.blocks[i]? = some m.blocks[i] := fun i hi => by
    rw [h.old i hi (by rw [ho]; exact List.not_mem_nil), Array.getElem?_eq_getElem hi]
  refine ⟨A ++ (List.range M.blocks.size).filter (m.blocks.size ≤ ·), fun i hi => List.mem_append_left _ hi,
    ⟨h.size, fun i hi _ => ⟨_, hsame i hi, rfl, rfl, fun _ _ => rfl⟩, fun i hi => ?_, fun i hi hn => ?_,
      fun i hi h_ge hn => ?_, fun i hi hl => ?_, fun i q _ hq _ _ hl _ _ hq' hd => ?_⟩⟩
  · refine (List.mem_append.mp hi).imp_right fun h => ?_
    simpa using (List.mem_filter.mp h).2
  · exact absurd (List.mem_append_left _ hi) hn
  · exact absurd (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using h_ge⟩)) hn
  · by_cases him : i < m.blocks.size
    · left
      have := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans (hsame i him))
      rw [this] at hl ⊢
      exact ⟨him, hl, rfl, rfl, rfl⟩
    · right
      have hbk := Array.getElem?_eq_getElem hi
      rcases h.new i _ (by omega) hbk hl with ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | h1
      · exact ⟨by omega, h1.2.2, fun q hq => by rw [h2] at hq; cases hq⟩
      · refine ⟨by omega, h1.resolve_right (hd i), fun q hq => ⟨h.parents i hi hl q hq, .inr ?_⟩⟩
        cases h2 with
        | root =>
          rw [hb _ (Array.getElem?_eq_getElem hi)] at hq
          cases hq
        | child hb' _ _ hq' hj =>
          obtain rfl := Option.some.inj (hbk.symm.trans hb')
          rw [hq] at hq'
          cases hq'
          exact h.tree_new ho hp hj
      · exact absurd h1 (hf i)
  · have := (Array.getElem?_eq_getElem hq').symm.trans (hsame q hq)
    rw [Option.some.inj this, hl] at hd; cases hd

namespace StreamGen
open rmpv_stream

/-- The block of a range of bytes. -/
theorem region_lt {m : Mem} {p : Ptr} {s : List Aeneas.Std.U8} (h : Region m p s) :
    ∃ i o, p = .obj i o ∧ i < m.blocks.size ∧ Region m (.obj i o) s := by
  obtain ⟨i, o, blk, rfl, h1, h2⟩ := h
  exact ⟨i, o, rfl, (Array.getElem?_eq_some_iff.mp h1).1, i, o, blk, rfl, h1, h2⟩

theorem region_of_block {m m' : Mem} {i : Nat} {o : Int} {s : List Aeneas.Std.U8}
    (hs : m'.blocks[i]? = m.blocks[i]?) (h : Region m (.obj i o) s) : Region m' (.obj i o) s := by
  obtain ⟨i, o, blk, he, h1, h2⟩ := h
  cases he
  exact ⟨i, o, blk, rfl, hs.trans h1, h2⟩

section
variable {wd : World} {K K' : Nat → Prop} {m m' : Mem} {b b' i : Nat} {p : Ptr} {v : stream_h.Stream}
  {G N A' : List Nat} {a : stream_h.StreamOpenArgs}

/-! ### More blocks that are only read -/

theorem StrIn.mono (hK : ∀ i, K i → K' i) {o : Int} {s : List Aeneas.Std.U8} (h : StrIn K m p o s) :
    StrIn K' m p o s := by
  obtain ⟨c, i, h1, h2, h3, h4⟩ := h
  exact ⟨c, i, h1, h2, hK c h3, h4⟩

theorem OptStrIn.mono (hK : ∀ i, K i → K' i) {o : Int} {s : Option (List Aeneas.Std.U8)} (h : OptStrIn K m p o s) :
    OptStrIn K' m p o s := by
  cases s with
  | none => exact h
  | some s => exact StrIn.mono hK h

theorem At.mono (hK : ∀ i, K i → K' i) {n : Nums} {q pp : Ptr} (h : At wd.names K m b v n q pp) :
    At wd.names K' m b v n q pp := by
  obtain ⟨h1, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16⟩, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9.mono hK, f10.mono hK, f11.mono hK, f12.mono hK, f13.mono hK,
    f14.mono hK, f15.mono hK, f16⟩, h3, h4, h5, h6, h7⟩

theorem Node.mono (hK : ∀ i, K i → K' i)
    {B B' : Ptr → backend.FillBufferFn → backend.SeekFn → backend.GetSizeFn → backend.Priv → List Nat → Prop}
    (hB : ∀ {pp f s g pv P}, B pp f s g pv P → B' pp f s g pv P) (h : Node B wd K m p v N) :
    Node B' wd K' m p v N := by
  obtain ⟨b, r, pp, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨b, r, pp, P, h1, h2, h3.mono hK, h4, hB h5⟩

theorem Leaf.mono (hK : ∀ i, K i → K' i) {pp : Ptr} {f : backend.FillBufferFn} {s : backend.SeekFn}
    {g : backend.GetSizeFn} {pv : backend.Priv} {P : List Nat} (h : Leaf wd K m pp f s g pv P) :
    Leaf wd K' m pp f s g pv P := by
  rcases h with h | ⟨b, i, j, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨b, i, j, w, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hK i h11⟩)
  · exact .inr (.inr h)

theorem Backing.mono (hK : ∀ i, K i → K' i) : ∀ {d : Nat} {pp : Ptr} {f : backend.FillBufferFn}
    {s : backend.SeekFn} {g : backend.GetSizeFn} {pv : backend.Priv} {P : List Nat},
    Backing wd K m d pp f s g pv P → Backing wd K' m d pp f s g pv P := by
  intro d
  induction d with
  | zero => exact Leaf.mono hK
  | succ d ih =>
    intro pp f s g pv P h
    rcases h with h | ⟨b, w, ip, iv, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
      ⟨b, w, ip, a, iv, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ |
      ⟨b, w, ab, ps, Ns, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
    · exact .inl (h.mono hK)
    · exact .inr (.inl ⟨b, w, ip, iv, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.mono hK ih⟩)
    · exact .inr (.inr (.inl ⟨b, w, ip, a, iv, N, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13.mono hK ih⟩))
    · exact .inr (.inr (.inr ⟨b, w, ab, ps, Ns, h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨hK ab h10.1, h10.2⟩, h11, h12,
        h13, h14, h15, h16, fun j hv hp hN => ⟨(h17 j hv hp hN).1, (h17 j hv hp hN).2.mono hK ih⟩⟩))

theorem Tree.mono {d : Nat} (h : Tree wd K d m p v N) (hK : ∀ i, K i → K' i) (hN : ∀ i ∈ N, ¬ K' i) :
    Tree wd K' d m p v N :=
  ⟨h.node.mono hK (Backing.mono hK), h.nodup, fun i hi => ⟨(h.apart i hi).1, hN i hi⟩⟩

/-! ### The arguments, while the stream is made -/

theorem GlobalArg.moved {g : global.MpvGlobal} (h : GlobalArg wd K m p g) (hK : ∀ i, K i → K' i)
    (hs : ∀ i, K i → m'.blocks[i]? = m.blocks[i]?) : GlobalArg wd K' m' p g := by
  obtain ⟨h1, i, lg, rfl, h2, h3, h4⟩ := h
  exact ⟨h1, i, lg, rfl, hK i h2, fieldIs_of_block (hs i h2) h3, h4⟩

/-- The arguments a function was called with, which are not in the block `b`,
are the arguments of a stream it makes in the block `b'`. -/
theorem ArgsAt.moved (h : ArgsAt wd K G m b p a) (hm : Moved m m' [b] A' Nowhere)
    (hK : ∀ i, K i → i < m.blocks.size ∧ i ≠ b) (hK1 : ∀ i, K i → K' i)
    (hK2 : ∀ i, K' i → K i ∨ m.blocks.size ≤ i) (hb : b' = b ∨ m.blocks.size ≤ b') : ArgsAt wd K' G m' b' p a := by
  have hbn : ∀ i, i < m.blocks.size → i ≠ b → i ≠ b' := fun i h1 h2 => by
    rcases hb with rfl | hb
    · exact h2
    · omega
  have hs : ∀ i, i < m.blocks.size → i ≠ b → m'.blocks[i]? = m.blocks[i]? := fun i h1 h2 =>
    hm.same h1 (by simpa using h2) (fun _ h => h.elim)
  have hsK : ∀ i, K i → m'.blocks[i]? = m.blocks[i]? := fun i hi => hs i (hK i hi).1 (hK i hi).2
  have hlt : ∀ {i : Nat} {o : Int} {α : Type} [CVal α] {x : α}, FieldIs m (.obj i 0) o α x → i < m.blocks.size := by
    intro i o α _ x h
    exact fieldIs_lt h
  obtain ⟨ab, gp, cp, up, ip, sp, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hab := hlt h2
  have hs_a := hs ab hab h1
  refine ⟨ab, gp, cp, up, ip, sp, rfl, hbn ab hab h1, fieldIs_of_block hs_a h2, h3.moved hK1 hsK,
    fieldIs_of_block hs_a h4, h5, fieldIs_of_block hs_a h6, h7.mono hK1 hsK, fieldIs_of_block hs_a h8,
    fieldIs_of_block hs_a h9, h10, fieldIs_of_block hs_a h11, ?_⟩
  cases hsp : a.special_arg with
  | Null => rw [hsp] at h12; exact h12
  | Bstr w =>
    rw [hsp] at h12
    obtain ⟨h0, i, o, x, rfl, k1, k2, k3, k4, k5, k6⟩ := h12
    have hi : i < m.blocks.size := accessOk_lt k2
    have hs_i := hs i hi k1
    refine ⟨h0, i, o, x, rfl, hbn i hi k1, ?_, ?_, ?_, fun j o' hj => ?_, k6⟩
    · unfold AccessOk at k2 ⊢; rw [hs_i]; exact k2
    · unfold bytesAt blockOf at k3 ⊢; rw [hs_i]; exact k3
    · obtain ⟨g1, q, g2, g3, g4⟩ := k4
      obtain ⟨j, o', rfl, hj, g4⟩ := region_lt g4
      exact ⟨g1, _, g2, g3, region_of_block (hs j hj (k5 j o' g2)) g4⟩
    · obtain ⟨g1, q, g2, g3, g4⟩ := k4
      obtain ⟨j1, o1, rfl, h1, -⟩ := region_lt g4
      cases hj.symm.trans g2
      exact hbn j h1 (k5 j o' hj)
  | Concat ss =>
    rw [hsp] at h12
    obtain ⟨h0, i, rfl, c, ps, Ns, d, k1, k2, kc, k3, k4, k5, k6, k7, k8, k9, k10⟩ := h12
    have hs_i := hs i (hlt k3) k1
    refine ⟨fun hc => ?_, i, rfl, c, ps, Ns, d, ?_, hbn c kc k2, hm.lt kc, fieldIs_of_block hs_i k3, fieldIs_of_block hs_i k4, k5, k6, k7,
      k8, k9, fun j hv hp hN => ?_⟩
    · rw [← k8] at hc
      obtain ⟨N1, h3, h4⟩ := List.mem_flatten.mp hc
      obtain ⟨j, hN, rfl⟩ := List.getElem_of_mem h3
      rcases hb with rfl | hb
      · exact h0 (k8 ▸ List.mem_flatten.mpr ⟨_, h3, h4⟩)
      · have := (k10 j (by omega) (by omega) hN).2.apart b' h4
        omega
    · exact hbn i (hlt k3) k1
    · obtain ⟨g1, g2⟩ := k10 j hv hp hN
      have hmem : ∀ i ∈ Ns[j], i ∈ G := fun i hi => by
        rw [← k8]; exact List.mem_flatten.mpr ⟨_, List.getElem_mem hN, hi⟩
      refine ⟨fieldIs_of_block (hs c (hlt g1) k2) g1, ?_⟩
      refine (g2.moved hm (fun i hi => ⟨(hK i hi).1, by simpa using (hK i hi).2, fun _ h => h.elim⟩)
        fun i hi => ⟨by simpa using fun he : i = b => h0 (he ▸ hmem i hi), fun _ h => h.elim⟩).mono hK1 fun i hi hc => ?_
      have := g2.apart i hi
      exact (hK2 i hc).elim this.2 (by omega)

/-! ### The part of the URL that is the path -/

theorem slice_from_val {s y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : Aeneas.Std.core.slice.index.Slice.index (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) s
      { start := i } = .ok y) : y.val = s.val.drop i.val := by
  simp only [Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp
  · simp at h

theorem cstr_from_val {u y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Aeneas.Std.Usize}
    (h : stream.cstr_from u i = .ok y) : y.val = u.val.drop i.val := by
  unfold stream.cstr_from at h
  simp only [] at h
  split at h
  · exact slice_from_val h
  · rename_i hi
    have hle : u.val.length ≤ i.val := by scalar_tac
    rw [slice_from_val h, List.drop_of_length_le (by simp), List.drop_of_length_le hle]

/-- Where `match_proto` says the path starts is in the URL. -/
theorem match_proto_le {u p : Aeneas.Std.Slice Aeneas.Std.U8} {k : Aeneas.Std.Usize}
    (h : stream.match_proto u p = .ok (some k)) : k.val ≤ (Loop.cnt u.val).length := by
  unfold stream.match_proto at h
  rw [show @rmpv_stream.rmpv_misc.clib.strlen = @rmpv_misc.clib.strlen by with_unfolding_all rfl,
    show @rmpv_stream.rmpv_misc.clib.strncasecmp = @rmpv_misc.clib.strncasecmp by with_unfolding_all rfl,
    show @rmpv_stream.rmpv_misc.clib.strncmp = @rmpv_misc.clib.strncmp by with_unfolding_all rfl, Moved.strlen_cnt] at h
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  split at h
  · rename_i hl
    have hle := Moved.hcast_i32_le _ (Loop.cnt_lt p) hl
    generalize Aeneas.Std.UScalar.hcast Aeneas.Std.IScalarTy.I32 (Aeneas.Std.UScalar.ofNatCore (Loop.cnt p.val).length _) = l at h hl hle
    have hl' : 0 < l.val := hl
    have hlv := Moved.hcast_val l hl'
    obtain ⟨i2, h2, h⟩ := bind_eq_ok h
    split at h
    · rename_i hz
      subst hz
      have h3 := Moved.strncasecmp_zero h2 (by omega)
      obtain ⟨s1, h4, h⟩ := bind_eq_ok h
      have h5 := cstr_from_val h4
      obtain ⟨i4, h6, h⟩ := bind_eq_ok h
      split at h
      · rename_i hz
        subst hz
        rw [rmpv_misc.clib.strncmp, Moved.strncmp_loop_val] at h6
        have h7 := congrArg Aeneas.Std.IScalar.val (Aeneas.Std.Result.ok_injective h6)
        rw [Moved.ncmpI_val, h5] at h7
        have h8 := Moved.ncmp_zero_drop h7 (by decide) h3
        obtain ⟨i5, h9, h⟩ := bind_eq_ok h
        have h10 : i5.val = l.val + 3 := MetaPort.i32_add_ok h9
        cases Aeneas.Std.Result.ok_injective h
        have h11 := Moved.hcast_val i5 (by omega)
        have : (3#usize : Aeneas.Std.Usize).val = 3 := rfl
        omega
      · cases Aeneas.Std.Result.ok_injective h
    · cases Aeneas.Std.Result.ok_injective h
  · obtain ⟨s, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Aeneas.Std.Result.ok_injective h
    · cases Aeneas.Std.Result.ok_injective h
      exact Nat.zero_le _

end

end StreamGen
end Equiv
