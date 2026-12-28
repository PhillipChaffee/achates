import StreamEquiv.TreeStill
import Equiv.TreeApart
import Equiv.ReadBuf
import Equiv.ImageOmega
import Equiv.IcyPort
import StreamEquiv.TreeLeaf
import StreamEquiv.TreeFile

/-!
# `fill_buffer` of `stream_bstr.c`

`bs_fill_buffer` copies its `struct bstr` to a local and then bytes from
where it points to the caller's buffer. The theorem is of a stream whose
ring is not there, with a caller's buffer that need not hold anything yet:
what the function that calls through the pointer has.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m m0 M : Mem} {v : stream_h.Stream}
  {N0 : List Nat} {W : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P : List Nat} {n : Nums}

/-- The `priv` of `stream_bstr.c`: the bytes are in a block that no one
writes. -/
theorem Loose.bstr (h : Loose init wd K d m0 N0 W b q pp P v n m) (hf : v.fill_buffer = .BsFillBuffer) :
    ∃ c i j w, pp = .obj c 0 ∧ c ∈ P ∧ v.priv_ = .Bstr w ∧ StructAt m c 16 ∧ FieldIs m (.obj c 0) 0 Ptr (.obj i j) ∧
      FieldIs m (.obj c 0) 8 U64 (UInt.ofNat 64 w.data.val.length) ∧ Region m (.obj i j) w.data.val ∧ K i := by
  have key : ∀ {P : List Nat}, Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P → ∃ c i j w, pp = .obj c 0 ∧ c ∈ P ∧
      v.priv_ = .Bstr w ∧ StructAt m c 16 ∧ FieldIs m (.obj c 0) 0 Ptr (.obj i j) ∧
      FieldIs m (.obj c 0) 8 U64 (UInt.ofNat 64 w.data.val.length) ∧ Region m (.obj i j) w.data.val ∧ K i := by
    rintro P (⟨g2, -⟩ | ⟨c, i, j, w, rfl, rfl, g3, -, -, -, g4, g5, g6, g7, g8⟩ | ⟨_, _, _, -, -, -, g2, -⟩ |
      ⟨_, _, -, -, -, g2, -⟩ | ⟨_, _, -, -, -, g2, -⟩)
    case inr.inl => exact ⟨c, i, j, w, rfl, by simp, g3, g4, g5, g6, g7, g8⟩
    all_goals simp [hf] at g2
  have h1 := h.back
  cases d with
  | zero => exact key h1
  | succ d =>
    rcases h1 with h1 | ⟨_, _, _, _, _, -, -, -, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, -, g2, -⟩ | ⟨_, _, _, _, _, -, -, -, g2, -⟩
    · exact key h1
    all_goals simp [hf] at g2

/-- A member of the 16 bytes read from `c`, in the local `nb` they are
stored to. -/
theorem member_copied {α : Type} [CVal α] {m : Mem} {c nb : Nat} {k : Int} {x : α} (hw : Host.Writable m (.obj nb 0) 16 8)
    (ha : CVal.align α = 8) (hk : 0 ≤ k ∧ k + CVal.size α ≤ 16) (hk8 : k.toNat % 8 = 0) (hsz : (bytesAt m c 0 16).size = 16)
    (h : FieldIs m (.obj c 0) k α x) : FieldIs (wr m nb 0 (bytesAt m c 0 16)) (.obj nb 0) k α x := by
  have hw' : Host.Writable (wr m nb 0 (bytesAt m c 0 16)) (.obj nb 0) 16 8 :=
    hw.moved (moved_wr_at (W := fun i _ => i = nb) [] _ _ fun _ _ _ => rfl) (by simp)
  refine ⟨.obj nb k, hw'.add ⟨hk.1, by omega⟩, ?_⟩
  obtain ⟨cb, hc, h1, h2, h3, h4, h5⟩ := Equiv.Tree.fieldIs_blk.mp h
  have hacc : AccessOk m nb k (CVal.size α) (CVal.align α) false :=
    accessOk_read_of_write (hw.part (by omega) (.inr (by rw [ha]; exact ⟨by decide, hk8, by decide⟩)))
  rw [run_load_wr_bytesAt m m nb 0 k c 0 16 (Int.le_refl _) hk.1 (by omega) (Int.le_refl _) hsz, if_pos hacc]
  have e : CVal.decode (α := α) (bytesAt m c (0 + (k - 0)) (CVal.size α)) = .ok x := by
    rw [show (0 : Int) + (k - 0) = 0 + k by omega]
    simp only [bytesAt, blockOf_eq hc]
    exact h5
  rw [e]

end Equiv.StreamGen
/-! ## The port's side -/

namespace Equiv.StreamGen
open rmpv_stream Aeneas.Std
variable {v : stream_h.Stream}

theorem usize_max_eq : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  rw [Usize.max_def, Usize.numBits_def]; rfl

theorem usize_i64 {x : I64} (h : 0 ≤ x.val) (h1 : x.val ≤ Usize.max) : (IScalar.hcast .Usize x).val = x.val.toNat := by
  have hN : System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with h | h <;> omega
  have h2 : x.val < 2 ^ System.Platform.numBits := by
    have : Usize.max < 2 ^ System.Platform.numBits := by
      rw [usize_max_eq]
      have h := Nat.two_pow_pos System.Platform.numBits
      omega
    have : (Usize.max : Int) < 2 ^ System.Platform.numBits := by exact_mod_cast this
    omega
  have h3 : ((x.bv.signExtend System.Platform.numBits).toNat : Int) = x.bv.toInt % 2 ^ System.Platform.numBits := by
    have e : ∀ y : BitVec System.Platform.numBits, (y.toNat : Int) = y.toInt % 2 ^ System.Platform.numBits := by
      intro y
      rw [BitVec.toInt_eq_toNat_bmod]
      have := y.isLt
      push_cast
      rw [show ((2 : Int) ^ System.Platform.numBits) = ((2 ^ System.Platform.numBits : Nat) : Int) by push_cast; rfl, Int.bmod_emod]
      exact (Int.emod_eq_of_lt (by omega) (by exact_mod_cast this)).symm
    rw [e, BitVec.toInt_signExtend, Nat.min_eq_left hN]
    rw [show ((2 : Int) ^ System.Platform.numBits) = ((2 ^ System.Platform.numBits : Nat) : Int) by push_cast; rfl, Int.bmod_emod]
  have h4 : ((IScalar.hcast .Usize x).val : Int) = x.val % 2 ^ System.Platform.numBits := h3
  rw [Int.emod_eq_of_lt h h2] at h4
  omega

theorem vec_len_u64 (w : alloc.vec.Vec U8) : (UScalar.cast .U64 (alloc.vec.Vec.len w)).val = w.val.length := by
  rw [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
  refine Nat.mod_eq_of_lt ?_
  have h4 := w.property
  have h5 : Usize.max < 2 ^ 64 := by
    have h6 := Nat.two_pow_pos System.Platform.numBits
    have h7 : 2 ^ System.Platform.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide)
      (by rcases System.Platform.numBits_eq with h | h <;> omega)
    rw [usize_max_eq]
    omega
  exact Nat.lt_of_le_of_lt h4 h5

/-- The port's `bs_fill_buffer` where the position is in the bytes: the
smaller of what was asked for and what is left. -/
theorem bs_fill_port {w : stream_bstr.Priv} (hp : v.priv_ = .Bstr w) (h0 : 0 ≤ v.pos.val) (h1 : v.pos.val ≤ w.data.val.length)
    (t : Slice U8) (len : I32) (h2 : 0 < len.val) (h3 : len.val ≤ t.val.length) :
    ∃ (x : I32) (t' : Slice U8), x.val = min len.val (w.data.val.length - v.pos.val) ∧
      stream_bstr.bs_fill_buffer v t len = .ok (x, v, t') ∧
      t'.val = t.val.setSlice! 0 ((w.data.val.drop v.pos.val.toNat).take x.val.toNat) := by
  unfold stream_bstr.bs_fill_buffer
  simp only [stream_eta]
  rw [hp]
  dsimp only [lift]
  rw [if_neg (by scalar_tac)]
  simp only [bind_ok]
  have e1 := vec_len_u64 w.data
  have e2 : (IScalar.hcast .U64 v.pos).val = v.pos.val.toNat := by scalar_tac
  have e3 : (IScalar.hcast .U64 len).val = len.val.toNat := by scalar_tac
  have e4 : (IScalar.hcast .Usize v.pos).val = v.pos.val.toNat := usize_i64 h0 (by have := w.data.property; scalar_tac)
  rw [if_neg (show ¬ IScalar.hcast .U64 v.pos > UScalar.cast .U64 (alloc.vec.Vec.len w.data) by
    show ¬ (IScalar.hcast .U64 v.pos).val > (UScalar.cast .U64 (alloc.vec.Vec.len w.data)).val
    omega)]
  obtain ⟨left, hl, e5⟩ := spec_exists (UScalar.sub_spec (x := UScalar.cast .U64 (alloc.vec.Vec.len w.data)) (y := IScalar.hcast .U64 v.pos) (by omega))
  rw [hl]
  simp only [bind_ok]
  obtain ⟨x, hx, e6⟩ : ∃ x : I32, (if IScalar.hcast .U64 len > left then Result.ok (UScalar.hcast .I32 left) else Result.ok len) = .ok x ∧
      x.val = min len.val (w.data.val.length - v.pos.val) := by
    by_cases hc : IScalar.hcast .U64 len > left
    · have hc' : (IScalar.hcast .U64 len).val > left.val := hc
      refine ⟨_, if_pos hc, ?_⟩
      have := ImageOmega.i32_in len
      have e : (UScalar.hcast .I32 left).val = left.val := by
        change (left.bv.setWidth 32).toInt = (left.bv.toNat : Int)
        have h7 : left.bv.toNat < 2 ^ 31 := by change left.val < 2 ^ 31; omega
        rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, Int.bmod_def]
        split <;> omega
      omega
    · have hc' : ¬ (IScalar.hcast .U64 len).val > left.val := hc
      exact ⟨_, if_neg hc, by omega⟩
  rw [hx]
  simp only [bind_ok]
  have e7 := usize_i32 (x := x) (by omega)
  have hlen : (w.data.val.length : Int) ≤ Usize.max := by have := w.data.property; exact_mod_cast this
  rw [port_index_mut_to (by change _ ≤ t.val.length; omega)]
  simp only [bind_ok]
  obtain ⟨z, hz, e8⟩ := IcyPort.usize_add (x := IScalar.hcast .Usize v.pos) (y := IScalar.hcast .Usize x) (by omega)
  rw [hz]
  simp only [bind_ok]
  rw [port_vec_range ⟨by omega, by omega⟩]
  simp only [bind_ok]
  rw [Aeneas.Std.uncurry_apply_pair]
  rw [port_copy_range (by omega) (by omega) (by omega) (by omega)]
  simp only [bind_ok]
  refine ⟨x, _, e6, rfl, ?_⟩
  simp only [Slice.from_val]
  rw [slice_drop (i := v.pos.val) (j := x.val) (by omega) (by omega)]

/-- And where it is not. -/
theorem bs_fill_port_none {w : stream_bstr.Priv} (hp : v.priv_ = .Bstr w) (h : v.pos.val < 0 ∨ w.data.val.length < v.pos.val)
    (t : Slice U8) (len : I32) : stream_bstr.bs_fill_buffer v t len = .ok (0#i32, v, t) := by
  unfold stream_bstr.bs_fill_buffer
  simp only [stream_eta]
  rw [hp]
  dsimp only [lift]
  by_cases h0 : v.pos.val < 0
  · rw [if_pos (by scalar_tac)]
  · rw [if_neg (by scalar_tac)]
    simp only [bind_ok]
    have e1 := vec_len_u64 w.data
    have e2 : (IScalar.hcast .U64 v.pos).val = v.pos.val.toNat := by scalar_tac
    exact if_pos (show (IScalar.hcast .U64 v.pos).val > (UScalar.cast .U64 (alloc.vec.Vec.len w.data)).val by omega)

end Equiv.StreamGen

/-! ## Both sides -/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat}

theorem bs_fills (m : Mem) (s q : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (hk : KeptIn init K m) (hs : Bare wd K d m s q v N) (hv : v.fill_buffer = .BsFillBuffer)
    (hw : Host.Writable m buf (SInt.toInt len).toNat 1) (ho : Outside K N buf) (h0 : 0 < SInt.toInt len)
    (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => ReadOf wd K d m s q N buf len t.val r m' y.1 y.2.1 y.2.2.val ∧ y.2.1 = withPriv v y.2.1.priv_)
      (fun fuel => Stream.Stream.Stream_bstr_c.bs_fill_buffer fuel s buf len) m (stream_bstr.bs_fill_buffer v t (i32 len)) := by
  obtain ⟨b, pp, P, rfl, rfl, hS0⟩ := hs.loose hk Nowhere
  obtain ⟨c, i, j, w, rfl, hcP, hp, hc, g1, g2, g3, hKi⟩ := hS0.bstr hv
  refine Sim.equal ?_
  unfold Stream.Stream.Stream_bstr_c.bs_fill_buffer
  refine Sim.scope (by decide) ?_
  intro nb M hnb hlt hm hl1
  have hS := hS0.enter hm (fun i j => i = nb ∨ Nowhere i j)
  have hn : nb ∉ b :: P := fun hc => absurd (hS0.apart _ hc).1 (by omega)
  have hK : ¬ K nb := fun hc => absurd (hS0.kept.1 _ hc) (by omega)
  obtain ⟨c', i', j', w', e1, -, e2, ⟨cb, hc1, hc2, hc3, hc4, -⟩, g1, g2, g3, hKi⟩ := hS.bstr hv
  cases e1
  rw [hp] at e2
  cases e2
  have hsz : (bytesAt M c 0 16).size = 16 := by simp [bytesAt, blockOf_eq hc1, hc3]
  have hacc : AccessOk M c 0 16 8 false := by
    unfold AccessOk
    rw [hc1]
    exact ⟨hc2, Int.le_refl _, by rw [hc3]; decide, nofun, .inr ⟨rfl, by rw [hc4]⟩⟩
  have hcp : (Mem.loadAgg (.obj c 0) 16 8).run M = .ok (⟨bytesAt M c 0 16⟩, M) := s_loadAgg hacc
  have hst : (Mem.storeAgg (.obj nb 0) ⟨bytesAt M c 0 16⟩ 8).run M = .ok ((), wr M nb 0 (bytesAt M c 0 16)) := by
    unfold Mem.storeAgg
    rw [run_storeBytes_if, if_pos (hl1.part (by rw [hsz]; decide) (.inr ⟨by decide, rfl, rfl⟩))]
  have f1 := member_copied hl1 (α := Ptr) rfl (k := 0) (by decide) rfl hsz g1
  have f2 := member_copied hl1 (α := U64) rfl (k := 8) (by decide) rfl hsz g2
  have hS1 := hS.local_bytes hn hK (fun _ => .inl rfl) 0 (bytesAt M c 0 16)
  refine Sim.step (hS.struct.struct.add 80 (by decide)) (Sim.step hS.struct.load_priv (Sim.step hcp (Sim.step hst ?_)))
  have hne : i' ≠ nb := fun h => hK (h ▸ hKi)
  replace g3 : Region (wr M nb 0 (bytesAt M c 0 16)) (.obj i' j') w.data.val :=
    (moved_wr_at (W := fun i _ => i = nb) [] _ _ fun _ _ _ => rfl).region (by simp) (fun _ h => hne h) g3
  generalize wr M nb 0 (bytesAt M c 0 16) = M1 at f1 f2 hS1 g3
  have hw1 : Host.Writable M1 buf (SInt.toInt len).toNat 1 :=
    (hw.moved hm (by simp)).moved hS1.moved fun c o he => (ho c o he).1
  have hend : ∀ (x : Aeneas.Std.I32) (t' : Aeneas.Std.Slice Aeneas.Std.U8) (M2 : Mem),
      Loose init wd K d M (b :: P) (fun i j => i = nb ∨ Span buf (SInt.toInt (imI32 x)).toNat i j) b q (.obj c 0) P v (numsOf v) M2 →
      BufFilled M2 buf (SInt.toInt len) (SInt.toInt (imI32 x)) t.val t'.val →
      Sim (fun (x : Achates.I32) (m' : Mem) (y : Aeneas.Std.Result (Aeneas.Std.I32 × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) =>
        ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) → Ret (fun r m' y => ReadOf wd K d m (.obj b 0) q (b :: P) buf len t.val r m' y.1 y.2.1 y.2.2.val ∧
          y.2.1 = withPriv v y.2.1.priv_) x m'' y)
      (fun _ => pure (imI32 x)) M2 (.ok (x, v, t')) := fun x t' M2 hL hF =>
    Sim.leaf fun m'' h2 => ⟨_, rfl, hS0.read_scoped hnb hlt hm hw hL hF rfl (Int.le_refl _) (by cases v; rfl) (by cases v; rfl) (h2 _ _ _ hL.moved)⟩
  have hnone : ∀ {g}, g = .ok (0#i32, v, t) → Sim (fun (x : Achates.I32) (m' : Mem) (y : Aeneas.Std.Result (Aeneas.Std.I32 × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) =>
        ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) → Ret (fun r m' y => ReadOf wd K d m (.obj b 0) q (b :: P) buf len t.val r m' y.1 y.2.1 y.2.2.val ∧
          y.2.1 = withPriv v y.2.1.priv_) x m'' y)
      (fun _ => (pure 0 : Achates.M I32)) M1 g := fun {g} hg => by
    subst hg
    exact hend 0#i32 t M1 (hS1.widen _ fun i j h => .inl (h.resolve_right id)) (BufFilled.none' hw1 (by change (0 : Int) ≤ _; omega) (Int.le_refl _) _)
  have hap := hS1.struct.struct.add 56 (by decide)
  have hpos := hS1.struct.load_pos
  have hcmp : 0 ≤ v.pos.val → (SInt.toU 64 (imI64 v.pos)).toNat = v.pos.val.toNat := fun h => by
    have e : (SInt.toU 64 (imI64 v.pos)).toNat = (Aeneas.Std.IScalar.hcast .U64 v.pos).val := rfl
    rw [e]
    scalar_tac
  have hL : (UInt.ofNat 64 w.data.val.length : U64).toNat = w.data.val.length := by
    have e := vec_len_u64 w.data
    have := (Aeneas.Std.UScalar.cast .U64 (Aeneas.Std.alloc.vec.Vec.len w.data)).bv.isLt
    have h : (Aeneas.Std.UScalar.cast .U64 (Aeneas.Std.alloc.vec.Vec.len w.data)).val < 2 ^ 64 := this
    change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hz : imI64 v.pos < SInt.toS 64 (0 : I32) ↔ v.pos.val < 0 := by
    change v.pos.val < (SInt.toS 64 (0 : I32)).toInt ↔ _
    rw [show (SInt.toS 64 (0 : I32)).toInt = 0 by decide]
  refine Sim.step hap (Sim.step hpos ?_)
  refine Sim.ite (fun h1 => ?_) fun h1 => ?_
  swap
  · refine hnone (bs_fill_port_none hp (.inl (hz.mp ?_)) _ _)
    by_contra h
    exact h1 (congrArg Bool.not (decide_eq_false h))
  have hneg : ¬ v.pos.val < 0 := fun h => by simp [hz.mpr h, numsOf] at h1
  clear h1
  replace hcmp := hcmp (by omega)
  refine Sim.step hap (Sim.step hpos (Sim.step (Equiv.Tree.FieldIs.runs f2).1 (Sim.step (Equiv.Tree.FieldIs.runs f2).2 ?_)))
  refine Sim.ite (fun h1 => ?_) fun h1 => ?_
  · have h2 : UInt.toNat _ < UInt.toNat _ := of_decide_eq_true h1
    simp only [numsOf, hcmp, hL] at h2
    exact hnone (bs_fill_port_none hp (.inr (by omega)) _ _)
  have h2 : ¬ UInt.toNat _ < UInt.toNat _ := of_decide_eq_false (Bool.eq_false_iff.mpr h1)
  simp only [numsOf, hcmp, hL] at h2
  clear h1
  obtain ⟨x, t', hx, hport, ht'⟩ := bs_fill_port hp (by omega) (by omega) t (i32 len) h0 hl
  rw [hport]
  have hx1 : x.val ≤ SInt.toInt len := by rw [hx]; exact Int.min_le_left _ _
  have hx0 : 0 ≤ x.val := by rw [hx]; exact Int.le_min.mpr ⟨Int.le_of_lt h0, by omega⟩
  have hx2 : x.val ≤ w.data.val.length - v.pos.val := by rw [hx]; exact Int.min_le_right _ _
  have hsub : (UInt.ofNat 64 w.data.val.length - SInt.toU 64 (imI64 v.pos) : U64).toNat = w.data.val.length - v.pos.val.toNat := by
    have key : ∀ a b : U64, b.toNat ≤ a.toNat → (a - b).toNat = a.toNat - b.toNat := fun a b h =>
      BitVec.toNat_sub_of_le (x := a.bv) (y := b.bv) h
    rw [key _ _ (by rw [hcmp, hL]; omega), hcmp, hL]
  have hnn : ∀ y : Aeneas.Std.I32, 0 ≤ y.val → (SInt.toU 64 (imI32 y)).toNat = y.val.toNat := fun y h => by
    have e : (SInt.toU 64 (imI32 y)).toNat = (Aeneas.Std.IScalar.hcast .U64 y).val := rfl
    rw [e]
    scalar_tac
  have hlen : (SInt.toU 64 len).toNat = (SInt.toInt len).toNat := hnn (i32 len) (Int.le_of_lt h0)
  have hd : ((w.data.val.drop v.pos.val.toNat).take x.val.toNat).length = x.val.toNat := by
    rw [List.length_take, List.length_drop]; omega
  have hz32 : ∀ z : U64, z.toNat = x.val.toNat → UInt.toS 32 z = imI32 x := fun z h => by
    have e : UInt.toS 32 z = ⟨BitVec.ofInt 32 (z.toNat : Int)⟩ := rfl
    rw [e, h, Int.toNat_of_nonneg hx0]
    exact congrArg SInt.mk (BitVec.ofInt_toInt (x := x.bv))
  obtain ⟨bb, oo, rfl, -⟩ := id hw1
  have hb1 := (ho bb oo rfl)
  obtain ⟨M2, hrun, hF, hmv⟩ := BufFilled.copy (s := t.val) (k := 0) (d := (w.data.val.drop v.pos.val.toNat).take x.val.toNat)
    (c := SInt.toU 64 (imI32 x)) (BufFilled.none' hw1 (Int.le_of_lt h0) (Int.le_refl _) t.val) (Int.le_refl _) hw1 hl
    (region_sub g3 v.pos.val.toNat x.val.toNat (o' := j' + v.pos.val) (by omega) (by omega)) (fun h => hb1.2 (h ▸ hKi))
    (by rw [hd]; exact hnn x hx0) (by rw [hd]; omega)
  rw [hd] at hF hmv
  have hadd : (Ptr.add (.obj i' j') 1 (SInt.toInt (imI64 v.pos))).run M1 = .ok (.obj i' (j' + v.pos.val), M1) := by
    obtain ⟨_, _, blk, he, hb, hl, h0, hsz, -⟩ := g3
    cases he
    have := run_add (off := j') (es := 1) (i := v.pos.val) hb hl (by omega) (by omega)
    rw [show SInt.toInt (imI64 v.pos) = v.pos.val from rfl, this]
    simp
  have hgo : Sim (fun (x : Achates.I32) (m' : Mem) (y : Aeneas.Std.Result (Aeneas.Std.I32 × stream_h.Stream × Aeneas.Std.Slice Aeneas.Std.U8)) =>
        ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) → Ret (fun r m' y => ReadOf wd K d m (.obj b 0) q (b :: P) (.obj bb oo) len t.val r m' y.1 y.2.1 y.2.2.val ∧
          y.2.1 = withPriv v y.2.1.priv_) x m'' y)
      (fun _ => Mem.load Ptr (.obj nb 0) >>= fun t21 => Ptr.add (.obj b 0) 1 56 >>= fun t22 => Mem.load I64 t22 >>= fun t23 =>
        Ptr.add t21 1 (SInt.toInt t23) >>= fun t24 => Libc.memcpy (.obj bb oo) t24 (SInt.toU 64 (imI32 x)) >>= fun _ => (pure (imI32 x) : Achates.M I32))
      M1 (.ok (x, v, t')) := by
    refine Sim.step f1.load0 (Sim.step hap (Sim.step hpos (Sim.step hadd ?_)))
    rw [show oo + (0 : Int) = oo by omega] at hrun hmv
    refine Sim.step hrun ?_
    rw [show (0 : Int) + (x.val.toNat : Int) = x.val by omega] at hF
    refine hend x t' M2 (hS1.wrote hmv (fun i j h => ?_) _ (fun i j h => .inl (h.resolve_right id)) fun i j h => .inr h) ?_
    · obtain ⟨rfl, -⟩ := h
      exact hb1
    · rw [ht']
      exact hF
  have hx' : (x.val : Int) = min (SInt.toInt len) (w.data.val.length - v.pos.val) := hx
  refine Sim.step (Equiv.Tree.FieldIs.runs f2).1 (Sim.step (Equiv.Tree.FieldIs.runs f2).2 (Sim.step hap (Sim.step hpos ?_)))
  refine Sim.ite (fun h1 => ?_) fun h1 => ?_
  · have h3 : UInt.toNat _ < UInt.toNat _ := of_decide_eq_true h1
    simp only [numsOf] at h3
    rw [hsub, hlen] at h3
    refine Sim.step (Equiv.Tree.FieldIs.runs f2).1 (Sim.step (Equiv.Tree.FieldIs.runs f2).2 (Sim.step hap (Sim.step hpos ?_)))
    simp only [numsOf]
    rw [hz32 _ (show _ = x.val.toNat by rw [hsub]; omega)]
    exact hgo
  · have h3 : ¬ UInt.toNat _ < UInt.toNat _ := of_decide_eq_false (Bool.eq_false_iff.mpr h1)
    simp only [numsOf] at h3
    rw [hsub, hlen] at h3
    dsimp only
    rw [hz32 _ (show (SInt.toU 64 len).toNat = x.val.toNat by rw [hlen]; omega)]
    exact hgo

end Equiv.StreamGen
