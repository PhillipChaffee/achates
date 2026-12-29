import StreamRec
import Equiv.SimPort
import Equiv.CStrBack
import Equiv.TaGrow
import Equiv.Asprintf
/-!
# The port's `printf`

`crates/stream/src/printf.rs` builds the text of a format piece by piece:
`conv_s` is `%s` and `%.*s`, `put` appends a piece while the text stays
below 2^31 bytes, as `vsnprintf`'s `int` result asks. These are its steps
by the bytes they give.
-/
namespace Equiv.PrintPort
open Aeneas.Std (Slice U8 I32 Usize UScalar IScalar Result)

theorem strlen_ok (v : Slice U8) :
    rmpv_stream.rmpv_misc.clib.strlen v =
      .ok (UScalar.ofNatCore (Loop.cnt v.val).length (Loop.cnt_lt v)) := by
  rw [show @rmpv_stream.rmpv_misc.clib.strlen = @rmpv_misc.clib.strlen by with_unfolding_all rfl]
  unfold rmpv_misc.clib.strlen
  exact Loop.strlen_loop_cnt v

/-- The bytes of `s` before its first NUL, `cnt`, are those `printf` prints
of all of `s`. -/
theorem cut_whole (s : List U8) : cut s s.length = Loop.cnt s := by
  unfold cut Loop.cnt
  rw [List.take_length]

theorem hcast_len (v : Slice U8) (h : v.length < 2 ^ 31) :
    (UScalar.hcast .I32 (Slice.len v) : I32).val = (v.length : Int) := by
  rw [show (UScalar.hcast .I32 (Slice.len v) : I32).val =
    ((Slice.len v).bv.setWidth 32).toInt from rfl]
  have h3 : (Slice.len v).bv.toNat = v.length := by simp
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, h3, Int.bmod_def]
  split <;> omega

/-- `%.*s` with the length of the bytes. -/
theorem conv_s_ok (v : Slice U8) (h : v.length < 2 ^ 31) :
    ∃ y, rmpv_stream.printf.conv_s v (UScalar.hcast .I32 (Slice.len v)) = .ok y ∧
      y.val = cut v.val v.length := by
  have hl := hcast_len v h
  have hle := Loop.cnt_length_le v.val
  have hn : (IScalar.hcast .Usize (UScalar.hcast .I32 (Slice.len v) : I32)).val = v.length := by
    rw [Loop.hcast_usize _ (by omega), UScalar.ofNatCore_val_eq, hl]
    omega
  unfold rmpv_stream.printf.conv_s
  rw [strlen_ok, Aeneas.Std.bind_ok]
  have h0 : (UScalar.hcast .I32 (Slice.len v) : I32) ≥ 0#i32 := by
    show (0 : Int) ≤ _
    omega
  have h1 : ¬ IScalar.hcast .Usize (UScalar.hcast .I32 (Slice.len v) : I32) <
      UScalar.ofNatCore (Loop.cnt v.val).length (Loop.cnt_lt v) := by
    show ¬ (_ < _)
    simp only [UScalar.lt_equiv, hn, UScalar.ofNatCore_val_eq]
    exact Nat.not_lt.mpr hle
  rw [ite_eq_left h0]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  rw [ite_eq_right h1, Aeneas.Std.bind_ok]
  obtain ⟨y, hy, hv⟩ := index_to_ok v (UScalar.ofNatCore (Loop.cnt v.val).length (Loop.cnt_lt v))
    (by rw [UScalar.ofNatCore_val_eq]; exact hle)
  refine ⟨y, hy, hv.trans ?_⟩
  rw [UScalar.ofNatCore_val_eq, cut_whole]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

/-- A piece appended, while the text is below 2^31 bytes. -/
theorem put_ok (t : rmpv_stream.printf.Text) (p : Slice U8) (hf : t.fits = true)
    (h : t.out.val.length + p.length < 2 ^ 31) :
    ∃ t', rmpv_stream.printf.put t p = .ok t' ∧ t'.fits = true ∧
      t'.out.val = t.out.val ++ p.val := by
  have hm : (IScalar.hcast .Usize Aeneas.Std.core.num.I32.MAX).val = 2 ^ 31 - 1 := by
    rw [Loop.hcast_usize _ (by decide), UScalar.ofNatCore_val_eq]
    rfl
  obtain ⟨d, hd, hdv⟩ : ∃ d, (IScalar.hcast .Usize Aeneas.Std.core.num.I32.MAX -
      Aeneas.Std.alloc.vec.Vec.len t.out : Result Usize) = .ok d ∧
      d.val = 2 ^ 31 - 1 - t.out.val.length := by
    obtain ⟨d, hd, h1⟩ := spec_exists (Aeneas.Std.Usize.sub_spec
      (x := IScalar.hcast .Usize Aeneas.Std.core.num.I32.MAX) (y := Aeneas.Std.alloc.vec.Vec.len t.out)
      (by rw [hm]; simp; omega))
    refine ⟨d, hd, ?_⟩
    rw [hm] at h1
    have h2 : (Aeneas.Std.alloc.vec.Vec.len t.out).val = t.out.val.length := by simp
    rw [h2] at h1
    omega
  unfold rmpv_stream.printf.put rmpv_stream.printf.fits
  rw [ite_eq_left hf]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hd]
  have hle : Slice.len p ≤ d := by
    simp only [UScalar.le_equiv, Slice.len_val, hdv]
    omega
  simp only [hle, decide_true, if_true]
  rw [extend_from_slice_u8 _ _ (by
    have : p.val.length = p.length := rfl
    omega)]
  simp only [Aeneas.Std.bind_ok]
  exact ⟨_, rfl, hf, by rw [Aeneas.Std.alloc.vec.Vec.from_val]⟩

theorem deref_val (v : Aeneas.Std.alloc.vec.Vec U8) :
    (Aeneas.Std.alloc.vec.Vec.deref v).val = v.val := by
  unfold Aeneas.Std.alloc.vec.Vec.deref
  exact Slice.from_val ..

/-- The bytes of a vector that took more. -/
theorem extend_val {v w : Aeneas.Std.alloc.vec.Vec U8} {s : Slice U8}
    (h : Aeneas.Std.alloc.vec.Vec.extend_from_slice Aeneas.Std.core.clone.CloneU8 v s = .ok w) :
    w.val = v.val ++ s.val := by
  unfold Aeneas.Std.alloc.vec.Vec.extend_from_slice at h
  split at h
  · simp only [list_clone_u8, result_bind_ok] at h
    cases Aeneas.Std.Result.ok_injective h
    rw [Aeneas.Std.alloc.vec.Vec.from_val]
  · exact absurd h Aeneas.Std.fail_not_ok

/-- Two `%.*s` with plain bytes after each, whose text is below 2^31
bytes: what the port goes on with. -/
theorem pair_text {n v c d : Slice U8}
    (h : n.length + v.length + c.length + d.length < 2 ^ 31) :
    ∃ x : Aeneas.Std.alloc.vec.Vec U8,
      x.val = cut n.val n.length ++ (c.val ++ (cut v.val v.length ++ d.val)) ∧
      x.val.length < 2 ^ 31 ∧
      ∀ {β : Type} (k : Option (Aeneas.Std.alloc.vec.Vec U8) → Result β), (Aeneas.Std.bind rmpv_stream.printf.text_new fun t =>
        Aeneas.Std.bind (rmpv_stream.printf.conv_s n (UScalar.hcast .I32 (Slice.len n))) fun s4 =>
        Aeneas.Std.bind (rmpv_stream.printf.put t s4) fun t1 =>
        Aeneas.Std.bind (rmpv_stream.printf.put t1 c) fun t2 =>
        Aeneas.Std.bind (rmpv_stream.printf.conv_s v (UScalar.hcast .I32 (Slice.len v))) fun s6 =>
        Aeneas.Std.bind (rmpv_stream.printf.put t2 s6) fun t3 =>
        Aeneas.Std.bind (rmpv_stream.printf.put t3 d) fun t4 =>
        Aeneas.Std.bind (rmpv_stream.printf.done t4) k) = k (some x) := by
  have hle : ∀ s : Slice U8, (cut s.val s.length).length ≤ s.length := fun s => by
    rw [cut_whole]
    exact Loop.cnt_length_le s.val
  obtain ⟨s4, h4, hv4⟩ := conv_s_ok n (by omega)
  obtain ⟨s6, h6, hv6⟩ := conv_s_ok v (by omega)
  have l4 : s4.length ≤ n.length := by
    show s4.val.length ≤ _
    rw [hv4]; exact hle n
  have l6 : s6.length ≤ v.length := by
    show s6.val.length ≤ _
    rw [hv6]; exact hle v
  have e4 : s4.val.length = s4.length := rfl
  have e6 : s6.val.length = s6.length := rfl
  have ec : c.val.length = c.length := rfl
  have ed : d.val.length = d.length := rfl
  obtain ⟨t1, h1, f1, v1⟩ := put_ok
    { out := Aeneas.Std.alloc.vec.Vec.new U8, fits := true } s4 rfl (by simp; omega)
  have v1' : t1.out.val = s4.val := by rw [v1]; simp
  obtain ⟨t2, h2, f2, v2⟩ := put_ok t1 c f1 (by rw [v1']; omega)
  obtain ⟨t3, h3, f3, v3⟩ := put_ok t2 s6 f2 (by rw [v2, v1', List.length_append]; omega)
  obtain ⟨t4, h5, f4, v4⟩ := put_ok t3 d f3 (by
    rw [v3, v2, v1', List.length_append, List.length_append]; omega)
  refine ⟨t4.out, ?_, ?_, ?_⟩
  · rw [v4, v3, v2, v1', hv4, hv6]
    simp only [List.append_assoc]
  · rw [v4, v3, v2, v1']
    simp only [List.length_append]
    omega
  · intro β k
    unfold rmpv_stream.printf.text_new rmpv_stream.printf.done
    simp only [Aeneas.Std.bind_ok, h4, h1, h2, h6, h3, h5, f4, if_true]

end Equiv.PrintPort
