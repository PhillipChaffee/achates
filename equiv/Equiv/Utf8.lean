import Mathlib.Tactic.IntervalCases
import Equiv.FrameTactic
import Equiv.Contracts
import Equiv.TaBuf
import Equiv.TaLoop
import Equiv.TaEnded
/-!
The template of a function that appends the UTF-8 bytes of a code point
to a talloc `bstr` (`mp_append_utf8_bstr`, `src/equiv/sides/utf8.rs`): C
writes them into a local `char data[8]` with libavutil's `PUT_UTF8`, one
byte below 128 and otherwise a first byte from `av_log2` and a loop over
the rest, six bits at a time, then appends `(bstr){data, p - data}` with
`bstr_xappend`. The port fills an array of eight bytes the same way, in a
recursive loop, and appends the slice of it it filled.

The lemmas here are the values of `PUT_UTF8` on the two sides; the
tactic `utf8_append` is the proof, over the steps of a frame of locals
(`Equiv/FrameTactic.lean`). Only the theorems of this template import
this module.
-/
namespace Equiv
open Achates

theorem utf8_lt128 (c : U32) : (decide (c < SInt.toU 32 (128 : I32)) = true) = (c.toNat < 128) := by
  simp only [decide_eq_true_eq]
  rfl

theorem utf8_lt128_r (c : U32) : (u32 c < 128#u32) = (c.toNat < 128) := by
  rfl

/-- The C byte of `PUT_UTF8`'s one-byte case is the port's. -/
theorem utf8_small_byte (c : U32) :
    u8OfI8 (UInt.toS 8 (UInt.toU 8 c)) = Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U8 (u32 c) := by
  simp only [u8OfI8, UInt.toS, UInt.toU, u32, Aeneas.Std.UScalar.cast]
  congr 1

/-- `log2 (x | 1) = log2 x` for `x ≥ 2`. -/
theorem log2_or_one (x : Nat) (h : 2 ≤ x) : Nat.log2 (x ||| 1) = Nat.log2 x := by
  have hx0 : x ≠ 0 := by omega
  have hk := Nat.log2_self_le hx0
  have hk2 := Nat.lt_log2_self (n := x)
  have hxle : x ≤ x ||| 1 := Nat.left_le_or
  have hlt : x ||| 1 < 2 ^ (Nat.log2 x + 1) := by
    have h1 : 1 < 2 ^ (Nat.log2 x + 1) := by
      have : 1 ≤ Nat.log2 x := by
        rw [Nat.le_log2 hx0]; omega
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (Nat.log2 x + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.or_lt_two_pow hk2 h1
  rw [Nat.log2_eq_iff (by omega)]
  exact ⟨le_trans hk hxle, hlt⟩

/-- C's byte of an `unsigned` that has the port's bits. -/
theorem byte_cast (x : UInt 32) (y : Aeneas.Std.U32) (h : x.bv = y.bv) :
    u8OfI8 (UInt.toS 8 (UInt.toU 8 x)) = Aeneas.Std.UScalar.cast Aeneas.Std.UScalarTy.U8 y := by
  rw [utf8_small_byte]
  congr 1
  show (⟨x.bv⟩ : Aeneas.Std.U32) = y
  rw [h]

/-- `256 >> k` on `int` and on `u32`. -/
theorem shr256 (k : Nat) (hk : k < 32) :
    ((256 : I32).bv.sshiftRight k).toInt = (((256#u32 : Aeneas.Std.U32).bv >>> k).toNat : Int) := by
  interval_cases k <;> rfl

/-- The byte the loop of `PUT_UTF8` writes, on the two sides. -/
theorem loop_byte_bv (b : BitVec 32) (c : Aeneas.Std.U32) (hc : c.bv = b) :
    (UInt.bor (SInt.toU 32 (128 : I32)) (UInt.band ⟨b⟩ (SInt.toU 32 (63 : I32)))).bv =
      (128#u32 ||| (c &&& 63#u32) : Aeneas.Std.U32).bv := by
  subst hc
  have h1 : (SInt.toU 32 (128 : I32)).bv = (128#u32 : Aeneas.Std.U32).bv := by decide
  have h2 : (SInt.toU 32 (63 : I32)).bv = (63#u32 : Aeneas.Std.U32).bv := by decide
  show (SInt.toU 32 (128 : I32)).bv ||| (c.bv &&& (SInt.toU 32 (63 : I32)).bv) = _
  rw [h1, h2]
  rfl

end Equiv

open Lean in
set_option hygiene false in
/-- The proof of the template after `loop_intro`, from the C side's first
local to the end of its frame. `ctx`, `buf` and `cp` are the talloc
parent, the `bstr` and the code point of the statement; `xappend` is the
callee theorem of `bstr_xappend`; `contract` is the hypothesis of the
`av_log2` contract; `port`, `loop` and `log2` are the port's function,
its loop and its `mp_log2`. The hypotheses of `buf` are named from it
as the statement names them. -/
macro "utf8_append" ctx:ident buf:ident cp:ident xappend:ident contract:ident port:ident
    loop:ident log2:ident : tactic => do
  let derived (p s : String) (x : TSyntax `ident) : TSyntax `ident :=
    mkIdent (Name.mkSimple (p ++ x.getId.toString ++ s))
  let hctx := derived "h_" "" ctx
  let qb := derived "q_" "" buf
  let vb := derived "v_" "" buf
  let hb := derived "h_" "" buf
  let hfits := derived "h_" "_fits" buf
  let hshort := derived "h_" "_short" buf
  let hroomb := derived "h_" "_room" buf
  let hheap := derived "h_" "_heap" buf
  let loopT : TSyntax `term := ⟨loop.raw⟩
  `(tactic| open Achates in (
    rw [Equiv.s_alloca_first _ _ (by decide)]
    simp only [Equiv.except_bind_ok]
    rw [Equiv.s_alloca_framed _ _ (by decide)]
    simp only [Equiv.except_bind_ok, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [Equiv.s_alloca_framed _ _ (by decide)]
    simp only [Equiv.except_bind_ok, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [Equiv.s_alloca_framed _ _ (by decide)]
    simp only [Equiv.except_bind_ok, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    rw [Equiv.s_alloca_framed _ _ (by decide)]
    simp only [Equiv.except_bind_ok, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    have hU := Equiv.unchanged_refl (Equiv.framed m [Equiv.localBlk 8 1, Equiv.localBlk 1 1, Equiv.localBlk 4 4, Equiv.localBlk 4 4, Equiv.localBlk 16 8])
    simp only [Nat.zero_add, Nat.reduceAdd, bind_assoc]
    frame_store
    frame_store
    frame_store
    frame_store
    obtain ⟨y, hy, hroom⟩ := $hroomb
    unfold $port at hy
    simp only [Equiv.utf8_lt128, Equiv.utf8_lt128_r] at hy ⊢
    by_cases hc : ($cp).toNat < 128
    · simp only [hc, ↓reduceIte] at hy ⊢
      frame_store
      frame_add
      frame_load
      frame_store
      frame_store
      frame_store
      frame_diff
      frame_add
      frame_store
      frame_loadAgg
      obtain ⟨i, hi, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨d1, hd1, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨n, hn, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨s, hs, hy⟩ := Equiv.r_bind_ok hy
      have hi' := Equiv.r_lift_ok hi
      obtain ⟨hd1', -⟩ := Equiv.r_update_ok hd1
      have hn' := Equiv.r_uadd_ok hn
      obtain ⟨hs', -⟩ := Equiv.r_index_to_ok hs
      simp only [hi, hd1, hn, hs, Aeneas.Std.bind_ok]
      have hsv : s.val = [i] := by
        rw [hs', hn', hd1']
        simp
      obtain ⟨hpIn, hqIn⟩ := Equiv.inMem_of_taBstr $hb
      refine' Equiv.agree_call (Equiv.equal_any_fuel (by intros; rfl) ($xappend _ ?hst $ctx
        ?htp $buf $qb $vb ?hb _ s ?isb ?apart ?fits $hshort ?small ⟨y, hy, hroom⟩ $hheap) _)
        hy ?hk
      case hst => exact Equiv.staticsReady_framed h_statics hU
      case htp => exact Equiv.tallocParent_framed $hctx hU
      case hb => exact Equiv.taBstr_framed $hb hU
      case fits => exact Equiv.taFits_framed ($hb).2.2.2.1 $hfits hU
      case apart => exact Equiv.taApart_framed' hpIn hqIn (le_refl _) (Equiv.fill_lit (by simp) _ _ _).2.1
      case small =>
        show s.val.length < Equiv.allocBound
        rw [hsv, List.length_singleton]; decide
      case isb =>
        refine Equiv.isBstr_view (by simp) ?_ ?_
        · rw [show s.length = 1 by simp [Aeneas.Std.Slice.length, hsv]]
          exact Equiv.diff_len 1 (by decide)
        · refine Equiv.framed_region_fill (cap := 8) (al := 1) hU (le_refl _) ?_ (by simp [hsv])
          simp only [Nat.sub_self, List.getElem?_cons_zero, hsv, hi', Equiv.utf8_small_byte]
      case hk =>
        intro a m2 hq
        obtain ⟨hg, q', hb2, hf2, hfr⟩ := hq
        rw [hy]
        simp only [StateT.run_pure, pure_bind, Equiv.except_bind_ok]
        refine Or.inl ⟨(), _, rfl, y, rfl, ?_⟩
        first
          | exact Equiv.frame_end hU hpIn hqIn hg hb2 hf2 hfr (Equiv.s_popFrame _ _)
          | exact Equiv.frame_ended ($hb).2.2.2.1 hU hpIn hqIn hg hb2 hf2 hfr (Equiv.s_popFrame _ _)
    · simp only [hc, ↓reduceIte] at hy ⊢
      rw [hy]
      obtain ⟨i, hi, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i1, hi1, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i2, hi2, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨bytes, hbytes, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i3, hi3, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨shift, hshift, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i4, hi4, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i5, hi5, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i6, hi6, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i7, hi7, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨i8, hi8, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨a, ha, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨n, hn, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨⟨data1, n1⟩, hloop, hy⟩ := Equiv.r_bind_ok hy
      obtain ⟨s, hs, hy⟩ := Equiv.r_bind_ok hy
      have hi' := Equiv.r_lift_ok hi
      have hi1le : i1.val ≤ 31 := by
        have h := hi1
        unfold $log2 at h
        split at h
        · simp only [Aeneas.Std.Result.ok.injEq] at h
          subst h
          simp
        · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
          have := (Equiv.r_usub_ok h).1
          have h31 : (31#u32 : Aeneas.Std.U32).val = 31 := rfl
          omega
      have hi2' := Equiv.r_uadd_ok hi2
      have hbytes' := Equiv.r_udiv_ok hbytes
      obtain ⟨hi3', hi3le⟩ := Equiv.r_usub_ok hi3
      have hshift' := Equiv.r_umul_ok hshift
      obtain ⟨hi4', hi4lt⟩ := Equiv.r_ushr_ok hi4
      obtain ⟨hi5', hi5le⟩ := Equiv.r_usub_ok hi5
      obtain ⟨hi6', hi6lt⟩ := Equiv.r_ushr_ok hi6
      have hi7' := Equiv.r_lift_ok hi7
      have hi8' := Equiv.r_lift_ok hi8
      obtain ⟨ha', -⟩ := Equiv.r_update_ok ha
      have hn' := Equiv.r_uadd_ok hn
      obtain ⟨hs', hsle⟩ := Equiv.r_index_to_ok hs
      have l4 : (4#u32 : Aeneas.Std.U32).val = 4 := rfl
      have l5 : (5#u32 : Aeneas.Std.U32).val = 5 := rfl
      have l1 : (1#u32 : Aeneas.Std.U32).val = 1 := rfl
      have l6 : (6#u32 : Aeneas.Std.U32).val = 6 := rfl
      have l256 : (256#u32 : Aeneas.Std.U32).val = 256 := rfl
      have c4 : (4 : I32).toInt = 4 := by decide
      have c5 : (5 : I32).toInt = 5 := by decide
      have c1 : (1 : I32).toInt = 1 := by decide
      have c6 : (6 : I32).toInt = 6 := by decide
      have c256 : (256 : I32).toInt = 256 := by decide
      have hn1 : n.val = 1 := by rw [hn']; simp
      have hnb : Aeneas.Std.UScalarTy.U32.numBits = 32 := rfl
      rw [l4] at hi2'
      rw [l5] at hbytes'
      rw [l1] at hi3' hi3le
      rw [l6] at hshift'
      rw [hnb] at hi4lt hi6lt
      rw [l256] at hi5'
      have hlen1 : data1.val.length = 8 := by simp
      have hival : i.val = ($cp).toNat ||| 1 := by
        rw [hi', Equiv.r_uor, Equiv.r_uval, BitVec.toNat_or]
        rfl
      have hlog : Nat.log2 i.val = Nat.log2 ($cp).toNat := by
        rw [hival]; exact Equiv.log2_or_one _ (by omega)
      simp only [bind_assoc, StateT.run_bind]
      refine Equiv.agree_call (Equiv.equal_any_fuel (fun _ _ => rfl)
        ($contract _ $cp i hlog) fuel) hi1 (fun t6 m1 hq => ?_)
      obtain ⟨hU1, ht6⟩ := hq
      have hU := Equiv.unchanged_trans hU hU1
      have ht6v : t6.toInt = i1.val := Equiv.toInt_of_bv ht6.symm (by omega)
      c_op t7 ht7
      have ht7v := Equiv.sadd32_ok ht7
      rw [c4] at ht7v
      c_op t8 ht8
      have ht8v := Equiv.sdiv32_ok ht8
      rw [c5, Int.tdiv_eq_ediv_of_nonneg (by omega)] at ht8v
      frame_store
      frame_load
      c_op t10 ht10
      have ht10v := Equiv.ssub32_ok ht10
      rw [c1] at ht10v
      c_op t11 ht11
      have ht11v := Equiv.smul32_ok ht11
      rw [c6] at ht11v
      frame_store
      frame_load
      c_op t13 ht13
      obtain ⟨ht13v, ht13a, ht13b⟩ := Equiv.sshr_ok ht13
      c_op t14 ht14
      have ht14v := Equiv.ssub32_ok ht14
      rw [c256] at ht14v
      frame_load
      c_op t16 ht16
      obtain ⟨ht16v, ht16a, ht16b⟩ := Equiv.ushr_ok ht16
      have hk8 : (SInt.toInt t8).toNat = bytes.val := by omega
      have hk11 : (SInt.toInt t11).toNat = shift.val := by omega
      have ht13i : t13.toInt = i4.val := by
        rw [ht13v]
        show ((256 : I32).bv.sshiftRight (SInt.toInt t8).toNat).toInt = _
        rw [hk8, Equiv.shr256 _ (by omega), ← hi4']
        rfl
      have ht14i : t14.toInt = i5.val := by omega
      have ht16e : t16.bv = i6.bv := by
        rw [ht16v, hi6', hk11]; rfl
      have hb0 : u8OfI8 (UInt.toS 8 (UInt.toU 8 ((SInt.toU 32 t14).bor t16))) = i8 := by
        rw [hi8', hi7']
        apply Equiv.byte_cast
        show (SInt.toU 32 t14).bv ||| t16.bv = (i5.bv ||| i6.bv : BitVec 32)
        rw [Equiv.toU_bv_of_toInt ht14i, ht16e]
      frame_store
      frame_add
      frame_load
      frame_store
      have hfirst : a.val.take n.val = [u8OfI8 (UInt.toS 8 (UInt.toU 8 ((SInt.toU 32 t14).bor t16)))] := by
        rw [hn1, ha', hb0]
        simp
      try simp only [bind_assoc, StateT.run_bind]
      refine Equiv.agree_call (Equiv.forIn_agree
        (rf := fun st : Aeneas.Std.Array Aeneas.Std.U8 8#usize × Aeneas.Std.Usize × Aeneas.Std.U32 =>
          $loop (Equiv.u32 $cp) st.1 st.2.1 st.2.2)
        (Inv := fun out mem st => out = .obj m.blocks.size (st.2.1.val : Int) ∧
          $loop (Equiv.u32 $cp) st.1 st.2.1 st.2.2 = .ok (data1, n1) ∧
          ∃ (t : U8) (sv : I32), sv.toInt = st.2.2.val ∧
            Unchanged (framed m [{ data := fillBytes (st.1.val.take st.2.1.val) 8, align := 1, kind := .stack },
              { data := CVal.encode t, align := 1, kind := .stack },
              { data := CVal.encode t8, align := 4, kind := .stack },
              { data := CVal.encode sv, align := 4, kind := .stack },
              { data := Array.replicate 16 MByte.undef, align := 8, kind := .stack }]) mem)
        (μ := fun st => st.2.2.val / 6)
        (Q := fun out mem z => out = .obj m.blocks.size (z.2.val : Int) ∧
          ∃ (t : U8) (sv : I32),
            Unchanged (framed m [{ data := fillBytes (z.1.val.take z.2.val) 8, align := 1, kind := .stack },
              { data := CVal.encode t, align := 1, kind := .stack },
              { data := CVal.encode t8, align := 4, kind := .stack },
              { data := CVal.encode sv, align := 4, kind := .stack },
              { data := Array.replicate 16 MByte.undef, align := 8, kind := .stack }]) mem)
        _ ?step fuel _ _ (a, n, shift) ?init ?fuel) hloop ?after
      case init =>
        refine ⟨by rw [hn1]; rfl, hloop, UInt.toU 8 ((SInt.toU 32 t14).bor t16), t11, ?_, ?_⟩
        · show SInt.toInt t11 = (shift.val : Int)
          omega
        · simp only
          rw [hfirst]
          exact hU
      case fuel =>
        show shift.val / 6 < fuel
        omega
      case step =>
        rintro out mem ⟨a', n', sh'⟩ ⟨hout, hrf, t, sv, hsv, hU⟩
        subst hout
        simp only at hrf hsv hU ⊢
        rw [$loopT:term] at hrf ⊢
        frame_load
        have h6r : (6#u32 : Aeneas.Std.U32).bv.toNat = 6 := l6
        have hshb : sh'.bv.toNat = sh'.val := rfl
        by_cases hsh : 6 ≤ sh'.val
        · have hc6 : (sv ≥ (6 : I32)) := by
            show (6 : I32).toInt ≤ sv.toInt
            rw [hsv, c6]; omega
          have hr6 : sh' ≥ 6#u32 := by
            show (6#u32 : Aeneas.Std.U32).val ≤ sh'.val
            rw [l6]; exact hsh
          simp only [hc6, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [if_pos hr6] at hrf ⊢
          obtain ⟨shift1, hsh1, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨j, hj, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨j1, hj1, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨j2, hj2, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨j3, hj3, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨a2, ha2, hrf⟩ := Equiv.r_bind_ok hrf
          obtain ⟨n2, hn2, hrf⟩ := Equiv.r_bind_ok hrf
          simp only [hsh1, hj, hj1, hj2, hj3, ha2, hn2, Aeneas.Std.bind_ok]
          obtain ⟨hsh1v, -⟩ := Equiv.r_usub_ok hsh1
          rw [l6] at hsh1v
          obtain ⟨hjv, hjlt⟩ := Equiv.r_ushr_ok hj
          have hj1' := Equiv.r_lift_ok hj1
          have hj2' := Equiv.r_lift_ok hj2
          have hj3' := Equiv.r_lift_ok hj3
          obtain ⟨ha2', hn'lt⟩ := Equiv.r_update_ok ha2
          have hn2' := Equiv.r_uadd_ok hn2
          have hlen' : a'.val.length = 8 := by simp
          have hn2v : n2.val = n'.val + 1 := by rw [hn2']; simp
          frame_load
          c_op t24 ht24
          have ht24v := Equiv.ssub32_ok ht24
          rw [c6] at ht24v
          frame_store
          frame_load
          c_op t26 ht26
          obtain ⟨ht26v, -, -⟩ := Equiv.ushr_ok ht26
          have hk24 : (SInt.toInt t24).toNat = shift1.val := by omega
          have hbyte : u8OfI8 (UInt.toS 8 (UInt.toU 8 ((SInt.toU 32 (128 : I32)).bor
              (UInt.band t26 (SInt.toU 32 (63 : I32)))))) = j3 := by
            rw [hj3', hj2', hj1', ht26v]
            apply Equiv.byte_cast
            apply Equiv.loop_byte_bv
            rw [hk24]; exact hjv
          frame_store
          frame_add
          frame_load
          frame_store
          simp only [StateT.run_pure]
          have hd : write (fillBytes (List.take n'.val a'.val) 8) n'.val
              #[byte (u8OfI8 (UInt.toS 8 (UInt.toU 8 ((SInt.toU 32 (128 : I32)).bor
                (UInt.band t26 (SInt.toU 32 (63 : I32)))))))] =
              fillBytes (List.take n2.val a2.val) 8 := by
            rw [hbyte, Equiv.fillBytes_store_at (v := List.take n'.val a'.val) (k := n'.val) (cap := 8) j3
              (by simp; omega) (by omega), hn2v, ha2', Equiv.take_set_succ _ _ _ (by omega)]
          refine Equiv.pass_yield (a2, n2, shift1) ⟨?_, hrf,
            UInt.toU 8 ((SInt.toU 32 (128 : I32)).bor (UInt.band t26 (SInt.toU 32 (63 : I32)))), t24, ?_, ?_⟩ ?_
          · simp only [hn2v]
            push_cast
            rfl
          · simp only
            omega
          · simp only
            rw [← hd]
            exact hU
          · simp only
            omega
        · have hc6 : ¬ (sv ≥ (6 : I32)) := by
            show ¬ ((6 : I32).toInt ≤ sv.toInt)
            rw [hsv, c6]; omega
          have hr6 : ¬ (sh' ≥ 6#u32) := by
            show ¬ ((6#u32 : Aeneas.Std.U32).val ≤ sh'.val)
            rw [l6]; exact hsh
          simp only [hc6, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure]
          rw [if_neg hr6]
          exact Equiv.pass_done ⟨rfl, t, sv, hU⟩
      case after =>
        rintro out mem ⟨hout, t, sv, hU⟩
        subst hout
        simp only at hU ⊢
        frame_store
        frame_store
        frame_diff
        frame_add
        frame_store
        frame_loadAgg
        obtain ⟨hpIn, hqIn⟩ := Equiv.inMem_of_taBstr $hb
        have hslen : s.val.length = n1.val := by rw [hs']; simp; omega
        refine' Equiv.agree_call (Equiv.equal_any_fuel (by intros; rfl) ($xappend _ ?hst $ctx
          ?htp $buf $qb $vb ?hb _ s ?isb ?apart ?fits $hshort ?small ⟨y, hy, hroom⟩ $hheap) _)
          hy ?hk
        case hst => exact Equiv.staticsReady_framed h_statics hU
        case htp => exact Equiv.tallocParent_framed $hctx hU
        case hb => exact Equiv.taBstr_framed $hb hU
        case fits => exact Equiv.taFits_framed ($hb).2.2.2.1 $hfits hU
        case apart => exact Equiv.taApart_framed' hpIn hqIn (le_refl _) (Equiv.fill_lit (by simp) _ _ _).2.1
        case small =>
          show s.val.length < Equiv.allocBound
          rw [hslen]; simp only [Equiv.allocBound]; omega
        case isb =>
          refine Equiv.isBstr_view (by simp) ?_ ?_
          · rw [show s.length = n1.val from hslen]
            exact Equiv.diff_len _ (by omega)
          · refine Equiv.framed_region_fill (cap := 8) (al := 1) hU (le_refl _) ?_ (by omega)
            simp only [Nat.sub_self, List.getElem?_cons_zero, hs']
        case hk =>
          intro a m2 hq
          obtain ⟨hg, q', hb2, hf2, hfr⟩ := hq
          simp only [StateT.run_pure, pure_bind]
          refine Or.inl ⟨(), _, rfl, y, rfl, ?_⟩
          first
            | exact Equiv.frame_end hU hpIn hqIn hg hb2 hf2 hfr (Equiv.s_popFrame _ _)
            | exact Equiv.frame_ended ($hb).2.2.2.1 hU hpIn hqIn hg hb2 hf2 hfr (Equiv.s_popFrame _ _)
  ))
