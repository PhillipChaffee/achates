import Equiv.AppendCall
import Equiv.Hash
import Equiv.KinVa
import Equiv.PrintfHex
import Equiv.SimFill
import Equiv.SimTempFile

/-!
# A digest as text

The facts of the script `sim_hash` for `misc/hash.c`'s `mp_hash_to_bstr`: a
context of FFmpeg's hash functions made, started, given the caller's bytes,
asked for the digest and ended, then each byte of the digest printed as two
digits in a new buffer.

* `contextS`: the context, kept as one more local until it is ended.
* `St.hash_alloc` .. `St.hash_free`: the state after each call.
* `hash_port`: the port, by the digest it asks for.
* `hash_byte`: the two digits of a byte, on both sides.
-/

namespace Equiv
open Achates Contract

/-- A context of the algorithm that stands for `d`. -/
def contextS (H : HashState) (md5 : Bool) (d : Option (List Aeneas.Std.U8)) : Slot := fun blk =>
  blk.live = true ∧ blk.readonly = false ∧ H md5 d blk.data

/-- The local of 64 bytes that begins with the digest `y`. -/
def digestS (y : List Aeneas.Std.U8) : Slot := slotS 64 1 fun d =>
  ∀ i (h : i < y.length), d[i]? = some (byte y[i])

section
variable {H : HashState} {m mb M M' : Mem} {n k j : Nat} {fr : List Slot} {is_md5 : Bool}
  {d : Option (List Aeneas.Std.U8)}

theorem St.hashAt {W : Mem → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (contextS H is_md5 d)) : HashAt H M (k + j) is_md5 d := by
  obtain ⟨blk, hb, hl, hro, hd⟩ := hS.slots _ _ hj
  exact ⟨blk, hb, hl, hro, hd⟩

/-- `av_hash_alloc (&ctx, name)`, the function's first allocation. -/
theorem St.hash_alloc {f : Ptr → Ptr → Achates.M I32} (hc : hashAlloc H f)
    {Q : Array MByte → Prop} (hS : St (Fresh m n) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) (hj : fr[j]? = some (slotS 8 8 Q)) {p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hp : IsCStr m p s) (hs : HashName s is_md5) :
    ∃ M', (f (.obj (k + j) 0) p).run M = .ok (0, M') ∧
      St (Own m (n + 1) [] m) k
        (fr.set j (valS Ptr (some (.obj (k + n) 0))) ++ [contextS H is_md5 none]) M' := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have hp' : IsCStr M p s := region_frame hp hS.world.old
  obtain ⟨blk, M', ⟨hl, hro, -, hpar, hH⟩, hst, hrun⟩ :=
    hc M (.obj (k + j) 0) p s is_md5 (hS.writable8 hj rfl) hp' hs
  have hS2 := hS.push hk hn (blk := blk) (s := contextS H is_md5 none) ⟨hl, hro, hH⟩ hpar []
  have hj2 : (fr ++ [contextS H is_md5 none])[j]? = some (slotS 8 8 Q) := by
    rw [List.getElem?_append_left hjn]
    exact hj
  obtain ⟨M2, hrun2, hS3⟩ := (hS2.raw_val Ptr hj2).store_val (x := Ptr.obj M.blocks.size 0)
    (List.getElem?_set_self (by simp; omega)) rfl (CStr.size_encode_ptr _)
    (CStr.decode_encode_obj _ _)
  rw [hrun2] at hst
  cases hst
  refine ⟨_, hrun, ?_⟩
  rw [List.set_set, hS.world.size, ← hk, List.set_append_left _ _ hjn] at hS3
  exact hS3

/-- The state after a call that changed the bytes of the context alone. -/
theorem St.hash_change {W : Mem → Prop} {d2 : Option (List Aeneas.Std.U8)} {b : Array MByte}
    (hS : St W k fr M) (hj : fr[j]? = some (contextS H is_md5 d)) (hb : H is_md5 d2 b) :
    St W k (fr.set j (contextS H is_md5 d2)) (withData M (k + j) b) :=
  hS.update hj (fun _ _ => rfl) fun _ h => ⟨h.1, h.2.1, hb⟩

/-- `av_hash_init (ctx)`. -/
theorem St.hash_init {W : Mem → Prop} {f : Ptr → Achates.M Unit} (hc : hashInit H f)
    (hS : St W k fr M) (hj : fr[j]? = some (contextS H is_md5 d)) :
    ∃ M', (f (.obj (k + j) 0)).run M = .ok ((), M') ∧
      St W k (fr.set j (contextS H is_md5 (some []))) M' := by
  obtain ⟨d', h1, h2⟩ := hc M (k + j) is_md5 d (hS.hashAt hj)
  exact ⟨_, h2, hS.hash_change hj h1⟩

/-- `av_hash_update (ctx, p, n)`, with the caller's bytes. -/
theorem St.hash_update {W : Mem → Prop} [Quiet W mb] {f : Ptr → Ptr → U64 → Achates.M Unit}
    (hc : hashUpdate H f) (hS : St W k fr M) (hk : k = mb.blocks.size)
    (hj : fr[j]? = some (contextS H is_md5 (some []))) {p : Ptr} {s : List Aeneas.Std.U8} {l : U64}
    (hp : BytesAt mb p s) (hl : l.toNat = s.length) :
    ∃ M', (f (.obj (k + j) 0) p l).run M = .ok ((), M') ∧
      St W k (fr.set j (contextS H is_md5 (some s))) M' := by
  have hp' : BytesAt M p s := hp.imp (fun h => hS.region h) id
  obtain ⟨d', h1, h2⟩ := hc M (k + j) is_md5 [] s p l (hS.hashAt hj) hp' hl fun o e => by
    rcases hp with h | ⟨h, -⟩
    · obtain ⟨b, o', blk, rfl, hb, -⟩ := h
      have := (Array.getElem?_eq_some_iff.mp hb).1
      cases e
      omega
    · rw [h] at e
      cases e
  exact ⟨_, h2, hS.hash_change hj h1⟩

/-- `av_hash_final (ctx, digest)` against the port's digest: the local
holds it. -/
theorem St.hash_final {md5 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 16#usize)}
    {sha256 : Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.Array Aeneas.Std.U8 32#usize)}
    {f : Ptr → Ptr → Achates.M Unit} (hc : hashFinal H md5 sha256 f)
    {Q : Array MByte → Prop} (hS : St (Own m n [] mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) {i : Nat} {x : Aeneas.Std.Slice Aeneas.Std.U8}
    (hj : fr[j]? = some (contextS H is_md5 (some x.val))) (hi : fr[i]? = some (slotS 64 1 Q))
    (hij : j ≠ i) :
    Equal (fun _ M' y => ∃ mb', St (Own m n [] mb') k
        ((fr.set j (contextS H is_md5 none)).set i (digestS y.val)) M')
      (fun _ => f (.obj (k + j) 0) (.obj (k + i) 0)) M (digest md5 sha256 is_md5 x) := by
  have hle : hashSize is_md5 ≤ 64 := by cases is_md5 <;> decide
  obtain ⟨N, hN⟩ := hc M (k + j) is_md5 x (.obj (k + i) 0) (hS.hashAt hj)
    ⟨_, _, rfl, hS.access hi (le_refl _) (by omega) (Or.inl (le_refl _))⟩ fun o e => by
      injection e
      omega
  refine ⟨N, fun fu hf => (hN fu hf).imp ?_ id⟩
  rintro ⟨a, M', h1, y, h2, d', hd, hU, hR⟩
  refine ⟨a, M', h1, y, h2, ?_⟩
  have hS1 := hS.hash_change hj hd
  have hi1 : (fr.set j (contextS H is_md5 none))[i]? = some (slotS 64 1 Q) := by
    rw [List.getElem?_set_ne hij]
    exact hi
  have hn1 : (fr.set j (contextS H is_md5 none)).length = n := by simpa using hn
  have hB := hS1.world.bare.call hU
  have hS2 := hS1.wrote hk hn1
  have hin : i < n := by rw [← hn]; exact (List.getElem?_eq_some_iff.mp hi).1
  refine Exists.elim (hS2.call_writes
    (fr' := (fr.set j (contextS H is_md5 none)).set i (digestS y.val)) (ps := []) hk hn1 hU
    (fun r h => ?_) (fun r h => by cases h) (by simpa using hn1) fun q u hq => ?_)
    fun mb' h => ⟨mb', h.1.own hB hk (by simpa using hn1)⟩
  · obtain rfl := List.mem_singleton.mp h
    exact Or.inr ⟨i, 0, hin, rfl⟩
  · rw [List.getElem?_set] at hq
    by_cases h : i = q
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by omega)] at hq
      cases hq
      obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS2.slots _ _ hi1
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨blk', hb', he, hs, -⟩ := hU.2.1 _ hlt
      obtain ⟨b1, o1, blk1, e1, hb1, -, -, -, hby⟩ := hR
      cases e1
      rw [hb'] at hb1
      cases hb1
      refine ⟨blk', hb', (congrArg Block.live he :).trans hl, (congrArg Block.readonly he :).trans
        hro, (congrArg Block.align he :).trans hal, hs.trans hsz, fun q hq => ?_⟩
      have := hby q hq
      rwa [Int.toNat_zero, Nat.zero_add] at this
    · rw [ite_eq_right h] at hq
      obtain ⟨blk, hb, hs⟩ := hS2.slots q u hq
      refine ⟨blk, (unchangedIn_other hU (Array.getElem?_eq_some_iff.mp hb).1
        fun r hr => ?_).trans hb, hs⟩
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨_, 0, rfl, by omega⟩

/-- A function that wrote nothing of its caller's. -/
theorem Wrote.still (h : Wrote m n [] mb M) : Still m n M := by
  refine ⟨h.size, fun i hi => (h.old i hi).trans (unchangedIn_other h.frame hi fun r hr => ?_),
    h.past, fun _ h => h⟩
  cases hr

/-- `av_hash_freep (&ctx)`: the state of a function that has only locals
again. -/
theorem St.hash_free {f : Ptr → Achates.M Unit} (hc : hashFreep H f)
    (hS : St (Own m (n + 1) [] mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n + 1)
    (hj : fr[j]? = some (valS Ptr (some (.obj (k + n) 0)))) (hjn : j < n)
    (hx : fr[n]? = some (contextS H is_md5 d)) :
    ∃ M', (f (.obj (k + j) 0)).run M = .ok ((), M') ∧
      St (Still m n) k ((fr.set j (valS Ptr (some .null))).take n) M' := by
  have hne : j ≠ n := by omega
  obtain ⟨m', h1, h2⟩ := hc M (.obj (k + j) 0) (k + n) is_md5 d (hS.writable8 hj rfl)
    (hS.load_val hj) (hS.hashAt hx) fun o e => by
      injection e
      omega
  obtain ⟨M2, h3, hS2⟩ := hS.store_val (x := Ptr.null) hj rfl rfl rfl
  rw [h3] at h1
  cases h1
  have hx2 : (fr.set j (valS Ptr (some .null)))[n]? = some (contextS H is_md5 d) := by
    rw [List.getElem?_set_ne hne]
    exact hx
  have hS3 := hS2.end_last hx2 hk (by simpa using hn)
  refine ⟨_, h2, hS3.world.still, hS3.slots, fun M1 i f hi _ hW => ?_⟩
  subst hk
  refine hW.modify ?_ f
  rw [List.length_take, List.length_set] at hi
  omega

end

/-! ## The port -/

section
open Aeneas.Std rmpv_misc

theorem hash_port {s a : Slice Aeneas.Std.U8} {is_md5 : Bool} (h : HashName a is_md5) :
    hash.mp_hash_to_bstr s a =
      Aeneas.Std.bind (digest hash.md5 hash.sha256 is_md5 s) fun y =>
        hash.mp_hash_to_bstr_loop y (alloc.vec.Vec.new Aeneas.Std.U8) 0#usize := by
  have hc : Loop.cnt a.val = cut a.val a.length := by
    unfold cut Loop.cnt
    rw [List.take_of_length_le (le_refl _)]
  have h0 : (0#usize : Usize).val = 0 := rfl
  have key : ∀ (t : Slice Aeneas.Std.U8), ∃ y, clib.strcmp a t = .ok y ∧
      y.val = Tree.sdiff (cut a.val a.length ++ [0#u8]) (Loop.cnt t.val ++ [0#u8]) := by
    intro t
    obtain ⟨y, hy, hyv⟩ := Tree.strncmp_loop_eq a t ((Loop.cnt a.val).length + 1) 0#usize
      (by simp) (by simp) (by simp)
    refine ⟨y, hy, ?_⟩
    rw [hyv, h0, List.drop_zero, List.drop_zero, hc]
  have hm : (Array.to_slice (Array.make 3#usize [77#u8, 68#u8, 53#u8])).val =
      [77#u8, 68#u8, 53#u8] := by
    rw [Array.val_to_slice]
    rfl
  have hs : (Array.to_slice (Array.make 6#usize [83#u8, 72#u8, 65#u8, 50#u8, 53#u8, 54#u8])).val =
      [83#u8, 72#u8, 65#u8, 50#u8, 53#u8, 54#u8] := by
    rw [Array.val_to_slice]
    rfl
  obtain ⟨y1, hy1, hv1⟩ := key (Array.to_slice (Array.make 3#usize [77#u8, 68#u8, 53#u8]))
  obtain ⟨y2, hy2, hv2⟩ := key
    (Array.to_slice (Array.make 6#usize [83#u8, 72#u8, 65#u8, 50#u8, 53#u8, 54#u8]))
  unfold HashName at h
  rw [h] at hv1 hv2
  rw [hm] at hv1
  rw [hs] at hv2
  unfold hash.mp_hash_to_bstr
  simp only [lift, Aeneas.Std.bind_ok, hy1, hy2]
  cases is_md5 with
  | true =>
    have h1 : y1 = 0#i32 := IScalar.eq_of_val_eq (hv1.trans (by decide +kernel))
    rw [ite_eq_left h1]
    unfold digest
    simp only [ite_true, Aeneas.Std.bind_assoc]
  | false =>
    have h1 : ¬ y1 = 0#i32 := fun e => by
      rw [e] at hv1
      exact absurd hv1 (by decide +kernel)
    have h2 : y2 = 0#i32 := IScalar.eq_of_val_eq (hv2.trans (by decide +kernel))
    rw [ite_eq_right h1]
    unfold digest massert
    simp only [h2, ite_true, Bool.false_eq_true, ite_false, Aeneas.Std.bind_ok,
      Aeneas.Std.bind_assoc]

/-- The port's step on the byte `n` of the digest. -/
theorem hash_step (y : Slice Aeneas.Std.U8) (ret : alloc.vec.Vec Aeneas.Std.U8) (n : Usize)
    (hn : n.val < y.val.length) (hr : ret.val.length + 2 < 2 ^ 20) :
    ∃ (ret2 : alloc.vec.Vec Aeneas.Std.U8) (n2 : Usize), n2.val = n.val + 1 ∧
      ret2.val = ret.val ++ [PrintfRun.capital (y.val[n.val].val / 16),
        PrintfRun.capital (y.val[n.val].val % 16)] ∧
      hash.mp_hash_to_bstr_loop y ret n = hash.mp_hash_to_bstr_loop y ret2 n2 := by
  have h20 : (2 : Nat) ^ 20 < 2 ^ 22 := by decide
  have hix : Slice.index_usize y n = .ok y.val[n.val] := by
    unfold Slice.index_usize
    rw [show y[n]? = some y.val[n.val] from List.getElem?_eq_getElem hn]
  have hb := y.val[n.val].hBounds
  obtain ⟨hi, hhi, hhv⟩ := Json.shr4 y.val[n.val]
  have hb8 : y.val[n.val].val < 256 := by scalar_tac
  have h1 := PrintfRun.upper_hex_ok (v := hi) (by omega)
  have h2 := PrintfRun.upper_hex_ok (v := y.val[n.val] &&& 15#u8) (by
    rw [Json.and15]
    omega)
  rw [Json.and15] at h2
  rw [hhv] at h1
  obtain ⟨ret2, hr2, hrv⟩ := xappend_ok ret (Array.to_slice (Array.make 2#usize
    [PrintfRun.capital (y.val[n.val].val / 16), PrintfRun.capital (y.val[n.val].val % 16)])) (by
      rw [Array.val_to_slice]
      show _ + 2 + 1 < _
      omega)
  have hmax := y.property
  obtain ⟨n2, hn2, hnv⟩ := spec_exists (UScalar.add_spec (x := n) (y := 1#usize) (by
    have h3 : (1#usize : Usize).val = 1 := rfl
    rw [h3, UScalar.max_def]
    have : Usize.max + 1 = 2 ^ UScalarTy.Usize.numBits := by scalar_tac
    omega))
  refine ⟨ret2, n2, hnv, ?_, ?_⟩
  · rw [hrv, Array.val_to_slice]
    rfl
  · rw [hash.mp_hash_to_bstr_loop]
    refine (ite_eq_left (show n.val < (Slice.len y).val by rwa [Loop.slice_len_val])).trans ?_
    simp only [hix, hhi, h1, h2, hr2, hn2, lift, Aeneas.Std.bind_ok]

/-- The port's loop at the end of the digest. -/
theorem hash_end (y : Slice Aeneas.Std.U8) (ret : alloc.vec.Vec Aeneas.Std.U8) (n : Usize)
    (hn : ¬ n.val < y.val.length) : hash.mp_hash_to_bstr_loop y ret n = .ok ret := by
  rw [hash.mp_hash_to_bstr_loop]
  exact ite_eq_right (show ¬ n.val < (Slice.len y).val by rwa [Loop.slice_len_val])

theorem digest_length {is_md5 : Bool} {x y : Slice Aeneas.Std.U8}
    (h : digest hash.md5 hash.sha256 is_md5 x = .ok y) : y.val.length = hashSize is_md5 := by
  unfold digest at h
  cases is_md5 with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨d, -, h⟩ := bind_eq_ok h
    rw [← Result.ok_injective h, Array.val_to_slice, d.property]
    rfl
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨d, -, h⟩ := bind_eq_ok h
    rw [← Result.ok_injective h, Array.val_to_slice, d.property]
    rfl

end

/-! ## The loop -/

/-- C's test of the index against the digest's size. -/
theorem hash_test {i : I32} {is_md5 : Bool} {j : Nat} (h : SInt.toInt i = j) :
    (!decide (i < if is_md5 = true then (16 : I32) else 32)) = true ↔ ¬ j < hashSize is_md5 := by
  have h1 : (i < if is_md5 = true then (16 : I32) else 32) ↔ j < hashSize is_md5 := by
    cases is_md5 with
    | true =>
      show SInt.toInt i < 16 ↔ j < 16
      omega
    | false =>
      show SInt.toInt i < 32 ↔ j < 32
      omega
  rw [Bool.not_eq_true', decide_eq_false_iff_not, h1]

section
variable {W : Mem → Prop} {M : Mem} {k j : Nat} {fr : List Slot} {y : List Aeneas.Std.U8}

/-- The room for the digest, cleared. -/
theorem St.clear_first {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 64 1 Q)) (x : U8) :
    ∃ M', (Mem.storeList (.obj (k + j) 0) [x]).run M = .ok ((), M') ∧
      St W k (fr.set j (rawS 64 1)) M' :=
  hS.store (bs := ([x] : List U8).foldl (init := #[]) fun acc v => acc ++ CVal.encode v) hj
    (le_refl _) (by simp [CVal.encode, leBytes]) (Or.inl (le_refl _)) fun _ _ _ => trivial

theorem St.clear_rest {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 64 1 Q)) :
    (Ptr.add (.obj (k + j) 0) 1 1).run M = .ok (.obj (k + j) 1, M) ∧
    ∃ M', (Mem.zero (.obj (k + j) 1) 63).run M = .ok ((), M') ∧
      St W k (fr.set j (rawS 64 1)) M' := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  exact ⟨run_add hb hl (by decide) (by rw [hsz]; decide),
    hS.store hj (by decide) (by simp) (Or.inl (le_refl _)) fun _ _ _ => trivial⟩

/-- A byte of the digest, read. -/
theorem St.digest_byte (hS : St W k fr M) (hj : fr[j]? = some (digestS y)) {i : Nat}
    (hi : i < y.length) (hy : y.length ≤ 64) {o : Int} (ho : o = i) :
    (Ptr.add (.obj (k + j) 0) 1 o).run M = .ok (.obj (k + j) i, M) ∧
      (Mem.load U8 (.obj (k + j) i)).run M = .ok (Loop.cU8 y[i], M) := by
  subst ho
  obtain ⟨blk, hb, hl, hro, hal, hsz, hd⟩ := hS.slots _ _ hj
  have hR : Region M (.obj (k + j) 0) y := by
    refine ⟨_, 0, blk, rfl, hb, hl, le_refl _, by rw [hsz]; push_cast; omega, fun q hq => ?_⟩
    rw [Int.toNat_zero, Nat.zero_add]
    exact hd q hq
  refine ⟨?_, ?_⟩
  · have := run_add (es := 1) (i := (i : Int)) hb hl (off := 0) (by omega)
      (by rw [hsz]; push_cast; omega)
    simpa using this
  · have := Loop.rg_load hR (fun _ _ => rfl) (i : Int) (Int.natCast_nonneg i) (by simpa using hi)
    simpa using this

end

/-- A byte as the `int` a variadic call passes. -/
theorem byte_int (b : Aeneas.Std.U8) : SInt.toInt (UInt.toS 32 (Loop.cU8 b)) = b.val := by
  obtain ⟨bv⟩ := b
  show (BitVec.setWidth 32 bv).toInt = (bv.toNat : Int)
  have : bv.toNat < 256 := bv.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_setWidth]; omega), BitVec.toNat_setWidth]
  omega

/-- A slice of the elements `l`. -/
theorem slice_with {α : Type} (l : List α) (h : l.length ≤ 4294967295) :
    ∃ s : Aeneas.Std.Slice α, s.val = l :=
  ⟨Aeneas.Std.Slice.from l (Nat.le_trans h usize_max_ge), Aeneas.Std.Slice.from_val _ _⟩

/-- `bstr_xappend_asprintf (ctx, &ret, "%02X", x)` for a byte `x`, in a
function that fills a `struct bstr` of its own. -/
theorem Sim.print_hex {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {init : Achates.M Unit} {fp : Nat → Ptr → Ptr → Ptr → List VArg → Achates.M I32}
    (hp : AsprintfSpec init fp) {ctx fmt q : Ptr} {m M : Mem} {n j : Nat} {fr : List Slot}
    {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {r : Aeneas.Std.Result γ}
    {k : Nat → I32 → Achates.M α}
    (hS : St (Filling (parentOf ctx) m n q v.val) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS (some q) (some (UInt.ofNat 64 v.val.length)))) (hL : Loose fr)
    (hst : StaticsReady init m) (hpar : ParentsIn m) (hc : TallocParent m ctx)
    (hf : Region m fmt [37#u8, 48#u8, 50#u8, 88#u8, ⟨0⟩]) {x : I32} {b : Aeneas.Std.U8}
    (hx : SInt.toInt x = b.val) (hv : v.val.length ≤ 64)
    (hkin : ∀ f, KeepsKin (parentOf ctx) (m.blocks.size + n)
      (fp f ctx (.obj (m.blocks.size + j) 0) fmt [.sint "int" x]))
    (hfm : FuelMono fun f => fp f ctx (.obj (m.blocks.size + j) 0) fmt [.sint "int" x])
    (hk : ∀ M' q' a, St (Filling (parentOf ctx) m n q' (v.val ++
        [PrintfRun.capital (b.val / 16), PrintfRun.capital (b.val % 16)])) m.blocks.size
        (fr.set j (bstrS (some q') (some (UInt.ofNat 64 (v.val.length + 2))))) M' →
      Sim P (fun f => k f a) M' r) :
    Sim P (fun f => fp f ctx (.obj (m.blocks.size + j) 0) fmt [.sint "int" x] >>= k f) M r := by
  have hsz := hS.world.world.size
  obtain ⟨sf, hsf⟩ : ∃ sf : Aeneas.Std.Slice Aeneas.Std.U8,
      sf.val = [37#u8, 48#u8, 50#u8, 88#u8] := slice_with [37#u8, 48#u8, 50#u8, 88#u8] (by decide)
  obtain ⟨sa, hSame⟩ : ∃ sa : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg,
      sa.val = [.Int (i32 x)] := slice_with _ (by simp)
  have hb8 : b.val < 256 := by
    have := b.hBounds
    exact this
  have hx' : (i32 x).val = b.val := hx
  obtain ⟨u, hu, huv⟩ := PrintfRun.text_X2 hsf hSame (by omega) (by omega)
  rw [show (i32 x).val.toNat = b.val by omega] at huv
  have hul : u.val.length = 2 := by rw [huv]; rfl
  obtain ⟨y, hy, hyv⟩ := asprintf_ok (v := v) hu (by
    have : (67 : Nat) < 2 ^ 22 := by decide
    omega)
  have hyl : y.2.val.length = v.val.length + 2 := by rw [hyv, List.length_append, hul]
  have hroom : ∀ l : List Aeneas.Std.U8, l.length ≤ 66 → TaRoom l := fun l h => by
    have : (66 : Nat) < 2 * allocBound := by decide
    show l.length < _
    omega
  have hf' : Region M fmt [37#u8, 48#u8, 50#u8, 88#u8, ⟨0⟩] := region_frame hf hS.world.world.old
  have hsm : (4 : Nat) < allocBound := by decide
  refine Sim.call_ok ((hp M (hst.frame hS.world.world.old) ctx
      (tallocParent_frame hc hS.world.world.old) _ q v (hS.taBstr hn hj) fmt sf ?_ _ sa ?_ ?_ ?_
      hS.world.fits (hroom _ (by omega)) ?_ ⟨y, hy, hroom _ (by omega)⟩ (fun e he => ?_)
      (notStatic_local hst j)).kin hkin (fun b hb => Nat.lt_add_right n (parentOf_lt hc b hb)) hsz)
    hfm hy ?_
  · unfold IsCStr
    rw [hsf]
    exact hf'
  · rw [hSame]
    exact ⟨Or.inl ⟨rfl, _, rfl, rfl⟩, trivial⟩
  · obtain ⟨fb, atOff, blk, rfl, hb, -⟩ := hf
    have hlt := (Array.getElem?_eq_some_iff.mp hb).1
    constructor
    · intro b1 o1 b2 o2 e1 e2
      cases e1
      cases e2
      omega
    · intro b1 o1 b2 o2 e1 e2
      cases e2
      have := hS.world.past b1 (by rw [e1]; rfl)
      omega
  · intro a ha t r e
    rw [List.mem_singleton.mp ha] at e
    cases e
  · show sf.val.length < _
    rw [hsf]
    exact hsm
  · cases (ok_same hu he)
  · rintro a M' ⟨⟨hg, -, q', e1, e2, e3⟩, hK⟩
    have hS' := hS.grow hn hj hL hpar hg e1 e2 e3 hK
    rw [hyl] at hS'
    rw [hyv, huv] at hS'
    exact hk M' q' a hS'

/-! ## The script -/

set_option hygiene false in
/-- The script of `mp_hash_to_bstr`: `cx` is the talloc parent, `dt` the
bytes and `sz` their number, `al` the name of the algorithm, `ini` makes the
static objects, `fm` is the format `"%02X"`, `hpr` the theorem of
`bstr_xappend_asprintf`, and the rest are the contracts of FFmpeg's
functions.

The loop keeps: the first `i` bytes of the digest are printed, two digits
each. -/
macro "sim_hash " &" parent " cx:ident hcx:ident &" bytes " hd:ident &" count " hc:ident
    &" algorithm " ha:ident &" known " hk:ident &" parents " hp:ident &" statics " ini:ident
    &" format " fm:ident &" print " hpr:ident &" blocks " hbl:ident &" alloc " hal:ident
    &" size " hsz:ident &" init " hin:ident &" update " hup:ident &" final " hfi:ident
    &" free " hfr:ident : tactic => `(tactic| (
  have hspec : Equiv.AsprintfSpec $ini _ :=
    fun m h1 c h2 s q v h3 fmt sf h4 args sargs h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      $hpr m h1 c h2 s q v h3 fmt sf h4 args sargs h5 h6 h7 h8 h9 h10
        h11 h12 h13 _ (by assumption) (by assumption)
  obtain ⟨md5, hname⟩ := $hk
  rw [Equiv.hash_port hname]
  have hF : Equiv.Region m $fm [37#u8, 48#u8, 50#u8, 88#u8, ⟨0⟩] := by
    clear * - h_statics; static_region h_statics
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.fresh
  sim_lines
  refine Equiv.Sim.step_ex (hS.hash_alloc $hal rfl rfl (j := 0) rfl $ha hname)
    fun M1 hS1 => ?_
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set, List.cons_append, List.nil_append] at hS
  sim_lines
  refine Equiv.Sim.step ($hsz _ _ _ _ (hS.hashAt (j := 3) rfl)) ?_
  sim_lines
  refine Equiv.Sim.step_ex (hS.clear_first (j := 1) rfl _) fun M1 hS1 => ?_
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set] at hS
  refine Equiv.Sim.step (hS.clear_rest (j := 1) rfl).1
    (Equiv.Sim.step_ex (hS.clear_rest (j := 1) rfl).2
    fun M1 hS1 => ?_)
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set] at hS
  sim_lines
  refine Equiv.Sim.step_ex (hS.hash_init $hin (j := 3) rfl) fun M1 hS1 => ?_
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set] at hS
  sim_lines
  refine Equiv.Sim.step_ex (hS.hash_update (mb := m) $hup rfl (j := 3) rfl $hd $hc)
    fun M1 hS1 => ?_
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set] at hS
  sim_lines
  refine Equiv.Sim.call (hS.hash_final $hfi rfl rfl (j := 3) (i := 1) rfl rfl
    (by decide)) (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
  rintro _ M2 y hy ⟨mb, hS2⟩
  clear hS
  have hS := hS2
  clear hS2
  simp only [List.set] at hS
  have hlen := Equiv.digest_length hy
  try dsimp only
  sim_norm
  refine Equiv.Sim.step_ex (hS.hash_free $hfr rfl rfl (j := 0) rfl (by decide) rfl)
    fun M1 hS1 => ?_
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set, List.take_succ_cons, List.take_zero] at hS
  sim_lines
  replace hS := hS.filling rfl (Equiv.parentOf $cx)
  have hle32 : y.val.length ≤ 32 := by rw [hlen]; cases md5 <;> decide
  have hle64 : y.val.length ≤ 64 := by omega
  have hpos : 0 < y.val.length := by rw [hlen]; cases md5 <;> decide
  refine Equiv.Sim.loop_end
    (rf := fun st : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.Usize =>
      rmpv_misc.hash.mp_hash_to_bstr_loop y st.1 st.2)
    (s := (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8, 0#usize))
    (fun (i : Achates.I32) M st => ∃ q,
      Equiv.St (Equiv.Filling (Equiv.parentOf $cx) m 3 q st.1.val) m.blocks.size
        [Equiv.valS Achates.Ptr (some .null), Equiv.digestS y.val,
          Equiv.bstrS (some q) (some (Achates.UInt.ofNat 64 st.1.val.length))] M ∧
      Achates.SInt.toInt i = st.2.val ∧ st.2.val ≤ y.val.length ∧ st.1.val.length = 2 * st.2.val)
    (fun st => y.val.length - st.2.val)
    (fun _ M r => ∃ v q, r = .ok v ∧
      Equiv.St (Equiv.Filling (Equiv.parentOf $cx) m 3 q v.val) m.blocks.size
        [Equiv.valS Achates.Ptr (some .null), Equiv.digestS y.val,
          Equiv.bstrS (some q) (some (Achates.UInt.ofNat 64 v.val.length))] M ∧ v.val ≠ [])
    ⟨_, hS, rfl, Nat.zero_le _, rfl⟩ ?_ ?_
  · rintro i M ⟨ret, n⟩ ⟨q, hS, hi, hn, hr⟩
    dsimp only at hS hi hn hr ⊢
    sim_norm
    refine Equiv.Sim.ite (fun hc => ?_) (fun hc => ?_)
    · have hnl : ¬ n.val < y.val.length := by rw [hlen]; exact (Equiv.hash_test hi).mp hc
      rw [Equiv.hash_end y ret n hnl]
      refine Equiv.Sim.leaf (Equiv.Round.done ⟨ret, q, rfl, hS, fun h0 => ?_⟩)
      rw [h0, List.length_nil] at hr
      omega
    · have hnl : n.val < y.val.length := by
        rw [hlen]
        exact Decidable.not_not.mp (mt (Equiv.hash_test hi).mpr hc)
      obtain ⟨ret2, n2, hn2, hret2, hstep⟩ := Equiv.hash_step y ret n hnl (by
        have : (130 : Nat) < 2 ^ 20 := by decide
        omega)
      rw [hstep]
      obtain ⟨hadd, hload⟩ := hS.digest_byte (j := 1) rfl hnl hle64 hi
      refine Equiv.Sim.once ?_
      sim_norm
      refine Equiv.Sim.assoc (Equiv.Sim.step hadd (Equiv.Sim.assoc (Equiv.Sim.step hload ?_)))
      refine Equiv.Sim.assoc (Equiv.Sim.print_hex (j := 2) (b := y.val[n.val]) hspec hS rfl rfl
        (by loose) h_statics $hp $hcx hF (Equiv.byte_int _) (by omega) (fun f => ?_)
        (by sim_fuel_mono) fun M2 q2 _ hS2 => ?_)
      · have h_vs := fun a b c d => Equiv.KeepsKin.vsnprintf (par := Equiv.parentOf $cx)
          (k := m.blocks.size + 3) $hbl a b c d
        kin_run
      · have hl2 : ret2.val.length = ret.val.length + 2 := by rw [hret2, List.length_append]; rfl
        rw [← hret2, ← hl2] at hS2
        simp only [List.set] at hS2
        sim_line
        sim_line
        sim_norm
        have hi3 := (Equiv.sadd_int hx).1
        refine Equiv.Sim.leaf (Equiv.Round.yield (ret2, n2) rfl ⟨q2, hS2, ?_,
          show n2.val ≤ y.val.length by omega, show ret2.val.length = 2 * n2.val by omega⟩ ?_)
        · rw [hi3, hi, hn2]
          rfl
        · show y.val.length - n2.val < y.val.length - n.val
          omega
  · rintro i M3 ⟨v, q, hr, hS, hne⟩
    rw [hr]
    sim_lines
    exact hS.left_filling rfl rfl rfl fun M' hG hB =>
      ⟨hG, hB.isBstr hne hv_size hv_ptr hv_len rfl⟩))

end Equiv
