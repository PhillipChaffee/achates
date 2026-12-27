import StreamEquiv.TreeWrap
import StreamEquiv.CtrPrefix

/-!
# A wrapper's read whose bytes are then changed

`stream_aes_ctr.c` reads from the stream it wraps into the caller's buffer,
and xors its keystream into the bytes that came. What it needs of its `priv`
after the read (`Loose.cipher`), and the end of such a read
(`Loose.read_changed`).
-/

namespace Equiv.StreamGen
open Achates rmpv_stream

section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 : List Nat} {W : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums}

/-- The cipher's state and the counter block in the `priv` of
`stream_aes_ctr.c`. -/
theorem Loose.cipher (h : Loose init wd K (d + 1) m0 N0 W b q pp P v n m)
    (hf : v.fill_buffer = .AesCtrFillBuffer) {w : stream_aes_ctr.Priv} (hw : v.priv_ = .AesCtr w) :
    ∃ (c : Nat) (a : Ptr), pp = .obj c 0 ∧ c ∈ P ∧ StructAt m c 32 ∧ FieldIs m (.obj c 0) 8 Ptr a ∧
      wd.keys a w.aes ∧ Region m (.obj c 16) w.iv.val := by
  have hb := h.back
  rcases hb with hb | ⟨c, w', ip, iv, N, rfl, rfl, h1, h2, h3, h4, -⟩ |
    ⟨c, w', ip, a, iv, N, rfl, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ |
    ⟨c, w', ab, ps, Ns, rfl, rfl, h1, h2, h3, h4, -⟩
  · exfalso
    rcases hb with ⟨h1, h2, h3, -⟩ | ⟨_, _, _, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, _, -, -, -, h1, h2, h3, -⟩ |
      ⟨_, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;> simp [hf] at h1
  · simp [hf] at h2
  · rw [hw] at h1
    cases h1
    exact ⟨c, a, rfl, by simp, h5, h7, h8.1, h9⟩
  · simp [hf] at h2

/-- The end of a read of `r` bytes into the caller's buffer, from the port's
`t` to its `t1`, whose first `r` were then changed to `y`. -/
theorem Loose.read_changed {v0 v1 v2 : stream_h.Stream} {buf : Ptr} {l : Int}
    {t t1 : List Aeneas.Std.U8} {y : Aeneas.Std.Slice Aeneas.Std.U8} {t2 : Aeneas.Std.Slice Aeneas.Std.U8}
    {r : Achates.I32} {x : Aeneas.Std.I32} {len' : Achates.I32}
    (h : Loose init wd K d m0 N0 (Span buf (SInt.toInt r).toNat) b q pp P v1 n m) (hx : x = i32 r)
    (hF : BufFilled m buf l (SInt.toInt r) t t1) (hb : ∀ c o, buf = .obj c o → c ∉ b :: P ∧ ¬ K c)
    (hp : ∃ c o, buf = .obj c o)
    (hu : UnchangedIn m m' [(buf, (SInt.toInt r).toNat)]) (hy : y.val.length = (t1.take (SInt.toInt r).toNat).length)
    (hr : Region m' buf y.val) (ht : t2.val = y.val ++ t1.drop (SInt.toInt r).toNat) (hl : l ≤ SInt.toInt len')
    (hl1 : (SInt.toInt r).toNat ≤ t1.length)
    (hv : v2 = withNums v1 n v2.buffer) (hpv : v2 = withPriv v0 v2.priv_) :
    ReadOf wd K d m0 (.obj b 0) q N0 buf len' t r m' x v2 t2.val ∧ v2 = withPriv v0 v2.priv_ := by
  obtain ⟨c, o, rfl⟩ := hp
  have h' : Loose init wd K d m0 N0 (Span (.obj c o) (SInt.toInt r).toNat) b q pp P v1 n m' :=
    h.wrote (fun A => (moved_unchangedIn hu [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h))
      (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hb _ _ rfl) _ (fun _ _ h => h) (fun _ _ h => h)
  have hy' : y.val.length = (SInt.toInt r).toNat := by rw [hy, List.length_take]; omega
  refine h'.read_end hx ⟨hF.le, ?_, ?_, ?_⟩ hl (fun _ _ h => h) hv hpv
  · rw [ht, ← hF.length, List.length_append, hy', List.length_drop]; omega
  · rw [ht, List.take_left' hy']; exact hr
  · rw [ht, List.drop_left' hy']; exact hF.rest

end

/-- `apply_keystream` over the first `len` bytes of `t`, on a slice of those
alone. -/
theorem keystream_first {p : stream_aes_ctr.Priv} {pos : Aeneas.Std.U64} {t : Aeneas.Std.Slice Aeneas.Std.U8}
    {len : Aeneas.Std.I32} (h0 : 0 ≤ len.val) (hb : len.val ≤ t.length) :
    ∃ d : Aeneas.Std.Slice Aeneas.Std.U8, d.val = t.val.take len.val.toNat ∧ d.length = len.val.toNat ∧
      (∀ y : Aeneas.Std.Slice Aeneas.Std.U8, y.length = d.length →
        (ext (t.val.drop len.val.toNat) y).val = y.val ++ t.val.drop len.val.toNat) ∧
      stream_aes_ctr.apply_keystream p pos t len =
        Aeneas.Std.bind (stream_aes_ctr.apply_keystream p pos d len) fun y =>
          .ok (ext (t.val.drop len.val.toNat) y) := by
  have hm : t.val.length ≤ Aeneas.Std.Usize.max := t.property
  have hb' : len.val ≤ t.val.length := hb
  have hl : (t.val.take len.val.toNat).length = len.val.toNat := by rw [List.length_take]; omega
  obtain ⟨d, hd⟩ : ∃ d : Aeneas.Std.Slice Aeneas.Std.U8, d.val = t.val.take len.val.toNat :=
    ⟨.from (t.val.take len.val.toNat) (by omega), Aeneas.Std.Slice.from_val ..⟩
  have hdl : d.length = len.val.toNat := by show d.val.length = _; rw [hd, hl]
  have he : ∀ y : Aeneas.Std.Slice Aeneas.Std.U8, y.length = d.length →
      (y.val ++ t.val.drop len.val.toNat).length ≤ Aeneas.Std.Usize.max := fun y hy => by
    have hy' : y.val.length = d.length := hy
    rw [List.length_append, List.length_drop, hy', hdl]; omega
  have ht : t = ext (t.val.drop len.val.toNat) d := by
    refine Aeneas.Std.Slice.ext _ _ ?_
    rw [ext_val (he d rfl), hd, List.take_append_drop]
  refine ⟨d, hd, hdl, fun y hy => ext_val (he y hy), ?_⟩
  conv => lhs; rw [ht]
  exact keystream_prefix (by omega) (he d rfl)

end Equiv.StreamGen
