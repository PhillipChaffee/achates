import StreamEquiv.TreeWrap
import Equiv.HostSeenMore

/-!
# A wrapper's read whose bytes are then changed

`stream_aes_ctr.c` reads from the stream it wraps into the caller's buffer,
and xors its keystream into the bytes that came. What it needs of its `priv`
after the read (`Loose.cipher`), and the end of such a read
(`Loose.read_changed`).
-/

namespace Equiv.StreamGen
open Achates rmpv_stream

theorem _root_.Stream.Sys.Bswap_h.av_bswap64.inward (fuel : Nat) (x : U64) :
    Inward (Stream.Sys.Bswap_h.av_bswap64 fuel x) := by
  obtain ⟨y, hy⟩ : ∃ y, Stream.Sys.Bswap_h.av_bswap64 fuel x = pure y := ⟨_, rfl⟩
  exact hy ▸ .pure y

/-- The cipher of `stream_aes_ctr.c` keeps what is known of the world outside
where `av_aes_crypt` does. -/
theorem apply_keystream_keeps_seen [Stream.Ext.av_aes_crypt] {S : Nat → Prop}
    (h : ∀ a dst src n iv back, KeepsSeen S (Stream.Ext.av_aes_crypt.call a dst src n iv back))
    (fuel : Nat) (p : Ptr) (pos : U64) (data : Ptr) (len : I32) :
    KeepsSeen S (Stream.Stream.Stream_aes_ctr_c.apply_keystream fuel p pos data len) := by
  unfold Stream.Stream.Stream_aes_ctr_c.apply_keystream
  keeps_seen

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
      ⟨_, _, -, -, -, h1, h2, h3, -⟩ | ⟨_, _, -, -, -, h1, h2, h3, -⟩ <;> simp [hf] at h1
  · simp [hf] at h2
  · rw [hw] at h1
    cases h1
    exact ⟨c, a, rfl, by simp, h5, h7, h8.1, h9⟩
  · simp [hf] at h2

/-- The end of a read of `r` bytes into the caller's buffer, from the port's
`t` to its `t1`, whose first `r` were then changed: the port's are `y` then. -/
theorem Loose.read_changed {v0 v1 v2 : stream_h.Stream} {buf : Ptr} {l : Int}
    {t t1 : List Aeneas.Std.U8} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    {r : Achates.I32} {x : Aeneas.Std.I32} {len' : Achates.I32}
    (h : Loose init wd K d m0 N0 (Span buf (SInt.toInt r).toNat) b q pp P v1 n m) (hx : x = i32 r)
    (hF : BufFilled m buf l (SInt.toInt r) t t1) (hb : ∀ c o, buf = .obj c o → c ∉ b :: P ∧ ¬ K c)
    (hp : ∃ c o, buf = .obj c o)
    (hu : UnchangedIn m m' [(buf, (SInt.toInt r).toNat)]) (hy : y.val.length = t1.length)
    (hr : Region m' buf (y.val.take (SInt.toInt r).toNat))
    (ht : y.val.drop (SInt.toInt r).toNat = t1.drop (SInt.toInt r).toNat) (hl : l ≤ SInt.toInt len')
    (hv : v2 = withNums v1 n v2.buffer) (hpv : v2 = withPriv v0 v2.priv_) :
    ReadOf wd K d m0 (.obj b 0) q N0 buf len' t r m' x v2 y.val ∧ v2 = withPriv v0 v2.priv_ := by
  obtain ⟨c, o, rfl⟩ := hp
  have h' : Loose init wd K d m0 N0 (Span (.obj c o) (SInt.toInt r).toNat) b q pp P v1 n m' :=
    h.wrote (fun A => (moved_unchangedIn hu [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h))
      (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hb _ _ rfl) _ (fun _ _ h => h) (fun _ _ h => h)
  exact h'.read_end hx ⟨hF.le, hy.trans hF.length, hr, ht.trans hF.rest⟩ hl (fun _ _ h => h) hv hpv

end

end Equiv.StreamGen
