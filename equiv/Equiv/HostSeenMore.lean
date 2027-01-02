import Equiv.HostSeen
import Equiv.Aes
import Equiv.AvioClose
import Equiv.AvioSeek
import Equiv.AvOpt
import Equiv.Env
import Equiv.KeepsSeen
import Equiv.StrList

/-!
# More contracts with a world that goes on between calls

As `Equiv/HostSeen.lean`, for the contracts that `Equiv/Avio.lean`,
`Equiv/AvioSeek.lean`, `Equiv/AvioClose.lean`, `Equiv/AvOpt.lean`,
`Equiv/StrList.lean`, `Equiv/Env.lean` and `Equiv/Aes.lean` have.
-/

namespace Equiv
open Achates

namespace Host.Seen

variable {H : Type} (sees : Nat → H → Prop)

/-- `avio_write` (`Host.avioWrite`). -/
def avioWrite (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → M Unit)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (buf : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32), sees m.world h → names c k.id →
    Region m buf (s.val.take (SInt.toInt len).toNat) →
    0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun _ m' y => UnchangedIn m m' [(c, avioSizeof)] ∧ sees m'.world y) (fun _ => f c buf len) m
      (g h k s (i32 len))

/-- `avio_seek_time` (`Host.avioSeekTime`). -/
def avioSeekTime (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → I32 → I64 → I32 → M I64)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.I32 → Aeneas.Std.I64 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (i : I32) (t : I64) (l : I32), sees m.world h →
    names c k.id →
    Equal (fun r m' y => (UnchangedIn m m' [(c, avioSizeof)] ∧ y.1 = i64 r) ∧ sees m'.world y.2) (fun _ => f c i t l) m
      (g h k (i32 i) (i64 t) (i32 l))

/-- `av_opt_get` (`Host.avOptGet`). -/
def avOptGet (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (p : Ptr)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (out : Ptr), sees m.world h → names c k.id → IsCStr m p s →
    Writable m out 8 8 →
    Equal (fun r m' y => (match y.1 with
        | none => SInt.toInt r < 0 ∧ UnchangedIn m m' [(out, 8)]
        | some v => 0 ≤ SInt.toInt r ∧ ∃ b, m.blocks.size ≤ b ∧ TextAt m' b v ∧
            UnchangedInBut m m' [(out, 8)] [b] ∧ FieldIs m' out 0 Ptr (.obj b 0)) ∧ sees m'.world y.2)
      (fun _ => f c p 1 out) m (g h k s)

/-- `av_opt_set` (`Host.avOptSet`). -/
def avOptSet (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext) (p q : Ptr)
    (s v : Aeneas.Std.Slice Aeneas.Std.U8), sees m.world h → names c k.id → IsCStr m p s → IsCStr m q v →
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i32 r) ∧ sees m'.world y.2) (fun _ => f c p q 1) m (g h k s v)

/-- `avio_close` (`Host.avioClose`). -/
def avioClose (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Nat) (k : rmpv_stream.avio.AvioContext), sees m.world h → names (.obj c 0) k.id → CtxAt m c →
    Equal (fun r m' y => (Freed m m' [c] ∧ y.1 = i32 r) ∧ sees m'.world y.2) (fun _ => f (.obj c 0)) m (g h k)

/-- A list of names of the world's (`Host.strList`). -/
def strList (f : M Ptr)
    (g : H → Aeneas.Std.Result
      (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H), sees m.world h → ParentsIn m →
    Equal (fun r m' y => NewNames 12 m m' r y.1.val ∧ sees m'.world y.2)
      (fun _ => f) m (g h)

/-- `getenv` (`Host.getenvWorld`). -/
def getenvWorld (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8), sees m.world h →
    IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => ((m.blocks.size ≤ m'.blocks.size ∧
          (∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
          ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
            WorldBlock blk ∧ blk.parent = none) ∧
        match y.1 with
        | none => r = .null
        | some v => Region m' r (v.val ++ [⟨0⟩]) ∧
            ∃ b o blk, r = .obj b o ∧ m'.blocks[b]? = some blk ∧ WorldBlock blk) ∧ sees m'.world y.2)
      (fun _ => f p) m (g h s)

/-- `avio_flush` (`Host.avioFlush`). The number after the call is seen as the
state after the world's `avio_error`: the C side reads the context's member
and makes no call for it. -/
def avioFlush
    (error : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Unit) (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result H) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (k : rmpv_stream.avio.AvioContext), sees m.world h → names c k.id →
    Equal (fun _ m' h' => UnchangedIn m m' [(c, avioSizeof)] ∧
        ∃ (e : I32) (h'' : H), (error h' k = .ok (i32 e, h'') ∧ FieldIs m' c 84 I32 e) ∧ sees m'.world h'')
      (fun _ => f c) m (g h k)

/-- `av_aes_crypt` (`Host.aesCrypt`), which the port has of its own. It works
on its arguments alone: what the number was seen as, it is seen as after the
call. -/
def aesCrypt {κ : Type} (ciphers : Ptr → κ → Prop)
    (f : Ptr → Ptr → Ptr → I32 → Ptr → I32 → M Unit)
    (g : κ → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)) : Prop :=
  Host.aesCrypt ciphers f g ∧ ∀ h a dst src n iv back, KeepsSeen (sees · h) (f a dst src n iv back)

/-! ## A world that never changes what it answers -/

theorem avioWrite_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → M Unit)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result H) :
    avioWrite Still names f g ↔ Host.avioWrite names f g := by contract_still avioWrite
theorem avioSeekTime_still (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → I32 → I64 → I32 → M I64)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.I32 → Aeneas.Std.I64 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I64 × H)) :
    avioSeekTime Still names f g ↔ Host.avioSeekTime names f g := by contract_still avioSeekTime
theorem avOptGet_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) :
    avOptGet Still names f g ↔ Host.avOptGet names f g := by contract_still avOptGet
theorem avOptSet_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → Ptr → I32 → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) :
    avOptSet Still names f g ↔ Host.avOptSet names f g := by contract_still avOptSet
theorem avioClose_still (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H)) :
    avioClose Still names f g ↔ Host.avioClose names f g := by contract_still avioClose
theorem strList_still (f : M Ptr)
    (g : H → Aeneas.Std.Result
      (Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) :
    strList Still f g ↔ Host.strList f g := by contract_still strList
theorem getenvWorld_still (f : Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) :
    getenvWorld Still f g ↔ Host.getenvWorld f g := by contract_still getenvWorld
theorem avioFlush_still
    (error : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result (Aeneas.Std.I32 × H))
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M Unit) (g : H → rmpv_stream.avio.AvioContext → Aeneas.Std.Result H) :
    avioFlush Still error names f g ↔ Host.avioFlush error names f g := by contract_still avioFlush
theorem aesCrypt_still {κ : Type} (ciphers : Ptr → κ → Prop)
    (f : Ptr → Ptr → Ptr → I32 → Ptr → I32 → M Unit)
    (g : κ → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8)) :
    aesCrypt (H := H) Still ciphers f g ↔ Host.aesCrypt ciphers f g :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩

end Host.Seen
end Equiv
