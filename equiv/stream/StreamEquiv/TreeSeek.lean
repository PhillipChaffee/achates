import StreamEquiv.TreeCallee

/-! # The backend's other functions, through the stream's pointers

`Seeks`, `Sizes` and `Writes` say of a backend's `seek`, `get_size` and
`write_buffer` what `Fills` says of its `fill_buffer`: handed a stream of
that backend, both sides return the same and leave the same stream.
`PtrCall.call_seek` and its like are the C side's call through the pointer,
and `call_seek` and its like say that it does what the port's function of
that name does.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream
open Aeneas.Std (Result)

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type}

/-- The C side's `seek` of each backend, by its fuel. -/
abbrev SeekFns := backend.SeekFn → Nat → Ptr → Achates.I64 → Achates.M Achates.I32

/-- `c` is the C side's `seek` of the backend `f`, and `g` the port's: handed
a stream of that backend, both return the same and leave the same stream. -/
def Seeks (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.SeekFn)
    (c : Nat → Ptr → Achates.I64 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.I64 → Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : Achates.I64),
    KeptIn init K m → Tree wd K d m s v N → v.seek = f →
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2) (fun fuel => c fuel s pos) m
      (g h v (i64 pos))

/-- Each backend's does (`Seeks`) with a stream that wraps others at most `d`
deep, and more fuel changes no run of it. -/
structure AllSeek (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H)
    (c : SeekFns) : Prop where
  does : ∀ f, f ≠ .Null → Seeks init wd K d f (c f) (backend.call_seek inst)
  mono : ∀ f s p, FuelMono (fun fu => c f fu s p)

/-- `s->seek(s, pos)`. -/
def PtrCall.call_seek (c : SeekFns) : backend.SeekFn → Nat → Ptr → Achates.I64 → Achates.M Achates.I32
  | .Null => fun _ _ _ => Achates.ub "call through a null pointer"
  | f => c f

theorem PtrCall.call_seek_mono {inst : host.Host H} {c : SeekFns} (h : AllSeek init wd K d inst c)
    (f : backend.SeekFn) (s : Ptr) (p : Achates.I64) : FuelMono (fun fu => PtrCall.call_seek c f fu s p) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s p

theorem call_seek (inst : host.Host H) (h : H) (m : Mem) (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (pos : Achates.I64) (c : SeekFns)
    (h_seek : AllSeek init wd K d inst c) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_seek c v.seek fuel s pos) m (backend.call_seek inst h v (i64 pos)) := by
  by_cases h0 : v.seek = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_seek.does v.seek h0 m h s v N pos h_statics h_s rfl
    revert h0 this
    cases v.seek <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

/-- The C side's `get_size` of each backend, by its fuel. -/
abbrev SizeFns := backend.GetSizeFn → Nat → Ptr → Achates.M Achates.I64

/-- `v'` is `v` but for what the backend holds of its own. -/
def OnlyPriv (v v' : stream_h.Stream) : Prop := v' = withPriv v v'.priv_

theorem OnlyPriv.refl (v : stream_h.Stream) : OnlyPriv v v := by cases v; rfl

theorem SameBlock.refl (m : Mem) (s : Ptr) : SameBlock m m s := fun _ _ _ => rfl

/-- As `Seeks`, for `get_size`, which writes nothing to the struct it is
handed. -/
def Sizes (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.GetSizeFn)
    (c : Nat → Ptr → Achates.M Achates.I64)
    (g : H → stream_h.Stream → Result (Aeneas.Std.I64 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat),
    KeptIn init K m → Tree wd K d m s v N → v.get_size = f →
    Equal (fun r m' y => (y.1 = i64 r ∧ OnlyPriv v y.2.2 ∧ SameBlock m m' s) ∧
        After wd K d m s N Nowhere m' y.2.2) (fun fuel => c fuel s) m (g h v)

structure AllSize (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H)
    (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → Sizes init wd K d f (c f) (backend.call_get_size inst)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)

/-- `s->get_size(s)`. -/
def PtrCall.call_get_size (c : SizeFns) : backend.GetSizeFn → Nat → Ptr → Achates.M Achates.I64
  | .Null => fun _ _ => Achates.ub "call through a null pointer"
  | f => c f

theorem PtrCall.call_get_size_mono {inst : host.Host H} {c : SizeFns} (h : AllSize init wd K d inst c)
    (f : backend.GetSizeFn) (s : Ptr) : FuelMono (fun fu => PtrCall.call_get_size c f fu s) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s

theorem call_get_size (inst : host.Host H) (h : H) (m : Mem) (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (c : SizeFns)
    (h_size : AllSize init wd K d inst c) :
    Equal (fun r m' y => (y.1 = i64 r ∧ OnlyPriv v y.2.2 ∧ SameBlock m m' s) ∧
        After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_get_size c v.get_size fuel s) m (backend.call_get_size inst h v) := by
  by_cases h0 : v.get_size = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_size.does v.get_size h0 m h s v N h_statics h_s rfl
    revert h0 this
    cases v.get_size <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

/-- The C side's `write_buffer` of each backend, by its fuel. -/
abbrev WriteFns := backend.WriteBufferFn → Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32

/-- As `Seeks`, for `write_buffer`: handed `len` bytes at `buf`, none of them
in the stream's own blocks, both write the same and at most `len`. -/
def Writes (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.WriteBufferFn)
    (c : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32),
    KeptIn init K m → Tree wd K d m s v N → v.write_buffer = f →
    Region m buf (t.val.take (SInt.toInt len).toNat) → (∀ b o, buf = .obj b o → b ∉ N) →
    0 < SInt.toInt len → SInt.toInt len ≤ t.length →
    Equal (fun r m' y => (y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => c fuel s buf len) m (g h v t (i32 len))

structure AllWrite (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H)
    (c : WriteFns) : Prop where
  does : ∀ f, f ≠ .Null → Writes init wd K d f (c f) (backend.call_write_buffer inst)
  mono : ∀ f s b l, FuelMono (fun fu => c f fu s b l)

/-- `s->write_buffer(s, buf, len)`. -/
def PtrCall.call_write_buffer (c : WriteFns) : backend.WriteBufferFn → Nat → Ptr → Ptr → Achates.I32 →
    Achates.M Achates.I32
  | .Null => fun _ _ _ _ => Achates.ub "call through a null pointer"
  | f => c f

theorem PtrCall.call_write_buffer_mono {inst : host.Host H} {c : WriteFns} (h : AllWrite init wd K d inst c)
    (f : backend.WriteBufferFn) (s b : Ptr) (l : Achates.I32) :
    FuelMono (fun fu => PtrCall.call_write_buffer c f fu s b l) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s b l

theorem call_write_buffer (inst : host.Host H) (h : H) (m : Mem) (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (h_buf : Region m buf (t.val.take (SInt.toInt len).toNat)) (h_buf_off : ∀ b o, buf = .obj b o → b ∉ N)
    (h_len : 0 < SInt.toInt len) (h_buf_room : SInt.toInt len ≤ t.length) (c : WriteFns)
    (h_write : AllWrite init wd K d inst c) :
    Equal (fun r m' y => (y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_write_buffer c v.write_buffer fuel s buf len) m
      (backend.call_write_buffer inst h v t (i32 len)) := by
  by_cases h0 : v.write_buffer = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_write.does v.write_buffer h0 m h s v N buf t len h_statics h_s rfl h_buf h_buf_off h_len h_buf_room
    revert h0 this
    cases v.write_buffer <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

/-! ### For a world that goes on

The same, where a call may find the world outside as the last one left it: the
state the C side starts in is seen as the port's (`sees`), and so is the one
it ends in. -/

section seen
variable {sees : Nat → H → Prop}

/-- `Seeks` for a world that goes on. -/
def SeeksSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.SeekFn)
    (c : Nat → Ptr → Achates.I64 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.I64 → Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : Achates.I64), sees m.world h →
    KeptIn init K m → Tree wd K d m s v N → v.seek = f →
    Equal (fun r m' y => (y.1 = i32 r ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => c fuel s pos) m (g h v (i64 pos))

/-- `AllSeek` for a world that goes on. -/
structure AllSeekSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : SeekFns) : Prop where
  does : ∀ f, f ≠ .Null → SeeksSeen sees init wd K d f (c f) (backend.call_seek inst)
  mono : ∀ f s p, FuelMono (fun fu => c f fu s p)

theorem PtrCall.call_seek_mono_seen {inst : host.Host H} {c : SeekFns} (h : AllSeekSeen sees init wd K d inst c)
    (f : backend.SeekFn) (s : Ptr) (p : Achates.I64) : FuelMono (fun fu => PtrCall.call_seek c f fu s p) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s p

theorem call_seek_seen (sees : Nat → H → Prop) (inst : host.Host H) (h : H) (m : Mem) (h_sees : sees m.world h)
    (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (pos : Achates.I64) (c : SeekFns)
    (h_seek : AllSeekSeen sees init wd K d inst c) :
    Equal (fun r m' y => (y.1 = i32 r ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_seek c v.seek fuel s pos) m (backend.call_seek inst h v (i64 pos)) := by
  by_cases h0 : v.seek = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_seek.does v.seek h0 m h s v N pos h_sees h_statics h_s rfl
    revert h0 this
    cases v.seek <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

/-- `Sizes` for a world that goes on. -/
def SizesSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (f : backend.GetSizeFn)
    (c : Nat → Ptr → Achates.M Achates.I64)
    (g : H → stream_h.Stream → Result (Aeneas.Std.I64 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat), sees m.world h →
    KeptIn init K m → Tree wd K d m s v N → v.get_size = f →
    Equal (fun r m' y => ((y.1 = i64 r ∧ OnlyPriv v y.2.2 ∧ SameBlock m m' s) ∧ sees m'.world y.2.1) ∧
        After wd K d m s N Nowhere m' y.2.2) (fun fuel => c fuel s) m (g h v)

/-- `AllSize` for a world that goes on. -/
structure AllSizeSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → SizesSeen sees init wd K d f (c f) (backend.call_get_size inst)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)

theorem PtrCall.call_get_size_mono_seen {inst : host.Host H} {c : SizeFns} (h : AllSizeSeen sees init wd K d inst c)
    (f : backend.GetSizeFn) (s : Ptr) : FuelMono (fun fu => PtrCall.call_get_size c f fu s) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s

theorem call_get_size_seen (sees : Nat → H → Prop) (inst : host.Host H) (h : H) (m : Mem) (h_sees : sees m.world h)
    (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (c : SizeFns)
    (h_size : AllSizeSeen sees init wd K d inst c) :
    Equal (fun r m' y => ((y.1 = i64 r ∧ OnlyPriv v y.2.2 ∧ SameBlock m m' s) ∧ sees m'.world y.2.1) ∧
        After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_get_size c v.get_size fuel s) m (backend.call_get_size inst h v) := by
  by_cases h0 : v.get_size = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_size.does v.get_size h0 m h s v N h_sees h_statics h_s rfl
    revert h0 this
    cases v.get_size <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

/-- `Writes` for a world that goes on. -/
def WritesSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (f : backend.WriteBufferFn) (c : Nat → Ptr → Ptr → Achates.I32 → Achates.M Achates.I32)
    (g : H → stream_h.Stream → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32), sees m.world h →
    KeptIn init K m → Tree wd K d m s v N → v.write_buffer = f →
    Region m buf (t.val.take (SInt.toInt len).toNat) → (∀ b o, buf = .obj b o → b ∉ N) →
    0 < SInt.toInt len → SInt.toInt len ≤ t.length →
    Equal (fun r m' y => ((y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ sees m'.world y.2.1) ∧
        After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => c fuel s buf len) m (g h v t (i32 len))

/-- `AllWrite` for a world that goes on. -/
structure AllWriteSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : WriteFns) : Prop where
  does : ∀ f, f ≠ .Null → WritesSeen sees init wd K d f (c f) (backend.call_write_buffer inst)
  mono : ∀ f s b l, FuelMono (fun fu => c f fu s b l)

theorem PtrCall.call_write_buffer_mono_seen {inst : host.Host H} {c : WriteFns}
    (h : AllWriteSeen sees init wd K d inst c) (f : backend.WriteBufferFn) (s b : Ptr) (l : Achates.I32) :
    FuelMono (fun fu => PtrCall.call_write_buffer c f fu s b l) := by
  cases f
  case Null => exact fun _ => FuelLe.refl _
  all_goals exact h.mono _ s b l

theorem call_write_buffer_seen (sees : Nat → H → Prop) (inst : host.Host H) (h : H) (m : Mem) (h_sees : sees m.world h)
    (h_statics : KeptIn init K m) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v N) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32)
    (h_buf : Region m buf (t.val.take (SInt.toInt len).toNat)) (h_buf_off : ∀ b o, buf = .obj b o → b ∉ N)
    (h_len : 0 < SInt.toInt len) (h_buf_room : SInt.toInt len ≤ t.length) (c : WriteFns)
    (h_write : AllWriteSeen sees init wd K d inst c) :
    Equal (fun r m' y => ((y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ sees m'.world y.2.1) ∧
        After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => PtrCall.call_write_buffer c v.write_buffer fuel s buf len) m
      (backend.call_write_buffer inst h v t (i32 len)) := by
  by_cases h0 : v.write_buffer = .Null
  · rw [h0]
    exact ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩
  · have := h_write.does v.write_buffer h0 m h s v N buf t len h_sees h_statics h_s rfl h_buf h_buf_off h_len h_buf_room
    revert h0 this
    cases v.write_buffer <;> intro h0 this
    case Null => exact absurd rfl h0
    all_goals exact this

end seen

end Equiv.StreamGen
