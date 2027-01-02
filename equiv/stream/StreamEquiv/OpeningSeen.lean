import Equiv.HostSeen
import StreamEquiv.Backends
import StreamEquiv.StillSeen

/-!
# What an open asks of a backend, in a world that goes on between calls

`AllOpenSeen` is `AllOpen` of `StreamEquiv/Backends.lean`, and `AllStillSeen`
is `AllStill` of `StreamEquiv/ConcatSize.lean`, with the fact that how the
world is seen before a call (`sees m.world h`) is how it is seen after it.
With the relation that always holds each is the old one (`AllOpen.still`,
`AllStill.still`).
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

variable {H : Type}

/-- `OpenSpec1` in a world that goes on. -/
def OpenSpec1Seen (sees : Nat → H → Prop) (init : M Unit) (wd : World) (K : Nat → Prop) (f : Nat → Ptr → M I32)
    (g : H → stream_h.Stream → Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream), sees m.world h →
    Newborn init wd K m b c ip gp v →
    Equal (fun r m' y => (y.1 = i32 r ∧ OpenLeft init wd K [] m b c ip gp v r m' y.2.2) ∧ sees m'.world y.2.1)
      (fun fuel => f fuel (.obj b 0)) m (g h v)

/-- `OpenSpec` in a world that goes on. -/
def OpenSpecSeen (sees : Nat → H → Prop) (init : M Unit) (wd : World) (K : Nat → Prop)
    (ok : stream_h.StreamOpenArgs → Prop) (f : Nat → Ptr → Ptr → M I32)
    (g : H → stream_h.Stream → stream_h.StreamOpenArgs →
      Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs)) : Prop :=
  ∀ (G : List Nat) (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream) (ap : Ptr)
    (a : stream_h.StreamOpenArgs), sees m.world h → Newborn init wd K m b c ip gp v → ArgsAt wd K G m b ap a → ok a →
    Equal (fun r m' y => (y.1 = i32 r ∧ ArgsBack a y.2.2.2 ∧ OpenLeft init wd K G m b c ip gp v r m' y.2.2.1) ∧
        sees m'.world y.2.1)
      (fun fuel => f fuel (.obj b 0) ap) m (g h v a)

/-- `AllOpen` in a world that goes on. -/
structure AllOpenSeen (sees : Nat → H → Prop) (init : M Unit) (wd : World) (inst : host.Host H) (c1 : OpenFns)
    (c2 : Open2Fns) : Prop where
  opens : ∀ f, f ≠ .Null → ∀ K, OpenSpec1Seen sees init wd K (c1 f) (fun h v => backend.call_open inst h f v)
  opens2 : ∀ f, f ≠ .Null → ∀ K, OpenSpecSeen sees init wd K (SpecialFits f) (c2 f)
    (fun h v a => backend.call_open2 inst h f v a)
  mono : ∀ f s, FuelMono fun fu => c1 f fu s
  mono2 : ∀ f s a, FuelMono fun fu => c2 f fu s a

/-- `AllStill` in a world that goes on. -/
structure AllStillSeen (sees : Nat → H → Prop) (init : M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat), sees m.world h →
    KeptIn init K m → Tree wd K d m s v N → v.get_size = f →
    Equal (fun r m' y => (y.1 = i64 r ∧ Unchanged m m' ∧ Tree wd K d m' s y.2.2 N) ∧ sees m'.world y.2.1)
      (fun fuel => c f fuel s) m (backend.call_get_size inst h v)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)

section
variable {sees : Nat → H → Prop} {init : M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {inst : host.Host H}

theorem AllOpen.still {c1 : OpenFns} {c2 : Open2Fns} (h : AllOpen init wd inst c1 c2) :
    AllOpenSeen Host.Seen.Still init wd inst c1 c2 where
  opens f hf K m h' b c ip gp v _ hn := (h.opens f hf K m h' b c ip gp v hn).imp fun _ _ _ hr => ⟨hr, trivial⟩
  opens2 f hf K G m h' b c ip gp v ap a _ hn ha hs :=
    (h.opens2 f hf K G m h' b c ip gp v ap a hn ha hs).imp fun _ _ _ hr => ⟨hr, trivial⟩
  mono := h.mono
  mono2 := h.mono2

theorem AllStill.still {c : SizeFns} (h : AllStill init wd K d inst c) : AllStillSeen Host.Seen.Still init wd K d inst c where
  does f hf m h' s v N _ hk hs hv := (h.does f hf m h' s v N hk hs hv).imp fun _ _ _ hr => ⟨hr, trivial⟩
  mono := h.mono

theorem AllStaysSeen.still {c : SizeFns} (h : AllStaysSeen sees init wd K d inst c) : AllStillSeen sees init wd K d inst c where
  does f hf m h' s v N hw hk hs hv := (h.does f hf m h' s v N hw hk hs hv).imp fun _ _ _ hr =>
    ⟨⟨hr.1.1.1, hr.1.2.1, hr.1.2.2⟩, hr.2⟩
  mono := h.mono
end

variable [Stream.Ext.«long(*)(struct_stream*)»]

/-- `stream_get_size_still` in a world that goes on. -/
theorem stream_get_size_still_seen (H : Type) (inst : host.Host H) (h : H) (sees : Nat → H → Prop) (m : Mem)
    (h_sees : sees m.world h) (wd : World) (K : Nat → Prop) (d : Nat) (h_statics : KeptIn Stream.Statics.init K m) (s : Ptr)
    (v_s : stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N) (csz : SizeFns)
    (h_size : AllStillSeen sees Stream.Statics.init wd K d inst csz) :
    Equal (fun r m' y => (y.1 = i64 r ∧ Unchanged m m' ∧ Tree wd K d m' s y.2.2 N) ∧ sees m'.world y.2.1)
      (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨csz .AesCtrGetSize fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csz .SliceGetSize fuel⟩ _ fuel s) m
      (stream.stream_get_size inst h v_s) :=
  stream_get_size_by inst h h_s csz (fun h0 => h_size.does _ h0 m h s v_s N h_sees h_statics h_s rfl) (h_size.mono _ s)
    ⟨⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), unchanged_refl _, h_s⟩, h_sees⟩

end Equiv.StreamGen
