import StreamEquiv.TreeSize
import StreamEquiv.Wrapped
import StreamEquiv.CbSteps

/-!
# `get_size` asked of a stream that another function holds

`open2` of `stream_concat.c` asks each stream it was given for its size while
it holds pointers to all of them. It needs more of a backend's `get_size`
than `AllSize` says: that the call changes no block of the memory it was
called with (`AllStill`). The seven functions of mpv only read: `fstat` of
`stream_file.c` writes to a local, and what the client's and FFmpeg's
functions change is the outside world's.
-/

namespace Equiv.StreamGen
open Achates Equiv Equiv.SimTactic

/-- Each `get_size` does with a stream what the port's does, and changes no
block of the memory it was called with. -/
structure AllStill {H : Type} (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (inst : rmpv_stream.host.Host H) (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → ∀ (m : Mem) (h : H) (s : Ptr) (v : rmpv_stream.stream_h.Stream) (N : List Nat), KeptIn init K m → Tree wd K d m s v N → v.get_size = f →
    Equal (fun r m' y => y.1 = i64 r ∧ Unchanged m m' ∧ Tree wd K d m' s y.2.2 N) (fun fuel => c f fuel s) m (rmpv_stream.backend.call_get_size inst h v)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)

variable [Stream.Ext.«long(*)(struct_stream*)»]

/-- `stream_get_size` on both sides, of a stream that the caller holds: what
is left is what the backend's `get_size` leaves (`R`), or the stream as it
was where it has none. -/
theorem stream_get_size_by {H : Type} (inst : rmpv_stream.host.Host H) (h : H) {m : Achates.Mem} {wd : World} {K : Nat → Prop} {d : Nat}
    {s : Achates.Ptr} {v_s : rmpv_stream.stream_h.Stream} {N : List Nat} (h_s : Tree wd K d m s v_s N) (csz : SizeFns)
    {R : Achates.I64 → Achates.Mem → Aeneas.Std.I64 × H × rmpv_stream.stream_h.Stream → Prop}
    (hcall : v_s.get_size ≠ .Null → Equal R (fun fuel => csz v_s.get_size fuel s) m (rmpv_stream.backend.call_get_size inst h v_s))
    (hmono : FuelMono (fun fu => csz v_s.get_size fu s)) (hnull : R (SInt.toS 64 (SInt.ofInt 32 (-1))) m ((-1)#i64, h, v_s)) :
    Equal R
      (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨csz .AesCtrGetSize fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csz .SliceGetSize fuel⟩ _ fuel s) m
      (rmpv_stream.stream.stream_get_size inst h v_s) := by
  obtain ⟨b, r, pp, P, rfl, -, hA, -, -⟩ := id h_s.node
  have hz : FieldIs m (.obj b 0) 32 Ptr (fn_backend_GetSizeFn v_s.get_size) := by
    obtain ⟨-, -, -, h4, -⟩ := hA.fixed
    exact h4
  have hadd := hA.struct.add 32 (by decide)
  have hload : (Mem.load Ptr (.obj b 32)).run m = .ok (fn_backend_GetSizeFn v_s.get_size, m) := by
    obtain ⟨q, e, hl⟩ := hz
    rw [hadd] at e
    cases e
    exact hl
  refine Sim.equal ?_
  rw [port_get_size]
  sim_unfold
  sim_by hadd
  sim_by hload
  generalize v_s.get_size = f at hload hcall hmono ⊢
  cases f
  case Null =>
    simp only [fn_backend_GetSizeFn, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
    exact Sim.leaf ⟨_, rfl, hnull⟩
  all_goals
    simp only [fn_backend_GetSizeFn, reduceCtorEq, ite_false]
    refine (sim_cond true (by decide)).mpr ?_
    simp only [ite_true]
    sim_by hadd
    sim_by hload
    refine Sim.call_end (hcall nofun) hmono rfl ?_
    rintro a m' y - hy
    exact Sim.leaf ⟨y, rfl, hy⟩

/-- `stream_get_size` with functions that change no memory. -/
theorem stream_get_size_still (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr) (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    (csz : SizeFns) (h_size : AllStill Stream.Statics.init wd K d inst csz) :
    Equal (fun r m' y => y.1 = i64 r ∧ Unchanged m m' ∧ Tree wd K d m' s y.2.2 N)
      (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨csz .AesCtrGetSize fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csz .SliceGetSize fuel⟩ _ fuel s) m
      (rmpv_stream.stream.stream_get_size inst h v_s) :=
  stream_get_size_by inst h h_s csz (fun h0 => h_size.does _ h0 m h s v_s N h_statics h_s rfl) (h_size.mono _ s)
    ⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), unchanged_refl _, h_s⟩

end Equiv.StreamGen
