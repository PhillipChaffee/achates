import StreamEquiv.TreeRun
import Stream
set_option maxHeartbeats 1000000
namespace Equiv.StreamGen
open Achates Equiv Equiv.TreeTactic Equiv.SimTactic

variable [Stream.Ext.«long(*)(struct_stream*)»]

/-- The port's `stream_get_size`: -1, or the backend's. -/
theorem port_get_size {H : Type} (inst : rmpv_stream.host.Host H) (h : H) (v : rmpv_stream.stream_h.Stream) :
    rmpv_stream.stream.stream_get_size inst h v =
      if fn_backend_GetSizeFn v.get_size = .null then .ok ((-1)#i64, h, v)
      else rmpv_stream.backend.call_get_size inst h v := by
  unfold rmpv_stream.stream.stream_get_size
  cases v with
  | mk a1 a2 a3 a4 g => cases g <;> rfl

theorem stream_get_size (H : Type) (inst : rmpv_stream.host.Host H) (h : H) (m : Achates.Mem) (wd : World) (K : Nat → Prop) (d : Nat)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Achates.Ptr)
    (v_s : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Tree wd K d m s v_s N)
    
    (csz : SizeFns) (h_size : AllSize Stream.Statics.init wd K d inst csz)
     :
    Equal (fun r m' y => (y.1 = i64 r ∧ OnlyPriv v_s y.2.2 ∧ SameBlock m m' s) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨csz .AesCtrGetSize fuel⟩ ⟨csz .BsGetSize fuel⟩ ⟨csz .CbGetSize fuel⟩ ⟨csz .ConcatGetSize fuel⟩ ⟨csz .FileGetSize fuel⟩ ⟨csz .LavfGetSize fuel⟩ ⟨csz .SliceGetSize fuel⟩ _ fuel s) m
      (rmpv_stream.stream.stream_get_size inst h v_s) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hS⟩ := h_s.held h_statics Nowhere
  refine Sim.equal ?_
  generalize hP : Ret _ = P0
  rw [port_get_size]
  tree_unfold
  tree_run

end Equiv.StreamGen
