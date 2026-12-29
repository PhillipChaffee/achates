import StreamEquiv.SlicePort

/-!
# The port's `open2` of `stream_aes_ctr.rs`, in one line for each step
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice Result)
open Aeneas.Std.alloc.vec (Vec)
open Equiv.LavfPort (step_congr)
open rmpv_stream

/-- The port's `priv`, just made. -/
def aesPriv : stream_aes_ctr.Priv := .mk none none (Aeneas.Std.Array.repeat 16#usize 0#u8)

/-- `v` with the functions of `stream_aes_ctr.c` and the `priv` `p`. -/
def aesV (v : stream_h.Stream) (p : stream_aes_ctr.Priv) : stream_h.Stream :=
  .mk v.info .AesCtrFillBuffer v.write_buffer v.seek .AesCtrGetSize v.control .AesCtrClose v.pos v.eof v.mode
    v.stream_origin (.AesCtr p) v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- The `priv` with the stream it wraps. -/
def privOver (iv : stream_h.Stream) : backend.Priv → backend.Priv
  | .AesCtr p => .AesCtr (.mk (some iv) p.aes p.iv)
  | x => x

/-- And opened over the stream `iv`. -/
def aesOver (v iv : stream_h.Stream) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer (if iv.seekable = true then .AesCtrSeek else v.seek) v.get_size v.control v.close v.pos v.eof v.mode
    iv.stream_origin (privOver iv v.priv_) v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type iv.streaming (if iv.seekable = true then true else v.seekable) iv.fast_skip iv.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

section
variable {H : Type} (inst : host.Host H)

/-- What is done with the stream made. -/
def aesRest (v : stream_h.Stream) (u : Vec Aeneas.Std.U8)
    (z : (Aeneas.Std.I32 × Option stream_h.Stream) × H × stream_h.StreamOpenArgs) : Result (Opened2 H) :=
  match z.1.2 with
  | none => .ok (z.1.1, z.2.1, v, { z.2.2 with url := u })
  | some iv =>
    if iv.is_directory = true then innerFail inst innerDir z.2.1 v iv { z.2.2 with url := u }
    else .ok (stream_h.STREAM_OK, z.2.1, aesOver v iv, { z.2.2 with url := u })

theorem aes_port (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) : stream_aes_ctr.open2 inst h v a =
    Aeneas.Std.bind (stream_aes_ctr.parse_url inst h (aesV v aesPriv)) fun y =>
      if y.1 ≠ stream_h.STREAM_OK then .ok (y.1, y.2.1, y.2.2, a)
      else Aeneas.Std.bind (stream.stream_create_with_args inst y.2.1 { a with url := y.2.2.path }) (aesRest inst y.2.2 a.url) := by
  have he : ∀ x, x ≠ stream_h.STREAM_OK ↔ (x != stream_h.STREAM_OK) = true := fun x => by simp
  rw [stream_aes_ctr.open2]
  refine step_congr _ fun ⟨r, h1, v1⟩ => ?_
  show (if (r != stream_h.STREAM_OK) = true then _ else _) = _
  by_cases hr : (r != stream_h.STREAM_OK) = true
  · rw [ite_eq_left hr, ite_eq_left ((he r).mpr hr)]
  rw [ite_eq_right hr, ite_eq_right (fun h => hr ((he r).mp h))]
  refine (congrArg (Aeneas.Std.bind · _) (CtrPort.clone_bytes _)).trans ((Aeneas.Std.bind_ok _ _).trans ?_)
  refine step_congr _ fun ⟨⟨r2, o⟩, h2, a2⟩ => ?_
  cases o with
  | none => rfl
  | some iv =>
    dsimp only [aesRest]
    show (if iv.is_directory = true then _ else _) = _
    by_cases hd : iv.is_directory = true
    · rw [ite_eq_left hd, ite_eq_left hd]
      unfold innerFail
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    · rw [ite_eq_right hd, ite_eq_right hd]
      show Aeneas.Std.bind (if iv.seekable = true then _ else _) _ = _
      unfold aesOver
      by_cases hs : iv.seekable = true
      · rw [ite_eq_left hs, ite_eq_left hs, ite_eq_left hs]
        refine (Aeneas.Std.bind_ok _ _).trans ?_
        cases v1 with | mk => rename_i p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; cases p <;> rfl
      · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right hs]
        refine (Aeneas.Std.bind_ok _ _).trans ?_
        cases v1 with | mk => rename_i p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; cases p <;> rfl

end
end Equiv.StreamGen
