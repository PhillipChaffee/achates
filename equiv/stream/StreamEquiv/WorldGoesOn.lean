import Equiv.HostSeenWorld
import StreamEquiv.Proved.stream_file_fill_buffer
import StreamEquiv.Proved.stream_file_fill_buffer_seen
import StreamEquiv.Proved.stream_read_partial
import StreamEquiv.Proved.stream_read_partial_seen

/-!
# What the theorems for a world that goes on say

* They say all that the theorems for one answer to one call say: with the
  relation that always holds (`Host.Seen.Still`) each is that theorem
  (`stream_file_fill_buffer_of_seen`, `stream_read_partial_of_seen`).
* What they ask of the world can hold where the same call is answered in
  another way each time: `fill_buffer_of_a_file` is the theorem of
  `stream_file.c`'s `fill_buffer` over the file of `Equiv/HostSeenWorld.lean`,
  for any bytes and any size of its pieces. After the call both sides are at
  the same place in the file.
-/

namespace Equiv.StreamGen
open Achates Equiv Aeneas.Std
open Equiv.Host.Seen.Example (sees readC readR file_read file_msg file_wait file_cancel_fd file_stat file_poll)

set_option linter.concreteInstances false

theorem stream_file_fill_buffer_of_seen : type_of% @stream_file_fill_buffer := by
  intro H inst h m wd K d h1 s q v N h2 h3 buf len sb h4 h5 h6 h7 _ c1 _ c2 _ c3 _ c4 _ c5 _ c6
  exact (stream_file_fill_buffer_seen H inst h Host.Seen.Still m trivial wd K d h1 s q v N h2 h3 buf len sb h4 h5 h6 h7
    ((Host.Seen.fstat_still _ _).mpr c1) ((Host.Seen.cancelGetFd_still _ _ _).mpr c2)
    ((Host.Seen.cancelWait_still _ _ _).mpr c3) ((Host.Seen.mpMsg_still _ _).mpr c4)
    ((Host.Seen.poll_still _ _).mpr c5) ((Host.Seen.read_still _ _).mpr c6)).imp fun _ _ _ hr => hr.1

theorem AllFill.still {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {H : Type}
    {inst : rmpv_stream.host.Host H} {c : FillFns} (h : AllFill init wd K d inst c) :
    AllFillSeen Host.Seen.Still init wd K d inst c := by
  have on : ∀ {f x g}, Fills init wd K d f x g → FillsSeen (H := H) Host.Seen.Still init wd K d f x g :=
    fun hf m h s q v N buf t len _ h1 h2 h3 h4 h5 h6 h7 =>
      (hf m h s q v N buf t len h1 h2 h3 h4 h5 h6 h7).imp fun _ _ _ hr => ⟨hr, trivial⟩
  cases h
  constructor <;> first | exact on ‹_› | assumption

theorem stream_read_partial_of_seen : type_of% @stream_read_partial := by
  intro H inst h m wd K d h1 s v N h2 buf len sb h4 h5 h6 _ _ _ _ c1 _ c2 c hf
  exact (stream_read_partial_seen H inst h Host.Seen.Still m trivial wd K d h1 s v N h2 buf len sb h4 h5 h6
    ((Host.Seen.cancelTest_still _ _ _).mpr c1) ((Host.Seen.mpMsg_still _ _).mpr c2) c hf.still).imp
    fun _ _ _ hr => ⟨hr.1.1, hr.2⟩

/-- `fill_buffer` of `stream_file.c` over a file of any bytes that gives at
most `piece` of them at a call. `rest` is the outside that the function does
not ask, and `stop` the place from which a wait ends with the cancel. -/
theorem fill_buffer_of_a_file (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (h_statics : KeptIn Stream.Statics.init K m)
    (s q : Ptr) (v : rmpv_stream.stream_h.Stream) (N : List Nat) (h_s : Bare wd K d m s q v N)
    (h_fn : v.fill_buffer = .FileFillBuffer) (buf : Ptr) (len : Achates.I32)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (h_buf : Host.Writable m buf (SInt.toInt len).toNat 1)
    (h_off : Outside K N buf) (h_room : SInt.toInt len ≤ t.length) (h_pos : 0 < SInt.toInt len) :
    let _ : Stream.Ext.read := ⟨readC data piece⟩
    let _ : Stream.Ext.fstat := ⟨fun _ _ => pure (SInt.ofInt 32 (-1))⟩
    let _ : Stream.Ext.poll := ⟨fun _ _ _ => pure 0⟩
    let _ : Stream.Ext.mp_msg := ⟨fun _ _ _ _ => pure ()⟩
    let _ : Stream.Ext.mp_cancel_get_fd := ⟨fun _ => pure (SInt.ofInt 32 (-1))⟩
    let _ : Stream.Ext.mp_cancel_wait := ⟨fun _ _ => do let m ← get; pure (decide (stop ≤ m.world))⟩
    Equal (fun r m' y => (ReadOf wd K d m s q N buf len t.val r m' y.1 y.2.2.1 y.2.2.2.val ∧
        y.2.2.1 = withPriv v y.2.2.1.priv_) ∧ m'.world = y.2.1)
      (fun fuel => Stream.Stream.Stream_file_c.fill_buffer fuel s buf len) m
      (rmpv_stream.stream_file.fill_buffer { rest with
        read := readR data piece
        fstat := fun h _ => .ok ((false, 0#u32, 0#i64), h)
        poll_in := fun h _ _ => .ok (false, h)
        mp_msg := fun h _ _ _ _ => .ok h
        mp_cancel_get_fd := fun h _ => .ok (i32 (SInt.ofInt 32 (-1)), h)
        mp_cancel_wait := fun h _ _ => .ok (decide (stop ≤ h), h) } m.world v t (i32 len)) := by
  intro _ _ _ _ _ _
  exact stream_file_fill_buffer_seen Nat _ m.world sees m rfl wd K d h_statics s q v N h_s h_fn buf len t h_buf
    h_off h_room h_pos file_stat (file_cancel_fd _) (file_wait _ stop) file_msg file_poll (file_read data piece)

end Equiv.StreamGen
