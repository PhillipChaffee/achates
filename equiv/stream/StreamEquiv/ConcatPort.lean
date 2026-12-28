import StreamEquiv.SlicePort
import StreamEquiv.TreeConcat

/-!
# The port's `open2` of `stream_concat.rs`, in one line for each step
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice Result)
open Aeneas.Std.alloc.vec (Vec)
open Equiv.LavfPort (step_congr)
open rmpv_stream

/-- `v` with the functions of `stream_concat.c`. -/
def concatV (v : stream_h.Stream) (sk : Bool) (o : Aeneas.Std.I32) : stream_h.Stream :=
  .mk v.info .ConcatFillBuffer v.write_buffer v.seek .ConcatGetSize v.control .ConcatClose v.pos v.eof v.mode
    o v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    sk v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- And open, with its `priv` `p`. -/
def concatDone (v : stream_h.Stream) (sk : Bool) (o : Aeneas.Std.I32) (p : stream_concat.Priv) : stream_h.Stream :=
  .mk v.info .ConcatFillBuffer v.write_buffer (if sk = true then .ConcatSeek else v.seek) .ConcatGetSize v.control .ConcatClose v.pos v.eof v.mode
    o (.Concat p) v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    sk v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- As `concatDone`, of a stream that has the functions already. -/
def openOn (v : stream_h.Stream) (p : stream_concat.Priv) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer (if v.seekable = true then .ConcatSeek else v.seek) v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin (.Concat p) v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

theorem openOn_concatV (v : stream_h.Stream) (sk : Bool) (o : Aeneas.Std.I32) (p : stream_concat.Priv) : openOn (concatV v sk o) p = concatDone v sk o p := rfl

/-- "No sub-streams.\n" -/
def noSubs : Slice Aeneas.Std.U8 := (Aeneas.Std.Array.make 16#usize [
  78#u8, 111#u8, 32#u8, 115#u8, 117#u8, 98#u8, 45#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 115#u8, 46#u8, 10#u8]).to_slice
/-- "Sub stream %d is a directory.\n" -/
def subDir : Slice Aeneas.Std.U8 := (Aeneas.Std.Array.make 30#usize [
  83#u8, 117#u8, 98#u8, 32#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 32#u8, 37#u8, 100#u8, 32#u8, 105#u8, 115#u8,
  32#u8, 97#u8, 32#u8, 100#u8, 105#u8, 114#u8, 101#u8, 99#u8, 116#u8, 111#u8, 114#u8, 121#u8, 46#u8, 10#u8]).to_slice
/-- "Sub stream %d has unknown size.\n" -/
def subSize : Slice Aeneas.Std.U8 := (Aeneas.Std.Array.make 32#usize [
  83#u8, 117#u8, 98#u8, 32#u8, 115#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 32#u8, 37#u8, 100#u8, 32#u8, 104#u8, 97#u8,
  115#u8, 32#u8, 117#u8, 110#u8, 107#u8, 110#u8, 111#u8, 119#u8, 110#u8, 32#u8, 115#u8, 105#u8, 122#u8, 101#u8, 46#u8, 10#u8]).to_slice

/-- The number of a stream, for a message. -/
def subArgs (n : Aeneas.Std.I32) : Slice rmpv_misc.cprintf.CArg := (Aeneas.Std.Array.make 1#usize [rmpv_misc.cprintf.CArg.Int n]).to_slice

section
variable {H : Type} (inst : host.Host H)

/-- The port's state at the start of a round. -/
structure Rounds (H : Type) where
  h : H
  sk : Bool
  o : Aeneas.Std.I32
  l : Slice stream_h.Stream
  sz : Aeneas.Std.I64
  n : Aeneas.Std.I32

/-- What the rounds return. -/
abbrev Scanned (H : Type) := H × stream_h.Stream × Slice stream_h.Stream × Aeneas.Std.I64 × Bool

def scanFrom (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) : Result (Scanned H) :=
  stream_concat.open2_scan_loop inst s.h (concatV v s.sk s.o) s.l s.sz true num s.n

/-- A round once the size `y` of its stream, the `j`th, is known. -/
def scanNext (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) (j : Aeneas.Std.Usize) (sub : stream_h.Stream) (h2 : H) (sk : Bool)
    (sz : Aeneas.Std.I64) :
    Result (Scanned H) :=
  Aeneas.Std.bind (stream_concat.combine_origin s.o sub.stream_origin) fun o =>
    Aeneas.Std.bind (s.n + 1#i32) fun n1 => scanFrom inst v num ⟨h2, sk && sub.seekable, o, s.l.set j sub, sz, n1⟩

/-- What a known size adds to the total. -/
def addSize (sz x : Aeneas.Std.I64) : Result Aeneas.Std.I64 := if x ≥ 0#i64 then (if sz ≥ 0#i64 then sz + x else .ok sz) else .ok sz

def scanSized (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) (j : Aeneas.Std.Usize) (last : Aeneas.Std.I32) (y : Aeneas.Std.I64 × H × stream_h.Stream) :
    Result (Scanned H) :=
  if (s.n != last) = true ∧ y.1 < 0#i64 then
    Aeneas.Std.bind (inst.mp_msg y.2.1 v.log msg.MSGL_WARN subSize (subArgs s.n)) fun h2 => scanNext inst v num s j y.2.2 h2 false (-1)#i64
  else Aeneas.Std.bind (addSize s.sz y.1) fun sz => scanNext inst v num s j y.2.2 y.2.1 s.sk sz

theorem scan_end (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) (hn : ¬ s.n < num) :
    scanFrom inst v num s = .ok (s.h, concatV v s.sk s.o, s.l, s.sz, true) := by
  unfold scanFrom
  rw [stream_concat.open2_scan_loop, ite_eq_left rfl, ite_eq_right hn]

theorem index_mut_at {l : Slice stream_h.Stream} {i : Aeneas.Std.Usize} (hi : i.val < l.val.length) :
    Aeneas.Std.Slice.index_mut_usize l i = .ok (l.val[i.val], l.set i) := by
  unfold Aeneas.Std.Slice.index_mut_usize Aeneas.Std.Slice.index_usize
  simp only [Aeneas.Std.Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  exact Aeneas.Std.bind_ok _ _

/-- Binds of known values, run. -/
local macro "run_known" : tactic => `(tactic| repeat first
  | dsimp only
  | simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, Bool.false_eq_true, ite_false, ite_true, Bool.and_false, Bool.and_true])

/-- `v` with another origin. -/
def withOrigin (v : stream_h.Stream) (o : Aeneas.Std.I32) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    o v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type v.streaming
    v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
    v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- What `open2_sub` and the round do once the size is added. -/
theorem scan_rest (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) (j : Aeneas.Std.Usize) (sub : stream_h.Stream) (h2 : H) (sk : Bool) (sz : Aeneas.Std.I64) :
    Aeneas.Std.bind (Aeneas.Std.bind (if sub.seekable = true then .ok (concatV v sk s.o) else .ok (concatV v false s.o)) fun st2 =>
        Aeneas.Std.bind (stream_concat.combine_origin st2.stream_origin sub.stream_origin) fun i => .ok (sz, h2, withOrigin st2 i, sub))
      (fun z => Aeneas.Std.bind (s.n + 1#i32) fun n1 =>
        stream_concat.open2_scan_loop inst z.2.1 z.2.2.1 (s.l.set j z.2.2.2) z.1 true num n1) = scanNext inst v num s j sub h2 sk sz := by
  unfold scanNext
  cases hs : sub.seekable
  · simp only [Bool.false_eq_true, ite_false, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, Bool.and_false]; rfl
  · simp only [ite_true, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, Bool.and_true]; rfl

/-- What `open2_sub` does with a size that ends no seeking. -/
local macro "sub_sized" x:ident s:ident : tactic => `(tactic| (
  unfold addSize
  by_cases h3 : $x ≥ 0#i64
  · by_cases h4 : ($s).sz ≥ 0#i64
    · simp only [ite_eq_left h3, ite_eq_left h4, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      refine step_congr _ fun sz => ?_
      exact (Aeneas.Std.bind_ok _ _).trans (scan_rest inst _ _ _ _ _ _ _ _)
    · simp only [ite_eq_left h3, ite_eq_right h4, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      exact (Aeneas.Std.bind_ok _ _).trans (scan_rest inst _ _ _ _ _ _ _ _)
  · simp only [ite_eq_right h3, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
    exact (Aeneas.Std.bind_ok _ _).trans (scan_rest inst _ _ _ _ _ _ _ _)))

theorem scan_round (v : stream_h.Stream) (num : Aeneas.Std.I32) (s : Rounds H) (hn : s.n < num) {j : Aeneas.Std.Usize} {la : Aeneas.Std.I32}
    (hj : Aeneas.Std.IScalar.hcast .Usize s.n = j) (hl : j.val < s.l.val.length) (hla : (num - 1#i32 : Result Aeneas.Std.I32) = .ok la) :
    scanFrom inst v num s =
      if (s.l.val[j.val]).is_directory = true then
        Aeneas.Std.bind (inst.mp_msg s.h v.log msg.MSGL_FATAL subDir (subArgs s.n)) fun h1 =>
          .ok (h1, concatV v s.sk s.o, s.l.set j s.l.val[j.val], s.sz, false)
      else Aeneas.Std.bind (stream.stream_get_size inst s.h s.l.val[j.val]) (scanSized inst v num s j la) := by
  unfold scanFrom
  rw [stream_concat.open2_scan_loop, ite_eq_left rfl, ite_eq_left hn]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, hj, index_mut_at hl]
  show (if (s.l.val[j.val]).is_directory = true then _ else _) = _
  by_cases hd : (s.l.val[j.val]).is_directory = true
  · rw [ite_eq_left hd, ite_eq_left hd]
    refine step_congr _ fun h1 => ?_
    rw [stream_concat.open2_scan_loop, ite_eq_right (by decide)]
  · rw [ite_eq_right hd, ite_eq_right hd, hla]
    simp only [Aeneas.Std.bind_ok]
    unfold stream_concat.open2_sub
    simp only [Aeneas.Std.bind_assoc]
    refine step_congr _ fun ⟨x, h1, sub⟩ => ?_
    unfold scanSized
    dsimp only
    show Aeneas.Std.bind (Aeneas.Std.bind (if (s.n != la) = true then _ else _) _) _ = _
    by_cases h0 : (s.n != la) = true
    · by_cases hx : x < 0#i64
      · rw [ite_eq_left h0, ite_eq_left hx, ite_eq_left (c := (s.n != la) = true ∧ x < 0#i64) ⟨h0, hx⟩]
        run_known
        refine step_congr _ fun h2 => ?_
        exact scan_rest inst v num s j sub h2 false (-1)#i64
      · rw [ite_eq_left h0, ite_eq_right hx, ite_eq_right (c := (s.n != la) = true ∧ x < 0#i64) fun h => hx h.2]
        sub_sized x s
    · rw [ite_eq_right h0, ite_eq_right (c := (s.n != la) = true ∧ x < 0#i64) fun h => h0 h.1]
      sub_sized x s

/-- The stream with no streams to open: the message, and an error. -/
def noStreams (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) : Result (Opened2 H) :=
  Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_FATAL noSubs (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice) fun h1 =>
    .ok (stream_h.STREAM_ERROR, h1, concatV v true v.stream_origin, a)

/-- What is done once every stream has been looked at. -/
def scanRest (a : stream_h.StreamOpenArgs) (z : Scanned H) : Result (Opened2 H) :=
  if z.2.2.2.2 = true then
    .ok (stream_h.STREAM_OK, z.1, openOn z.2.1 (.mk { slice := z.2.2.1 } z.2.2.2.1 0#i32), { a with special_arg := .Null })
  else .ok (stream_h.STREAM_ERROR, z.1, z.2.1, { a with special_arg := .Concat { slice := z.2.2.1 } })

theorem concat_port_null (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) (ha : a.special_arg = .Null) :
    stream_concat.open2 inst h v a = noStreams inst h v a := by
  rw [stream_concat.open2]
  unfold noStreams stream_concat.no_sub_streams
  cases a
  cases ha
  simp only [Aeneas.Std.core.mem.replace, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
  rfl

theorem concat_port_empty (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) {l : Vec stream_h.Stream} (ha : a.special_arg = .Concat l) (hl : l.val = []) :
    stream_concat.open2 inst h v a = noStreams inst h v a := by
  rw [stream_concat.open2]
  unfold noStreams stream_concat.no_sub_streams
  cases a
  cases ha
  have h0 : l.length = 0 := congrArg List.length hl
  show Aeneas.Std.bind (Vec.is_empty l) _ = _
  simp only [Vec.is_empty, h0, decide_true]
  run_known
  rfl

theorem concat_port_list (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) {l : Vec stream_h.Stream} (ha : a.special_arg = .Concat l) (hl : l.val ≠ []) :
    stream_concat.open2 inst h v a =
      Aeneas.Std.bind (scanFrom inst v (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.Slice.len l.slice)) ⟨h, true, 0#i32, l.slice, 0#i64, 0#i32⟩) (scanRest a) := by
  rw [stream_concat.open2]
  cases a
  cases ha
  have h0 : ¬ l.length = 0 := fun h => hl (List.eq_nil_of_length_eq_zero h)
  show Aeneas.Std.bind (Vec.is_empty l) _ = _
  simp only [Vec.is_empty, h0, decide_false, Aeneas.Std.alloc.vec.Vec.deref_mut, stream_concat.open2_scan]
  run_known
  refine step_congr _ fun ⟨h1, v1, l1, sz, k⟩ => ?_
  refine (Aeneas.Std.bind_ok ((k, sz), h1, v1, l1) _).trans ?_
  unfold scanRest
  cases k
  · rfl
  · show (if v1.seekable = true then _ else _) = _
    unfold openOn
    cases hs : v1.seekable <;> rfl

end
end Equiv.StreamGen
