import StreamEquiv.CbPort

/-!
# The port's `open_f` of a file, in one line for each step

`stream_file.c`'s `open_f` as the port has it: a path, a descriptor, and what
the system says of it, with what follows each call of the world named.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

abbrev FText := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- The stream with the path `w`, its flag `is_local_fs` as `l`. -/
def fileA (v : stream_h.Stream) (w : FText) (l : Bool) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url w v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type
    v.streaming v.seekable v.fast_skip v.is_network l v.is_directory v.is_regular v.access_references
    v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes
    v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- `priv` as `open_f` makes it. -/
def filePriv : stream_file.Priv :=
  { fd := (-1)#i32, close := false, use_poll := false, regular_file := false, appending := false
    orig_size := 0#i64, cancel := { ptr := none } }

/-- What `fstat` says of the descriptor. -/
def fileKind (v : stream_h.Stream) (dir reg : Bool) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type
    v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs (if dir then true else v.is_directory)
    (if reg then true else v.is_regular) v.access_references v.allow_partial_read v.autoprobed v.log
    v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start
    v.buf_cur v.buf_end v.buffer_mask v.buffer

/-- The stream opened: `s` where the descriptor can seek, `n` where it is
no local file, with its `priv` `p`. -/
def fileV (v : stream_h.Stream) (s n : Bool) (p : stream_file.Priv) : stream_h.Stream :=
  .mk v.info .FileFillBuffer .FileWriteBuffer (if s then .FileSeek else v.seek) .FileGetSize v.control
    .FileClose v.pos v.eof v.mode v.stream_origin (.File p) v.url v.path v.effective_url v.mime_type
    v.server_filename v.demuxer v.lavf_type (if n then true else v.streaming)
    (if s then true else v.seekable) true v.is_network v.is_local_fs v.is_directory v.is_regular
    v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur
    v.buf_end v.buffer_mask v.buffer

/-! ## The descriptor -/

/-- `"fdclose://"` -/
abbrev fdcloseText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 10#usize [
    102#u8, 100#u8, 99#u8, 108#u8, 111#u8, 115#u8, 101#u8, 58#u8, 47#u8, 47#u8])

/-- `"fd://"` -/
abbrev fdText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 5#usize [
    102#u8, 100#u8, 58#u8, 47#u8, 47#u8])

/-- `"-"` -/
abbrev dashText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [
    45#u8])

/-- `"appending://"` -/
abbrev appendText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 12#usize [
    97#u8, 112#u8, 112#u8, 101#u8, 110#u8, 100#u8, 105#u8, 110#u8, 103#u8, 58#u8, 47#u8, 47#u8])

/-- `"Invalid FD number: %s\n"` -/
abbrev fdNoNumber : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 22#usize [
    73#u8, 110#u8, 118#u8, 97#u8, 108#u8, 105#u8, 100#u8, 32#u8, 70#u8, 68#u8, 32#u8, 110#u8, 117#u8,
    109#u8, 98#u8, 101#u8, 114#u8, 58#u8, 32#u8, 37#u8, 115#u8, 10#u8])

/-- `"Invalid FD: %d\n"` -/
abbrev fdInvalid : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 15#usize [
    73#u8, 110#u8, 118#u8, 97#u8, 108#u8, 105#u8, 100#u8, 32#u8, 70#u8, 68#u8, 58#u8, 32#u8, 37#u8,
    100#u8, 10#u8])

/-- `"Reading from stdin...\n"` -/
abbrev stdinText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 22#usize [
    82#u8, 101#u8, 97#u8, 100#u8, 105#u8, 110#u8, 103#u8, 32#u8, 102#u8, 114#u8, 111#u8, 109#u8, 32#u8,
    115#u8, 116#u8, 100#u8, 105#u8, 110#u8, 46#u8, 46#u8, 46#u8, 10#u8])

/-- `"Writing to stdout...\n"` -/
abbrev stdoutText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 21#usize [
    87#u8, 114#u8, 105#u8, 116#u8, 105#u8, 110#u8, 103#u8, 32#u8, 116#u8, 111#u8, 32#u8, 115#u8, 116#u8,
    100#u8, 111#u8, 117#u8, 116#u8, 46#u8, 46#u8, 46#u8, 10#u8])

/-- `"Cannot open file '%s': %s\n"` -/
abbrev noFile : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 26#usize [
    67#u8, 97#u8, 110#u8, 110#u8, 111#u8, 116#u8, 32#u8, 111#u8, 112#u8, 101#u8, 110#u8, 32#u8, 102#u8,
    105#u8, 108#u8, 101#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 58#u8, 32#u8, 37#u8, 115#u8, 10#u8])

/-- `open_f`'s arguments of a message without any. -/
abbrev noArgs : Slice rmpv_stream.rmpv_misc.cprintf.CArg :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.empty rmpv_stream.rmpv_misc.cprintf.CArg)

/-- The path and the text it is told the scheme by: `s` where the caller
wants the path as it is. -/
def fileText (v : stream_h.Stream) (s : Bool) : Aeneas.Std.Result (FText × FText) :=
  if s then .ok (v.path, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) else
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v.url)) fun u =>
  Aeneas.Std.bind (stream_file.mp_file_url_to_filename u) fun o => .ok (o.getD v.path, v.url)

section
variable {H : Type} (inst : host.Host H)

/-- What the parse of the number in the URL says: whether it is none. -/
def fdBad (s : Slice Aeneas.Std.U8) (r : rmpv_stream.rmpv_misc.clib.Strtoll) : Aeneas.Std.Result Bool :=
  if r.consumed = 0#usize then .ok true else
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.cstr_at s r.consumed) fun x =>
    .ok (decide (x ≠ 0#u8 ∨ Aeneas.Std.IScalar.cast .I32 r.value < 0#i32))

/-- The descriptor an `fd://` or, with `c`, an `fdclose://` URL names, whose
number starts at `n`. -/
def fileFd (h : H) (v : stream_h.Stream) (w : FText) (c : Bool) (n : Aeneas.Std.Usize) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  Aeneas.Std.bind (Aeneas.Std.alloc.vec.Vec.index
    (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) v.url { start := n }) fun s =>
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strtoll s 0#i32) fun r =>
  Aeneas.Std.bind (fdBad s r) fun bad =>
  if bad = true then
    Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_ERR fdNoNumber
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
        [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]))) fun h1 =>
      .ok (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := Aeneas.Std.IScalar.cast .I32 r.value })
  else
    Aeneas.Std.bind (inst.fcntl_getfd h (Aeneas.Std.IScalar.cast .I32 r.value)) fun z =>
    if z.1 = (-1)#i32 then
      Aeneas.Std.bind (inst.mp_msg z.2 v.log msg.MSGL_ERR fdInvalid
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
          [rmpv_stream.rmpv_misc.cprintf.CArg.Int (Aeneas.Std.IScalar.cast .I32 r.value)]))) fun h1 =>
        .ok (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := Aeneas.Std.IScalar.cast .I32 r.value })
    else .ok (stream_h.STREAM_OK, z.2, fileA v w false,
      { filePriv with fd := Aeneas.Std.IScalar.cast .I32 r.value, close := c })

/-- `stdin`, or `stdout` for a stream that writes. -/
def fileStd (h : H) (v : stream_h.Stream) (w : FText) (o : Bool) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_INFO (if o then stdoutText else stdinText) noArgs) fun h1 =>
    .ok (stream_h.STREAM_OK, h1, fileA v w false, { filePriv with fd := if o then 1#i32 else 0#i32 })

/-- The flags of `open`. -/
def fileFlags (o : Bool) : Aeneas.Std.I32 := if o then 524866#i32 else 526336#i32

/-- The file at the path. -/
def filePath (h : H) (v : stream_h.Stream) (w : FText) (o : Bool) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v.url)) fun u =>
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 u appendText) fun b =>
  Aeneas.Std.bind (inst.open h (Aeneas.Std.alloc.vec.Vec.deref w) (fileFlags o) 438#u32) fun z =>
  if z.1.1 < 0#i32 then
    Aeneas.Std.bind (inst.mp_strerror z.2 z.1.2) fun e =>
    Aeneas.Std.bind (inst.mp_msg e.2 v.log msg.MSGL_ERR noFile
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 2#usize
        [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref w)),
         rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref e.1))]))) fun h1 =>
      .ok (stream_h.STREAM_ERROR, h1, fileA v w true, { filePriv with fd := z.1.1, appending := b })
  else .ok (stream_h.STREAM_OK, z.2, fileA v w true, { filePriv with fd := z.1.1, appending := b, close := true })

/-- The descriptor, for the path `y.1` and the text `y.2`. -/
def fileDesc (h : H) (v : stream_h.Stream) (s : Bool) (y : FText × FText) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strncmp (Aeneas.Std.alloc.vec.Vec.deref y.2) fdcloseText 10#usize) fun i =>
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strncmp (Aeneas.Std.alloc.vec.Vec.deref y.2) fdText 5#usize) fun j =>
  if j = 0#i32 ∨ i = 0#i32 then
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strncmp (Aeneas.Std.alloc.vec.Vec.deref v.url) fdText 5#usize) fun k =>
      fileFd inst h v y.1 (decide (i = 0#i32)) (if k = 0#i32 then 5#usize else 10#usize)
  else if s then filePath inst h v y.1 (decide (v.mode = 1#i32))
  else Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strcmp (Aeneas.Std.alloc.vec.Vec.deref y.1) dashText) fun d =>
    if d = 0#i32 then fileStd inst h v y.1 (decide (v.mode = 1#i32))
    else filePath inst h v y.1 (decide (v.mode = 1#i32))

/-! ## What the system says of it -/


/-- `get_size`: the size `fstat` gives, of a regular file or of what can
seek. -/
def fileSize (h : H) (fd : Aeneas.Std.I32) (s : Bool) : Aeneas.Std.Result (Aeneas.Std.I64 × H) :=
  Aeneas.Std.bind (inst.fstat h fd) fun y =>
    .ok (if y.1.1 = true ∧ ((y.1.2.1 &&& 61440#u32) = 32768#u32 ∨ s = true) ∧ y.1.2.2 ≥ 0#i64
      then y.1.2.2 else (-1)#i64, y.2)

/-- `open_f` once `fstatfs` has answered. -/
def fileMade (v : stream_h.Stream) (p : stream_file.Priv) (a : stream_h.StreamOpenArgs) (s : Bool)
    (y : Bool × H) : Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  Aeneas.Std.bind (inst.mp_cancel_new y.2) fun k =>
  Aeneas.Std.bind (if v.cancel.ptr.isSome = true then inst.mp_cancel_set_parent k.2 k.1 v.cancel else .ok k.2) fun h =>
  Aeneas.Std.bind (fileSize inst h p.fd (if s then true else v.seekable)) fun z =>
    .ok (stream_h.STREAM_OK, z.2, fileV v s y.1 { p with cancel := k.1, orig_size := z.1 }, a)

/-- Whether the descriptor is no local file: `k` for a socket or a FIFO. -/
def fileNet (h : H) (fd : Aeneas.Std.I32) (k : Bool) : Aeneas.Std.Result (Bool × H) :=
  if k then .ok (true, h) else stream_file.check_stream_network inst h fd

/-- `open_f` once `fstat` has answered: `k` for a socket or a FIFO. -/
def fileSeeks (v : stream_h.Stream) (p : stream_file.Priv) (a : stream_h.StreamOpenArgs) (k : Bool) (h : H) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  Aeneas.Std.bind (inst.lseek_end h p.fd) fun y =>
  Aeneas.Std.bind (inst.lseek_set y.2 p.fd 0#i64) fun z =>
  Aeneas.Std.bind (fileNet inst z.2 p.fd k) (fileMade inst v p a (decide (y.1 ≠ (-1)#i64)))

/-- `open_f` once it has a descriptor. -/
def fileStat (v : stream_h.Stream) (p : stream_file.Priv) (a : stream_h.StreamOpenArgs) (h : H) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  Aeneas.Std.bind (inst.fstat h p.fd) fun y =>
  if y.1.1 = true then
    if (y.1.2.1 &&& 61440#u32) = 16384#u32 then fileSeeks inst (fileKind v true false) p a false y.2
    else if (y.1.2.1 &&& 61440#u32) = 32768#u32 then
      Aeneas.Std.bind (inst.fcntl_getfl y.2 p.fd) fun z =>
      Aeneas.Std.bind (inst.fcntl_setfl z.2 p.fd
        (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.IScalar.hcast .U32 z.1 &&& ~~~ (Aeneas.Std.IScalar.hcast .U32 2048#i32)))) fun h2 =>
      fileSeeks inst (fileKind v false true) { p with regular_file := true } a false h2
    else fileSeeks inst (fileKind v false false) { p with use_poll := true } a
      (decide ((y.1.2.1 &&& 61440#u32) = 49152#u32 ∨ (y.1.2.1 &&& 61440#u32) = 4096#u32)) y.2
  else fileSeeks inst (fileKind v false false) p a false y.2

/-- `open_f` once it has a descriptor, or has said that it has none. -/
def fileNext (a : stream_h.StreamOpenArgs) (y : Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_h.StreamOpenArgs) :=
  if y.1 ≠ stream_h.STREAM_OK then .ok (y.1, y.2.1, y.2.2.1, a) else fileStat inst y.2.2.1 y.2.2.2 a y.2.1

theorem size_port (h : H) (v : stream_h.Stream) (p : stream_file.Priv) (hp : v.priv_ = .File p) :
    stream_file.get_size inst h v =
      Aeneas.Std.bind (fileSize inst h p.fd v.seekable) fun z => .ok (z.1, z.2, v) := by
  unfold stream_file.get_size stream_file.priv_fd fileSize
  rw [hp]
  refine returned ?_
  rw [Aeneas.Std.bind_assoc]
  refine step_congr _ fun ⟨⟨ok, mode, size⟩, h1⟩ => ?_
  have h1 : stream_file.S_IFMT = 61440#u32 := by unfold stream_file.S_IFMT; rfl
  have h2 : stream_file.S_IFREG = 32768#u32 := by unfold stream_file.S_IFREG; rfl
  rw [h1, h2]
  dsimp only
  cases ok
  · simp
  · refine lifted ?_
    by_cases hr : mode &&& 61440#u32 = 32768#u32 <;> by_cases hs : v.seekable = true <;>
      by_cases hz : size ≥ 0#i64 <;> simp [hr, hs, hz]

end

end Equiv.StreamGen
