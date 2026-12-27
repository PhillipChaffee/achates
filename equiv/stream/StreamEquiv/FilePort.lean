import StreamEquiv.CbPort
import Equiv.SimNames

/-!
# The port's `open_f` of a file, in one line for each step

`stream_file.c`'s `open_f` as the port has it: a path, a descriptor, and what
the system says of it, with what follows each call of the world named.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

theorem error_ne : (stream_h.STREAM_ERROR != stream_h.STREAM_OK) = true := by
  unfold stream_h.STREAM_ERROR stream_h.STREAM_OK; decide

theorem ok_same : (stream_h.STREAM_OK != stream_h.STREAM_OK) = false := by
  simp

/-- Follows two forms of the port, call by call. -/
macro "port_ends" : tactic => `(tactic|
  repeat first
    | rfl
    | exact returned rfl
    | (refine step_congr _ fun _ => ?_)
    | (simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok, error_ne, ok_same, if_true, if_false,
        Bool.false_eq_true]))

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

/-- `"://"` -/
abbrev sepText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [58#u8, 47#u8, 47#u8])

/-- `""` -/
abbrev emptyText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 0#usize [])

/-- `"-"` -/
abbrev lineText : Slice Aeneas.Std.U8 :=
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
def fileTexts (v : stream_h.Stream) (s : Bool) : Aeneas.Std.Result (FText × FText) :=
  if s then .ok (v.path, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) else
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v.url)) fun u =>
  Aeneas.Std.bind (stream_file.mp_file_url_to_filename u) fun o => .ok (o.getD v.path, v.url)

section
variable {H : Type} (inst : host.Host H)

/-- What the parse of the number `fd` in the URL, `n` bytes of `s`, says:
whether it is none. -/
def fdBad (s : Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) (fd : Aeneas.Std.I32) : Aeneas.Std.Result Bool :=
  if n = 0#usize then .ok true else
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.cstr_at s n) fun x => .ok (decide (x ≠ 0#u8 ∨ fd < 0#i32))

/-- What follows the parse of the number `x`: `bad` where it is none. -/
def fdNamed (h : H) (v : stream_h.Stream) (w : FText) (c : Bool) (x : Aeneas.Std.I32) (bad : Bool) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  if bad = true then
    Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_ERR fdNoNumber
      (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
        [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]))) fun h1 =>
      .ok (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := x })
  else
    Aeneas.Std.bind (inst.fcntl_getfd h x) fun z =>
    if z.1 = (-1)#i32 then
      Aeneas.Std.bind (inst.mp_msg z.2 v.log msg.MSGL_ERR fdInvalid
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
          [rmpv_stream.rmpv_misc.cprintf.CArg.Int x]))) fun h1 =>
        .ok (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := x })
    else .ok (stream_h.STREAM_OK, z.2, fileA v w false, { filePriv with fd := x, close := c })

/-- The descriptor an `fd://` or, with `c`, an `fdclose://` URL names, whose
number starts at `n`. -/
def fileFd (h : H) (v : stream_h.Stream) (w : FText) (c : Bool) (n : Aeneas.Std.Usize) :
    Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv) :=
  Aeneas.Std.bind (Aeneas.Std.alloc.vec.Vec.index
    (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) v.url { start := n }) fun s =>
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strtoll s 0#i32) fun r =>
  Aeneas.Std.bind (fdBad s r.consumed (Aeneas.Std.IScalar.cast .I32 r.value)) (fdNamed inst h v w c (Aeneas.Std.IScalar.cast .I32 r.value))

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
  else Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strcmp (Aeneas.Std.alloc.vec.Vec.deref y.1) lineText) fun d =>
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

theorem fileKind_none (v : stream_h.Stream) : fileKind v false false = v := by
  cases v; rfl

theorem stat_port (h : H) (v : stream_h.Stream) (p : stream_file.Priv) (a : stream_h.StreamOpenArgs) :
    (Aeneas.Std.bind (stream_file.open_stat inst h v p) fun y => fileSeeks inst y.2.2.1 y.2.2.2 a y.1 y.2.1) =
      fileStat inst v p a h := by
  have h1 : stream_file.S_IFMT = 61440#u32 := by unfold stream_file.S_IFMT; rfl
  have h2 : stream_file.S_IFREG = 32768#u32 := by unfold stream_file.S_IFREG; rfl
  have h3 : stream_file.S_IFDIR = 16384#u32 := by unfold stream_file.S_IFDIR; rfl
  have h4 : stream_file.S_IFSOCK = 49152#u32 := by unfold stream_file.S_IFSOCK; rfl
  have h5 : stream_file.S_IFIFO = 4096#u32 := by unfold stream_file.S_IFIFO; rfl
  have h6 : stream_file.O_NONBLOCK = 2048#i32 := by unfold stream_file.O_NONBLOCK; rfl
  unfold stream_file.open_stat fileStat
  rw [Aeneas.Std.bind_assoc]
  refine step_congr _ fun ⟨⟨ok, mode, size⟩, h1'⟩ => ?_
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Aeneas.Std.uncurry, fileKind_none]
  cases ok
  · rw [if_neg (by decide), if_neg (by decide)]
    exact returned rfl
  · rw [if_pos rfl, if_pos rfl]
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
    by_cases hd : mode &&& 61440#u32 = 16384#u32
    · rw [if_pos hd, if_pos hd]; exact returned rfl
    · rw [if_neg hd, if_neg hd]
      by_cases hr : mode &&& 61440#u32 = 32768#u32
      · rw [if_pos hr, if_pos hr]
        simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
        refine step_congr _ fun ⟨z, h2'⟩ => ?_
        simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc]
        exact step_congr _ fun h3' => returned rfl
      · rw [if_neg hr, if_neg hr]
        by_cases hs : mode &&& 61440#u32 = 49152#u32
        · rw [if_pos hs]
          simp only [Aeneas.Std.bind_ok, hs, true_or, decide_true]
        · rw [if_neg hs]
          simp only [Aeneas.Std.bind_ok, hs, false_or]

theorem path_port (h : H) (v : stream_h.Stream) (w : FText) (o : Bool) :
    (Aeneas.Std.bind (stream_file.open_path_into inst h (fileA v w true) filePriv o) fun y =>
      .ok (y.1, y.2.1, fileA v w true, y.2.2)) = filePath inst h v w o := by
  have h1 : stream_file.O_RDWR = 2#i32 := by unfold stream_file.O_RDWR; rfl
  have h2 : stream_file.O_CREAT = 64#i32 := by unfold stream_file.O_CREAT; rfl
  have h3 : stream_file.O_TRUNC = 512#i32 := by unfold stream_file.O_TRUNC; rfl
  have h4 : stream_file.O_CLOEXEC = 524288#i32 := by unfold stream_file.O_CLOEXEC; rfl
  have h5 : stream_file.O_RDONLY = 0#i32 := by unfold stream_file.O_RDONLY; rfl
  have h6 : stream_file.O_NONBLOCK = 2048#i32 := by unfold stream_file.O_NONBLOCK; rfl
  unfold stream_file.open_path_into stream_file.open_path filePath
  rw [h1, h2, h3, h4, h5, h6]
  have hf : (524288#i32 ||| (2#i32 ||| 64#i32 ||| 512#i32)) = 524866#i32 := by decide
  have hg : (524288#i32 ||| 0#i32 ||| 2048#i32) = 526336#i32 := by decide
  cases o <;>
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, if_true, if_false, Bool.false_eq_true, hf, hg,
      fileFlags]
    refine step_congr _ fun u => step_congr _ fun b => ?_
    cases b <;>
    · simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, if_true, if_false, Bool.false_eq_true]
      refine step_congr _ fun ⟨⟨fd, e⟩, h1'⟩ => ?_
      simp only [Aeneas.Std.uncurry]
      by_cases hn : fd < 0#i32
      · rw [if_pos hn, if_pos hn]
        port_ends
      · rw [if_neg hn, if_neg hn]
        port_ends

theorem fd_port (h : H) (v : stream_h.Stream) (w : FText) (l c : Bool) :
    stream_file.open_fd_into inst h (fileA v w l) filePriv c =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.clib.strncmp (Aeneas.Std.alloc.vec.Vec.deref v.url) fdText 5#usize) fun k =>
        fileFd inst h v w c (if k = 0#i32 then 5#usize else 10#usize) := by
  unfold stream_file.open_fd_into stream_file.open_fd_url
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
  refine step_congr _ fun k => ?_
  have hk : (if k = 0#i32 then (.ok 5#usize : Aeneas.Std.Result Aeneas.Std.Usize) else .ok 10#usize) =
      .ok (if k = 0#i32 then 5#usize else 10#usize) := by split <;> rfl
  rw [hk, Aeneas.Std.bind_ok]
  unfold fileFd
  refine step_congr _ fun s => step_congr _ fun r => ?_
  unfold fdBad
  by_cases h0 : r.consumed = 0#usize
  · rw [if_pos h0, if_pos h0]
    port_ends
  · rw [if_neg h0, if_neg h0]
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
    refine step_congr _ fun x => ?_
    by_cases hx : x = 0#u8
    · subst hx
      by_cases hn : Aeneas.Std.IScalar.cast .I32 r.value < 0#i32
      · simp only [hn, bne_self_eq_false, Bool.false_eq_true, if_false, if_true, or_true, decide_true,
          Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
        port_ends
      · simp only [hn, bne_self_eq_false, Bool.false_eq_true, if_false, ne_eq, not_true, or_false, decide_false,
          Aeneas.Std.bind_assoc]
        refine step_congr _ fun ⟨z, h1⟩ => ?_
        simp only [Aeneas.Std.uncurry]
        by_cases hz : z = (-1)#i32
        · rw [if_pos hz, if_pos hz]
          port_ends
        · rw [if_neg hz, if_neg hz]
          cases c <;> port_ends
    · have hb : (x != 0#u8) = true := by simpa using hx
      simp only [hb, if_true, ne_eq, hx, not_false_eq_true, true_or, decide_true,
        Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
      port_ends

theorem std_port (h : H) (v : stream_h.Stream) (w : FText) (l o : Bool) :
    (Aeneas.Std.bind (stream_file.open_stdio inst h (fileA v w l) filePriv o) fun y =>
      .ok (stream_h.STREAM_OK, y.1, y.2.1, y.2.2)) = fileStd inst h v w o := by
  unfold stream_file.open_stdio fileStd
  cases o <;>
  · simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, if_true, if_false, Bool.false_eq_true]
    rfl

theorem write_flag : stream_h.STREAM_WRITE = .ok 1#i32 := by
  unfold stream_h.STREAM_WRITE; rfl

theorem local_flag : stream_h.STREAM_LOCAL_FS_ONLY = .ok 32#i32 := by
  unfold stream_h.STREAM_LOCAL_FS_ONLY; rfl

theorem to_path (v : stream_h.Stream) (l : Bool) :
    stream_file.url_to_path (fileA v v.path l) =
      Aeneas.Std.bind (fileTexts v false) fun y => .ok (y.2, fileA v y.1 l) := by
  unfold stream_file.url_to_path fileTexts
  rw [if_neg (by decide)]
  simp only [Aeneas.Std.bind_assoc]
  refine step_congr _ fun u => step_congr _ fun o => ?_
  cases o <;>
  · simp only [Aeneas.Std.bind_ok, clone_name]
    port_ends

theorem desc_port (h : H) (v : stream_h.Stream) (s : Bool) :
    stream_file.open_descriptor inst h (fileA v v.path true) filePriv s =
      Aeneas.Std.bind (fileTexts v s) (fileDesc inst h v s) := by
  unfold stream_file.open_descriptor
  rw [write_flag, Aeneas.Std.bind_ok]
  have hm : ∀ w, (fileA v w true).mode = v.mode := fun _ => rfl
  cases s with
  | true =>
    rw [if_pos rfl, show fileTexts v true = .ok (v.path, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) from rfl]
    simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.uncurry, fileDesc]
    refine step_congr _ fun i => step_congr _ fun j => ?_
    by_cases hj : j = 0#i32
    · rw [if_pos hj, if_pos (.inl hj), fd_port]
    · rw [if_neg hj]
      by_cases hi : i = 0#i32
      · rw [if_pos hi, if_pos (.inr hi), fd_port]
      · have hor : ¬(j = 0#i32 ∨ i = 0#i32) := by simp [hi, hj]
        rw [if_neg hi, if_neg hor]
        simp only [if_true]
        rw [← path_port]
        port_ends
  | false =>
    rw [if_neg (by decide), to_path]
    simp only [Aeneas.Std.bind_assoc, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.uncurry]
    refine step_congr _ fun ⟨w, t⟩ => ?_
    unfold fileDesc
    refine step_congr _ fun i => step_congr _ fun j => ?_
    by_cases hj : j = 0#i32
    · rw [if_pos hj, if_pos (.inl hj), fd_port]
    · rw [if_neg hj]
      by_cases hi : i = 0#i32
      · rw [if_pos hi, if_pos (.inr hi), fd_port]
      · have hor : ¬(j = 0#i32 ∨ i = 0#i32) := by simp [hi, hj]
        rw [if_neg hi, if_neg hor]
        simp only [Bool.false_eq_true, if_false]
        refine step_congr _ fun d => ?_
        by_cases hd : d = 0#i32
        · rw [if_pos hd, if_pos hd, ← std_port (l := true)]
          port_ends
        · rw [if_neg hd, if_neg hd, ← path_port]
          port_ends

theorem open_file_port (h : H) (v : stream_h.Stream) (a : stream_h.StreamOpenArgs) :
    stream_file.open_f inst h v a =
      Aeneas.Std.bind (fileTexts v (a.flags &&& 32#i32 != 0#i32)) fun y =>
        Aeneas.Std.bind (fileDesc inst h v (a.flags &&& 32#i32 != 0#i32) y) (fileNext inst a) := by
  unfold stream_file.open_f
  rw [show rmpv_stream.cancel.cancel_null = .ok { ptr := none } from rfl, local_flag]
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine (congrArg (fun x => Aeneas.Std.bind x _) (desc_port inst h v _)).trans ?_
  rw [Aeneas.Std.bind_assoc]
  refine step_congr _ fun y => step_congr _ fun ⟨r, h1, v1, p⟩ => ?_
  unfold fileNext
  simp only [Aeneas.Std.uncurry]
  by_cases hr : r = stream_h.STREAM_OK
  · rw [if_neg (by simp [hr]), if_neg (by simp [hr]), ← stat_port]
    refine step_congr _ fun ⟨k, h2, v2, p1⟩ => ?_
    unfold fileSeeks
    refine step_congr _ fun ⟨n, h3⟩ => step_congr _ fun ⟨q, h4⟩ => ?_
    have hj : ∀ (b s : Bool), (if b = true then (.ok true : Aeneas.Std.Result Bool) else .ok s) =
        .ok (if b = true then true else s) := fun b _ => by cases b <;> rfl
    have hc : ∀ c : rmpv_stream.cancel.Cancel, rmpv_stream.cancel.cancel_is_null c = .ok c.ptr.isNone := fun _ => rfl
    simp only [Aeneas.Std.uncurry]
    by_cases hn : n = (-1)#i64 <;> cases k <;>
    · simp only [hn, bne_self_eq_false, bne_iff_ne, ne_eq, not_true, not_false_eq_true, decide_true, decide_false,
        Bool.false_eq_true, if_true, if_false, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, fileNet, fileMade, hj, hc]
      first
        | refine step_congr (inst.mp_cancel_new _) fun ⟨c1, h6⟩ => ?_
        | (refine step_congr _ fun ⟨b, h5⟩ => ?_
           simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_ok]
           refine step_congr _ fun ⟨c1, h6⟩ => ?_)
      simp only [Aeneas.Std.uncurry]
      change Aeneas.Std.bind (if v2.cancel.ptr.isNone = true then .ok h6
        else inst.mp_cancel_set_parent h6 c1 v2.cancel) _ = _
      cases v2.cancel.ptr <;>
      · simp only [Option.isNone_none, Option.isNone_some, Option.isSome_none, Option.isSome_some, if_true, if_false,
          Bool.false_eq_true, Aeneas.Std.bind_ok]
        try refine step_congr _ fun h7 => ?_
        rw [size_port inst _ _ _ rfl, Aeneas.Std.bind_assoc]
        exact step_congr _ fun z => returned rfl
  · rw [if_pos (by simpa using hr), if_pos hr]

theorem next_error (a : stream_h.StreamOpenArgs) (h : H) (v : stream_h.Stream) (p : stream_file.Priv) :
    fileNext inst a (stream_h.STREAM_ERROR, h, v, p) = .ok (stream_h.STREAM_ERROR, h, v, a) :=
  if_pos (by unfold stream_h.STREAM_ERROR stream_h.STREAM_OK; dsimp only; decide)

theorem next_ok (a : stream_h.StreamOpenArgs) (h : H) (v : stream_h.Stream) (p : stream_file.Priv) :
    fileNext inst a (stream_h.STREAM_OK, h, v, p) = fileStat inst v p a h :=
  if_neg fun hn => hn rfl

theorem fdNamed_bad {β : Type} (h : H) (v : stream_h.Stream) (w : FText) (c : Bool) (x : Aeneas.Std.I32)
    (k : Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv → Aeneas.Std.Result β) :
    Aeneas.Std.bind (fdNamed inst h v w c x true) k =
      Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_ERR fdNoNumber
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
          [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]))) fun h1 =>
      k (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := x }) := by
  unfold fdNamed
  rw [if_pos rfl, Aeneas.Std.bind_assoc]
  exact step_congr _ fun _ => Aeneas.Std.bind_ok _ _

theorem fdNamed_ok {β : Type} (h : H) (v : stream_h.Stream) (w : FText) (c : Bool) (x : Aeneas.Std.I32)
    (k : Aeneas.Std.I32 × H × stream_h.Stream × stream_file.Priv → Aeneas.Std.Result β) :
    Aeneas.Std.bind (fdNamed inst h v w c x false) k =
      Aeneas.Std.bind (inst.fcntl_getfd h x) fun z =>
      if z.1 = (-1)#i32 then
        Aeneas.Std.bind (inst.mp_msg z.2 v.log msg.MSGL_ERR fdInvalid
          (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
            [rmpv_stream.rmpv_misc.cprintf.CArg.Int x]))) fun h1 =>
        k (stream_h.STREAM_ERROR, h1, fileA v w false, { filePriv with fd := x })
      else k (stream_h.STREAM_OK, z.2, fileA v w false, { filePriv with fd := x, close := c }) := by
  unfold fdNamed
  rw [if_neg Bool.false_ne_true, Aeneas.Std.bind_assoc]
  refine step_congr _ fun z => ?_
  by_cases hz : z.1 = (-1)#i32
  · rw [if_pos hz, if_pos hz, Aeneas.Std.bind_assoc]
    exact step_congr _ fun _ => Aeneas.Std.bind_ok _ _
  · rw [if_neg hz, if_neg hz]
    exact Aeneas.Std.bind_ok _ _

end

end Equiv.StreamGen
