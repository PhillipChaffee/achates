import Stream
import StreamChecks.Expected
/-!
Hand-written checks on the emitted definitions for mpv's `stream/`: that
they run, that they agree with values obtained outside Lean, and that plain
Lean proofs go through on them. The build fails if any check does.

The main check drives a live `struct stream` with its callbacks. `scenario.c`
does the same steps with mpv's compiled C and prints what it sees;
`StreamChecks/Expected.lean` holds its output, and `scenario` below must
print the same text.
-/
open Achates

namespace StreamChecks

open Stream.Stream

/-- `check_origin` has no loop and no call, so its result ignores the fuel. -/
theorem check_origin_fuel (f g : Nat) (src new : I32) :
    Stream_c.check_origin f src new = Stream_c.check_origin g src new := rfl

/-- From `STREAM_ORIGIN_DIRECT` (`1 << 2`) anything may be opened. -/
example (new : I32) : (Stream_c.check_origin 0 4 new).eval = .ok new := rfl

example : (Stream_c.hex2dec 0 70).eval = .ok 15 := by rfl
example : (Stream_c.hex2dec 0 103).eval = .ok (SInt.ofInt 32 (-1)) := by rfl

/-! The functions `stream.c` reaches through `struct stream`'s callbacks and
through other files. An in-memory stream uses the three of `stream_bstr.c`;
the rest are not reached, and say so if they are. -/

def fuel : Nat := 10000

def notReached {α : Type} (what : String) : M α :=
  throw (.unsupported s!"{what} is not part of the scenario")

instance : Stream.Ext.Stream_Stream_bstr_c_bs_fill_buffer := ⟨Stream_bstr_c.bs_fill_buffer fuel⟩
instance : Stream.Ext.Stream_Stream_bstr_c_bs_seek := ⟨Stream_bstr_c.bs_seek fuel⟩
instance : Stream.Ext.Stream_Stream_bstr_c_bs_get_size := ⟨Stream_bstr_c.bs_get_size fuel⟩
instance : Stream.Ext.Stream_Stream_aes_ctr_c_fill_buffer := ⟨fun _ _ _ => notReached "aes_ctr"⟩
instance : Stream.Ext.Stream_Stream_aes_ctr_c_get_size := ⟨fun _ => notReached "aes_ctr"⟩
instance : Stream.Ext.Stream_Stream_aes_ctr_c_seek := ⟨fun _ _ => notReached "aes_ctr"⟩
instance : Stream.Ext.Stream_Stream_cb_c_fill_buffer := ⟨fun _ _ _ => notReached "cb"⟩
instance : Stream.Ext.Stream_Stream_cb_c_get_size := ⟨fun _ => notReached "cb"⟩
instance : Stream.Ext.Stream_Stream_cb_c_seek := ⟨fun _ _ => notReached "cb"⟩
instance : Stream.Ext.Stream_Stream_concat_c_fill_buffer := ⟨fun _ _ _ => notReached "concat"⟩
instance : Stream.Ext.Stream_Stream_concat_c_get_size := ⟨fun _ => notReached "concat"⟩
instance : Stream.Ext.Stream_Stream_concat_c_seek := ⟨fun _ _ => notReached "concat"⟩
instance : Stream.Ext.Stream_Stream_file_c_fill_buffer := ⟨fun _ _ _ => notReached "file"⟩
instance : Stream.Ext.Stream_Stream_file_c_write_buffer := ⟨fun _ _ _ => notReached "file"⟩
instance : Stream.Ext.Stream_Stream_file_c_get_size := ⟨fun _ => notReached "file"⟩
instance : Stream.Ext.Stream_Stream_file_c_seek := ⟨fun _ _ => notReached "file"⟩
instance : Stream.Ext.Stream_Stream_lavf_c_fill_buffer := ⟨fun _ _ _ => notReached "lavf"⟩
instance : Stream.Ext.Stream_Stream_lavf_c_write_buffer := ⟨fun _ _ _ => notReached "lavf"⟩
instance : Stream.Ext.Stream_Stream_lavf_c_get_size := ⟨fun _ => notReached "lavf"⟩
instance : Stream.Ext.Stream_Stream_lavf_c_seek := ⟨fun _ _ => notReached "lavf"⟩
instance : Stream.Ext.Stream_Stream_slice_c_fill_buffer := ⟨fun _ _ _ => notReached "slice"⟩
instance : Stream.Ext.Stream_Stream_slice_c_get_size := ⟨fun _ => notReached "slice"⟩
instance : Stream.Ext.Stream_Stream_slice_c_seek := ⟨fun _ _ => notReached "slice"⟩
/-- A call through a pointer that names no function of the selection: the
scenario's stream holds only `stream_bstr.c`'s three. -/
instance : Stream.Ext.«int(*)(struct_stream*,void*,int)» :=
  ⟨fun _ _ _ _ => notReached "a function outside the selection"⟩
instance : Stream.Ext.«int(*)(struct_stream*,long)» :=
  ⟨fun _ _ _ => notReached "a function outside the selection"⟩
instance : Stream.Ext.«long(*)(struct_stream*)» :=
  ⟨fun _ _ => notReached "a function outside the selection"⟩

/-- mpv's `mp_cancel_test`: false for a stream without a cancel object. -/
instance : Stream.Ext.mp_cancel_test :=
  ⟨fun c => if c == .null then pure false else notReached "a cancel object"⟩
/-- Logging changes nothing the scenario reads. -/
instance : Stream.Ext.mp_msg := ⟨fun _ _ _ _ => pure ()⟩
/-- mpv's `mp_round_next_power_of_2` (`misc/mp_assert.h`'s neighbour in
`common/common.c`): the least power of two that is at least `v`, and 1 for 0. -/
instance : Stream.Ext.mp_round_next_power_of_2 :=
  ⟨fun v => pure (UInt.ofNat 32 ((List.range 32).map (2 ^ ·) |>.find? (· ≥ v.toNat) |>.getD 0))⟩

/-- `sizeof(struct stream)` and the offsets the scenario reads at, as the
first line `scenario.c` prints gives them. -/
structure Layout where
  size : Nat := 224
  flags : Nat := 144
  eof : Nat := 64
  unbuffered : Nat := 176
  requested : Nat := 192
  cursors : Nat := 196
  mask : Nat := 208
  log : Nat := 152

def lay : Layout := {}

def text : String := "0123456789abcdefghijklmnopqrstuvwxyz"

def at' (s : Ptr) (off : Nat) : M Ptr := Ptr.add s 1 off

/-- The bytes at `p`, summed as `scenario.c` sums them. -/
def sum (p : Ptr) (n : Nat) : M Nat := do
  let mut h := 7
  for i in [0:n] do
    let b ← Mem.loadByte (← Ptr.add p 1 i)
    h := (h * 31 + b.toNat) % 1000000007
  pure h

def u32 (s : Ptr) (off : Nat) : M U32 := do Mem.load U32 (← at' s off)

def scenario : M (List String) := do
  Stream.Statics.init
  let mut out := [s!"layout {lay.size} {lay.flags} {lay.eof} {lay.unbuffered} {lay.requested} {lay.cursors} {lay.mask} {lay.log}"]
  let s ← Talloc.ta_zalloc_size .null (UInt.ofNat 64 lay.size)
  Mem.store (← at' s lay.requested) (16 : I32)
  let bytes ← Talloc.ta_alloc_size .null (UInt.ofNat 64 text.utf8ByteSize)
  Mem.storeRaw bytes (text.toUTF8.toList.map (·.toNat))
  let data : Agg := ⟨CVal.encode bytes ++ CVal.encode (UInt.ofNat 64 text.utf8ByteSize)⟩
  out := out ++ [s!"open {← Stream_bstr_c.stream_bstr_open2 fuel s .null data}"]
  let resized ← Stream_c.stream_resize_buffer fuel s 0 0
  out := out ++ [s!"resize {if resized then 1 else 0}"]
  out := out ++ [s!"seekable {← Mem.loadBits (← at' s lay.flags) 1 1}"]
  let f0 ← Mem.loadByte (← at' s lay.flags)
  let f1 ← Mem.loadByte (← at' s (lay.flags + 1))
  out := out ++ [s!"flags {f0.toNat + 256 * f1.toNat}"]
  out := out ++ [s!"mask {← u32 s lay.mask}"]
  out := out ++ [s!"size {← Stream_c.stream_get_size fuel s}"]
  let buf ← Mem.alloc .malloc 64 1 (.byte 0)
  let n ← Stream_c.stream_read fuel s buf 5
  out := out ++ [s!"read5 {n} {← sum buf 5}"]
  out := out ++ [s!"tell {← Stream_h.stream_tell fuel s}"]
  out := out ++ [s!"peek {← Stream_c.stream_peek fuel s 8}"]
  let n ← Stream_c.stream_read_peek fuel s buf 8
  out := out ++ [s!"read_peek {n} {← sum buf 8}"]
  out := out ++ [s!"tell_after_peek {← Stream_h.stream_tell fuel s}"]
  let sought ← Stream_c.stream_seek fuel s 2
  out := out ++ [s!"seek_back {if sought then 1 else 0}"]
  out := out ++ [s!"char {← Stream_c.stream_read_char_fallback fuel s}"]
  let n ← Stream_c.stream_read_partial fuel s buf 4
  out := out ++ [s!"partial {n} {← sum buf 4}"]
  let n ← Stream_c.stream_read fuel s buf 20
  out := out ++ [s!"read20 {n} {← sum buf 20}"]
  out := out ++ [s!"cursors {← u32 s lay.cursors} {← u32 s (lay.cursors + 4)} {← u32 s (lay.cursors + 8)}"]
  let n ← Stream_c.stream_read fuel s buf 40
  out := out ++ [s!"rest {n} {← sum buf n.toInt.toNat}"]
  out := out ++ [s!"eof {← Mem.load I32 (← at' s lay.eof)}"]
  out := out ++ [s!"tell_end {← Stream_h.stream_tell fuel s}"]
  out := out ++ [s!"unbuffered {← Mem.load U64 (← at' s lay.unbuffered)}"]
  Stream_c.stream_drop_buffers fuel s
  out := out ++ [s!"dropped {← u32 s lay.cursors} {← u32 s (lay.cursors + 4)} {← u32 s (lay.cursors + 8)} {← Mem.load I32 (← at' s lay.eof)}"]
  let o1 ← Stream_c.check_origin fuel 4 12
  let o2 ← Stream_c.check_origin fuel 8 16
  let o3 ← Stream_c.check_origin fuel 12 12
  let o4 ← Stream_c.check_origin fuel 0 8
  out := out ++ [s!"origin {o1} {o2} {o3} {o4}"]
  pure out

def render : String :=
  match scenario.eval with
  | .ok lines => String.intercalate "\n" lines ++ "\n"
  | .error e => s!"stopped: {repr e}\n"

-- What mpv's compiled C printed for the same steps.
#guard render == expected

end StreamChecks
