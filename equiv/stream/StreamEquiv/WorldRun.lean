import StreamEquiv.WorldHolds

/-!
# Whole runs in the one world

`WorldHolds.lean` proves that every contract the closed theorems take holds in one world. Here the emitted C of mpv runs in that
world: a network stream is opened, read once and closed, as are a `memory://` and a `hex://` stream, and three URLs that do not open
are refused. Each run ends, none is undefined, and nothing that the program allocated is left. So the closed theorems speak of whole
runs: in these, `Equal` holds because the port does the same, not because the C is undefined.

This is a run, compared with what it printed when it was written (`#guard_msgs`), and not a proof: the calls of the world that the
theorems define by a choice are run by the programs in `World.lean`'s `Run`, and Lean's compiler runs the emitted code.

What it does not cover:

* a file that opens (every call of the system fails in this world), a client's protocol, an `env://` that is set, cookies;
* `slice://` and `aes-ctr://`: the world leaves `m_option_parse`, `strtol`, `snprintf` and the cipher undefined, so the last run below
  stops at the first of them;
* a stream that gives one answer and then another to the same call. The contracts leave that out (`Equiv/Host.lean`), and this
  network gives one byte for ever.
-/

set_option maxRecDepth 8192

namespace Equiv.OneWorld
open Achates Equiv rmpv_stream Equiv.StreamGen

/-- Two blocks never touch. -/
instance : Adjacency := ⟨fun _ _ _ _ => false⟩
/-! A backend that is none of mpv's: nothing calls one. -/
instance : Stream.Ext.«void(*)(struct_stream*)» := ⟨fun _ _ => ub "no such backend"⟩
instance : Stream.Ext.«int(*)(struct_stream*)» := ⟨fun _ _ => ub "no such backend"⟩
instance : Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)» := ⟨fun _ _ _ => ub "no such backend"⟩
instance : Stream.Ext.«int(*)(struct_stream*,void*,int)» := ⟨fun _ _ _ _ => ub "no such backend"⟩
instance : Stream.Ext.«int(*)(struct_stream*,long)» := ⟨fun _ _ _ => ub "no such backend"⟩
instance : Stream.Ext.«long(*)(struct_stream*)» := ⟨fun _ _ => ub "no such backend"⟩
instance : Stream.Ext.«char**(*)(void)» := ⟨fun _ => ub "no such backend"⟩

/-- What the C of a program that opens, reads and closes a stream is given and returns. -/
structure Seen where
  opened : Bool
  read : Int
  text : List UInt8
  /-- blocks that the program allocated by talloc and did not free -/
  left : Nat
  /-- blocks of the world's that are open contexts -/
  contexts : Nat
  deriving Repr

def text0 (s : String) : Block := fixed ((s.toUTF8.toList ++ [0]).map MByte.byte).toArray

/-- Opens `url`, reads `n` bytes, and closes the stream. -/
def session (n : Nat) (url : String) (count : Nat) : M Seen := do
  Stream.Statics.init
  let up ← (fun m => .ok (.obj m.blocks.size 0, more m [text0 url]) : M Ptr)
  let gp ← (fun m => .ok (.obj m.blocks.size 0, more m [fixed (CVal.encode (Ptr.fn "a log") ++ zeros 56)]) : M Ptr)
  let buf ← (fun m => .ok (.obj m.blocks.size 0, more m [{ data := zeros 64, align := 16, kind := .malloc }]) : M Ptr)
  let before := (← get).blocks.size
  let c := opAt n
  let k := closesAt n
  let x := io n
  letI := c.null
  letI := c.cb
  letI := c.mpv
  letI := c.avdevice
  letI := c.mf
  letI := c.edl
  letI := c.lavf
  letI := c.memory
  letI := c.concat
  letI := c.slice
  letI := c.file
  letI := c.aesCtr
  letI := c.env
  letI := Closes.ofAesCtr k
  letI := Closes.ofCb k
  letI := Closes.ofConcat k
  letI := Closes.ofFile k
  letI := Closes.ofLavf k
  letI := Closes.ofSlice k
  letI := x.fillAesCtr
  letI := x.fillBs
  letI := x.fillCb
  letI := x.fillConcat
  letI := x.fillFile
  letI := x.fillLavf
  letI := x.fillSlice
  letI := x.seekAesCtr
  letI := x.seekBs
  letI := x.seekCb
  letI := x.seekConcat
  letI := x.seekFile
  letI := x.seekLavf
  letI := x.seekSlice
  letI := x.sizeAesCtr
  letI := x.sizeBs
  letI := x.sizeCb
  letI := x.sizeConcat
  letI := x.sizeFile
  letI := x.sizeLavf
  letI := x.sizeSlice
  letI := fileWrite
  letI := lavfWrite
  letI : Stream.Ext.Stream_Stream_aes_ctr_c_priv_destructor := ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩
  letI : Stream.Ext.Stream_Stream_lavf_c_get_safe_protocols := ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols n⟩
  letI : Stream.Ext.Stream_Stream_lavf_c_get_unsafe_protocols := ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols n⟩
  letI : Stream.Ext.bstr_split_tok := ⟨Misc.Misc.Bstr_c.bstr_split_tok n⟩
  letI : Stream.Ext.bstr_eatstart := ⟨Misc.Misc.Bstr_c.bstr_eatstart n⟩
  letI : Stream.Ext.bstrcmp := ⟨Misc.Misc.Bstr_c.bstrcmp n⟩
  letI : Stream.Ext.bstrcasecmp := ⟨Misc.Misc.Bstr_c.bstrcasecmp n⟩
  letI : Stream.Ext.mp_round_next_power_of_2 := ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩
  do
    let str ← Stream.Stream.Stream_c.stream_create n up 4 cancelAt gp
    if str = .null then
      let m ← get
      return ⟨false, 0, [], tallocs m before, contexts m before⟩
    let r ← Stream.Stream.Stream_c.stream_read_partial n str buf (SInt.ofInt 32 count)
    let got := Run.bytesAt (← get) buf (SInt.toInt r).toNat
    Stream.Stream.Stream_c.free_stream n str
    let m ← get
    return ⟨true, SInt.toInt r, got, tallocs m before, contexts m before⟩
where
  tallocs (m : Mem) (lo : Nat) : Nat := (m.blocks.toList.drop lo).countP fun b => b.live && b.kind == .talloc
  contexts (m : Mem) (lo : Nat) : Nat := (m.blocks.toList.drop lo).countP fun b => b.live && b.data.size == 208

def show_ (n : Nat) (url : String) (count : Nat) : IO Unit :=
  match (session n url count).run {} with
  | .ok (r, _) => IO.println s!"{url}: {repr r}"
  | .error e => IO.println s!"{url}: stops: {repr e}"

/-- info: http://example.invalid/a: { opened := true, read := 1, text := [120], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "http://example.invalid/a" 5

/-- info: memory://hello: { opened := true, read := 3, text := [104, 101, 108], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "memory://hello" 3

/-- info: hex://68656c6c6f: { opened := true, read := 5, text := [104, 101, 108, 108, 111], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "hex://68656c6c6f" 10

/-- info: env://HOME: { opened := false, read := 0, text := [], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "env://HOME" 5

/-- info: nothing://a: { opened := false, read := 0, text := [], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "nothing://a" 5

/-- info: /a/file: { opened := false, read := 0, text := [], left := 0, contexts := 0 } -/
#guard_msgs in
#eval show_ 60 "/a/file" 5

/-- info: slice://2-6@http://example.invalid/a: stops: Achates.Err.ub "not covered" -/
#guard_msgs in
#eval show_ 60 "slice://2-6@http://example.invalid/a" 5

end Equiv.OneWorld
