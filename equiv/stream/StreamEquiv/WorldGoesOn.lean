import Equiv.HostSeenWorldMore
import StreamEquiv.Proved.stream_file_fill_buffer
import StreamEquiv.Proved.stream_file_fill_buffer_seen
import StreamEquiv.Proved.stream_read_partial
import StreamEquiv.Proved.stream_read_partial_seen
import StreamEquiv.Proved.stream_read_seen_closed
import StreamEquiv.Proved.stream_seek_seen_closed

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
open Equiv.Host.Seen.Example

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

/-! ## `stream_read` over a file -/

/-- The file `data` as the port's world: what it gives at a call is at most `piece` bytes from the place it is at, and
each seek moves that place. `data` comes in the same way from a descriptor, from the network and from a client's
callbacks. From the place `stop` on the cancel is triggered. Of the calls that no read makes, `rest` says what they do. -/
def fileHost (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat) :
    rmpv_stream.host.Host Nat :=
  { rest with
    read := readR data piece
    avio_read_partial := fun h _ s len => readR data piece h 0#i32 s len
    read_fn := readFnR data piece
    lseek_set := fun h _ off => seekR h off
    avio_seek := fun h _ off _ => seekR h off
    seek_fn := fun h _ off => seekR h off
    avio_size := fun h _ => .ok (i64 (SInt.ofInt 64 data.length), h)
    size_fn := fun h _ => .ok (i64 (SInt.ofInt 64 data.length), h)
    write := fun h _ _ _ => .ok (i32 (SInt.ofInt 32 (-1)), h)
    avio_write := fun h _ _ _ => .ok h
    avio_flush := fun h _ => .ok h
    avio_error := fun h _ => .ok (i32 0, h)
    fstat := fun h _ => .ok ((false, 0#u32, 0#i64), h)
    poll_in := fun h _ _ => .ok (false, h)
    mp_msg := fun h _ _ _ _ => .ok h
    mp_cancel_get_fd := fun h _ => .ok (i32 (SInt.ofInt 32 (-1)), h)
    mp_cancel_wait := fun h _ _ => .ok (decide (stop ≤ h), h)
    mp_cancel_test := fun h _ => .ok (decide (stop ≤ h), h) }

/-- mpv's C over the same file: `c` with each call that it makes outside answered as `fileHost` answers it, the place
in the file kept in `Mem.world`. A backend that is none of mpv's own is undefined. -/
noncomputable def onFile (data : List Aeneas.Std.U8) (piece stop : Nat) {α : Sort*}
    (c : ∀ [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
      [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll]
      [Stream.Ext.read] [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek]
      [Stream.Ext.avio_size] [Stream.Ext.avio_write] [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test]
      [Stream.Ext.av_aes_crypt] [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.«int(*)(struct_stream*,long)»]
      [Stream.Ext.«long(*)(struct_stream*)»], α) : α :=
  let cancelled : M Bool := do let m ← get; pure (decide (stop ≤ m.world))
  @c ⟨readFnC data piece⟩ ⟨fun _ _ off => seekC off⟩ ⟨fun _ _ => pure (SInt.ofInt 64 data.length)⟩
    ⟨fun _ _ => pure (SInt.ofInt 32 (-1))⟩ ⟨fun _ => pure (SInt.ofInt 32 (-1))⟩ ⟨fun _ _ => cancelled⟩
    ⟨fun _ _ _ _ => pure ()⟩ ⟨fun _ _ _ => pure 0⟩ ⟨readC data piece⟩ ⟨fun _ off _ => seekC off⟩
    ⟨fun _ _ _ => pure (SInt.ofInt 64 (-1))⟩ ⟨avioReadC data piece⟩ ⟨fun _ off _ => seekC off⟩
    ⟨fun _ => pure (SInt.ofInt 64 data.length)⟩ ⟨fun _ _ _ => pure ()⟩ ⟨flushC⟩ ⟨fun _ => cancelled⟩
    ⟨fun _ _ _ _ _ _ => pure ()⟩ ⟨fun _ _ _ _ => ub "no such backend"⟩ ⟨fun _ _ _ => ub "no such backend"⟩
    ⟨fun _ _ => ub "no such backend"⟩

/-- All that the theorems of the read path ask of the outside holds of the file. No stream is encrypted in it. -/
theorem file_host (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (names : Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Host.Callbacks) :
    onFile data piece stop (IoHostSeen sees ⟨names, cbs, fun _ _ => False⟩ (fileHost data piece stop rest)) := by
  unfold onFile
  exact @IoHostSeen.mk _ _ _ _ (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _)
    (file_read_fn _ data piece) (file_seek_fn _)
    (file_size_fn _ _) (file_stat)
    (file_cancel_fd _) (file_wait _ stop)
    (file_cancel_test _ stop) (file_msg)
    (file_poll) (file_read data piece)
    (file_lseek) (file_write)
    (file_avio_read _ data piece) (file_avio_seek _)
    (file_avio_size _ _) (file_avio_write _)
    (file_avio_flush _) (⟨fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ => by keeps_seen⟩)
    (fun _ h => h)

attribute [local instance] fileWrite lavfWrite

/-- mpv's `stream_read`, with the backends of mpv's own behind the stream's pointers, over the file. -/
noncomputable def cRead (data : List Aeneas.Std.U8) (piece stop : Nat) (s mem : Ptr) (total : Achates.I32) :
    Nat → M Achates.I32 :=
  onFile data piece stop fun fuel => @Stream.Stream.Stream_c.stream_read ⟨ioFill.aesCtr fuel⟩ ⟨ioFill.bs fuel⟩ ⟨ioFill.cb fuel⟩ ⟨ioFill.concat fuel⟩ ⟨ioFill.file fuel⟩ _ ⟨ioFill.lavf fuel⟩ _ ⟨ioFill.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s mem total

/-- mpv's `stream_seek` over the file. -/
noncomputable def cSeek (data : List Aeneas.Std.U8) (piece stop : Nat) (s : Ptr) (pos : Achates.I64) :
    Nat → M Bool :=
  onFile data piece stop fun fuel => @Stream.Stream.Stream_c.stream_seek ⟨ioFill.aesCtr fuel⟩ ⟨ioSize .AesCtrGetSize fuel⟩ ⟨ioSeek .AesCtrSeek fuel⟩ ⟨ioFill.bs fuel⟩ ⟨ioSize .BsGetSize fuel⟩ ⟨ioSeek .BsSeek fuel⟩ ⟨ioFill.cb fuel⟩ ⟨ioSize .CbGetSize fuel⟩ ⟨ioSeek .CbSeek fuel⟩ ⟨ioFill.concat fuel⟩ ⟨ioSize .ConcatGetSize fuel⟩ ⟨ioSeek .ConcatSeek fuel⟩ ⟨ioFill.file fuel⟩ ⟨ioSize .FileGetSize fuel⟩ ⟨ioSeek .FileSeek fuel⟩ _ ⟨ioFill.lavf fuel⟩ ⟨ioSize .LavfGetSize fuel⟩ ⟨ioSeek .LavfSeek fuel⟩ _ ⟨ioFill.slice fuel⟩ ⟨ioSize .SliceGetSize fuel⟩ ⟨ioSeek .SliceSeek fuel⟩ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s pos

/-- mpv's `stream_read` and the port's, over a file that holds any bytes `data` and gives at most `piece` of them at a
call, so that the same call gets another answer each time. Both are at the same place in the file before the call
(`m.world`). Then, for every stream `s` that the port holds as `v`, and every buffer `mem` of `total` bytes, the two
return the same count and leave the same bytes in the buffer (`Got`); both are at the same place in the file after it;
and the port's stream is C's again (`After`), so the next call may follow. -/
theorem stream_read_of_a_file (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (names : Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Host.Callbacks) (K : Nat → Prop) (d : Nat) (m : Mem)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Ptr) (v : rmpv_stream.stream_h.Stream) (N : List Nat)
    (h_s : Tree ⟨names, cbs, fun _ _ => False⟩ K d m s v N) (mem : Ptr) (total : Achates.I32)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (h_buf : Host.Writable m mem (SInt.toInt total).toNat 1)
    (h_off : Outside K N mem) (h_room : SInt.toInt total ≤ t.length) :
    Equal (fun r m' y => (Got mem (max (SInt.toInt total) 0) t.val r m' y.1 y.2.2.2.val ∧ m'.world = y.2.1) ∧
        After ⟨names, cbs, fun _ _ => False⟩ K d m s N (Span mem (SInt.toInt r).toNat) m' y.2.2.1)
      (cRead data piece stop s mem total) m
      (rmpv_stream.stream.stream_read (fileHost data piece stop rest) m.world v t (i32 total)) := by
  exact @stream_read_seen_closed Nat _ m.world sees m rfl _ K d h_statics s v N h_s mem total t h_buf h_off h_room
    (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (file_host data piece stop rest names cbs)

/-- mpv's `stream_seek` and the port's over the same file, whose reads and seeks move one place in it: both answer
alike, both are at the same place in the file after it, and the port's stream is C's again, so a `stream_read` may
follow. -/
theorem stream_seek_of_a_file (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (names : Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Host.Callbacks) (K : Nat → Prop) (d : Nat) (m : Mem)
    (h_statics : KeptIn Stream.Statics.init K m) (s : Ptr) (v : rmpv_stream.stream_h.Stream) (N : List Nat)
    (h_s : Tree ⟨names, cbs, fun _ _ => False⟩ K d m s v N) (pos : Achates.I64) :
    Equal (fun r m' y => (y.1 = r ∧ m'.world = y.2.1) ∧ After ⟨names, cbs, fun _ _ => False⟩ K d m s N Nowhere m' y.2.2)
      (cSeek data piece stop s pos) m
      (rmpv_stream.stream.stream_seek (fileHost data piece stop rest) m.world v (i64 pos)) := by
  exact @stream_seek_seen_closed Nat _ m.world sees m rfl _ K d h_statics s v N h_s pos
    (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (file_host data piece stop rest names cbs)

/-! ## Read after read -/

/-- A caller of mpv's that reads again and again into the same buffer, `n` bytes at most at each `stream_read` for the
`n`s of the list, and takes the bytes that each gave. -/
noncomputable def cReads (data : List Aeneas.Std.U8) (piece stop : Nat) (s mem : Ptr) :
    List Achates.I32 → Nat → M (List (Array MByte))
  | [], _ => pure []
  | n :: ns, fuel => do
    let r ← cRead data piece stop s mem n fuel
    let got ← Mem.loadBytes mem (SInt.toInt r).toNat 1
    let rest ← cReads data piece stop s mem ns fuel
    pure (got :: rest)

/-- The same caller of the port's. -/
def portReads (inst : rmpv_stream.host.Host Nat) : List Achates.I32 → Nat → rmpv_stream.stream_h.Stream →
    Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result (List (List Aeneas.Std.U8) × Nat)
  | [], h, _, _ => .ok ([], h)
  | n :: ns, h, v, t => do
    let (r, h, v, t) ← rmpv_stream.stream.stream_read inst h v t (i32 n)
    let (rest, h) ← portReads inst ns h v t
    .ok (t.val.take r.val.toNat :: rest, h)

/-- Two steps, one after the other, the first of which runs the same with more fuel. -/
theorem Equal.andThen {α β γ δ : Type} {R : α → Mem → β → Prop} {R' : γ → Mem → δ → Prop} {c : Nat → M α}
    {c' : Nat → α → M γ} {m : Mem} {r : Aeneas.Std.Result β} {r' : β → Aeneas.Std.Result δ} (h : Equal R c m r)
    (hc : FuelMono c) (h' : ∀ a m1 b, R a m1 b → Equal R' (fun fuel => c' fuel a) m1 (r' b)) :
    Equal R' (fun fuel => c fuel >>= c' fuel) m (Aeneas.Std.bind r r') := by
  obtain ⟨n, h⟩ := h
  have same : ∀ {x}, (c n).run m = x → x ≠ .error .outOfFuel → ∀ fuel, n ≤ fuel → (c fuel).run m = x :=
    fun hx h1 fuel hn => (hc.run_eq hn (by rwa [hx])).trans hx
  rcases h n (Nat.le_refl n) with ⟨a, m1, h1, b, rfl, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2, f, rfl⟩
  · obtain ⟨k, h3⟩ := h' a m1 b h2
    refine ⟨max n k, fun fuel hn => ?_⟩
    have h4 := h3 fuel (by omega)
    simp only [StateT.run_bind, same h1 (by simp) fuel (by omega)]
    exact (Aeneas.Std.bind_ok _ _).symm ▸ h4
  · refine ⟨n, fun fuel hn => .inr (.inl ⟨e, ?_, h2⟩)⟩
    simp only [StateT.run_bind, same h1 (by rintro ⟨⟩; exact h2) fuel hn]
    rfl
  · refine ⟨n, fun fuel hn => .inr (.inr ⟨e, ?_, h2, f, Aeneas.Std.bind_fail _ _⟩)⟩
    simp only [StateT.run_bind, same h1 (by rintro ⟨⟩; exact h2) fuel hn]
    rfl

theorem read_mono [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»] [Stream.Ext.«long(*)(void*)»]
      [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd] [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_msg] [Stream.Ext.poll]
      [Stream.Ext.read] [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek]
      [Stream.Ext.avio_size] [Stream.Ext.avio_write] [Stream.Ext.avio_flush] [Stream.Ext.mp_cancel_test]
      [Stream.Ext.av_aes_crypt] [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.«int(*)(struct_stream*,long)»]
      [Stream.Ext.«long(*)(struct_stream*)»]
    {H : Type} {sees : Nat → H → Prop} {wd : World} {inst : rmpv_stream.host.Host H}
    (h_host : IoHostSeen sees wd inst) (s mem : Ptr) (total : Achates.I32) :
    FuelMono fun fuel => @Stream.Stream.Stream_c.stream_read ⟨ioFill.aesCtr fuel⟩ ⟨ioFill.bs fuel⟩ ⟨ioFill.cb fuel⟩ ⟨ioFill.concat fuel⟩ ⟨ioFill.file fuel⟩ _ ⟨ioFill.lavf fuel⟩ _ ⟨ioFill.slice fuel⟩ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ fuel s mem total := by
  have h_fill := (io_all_seen inst h_host (fun _ => False) 0).fill
  generalize ioFill = c at h_fill ⊢
  tree_mono

theorem cRead_mono (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (s mem : Ptr) (n : Achates.I32) : FuelMono (cRead data piece stop s mem n) := by
  unfold cRead onFile
  exact @read_mono (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) (_ : _) _ _ _ _
    (file_host data piece stop rest (fun _ _ => False) fun _ => ⟨.null, .null, .null, .null, .null, .null⟩) s mem n

theorem run_bytes {m : Mem} {p : Ptr} {l : List Aeneas.Std.U8} (h : Region m p l) :
    (Mem.loadBytes p l.length 1).run m = .ok ((l.map byte).toArray, m) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hs, hd⟩ := id h
  rw [run_loadBytes_if, ite_eq_left]
  · have := bytesAt_region h 0 l.length (by omega)
    simpa using this
  · unfold AccessOk
    rw [hb]
    exact ⟨hl, h0, hs, nofun, .inl (Nat.le_refl _)⟩

/-- A file read to its end, or as far as the caller likes: mpv's `stream_read` and the port's, each called again and
again by a caller that keeps nothing but the bytes. For any bytes `data`, any size `piece` of what the file gives at a
call, and any lengths `ns` that the caller asks for, each call gives the two callers the same bytes, and after the last
both are at the same place in the file. -/
theorem stream_reads_of_a_file (data : List Aeneas.Std.U8) (piece stop : Nat) (rest : rmpv_stream.host.Host Nat)
    (names : Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Host.Callbacks) (K : Nat → Prop) (d : Nat)
    (s mem : Ptr) (size : Nat) (ns : List Achates.I32) (h_ns : ∀ n ∈ ns, (SInt.toInt n).toNat ≤ size) :
    ∀ (m : Mem), KeptIn Stream.Statics.init K m → ∀ (v : rmpv_stream.stream_h.Stream) (N : List Nat),
    Tree ⟨names, cbs, fun _ _ => False⟩ K d m s v N → Host.Writable m mem size 1 → Outside K N mem →
    ∀ t : Aeneas.Std.Slice Aeneas.Std.U8, size ≤ t.length →
    Equal (fun got m' y => got = y.1.map (fun bytes => (bytes.map byte).toArray) ∧ m'.world = y.2)
      (cReads data piece stop s mem ns) m (portReads (fileHost data piece stop rest) ns m.world v t) := by
  induction ns with
  | nil => exact fun m _ _ _ _ _ _ _ _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, rfl, rfl⟩⟩
  | cons n ns ih =>
    intro m h_statics v N h_s h_buf h_off t h_room
    have hn := h_ns n (by simp)
    have hw : Host.Writable m mem (SInt.toInt n).toNat 1 := by
      obtain ⟨b, o, rfl, h1⟩ := h_buf
      refine ⟨b, o, rfl, ?_⟩
      unfold AccessOk at h1 ⊢
      split at h1
      · exact ⟨h1.1, h1.2.1, by have := h1.2.2.1; omega, h1.2.2.2.1, .inl (Nat.le_refl _)⟩
      · exact h1
    refine Equal.andThen (stream_read_of_a_file data piece stop rest names cbs K d m h_statics s v N h_s mem n t hw h_off
      (by omega)) (cRead_mono data piece stop rest s mem n) ?_
    rintro r m1 ⟨r', h1, v1, t1⟩ ⟨⟨⟨rfl, hr, hfill⟩, rfl⟩, N1, h_s1, hm⟩
    obtain ⟨b, o, rfl, hacc⟩ := h_buf
    have hb := h_off b o rfl
    have hlt : b < m.blocks.size := by
      unfold AccessOk at hacc
      split at hacc
      · rename_i blk hk; exact (Array.getElem?_eq_some_iff.mp hk).1
      · exact hacc.elim
    have hl : t1.length = t.length := hfill.length
    have hlen : (t1.val.take (SInt.toInt r).toNat).length = (SInt.toInt r).toNat := by
      have := hfill.le
      have : t1.length = t1.val.length := rfl
      rw [List.length_take]; omega
    have h_w1 : Host.Writable m1 (.obj b o) size 1 := by
      obtain ⟨blk, h2, h3, h4, -⟩ := hm.old b hlt hb.1
      refine ⟨b, o, rfl, ?_⟩
      unfold AccessOk at hacc ⊢
      rw [Array.getElem?_eq_getElem hlt] at hacc
      rw [h2]
      have e1 := congrArg Block.live h3
      have e2 := congrArg Block.readonly h3
      have e3 := congrArg Block.align h3
      dsimp only at e1 e2 e3 hacc ⊢
      rw [e1, e2, e3, h4]
      exact hacc
    have h_off1 : Outside K N1 (.obj b o) := by
      rintro _ _ ⟨⟩
      refine ⟨fun h => ?_, hb.2⟩
      rcases hm.own b h with h | h
      · exact hb.1 h
      · omega
    have h_statics1 := h_statics.moved hm (fun i hi => (h_s.apart i hi).2) (by rintro i j ⟨rfl, -⟩; exact hb.2)
    have hload := run_bytes hfill.region
    rw [hlen] at hload
    have hgo := ih (fun n hn => h_ns n (by simp [hn])) m1 h_statics1 v1 N1 h_s1 h_w1 h_off1 t1 (by omega)
    obtain ⟨k, hk⟩ := hgo
    refine ⟨k, fun fuel hf => ?_⟩
    simp only [StateT.run_bind, hload]
    rcases hk fuel hf with ⟨a, m2, h1, y, h2, h3, h4⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2, f, h3⟩
    · refine .inl ⟨((t1.val.take (SInt.toInt r).toNat).map byte).toArray :: a, m2, ?_,
        (t1.val.take (SInt.toInt r).toNat :: y.1, y.2), ?_, ?_, h4⟩
      · simp only [Bind.bind, Except.bind, h1]; rfl
      · change Aeneas.Std.bind (portReads _ ns _ v1 t1) _ = _; rw [h2]; exact Aeneas.Std.bind_ok _ _
      · rw [h3]; rfl
    · exact .inr (.inl ⟨e, by simp only [Bind.bind, Except.bind, h1], h2⟩)
    · exact .inr (.inr ⟨e, by simp only [Bind.bind, Except.bind, h1], h2, f, by change Aeneas.Std.bind (portReads _ ns _ v1 t1) _ = _; rw [h3]; exact Aeneas.Std.bind_fail _ _⟩)

/-- info: 'Equiv.StreamGen.stream_seek_of_a_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stream_seek_of_a_file

/-- info: 'Equiv.StreamGen.stream_reads_of_a_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stream_reads_of_a_file

end Equiv.StreamGen
