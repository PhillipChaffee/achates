import Equiv.CookieFile
import Equiv.AvDict
import StreamEquiv.CreateFuel
import StreamEquiv.ReadMade

/-!
# The cookies' file, read by `stream_read_file2`

`load_cookies_from` reads its file by `stream_read_file2`, whose theorem
speaks of blocks the call only reads (`KeptIn`) and says what it leaves
(`FileGot`). Here all of a memory's blocks but one are such blocks, and what
the call leaves is what `Equiv/CookieFile.lean` goes on from (`OwnLeft`,
`FileLeft`). `read2_mono` is for the calls of functions that have
`stream_read_file2` below them.
-/

namespace Equiv.StreamGen
open Achates

/-- The blocks of `m` but the one `p` is in. -/
def AllBut (m : Mem) (p : Ptr) (i : Nat) : Prop := i < m.blocks.size ∧ parentOf p ≠ some i

section
variable {init : Achates.M Unit} {wd : World} {m m' : Mem} {p q : Ptr} {ctx : Ptr} {a : Agg}

theorem AllBut.kept (h : StaticsReady init m) (hp : NotStatic init p) : KeptIn init (AllBut m p) m := by
  obtain ⟨m0, h0, hx⟩ := h
  refine ⟨fun i hi => hi.1, m0, h0, hx, fun i hi => ⟨Nat.lt_of_lt_of_le hi hx.1, fun h => ?_⟩⟩
  cases p with
  | obj b o =>
    cases h
    have := hp m0 h0 i o rfl
    omega
  | _ => cases h

theorem AllBut.outside : Outside (AllBut m p) [] p := fun _ _ h => ⟨List.not_mem_nil, fun h1 => h1.2 (by rw [h]; rfl)⟩

theorem AllBut.text {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : ∃ b o, q = .obj b o ∧ parentOf p ≠ some b ∧ IsCStr m q s) :
    StrAt (AllBut m p) m q s.val := by
  obtain ⟨b, o, rfl, h1, h2⟩ := h
  refine ⟨b, o, rfl, h2, ?_, h1⟩
  obtain ⟨_, _, _, e, hb, -⟩ := id h2
  cases e
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem AllBut.global {g : rmpv_stream.global.MpvGlobal} (hn : wd.names q g.id)
    (h : ∃ b lg, q = .obj b 0 ∧ parentOf p ≠ some b ∧ FieldIs m q 0 Ptr lg ∧ lg ≠ .null) :
    GlobalArg wd (AllBut m p) m q g := by
  obtain ⟨b, lg, rfl, h1, h2, h3⟩ := h
  exact ⟨hn, b, lg, rfl, ⟨fieldIs_in_mem h2, h1⟩, h2, h3⟩

theorem FileGot.nothing (h : FileGot m ctx a none m') :
    a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok .null ∧ OwnLeft m m' := by
  obtain ⟨h1, h2, -, ⟨h3, h4, -⟩, h5⟩ := h
  exact ⟨h3, h4, h2, h1, h5⟩

theorem FileGot.bytes {t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : FileGot m ctx a (some t) m') :
    ∃ d, a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok (.obj d 0) ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 t.val.length) ∧
      FileLeft (parentOf ctx) m m' d t.val := by
  obtain ⟨h1, h2, -, d, ⟨h3, h4, h5⟩, h6, ⟨⟨blk, b1, b2, b3, b4, b5, -, b7, b8⟩, -⟩, h8, h9⟩ := h
  exact ⟨d, h3, h4, h5, h2, h1, h9, h6, ⟨blk, b1, b2, b3, b4, b5, b7, b8⟩, h8⟩

end

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
/-- More fuel changes no run of `stream_read_file2`. -/
theorem read2_mono {H : Type} {init : M Unit} {wd : World} {inst : rmpv_stream.host.Host H} {c1 : OpenFns} {c2 : Open2Fns}
    {cf : FillFns} {cz : SizeFns} {cyc : Nat → Cyc} [Adjacency] [Stream.Ext.avio_close] [Stream.Ext.close] [Stream.Ext.«void(*)(void*)»] [Stream.Ext.av_free] [Stream.Ext.Stream_Stream_file_c_write_buffer] [Stream.Ext.Stream_Stream_lavf_c_write_buffer] [Stream.Ext.«char**(*)(void)»] [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.«int(*)(struct_stream*,void*,int)»] [Stream.Ext.«long(*)(struct_stream*)»] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_get_config_group] [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols]
    (hcyc : ∀ n, CycLe (cyc n) (cyc (n + 1))) (h_open : AllOpen init wd inst c1 c2) (h_fill : ∀ K d, AllFill init wd K d inst cf) (h_size : ∀ K d, AllSize init wd K d inst cz)
    (up ctx : Ptr) (fl : Achates.I32) (gp : Ptr) (mx : Achates.I32) :
    FuelMono fun fuel => @Stream.Stream.Stream_c.stream_read_file2 _ ⟨cf.aesCtr fuel⟩ ⟨cz .AesCtrGetSize fuel⟩ ⟨c2 .AesCtrOpen2 fuel⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor fuel⟩ ⟨closeFns cyc .AesCtrClose fuel⟩ ⟨c1 .AvdeviceOpenF fuel⟩ ⟨cf.bs fuel⟩ ⟨cz .BsGetSize fuel⟩ ⟨cf.cb fuel⟩ ⟨cz .CbGetSize fuel⟩ ⟨c1 .CbOpenCb fuel⟩ ⟨closeFns cyc .CbClose fuel⟩ ⟨cf.concat fuel⟩ ⟨cz .ConcatGetSize fuel⟩ ⟨c2 .ConcatOpen2 fuel⟩ ⟨closeFns cyc .ConcatClose fuel⟩ ⟨c1 .EdlSOpen fuel⟩ ⟨c2 .EnvOpen2 fuel⟩ ⟨cf.file fuel⟩ ⟨cz .FileGetSize fuel⟩ ⟨c2 .FileOpenF fuel⟩ ⟨closeFns cyc .FileClose fuel⟩ _ ⟨closeFns cyc .LavfCloseF fuel⟩ ⟨cf.lavf fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols fuel⟩ ⟨cz .LavfGetSize fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols fuel⟩ ⟨c1 .LavfOpenF fuel⟩ _ ⟨c2 .MemoryOpen2 fuel⟩ ⟨c1 .MfStreamOpen fuel⟩ ⟨c1 .MpvOpenMpv fuel⟩ ⟨c1 .NullOpenS fuel⟩ ⟨cf.slice fuel⟩ ⟨cz .SliceGetSize fuel⟩ ⟨c2 .SliceOpen2 fuel⟩ ⟨closeFns cyc .SliceClose fuel⟩ _ _ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ _ _ fuel up ctx fl gp mx := by
  intro n
  have hA := fun u f c g => url_mono h_open (closeFns_mono hcyc) u f c g n
  have hF := fun s => freeOver_mono hcyc s n
  replace h_fill := h_fill (fun _ => False) 0
  replace h_size := h_size (fun _ => False) 0
  simp only [] at hA ⊢
  dsimp only [freeOver] at hF
  tree_fuel

end Equiv.StreamGen
