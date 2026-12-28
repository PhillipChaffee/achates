import Equiv.AllocRoom
import StreamEquiv.IoAll
import StreamEquiv.Op
import StreamEquiv.Proved.open_s
import StreamEquiv.Proved.open_cb
import StreamEquiv.Proved.open_mpv
import StreamEquiv.Proved.stream_avdevice_open_f
import StreamEquiv.Proved.mf_stream_open
import StreamEquiv.Proved.s_open
import StreamEquiv.Proved.stream_lavf_open_f
import StreamEquiv.Proved.stream_memory_open2
import StreamEquiv.Proved.stream_concat_open2
import StreamEquiv.Proved.stream_slice_open2
import StreamEquiv.Proved.stream_file_open_f
import StreamEquiv.Proved.stream_aes_ctr_open2
import StreamEquiv.Proved.stream_env_open2

/-!
# mpv's own opens do what the port's do, where they end

The theorems of the functions that open a stream take what lies behind the static `stream_info`s as a hypothesis (`AllOpen`). It
cannot be proved of mpv as it stands, because `Equal` asks that the C run ends and one setting of mpv's opens a stream without end:
with `--cookies` and a `--cookies-file` whose URL leads to `stream_lavf.c`, `open_f` reads the cookies file by `open_f`. mpv makes
about 9,800 nested calls there and then overflows its stack (`docs/research/contract-check/cookies_loop_check.c`).

So the induction is by the number of opens inside one another, and is about runs that end. `opAt n` has fuel for `n` of them
(`Op.lean`). `op_ends` says that a run of `opAt n` does what the port does or runs out of fuel. Its step takes `opAt n` with undefined
behaviour in the place of running out of fuel (`ending`): `Equal` holds of undefined behaviour, so `AllOpen` holds of that as it
stands, and the theorem of each open gives `opAt (n + 1)`.

`op_closed` is what the closed theorems are proved from: a function whose run ends at some fuel (`RunEnds`) does what the port's does,
with mpv's own functions behind every pointer, and what is left are contracts of libc, FFmpeg and mpv's functions outside `misc/` and
`stream/` (`OpHost`).
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

/-! ## Runs that end -/

namespace Equiv
open Achates

/-- The C run ends, whatever its outcome: some fuel is enough for it. -/
def RunEnds {α : Type} (c : Nat → M α) (m : Mem) : Prop := ∃ n, (c n).run m ≠ .error .outOfFuel

/-- `x`, undefined where it runs out of fuel. -/
def ending {α : Type} (x : M α) : M α := fun m =>
  match x.run m with
  | .error .outOfFuel => .error (.ub "a run that does not end")
  | r => r

theorem ending_run {α : Type} (x : M α) (m : Mem) :
    (x.run m = .error .outOfFuel ∧ (ending x).run m = .error (.ub "a run that does not end")) ∨
      (x.run m ≠ .error .outOfFuel ∧ (ending x).run m = x.run m) := by
  by_cases h : x.run m = .error .outOfFuel
  · refine .inl ⟨h, ?_⟩
    change ending x m = _
    unfold ending
    rw [h]
  · refine .inr ⟨h, ?_⟩
    change ending x m = _
    unfold ending
    split
    · rename_i h'; exact absurd h' h
    · rfl

theorem FuelLe.ending {α : Type} (x : M α) : FuelLe x (ending x) := fun m =>
  (ending_run x m).imp (·.1) (·.2.symm)

/-- The run `x` agrees with `r`, or runs out of fuel. -/
def EndsAs {α β : Type} (R : α → Mem → β → Prop) (x : M α) (m : Mem) (r : Aeneas.Std.Result β) : Prop :=
  x.run m = .error .outOfFuel ∨ Agree R (x.run m) r

section
variable {α β : Type} {R : α → Mem → β → Prop} {m : Mem} {r : Aeneas.Std.Result β}

theorem EndsAs.ending {x : M α} (h : EndsAs R x m r) : Equal R (fun _ => ending x) m r := by
  refine ⟨0, fun _ _ => ?_⟩
  rcases ending_run x m with ⟨-, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact .inr (.inl ⟨_, rfl, trivial⟩)
  · rw [h2]; exact h.resolve_left h1

theorem EndsAs.of_le {x : M α} {c : Nat → M α} (hc : Equal R c m r) (hm : FuelMono c) {n : Nat}
    (h : FuelLe x (c n)) : EndsAs R x m r := by
  obtain ⟨k, hk⟩ := hc
  rcases (h.trans (hm.le (Nat.le_max_left n k))) m with h1 | h1
  · exact .inl h1
  · exact .inr (h1 ▸ hk _ (Nat.le_max_right n k))

/-- Each run of `c'` is out of fuel or a run of `c`. -/
def RunsAs (c' c : Nat → M α) (m : Mem) : Prop := ∀ k, (c' k).run m = .error .outOfFuel ∨ ∃ j, (c' k).run m = (c j).run m

theorem RunsAs.of_le {c c' : Nat → M α} (hm : FuelMono c') {n : Nat} (h : FuelLe (c n) (c' (n + 1)))
    (hn : (c n).run m ≠ .error .outOfFuel) : RunsAs c' c m := fun k => by
  have h1 : (c' (n + 1)).run m = (c n).run m := ((h m).resolve_left hn).symm
  rcases Nat.le_total k (n + 1) with hk | hk
  · rcases hm.le hk m with h2 | h2
    · exact .inl h2
    · exact .inr ⟨n, h2.trans h1⟩
  · refine .inr ⟨n, ?_⟩
    rw [hm.run_eq hk (by rw [h1]; exact hn), h1]

/-- The premise about allocations, of runs that are out of fuel or `c`'s. -/
theorem AsksRoom.of_runs {B : Prop} {c c' : Nat → M α} (h : B → AsksRoom c m) (hr : RunsAs c' c m) : B → AsksRoom c' m := fun hb k n h1 => by
  rcases hr k with h2 | ⟨j, h2⟩
  · rw [h2] at h1; cases h1
  · exact h hb j n (h2.symm.trans h1)

/-- A run that ends at some fuel, and that agrees wherever it ends. -/
theorem EndsAs.equal {c : Nat → M α} (h : ∀ n, EndsAs R (c n) m r) (hm : FuelMono c) (he : RunEnds c m) : Equal R c m r := by
  obtain ⟨n, hn⟩ := he
  exact ⟨n, fun f hf => (h f).resolve_left (by rw [hm.run_eq hf hn]; exact hn)⟩

end
end Equiv

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- What the backends' opens, and all that an open calls, ask of libc, FFmpeg
and mpv's functions outside `misc/` and `stream/`: one naming of the world's
objects (`wd`, `dicts`, `ents`, `young`, `blank`, `ciphers`, `Live`) in which
each of them does what the port's world does. -/
structure OpHost {H : Type} (wd : World) (inst : host.Host H) (dicts : Ptr → Dict → Prop) (ents : Ptr → Dict → Nat → Ptr → Prop)
  (young : Ptr → Prop) (blank : Ptr → Prop) (ciphers : Ptr → aes.AvAes → Prop) (Live : H → avio.AvioContext → Bool → I32 → Prop)
  [Misc.Ext.strncasecmp] [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»]
  [Stream.Ext.«long(*)(void*)»] [Stream.Ext.«void(*)(void*)»]
  [Stream.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)»] [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd]
  [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size]
  [Stream.Ext.avio_write] [Stream.Ext.avio_flush] [Stream.Ext.av_aes_crypt] [Stream.Ext.av_aes_alloc]
  [Stream.Ext.av_aes_init] [Stream.Ext.av_dict_free] [Stream.Ext.av_dict_get] [Stream.Ext.av_dict_set]
  [Stream.Ext.av_free] [Stream.Ext.av_opt_get] [Stream.Ext.avio_open2] [Stream.Ext.avio_close] [Stream.Ext.close]
  [Stream.Ext.«__errno_location»] [Stream.Ext.fcntl] [Stream.Ext.fstatfs] [Stream.Ext.getenv] [Stream.Ext.m_option_parse]
  [Stream.Ext.mp_cancel_new] [Stream.Ext.mp_cancel_set_cb] [Stream.Ext.mp_cancel_set_parent]
  [Stream.Ext.mp_get_config_group] [Stream.Ext.mp_get_user_path] [Stream.Ext.mp_get_lavf_demuxers]
  [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg_set_max_level]
  [Stream.Ext.mp_strerror_buf] [Stream.Ext.mp_streamcb_lookup] [Stream.Ext.«open»] [Stream.Ext.snprintf]
  [Stream.Ext.strncasecmp] [Stream.Ext.strstr] [Stream.Ext.strtol] [Stream.Ext.ta_asprintf]
  [Stream.Ext.ta_talloc_asprintf_append] [Stream.Ext.ta_talloc_asprintf_append_buffer] : Prop where
  io : IoHost wd inst
  /-- An object of the world's is a pointer that reads back as itself from the member it is stored in. -/
  names_kept : ∀ p n, wd.names p n → CVal.decode (CVal.encode p) = .ok p
  /-- NULL names nothing. -/
  null : ∀ n, ¬ wd.names Ptr.null n
  /-- A cipher FFmpeg has set up is one of the keys a stream may hold. -/
  ciphers_kept : ∀ p k, ciphers p k → wd.keys p (some k)
  /-- NULL is a dictionary without entries. -/
  no_opts : dicts .null LavfOpen.noOpts
  global_log : ∀ h g, ∃ y, inst.global_log h g = .ok y
  null_log : ∀ h, ∃ y, inst.mp_null_log h = .ok y
  free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2
  ring : Equiv.Host.RingOption inst.get_stream_opts
  getenv_small : Equiv.Host.EnvFits inst.getenv allocBound
  doubles : Doubles inst
  lines : ∀ (h h' : H) (g : global.MpvGlobal) (o : network.MpNetworkOpts), inst.get_network_opts h g = .ok (o, h') →
    (NetPort.refLine o.referrer).length + NetPort.linesLen o.http_header_fields.val + 1 < Mem.allocLimit
  path : ∀ (h h' : H) (g : global.MpvGlobal) (s : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
    inst.mp_get_user_path h g s = .ok (v, h') → v.val.length + 8 < allocBound
  live : Equiv.Host.AvioAnswers inst Live
  texts : ∀ (h h' : H) (pb : avio.AvioContext) (n : Aeneas.Std.Slice Aeneas.Std.U8) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
    inst.av_opt_get h pb n = .ok (some v, h') → NulFree v.val ∧ v.val.length < allocBound
  c_mp_cancel_new_mp_cancel_new_child : Equiv.Host.cancelNewChild young wd.names Stream.Ext.mp_cancel_new.call inst.mp_cancel_new_child
  c_mp_cancel_set_cb : Equiv.Host.cancelChildCb young wd.cbs wd.names Stream.Ext.mp_cancel_set_cb.call inst.mp_cancel_new_child
  c_mp_cancel_set_parent_mp_cancel_new_child : Equiv.Host.cancelChildParent young wd.names Stream.Ext.mp_cancel_set_parent.call inst.mp_cancel_new_child
  c_mp_streamcb_lookup : Equiv.Host.streamCbLookup Stream.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)».call inst.open_ro_fn wd.cbs wd.names Stream.Ext.mp_streamcb_lookup.call inst.mp_streamcb_lookup
  c_av_free : Equiv.Host.avFreeEither Stream.Ext.av_free.call
  c_close : Equiv.Host.close Stream.Ext.close.call inst.close
  c_avio_close : Equiv.Host.avioClose wd.names Stream.Ext.avio_close.call inst.avio_close
  c_mp_get_lavf_demuxers : Equiv.Host.strList Stream.Ext.mp_get_lavf_demuxers.call inst.mp_get_lavf_demuxers
  c_mp_get_lavf_protocols : Equiv.Host.strList Stream.Ext.mp_get_lavf_protocols.call inst.mp_get_lavf_protocols
  c_av_dict_free : Equiv.Contract.avDictFree dicts Stream.Ext.av_dict_free.call
  c_av_dict_get : Equiv.Contract.avDictGet dicts ents Stream.Ext.av_dict_get.call
  c_av_dict_set : Equiv.Contract.avDictSet dicts Stream.Ext.av_dict_set.call
  c_av_opt_get : Equiv.Host.avOptGet wd.names Stream.Ext.av_opt_get.call inst.av_opt_get
  c_avio_open2 : Equiv.Host.avioOpen2 dicts (Ptr.fn "Stream.Stream_lavf_c.interrupt_cb") Live wd.names Stream.Ext.avio_open2.call inst.avio_open2
  c_mp_get_config_group_get_stream_opts : Equiv.Host.configMade Stream.Statics.g_stream_conf wd.names Stream.Ext.mp_get_config_group.call inst.get_stream_opts
  c_mp_get_config_group_get_access_references : Equiv.Host.referencesMade Stream.Statics.x_demux_conf wd.names Stream.Ext.mp_get_config_group.call inst.get_access_references
  c_mp_get_config_group_get_network_opts : Equiv.Host.configNetwork Stream.Statics.g_mp_network_conf wd.names Stream.Ext.mp_get_config_group.call inst.get_network_opts
  c_mp_get_config_group_get_stream_lavf_avopts : Equiv.Host.configAvopts Stream.Statics.g_stream_lavf_conf wd.names Stream.Ext.mp_get_config_group.call inst.get_stream_lavf_avopts
  c_mp_get_user_path : Equiv.Host.userPath wd.names Stream.Ext.mp_get_user_path.call inst.mp_get_user_path
  c_mp_log_new : Equiv.Host.logMade Stream.Ext.mp_log_new.call inst.mp_log_new
  c_mp_msg_set_max_level : Equiv.Host.msgSetMaxLevel Stream.Ext.mp_msg_set_max_level.call inst.mp_msg_set_max_level
  c_snprintf : Equiv.Contract.snprintfLld Stream.Ext.snprintf.call
  c_strncasecmp : Equiv.Contract.strncasecmp Stream.Ext.strncasecmp.call rmpv_stream.rmpv_misc.clib.strncasecmp
  c_ta_asprintf : Equiv.Contract.taAsprintf Stream.Ext.ta_asprintf.call
  c_ta_talloc_asprintf_append : Equiv.Contract.taAppend Stream.Ext.ta_talloc_asprintf_append.call
  c_ta_talloc_asprintf_append_buffer : Equiv.Contract.taAppend Stream.Ext.ta_talloc_asprintf_append_buffer.call
  c_close_fn : Equiv.Host.closeFn wd.cbs Stream.Ext.«void(*)(void*)».call inst.close_fn
  c_m_option_parse : Equiv.Host.optionParseByteSize Stream.Statics.x_m_option_type_byte_size Stream.Ext.m_option_parse.call (m_option.parse_byte_size inst)
  c___errno_location : Equiv.Host.errnoReturns Stream.Ext.«__errno_location».call inst.open
  c_strncasecmp_misc : Equiv.Contract.strncasecmp Misc.Ext.strncasecmp.call rmpv_stream.rmpv_misc.clib.strncasecmp
  c_fcntl_fcntl_getfd : Equiv.Host.fcntlGetfd Stream.Ext.fcntl.call inst.fcntl_getfd
  c_fcntl_fcntl_getfl : Equiv.Host.fcntlGetfl Stream.Ext.fcntl.call inst.fcntl_getfl
  c_fcntl_fcntl_setfl : Equiv.Host.fcntlSetfl Stream.Ext.fcntl.call inst.fcntl_setfl
  c_fstatfs : Equiv.Host.fstatfs Stream.Ext.fstatfs.call inst.fstatfs_type
  c_lseek_lseek_end : Equiv.Host.lseekEnd Stream.Ext.lseek.call inst.lseek_end
  c_mp_cancel_new_mp_cancel_new : Equiv.Host.cancelNew young wd.names Stream.Ext.mp_cancel_new.call inst.mp_cancel_new
  c_mp_cancel_set_parent_mp_cancel_set_parent : Equiv.Host.cancelSetParent young wd.names Stream.Ext.mp_cancel_set_parent.call inst.mp_cancel_set_parent
  c_mp_strerror_buf : Equiv.Host.strerrorBuf Stream.Ext.mp_strerror_buf.call inst.mp_strerror
  c_open : Equiv.Host.openPath Stream.Ext.«__errno_location».call Stream.Ext.«open».call inst.open
  c_strstr : Equiv.Contract.strstr Stream.Ext.strstr.call
  c_strtol : Equiv.Contract.strtoll rmpv_stream.rmpv_misc.clib.Strtoll.value rmpv_stream.rmpv_misc.clib.Strtoll.consumed Stream.Ext.strtol.call rmpv_stream.rmpv_misc.clib.strtoll
  c_av_aes_alloc : Equiv.Host.aesAlloc blank Stream.Ext.av_aes_alloc.call
  c_av_aes_init : Equiv.Host.aesInit blank ciphers Stream.Ext.av_aes_init.call aes.av_aes_init
  c_getenv : Equiv.Host.getenvWorld Stream.Ext.getenv.call inst.getenv

section
variable {H : Type} {inst : host.Host H} {wd : World} {dicts : Ptr → Dict → Prop} {ents : Ptr → Dict → Nat → Ptr → Prop}
  {young : Ptr → Prop} {blank : Ptr → Prop} {ciphers : Ptr → aes.AvAes → Prop} {Live : H → avio.AvioContext → Bool → I32 → Prop}
variable [Adjacency] [Misc.Ext.strncasecmp] [Stream.Ext.«long(*)(void*,char*,unsigned_long)»] [Stream.Ext.«long(*)(void*,long)»]
  [Stream.Ext.«long(*)(void*)»] [Stream.Ext.«void(*)(void*)»]
  [Stream.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)»] [Stream.Ext.fstat] [Stream.Ext.mp_cancel_get_fd]
  [Stream.Ext.mp_cancel_wait] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.poll] [Stream.Ext.read]
  [Stream.Ext.lseek] [Stream.Ext.write] [Stream.Ext.avio_read_partial] [Stream.Ext.avio_seek] [Stream.Ext.avio_size]
  [Stream.Ext.avio_write] [Stream.Ext.avio_flush] [Stream.Ext.av_aes_crypt] [Stream.Ext.av_aes_alloc]
  [Stream.Ext.av_aes_init] [Stream.Ext.av_dict_free] [Stream.Ext.av_dict_get] [Stream.Ext.av_dict_set]
  [Stream.Ext.av_free] [Stream.Ext.av_opt_get] [Stream.Ext.avio_open2] [Stream.Ext.avio_close] [Stream.Ext.close]
  [Stream.Ext.«__errno_location»] [Stream.Ext.fcntl] [Stream.Ext.fstatfs] [Stream.Ext.getenv] [Stream.Ext.m_option_parse]
  [Stream.Ext.mp_cancel_new] [Stream.Ext.mp_cancel_set_cb] [Stream.Ext.mp_cancel_set_parent]
  [Stream.Ext.mp_get_config_group] [Stream.Ext.mp_get_user_path] [Stream.Ext.mp_get_lavf_demuxers]
  [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg_set_max_level]
  [Stream.Ext.mp_strerror_buf] [Stream.Ext.mp_streamcb_lookup] [Stream.Ext.«open»] [Stream.Ext.snprintf]
  [Stream.Ext.strncasecmp] [Stream.Ext.strstr] [Stream.Ext.strtol] [Stream.Ext.ta_asprintf]
  [Stream.Ext.ta_talloc_asprintf_append] [Stream.Ext.ta_talloc_asprintf_append_buffer]
  [Stream.Ext.«char**(*)(void)»] [Stream.Ext.«int(*)(struct_stream*)»]
  [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.«int(*)(struct_stream*,void*,int)»]
  [Stream.Ext.«int(*)(struct_stream*,long)»] [Stream.Ext.«long(*)(struct_stream*)»]
  [Stream.Ext.«void(*)(struct_stream*)»]

/-- The `close` functions, with fuel for `n` calls inside one another. -/
def closesAt (n : Nat) : Closes := fun f s => closeFns free_stream.cyc f n s

theorem closesAt_le (n : Nat) (f : backend.CloseFn) (s : Ptr) : FuelLe (closesAt n f s) (closesAt (n + 1) f s) :=
  closeFns_mono (cyc_le (by rfl) (fun _ => rfl)) f s n

/-- mpv's own opens, whose streams are read and closed by mpv's own functions. -/
def opAt (n : Nat) : OpFns := op io closesAt n

theorem opAt_le (n : Nat) : OpLe (opAt n) (opAt (n + 1)) := op_le io_le closesAt_le n

/-- The opens `x`, undefined where they run out of fuel. -/
def endOp (x : OpFns) : OpFns := ⟨fun f s => ending (x.opens f s), fun f s a => ending (x.opens2 f s a)⟩

theorem endOp_le (x : OpFns) : OpLe x (endOp x) := ⟨fun _ _ => FuelLe.ending _, fun _ _ _ => FuelLe.ending _⟩

/-- They take no notice of the fuel they are called with. -/
def endOpens (x : OpFns) : OpenFns := fun f _ => (endOp x).opens f
def endOpens2 (x : OpFns) : Open2Fns := fun f _ => (endOp x).opens2 f

/-- A run of `x` does with a new stream what the port does, or runs out of fuel. -/
structure OpEnds (wd : World) (inst : host.Host H) (x : OpFns) : Prop where
  opens : ∀ f, f ≠ .Null → ∀ (K : Nat → Prop) (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream),
    Newborn Stream.Statics.init wd K m b c ip gp v →
    EndsAs (fun r m' y => y.1 = i32 r ∧ OpenLeft Stream.Statics.init wd K [] m b c ip gp v r m' y.2.2)
      (x.opens f (.obj b 0)) m (backend.call_open inst h f v)
  opens2 : ∀ f, f ≠ .Null → ∀ (K : Nat → Prop) (G : List Nat) (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr)
    (v : stream_h.Stream) (ap : Ptr) (a : stream_h.StreamOpenArgs), Newborn Stream.Statics.init wd K m b c ip gp v →
    ArgsAt wd K G m b ap a → SpecialFits f a →
    EndsAs (fun r m' y => y.1 = i32 r ∧ ArgsBack a y.2.2.2 ∧ OpenLeft Stream.Statics.init wd K G m b c ip gp v r m' y.2.2.1)
      (x.opens2 f (.obj b 0) ap) m (backend.call_open2 inst h f v a)

omit [Adjacency] in
theorem OpEnds.all {x : OpFns} (h : OpEnds wd inst x) : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x) where
  opens f hf K m h' b c ip gp v hn := (h.opens f hf K m h' b c ip gp v hn).ending
  opens2 f hf K G m h' b c ip gp v ap a hn ha hs := (h.opens2 f hf K G m h' b c ip gp v ap a hn ha hs).ending
  mono _ _ _ := FuelLe.refl _
  mono2 _ _ _ _ := FuelLe.refl _

theorem ArgsBack.of_eq {a a' : stream_h.StreamOpenArgs} (h : a' = a) : ArgsBack a a' := by
  subst h; exact ⟨rfl, .inr rfl⟩

/-! ## Each open, over opens that agree where they end -/

attribute [local instance] fileWrite lavfWrite

set_option maxHeartbeats 1000000 in
theorem null_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .NullOpenS) (fun h v => backend.call_open inst h .NullOpenS v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact Equal.wrap (open_s wd.names wd.cbs wd.keys K m b c ip gp v hn) fun _ _ y hy => ⟨_, rfl, hy⟩

set_option maxHeartbeats 1000000 in
theorem cb_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .CbOpenCb) (fun h v => backend.call_open inst h .CbOpenCb v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact open_cb H inst h wd.names wd.cbs wd.keys young hc.null K m b c ip gp v hn hc.c_mp_cancel_new_mp_cancel_new_child hc.c_mp_cancel_set_cb hc.c_mp_cancel_set_parent_mp_cancel_new_child hc.io.mp_msg hc.c_mp_streamcb_lookup hc.io.seek_fn

set_option maxHeartbeats 1000000 in
theorem mpv_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .MpvOpenMpv) (fun h v => backend.call_open inst h .MpvOpenMpv v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact Equal.wrap (open_mpv wd.names wd.cbs wd.keys K m b c ip gp v hn) fun _ _ y hy => ⟨_, rfl, hy⟩

set_option maxHeartbeats 1000000 in
theorem avdevice_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .AvdeviceOpenF) (fun h v => backend.call_open inst h .AvdeviceOpenF v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact Equal.wrap (stream_avdevice_open_f wd.names wd.cbs wd.keys K m b c ip gp v hn) fun _ _ y hy => ⟨_, rfl, hy⟩

set_option maxHeartbeats 1000000 in
theorem mf_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .MfStreamOpen) (fun h v => backend.call_open inst h .MfStreamOpen v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact Equal.wrap (mf_stream_open wd.names wd.cbs wd.keys K m b c ip gp v hn) fun _ _ y hy => ⟨_, rfl, hy⟩

set_option maxHeartbeats 1000000 in
theorem edl_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .EdlSOpen) (fun h v => backend.call_open inst h .EdlSOpen v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact Equal.wrap (s_open wd.names wd.cbs wd.keys K m b c ip gp v hn) fun _ _ y hy => ⟨_, rfl, hy⟩

set_option maxHeartbeats 1000000 in
theorem lavf_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec1 Stream.Statics.init wd K (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens .LavfOpenF) (fun h v => backend.call_open inst h .LavfOpenF v) := by
  intro m h b c ip gp v hn
  beta_reduce
  rw [backend.call_open]
  exact stream_lavf_open_f H inst h dicts ents wd.names wd.cbs wd.keys hc.names_kept hc.global_log hc.null_log hc.free hc.ring (endOpens x) (endOpens2 x) ho ioFill (fun K d => (io_all _ hc.io K d).fill) ioSize (fun K d => (io_all _ hc.io K d).size.size inst) K m b c ip gp v hn hc.no_opts hc.doubles (fun h h' => hc.lines h h' _) (fun h h' => hc.path h h' _) Live hc.live hc.texts hc.c_av_free hc.c_close hc.c_avio_close hc.c_mp_get_lavf_demuxers hc.c_mp_get_lavf_protocols hc.c_av_dict_free hc.c_av_dict_get hc.c_av_dict_set hc.c_av_opt_get hc.c_avio_open2 hc.io.mp_cancel_test hc.c_mp_get_config_group_get_stream_opts hc.c_mp_get_config_group_get_access_references hc.c_mp_get_config_group_get_network_opts hc.c_mp_get_config_group_get_stream_lavf_avopts hc.c_mp_get_user_path hc.c_mp_log_new hc.io.mp_msg hc.c_mp_msg_set_max_level hc.c_snprintf hc.c_strncasecmp hc.c_ta_asprintf hc.c_ta_talloc_asprintf_append hc.c_ta_talloc_asprintf_append_buffer hc.c_close_fn

set_option maxHeartbeats 1000000 in
theorem memory_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .MemoryOpen2) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .MemoryOpen2) (fun h v a => backend.call_open2 inst h .MemoryOpen2 v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact (stream_memory_open2 H inst h wd K m b c ip gp v hn ap a G ha (hs.1 rfl) hc.io.mp_msg).weaken fun _ _ _ hy => ⟨hy.1, .of_eq hy.2.1, hy.2.2⟩

set_option maxHeartbeats 1000000 in
theorem concat_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .ConcatOpen2) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .ConcatOpen2) (fun h v a => backend.call_open2 inst h .ConcatOpen2 v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact stream_concat_open2 H inst h wd.names wd.cbs wd.keys ioSize (fun K d => (io_all _ hc.io K d).size.still inst) K m b c ip gp v hn ap a G ha (hs.2.1 rfl) hc.io.mp_msg

set_option maxHeartbeats 1000000 in
theorem slice_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .SliceOpen2) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .SliceOpen2) (fun h v a => backend.call_open2 inst h .SliceOpen2 v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact (stream_slice_open2 H inst h wd.names wd.cbs wd.keys hc.names_kept hc.global_log hc.null_log hc.free hc.ring (endOpens x) (endOpens2 x) ho ioFill (fun K d => (io_all _ hc.io K d).fill) ioSize (fun K d => (io_all _ hc.io K d).size.size inst) ioSeek (fun K d => (io_all _ hc.io K d).seek) K m b c ip gp v hn ap a G ha (hs.2.2 (.inl rfl)) hc.c_av_free.1 hc.c_close hc.c_avio_close hc.c_mp_get_lavf_demuxers hc.c_mp_get_lavf_protocols hc.c_m_option_parse hc.io.mp_cancel_test hc.c_mp_get_config_group_get_stream_opts hc.c_mp_get_config_group_get_access_references hc.c_mp_log_new hc.io.mp_msg hc.c_mp_msg_set_max_level hc.c_strncasecmp hc.c_close_fn).weaken fun _ _ _ hy => ⟨hy.1, .of_eq hy.2.1, hy.2.2⟩

set_option maxHeartbeats 1000000 in
theorem file_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .FileOpenF) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .FileOpenF) (fun h v a => backend.call_open2 inst h .FileOpenF v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact (stream_file_open_f H inst h wd.names wd.cbs wd.keys young hc.null K m b c ip gp v hn ap a G ha hc.c___errno_location hc.c_strncasecmp_misc hc.c_fcntl_fcntl_getfd hc.c_fcntl_fcntl_getfl hc.c_fcntl_fcntl_setfl hc.io.fstat hc.c_fstatfs hc.io.lseek hc.c_lseek_lseek_end hc.c_mp_cancel_new_mp_cancel_new hc.c_mp_cancel_set_parent_mp_cancel_set_parent hc.io.mp_msg hc.c_mp_strerror_buf hc.c_open hc.c_strstr hc.c_strtol).weaken fun _ _ _ hy => ⟨hy.1, .of_eq hy.2.1, hy.2.2⟩

set_option maxHeartbeats 1000000 in
theorem aesCtr_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .AesCtrOpen2) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .AesCtrOpen2) (fun h v a => backend.call_open2 inst h .AesCtrOpen2 v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact (stream_aes_ctr_open2 H inst h wd.names wd.cbs wd.keys hc.names_kept hc.global_log hc.null_log hc.free hc.ring (endOpens x) (endOpens2 x) ho ioFill ioSize ioSeek blank ciphers hc.ciphers_kept K m b c ip gp v hn ap a G ha (hs.2.2 (.inr rfl)) hc.c_av_free.1 hc.c_close hc.c_avio_close hc.c_mp_get_lavf_demuxers hc.c_mp_get_lavf_protocols hc.c_av_aes_alloc hc.c_av_aes_init hc.io.mp_cancel_test hc.c_mp_get_config_group_get_stream_opts hc.c_mp_get_config_group_get_access_references hc.c_mp_log_new hc.io.mp_msg hc.c_mp_msg_set_max_level hc.c_strncasecmp hc.c_close_fn).weaken fun _ _ _ hy => ⟨hy.1, .of_eq hy.2.1, hy.2.2⟩

set_option maxHeartbeats 1000000 in
theorem env_opens (hc : OpHost wd inst dicts ents young blank ciphers Live) {x : OpFns} (ho : AllOpen Stream.Statics.init wd inst (endOpens x) (endOpens2 x)) (K : Nat → Prop) :
    OpenSpec Stream.Statics.init wd K (SpecialFits .EnvOpen2) (fun n => (opOver n (io n) (closesAt n) (endOp x)).opens2 .EnvOpen2) (fun h v a => backend.call_open2 inst h .EnvOpen2 v a) := by
  intro G m h b c ip gp v ap a hn ha hs
  beta_reduce
  rw [backend.call_open2]
  exact (stream_env_open2 H inst h wd K m b c ip gp v hn ap a G ha hc.getenv_small hc.c_getenv hc.io.mp_msg).weaken fun _ _ _ hy => ⟨hy.1, .of_eq hy.2.1, hy.2.2⟩

/-! ## The induction -/

/-- More fuel for opens that call the same opens changes no run. -/
theorem over_le (x : OpFns) (n : Nat) : OpLe (opOver n (io n) (closesAt n) x) (opOver (n + 1) (io (n + 1)) (closesAt (n + 1)) x) :=
  opOver_le n (io_le n).fill (io_le n).seek (io_le n).size (closesAt_le n) (fun _ _ => FuelLe.refl _) (fun _ _ _ => FuelLe.refl _)

theorem step_le (n : Nat) : OpLe (opAt (n + 1)) (opOver (n + 1) (io (n + 1)) (closesAt (n + 1)) (endOp (opAt n))) :=
  opOver_le n (io_le n).fill (io_le n).seek (io_le n).size (closesAt_le n) (endOp_le _).opens (endOp_le _).opens2

/-- mpv's own opens do what the port's do, where they end. -/
theorem op_ends (hc : OpHost wd inst dicts ents young blank ciphers Live) : ∀ n, OpEnds wd inst (opAt n)
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ => .inl rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .inl rfl⟩
  | n + 1 => by
    have ho := (op_ends hc n).all
    have h1 : ∀ f, f ≠ .Null → ∀ K, OpenSpec1 Stream.Statics.init wd K
        (fun n' => (opOver n' (io n') (closesAt n') (endOp (opAt n))).opens f) (fun h v => backend.call_open inst h f v)
      | .Null, h => absurd rfl h
      | .NullOpenS, _ => null_opens hc ho
      | .CbOpenCb, _ => cb_opens hc ho
      | .MpvOpenMpv, _ => mpv_opens hc ho
      | .AvdeviceOpenF, _ => avdevice_opens hc ho
      | .MfStreamOpen, _ => mf_opens hc ho
      | .EdlSOpen, _ => edl_opens hc ho
      | .LavfOpenF, _ => lavf_opens hc ho
    have h2 : ∀ f, f ≠ .Null → ∀ K, OpenSpec Stream.Statics.init wd K (SpecialFits f)
        (fun n' => (opOver n' (io n') (closesAt n') (endOp (opAt n))).opens2 f) (fun h v a => backend.call_open2 inst h f v a)
      | .Null, h => absurd rfl h
      | .MemoryOpen2, _ => memory_opens hc ho
      | .ConcatOpen2, _ => concat_opens hc ho
      | .SliceOpen2, _ => slice_opens hc ho
      | .FileOpenF, _ => file_opens hc ho
      | .AesCtrOpen2, _ => aesCtr_opens hc ho
      | .EnvOpen2, _ => env_opens hc ho
    exact ⟨fun f hf K m h b c ip gp v hn => EndsAs.of_le (h1 f hf K m h b c ip gp v hn) (fun k => (over_le _ k).opens f _) ((step_le n).opens f _),
      fun f hf K G m h b c ip gp v ap a hn ha hs => EndsAs.of_le (h2 f hf K G m h b c ip gp v ap a hn ha hs)
        (fun k => (over_le _ k).opens2 f _ _) ((step_le n).opens2 f _ _)⟩

/-! ## The opens, for the closed theorems -/

/-- mpv's `open` functions, by their fuel. -/
@[reducible] def mpvOpens : OpenFns := fun f n => (opAt n).opens f
/-- And its `open2` functions. -/
@[reducible] def mpvOpens2 : Open2Fns := fun f n => (opAt n).opens2 f
/-- And its `close` functions. -/
@[reducible] def mpvCloses : CloseFns := closeFns free_stream.cyc

theorem mpvCloses_mono (f : backend.CloseFn) (s : Ptr) : FuelMono fun n => mpvCloses f n s := fun n => closesAt_le n f s

/-- A function `F` that opens, reads and closes streams through what it is handed does what the port's does where its run ends, with
mpv's own functions behind the pointers. `h` is its theorem over any opens that do what the port's do. -/
theorem op_closed {α β : Type} (hc : OpHost wd inst dicts ents young blank ciphers Live) {R : α → Mem → β → Prop} {m : Mem} {r : Aeneas.Std.Result β}
    (F : IoFns → Closes → OpFns → Nat → M α)
    (hF : ∀ (n : Nat) (x x' : IoFns) (k k' : Closes) (c c' : OpFns), IoLe x x' → (∀ f s, FuelLe (k f s) (k' f s)) → OpLe c c' →
      FuelLe (F x k c n) (F x' k' c' (n + 1)))
    (h : ∀ c1 c2, AllOpen Stream.Statics.init wd inst c1 c2 →
      RunsAs (fun n => F (io n) (closesAt n) ⟨fun f => c1 f n, fun f => c2 f n⟩ n) (fun n => F (io n) (closesAt n) (opAt n) n) m →
      Equal R (fun n => F (io n) (closesAt n) ⟨fun f => c1 f n, fun f => c2 f n⟩ n) m r)
    (he : RunEnds (fun n => F (io n) (closesAt n) (opAt n) n) m) : Equal R (fun n => F (io n) (closesAt n) (opAt n) n) m r := by
  refine EndsAs.equal (fun n => ?_) (fun n => hF n _ _ _ _ _ _ (io_le n) (closesAt_le n) (opAt_le n)) he
  by_cases hn : (F (io n) (closesAt n) (opAt n) n).run m = .error .outOfFuel
  · exact .inl hn
  have hm : FuelMono fun k => F (io k) (closesAt k) (endOp (opAt n)) k := fun k =>
    hF k _ _ _ _ _ _ (io_le k) (closesAt_le k) ⟨fun _ _ => FuelLe.refl _, fun _ _ _ => FuelLe.refl _⟩
  have hl := hF n _ _ _ _ _ _ (io_le n) (closesAt_le n) (endOp_le (opAt n))
  exact EndsAs.of_le (h _ _ (op_ends hc n).all (RunsAs.of_le hm hl hn)) hm hl

end

end Equiv.StreamGen
