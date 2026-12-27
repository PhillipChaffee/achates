import StreamEquiv.CreateArgs
import StreamEquiv.TreeFuel

/-!
# More fuel changes no run of `stream_create_instance` and its callers

`tree_mono` (`TreeFuel.lean`) takes for each `open` and `close` that the
function is handed what is known of them.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem instance_le [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»] (n : Nat) (sinfo args ret : Ptr)
    (gAesCtrOpen2 gAesCtrOpen2' : Ptr → Ptr → M I32) (hAesCtrOpen2 : ∀ s a, FuelLe (gAesCtrOpen2 s a) (gAesCtrOpen2' s a))
    (xAesCtrClose xAesCtrClose' : Ptr → M Unit) (hAesCtrClose : ∀ s, FuelLe (xAesCtrClose s) (xAesCtrClose' s))
    (gAvdeviceOpenF gAvdeviceOpenF' : Ptr → M I32) (hAvdeviceOpenF : ∀ s, FuelLe (gAvdeviceOpenF s) (gAvdeviceOpenF' s))
    (gCbOpenCb gCbOpenCb' : Ptr → M I32) (hCbOpenCb : ∀ s, FuelLe (gCbOpenCb s) (gCbOpenCb' s))
    (xCbClose xCbClose' : Ptr → M Unit) (hCbClose : ∀ s, FuelLe (xCbClose s) (xCbClose' s))
    (gConcatOpen2 gConcatOpen2' : Ptr → Ptr → M I32) (hConcatOpen2 : ∀ s a, FuelLe (gConcatOpen2 s a) (gConcatOpen2' s a))
    (xConcatClose xConcatClose' : Ptr → M Unit) (hConcatClose : ∀ s, FuelLe (xConcatClose s) (xConcatClose' s))
    (gEdlSOpen gEdlSOpen' : Ptr → M I32) (hEdlSOpen : ∀ s, FuelLe (gEdlSOpen s) (gEdlSOpen' s))
    (gEnvOpen2 gEnvOpen2' : Ptr → Ptr → M I32) (hEnvOpen2 : ∀ s a, FuelLe (gEnvOpen2 s a) (gEnvOpen2' s a))
    (gFileOpenF gFileOpenF' : Ptr → Ptr → M I32) (hFileOpenF : ∀ s a, FuelLe (gFileOpenF s a) (gFileOpenF' s a))
    (xFileClose xFileClose' : Ptr → M Unit) (hFileClose : ∀ s, FuelLe (xFileClose s) (xFileClose' s))
    (xLavfCloseF xLavfCloseF' : Ptr → M Unit) (hLavfCloseF : ∀ s, FuelLe (xLavfCloseF s) (xLavfCloseF' s))
    (gLavfOpenF gLavfOpenF' : Ptr → M I32) (hLavfOpenF : ∀ s, FuelLe (gLavfOpenF s) (gLavfOpenF' s))
    (gMemoryOpen2 gMemoryOpen2' : Ptr → Ptr → M I32) (hMemoryOpen2 : ∀ s a, FuelLe (gMemoryOpen2 s a) (gMemoryOpen2' s a))
    (gMfStreamOpen gMfStreamOpen' : Ptr → M I32) (hMfStreamOpen : ∀ s, FuelLe (gMfStreamOpen s) (gMfStreamOpen' s))
    (gMpvOpenMpv gMpvOpenMpv' : Ptr → M I32) (hMpvOpenMpv : ∀ s, FuelLe (gMpvOpenMpv s) (gMpvOpenMpv' s))
    (gNullOpenS gNullOpenS' : Ptr → M I32) (hNullOpenS : ∀ s, FuelLe (gNullOpenS s) (gNullOpenS' s))
    (gSliceOpen2 gSliceOpen2' : Ptr → Ptr → M I32) (hSliceOpen2 : ∀ s a, FuelLe (gSliceOpen2 s a) (gSliceOpen2' s a))
    (xSliceClose xSliceClose' : Ptr → M Unit) (hSliceClose : ∀ s, FuelLe (xSliceClose s) (xSliceClose' s)) :
    FuelLe (@Stream.Stream.Stream_c.stream_create_instance _ ⟨gAesCtrOpen2⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨xAesCtrClose⟩ ⟨gAvdeviceOpenF⟩ ⟨gCbOpenCb⟩ ⟨xCbClose⟩ ⟨gConcatOpen2⟩ ⟨xConcatClose⟩ ⟨gEdlSOpen⟩ ⟨gEnvOpen2⟩ ⟨gFileOpenF⟩ ⟨xFileClose⟩ ⟨xLavfCloseF⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols n⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols n⟩ ⟨gLavfOpenF⟩ ⟨gMemoryOpen2⟩ ⟨gMfStreamOpen⟩ ⟨gMpvOpenMpv⟩ ⟨gNullOpenS⟩ ⟨gSliceOpen2⟩ ⟨xSliceClose⟩ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩ _ _ n sinfo args ret)
      (@Stream.Stream.Stream_c.stream_create_instance _ ⟨gAesCtrOpen2'⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨xAesCtrClose'⟩ ⟨gAvdeviceOpenF'⟩ ⟨gCbOpenCb'⟩ ⟨xCbClose'⟩ ⟨gConcatOpen2'⟩ ⟨xConcatClose'⟩ ⟨gEdlSOpen'⟩ ⟨gEnvOpen2'⟩ ⟨gFileOpenF'⟩ ⟨xFileClose'⟩ ⟨xLavfCloseF'⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols (n + 1)⟩ ⟨gLavfOpenF'⟩ ⟨gMemoryOpen2'⟩ ⟨gMfStreamOpen'⟩ ⟨gMpvOpenMpv'⟩ ⟨gNullOpenS'⟩ ⟨gSliceOpen2'⟩ ⟨xSliceClose'⟩ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 (n + 1)⟩ _ _ (n + 1) sinfo args ret) := by
  tree_fuel

/-- More fuel changes no run of `stream_create_instance`. -/
theorem instance_mono {H : Type} {init : M Unit} {wd : World} {inst : host.Host H} {c1 : OpenFns} {c2 : Open2Fns} {c3 : CloseFns}
    (h_open : AllOpen init wd inst c1 c2) (h_close : ∀ f s, FuelMono fun n => c3 f n s) [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»]
    (sinfo args ret : Ptr) :
    FuelMono fun fuel => @Stream.Stream.Stream_c.stream_create_instance _ ⟨c2 .AesCtrOpen2 fuel⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor fuel⟩ ⟨c3 .AesCtrClose fuel⟩ ⟨c1 .AvdeviceOpenF fuel⟩ ⟨c1 .CbOpenCb fuel⟩ ⟨c3 .CbClose fuel⟩ ⟨c2 .ConcatOpen2 fuel⟩ ⟨c3 .ConcatClose fuel⟩ ⟨c1 .EdlSOpen fuel⟩ ⟨c2 .EnvOpen2 fuel⟩ ⟨c2 .FileOpenF fuel⟩ ⟨c3 .FileClose fuel⟩ ⟨c3 .LavfCloseF fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols fuel⟩ ⟨c1 .LavfOpenF fuel⟩ ⟨c2 .MemoryOpen2 fuel⟩ ⟨c1 .MfStreamOpen fuel⟩ ⟨c1 .MpvOpenMpv fuel⟩ ⟨c1 .NullOpenS fuel⟩ ⟨c2 .SliceOpen2 fuel⟩ ⟨c3 .SliceClose fuel⟩ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ _ _ fuel sinfo args ret := fun n =>
  instance_le n sinfo args ret _ _ (fun s a => (h_open.mono2 .AesCtrOpen2 s a) n) _ _ (fun s => (h_close .AesCtrClose s) n) _ _ (fun s => (h_open.mono .AvdeviceOpenF s) n) _ _ (fun s => (h_open.mono .CbOpenCb s) n) _ _ (fun s => (h_close .CbClose s) n) _ _ (fun s a => (h_open.mono2 .ConcatOpen2 s a) n) _ _ (fun s => (h_close .ConcatClose s) n) _ _ (fun s => (h_open.mono .EdlSOpen s) n) _ _ (fun s a => (h_open.mono2 .EnvOpen2 s a) n) _ _ (fun s a => (h_open.mono2 .FileOpenF s a) n) _ _ (fun s => (h_close .FileClose s) n) _ _ (fun s => (h_close .LavfCloseF s) n) _ _ (fun s => (h_open.mono .LavfOpenF s) n) _ _ (fun s a => (h_open.mono2 .MemoryOpen2 s a) n) _ _ (fun s => (h_open.mono .MfStreamOpen s) n) _ _ (fun s => (h_open.mono .MpvOpenMpv s) n) _ _ (fun s => (h_open.mono .NullOpenS s) n) _ _ (fun s a => (h_open.mono2 .SliceOpen2 s a) n) _ _ (fun s => (h_close .SliceClose s) n)

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem with_le [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»] (n : Nat) (args ret : Ptr)
    (gAesCtrOpen2 gAesCtrOpen2' : Ptr → Ptr → M I32) (hAesCtrOpen2 : ∀ s a, FuelLe (gAesCtrOpen2 s a) (gAesCtrOpen2' s a))
    (xAesCtrClose xAesCtrClose' : Ptr → M Unit) (hAesCtrClose : ∀ s, FuelLe (xAesCtrClose s) (xAesCtrClose' s))
    (gAvdeviceOpenF gAvdeviceOpenF' : Ptr → M I32) (hAvdeviceOpenF : ∀ s, FuelLe (gAvdeviceOpenF s) (gAvdeviceOpenF' s))
    (gCbOpenCb gCbOpenCb' : Ptr → M I32) (hCbOpenCb : ∀ s, FuelLe (gCbOpenCb s) (gCbOpenCb' s))
    (xCbClose xCbClose' : Ptr → M Unit) (hCbClose : ∀ s, FuelLe (xCbClose s) (xCbClose' s))
    (gConcatOpen2 gConcatOpen2' : Ptr → Ptr → M I32) (hConcatOpen2 : ∀ s a, FuelLe (gConcatOpen2 s a) (gConcatOpen2' s a))
    (xConcatClose xConcatClose' : Ptr → M Unit) (hConcatClose : ∀ s, FuelLe (xConcatClose s) (xConcatClose' s))
    (gEdlSOpen gEdlSOpen' : Ptr → M I32) (hEdlSOpen : ∀ s, FuelLe (gEdlSOpen s) (gEdlSOpen' s))
    (gEnvOpen2 gEnvOpen2' : Ptr → Ptr → M I32) (hEnvOpen2 : ∀ s a, FuelLe (gEnvOpen2 s a) (gEnvOpen2' s a))
    (gFileOpenF gFileOpenF' : Ptr → Ptr → M I32) (hFileOpenF : ∀ s a, FuelLe (gFileOpenF s a) (gFileOpenF' s a))
    (xFileClose xFileClose' : Ptr → M Unit) (hFileClose : ∀ s, FuelLe (xFileClose s) (xFileClose' s))
    (xLavfCloseF xLavfCloseF' : Ptr → M Unit) (hLavfCloseF : ∀ s, FuelLe (xLavfCloseF s) (xLavfCloseF' s))
    (gLavfOpenF gLavfOpenF' : Ptr → M I32) (hLavfOpenF : ∀ s, FuelLe (gLavfOpenF s) (gLavfOpenF' s))
    (gMemoryOpen2 gMemoryOpen2' : Ptr → Ptr → M I32) (hMemoryOpen2 : ∀ s a, FuelLe (gMemoryOpen2 s a) (gMemoryOpen2' s a))
    (gMfStreamOpen gMfStreamOpen' : Ptr → M I32) (hMfStreamOpen : ∀ s, FuelLe (gMfStreamOpen s) (gMfStreamOpen' s))
    (gMpvOpenMpv gMpvOpenMpv' : Ptr → M I32) (hMpvOpenMpv : ∀ s, FuelLe (gMpvOpenMpv s) (gMpvOpenMpv' s))
    (gNullOpenS gNullOpenS' : Ptr → M I32) (hNullOpenS : ∀ s, FuelLe (gNullOpenS s) (gNullOpenS' s))
    (gSliceOpen2 gSliceOpen2' : Ptr → Ptr → M I32) (hSliceOpen2 : ∀ s a, FuelLe (gSliceOpen2 s a) (gSliceOpen2' s a))
    (xSliceClose xSliceClose' : Ptr → M Unit) (hSliceClose : ∀ s, FuelLe (xSliceClose s) (xSliceClose' s)) :
    FuelLe (@Stream.Stream.Stream_c.stream_create_with_args _ ⟨gAesCtrOpen2⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨xAesCtrClose⟩ ⟨gAvdeviceOpenF⟩ ⟨gCbOpenCb⟩ ⟨xCbClose⟩ ⟨gConcatOpen2⟩ ⟨xConcatClose⟩ ⟨gEdlSOpen⟩ ⟨gEnvOpen2⟩ ⟨gFileOpenF⟩ ⟨xFileClose⟩ ⟨xLavfCloseF⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols n⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols n⟩ ⟨gLavfOpenF⟩ ⟨gMemoryOpen2⟩ ⟨gMfStreamOpen⟩ ⟨gMpvOpenMpv⟩ ⟨gNullOpenS⟩ ⟨gSliceOpen2⟩ ⟨xSliceClose⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩ _ _ n args ret)
      (@Stream.Stream.Stream_c.stream_create_with_args _ ⟨gAesCtrOpen2'⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨xAesCtrClose'⟩ ⟨gAvdeviceOpenF'⟩ ⟨gCbOpenCb'⟩ ⟨xCbClose'⟩ ⟨gConcatOpen2'⟩ ⟨xConcatClose'⟩ ⟨gEdlSOpen'⟩ ⟨gEnvOpen2'⟩ ⟨gFileOpenF'⟩ ⟨xFileClose'⟩ ⟨xLavfCloseF'⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols (n + 1)⟩ ⟨gLavfOpenF'⟩ ⟨gMemoryOpen2'⟩ ⟨gMfStreamOpen'⟩ ⟨gMpvOpenMpv'⟩ ⟨gNullOpenS'⟩ ⟨gSliceOpen2'⟩ ⟨xSliceClose'⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 (n + 1)⟩ _ _ (n + 1) args ret) := by
  tree_fuel

/-- More fuel changes no run of `stream_create_with_args`. -/
theorem with_mono {H : Type} {init : M Unit} {wd : World} {inst : host.Host H} {c1 : OpenFns} {c2 : Open2Fns} {c3 : CloseFns}
    (h_open : AllOpen init wd inst c1 c2) (h_close : ∀ f s, FuelMono fun n => c3 f n s) [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»]
    (args ret : Ptr) :
    FuelMono fun fuel => @Stream.Stream.Stream_c.stream_create_with_args _ ⟨c2 .AesCtrOpen2 fuel⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor fuel⟩ ⟨c3 .AesCtrClose fuel⟩ ⟨c1 .AvdeviceOpenF fuel⟩ ⟨c1 .CbOpenCb fuel⟩ ⟨c3 .CbClose fuel⟩ ⟨c2 .ConcatOpen2 fuel⟩ ⟨c3 .ConcatClose fuel⟩ ⟨c1 .EdlSOpen fuel⟩ ⟨c2 .EnvOpen2 fuel⟩ ⟨c2 .FileOpenF fuel⟩ ⟨c3 .FileClose fuel⟩ ⟨c3 .LavfCloseF fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols fuel⟩ ⟨c1 .LavfOpenF fuel⟩ ⟨c2 .MemoryOpen2 fuel⟩ ⟨c1 .MfStreamOpen fuel⟩ ⟨c1 .MpvOpenMpv fuel⟩ ⟨c1 .NullOpenS fuel⟩ ⟨c2 .SliceOpen2 fuel⟩ ⟨c3 .SliceClose fuel⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ _ _ fuel args ret := fun n =>
  with_le n args ret _ _ (fun s a => (h_open.mono2 .AesCtrOpen2 s a) n) _ _ (fun s => (h_close .AesCtrClose s) n) _ _ (fun s => (h_open.mono .AvdeviceOpenF s) n) _ _ (fun s => (h_open.mono .CbOpenCb s) n) _ _ (fun s => (h_close .CbClose s) n) _ _ (fun s a => (h_open.mono2 .ConcatOpen2 s a) n) _ _ (fun s => (h_close .ConcatClose s) n) _ _ (fun s => (h_open.mono .EdlSOpen s) n) _ _ (fun s a => (h_open.mono2 .EnvOpen2 s a) n) _ _ (fun s a => (h_open.mono2 .FileOpenF s a) n) _ _ (fun s => (h_close .FileClose s) n) _ _ (fun s => (h_close .LavfCloseF s) n) _ _ (fun s => (h_open.mono .LavfOpenF s) n) _ _ (fun s a => (h_open.mono2 .MemoryOpen2 s a) n) _ _ (fun s => (h_open.mono .MfStreamOpen s) n) _ _ (fun s => (h_open.mono .MpvOpenMpv s) n) _ _ (fun s => (h_open.mono .NullOpenS s) n) _ _ (fun s a => (h_open.mono2 .SliceOpen2 s a) n) _ _ (fun s => (h_close .SliceClose s) n)

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem url_le [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»] (n : Nat) (url : Ptr) (flags : I32) (c g : Ptr)
    (gAesCtrOpen2 gAesCtrOpen2' : Ptr → Ptr → M I32) (hAesCtrOpen2 : ∀ s a, FuelLe (gAesCtrOpen2 s a) (gAesCtrOpen2' s a))
    (xAesCtrClose xAesCtrClose' : Ptr → M Unit) (hAesCtrClose : ∀ s, FuelLe (xAesCtrClose s) (xAesCtrClose' s))
    (gAvdeviceOpenF gAvdeviceOpenF' : Ptr → M I32) (hAvdeviceOpenF : ∀ s, FuelLe (gAvdeviceOpenF s) (gAvdeviceOpenF' s))
    (gCbOpenCb gCbOpenCb' : Ptr → M I32) (hCbOpenCb : ∀ s, FuelLe (gCbOpenCb s) (gCbOpenCb' s))
    (xCbClose xCbClose' : Ptr → M Unit) (hCbClose : ∀ s, FuelLe (xCbClose s) (xCbClose' s))
    (gConcatOpen2 gConcatOpen2' : Ptr → Ptr → M I32) (hConcatOpen2 : ∀ s a, FuelLe (gConcatOpen2 s a) (gConcatOpen2' s a))
    (xConcatClose xConcatClose' : Ptr → M Unit) (hConcatClose : ∀ s, FuelLe (xConcatClose s) (xConcatClose' s))
    (gEdlSOpen gEdlSOpen' : Ptr → M I32) (hEdlSOpen : ∀ s, FuelLe (gEdlSOpen s) (gEdlSOpen' s))
    (gEnvOpen2 gEnvOpen2' : Ptr → Ptr → M I32) (hEnvOpen2 : ∀ s a, FuelLe (gEnvOpen2 s a) (gEnvOpen2' s a))
    (gFileOpenF gFileOpenF' : Ptr → Ptr → M I32) (hFileOpenF : ∀ s a, FuelLe (gFileOpenF s a) (gFileOpenF' s a))
    (xFileClose xFileClose' : Ptr → M Unit) (hFileClose : ∀ s, FuelLe (xFileClose s) (xFileClose' s))
    (xLavfCloseF xLavfCloseF' : Ptr → M Unit) (hLavfCloseF : ∀ s, FuelLe (xLavfCloseF s) (xLavfCloseF' s))
    (gLavfOpenF gLavfOpenF' : Ptr → M I32) (hLavfOpenF : ∀ s, FuelLe (gLavfOpenF s) (gLavfOpenF' s))
    (gMemoryOpen2 gMemoryOpen2' : Ptr → Ptr → M I32) (hMemoryOpen2 : ∀ s a, FuelLe (gMemoryOpen2 s a) (gMemoryOpen2' s a))
    (gMfStreamOpen gMfStreamOpen' : Ptr → M I32) (hMfStreamOpen : ∀ s, FuelLe (gMfStreamOpen s) (gMfStreamOpen' s))
    (gMpvOpenMpv gMpvOpenMpv' : Ptr → M I32) (hMpvOpenMpv : ∀ s, FuelLe (gMpvOpenMpv s) (gMpvOpenMpv' s))
    (gNullOpenS gNullOpenS' : Ptr → M I32) (hNullOpenS : ∀ s, FuelLe (gNullOpenS s) (gNullOpenS' s))
    (gSliceOpen2 gSliceOpen2' : Ptr → Ptr → M I32) (hSliceOpen2 : ∀ s a, FuelLe (gSliceOpen2 s a) (gSliceOpen2' s a))
    (xSliceClose xSliceClose' : Ptr → M Unit) (hSliceClose : ∀ s, FuelLe (xSliceClose s) (xSliceClose' s)) :
    FuelLe (@Stream.Stream.Stream_c.stream_create _ ⟨gAesCtrOpen2⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨xAesCtrClose⟩ ⟨gAvdeviceOpenF⟩ ⟨gCbOpenCb⟩ ⟨xCbClose⟩ ⟨gConcatOpen2⟩ ⟨xConcatClose⟩ ⟨gEdlSOpen⟩ ⟨gEnvOpen2⟩ ⟨gFileOpenF⟩ ⟨xFileClose⟩ ⟨xLavfCloseF⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols n⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols n⟩ ⟨gLavfOpenF⟩ ⟨gMemoryOpen2⟩ ⟨gMfStreamOpen⟩ ⟨gMpvOpenMpv⟩ ⟨gNullOpenS⟩ ⟨gSliceOpen2⟩ ⟨xSliceClose⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 n⟩ _ _ n url flags c g)
      (@Stream.Stream.Stream_c.stream_create _ ⟨gAesCtrOpen2'⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨xAesCtrClose'⟩ ⟨gAvdeviceOpenF'⟩ ⟨gCbOpenCb'⟩ ⟨xCbClose'⟩ ⟨gConcatOpen2'⟩ ⟨xConcatClose'⟩ ⟨gEdlSOpen'⟩ ⟨gEnvOpen2'⟩ ⟨gFileOpenF'⟩ ⟨xFileClose'⟩ ⟨xLavfCloseF'⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols (n + 1)⟩ ⟨gLavfOpenF'⟩ ⟨gMemoryOpen2'⟩ ⟨gMfStreamOpen'⟩ ⟨gMpvOpenMpv'⟩ ⟨gNullOpenS'⟩ ⟨gSliceOpen2'⟩ ⟨xSliceClose'⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 (n + 1)⟩ _ _ (n + 1) url flags c g) := by
  tree_fuel

/-- More fuel changes no run of `stream_create`. -/
theorem url_mono {H : Type} {init : M Unit} {wd : World} {inst : host.Host H} {c1 : OpenFns} {c2 : Open2Fns} {c3 : CloseFns}
    (h_open : AllOpen init wd inst c1 c2) (h_close : ∀ f s, FuelMono fun n => c3 f n s) [Adjacency] [Stream.Ext.av_free] [Stream.Ext.mp_get_lavf_demuxers] [Stream.Ext.mp_get_lavf_protocols] [Stream.Ext.«char**(*)(void)»]
    [Stream.Ext.«int(*)(struct_stream*)»] [Stream.Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Stream.Ext.mp_get_config_group]
    [Stream.Ext.mp_log_new] [Stream.Ext.mp_cancel_test] [Stream.Ext.mp_msg] [Stream.Ext.mp_msg_set_max_level] [Stream.Ext.strncasecmp] [Stream.Ext.«void(*)(struct_stream*)»]
    (url : Ptr) (flags : I32) (c g : Ptr) :
    FuelMono fun fuel => @Stream.Stream.Stream_c.stream_create _ ⟨c2 .AesCtrOpen2 fuel⟩ ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor fuel⟩ ⟨c3 .AesCtrClose fuel⟩ ⟨c1 .AvdeviceOpenF fuel⟩ ⟨c1 .CbOpenCb fuel⟩ ⟨c3 .CbClose fuel⟩ ⟨c2 .ConcatOpen2 fuel⟩ ⟨c3 .ConcatClose fuel⟩ ⟨c1 .EdlSOpen fuel⟩ ⟨c2 .EnvOpen2 fuel⟩ ⟨c2 .FileOpenF fuel⟩ ⟨c3 .FileClose fuel⟩ ⟨c3 .LavfCloseF fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_safe_protocols fuel⟩ ⟨Stream.Stream.Stream_lavf_c.get_unsafe_protocols fuel⟩ ⟨c1 .LavfOpenF fuel⟩ ⟨c2 .MemoryOpen2 fuel⟩ ⟨c1 .MfStreamOpen fuel⟩ ⟨c1 .MpvOpenMpv fuel⟩ ⟨c1 .NullOpenS fuel⟩ ⟨c2 .SliceOpen2 fuel⟩ ⟨c3 .SliceClose fuel⟩ _ _ _ _ _ _ _ _ ⟨Misc.Common.Common_c.mp_round_next_power_of_2 fuel⟩ _ _ fuel url flags c g := fun n =>
  url_le n url flags c g _ _ (fun s a => (h_open.mono2 .AesCtrOpen2 s a) n) _ _ (fun s => (h_close .AesCtrClose s) n) _ _ (fun s => (h_open.mono .AvdeviceOpenF s) n) _ _ (fun s => (h_open.mono .CbOpenCb s) n) _ _ (fun s => (h_close .CbClose s) n) _ _ (fun s a => (h_open.mono2 .ConcatOpen2 s a) n) _ _ (fun s => (h_close .ConcatClose s) n) _ _ (fun s => (h_open.mono .EdlSOpen s) n) _ _ (fun s a => (h_open.mono2 .EnvOpen2 s a) n) _ _ (fun s a => (h_open.mono2 .FileOpenF s a) n) _ _ (fun s => (h_close .FileClose s) n) _ _ (fun s => (h_close .LavfCloseF s) n) _ _ (fun s => (h_open.mono .LavfOpenF s) n) _ _ (fun s a => (h_open.mono2 .MemoryOpen2 s a) n) _ _ (fun s => (h_open.mono .MfStreamOpen s) n) _ _ (fun s => (h_open.mono .MpvOpenMpv s) n) _ _ (fun s => (h_open.mono .NullOpenS s) n) _ _ (fun s a => (h_open.mono2 .SliceOpen2 s a) n) _ _ (fun s => (h_close .SliceClose s) n)

end Equiv.StreamGen
