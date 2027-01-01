import Achates
import Common.Statics
import Common.Externals
import Common.Common.Av_common_c
import Common.Common.Msg_c.Part2
import Common.Common.Msg_c.Part4
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Recorder_c

/-- C function `add_stream`, ../.mpv/common/recorder.c:77.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-makes: ta_asprintf and av_packet_alloc, taken as parameters, write only the object they make, as mpv's talloc and FFmpeg document them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def add_stream [Ext.av_codec_get_id] [Ext.av_d2q] [Ext.av_mallocz] [Ext.av_packet_alloc] [Ext.av_reduce] [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] [Ext.avcodec_parameters_alloc] [Ext.avcodec_parameters_copy] [Ext.avcodec_parameters_free] [Ext.avformat_new_stream] [Ext.mp_chmap_to_av_layout] (fuel : Nat) (priv : Ptr) (sh : Ptr) : M I32 := do
  let av_type_1 ← Mem.alloca 4 4
  let ret_2 ← Mem.alloca 4 4
  let avp_3 ← Mem.alloca 8 8
  let rst_4 ← Mem.alloca 8 8
  let cl8 ← Mem.alloca 64 8
  let result : I32 ← (do
    let mut priv_v : Ptr := priv
    let mut sh_v : Ptr := sh
    for _ in Once.mk do
      let t1 : U32 ← Mem.load U32 sh_v
      let t2 : I32 ← Common.Av_common_c.mp_to_av_stream_type fuel (UInt.toS 32 t1)
      Mem.store av_type_1 t2
      Mem.store ret_2 (SInt.ofInt 32 (-1))
      Mem.store avp_3 Ptr.null
      let t3 : I32 ← Mem.load I32 av_type_1
      if (t3 == (SInt.ofInt 32 (-1))) then
        break
      let t4 : Ptr ← Talloc.ta_alloc_size priv_v (64 : U64)
      let t5 : Ptr ← Talloc.ta_dbg_set_loc t4 Statics.str_303
      let t6 : Ptr ← Ta.Ta_h.ta_oom_p fuel t5
      Mem.store rst_4 t6
      let t7 : Ptr ← Mem.load Ptr rst_4
      Mem.undefine cl8 64
      Mem.store cl8 priv_v
      let t9 : Ptr ← Ptr.add cl8 1 8
      Mem.store t9 sh_v
      let t10 : Ptr ← Ptr.add priv_v 1 56
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : Ptr ← Ext.avformat_new_stream.call t11 Ptr.null
      let t13 : Ptr ← Ptr.add cl8 1 16
      Mem.store t13 t12
      let t14 : Ptr ← Ext.av_packet_alloc.call
      let t15 : Ptr ← Ptr.add cl8 1 24
      Mem.store t15 t14
      let t16 : Ptr ← Ptr.add cl8 1 32
      Mem.store t16 (-(Float.ofBits 0x43e0000000000000))
      let t17 : Ptr ← Ptr.add cl8 1 40
      Mem.zero t17 1
      let t18 : Ptr ← Ptr.add cl8 1 41
      Mem.zero t18 1
      let t19 : Ptr ← Ptr.add cl8 1 48
      Mem.zero t19 8
      let t20 : Ptr ← Ptr.add cl8 1 56
      Mem.zero t20 4
      let t21 : Agg ← Mem.loadAgg cl8 64 8
      Mem.storeAgg t7 t21 8
      let t22 : Ptr ← Mem.load Ptr rst_4
      let t23 : Ptr ← Ptr.add t22 1 16
      let t24 : Ptr ← Mem.load Ptr t23
      let mut t28 : Bool := true
      if !(!(t24 != Ptr.null)) then
        let t25 : Ptr ← Mem.load Ptr rst_4
        let t26 : Ptr ← Ptr.add t25 1 24
        let t27 : Ptr ← Mem.load Ptr t26
        t28 := (!(t27 != Ptr.null))
      if t28 then
        break
      let t29 : Ptr ← Ptr.add sh_v 1 16
      let t30 : Ptr ← Mem.load Ptr t29
      let t31 : Ptr ← Common.Av_common_c.mp_codec_params_to_av fuel t30
      Mem.store avp_3 t31
      let t32 : Ptr ← Mem.load Ptr avp_3
      if (!(t32 != Ptr.null)) then
        break
      let t33 : Ptr ← Ptr.add priv_v 1 56
      let t34 : Ptr ← Mem.load Ptr t33
      let t35 : Ptr ← Ptr.add t34 1 16
      let t36 : Ptr ← Mem.load Ptr t35
      let t37 : Ptr ← Ptr.add t36 1 48
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Ptr ← Mem.load Ptr avp_3
      let t40 : Ptr ← Ptr.add t39 1 8
      let t41 : U32 ← Mem.load U32 t40
      let t42 : U32 ← Ext.av_codec_get_id.call t38 t41
      let t43 : Ptr ← Mem.load Ptr avp_3
      let t44 : Ptr ← Ptr.add t43 1 4
      let t45 : U32 ← Mem.load U32 t44
      if (t42 != t45) then
        let t46 : Ptr ← Mem.load Ptr avp_3
        let t47 : Ptr ← Ptr.add t46 1 8
        let t48 : U32 := (SInt.toU 32 (0 : I32))
        Mem.store t47 t48
      let t49 : Ptr ← Ptr.add sh_v 1 16
      let t50 : Ptr ← Mem.load Ptr t49
      let t51 : Ptr ← Ptr.add t50 1 72
      let t52 : Ptr ← Mem.load Ptr t51
      if (!(t52 != Ptr.null)) then
        let t53 : Ptr ← Mem.load Ptr avp_3
        let t54 : Ptr ← Ptr.add t53 1 96
        let t55 : I32 := (16 : I32)
        Mem.store t54 t55
      let t56 : Ptr ← Mem.load Ptr avp_3
      let t57 : Ptr ← Ptr.add t56 1 4
      let t58 : U32 ← Mem.load U32 t57
      if (t58 == (SInt.toU 32 (0 : I32))) then
        break
      let t59 : Ptr ← Mem.load Ptr rst_4
      let t60 : Ptr ← Ptr.add t59 1 16
      let t61 : Ptr ← Mem.load Ptr t60
      let t62 : Ptr ← Ptr.add t61 1 16
      let t63 : Ptr ← Mem.load Ptr t62
      let t64 : Ptr ← Mem.load Ptr avp_3
      let t65 : I32 ← Ext.avcodec_parameters_copy.call t63 t64
      if (decide (t65 < (0 : I32))) then
        break
      let t66 : I32 := (0 : I32)
      Mem.store ret_2 t66
      let t67 : Ptr ← Mem.load Ptr rst_4
      let t68 : Ptr ← Ptr.add t67 1 16
      let t69 : Ptr ← Mem.load Ptr t68
      let t70 : Ptr ← Ptr.add t69 1 32
      let t71 : Ptr ← Ptr.add sh_v 1 16
      let t72 : Ptr ← Mem.load Ptr t71
      let t73 : Agg ← Common.Av_common_c.mp_get_codec_timebase fuel t72
      let t74 : Ptr ← Mem.load Ptr rst_4
      let t75 : Ptr ← Ptr.add t74 1 16
      let t76 : Ptr ← Mem.load Ptr t75
      let t77 : Ptr ← Ptr.add t76 1 32
      if t77 != t70 then unsupported "operands C does not sequence: a call changed what another operand reads"
      Mem.storeAgg t70 t73 4
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let t78 : Ptr ← Ptr.add priv_v 1 32
              let t79 : I32 ← Mem.load I32 t78
              let mut nextidx__5 : U64 := (SInt.toU 64 t79)
              let t80 : Ptr ← Ptr.add priv_v 1 24
              let t81 : Ptr ← Mem.load Ptr t80
              let t82 : U64 ← Talloc.ta_get_size t81
              let t83 : U64 ← UInt.div t82 (8 : U64)
              if (decide (nextidx__5 ≥ t83)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t84 : Ptr ← Ptr.add priv_v 1 24
                    let t85 : Ptr ← Ptr.add priv_v 1 24
                    let t86 : Ptr ← Mem.load Ptr t85
                    let t87 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__5
                    let t88 : U64 ← Talloc.ta_calc_array_size (8 : U64) t87
                    let t89 : Ptr ← Talloc.ta_xrealloc_size priv_v t86 t88
                    let t90 : Ptr ← Talloc.ta_dbg_set_loc t89 Statics.str_304
                    Mem.store t84 t90
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t91 : Ptr ← Ptr.add priv_v 1 24
          let t92 : Ptr ← Mem.load Ptr t91
          let t93 : Ptr ← Ptr.add priv_v 1 32
          let t94 : I32 ← Mem.load I32 t93
          let t95 : Ptr ← Ptr.add t92 8 (SInt.toInt t94)
          let t96 : Ptr ← Mem.load Ptr rst_4
          Mem.store t95 t96
          let t97 : Ptr ← Ptr.add priv_v 1 32
          let t98 : I32 ← Mem.load I32 t97
          let t99 : I32 ← SInt.add t98 1
          Mem.store t97 t99
        if !((0 : I32) != 0) then break
    let t100 : Ptr ← Mem.load Ptr avp_3
    if (t100 != Ptr.null) then
      Ext.avcodec_parameters_free.call avp_3
    let t101 : I32 ← Mem.load I32 ret_2
    return t101
    : M I32)
  Mem.popFrame [av_type_1, ret_2, avp_3, rst_4, cl8]
  pure result

/-- C function `flush_packets`, ../.mpv/common/recorder.c:233.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def flush_packets (fuel : Nat) (priv : Ptr) : M Unit := do
  let mut priv_v : Ptr := priv
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add priv_v 1 32
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Ptr.add priv_v 1 24
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      let mut rst_2 : Ptr := t6
      let mut i_3 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t7 : Ptr ← Ptr.add rst_2 1 56
        let t8 : I32 ← Mem.load I32 t7
        if !(decide (i_3 < t8)) then break
        for _ in Once.mk do
          let t9 : Ptr ← Ptr.add rst_2 1 48
          let t10 : Ptr ← Mem.load Ptr t9
          let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt i_3)
          let t12 : Ptr ← Mem.load Ptr t11
          Talloc.ta_free t12
        let t13 : I32 := i_3
        let t14 : I32 ← SInt.add t13 1
        i_3 := t14
      let t15 : Ptr ← Ptr.add rst_2 1 56
      let t16 : I32 := (0 : I32)
      Mem.store t15 t16
    let t17 : I32 := n_1
    let t18 : I32 ← SInt.add t17 1
    n_1 := t18
  pure ()

/-- C function `mux_packet`, ../.mpv/common/recorder.c:243.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mux_packet [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (rst : Ptr) (pkt : Ptr) : M Unit := do
  let mpkt_2 ← Mem.alloca 128 8
  let new_packet_4 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut rst_v : Ptr := rst
    let mut pkt_v : Ptr := pkt
    let t1 : Ptr ← Mem.load Ptr rst_v
    let mut priv_1 : Ptr := t1
    let t2 : Agg ← Mem.loadAgg pkt_v 128 8
    Mem.storeAgg mpkt_2 t2 8
    let t3 : Ptr ← Ptr.add priv_1 1 48
    let t4 : F64 ← Mem.load F64 t3
    let t5 : Ptr ← Ptr.add priv_1 1 40
    let t6 : F64 ← Mem.load F64 t5
    let mut diff_3 : F64 := (t4 - t6)
    let t7 : F64 ← Mem.load F64 mpkt_2
    let mut t10 : F64 := default
    if (t7 == (-(Float.ofBits 0x43e0000000000000))) then
      let t8 : F64 ← Mem.load F64 mpkt_2
      t10 := t8
    else
      let t9 : F64 ← Mem.load F64 mpkt_2
      t10 := (t9 + diff_3)
    Mem.store mpkt_2 t10
    let t11 : Ptr ← Ptr.add mpkt_2 1 8
    let t12 : Ptr ← Ptr.add mpkt_2 1 8
    let t13 : F64 ← Mem.load F64 t12
    let mut t18 : F64 := default
    if (t13 == (-(Float.ofBits 0x43e0000000000000))) then
      let t14 : Ptr ← Ptr.add mpkt_2 1 8
      let t15 : F64 ← Mem.load F64 t14
      t18 := t15
    else
      let t16 : Ptr ← Ptr.add mpkt_2 1 8
      let t17 : F64 ← Mem.load F64 t16
      t18 := (t17 + diff_3)
    Mem.store t11 t18
    let t19 : Ptr ← Ptr.add rst_v 1 32
    let t20 : Ptr ← Ptr.add rst_v 1 32
    let t21 : F64 ← Mem.load F64 t20
    let mut t25 : F64 := default
    if (t21 == (-(Float.ofBits 0x43e0000000000000))) then
      let t22 : F64 ← Mem.load F64 pkt_v
      t25 := t22
    else
      let t23 : Ptr ← Ptr.add rst_v 1 32
      let t24 : F64 ← Mem.load F64 t23
      t25 := t24
    let t26 : F64 ← Mem.load F64 pkt_v
    let mut t30 : F64 := default
    if (t26 == (-(Float.ofBits 0x43e0000000000000))) then
      let t27 : Ptr ← Ptr.add rst_v 1 32
      let t28 : F64 ← Mem.load F64 t27
      t30 := t28
    else
      let t29 : F64 ← Mem.load F64 pkt_v
      t30 := t29
    let mut t42 : F64 := default
    if (decide (t25 > t30)) then
      let t31 : Ptr ← Ptr.add rst_v 1 32
      let t32 : F64 ← Mem.load F64 t31
      let mut t36 : F64 := default
      if (t32 == (-(Float.ofBits 0x43e0000000000000))) then
        let t33 : F64 ← Mem.load F64 pkt_v
        t36 := t33
      else
        let t34 : Ptr ← Ptr.add rst_v 1 32
        let t35 : F64 ← Mem.load F64 t34
        t36 := t35
      t42 := t36
    else
      let t37 : F64 ← Mem.load F64 pkt_v
      let mut t41 : F64 := default
      if (t37 == (-(Float.ofBits 0x43e0000000000000))) then
        let t38 : Ptr ← Ptr.add rst_v 1 32
        let t39 : F64 ← Mem.load F64 t38
        t41 := t39
      else
        let t40 : F64 ← Mem.load F64 pkt_v
        t41 := t40
      t42 := t41
    Mem.store t19 t42
    let t43 : Ptr ← Ptr.add rst_v 1 24
    let t44 : Ptr ← Mem.load Ptr t43
    let t45 : Ptr ← Ptr.add rst_v 1 16
    let t46 : Ptr ← Mem.load Ptr t45
    let t47 : Ptr ← Ptr.add t46 1 32
    Common.Av_common_c.mp_set_av_packet fuel t44 mpkt_2 t47
    let t48 : Ptr ← Ptr.add rst_v 1 24
    let t49 : Ptr ← Mem.load Ptr t48
    let t50 : Ptr ← Ptr.add t49 1 36
    let t51 : Ptr ← Ptr.add rst_v 1 16
    let t52 : Ptr ← Mem.load Ptr t51
    let t53 : Ptr ← Ptr.add t52 1 8
    let t54 : I32 ← Mem.load I32 t53
    Mem.store t50 t54
    let t55 : Ptr ← Ptr.add rst_v 1 24
    let t56 : Ptr ← Mem.load Ptr t55
    let t57 : Ptr ← Ptr.add t56 1 64
    let t58 : I64 ← Mem.load I64 t57
    let mut t62 : Bool := false
    if (decide (t58 < (SInt.toS 64 (0 : I32)))) then
      let t59 : Ptr ← Ptr.add rst_v 1 8
      let t60 : Ptr ← Mem.load Ptr t59
      let t61 : U32 ← Mem.load U32 t60
      t62 := (t61 != (SInt.toU 32 (2 : I32)))
    if t62 then
      let t63 : Ptr ← Ptr.add rst_v 1 24
      let t64 : Ptr ← Mem.load Ptr t63
      let t65 : Ptr ← Ptr.add t64 1 64
      let t66 : I64 := (SInt.toS 64 (0 : I32))
      Mem.store t65 t66
    let t67 : Ptr ← Ptr.add rst_v 1 24
    let t68 : Ptr ← Mem.load Ptr t67
    let t69 : Ptr ← Ext.av_packet_clone.call t68
    Mem.store new_packet_4 t69
    let t70 : Ptr ← Mem.load Ptr new_packet_4
    if (!(t70 != Ptr.null)) then
      let t71 : Ptr ← Ptr.add priv_1 1 8
      let t72 : Ptr ← Mem.load Ptr t71
      Common.Msg_c.mp_msg fuel t72 (1 : I32) Statics.str_319 []
      return ()
    let t73 : Ptr ← Ptr.add priv_1 1 56
    let t74 : Ptr ← Mem.load Ptr t73
    let t75 : Ptr ← Mem.load Ptr new_packet_4
    let t76 : I32 ← Ext.av_interleaved_write_frame.call t74 t75
    if (decide (t76 < (0 : I32))) then
      let t77 : Ptr ← Ptr.add priv_1 1 8
      let t78 : Ptr ← Mem.load Ptr t77
      Common.Msg_c.mp_msg fuel t78 (1 : I32) Statics.str_320 []
    Ext.av_packet_free.call new_packet_4
    pure ()
    : M Unit)
  Mem.popFrame [mpkt_2, new_packet_4]
  pure result

/-- C function `mux_packets`, ../.mpv/common/recorder.c:275.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mux_packets [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (rst : Ptr) : M Unit := do
  let mut rst_v : Ptr := rst
  let t1 : Ptr ← Mem.load Ptr rst_v
  let mut priv_1 : Ptr := t1
  let t2 : Ptr ← Ptr.add priv_1 1 37
  let t3 : Bool ← Mem.load Bool t2
  let mut t6 : Bool := true
  if !(!t3) then
    let t4 : Ptr ← Ptr.add rst_v 1 56
    let t5 : I32 ← Mem.load I32 t4
    t6 := (!(t5 != 0))
  if t6 then
    return ()
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t7 : Ptr ← Ptr.add rst_v 1 56
    let t8 : I32 ← Mem.load I32 t7
    if !(decide (n_2 < t8)) then break
    for _ in Once.mk do
      let t9 : Ptr ← Ptr.add rst_v 1 48
      let t10 : Ptr ← Mem.load Ptr t9
      let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt n_2)
      let t12 : Ptr ← Mem.load Ptr t11
      Common.Recorder_c.mux_packet fuel rst_v t12
      let t13 : Ptr ← Ptr.add rst_v 1 48
      let t14 : Ptr ← Mem.load Ptr t13
      let t15 : Ptr ← Ptr.add t14 8 (SInt.toInt n_2)
      let t16 : Ptr ← Mem.load Ptr t15
      Talloc.ta_free t16
    let t17 : I32 := n_2
    let t18 : I32 ← SInt.add t17 1
    n_2 := t18
  let t19 : Ptr ← Ptr.add rst_v 1 56
  let t20 : I32 := (0 : I32)
  Mem.store t19 t20
  pure ()

/-- C function `mp_recorder_destroy`, ../.mpv/common/recorder.c:332.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_recorder_destroy [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.av_write_trailer] [Ext.avformat_free_context] [Ext.avio_closep] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (priv : Ptr) : M Unit := do
  let mut priv_v : Ptr := priv
  let t1 : Ptr ← Ptr.add priv_v 1 36
  let t2 : Bool ← Mem.load Bool t1
  if t2 then
    let mut n_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t3 : Ptr ← Ptr.add priv_v 1 32
      let t4 : I32 ← Mem.load I32 t3
      if !(decide (n_1 < t4)) then break
      for _ in Once.mk do
        let t5 : Ptr ← Ptr.add priv_v 1 24
        let t6 : Ptr ← Mem.load Ptr t5
        let t7 : Ptr ← Ptr.add t6 8 (SInt.toInt n_1)
        let t8 : Ptr ← Mem.load Ptr t7
        let mut rst_2 : Ptr := t8
        Common.Recorder_c.mux_packets fuel rst_2
        let t9 : Ptr ← Ptr.add rst_2 1 24
        Common.Av_common_c.mp_free_av_packet fuel t9
      let t10 : I32 := n_1
      let t11 : I32 ← SInt.add t10 1
      n_1 := t11
    let t12 : Ptr ← Ptr.add priv_v 1 56
    let t13 : Ptr ← Mem.load Ptr t12
    let t14 : I32 ← Ext.av_write_trailer.call t13
    if (decide (t14 < (0 : I32))) then
      let t15 : Ptr ← Ptr.add priv_v 1 8
      let t16 : Ptr ← Mem.load Ptr t15
      Common.Msg_c.mp_msg fuel t16 (1 : I32) Statics.str_322 []
  let t17 : Ptr ← Ptr.add priv_v 1 56
  let t18 : Ptr ← Mem.load Ptr t17
  if (t18 != Ptr.null) then
    let t19 : Ptr ← Ptr.add priv_v 1 56
    let t20 : Ptr ← Mem.load Ptr t19
    let t21 : Ptr ← Ptr.add t20 1 32
    let t22 : I32 ← Ext.avio_closep.call t21
    if (decide (t22 < (0 : I32))) then
      let t23 : Ptr ← Ptr.add priv_v 1 8
      let t24 : Ptr ← Mem.load Ptr t23
      Common.Msg_c.mp_msg fuel t24 (1 : I32) Statics.str_122 []
    let t25 : Ptr ← Ptr.add priv_v 1 56
    let t26 : Ptr ← Mem.load Ptr t25
    Ext.avformat_free_context.call t26
  Common.Recorder_c.flush_packets fuel priv_v
  Talloc.ta_free priv_v
  pure ()

/-- C function `mp_recorder_create`, ../.mpv/common/recorder.c:131.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-makes: ta_asprintf and av_packet_alloc, taken as parameters, write only the object they make, as mpv's talloc and FFmpeg document them; where C leaves the order of a call that reaches one of them and another operand open, the definition relies on this.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_recorder_create [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_codec_get_id] [Ext.av_d2q] [Ext.av_dict_set] [Ext.av_guess_format] [Ext.av_interleaved_write_frame] [Ext.av_mallocz] [Ext.av_packet_alloc] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.av_reduce] [Ext.av_write_trailer] [Ext.avcodec_descriptor_get_by_name] [Ext.avcodec_find_decoder_by_name] [Ext.avcodec_parameters_alloc] [Ext.avcodec_parameters_copy] [Ext.avcodec_parameters_free] [Ext.avformat_alloc_context] [Ext.avformat_free_context] [Ext.avformat_new_stream] [Ext.avformat_write_header] [Ext.avio_closep] [Ext.avio_open2] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.demux_packet_pool_get] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_chmap_to_av_layout] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (global : Ptr) (target_file : Ptr) (streams : Ptr) (num_streams : I32) (attachments : Ptr) (num_attachments : I32) : M Ptr := do
  let priv_1 ← Mem.alloca 8 8
  let version_6 ← Mem.alloca 200 1
  let result : Ptr ← (do
    let mut global_v : Ptr := global
    let mut target_file_v : Ptr := target_file
    let mut streams_v : Ptr := streams
    let mut num_streams_v : I32 := num_streams
    let mut attachments_v : Ptr := attachments
    let mut num_attachments_v : I32 := num_attachments
    for _ in Once.mk do
      let t1 : Ptr ← Talloc.ta_zalloc_size Ptr.null (64 : U64)
      let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_305
      let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
      Mem.store priv_1 t3
      let t4 : Ptr ← Mem.load Ptr priv_1
      Mem.store t4 global_v
      let t5 : Ptr ← Mem.load Ptr priv_1
      let t6 : Ptr ← Ptr.add t5 1 8
      let t7 : Ptr ← Mem.load Ptr priv_1
      let t8 : Ptr ← Mem.load Ptr global_v
      let t9 : Ptr ← Common.Msg_c.mp_log_new fuel t7 t8 Statics.str_306
      Mem.store t6 t9
      let t10 : Ptr ← Mem.load Ptr priv_1
      let t11 : Ptr ← Ptr.add t10 1 16
      let t12 : Ptr ← Ext.demux_packet_pool_get.call global_v
      Mem.store t11 t12
      if (!(num_streams_v != 0)) then
        let t13 : Ptr ← Mem.load Ptr priv_1
        let t14 : Ptr ← Ptr.add t13 1 8
        let t15 : Ptr ← Mem.load Ptr t14
        Common.Msg_c.mp_msg fuel t15 (1 : I32) Statics.str_307 []
        break
      let t16 : Ptr ← Mem.load Ptr priv_1
      let t17 : Ptr ← Ptr.add t16 1 56
      let t18 : Ptr ← Ext.avformat_alloc_context.call
      Mem.store t17 t18
      let t19 : Ptr ← Mem.load Ptr priv_1
      let t20 : Ptr ← Ptr.add t19 1 56
      let t21 : Ptr ← Mem.load Ptr t20
      if (!(t21 != Ptr.null)) then
        break
      let t22 : Ptr ← Mem.load Ptr priv_1
      let t23 : Ptr ← Ptr.add t22 1 56
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : Ptr ← Ptr.add t24 1 16
      let t26 : Ptr ← Ext.av_guess_format.call Ptr.null target_file_v Ptr.null
      Mem.store t25 t26
      let t27 : Ptr ← Mem.load Ptr priv_1
      let t28 : Ptr ← Ptr.add t27 1 56
      let t29 : Ptr ← Mem.load Ptr t28
      let t30 : Ptr ← Ptr.add t29 1 16
      let t31 : Ptr ← Mem.load Ptr t30
      if (!(t31 != Ptr.null)) then
        let t32 : Ptr ← Mem.load Ptr priv_1
        let t33 : Ptr ← Ptr.add t32 1 8
        let t34 : Ptr ← Mem.load Ptr t33
        Common.Msg_c.mp_msg fuel t34 (1 : I32) Statics.str_308 []
        break
      let t35 : Ptr ← Mem.load Ptr priv_1
      let t36 : Ptr ← Ptr.add t35 1 56
      let t37 : Ptr ← Mem.load Ptr t36
      let t38 : Ptr ← Ptr.add t37 1 32
      let t39 : I32 ← Ext.avio_open2.call t38 target_file_v (2 : I32) Ptr.null Ptr.null
      if (decide (t39 < (0 : I32))) then
        let t40 : Ptr ← Mem.load Ptr priv_1
        let t41 : Ptr ← Ptr.add t40 1 8
        let t42 : Ptr ← Mem.load Ptr t41
        Common.Msg_c.mp_msg fuel t42 (1 : I32) Statics.str_309 []
        break
      let mut n_2 : I32 := (0 : I32)
      let mut j50 := false
      for _ in Fuel.mk fuel do
        if !(decide (n_2 < num_streams_v)) then break
        for _ in Once.mk do
          let t43 : Ptr ← Mem.load Ptr priv_1
          let t44 : Ptr ← Ptr.add streams_v 8 (SInt.toInt n_2)
          let t45 : Ptr ← Mem.load Ptr t44
          let t46 : I32 ← Common.Recorder_c.add_stream fuel t43 t45
          if (decide (t46 < (0 : I32))) then
            let t47 : Ptr ← Mem.load Ptr priv_1
            let t48 : Ptr ← Ptr.add t47 1 8
            let t49 : Ptr ← Mem.load Ptr t48
            Common.Msg_c.mp_msg fuel t49 (1 : I32) Statics.str_310 []
            j50 := true
            break
        if j50 then break
        let t51 : I32 := n_2
        let t52 : I32 ← SInt.add t51 1
        n_2 := t52
      if j50 then break
      let t53 : Ptr ← Mem.load Ptr priv_1
      let t54 : Ptr ← Ptr.add t53 1 56
      let t55 : Ptr ← Mem.load Ptr t54
      let t56 : Ptr ← Ptr.add t55 1 16
      let t57 : Ptr ← Mem.load Ptr t56
      let t58 : Ptr ← Mem.load Ptr t57
      let t59 : I32 ← Libc.strcmp t58 Statics.str_311
      if (!(t59 != 0)) then
        let mut a_stream_3 : Ptr := Ptr.null
        let mut i_4 : I32 := (0 : I32)
        let mut j67 := false
        let mut j83 := false
        for _ in Fuel.mk fuel do
          if !(decide (i_4 < num_attachments_v)) then break
          for _ in Once.mk do
            let t60 : Ptr ← Mem.load Ptr priv_1
            let t61 : Ptr ← Ptr.add t60 1 56
            let t62 : Ptr ← Mem.load Ptr t61
            let t63 : Ptr ← Ext.avformat_new_stream.call t62 Ptr.null
            a_stream_3 := t63
            if (!(a_stream_3 != Ptr.null)) then
              let t64 : Ptr ← Mem.load Ptr priv_1
              let t65 : Ptr ← Ptr.add t64 1 8
              let t66 : Ptr ← Mem.load Ptr t65
              Common.Msg_c.mp_msg fuel t66 (1 : I32) Statics.str_312 []
              j67 := true
              break
            let t68 : Ptr ← Ptr.add attachments_v 8 (SInt.toInt i_4)
            let t69 : Ptr ← Mem.load Ptr t68
            let mut attachment_5 : Ptr := t69
            let t70 : Ptr ← Ptr.add a_stream_3 1 16
            let t71 : Ptr ← Mem.load Ptr t70
            let t72 : I32 := (4 : I32)
            Mem.store t71 t72
            let t73 : Ptr ← Ptr.add a_stream_3 1 16
            let t74 : Ptr ← Mem.load Ptr t73
            let t75 : Ptr ← Ptr.add t74 1 16
            let t76 : Ptr ← Ptr.add attachment_5 1 24
            let t77 : U32 ← Mem.load U32 t76
            let t78 : Ptr ← Ext.av_mallocz.call (UInt.toU 64 (t77 + (SInt.toU 32 (64 : I32))))
            Mem.store t75 t78
            let t79 : Ptr ← Ptr.add a_stream_3 1 16
            let t80 : Ptr ← Mem.load Ptr t79
            let t81 : Ptr ← Ptr.add t80 1 16
            let t82 : Ptr ← Mem.load Ptr t81
            if (!(t82 != Ptr.null)) then
              j83 := true
              break
            let t84 : Ptr ← Ptr.add a_stream_3 1 16
            let t85 : Ptr ← Mem.load Ptr t84
            let t86 : Ptr ← Ptr.add t85 1 16
            let t87 : Ptr ← Mem.load Ptr t86
            let t88 : Ptr ← Ptr.add attachment_5 1 16
            let t89 : Ptr ← Mem.load Ptr t88
            let t90 : Ptr ← Ptr.add attachment_5 1 24
            let t91 : U32 ← Mem.load U32 t90
            let t92 : Ptr ← Libc.memcpy t87 t89 (UInt.toU 64 t91)
            let t93 : Ptr ← Ptr.add a_stream_3 1 16
            let t94 : Ptr ← Mem.load Ptr t93
            let t95 : Ptr ← Ptr.add t94 1 24
            let t96 : Ptr ← Ptr.add attachment_5 1 24
            let t97 : U32 ← Mem.load U32 t96
            let t98 : I32 := (UInt.toS 32 t97)
            Mem.store t95 t98
            let t99 : Ptr ← Ptr.add a_stream_3 1 80
            let t100 : Ptr ← Mem.load Ptr attachment_5
            let t101 : I32 ← Ext.av_dict_set.call t99 Statics.str_313 t100 (0 : I32)
            let t102 : Ptr ← Ptr.add a_stream_3 1 80
            let t103 : Ptr ← Ptr.add attachment_5 1 8
            let t104 : Ptr ← Mem.load Ptr t103
            let t105 : I32 ← Ext.av_dict_set.call t102 Statics.str_314 t104 (0 : I32)
            pure ()
          if j67 then break
          if j83 then break
          let t106 : I32 ← SInt.add i_4 1
          i_4 := t106
        if j67 then break
        if j83 then break
      Mem.undefine version_6 200
      let t107 : I32 ← Ext.snprintf.call version_6 (200 : U64) Statics.str_315 [(VArg.ptr "const char" Statics.g_mpv_version)]
      let t108 : Ptr ← Mem.load Ptr priv_1
      let t109 : Ptr ← Ptr.add t108 1 56
      let t110 : Ptr ← Mem.load Ptr t109
      let t111 : Ptr ← Ptr.add t110 1 176
      let t112 : I32 ← Ext.av_dict_set.call t111 Statics.str_316 version_6 (0 : I32)
      let t113 : Ptr ← Mem.load Ptr priv_1
      let t114 : Ptr ← Ptr.add t113 1 56
      let t115 : Ptr ← Mem.load Ptr t114
      let t116 : I32 ← Ext.avformat_write_header.call t115 Ptr.null
      if (decide (t116 < (0 : I32))) then
        let t117 : Ptr ← Mem.load Ptr priv_1
        let t118 : Ptr ← Ptr.add t117 1 8
        let t119 : Ptr ← Mem.load Ptr t118
        Common.Msg_c.mp_msg fuel t119 (1 : I32) Statics.str_317 []
        break
      let t120 : Ptr ← Mem.load Ptr priv_1
      let t121 : Ptr ← Ptr.add t120 1 36
      let t122 : Bool := ((1 : I32) != 0)
      Mem.store t121 t122
      let t123 : Ptr ← Mem.load Ptr priv_1
      let t124 : Ptr ← Ptr.add t123 1 38
      let t125 : Bool := ((1 : I32) != 0)
      Mem.store t124 t125
      let t126 : Ptr ← Mem.load Ptr priv_1
      let t127 : Ptr ← Ptr.add t126 1 40
      let t128 : F64 := (-(Float.ofBits 0x43e0000000000000))
      Mem.store t127 t128
      let t129 : Ptr ← Mem.load Ptr priv_1
      let t130 : Ptr ← Ptr.add t129 1 48
      let t131 : F64 ← F64.ofS (0 : I32)
      Mem.store t130 t131
      let t132 : Ptr ← Mem.load Ptr priv_1
      let t133 : Ptr ← Ptr.add t132 1 8
      let t134 : Ptr ← Mem.load Ptr t133
      Common.Msg_c.mp_msg fuel t134 (2 : I32) Statics.str_318 []
      let t135 : Ptr ← Mem.load Ptr priv_1
      return t135
    let t136 : Ptr ← Mem.load Ptr priv_1
    Common.Recorder_c.mp_recorder_destroy fuel t136
    return Ptr.null
    : M Ptr)
  Mem.popFrame [priv_1, version_6]
  pure result

/-- C function `check_restart`, ../.mpv/common/recorder.c:291.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def check_restart [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (priv : Ptr) : M Unit := do
  let mut priv_v : Ptr := priv
  let t1 : Ptr ← Ptr.add priv_v 1 37
  let t2 : Bool ← Mem.load Bool t1
  if t2 then
    return ()
  let mut min_ts_1 : F64 := (-(Float.ofBits 0x43e0000000000000))
  let t3 : F64 ← F64.ofS (0 : I32)
  let mut rebase_ts_2 : F64 := t3
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t4 : Ptr ← Ptr.add priv_v 1 32
    let t5 : I32 ← Mem.load I32 t4
    if !(decide (n_3 < t5)) then break
    for _ in Once.mk do
      let t6 : Ptr ← Ptr.add priv_v 1 24
      let t7 : Ptr ← Mem.load Ptr t6
      let t8 : Ptr ← Ptr.add t7 8 (SInt.toInt n_3)
      let t9 : Ptr ← Mem.load Ptr t8
      let mut rst_4 : Ptr := t9
      let t10 : Ptr ← Ptr.add rst_4 1 8
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : U32 ← Mem.load U32 t11
      let mut min_packets_5 : I32 := (if (t12 == (SInt.toU 32 (0 : I32))) then (16 : I32) else (1 : I32))
      let mut t15 : F64 := default
      if (rebase_ts_2 == (-(Float.ofBits 0x43e0000000000000))) then
        let t13 : Ptr ← Ptr.add rst_4 1 32
        let t14 : F64 ← Mem.load F64 t13
        t15 := t14
      else
        t15 := rebase_ts_2
      let t16 : Ptr ← Ptr.add rst_4 1 32
      let t17 : F64 ← Mem.load F64 t16
      let mut t20 : F64 := default
      if (t17 == (-(Float.ofBits 0x43e0000000000000))) then
        t20 := rebase_ts_2
      else
        let t18 : Ptr ← Ptr.add rst_4 1 32
        let t19 : F64 ← Mem.load F64 t18
        t20 := t19
      let mut t29 : F64 := default
      if (decide (t15 > t20)) then
        let mut t23 : F64 := default
        if (rebase_ts_2 == (-(Float.ofBits 0x43e0000000000000))) then
          let t21 : Ptr ← Ptr.add rst_4 1 32
          let t22 : F64 ← Mem.load F64 t21
          t23 := t22
        else
          t23 := rebase_ts_2
        t29 := t23
      else
        let t24 : Ptr ← Ptr.add rst_4 1 32
        let t25 : F64 ← Mem.load F64 t24
        let mut t28 : F64 := default
        if (t25 == (-(Float.ofBits 0x43e0000000000000))) then
          t28 := rebase_ts_2
        else
          let t26 : Ptr ← Ptr.add rst_4 1 32
          let t27 : F64 ← Mem.load F64 t26
          t28 := t27
        t29 := t28
      rebase_ts_2 := t29
      let t30 : Ptr ← Ptr.add rst_4 1 56
      let t31 : I32 ← Mem.load I32 t30
      if (decide (t31 < min_packets_5)) then
        let t32 : Ptr ← Ptr.add rst_4 1 41
        let t33 : Bool ← Mem.load Bool t32
        let mut t37 : Bool := false
        if (!t33) then
          let t34 : Ptr ← Ptr.add rst_4 1 8
          let t35 : Ptr ← Mem.load Ptr t34
          let t36 : U32 ← Mem.load U32 t35
          t37 := (t36 != (SInt.toU 32 (2 : I32)))
        if t37 then
          return ()
        break
      let mut i_6 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        if !(decide (i_6 < min_packets_5)) then break
        for _ in Once.mk do
          let mut t43 : F64 := default
          if (min_ts_1 == (-(Float.ofBits 0x43e0000000000000))) then
            let t38 : Ptr ← Ptr.add rst_4 1 48
            let t39 : Ptr ← Mem.load Ptr t38
            let t40 : Ptr ← Ptr.add t39 8 (SInt.toInt i_6)
            let t41 : Ptr ← Mem.load Ptr t40
            let t42 : F64 ← Mem.load F64 t41
            t43 := t42
          else
            t43 := min_ts_1
          let t44 : Ptr ← Ptr.add rst_4 1 48
          let t45 : Ptr ← Mem.load Ptr t44
          let t46 : Ptr ← Ptr.add t45 8 (SInt.toInt i_6)
          let t47 : Ptr ← Mem.load Ptr t46
          let t48 : F64 ← Mem.load F64 t47
          let mut t54 : F64 := default
          if (t48 == (-(Float.ofBits 0x43e0000000000000))) then
            t54 := min_ts_1
          else
            let t49 : Ptr ← Ptr.add rst_4 1 48
            let t50 : Ptr ← Mem.load Ptr t49
            let t51 : Ptr ← Ptr.add t50 8 (SInt.toInt i_6)
            let t52 : Ptr ← Mem.load Ptr t51
            let t53 : F64 ← Mem.load F64 t52
            t54 := t53
          let mut t72 : F64 := default
          if (decide (t43 > t54)) then
            let t55 : Ptr ← Ptr.add rst_4 1 48
            let t56 : Ptr ← Mem.load Ptr t55
            let t57 : Ptr ← Ptr.add t56 8 (SInt.toInt i_6)
            let t58 : Ptr ← Mem.load Ptr t57
            let t59 : F64 ← Mem.load F64 t58
            let mut t65 : F64 := default
            if (t59 == (-(Float.ofBits 0x43e0000000000000))) then
              t65 := min_ts_1
            else
              let t60 : Ptr ← Ptr.add rst_4 1 48
              let t61 : Ptr ← Mem.load Ptr t60
              let t62 : Ptr ← Ptr.add t61 8 (SInt.toInt i_6)
              let t63 : Ptr ← Mem.load Ptr t62
              let t64 : F64 ← Mem.load F64 t63
              t65 := t64
            t72 := t65
          else
            let mut t71 : F64 := default
            if (min_ts_1 == (-(Float.ofBits 0x43e0000000000000))) then
              let t66 : Ptr ← Ptr.add rst_4 1 48
              let t67 : Ptr ← Mem.load Ptr t66
              let t68 : Ptr ← Ptr.add t67 8 (SInt.toInt i_6)
              let t69 : Ptr ← Mem.load Ptr t68
              let t70 : F64 ← Mem.load F64 t69
              t71 := t70
            else
              t71 := min_ts_1
            t72 := t71
          min_ts_1 := t72
        let t73 : I32 := i_6
        let t74 : I32 ← SInt.add t73 1
        i_6 := t74
    let t75 : I32 := n_3
    let t76 : I32 ← SInt.add t75 1
    n_3 := t76
  if (min_ts_1 == (-(Float.ofBits 0x43e0000000000000))) then
    return ()
  let t77 : Ptr ← Ptr.add priv_v 1 48
  Mem.store t77 rebase_ts_2
  let t78 : Ptr ← Ptr.add priv_v 1 40
  Mem.store t78 min_ts_1
  let mut n_7 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t79 : Ptr ← Ptr.add priv_v 1 32
    let t80 : I32 ← Mem.load I32 t79
    if !(decide (n_7 < t80)) then break
    for _ in Once.mk do
      let t81 : Ptr ← Ptr.add priv_v 1 24
      let t82 : Ptr ← Mem.load Ptr t81
      let t83 : Ptr ← Ptr.add t82 8 (SInt.toInt n_7)
      let t84 : Ptr ← Mem.load Ptr t83
      let mut rst_8 : Ptr := t84
      let t85 : Ptr ← Ptr.add rst_8 1 32
      Mem.store t85 min_ts_1
    let t86 : I32 := n_7
    let t87 : I32 ← SInt.add t86 1
    n_7 := t87
  let t88 : Ptr ← Ptr.add priv_v 1 37
  let t89 : Bool := ((1 : I32) != 0)
  Mem.store t88 t89
  let t90 : Ptr ← Ptr.add priv_v 1 38
  let t91 : Bool ← Mem.load Bool t90
  if (!t91) then
    let t92 : Ptr ← Ptr.add priv_v 1 8
    let t93 : Ptr ← Mem.load Ptr t92
    let t94 : Ptr ← Ptr.add priv_v 1 48
    let t95 : F64 ← Mem.load F64 t94
    Common.Msg_c.mp_msg fuel t93 (2 : I32) Statics.str_321 [(VArg.f64 t95)]
  pure ()

/-- C function `mp_recorder_mark_discontinuity`, ../.mpv/common/recorder.c:357.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_recorder_mark_discontinuity [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (priv : Ptr) : M Unit := do
  let mut priv_v : Ptr := priv
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add priv_v 1 32
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Ptr.add priv_v 1 24
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      let mut rst_2 : Ptr := t6
      Common.Recorder_c.mux_packets fuel rst_2
      let t7 : Ptr ← Ptr.add rst_2 1 40
      let t8 : Bool := ((1 : I32) != 0)
      Mem.store t7 t8
      let t9 : Ptr ← Ptr.add rst_2 1 41
      let t10 : Bool := ((0 : I32) != 0)
      Mem.store t9 t10
    let t11 : I32 := n_1
    let t12 : I32 ← SInt.add t11 1
    n_1 := t12
  Common.Recorder_c.flush_packets fuel priv_v
  let t13 : Ptr ← Ptr.add priv_v 1 37
  let t14 : Bool := ((0 : I32) != 0)
  Mem.store t13 t14
  let t15 : Ptr ← Ptr.add priv_v 1 38
  let t16 : Bool := ((0 : I32) != 0)
  Mem.store t15 t16
  pure ()

/-- C function `mp_recorder_get_sink`, ../.mpv/common/recorder.c:375.
-/
def mp_recorder_get_sink [Adjacency] (fuel : Nat) (r : Ptr) (stream : Ptr) : M Ptr := do
  let mut r_v : Ptr := r
  let mut stream_v : Ptr := stream
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add r_v 1 32
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Ptr.add r_v 1 24
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      let mut rst_2 : Ptr := t6
      let t7 : Ptr ← Ptr.add rst_2 1 8
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : Bool ← Ptr.eq t8 stream_v
      if t9 then
        return rst_2
    let t10 : I32 := n_1
    let t11 : I32 ← SInt.add t10 1
    n_1 := t11
  return Ptr.null

/-- C function `mp_recorder_feed_packet`, ../.mpv/common/recorder.c:389.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_recorder_feed_packet [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.av_interleaved_write_frame] [Ext.av_packet_clone] [Ext.av_packet_free] [Ext.av_packet_unref] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.demux_copy_packet] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.llrint] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (rst : Ptr) (pkt : Ptr) : M Unit := do
  let mut rst_v : Ptr := rst
  let mut pkt_v : Ptr := pkt
  let t1 : Ptr ← Mem.load Ptr rst_v
  let mut priv_1 : Ptr := t1
  if (!(pkt_v != Ptr.null)) then
    let t2 : Ptr ← Ptr.add rst_v 1 41
    let t3 : Bool := ((1 : I32) != 0)
    Mem.store t2 t3
    Common.Recorder_c.check_restart fuel priv_1
    Common.Recorder_c.mux_packets fuel rst_v
    return ()
  let t4 : Ptr ← Ptr.add pkt_v 1 8
  let t5 : F64 ← Mem.load F64 t4
  let mut t8 : Bool := false
  if (t5 == (-(Float.ofBits 0x43e0000000000000))) then
    let t6 : Ptr ← Ptr.add priv_1 1 39
    let t7 : Bool ← Mem.load Bool t6
    t8 := (!t7)
  if t8 then
    let t9 : Ptr ← Ptr.add priv_1 1 8
    let t10 : Ptr ← Mem.load Ptr t9
    Common.Msg_c.mp_msg fuel t10 (2 : I32) Statics.str_323 []
    let t11 : Ptr ← Ptr.add priv_1 1 39
    let t12 : Bool := ((1 : I32) != 0)
    Mem.store t11 t12
  let t13 : Ptr ← Ptr.add rst_v 1 40
  let t14 : Bool ← Mem.load Bool t13
  let mut t17 : Bool := false
  if ((SInt.ofBool 32 t14) != 0) then
    let t15 : Ptr ← Ptr.add pkt_v 1 52
    let t16 : Bool ← Mem.load Bool t15
    t17 := (!t16)
  if t17 then
    return ()
  let t18 : Ptr ← Ptr.add rst_v 1 40
  let t19 : Bool := ((0 : I32) != 0)
  Mem.store t18 t19
  let t20 : Ptr ← Ptr.add rst_v 1 56
  let t21 : I32 ← Mem.load I32 t20
  if (decide (t21 ≥ (256 : I32))) then
    let t22 : Ptr ← Ptr.add priv_1 1 8
    let t23 : Ptr ← Mem.load Ptr t22
    let t24 : Ptr ← Ptr.add rst_v 1 16
    let t25 : Ptr ← Mem.load Ptr t24
    let t26 : Ptr ← Ptr.add t25 1 8
    let t27 : I32 ← Mem.load I32 t26
    Common.Msg_c.mp_msg fuel t23 (1 : I32) Statics.str_324 [(VArg.sint "int" t27)]
    return ()
  let t28 : Ptr ← Mem.load Ptr rst_v
  let t29 : Ptr ← Ptr.add t28 1 16
  let t30 : Ptr ← Mem.load Ptr t29
  let t31 : Ptr ← Ext.demux_copy_packet.call t30 pkt_v
  pkt_v := t31
  if (!(pkt_v != Ptr.null)) then
    return ()
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t32 : Ptr ← Ptr.add rst_v 1 56
          let t33 : I32 ← Mem.load I32 t32
          let mut nextidx__2 : U64 := (SInt.toU 64 t33)
          let t34 : Ptr ← Ptr.add rst_v 1 48
          let t35 : Ptr ← Mem.load Ptr t34
          let t36 : U64 ← Talloc.ta_get_size t35
          let t37 : U64 ← UInt.div t36 (8 : U64)
          if (decide (nextidx__2 ≥ t37)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t38 : Ptr ← Ptr.add rst_v 1 48
                let t39 : Ptr ← Ptr.add rst_v 1 48
                let t40 : Ptr ← Mem.load Ptr t39
                let t41 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__2
                let t42 : U64 ← Talloc.ta_calc_array_size (8 : U64) t41
                let t43 : Ptr ← Talloc.ta_xrealloc_size rst_v t40 t42
                let t44 : Ptr ← Talloc.ta_dbg_set_loc t43 Statics.str_325
                Mem.store t38 t44
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t45 : Ptr ← Ptr.add rst_v 1 48
      let t46 : Ptr ← Mem.load Ptr t45
      let t47 : Ptr ← Ptr.add rst_v 1 56
      let t48 : I32 ← Mem.load I32 t47
      let t49 : Ptr ← Ptr.add t46 8 (SInt.toInt t48)
      Mem.store t49 pkt_v
      let t50 : Ptr ← Ptr.add rst_v 1 56
      let t51 : I32 ← Mem.load I32 t50
      let t52 : I32 ← SInt.add t51 1
      Mem.store t50 t52
    if !((0 : I32) != 0) then break
  Common.Recorder_c.check_restart fuel priv_1
  Common.Recorder_c.mux_packets fuel rst_v
  pure ()

end Common.Common.Recorder_c
