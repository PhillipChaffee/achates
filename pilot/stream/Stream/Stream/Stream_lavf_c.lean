import Achates
import Stream.Statics
import Stream.Externals
import Stream.Common.Av_common_c
import Stream.Misc.Bstr_h
import Stream.Misc.Path_utils_c
import Stream.Stream.Cookies_c
import Stream.Stream.Network_c
import Stream.Stream.Stream_c
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_lavf_c

/-- C function `fill_buffer`, ../.mpv/stream/stream_lavf.c:57.
-/
def fill_buffer [Ext.avio_read_partial] (fuel : Nat) (s : Ptr) (buffer : Ptr) (max_len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut max_len_v : I32 := max_len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  let t3 : I32 ← Ext.avio_read_partial.call avio_1 buffer_v max_len_v
  let mut r_2 : I32 := t3
  return (if (decide (r_2 ≤ (0 : I32))) then (SInt.ofInt 32 (-1)) else r_2)

/-- C function `write_buffer`, ../.mpv/stream/stream_lavf.c:64.
-/
def write_buffer [Ext.avio_flush] [Ext.avio_write] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  Ext.avio_write.call avio_1 buffer_v len_v
  Ext.avio_flush.call avio_1
  let t3 : Ptr ← Ptr.add avio_1 1 84
  let t4 : I32 ← Mem.load I32 t3
  if (t4 != 0) then
    return (SInt.ofInt 32 (-1))
  return len_v

/-- C function `seek`, ../.mpv/stream/stream_lavf.c:74.
-/
def seek [Ext.avio_seek] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  let t3 : I64 ← Ext.avio_seek.call avio_1 newpos_v (0 : I32)
  if (decide (t3 < (SInt.toS 64 (0 : I32)))) then
    return (0 : I32)
  return (1 : I32)

/-- C function `get_size`, ../.mpv/stream/stream_lavf.c:83.
-/
def get_size [Ext.avio_size] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  let t3 : I64 ← Ext.avio_size.call avio_1
  return t3

/-- C function `close_f`, ../.mpv/stream/stream_lavf.c:89.
-/
def close_f [Ext.avio_close] (fuel : Nat) (stream : Ptr) : M Unit := do
  let mut stream_v : Ptr := stream
  let t1 : Ptr ← Ptr.add stream_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  if (avio_1 != Ptr.null) then
    let t3 : I32 ← Ext.avio_close.call avio_1
    pure ()
  pure ()

/-- C function `read_icy`, ../.mpv/stream/stream_lavf.c:456.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def read_icy [Adjacency] [Ext.av_free] [Ext.av_log2] [Ext.av_opt_get] [Ext.av_opt_set] [Ext.bstr_split_tok] [Ext.bstr_splitchar] [Ext.bstr_validate_utf8] [Ext.bstrcasecmp] [Ext.bstrcmp] [Ext.mp_get_config_group] [Ext.mp_log2] [Ext.mp_msg] [Ext.strcasecmp] (fuel : Nat) (s : Ptr) : M Ptr := do
  let icy_header_2 ← Mem.alloca 8 8
  let icy_packet_3 ← Mem.alloca 8 8
  let packet_5 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut s_v : Ptr := s
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut avio_1 : Ptr := t2
    let t3 : Ptr ← Mem.load Ptr avio_1
    if (!(t3 != Ptr.null)) then
      return Ptr.null
    Mem.store icy_header_2 Ptr.null
    let t4 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
    let t5 : I32 ← Ext.av_opt_get.call avio_1 Statics.str_291 t4 icy_header_2
    if (decide (t5 < (0 : I32))) then
      let t6 : Ptr := Ptr.null
      Mem.store icy_header_2 t6
    Mem.undefine icy_packet_3 8
    let t7 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
    let t8 : I32 ← Ext.av_opt_get.call avio_1 Statics.str_292 t7 icy_packet_3
    if (decide (t8 < (0 : I32))) then
      let t9 : Ptr := Ptr.null
      Mem.store icy_packet_3 t9
    let mut res_4 : Ptr := Ptr.null
    let t10 : Ptr ← Mem.load Ptr icy_packet_3
    let t11 : Agg ← Misc.Bstr_h.bstr0 fuel t10
    Mem.storeAgg packet_5 t11 8
    let t12 : Agg ← Mem.loadAgg packet_5 16 8
    let t13 : Bool ← Misc.Bstr_h.bstr_equals0 fuel t12 Statics.str_237
    if (!t13) then
      let t14 : Ptr ← Mem.load Ptr icy_header_2
      let t15 : Agg ← Misc.Bstr_h.bstr0 fuel t14
      let t16 : Agg ← Mem.loadAgg packet_5 16 8
      let t17 : Ptr ← Stream.Network_c.mp_parse_icy_metadata fuel s_v t15 t16
      res_4 := t17
    if (res_4 != Ptr.null) then
      let t18 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
      let t19 : I32 ← Ext.av_opt_set.call avio_1 Statics.str_292 Statics.str_237 t18
      pure ()
    let t20 : Ptr ← Mem.load Ptr icy_header_2
    Ext.av_free.call t20
    let t21 : Ptr ← Mem.load Ptr icy_packet_3
    Ext.av_free.call t21
    return res_4
    : M Ptr)
  Mem.popFrame [icy_header_2, icy_packet_3, packet_5]
  pure result

/-- C function `control`, ../.mpv/stream/stream_lavf.c:101.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def control [Adjacency] [Ext.av_free] [Ext.av_log2] [Ext.av_opt_get] [Ext.av_opt_set] [Ext.avio_seek_time] [Ext.bstr_split_tok] [Ext.bstr_splitchar] [Ext.bstr_validate_utf8] [Ext.bstrcasecmp] [Ext.bstrcmp] [Ext.«const_char*(*)(void*)»] [Ext.mp_get_config_group] [Ext.mp_log2] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] [Ext.strcasecmp] [Ext.«void*(*)(void*,void*)»] (fuel : Nat) (s : Ptr) (cmd : I32) (arg : Ptr) : M I32 := do
  let mut s_v : Ptr := s
  let mut cmd_v : I32 := cmd
  let mut arg_v : Ptr := arg
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut avio_1 : Ptr := t2
  let t3 := cmd_v
  let t4 : Nat := if t3 == (0 : I32) then 0 else if t3 == (1 : I32) then 1 else if t3 == (2 : I32) then 2 else 3
  for _ in Once.mk do
    if t4 ≤ 0 then
      let mut c_2 : Ptr := arg_v
      let t5 : I32 ← Mem.load I32 c_2
      let t6 : Ptr ← Ptr.add c_2 1 8
      let t7 : I64 ← Mem.load I64 t6
      let t8 : Ptr ← Ptr.add c_2 1 16
      let t9 : I32 ← Mem.load I32 t8
      let t10 : I64 ← Ext.avio_seek_time.call avio_1 t5 t7 t9
      let mut r_3 : I64 := t10
      if (decide (r_3 ≥ (SInt.toS 64 (0 : I32)))) then
        Stream.Stream_c.stream_drop_buffers fuel s_v
        return (1 : I32)
      break
    if t4 ≤ 1 then
      let mut proto_4 : Ptr := Ptr.null
      let t11 : Ptr ← Mem.load Ptr avio_1
      let mut t15 : Bool := false
      if (t11 != Ptr.null) then
        let t12 : Ptr ← Mem.load Ptr avio_1
        let t13 : Ptr ← Ptr.add t12 1 56
        let t14 : Ptr ← Mem.load Ptr t13
        t15 := (t14 != Ptr.null)
      if t15 then
        let t16 : Ptr ← Mem.load Ptr avio_1
        let t17 : Ptr ← Ptr.add t16 1 56
        let t18 : Ptr ← Mem.load Ptr t17
        let t19 : Ptr ← (match t18 with
          | Ptr.null => ub "call through a null pointer"
          | _ => Ext.«void*(*)(void*,void*)».call t18 avio_1 Ptr.null)
        let mut child_5 : Ptr := t19
        let mut t21 : Ptr := default
        if (child_5 != Ptr.null) then
          let t20 : Ptr ← Mem.load Ptr child_5
          t21 := t20
        else
          t21 := Ptr.null
        let mut cl_6 : Ptr := t21
        let mut t24 : Bool := false
        if (cl_6 != Ptr.null) then
          let t22 : Ptr ← Ptr.add cl_6 1 8
          let t23 : Ptr ← Mem.load Ptr t22
          t24 := (t23 != Ptr.null)
        if t24 then
          let t25 : Ptr ← Ptr.add cl_6 1 8
          let t26 : Ptr ← Mem.load Ptr t25
          let t27 : Ptr ← (match t26 with
            | Ptr.null => ub "call through a null pointer"
            | _ => Ext.«const_char*(*)(void*)».call t26 child_5)
          proto_4 := t27
      let mut n_8 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t28 : Ptr ← Ptr.add Statics.s_Stream_Stream_lavf_c_control_has_read_seek 8 (SInt.toInt n_8)
        let t29 : Ptr ← Mem.load Ptr t28
        if !(t29 != Ptr.null) then break
        for _ in Once.mk do
          let t30 : Ptr ← Ptr.add avio_1 1 136
          let t31 : Ptr ← Mem.load Ptr t30
          let mut t35 : Bool := false
          if ((t31 != Ptr.null) && (proto_4 != Ptr.null)) then
            let t32 : Ptr ← Ptr.add Statics.s_Stream_Stream_lavf_c_control_has_read_seek 8 (SInt.toInt n_8)
            let t33 : Ptr ← Mem.load Ptr t32
            let t34 : I32 ← Libc.strcmp proto_4 t33
            t35 := (t34 == (0 : I32))
          if t35 then
            return (1 : I32)
        let t36 : I32 := n_8
        let t37 : I32 ← SInt.add t36 1
        n_8 := t37
      break
    if t4 ≤ 2 then
      let t38 : Ptr ← Stream.Stream_lavf_c.read_icy fuel s_v
      Mem.store arg_v t38
      let t39 : Ptr ← Mem.load Ptr arg_v
      if (!(t39 != Ptr.null)) then
        break
      return (1 : I32)
  return (SInt.ofInt 32 (-1))

/-- C function `interrupt_cb`, ../.mpv/stream/stream_lavf.c:148.
-/
def interrupt_cb [Ext.mp_cancel_test] (fuel : Nat) (ctx : Ptr) : M I32 := do
  let mut ctx_v : Ptr := ctx
  let mut stream_1 : Ptr := ctx_v
  let t1 : Ptr ← Ptr.add stream_1 1 168
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Bool ← Ext.mp_cancel_test.call t2
  return (SInt.ofBool 32 t3)

/-- C function `mp_setup_av_network_options`, ../.mpv/stream/stream_lavf.c:156.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_setup_av_network_options [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.av_dict_set] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_get_user_path] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.snprintf] [Ext.strncasecmp] [Ext.ta_talloc_asprintf_append] [Ext.ta_talloc_asprintf_append_buffer] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (dict : Ptr) (target_fmt : Ptr) (global : Ptr) (log : Ptr) : M Unit := do
  let buf_10 ← Mem.alloca 80 1
  let result : Unit ← (do
    let mut dict_v : Ptr := dict
    let mut target_fmt_v : Ptr := target_fmt
    let mut global_v : Ptr := global
    let mut log_v : Ptr := log
    let t1 : Ptr ← Talloc.ta_new_context Ptr.null
    let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
    let mut temp_1 : Ptr := t2
    let t3 : Ptr ← Ext.mp_get_config_group.call temp_1 global_v Statics.g_mp_network_conf
    let mut opts_2 : Ptr := t3
    let t4 : Ptr ← Ptr.add opts_2 1 16
    let t5 : Ptr ← Mem.load Ptr t4
    if (t5 != Ptr.null) then
      let t6 : Ptr ← Ptr.add opts_2 1 16
      let t7 : Ptr ← Mem.load Ptr t6
      let t8 : I32 ← Ext.av_dict_set.call dict_v Statics.str_243 t7 (0 : I32)
      pure ()
    let t9 : Bool ← Mem.load Bool opts_2
    if t9 then
      let t10 : Ptr ← Ptr.add opts_2 1 8
      let t11 : Ptr ← Mem.load Ptr t10
      let mut file_3 : Ptr := t11
      let mut t14 : Bool := false
      if (file_3 != Ptr.null) then
        let t12 : Ptr ← Ptr.add file_3 1 (SInt.toInt (0 : I32))
        let t13 : I8 ← Mem.load I8 t12
        t14 := ((SInt.toS 32 t13) != 0)
      if t14 then
        let t15 : Ptr ← Ext.mp_get_user_path.call temp_1 global_v file_3
        file_3 := t15
      let t16 : Ptr ← Stream.Cookies_c.cookies_lavf fuel temp_1 global_v log_v file_3
      let mut cookies_4 : Ptr := t16
      let mut t19 : Bool := false
      if (cookies_4 != Ptr.null) then
        let t17 : Ptr ← Ptr.add cookies_4 1 (SInt.toInt (0 : I32))
        let t18 : I8 ← Mem.load I8 t17
        t19 := ((SInt.toS 32 t18) != 0)
      if t19 then
        let t20 : I32 ← Ext.av_dict_set.call dict_v Statics.str_7 cookies_4 (0 : I32)
        pure ()
    let t21 : Ptr ← Ptr.add opts_2 1 40
    let t22 : Bool ← Mem.load Bool t21
    let t23 : I32 ← Ext.av_dict_set.call dict_v Statics.str_244 (if ((SInt.ofBool 32 t22) != 0) then Statics.str_245 else Statics.str_246) (0 : I32)
    let t24 : Ptr ← Ptr.add opts_2 1 48
    let t25 : Ptr ← Mem.load Ptr t24
    if (t25 != Ptr.null) then
      let t26 : Ptr ← Ptr.add opts_2 1 48
      let t27 : Ptr ← Mem.load Ptr t26
      let t28 : Ptr ← Ext.mp_get_user_path.call temp_1 global_v t27
      let mut file_5 : Ptr := t28
      let t29 : I32 ← Ext.av_dict_set.call dict_v Statics.str_247 file_5 (0 : I32)
      pure ()
    let t30 : Ptr ← Ptr.add opts_2 1 56
    let t31 : Ptr ← Mem.load Ptr t30
    if (t31 != Ptr.null) then
      let t32 : Ptr ← Ptr.add opts_2 1 56
      let t33 : Ptr ← Mem.load Ptr t32
      let t34 : Ptr ← Ext.mp_get_user_path.call temp_1 global_v t33
      let mut file_6 : Ptr := t34
      let t35 : I32 ← Ext.av_dict_set.call dict_v Statics.str_248 file_6 (0 : I32)
      pure ()
    let t36 : Ptr ← Ptr.add opts_2 1 64
    let t37 : Ptr ← Mem.load Ptr t36
    if (t37 != Ptr.null) then
      let t38 : Ptr ← Ptr.add opts_2 1 64
      let t39 : Ptr ← Mem.load Ptr t38
      let t40 : Ptr ← Ext.mp_get_user_path.call temp_1 global_v t39
      let mut file_7 : Ptr := t40
      let t41 : I32 ← Ext.av_dict_set.call dict_v Statics.str_249 file_7 (0 : I32)
      pure ()
    let t42 : Ptr ← Talloc.ta_xstrdup temp_1 Statics.str_62
    let mut cust_headers_8 : Ptr := t42
    let t43 : Ptr ← Ptr.add opts_2 1 24
    let t44 : Ptr ← Mem.load Ptr t43
    if (t44 != Ptr.null) then
      let t45 : Ptr ← Ptr.add opts_2 1 24
      let t46 : Ptr ← Mem.load Ptr t45
      let t47 : Ptr ← Ext.ta_talloc_asprintf_append.call cust_headers_8 Statics.str_250 [(VArg.ptr "char" t46)]
      cust_headers_8 := t47
    let t48 : Ptr ← Ptr.add opts_2 1 32
    let t49 : Ptr ← Mem.load Ptr t48
    if (t49 != Ptr.null) then
      let mut n_9 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t50 : Ptr ← Ptr.add opts_2 1 32
        let t51 : Ptr ← Mem.load Ptr t50
        let t52 : Ptr ← Ptr.add t51 8 (SInt.toInt n_9)
        let t53 : Ptr ← Mem.load Ptr t52
        if !(t53 != Ptr.null) then break
        for _ in Once.mk do
          let t54 : Ptr ← Ptr.add opts_2 1 32
          let t55 : Ptr ← Mem.load Ptr t54
          let t56 : Ptr ← Ptr.add t55 8 (SInt.toInt n_9)
          let t57 : Ptr ← Mem.load Ptr t56
          let t58 : Ptr ← Ext.ta_talloc_asprintf_append.call cust_headers_8 Statics.str_251 [(VArg.ptr "char" t57)]
          cust_headers_8 := t58
        let t59 : I32 := n_9
        let t60 : I32 ← SInt.add t59 1
        n_9 := t60
    let t61 : U64 ← Libc.strlen cust_headers_8
    if (t61 != 0) then
      let t62 : I32 ← Ext.av_dict_set.call dict_v Statics.str_252 cust_headers_8 (0 : I32)
      pure ()
    let t63 : I32 ← Ext.av_dict_set.call dict_v Statics.str_253 Statics.str_245 (0 : I32)
    let t64 : Ptr ← Ptr.add opts_2 1 72
    let t65 : F64 ← Mem.load F64 t64
    let t66 : F64 ← F64.ofS (0 : I32)
    if (decide (t65 > t66)) then
      let mut t68 : Bool := false
      if (target_fmt_v != Ptr.null) then
        let t67 : I32 ← Libc.strcmp target_fmt_v Statics.str_254
        t68 := (t67 == (0 : I32))
      if t68 then
        Ext.mp_msg.call log_v (5 : I32) Statics.str_255 []
      else
        Mem.undefine buf_10 80
        let t69 : Ptr ← Ptr.add opts_2 1 72
        let t70 : F64 ← Mem.load F64 t69
        let t71 : I64 ← F64.toS 64 (t70 * (Float.ofBits 0x412e848000000000))
        let t72 : I32 ← Ext.snprintf.call buf_10 (80 : U64) Statics.str_256 [(VArg.sint "long long" t71)]
        let t73 : I32 ← Ext.av_dict_set.call dict_v Statics.str_257 buf_10 (0 : I32)
        pure ()
    let t74 : Ptr ← Ptr.add opts_2 1 80
    let t75 : Ptr ← Mem.load Ptr t74
    let mut t80 : Bool := false
    if (t75 != Ptr.null) then
      let t76 : Ptr ← Ptr.add opts_2 1 80
      let t77 : Ptr ← Mem.load Ptr t76
      let t78 : Ptr ← Ptr.add t77 1 (SInt.toInt (0 : I32))
      let t79 : I8 ← Mem.load I8 t78
      t80 := ((SInt.toS 32 t79) != 0)
    if t80 then
      let t81 : Ptr ← Ptr.add opts_2 1 80
      let t82 : Ptr ← Mem.load Ptr t81
      let t83 : I32 ← Ext.av_dict_set.call dict_v Statics.str_258 t82 (0 : I32)
      pure ()
    let t84 : Ptr ← Ext.mp_get_config_group.call temp_1 global_v Statics.g_stream_lavf_conf
    let mut lavf_opts_11 : Ptr := t84
    let t85 : Ptr ← Mem.load Ptr lavf_opts_11
    Common.Av_common_c.mp_set_avdict fuel dict_v t85
    Talloc.ta_free temp_1
    pure ()
    : M Unit)
  Mem.popFrame [buf_10]
  pure result

/-- C function `get_safe_protocols`, ../.mpv/stream/stream_lavf.c:249.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def get_safe_protocols [Ext.mp_get_lavf_demuxers] [Ext.mp_get_lavf_protocols] (fuel : Nat) : M Ptr := do
  let mut num_1 : I32 := (0 : I32)
  let mut protocols_2 : Ptr := Ptr.null
  let t1 : Ptr ← Ext.mp_get_lavf_demuxers.call
  let mut ffmpeg_demuxers_3 : Ptr := t1
  let t2 : Ptr ← Ext.mp_get_lavf_protocols.call
  let mut ffmpeg_protos_4 : Ptr := t2
  let mut i_5 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
    let t4 : Ptr ← Mem.load Ptr t3
    if !(t4 != Ptr.null) then break
    for _ in Once.mk do
      let mut j_6 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t5 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 8 (SInt.toInt j_6)
        let t6 : Ptr ← Mem.load Ptr t5
        if !(t6 != Ptr.null) then break
        let mut j34 := false
        for _ in Once.mk do
          let t7 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
          let t8 : Ptr ← Mem.load Ptr t7
          let t9 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 8 (SInt.toInt j_6)
          let t10 : Ptr ← Mem.load Ptr t9
          let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt (0 : I32))
          let t12 : Ptr ← Mem.load Ptr t11
          let t13 : I32 ← Libc.strcmp t8 t12
          if (t13 != (0 : I32)) then
            break
          let mut k_7 : I32 := (0 : I32)
          for _ in Fuel.mk fuel do
            let t14 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 8 (SInt.toInt j_6)
            let t15 : Ptr ← Mem.load Ptr t14
            let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt k_7)
            let t17 : Ptr ← Mem.load Ptr t16
            if !(t17 != Ptr.null) then break
            for _ in Once.mk do
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  for _ in Fuel.mk fuel do
                    for _ in Once.mk do
                      let mut nextidx__8 : U64 := (SInt.toU 64 num_1)
                      let t18 : U64 ← Talloc.ta_get_size protocols_2
                      let t19 : U64 ← UInt.div t18 (8 : U64)
                      if (decide (nextidx__8 ≥ t19)) then
                        for _ in Fuel.mk fuel do
                          for _ in Once.mk do
                            let t20 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__8
                            let t21 : U64 ← Talloc.ta_calc_array_size (8 : U64) t20
                            let t22 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t21
                            let t23 : Ptr ← Talloc.ta_dbg_set_loc t22 Statics.str_259
                            protocols_2 := t23
                          if !((0 : I32) != 0) then break
                    if !((0 : I32) != 0) then break
                  let t24 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
                  let t25 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_safe_protos 8 (SInt.toInt j_6)
                  let t26 : Ptr ← Mem.load Ptr t25
                  let t27 : Ptr ← Ptr.add t26 8 (SInt.toInt k_7)
                  let t28 : Ptr ← Mem.load Ptr t27
                  let t29 : Ptr ← Talloc.ta_xstrdup protocols_2 t28
                  Mem.store t24 t29
                  let t30 : I32 := num_1
                  let t31 : I32 ← SInt.add t30 1
                  num_1 := t31
                if !((0 : I32) != 0) then break
            let t32 : I32 := k_7
            let t33 : I32 ← SInt.add t32 1
            k_7 := t33
          j34 := true
          break
        if j34 then break
        let t35 : I32 := j_6
        let t36 : I32 ← SInt.add t35 1
        j_6 := t36
    let t37 : I32 := i_5
    let t38 : I32 ← SInt.add t37 1
    i_5 := t38
  let mut i_9 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t39 : Ptr ← Ptr.add ffmpeg_demuxers_3 8 (SInt.toInt i_9)
    let t40 : Ptr ← Mem.load Ptr t39
    if !(t40 != Ptr.null) then break
    let mut j64 := false
    for _ in Once.mk do
      let t41 : Ptr ← Ptr.add ffmpeg_demuxers_3 8 (SInt.toInt i_9)
      let t42 : Ptr ← Mem.load Ptr t41
      let t43 : I32 ← Libc.strcmp Statics.str_254 t42
      if (t43 == (0 : I32)) then
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let mut nextidx__10 : U64 := (SInt.toU 64 num_1)
                let t44 : U64 ← Talloc.ta_get_size protocols_2
                let t45 : U64 ← UInt.div t44 (8 : U64)
                if (decide (nextidx__10 ≥ t45)) then
                  for _ in Fuel.mk fuel do
                    for _ in Once.mk do
                      let t46 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__10
                      let t47 : U64 ← Talloc.ta_calc_array_size (8 : U64) t46
                      let t48 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t47
                      let t49 : Ptr ← Talloc.ta_dbg_set_loc t48 Statics.str_260
                      protocols_2 := t49
                    if !((0 : I32) != 0) then break
              if !((0 : I32) != 0) then break
            let t50 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
            let t51 : Ptr ← Talloc.ta_xstrdup protocols_2 Statics.str_254
            Mem.store t50 t51
            let t52 : I32 := num_1
            let t53 : I32 ← SInt.add t52 1
            num_1 := t53
          if !((0 : I32) != 0) then break
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let mut nextidx__11 : U64 := (SInt.toU 64 num_1)
                let t54 : U64 ← Talloc.ta_get_size protocols_2
                let t55 : U64 ← UInt.div t54 (8 : U64)
                if (decide (nextidx__11 ≥ t55)) then
                  for _ in Fuel.mk fuel do
                    for _ in Once.mk do
                      let t56 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__11
                      let t57 : U64 ← Talloc.ta_calc_array_size (8 : U64) t56
                      let t58 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t57
                      let t59 : Ptr ← Talloc.ta_dbg_set_loc t58 Statics.str_261
                      protocols_2 := t59
                    if !((0 : I32) != 0) then break
              if !((0 : I32) != 0) then break
            let t60 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
            let t61 : Ptr ← Talloc.ta_xstrdup protocols_2 Statics.str_262
            Mem.store t60 t61
            let t62 : I32 := num_1
            let t63 : I32 ← SInt.add t62 1
            num_1 := t63
          if !((0 : I32) != 0) then break
        j64 := true
        break
    if j64 then break
    let t65 : I32 := i_9
    let t66 : I32 ← SInt.add t65 1
    i_9 := t66
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let mut nextidx__12 : U64 := (SInt.toU 64 num_1)
          let t67 : U64 ← Talloc.ta_get_size protocols_2
          let t68 : U64 ← UInt.div t67 (8 : U64)
          if (decide (nextidx__12 ≥ t68)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t69 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__12
                let t70 : U64 ← Talloc.ta_calc_array_size (8 : U64) t69
                let t71 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t70
                let t72 : Ptr ← Talloc.ta_dbg_set_loc t71 Statics.str_263
                protocols_2 := t72
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t73 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
      let t74 : Ptr := Ptr.null
      Mem.store t73 t74
      let t75 : I32 := num_1
      let t76 : I32 ← SInt.add t75 1
      num_1 := t76
    if !((0 : I32) != 0) then break
  Talloc.ta_free ffmpeg_demuxers_3
  Talloc.ta_free ffmpeg_protos_4
  return protocols_2

/-- C function `get_unsafe_protocols`, ../.mpv/stream/stream_lavf.c:283.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def get_unsafe_protocols [Ext.mp_get_lavf_demuxers] [Ext.mp_get_lavf_protocols] (fuel : Nat) : M Ptr := do
  let mut num_1 : I32 := (0 : I32)
  let mut protocols_2 : Ptr := Ptr.null
  let t1 : Ptr ← Stream.Stream_lavf_c.get_safe_protocols fuel
  let mut safe_protocols_3 : Ptr := t1
  let t2 : Ptr ← Ext.mp_get_lavf_protocols.call
  let mut ffmpeg_protos_4 : Ptr := t2
  let mut i_5 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
    let t4 : Ptr ← Mem.load Ptr t3
    if !(t4 != Ptr.null) then break
    for _ in Once.mk do
      let mut safe_protocol_6 : Bool := ((0 : I32) != 0)
      let mut j_7 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t5 : Ptr ← Ptr.add safe_protocols_3 8 (SInt.toInt j_7)
        let t6 : Ptr ← Mem.load Ptr t5
        if !(t6 != Ptr.null) then break
        let mut j13 := false
        for _ in Once.mk do
          let t7 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
          let t8 : Ptr ← Mem.load Ptr t7
          let t9 : Ptr ← Ptr.add safe_protocols_3 8 (SInt.toInt j_7)
          let t10 : Ptr ← Mem.load Ptr t9
          let t11 : I32 ← Libc.strcmp t8 t10
          if (t11 == (0 : I32)) then
            let t12 : Bool := ((1 : I32) != 0)
            safe_protocol_6 := t12
            j13 := true
            break
        if j13 then break
        let t14 : I32 := j_7
        let t15 : I32 ← SInt.add t14 1
        j_7 := t15
      let t16 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
      let t17 : Ptr ← Mem.load Ptr t16
      let t18 : I32 ← Libc.strcmp t17 Statics.str_264
      let mut t22 : Bool := true
      if !(t18 == (0 : I32)) then
        let t19 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
        let t20 : Ptr ← Mem.load Ptr t19
        let t21 : I32 ← Libc.strcmp t20 Statics.str_265
        t22 := (t21 == (0 : I32))
      if t22 then
        break
      if (!safe_protocol_6) then
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let mut nextidx__8 : U64 := (SInt.toU 64 num_1)
                let t23 : U64 ← Talloc.ta_get_size protocols_2
                let t24 : U64 ← UInt.div t23 (8 : U64)
                if (decide (nextidx__8 ≥ t24)) then
                  for _ in Fuel.mk fuel do
                    for _ in Once.mk do
                      let t25 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__8
                      let t26 : U64 ← Talloc.ta_calc_array_size (8 : U64) t25
                      let t27 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t26
                      let t28 : Ptr ← Talloc.ta_dbg_set_loc t27 Statics.str_266
                      protocols_2 := t28
                    if !((0 : I32) != 0) then break
              if !((0 : I32) != 0) then break
            let t29 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
            let t30 : Ptr ← Ptr.add ffmpeg_protos_4 8 (SInt.toInt i_5)
            let t31 : Ptr ← Mem.load Ptr t30
            let t32 : Ptr ← Talloc.ta_xstrdup protocols_2 t31
            Mem.store t29 t32
            let t33 : I32 := num_1
            let t34 : I32 ← SInt.add t33 1
            num_1 := t34
          if !((0 : I32) != 0) then break
    let t35 : I32 := i_5
    let t36 : I32 ← SInt.add t35 1
    i_5 := t36
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let mut nextidx__9 : U64 := (SInt.toU 64 num_1)
          let t37 : U64 ← Talloc.ta_get_size protocols_2
          let t38 : U64 ← UInt.div t37 (8 : U64)
          if (decide (nextidx__9 ≥ t38)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t39 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__9
                let t40 : U64 ← Talloc.ta_calc_array_size (8 : U64) t39
                let t41 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t40
                let t42 : Ptr ← Talloc.ta_dbg_set_loc t41 Statics.str_267
                protocols_2 := t42
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t43 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
      let t44 : Ptr ← Talloc.ta_xstrdup protocols_2 Statics.str_116
      Mem.store t43 t44
      let t45 : I32 := num_1
      let t46 : I32 ← SInt.add t45 1
      num_1 := t46
    if !((0 : I32) != 0) then break
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let mut nextidx__10 : U64 := (SInt.toU 64 num_1)
          let t47 : U64 ← Talloc.ta_get_size protocols_2
          let t48 : U64 ← UInt.div t47 (8 : U64)
          if (decide (nextidx__10 ≥ t48)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t49 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__10
                let t50 : U64 ← Talloc.ta_calc_array_size (8 : U64) t49
                let t51 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t50
                let t52 : Ptr ← Talloc.ta_dbg_set_loc t51 Statics.str_268
                protocols_2 := t52
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t53 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
      let t54 : Ptr ← Talloc.ta_xstrdup protocols_2 Statics.str_221
      Mem.store t53 t54
      let t55 : I32 := num_1
      let t56 : I32 ← SInt.add t55 1
      num_1 := t56
    if !((0 : I32) != 0) then break
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let mut nextidx__11 : U64 := (SInt.toU 64 num_1)
          let t57 : U64 ← Talloc.ta_get_size protocols_2
          let t58 : U64 ← UInt.div t57 (8 : U64)
          if (decide (nextidx__11 ≥ t58)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t59 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__11
                let t60 : U64 ← Talloc.ta_calc_array_size (8 : U64) t59
                let t61 : Ptr ← Talloc.ta_xrealloc_size Ptr.null protocols_2 t60
                let t62 : Ptr ← Talloc.ta_dbg_set_loc t61 Statics.str_269
                protocols_2 := t62
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t63 : Ptr ← Ptr.add protocols_2 8 (SInt.toInt num_1)
      let t64 : Ptr := Ptr.null
      Mem.store t63 t64
      let t65 : I32 := num_1
      let t66 : I32 ← SInt.add t65 1
      num_1 := t66
    if !((0 : I32) != 0) then break
  Talloc.ta_free ffmpeg_protos_4
  Talloc.ta_free safe_protocols_3
  return protocols_2

/-- C function `normalize_url`, ../.mpv/stream/stream_lavf.c:319.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def normalize_url [Adjacency] [Ext.bstr_split_tok] [Ext.bstrcmp] (fuel : Nat) (ta_parent : Ptr) (filename : Ptr) : M Ptr := do
  let proto_1 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut ta_parent_v : Ptr := ta_parent
    let mut filename_v : Ptr := filename
    let t1 : Agg ← Misc.Bstr_h.bstr0 fuel filename_v
    let t2 : Agg ← Misc.Path_utils_c.mp_split_proto fuel t1 Ptr.null
    Mem.storeAgg proto_1 t2 8
    let mut n_2 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t3 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_http_like 8 (SInt.toInt n_2)
      let t4 : Ptr ← Mem.load Ptr t3
      if !(t4 != Ptr.null) then break
      for _ in Once.mk do
        let t5 : Agg ← Mem.loadAgg proto_1 16 8
        let t6 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_http_like 8 (SInt.toInt n_2)
        let t7 : Ptr ← Mem.load Ptr t6
        let t8 : Bool ← Misc.Bstr_h.bstr_equals0 fuel t5 t7
        if t8 then
          let t9 : Ptr ← Stream.Stream_c.mp_url_escape fuel ta_parent_v filename_v Statics.str_270
          return t9
      let t10 : I32 := n_2
      let t11 : I32 ← SInt.add t10 1
      n_2 := t11
    return filename_v
    : M Ptr)
  Mem.popFrame [proto_1]
  pure result

/-- C function `open_f`, ../.mpv/stream/stream_lavf.c:331.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open_f [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.av_dict_free] [Ext.av_dict_get] [Ext.av_dict_set] [Ext.av_free] [Ext.av_opt_get] [Ext.avio_open2] [Ext.bstr_eatstart] [Ext.bstr_split_tok] [Ext.bstrcmp] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_get_user_path] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.snprintf] [Ext.strncasecmp] [Ext.ta_asprintf] [Ext.ta_talloc_asprintf_append] [Ext.ta_talloc_asprintf_append_buffer] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (stream : Ptr) : M I32 := do
  let avio_1 ← Mem.alloca 8 8
  let res_2 ← Mem.alloca 4 4
  let dict_3 ← Mem.alloca 8 8
  let temp_4 ← Mem.alloca 8 8
  let flags_5 ← Mem.alloca 4 4
  let filename_6 ← Mem.alloca 8 8
  let lavf_demuxer_8 ← Mem.alloca 8 8
  let b_filename_9 ← Mem.alloca 16 8
  let cb_10 ← Mem.alloca 16 8
  let err_11 ← Mem.alloca 4 4
  let mt_12 ← Mem.alloca 8 8
  let location_13 ← Mem.alloca 8 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    for _ in Once.mk do
      Mem.store avio_1 Ptr.null
      Mem.store res_2 (0 : I32)
      Mem.store dict_3 Ptr.null
      let t1 : Ptr ← Talloc.ta_new_context Ptr.null
      let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
      Mem.store temp_4 t2
      let t3 : Ptr ← Ptr.add stream_v 1 24
      let t4 : Ptr := Ptr.null
      Mem.store t3 t4
      let t5 : Ptr ← Ptr.add stream_v 1 144
      let t6 : Bool := ((0 : I32) != 0)
      let t7 : Nat ← Mem.storeBits t5 1 1 (if t6 then 1 else 0)
      let t8 : Ptr ← Ptr.add stream_v 1 68
      let t9 : I32 ← Mem.load I32 t8
      let t10 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
      Mem.store flags_5 (if (t9 == t10) then (2 : I32) else (1 : I32))
      let t11 : Ptr ← Ptr.add stream_v 1 88
      let t12 : Ptr ← Mem.load Ptr t11
      Mem.store filename_6 t12
      let t13 : Ptr ← Mem.load Ptr filename_6
      if (!(t13 != Ptr.null)) then
        let t14 : Ptr ← Ptr.add stream_v 1 152
        let t15 : Ptr ← Mem.load Ptr t14
        Ext.mp_msg.call t15 (1 : I32) Statics.str_271 []
        break
      let mut i_7 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t16 : U64 ← UInt.div (16 : U64) (8 : U64)
        if !(decide ((SInt.toU 64 i_7) < t16)) then break
        for _ in Once.mk do
          let t17 : Ptr ← Mem.load Ptr filename_6
          let t18 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_prefix 8 (SInt.toInt i_7)
          let t19 : Ptr ← Mem.load Ptr t18
          let t20 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_prefix 8 (SInt.toInt i_7)
          let t21 : Ptr ← Mem.load Ptr t20
          let t22 : U64 ← Libc.strlen t21
          let t23 : I32 ← Libc.strncmp t17 t19 t22
          if (!(t23 != 0)) then
            let t24 : Ptr ← Mem.load Ptr filename_6
            let t25 : Ptr ← Ptr.add Statics.g_Stream_Stream_lavf_c_prefix 8 (SInt.toInt i_7)
            let t26 : Ptr ← Mem.load Ptr t25
            let t27 : U64 ← Libc.strlen t26
            let t28 : Ptr ← Ptr.add t24 1 (UInt.toInt t27)
            Mem.store filename_6 t28
        let t29 : I32 := i_7
        let t30 : I32 ← SInt.add t29 1
        i_7 := t30
      Mem.store lavf_demuxer_8 Ptr.null
      let t31 : Ptr ← Mem.load Ptr filename_6
      let t32 : I32 ← Libc.strncmp t31 Statics.str_272 (SInt.toU 64 (5 : I32))
      let mut t35 : Bool := true
      if !(!(t32 != 0)) then
        let t33 : Ptr ← Mem.load Ptr filename_6
        let t34 : I32 ← Libc.strncmp t33 Statics.str_273 (SInt.toU 64 (6 : I32))
        t35 := (!(t34 != 0))
      if t35 then
        let t36 : Ptr := Statics.str_254
        Mem.store lavf_demuxer_8 t36
      else
        let t37 : Ptr ← Mem.load Ptr filename_6
        let t38 : I32 ← Libc.strncmp t37 Statics.str_274 (SInt.toU 64 (4 : I32))
        if (!(t38 != 0)) then
          let t39 : Ptr := Statics.str_111
          Mem.store lavf_demuxer_8 t39
      let t40 : Ptr ← Mem.load Ptr lavf_demuxer_8
      if (t40 != Ptr.null) then
        let t41 : Ptr ← Ptr.add stream_v 1 128
        let t42 : Ptr := Statics.str_221
        Mem.store t41 t42
        let t43 : Ptr ← Ptr.add stream_v 1 136
        let t44 : Ptr ← Mem.load Ptr lavf_demuxer_8
        Mem.store t43 t44
        let t45 : Ptr ← Ptr.add stream_v 1 144
        let t46 : Bool := ((1 : I32) != 0)
        let t47 : Nat ← Mem.storeBits t45 0 1 (if t46 then 1 else 0)
        let t48 : Ptr ← Mem.load Ptr stream_v
        let t49 : Ptr ← Ptr.add t48 1 44
        let t50 : I32 ← Mem.load I32 t49
        let t51 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
        if (t50 == t51) then
          let t52 : Ptr ← Ptr.add stream_v 1 144
          let t53 : Bool := ((1 : I32) != 0)
          let t54 : Nat ← Mem.storeBits t52 3 1 (if t53 then 1 else 0)
          pure ()
        let t55 : Ptr ← Mem.load Ptr temp_4
        Talloc.ta_free t55
        return (1 : I32)
      let t56 : Ptr ← Mem.load Ptr filename_6
      let t57 : Agg ← Misc.Bstr_h.bstr0 fuel t56
      Mem.storeAgg b_filename_9 t57 8
      let t58 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_275
      let mut t60 : Bool := true
      if !((SInt.ofBool 32 t58) != 0) then
        let t59 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_276
        t60 := ((SInt.ofBool 32 t59) != 0)
      if t60 then
        let t61 : Ptr ← Mem.load Ptr temp_4
        let t62 : Ptr ← Ptr.add b_filename_9 1 8
        let t63 : U64 ← Mem.load U64 t62
        let t64 : Ptr ← Mem.load Ptr b_filename_9
        let mut t66 : Ptr := default
        if (t64 != Ptr.null) then
          let t65 : Ptr ← Mem.load Ptr b_filename_9
          t66 := t65
        else
          t66 := Statics.str_62
        let t67 : Ptr ← Ext.ta_asprintf.call t61 Statics.str_277 [(VArg.sint "int" (UInt.toS 32 t63)), (VArg.ptr "char" t66)]
        let t68 : Ptr ← Ta.Ta_h.ta_oom_s fuel t67
        Mem.store filename_6 t68
      else
        let t69 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_278
        let mut t71 : Bool := true
        if !((SInt.ofBool 32 t69) != 0) then
          let t70 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_279
          t71 := ((SInt.ofBool 32 t70) != 0)
        if t71 then
          let t72 : Ptr ← Mem.load Ptr temp_4
          let t73 : Ptr ← Ptr.add b_filename_9 1 8
          let t74 : U64 ← Mem.load U64 t73
          let t75 : Ptr ← Mem.load Ptr b_filename_9
          let mut t77 : Ptr := default
          if (t75 != Ptr.null) then
            let t76 : Ptr ← Mem.load Ptr b_filename_9
            t77 := t76
          else
            t77 := Statics.str_62
          let t78 : Ptr ← Ext.ta_asprintf.call t72 Statics.str_280 [(VArg.sint "int" (UInt.toS 32 t74)), (VArg.ptr "char" t77)]
          let t79 : Ptr ← Ta.Ta_h.ta_oom_s fuel t78
          Mem.store filename_6 t79
        else
          let t80 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_281
          let mut t82 : Bool := true
          if !((SInt.ofBool 32 t80) != 0) then
            let t81 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel b_filename_9 Statics.str_282
            t82 := ((SInt.ofBool 32 t81) != 0)
          if t82 then
            let t83 : Ptr ← Mem.load Ptr temp_4
            let t84 : Ptr ← Ptr.add b_filename_9 1 8
            let t85 : U64 ← Mem.load U64 t84
            let t86 : Ptr ← Mem.load Ptr b_filename_9
            let mut t88 : Ptr := default
            if (t86 != Ptr.null) then
              let t87 : Ptr ← Mem.load Ptr b_filename_9
              t88 := t87
            else
              t88 := Statics.str_62
            let t89 : Ptr ← Ext.ta_asprintf.call t83 Statics.str_283 [(VArg.sint "int" (UInt.toS 32 t85)), (VArg.ptr "char" t88)]
            let t90 : Ptr ← Ta.Ta_h.ta_oom_s fuel t89
            Mem.store filename_6 t90
      let t91 : I32 ← Ext.av_dict_set.call dict_3 Statics.str_284 Statics.str_245 (0 : I32)
      let t92 : I32 ← Ext.av_dict_set.call dict_3 Statics.str_285 Statics.str_286 (0 : I32)
      let t93 : Ptr ← Ptr.add stream_v 1 160
      let t94 : Ptr ← Mem.load Ptr t93
      let t95 : Ptr ← Ptr.add stream_v 1 152
      let t96 : Ptr ← Mem.load Ptr t95
      Stream.Stream_lavf_c.mp_setup_av_network_options fuel dict_3 Ptr.null t94 t96
      Mem.store cb_10 (Ptr.fn "Stream.Stream_lavf_c.interrupt_cb")
      let t97 : Ptr ← Ptr.add cb_10 1 8
      Mem.store t97 stream_v
      let t98 : Ptr ← Mem.load Ptr filename_6
      let t99 : Ptr ← Stream.Stream_lavf_c.normalize_url fuel stream_v t98
      Mem.store filename_6 t99
      let t100 : Ptr ← Mem.load Ptr filename_6
      let t101 : I32 ← Libc.strncmp t100 Statics.str_99 (SInt.toU 64 (4 : I32))
      if (t101 == (0 : I32)) then
        let t102 : Ptr ← Ptr.add stream_v 1 128
        let t103 : Ptr := Statics.str_221
        Mem.store t102 t103
        let t104 : Ptr ← Ptr.add stream_v 1 136
        let t105 : Ptr := Statics.str_287
        Mem.store t104 t105
        let t106 : I32 ← Ext.av_dict_set.call dict_3 Statics.str_257 Statics.str_246 (0 : I32)
        pure ()
      let t107 : Ptr ← Mem.load Ptr filename_6
      let t108 : I32 ← Mem.load I32 flags_5
      let t109 : I32 ← Ext.avio_open2.call avio_1 t107 t108 cb_10 dict_3
      Mem.store err_11 t109
      let t110 : I32 ← Mem.load I32 err_11
      if (decide (t110 < (0 : I32))) then
        let t111 : I32 ← Mem.load I32 err_11
        let t112 : I32 ← SInt.shl (80 : I32) (SInt.toInt (8 : I32))
        let t113 : I32 ← SInt.shl (82 : I32) (SInt.toInt (16 : I32))
        let t114 : U32 ← UInt.shl (SInt.toU 32 (79 : I32)) (SInt.toInt (24 : I32))
        let t115 : I32 ← SInt.neg (UInt.toS 32 (UInt.bor (SInt.toU 32 (SInt.bor (SInt.bor (248 : I32) t112) t113)) t114))
        if (t111 == t115) then
          let t116 : Ptr ← Ptr.add stream_v 1 152
          let t117 : Ptr ← Mem.load Ptr t116
          Ext.mp_msg.call t117 (1 : I32) Statics.str_288 []
        break
      let t118 : Ptr ← Ptr.add stream_v 1 152
      let t119 : Ptr ← Mem.load Ptr t118
      let t120 : Ptr ← Mem.load Ptr dict_3
      Common.Av_common_c.mp_avdict_print_unset fuel t119 (5 : I32) t120
      let t121 : Ptr ← Mem.load Ptr avio_1
      let t122 : Ptr ← Mem.load Ptr t121
      if (t122 != Ptr.null) then
        Mem.store mt_12 Ptr.null
        let t123 : Ptr ← Mem.load Ptr avio_1
        let t124 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
        let t125 : I32 ← Ext.av_opt_get.call t123 Statics.str_289 t124 mt_12
        if (decide (t125 ≥ (0 : I32))) then
          let t126 : Ptr ← Ptr.add stream_v 1 112
          let t127 : Ptr ← Mem.load Ptr mt_12
          let t128 : Ptr ← Talloc.ta_xstrdup stream_v t127
          Mem.store t126 t128
          let t129 : Ptr ← Mem.load Ptr mt_12
          Ext.av_free.call t129
        Mem.store location_13 Ptr.null
        let t130 : Ptr ← Mem.load Ptr avio_1
        let t131 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
        let t132 : I32 ← Ext.av_opt_get.call t130 Statics.str_290 t131 location_13
        if (decide (t132 ≥ (0 : I32))) then
          let t133 : Ptr ← Mem.load Ptr location_13
          let t134 : U8 ← Mem.load U8 t133
          if (t134 != 0) then
            let t135 : Ptr ← Ptr.add stream_v 1 104
            let t136 : Ptr ← Mem.load Ptr location_13
            let t137 : Ptr ← Talloc.ta_xstrdup stream_v t136
            Mem.store t135 t137
          let t138 : Ptr ← Mem.load Ptr location_13
          Ext.av_free.call t138
      let t139 : Ptr ← Ptr.add stream_v 1 80
      let t140 : Ptr ← Mem.load Ptr avio_1
      Mem.store t139 t140
      let t141 : Ptr ← Ptr.add stream_v 1 144
      let t142 : Ptr ← Mem.load Ptr avio_1
      let t143 : Ptr ← Ptr.add t142 1 144
      let t144 : I32 ← Mem.load I32 t143
      let t145 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
      let t146 : Bool := ((SInt.band t144 t145) != 0)
      let t147 : Nat ← Mem.storeBits t141 1 1 (if t146 then 1 else 0)
      let t148 : Ptr ← Ptr.add stream_v 1 24
      let t149 : Ptr ← Ptr.add stream_v 1 144
      let t150 : Nat ← Mem.loadBits t149 1 1
      let t151 : Ptr := (if ((SInt.ofBool 32 (t150 != 0)) != 0) then (Ptr.fn "Stream.Stream_lavf_c.seek") else Ptr.null)
      Mem.store t148 t151
      let t152 : Ptr ← Ptr.add stream_v 1 8
      let t153 : Ptr := (Ptr.fn "Stream.Stream_lavf_c.fill_buffer")
      Mem.store t152 t153
      let t154 : Ptr ← Ptr.add stream_v 1 16
      let t155 : Ptr := (Ptr.fn "Stream.Stream_lavf_c.write_buffer")
      Mem.store t154 t155
      let t156 : Ptr ← Ptr.add stream_v 1 32
      let t157 : Ptr := (Ptr.fn "Stream.Stream_lavf_c.get_size")
      Mem.store t156 t157
      let t158 : Ptr ← Ptr.add stream_v 1 40
      let t159 : Ptr := (Ptr.fn "Stream.Stream_lavf_c.control")
      Mem.store t158 t159
      let t160 : Ptr ← Ptr.add stream_v 1 48
      let t161 : Ptr := (Ptr.fn "Stream.Stream_lavf_c.close_f")
      Mem.store t160 t161
      let t162 : Ptr ← Ptr.add stream_v 1 144
      let t163 : Bool := ((1 : I32) != 0)
      let t164 : Nat ← Mem.storeBits t162 0 1 (if t163 then 1 else 0)
      let t165 : Ptr ← Mem.load Ptr stream_v
      let t166 : Ptr ← Ptr.add t165 1 44
      let t167 : I32 ← Mem.load I32 t166
      let t168 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
      if (t167 == t168) then
        let t169 : Ptr ← Ptr.add stream_v 1 144
        let t170 : Bool := ((1 : I32) != 0)
        let t171 : Nat ← Mem.storeBits t169 3 1 (if t170 then 1 else 0)
        pure ()
      let t172 : I32 := (1 : I32)
      Mem.store res_2 t172
    Ext.av_dict_free.call dict_3
    let t173 : Ptr ← Mem.load Ptr temp_4
    Talloc.ta_free t173
    let t174 : I32 ← Mem.load I32 res_2
    return t174
    : M I32)
  Mem.popFrame [avio_1, res_2, dict_3, temp_4, flags_5, filename_6, lavf_demuxer_8, b_filename_9, cb_10, err_11, mt_12, location_13]
  pure result

end Stream.Stream.Stream_lavf_c
