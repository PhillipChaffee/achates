import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
import Stream.Misc.Path_utils_c
import Stream.Stream.Stream_c
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_slice_c

/-- C function `fill_buffer`, ../.mpv/stream/stream_slice.c:34.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def fill_buffer [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 8
  let t4 : I64 ← Mem.load I64 t3
  if (t4 != 0) then
    let t5 : Ptr ← Ptr.add s_v 1 56
    let t6 : I64 ← Mem.load I64 t5
    let t7 : I64 ← Mem.load I64 p_1
    let t8 : I64 ← SInt.add t6 t7
    let t9 : Ptr ← Ptr.add p_1 1 8
    let t10 : I64 ← Mem.load I64 t9
    if (decide (t8 ≥ t10)) then
      return (SInt.ofInt 32 (-1))
    let t11 : Ptr ← Ptr.add p_1 1 8
    let t12 : I64 ← Mem.load I64 t11
    let t13 : I64 ← Mem.load I64 p_1
    let t14 : I64 ← SInt.sub t12 t13
    let t15 : Ptr ← Ptr.add s_v 1 56
    let t16 : I64 ← Mem.load I64 t15
    let t17 : I64 ← SInt.sub t14 t16
    let mut t25 : I64 := default
    if (decide ((SInt.toS 64 len_v) > t17)) then
      let t18 : Ptr ← Ptr.add p_1 1 8
      let t19 : I64 ← Mem.load I64 t18
      let t20 : I64 ← Mem.load I64 p_1
      let t21 : I64 ← SInt.sub t19 t20
      let t22 : Ptr ← Ptr.add s_v 1 56
      let t23 : I64 ← Mem.load I64 t22
      let t24 : I64 ← SInt.sub t21 t23
      t25 := t24
    else
      t25 := (SInt.toS 64 len_v)
    let t26 : I32 := (SInt.toS 32 t25)
    len_v := t26
  let t27 : Ptr ← Ptr.add p_1 1 16
  let t28 : Ptr ← Mem.load Ptr t27
  let t29 : I32 ← Stream.Stream_c.stream_read_partial fuel t28 buffer_v len_v
  return t29

/-- C function `seek`, ../.mpv/stream/stream_slice.c:50.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def seek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : I64 ← Mem.load I64 p_1
  let t4 : I64 ← SInt.sub (9223372036854775807 : I64) t3
  if (decide (newpos_v > t4)) then
    return (0 : I32)
  let t5 : Ptr ← Ptr.add p_1 1 16
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : I64 ← Mem.load I64 p_1
  let t8 : I64 ← SInt.add newpos_v t7
  let t9 : Bool ← Stream.Stream_c.stream_seek fuel t6 t8
  return (SInt.ofBool 32 t9)

/-- C function `get_size`, ../.mpv/stream/stream_slice.c:58.
-/
def get_size [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 16
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : I64 ← Stream.Stream_c.stream_get_size fuel t4
  let mut size_2 : I64 := t5
  if (decide (size_2 ≤ (SInt.toS 64 (0 : I32)))) then
    return size_2
  let t6 : I64 ← Mem.load I64 p_1
  if (decide (size_2 ≤ t6)) then
    return (SInt.toS 64 (0 : I32))
  let t7 : Ptr ← Ptr.add p_1 1 8
  let t8 : I64 ← Mem.load I64 t7
  if (t8 != 0) then
    let t9 : Ptr ← Ptr.add p_1 1 8
    let t10 : I64 ← Mem.load I64 t9
    let mut t13 : I64 := default
    if (decide (size_2 > t10)) then
      let t11 : Ptr ← Ptr.add p_1 1 8
      let t12 : I64 ← Mem.load I64 t11
      t13 := t12
    else
      t13 := size_2
    size_2 := t13
  let t14 : I64 ← Mem.load I64 p_1
  let t15 : I64 ← SInt.sub size_2 t14
  return t15

/-- C function `s_close`, ../.mpv/stream/stream_slice.c:71.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
-/
def s_close [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 16
  let t4 : Ptr ← Mem.load Ptr t3
  Stream.Stream_c.free_stream fuel t4
  pure ()

/-- C function `parse_slice_range`, ../.mpv/stream/stream_slice.c:77.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def parse_slice_range [Ext.bstr_split_tok] [Ext.m_option_parse] [Ext.mp_msg] (fuel : Nat) (stream : Ptr) : M I32 := do
  let b_url_2 ← Mem.alloca 16 8
  let proto_with_range_3 ← Mem.alloca 16 8
  let inner_url_4 ← Mem.alloca 16 8
  let range_6 ← Mem.alloca 16 8
  let start_7 ← Mem.alloca 16 8
  let v_end_8 ← Mem.alloca 16 8
  let opt_10 ← Mem.alloca 88 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let t1 : Ptr ← Ptr.add stream_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add stream_v 1 88
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Agg ← Misc.Bstr_h.bstr0 fuel t4
    Mem.storeAgg b_url_2 t5 8
    Mem.undefine proto_with_range_3 16
    Mem.undefine inner_url_4 16
    let t6 : Agg ← Mem.loadAgg b_url_2 16 8
    let t7 : Bool ← Ext.bstr_split_tok.call t6 Statics.str_215 proto_with_range_3 inner_url_4
    let mut has_at_5 : Bool := t7
    if (!has_at_5) then
      let t8 : Ptr ← Ptr.add stream_v 1 152
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : Ptr ← Ptr.add stream_v 1 88
      let t11 : Ptr ← Mem.load Ptr t10
      Ext.mp_msg.call t9 (1 : I32) Statics.str_299 [(VArg.ptr "char" t11)]
      return (0 : I32)
    let t12 : Ptr ← Ptr.add inner_url_4 1 8
    let t13 : U64 ← Mem.load U64 t12
    if (!(t13 != 0)) then
      let t14 : Ptr ← Ptr.add stream_v 1 152
      let t15 : Ptr ← Mem.load Ptr t14
      let t16 : Ptr ← Ptr.add stream_v 1 88
      let t17 : Ptr ← Mem.load Ptr t16
      Ext.mp_msg.call t15 (1 : I32) Statics.str_300 [(VArg.ptr "char" t17)]
      return (0 : I32)
    let t18 : Ptr ← Ptr.add stream_v 1 96
    let t19 : Agg ← Mem.loadAgg inner_url_4 16 8
    let t20 : Ptr ← Misc.Bstr_h.bstrto0 fuel stream_v t19
    Mem.store t18 t20
    let t21 : Agg ← Mem.loadAgg proto_with_range_3 16 8
    let t22 : Agg ← Misc.Path_utils_c.mp_split_proto fuel t21 proto_with_range_3
    let t23 : Agg ← Mem.loadAgg proto_with_range_3 16 8
    Mem.storeAgg range_6 t23 8
    Mem.undefine start_7 16
    Mem.undefine v_end_8 16
    let t24 : Agg ← Mem.loadAgg range_6 16 8
    let t25 : Bool ← Ext.bstr_split_tok.call t24 Statics.str_237 start_7 v_end_8
    let mut has_end_9 : Bool := t25
    let t26 : Ptr ← Ptr.add start_7 1 8
    let t27 : U64 ← Mem.load U64 t26
    if (!(t27 != 0)) then
      let t28 : Ptr ← Ptr.add stream_v 1 152
      let t29 : Ptr ← Mem.load Ptr t28
      let t30 : Ptr ← Ptr.add stream_v 1 88
      let t31 : Ptr ← Mem.load Ptr t30
      Ext.mp_msg.call t29 (1 : I32) Statics.str_301 [(VArg.ptr "char" t31)]
      return (0 : I32)
    let mut t34 : Bool := false
    if ((SInt.ofBool 32 has_end_9) != 0) then
      let t32 : Ptr ← Ptr.add v_end_8 1 8
      let t33 : U64 ← Mem.load U64 t32
      t34 := (!(t33 != 0))
    if t34 then
      let t35 : Ptr ← Ptr.add stream_v 1 152
      let t36 : Ptr ← Mem.load Ptr t35
      let t37 : Ptr ← Ptr.add stream_v 1 88
      let t38 : Ptr ← Mem.load Ptr t37
      Ext.mp_msg.call t36 (1 : I32) Statics.str_302 [(VArg.ptr "char" t38)]
      return (0 : I32)
    Mem.zero opt_10 8
    let t39 : Ptr ← Ptr.add opt_10 1 8
    Mem.store t39 Statics.x_m_option_type_byte_size
    let t40 : Ptr ← Ptr.add opt_10 1 16
    Mem.zero t40 8
    let t41 : Ptr ← Ptr.add opt_10 1 24
    Mem.zero t41 1
    let t42 : Ptr ← Ptr.add opt_10 1 25
    Mem.zero t42 1
    let t43 : Ptr ← Ptr.add opt_10 1 28
    Mem.zero t43 4
    let t44 : Ptr ← Ptr.add opt_10 1 32
    Mem.zero t44 8
    let t45 : Ptr ← Ptr.add opt_10 1 40
    Mem.zero t45 8
    let t46 : Ptr ← Ptr.add opt_10 1 48
    Mem.zero t46 8
    let t47 : Ptr ← Ptr.add opt_10 1 56
    Mem.zero t47 8
    let t48 : Ptr ← Ptr.add opt_10 1 64
    Mem.zero t48 8
    let t49 : Ptr ← Ptr.add opt_10 1 72
    Mem.zero t49 8
    let t50 : Ptr ← Ptr.add opt_10 1 80
    Mem.zero t50 8
    let t51 : Ptr ← Ptr.add stream_v 1 152
    let t52 : Ptr ← Mem.load Ptr t51
    let t53 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_303
    let t54 : Agg ← Mem.loadAgg start_7 16 8
    let t55 : I32 ← Ext.m_option_parse.call t52 opt_10 t53 t54 p_1
    if (decide (t55 < (0 : I32))) then
      return (0 : I32)
    let t56 : Agg ← Mem.loadAgg v_end_8 16 8
    let t57 : Bool ← Misc.Bstr_h.bstr_startswith0 fuel t56 Statics.str_304
    let mut max_end_is_offset_11 : Bool := t57
    if has_end_9 then
      let t58 : Ptr ← Ptr.add stream_v 1 152
      let t59 : Ptr ← Mem.load Ptr t58
      let t60 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_305
      let t61 : Agg ← Mem.loadAgg v_end_8 16 8
      let t62 : Ptr ← Ptr.add p_1 1 8
      let t63 : I32 ← Ext.m_option_parse.call t59 opt_10 t60 t61 t62
      if (decide (t63 < (0 : I32))) then
        return (0 : I32)
    if max_end_is_offset_11 then
      let t64 : Ptr ← Ptr.add p_1 1 8
      let t65 : I64 ← Mem.load I64 t64
      let t66 : I64 ← Mem.load I64 p_1
      let t67 : I64 ← SInt.sub (9223372036854775807 : I64) t66
      if (decide (t65 > t67)) then
        let t68 : Ptr ← Ptr.add stream_v 1 152
        let t69 : Ptr ← Mem.load Ptr t68
        let t70 : Ptr ← Ptr.add stream_v 1 88
        let t71 : Ptr ← Mem.load Ptr t70
        Ext.mp_msg.call t69 (1 : I32) Statics.str_306 [(VArg.ptr "char" t71)]
        return (0 : I32)
      let t72 : Ptr ← Ptr.add p_1 1 8
      let t73 : I64 ← Mem.load I64 t72
      let t74 : I64 ← Mem.load I64 p_1
      let t75 : I64 ← SInt.add t73 t74
      Mem.store t72 t75
    let t76 : Ptr ← Ptr.add p_1 1 8
    let t77 : I64 ← Mem.load I64 t76
    let mut t81 : Bool := false
    if (t77 != 0) then
      let t78 : Ptr ← Ptr.add p_1 1 8
      let t79 : I64 ← Mem.load I64 t78
      let t80 : I64 ← Mem.load I64 p_1
      t81 := (decide (t79 < t80))
    if t81 then
      let t82 : Ptr ← Ptr.add stream_v 1 152
      let t83 : Ptr ← Mem.load Ptr t82
      let t84 : Ptr ← Ptr.add p_1 1 8
      let t85 : I64 ← Mem.load I64 t84
      let t86 : I64 ← Mem.load I64 p_1
      let t87 : Ptr ← Ptr.add stream_v 1 88
      let t88 : Ptr ← Mem.load Ptr t87
      Ext.mp_msg.call t83 (1 : I32) Statics.str_307 [(VArg.sint "long" t85), (VArg.sint "long" t86), (VArg.ptr "char" t88)]
      return (0 : I32)
    return (1 : I32)
    : M I32)
  Mem.popFrame [b_url_2, proto_with_range_3, inner_url_4, range_6, start_7, v_end_8, opt_10]
  pure result

/-- C function `open2`, ../.mpv/stream/stream_slice.c:145.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.Stream_Stream_slice_c_seek] [Ext.bstr_split_tok] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.m_option_parse] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let args2_3 ← Mem.alloca 48 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Talloc.ta_zalloc_size stream_v (24 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_308
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut p_1 : Ptr := t3
    let t4 : Ptr ← Ptr.add stream_v 1 80
    Mem.store t4 p_1
    let t5 : Ptr ← Ptr.add stream_v 1 8
    let t6 : Ptr := (Ptr.fn "Stream.Stream_slice_c.fill_buffer")
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add stream_v 1 24
    let t8 : Ptr := (Ptr.fn "Stream.Stream_slice_c.seek")
    Mem.store t7 t8
    let t9 : Ptr ← Ptr.add stream_v 1 32
    let t10 : Ptr := (Ptr.fn "Stream.Stream_slice_c.get_size")
    Mem.store t9 t10
    let t11 : Ptr ← Ptr.add stream_v 1 48
    let t12 : Ptr := (Ptr.fn "Stream.Stream_slice_c.s_close")
    Mem.store t11 t12
    let t13 : I32 ← Stream.Stream_slice_c.parse_slice_range fuel stream_v
    let mut parse_ret_2 : I32 := t13
    if (parse_ret_2 != (1 : I32)) then
      return parse_ret_2
    let t14 : Agg ← Mem.loadAgg args_v 48 8
    Mem.storeAgg args2_3 t14 8
    let t15 : Ptr ← Ptr.add args2_3 1 16
    let t16 : Ptr ← Ptr.add stream_v 1 96
    let t17 : Ptr ← Mem.load Ptr t16
    Mem.store t15 t17
    let t18 : Ptr ← Ptr.add p_1 1 16
    let t19 : I32 ← Stream.Stream_c.stream_create_with_args fuel args2_3 t18
    let mut inner_ret_4 : I32 := t19
    if (inner_ret_4 != (1 : I32)) then
      return inner_ret_4
    let t20 : Ptr ← Ptr.add p_1 1 16
    let t21 : Ptr ← Mem.load Ptr t20
    let t22 : Ptr ← Ptr.add t21 1 144
    let t23 : Nat ← Mem.loadBits t22 5 1
    if (t23 != 0) then
      let t24 : Ptr ← Ptr.add stream_v 1 152
      let t25 : Ptr ← Mem.load Ptr t24
      let t26 : Ptr ← Ptr.add p_1 1 16
      let t27 : Ptr ← Mem.load Ptr t26
      let t28 : Ptr ← Ptr.add t27 1 88
      let t29 : Ptr ← Mem.load Ptr t28
      Ext.mp_msg.call t25 (0 : I32) Statics.str_220 [(VArg.ptr "char" t29)]
      let t30 : Ptr ← Ptr.add p_1 1 16
      let t31 : Ptr ← Mem.load Ptr t30
      Stream.Stream_c.free_stream fuel t31
      return (0 : I32)
    else
      let t32 : Ptr ← Ptr.add p_1 1 16
      let t33 : Ptr ← Mem.load Ptr t32
      let t34 : Ptr ← Ptr.add t33 1 144
      let t35 : Nat ← Mem.loadBits t34 1 1
      if (!(t35 != 0)) then
        let t36 : Ptr ← Ptr.add stream_v 1 152
        let t37 : Ptr ← Mem.load Ptr t36
        let t38 : Ptr ← Ptr.add p_1 1 16
        let t39 : Ptr ← Mem.load Ptr t38
        let t40 : Ptr ← Ptr.add t39 1 88
        let t41 : Ptr ← Mem.load Ptr t40
        Ext.mp_msg.call t37 (0 : I32) Statics.str_309 [(VArg.ptr "char" t41)]
        let t42 : Ptr ← Ptr.add p_1 1 16
        let t43 : Ptr ← Mem.load Ptr t42
        Stream.Stream_c.free_stream fuel t43
        return (0 : I32)
    let t44 : Ptr ← Ptr.add stream_v 1 144
    let t45 : Bool := ((1 : I32) != 0)
    let t46 : Nat ← Mem.storeBits t44 1 1 (if t45 then 1 else 0)
    let t47 : Ptr ← Ptr.add stream_v 1 72
    let t48 : Ptr ← Ptr.add p_1 1 16
    let t49 : Ptr ← Mem.load Ptr t48
    let t50 : Ptr ← Ptr.add t49 1 72
    let t51 : I32 ← Mem.load I32 t50
    Mem.store t47 t51
    let t52 : I64 ← Mem.load I64 p_1
    if (t52 != 0) then
      let t53 : I32 ← Stream.Stream_slice_c.seek fuel stream_v (SInt.toS 64 (0 : I32))
      pure ()
    return (1 : I32)
    : M I32)
  Mem.popFrame [args2_3]
  pure result

end Stream.Stream.Stream_slice_c
