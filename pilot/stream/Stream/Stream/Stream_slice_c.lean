import Achates
import Stream.Statics
import Stream.Externals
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
def fill_buffer [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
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
def seek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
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
def get_size [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] (fuel : Nat) (s : Ptr) : M I64 := do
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
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def s_close [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 16
  let t4 : Ptr ← Mem.load Ptr t3
  Stream.Stream_c.free_stream fuel t4
  pure ()

/-- C function `open2`, ../.mpv/stream/stream_slice.c:145.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_c_stream_create_instance] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_parse_slice_range] [Ext.Stream_Stream_slice_c_s_close] [Ext.Stream_Stream_slice_c_seek] [Ext.mp_cancel_test] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let args2_3 ← Mem.alloca 48 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Talloc.ta_zalloc_size stream_v (24 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_300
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
    let t13 : I32 ← Ext.Stream_Stream_slice_c_parse_slice_range.call stream_v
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
      Ext.mp_msg.call t25 (0 : I32) Statics.str_212 [(VArg.ptr "char" t29)]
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
        Ext.mp_msg.call t37 (0 : I32) Statics.str_301 [(VArg.ptr "char" t41)]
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
