import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_c.Part2
import Stream.Misc.Bstr_h
import Stream.Stream.Stream_c
import Stream.Stream.Stream_h
import Stream.Sys.Bswap_h
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_aes_ctr_c

/-- C function `priv_destructor`, ../.mpv/stream/stream_aes_ctr.c:39.
-/
def priv_destructor [Ext.av_free] (fuel : Nat) (ptr : Ptr) : M Unit := do
  let mut ptr_v : Ptr := ptr
  let mut p_1 : Ptr := ptr_v
  let t1 : Ptr ← Ptr.add p_1 1 8
  let t2 : Ptr ← Mem.load Ptr t1
  Ext.av_free.call t2
  pure ()

/-- C function `apply_keystream`, ../.mpv/stream/stream_aes_ctr.c:48.
-/
def apply_keystream [Ext.av_aes_crypt] (fuel : Nat) (p : Ptr) (pos : U64) (data : Ptr) (len : I32) : M Unit := do
  let keystream_1 ← Mem.alloca 4096 1
  let result : Unit ← (do
    let mut p_v : Ptr := p
    let mut pos_v : U64 := pos
    let mut data_v : Ptr := data
    let mut len_v : I32 := len
    Mem.undefine keystream_1 4096
    let t1 : Ptr ← Ptr.add p_v 1 16
    let t2 : U64 ← Mem.loadBytes t1 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t3 : U64 ← Sys.Bswap_h.av_bswap64 fuel t2
    let mut iv_high_2 : U64 := t3
    let t4 : Ptr ← Ptr.add p_v 1 16
    let t5 : Ptr ← Ptr.add t4 1 (SInt.toInt (8 : I32))
    let t6 : U64 ← Mem.loadBytes t5 8 1 >>= fun bs => monadLift (CVal.decode bs)
    let t7 : U64 ← Sys.Bswap_h.av_bswap64 fuel t6
    let mut iv_low_3 : U64 := t7
    let t8 : U64 ← UInt.div pos_v (SInt.toU 64 (16 : I32))
    let mut index_4 : U64 := t8
    let t9 : U64 ← UInt.rem pos_v (SInt.toU 64 (16 : I32))
    let mut offset_5 : I32 := (UInt.toS 32 t9)
    for _ in Fuel.mk fuel do
      if !(decide (len_v > (0 : I32))) then break
      let t10 : I32 ← SInt.sub (UInt.toS 32 (4096 : U64)) offset_5
      let mut t12 : I32 := default
      if (decide (len_v > t10)) then
        let t11 : I32 ← SInt.sub (UInt.toS 32 (4096 : U64)) offset_5
        t12 := t11
      else
        t12 := len_v
      let mut n_6 : I32 := t12
      let t13 : I32 ← SInt.add offset_5 n_6
      let t14 : I32 ← SInt.add t13 (16 : I32)
      let t15 : I32 ← SInt.sub t14 (1 : I32)
      let t16 : I32 ← SInt.div t15 (16 : I32)
      let mut blocks_7 : I32 := t16
      let mut i_8 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        if !(decide (i_8 < blocks_7)) then break
        for _ in Once.mk do
          let mut low_9 : U64 := ((iv_low_3 + index_4) + (SInt.toU 64 i_8))
          let t17 : I32 ← SInt.mul i_8 (16 : I32)
          let t18 : Ptr ← Ptr.add keystream_1 1 (SInt.toInt t17)
          let t19 : U64 ← Sys.Bswap_h.av_bswap64 fuel (iv_high_2 + (SInt.toU 64 (SInt.ofBool 32 (decide (low_9 < iv_low_3)))))
          Mem.storeBytes t18 (CVal.encode t19) 1
          let t20 : I32 ← SInt.mul i_8 (16 : I32)
          let t21 : I32 ← SInt.add t20 (8 : I32)
          let t22 : Ptr ← Ptr.add keystream_1 1 (SInt.toInt t21)
          let t23 : U64 ← Sys.Bswap_h.av_bswap64 fuel low_9
          Mem.storeBytes t22 (CVal.encode t23) 1
        let t24 : I32 := i_8
        let t25 : I32 ← SInt.add t24 1
        i_8 := t25
      let t26 : Ptr ← Ptr.add p_v 1 8
      let t27 : Ptr ← Mem.load Ptr t26
      Ext.av_aes_crypt.call t27 keystream_1 keystream_1 blocks_7 Ptr.null (0 : I32)
      let mut i_10 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        if !(decide (i_10 < n_6)) then break
        for _ in Once.mk do
          let t28 : Ptr ← Ptr.add data_v 1 (SInt.toInt i_10)
          let t29 : U8 ← Mem.load U8 t28
          let t30 : I32 ← SInt.add offset_5 i_10
          let t31 : Ptr ← Ptr.add keystream_1 1 (SInt.toInt t30)
          let t32 : U8 ← Mem.load U8 t31
          let t33 : U8 := (SInt.toU 8 (SInt.bxor (UInt.toS 32 t29) (UInt.toS 32 t32)))
          Mem.store t28 t33
        let t34 : I32 := i_10
        let t35 : I32 ← SInt.add t34 1
        i_10 := t35
      let t36 : Ptr ← Ptr.add data_v 1 (SInt.toInt n_6)
      data_v := t36
      let t37 : I32 ← SInt.sub len_v n_6
      len_v := t37
      let t38 : U64 := (index_4 + (SInt.toU 64 blocks_7))
      index_4 := t38
      let t39 : I32 := (0 : I32)
      offset_5 := t39
    pure ()
    : M Unit)
  Mem.popFrame [keystream_1]
  pure result

/-- C function `fill_buffer`, ../.mpv/stream/stream_aes_ctr.c:77.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def fill_buffer [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.av_aes_crypt] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr p_1
  let t4 : I64 ← Stream.Stream_h.stream_tell fuel t3
  let mut pos_2 : I64 := t4
  let t5 : Ptr ← Mem.load Ptr p_1
  let t6 : I32 ← Stream.Stream_c.stream_read_partial fuel t5 buffer_v len_v
  let mut r_3 : I32 := t6
  if (decide (r_3 > (0 : I32))) then
    Stream.Stream_aes_ctr_c.apply_keystream fuel p_1 (SInt.toU 64 pos_2) buffer_v r_3
  return r_3

/-- C function `seek`, ../.mpv/stream/stream_aes_ctr.c:87.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def seek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr p_1
  let t4 : Bool ← Stream.Stream_c.stream_seek fuel t3 newpos_v
  return (SInt.ofBool 32 t4)

/-- C function `get_size`, ../.mpv/stream/stream_aes_ctr.c:93.
-/
def get_size [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] [Ext.«long(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr p_1
  let t4 : I64 ← Stream.Stream_c.stream_get_size fuel t3
  return t4

/-- C function `s_close`, ../.mpv/stream/stream_aes_ctr.c:99.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
-/
def s_close [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Mem.load Ptr p_1
  Stream.Stream_c.free_stream fuel t3
  pure ()

/-- C function `parse_url`, ../.mpv/stream/stream_aes_ctr.c:105.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def parse_url [Ext.av_aes_alloc] [Ext.av_aes_init] [Ext.bstr_split_tok] [Ext.mp_msg] (fuel : Nat) (stream : Ptr) : M I32 := do
  let params_2 ← Mem.alloca 16 8
  let inner_url_3 ← Mem.alloca 16 8
  let key_4 ← Mem.alloca 16 8
  let iv_5 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let t1 : Ptr ← Ptr.add stream_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    Mem.undefine params_2 16
    Mem.undefine inner_url_3 16
    let t3 : Ptr ← Ptr.add stream_v 1 96
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Agg ← Misc.Bstr_h.bstr0 fuel t4
    let t6 : Bool ← Ext.bstr_split_tok.call t5 Statics.str_215 params_2 inner_url_3
    let mut t9 : Bool := true
    if !(!t6) then
      let t7 : Ptr ← Ptr.add inner_url_3 1 8
      let t8 : U64 ← Mem.load U64 t7
      t9 := (!(t8 != 0))
    if t9 then
      let t10 : Ptr ← Ptr.add stream_v 1 152
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : Ptr ← Ptr.add stream_v 1 88
      let t13 : Ptr ← Mem.load Ptr t12
      Ext.mp_msg.call t11 (1 : I32) Statics.str_216 [(VArg.ptr "char" t13)]
      return (0 : I32)
    Mem.undefine key_4 16
    Mem.undefine iv_5 16
    let t14 : Agg ← Mem.loadAgg params_2 16 8
    let t15 : Bool ← Ext.bstr_split_tok.call t14 Statics.str_140 key_4 iv_5
    let t16 : Ptr ← Ptr.add key_4 1 8
    let t17 : U64 ← Mem.load U64 t16
    let mut t20 : Bool := false
    if (t17 != (SInt.toU 64 (32 : I32))) then
      let t18 : Ptr ← Ptr.add key_4 1 8
      let t19 : U64 ← Mem.load U64 t18
      t20 := (t19 != (SInt.toU 64 (48 : I32)))
    let mut t23 : Bool := false
    if t20 then
      let t21 : Ptr ← Ptr.add key_4 1 8
      let t22 : U64 ← Mem.load U64 t21
      t23 := (t22 != (SInt.toU 64 (64 : I32)))
    let mut t26 : Bool := true
    if !t23 then
      let t24 : Agg ← Mem.loadAgg key_4 16 8
      let t25 : Bool ← Misc.Bstr_c.bstr_decode_hex fuel stream_v t24 key_4
      t26 := (!t25)
    if t26 then
      let t27 : Ptr ← Ptr.add stream_v 1 152
      let t28 : Ptr ← Mem.load Ptr t27
      let t29 : Ptr ← Ptr.add stream_v 1 88
      let t30 : Ptr ← Mem.load Ptr t29
      Ext.mp_msg.call t28 (1 : I32) Statics.str_217 [(VArg.ptr "char" t30)]
      return (0 : I32)
    let t31 : Ptr ← Ptr.add iv_5 1 8
    let t32 : U64 ← Mem.load U64 t31
    let t33 : I32 ← SInt.mul (2 : I32) (16 : I32)
    let mut t36 : Bool := true
    if !(t32 != (SInt.toU 64 t33)) then
      let t34 : Agg ← Mem.loadAgg iv_5 16 8
      let t35 : Bool ← Misc.Bstr_c.bstr_decode_hex fuel stream_v t34 iv_5
      t36 := (!t35)
    if t36 then
      let t37 : Ptr ← Ptr.add stream_v 1 152
      let t38 : Ptr ← Mem.load Ptr t37
      let t39 : Ptr ← Ptr.add stream_v 1 88
      let t40 : Ptr ← Mem.load Ptr t39
      Ext.mp_msg.call t38 (1 : I32) Statics.str_218 [(VArg.ptr "char" t40)]
      return (0 : I32)
    let t41 : Ptr ← Ptr.add p_1 1 8
    let t42 : Ptr ← Ext.av_aes_alloc.call
    Mem.store t41 t42
    let t43 : Ptr ← Ptr.add p_1 1 8
    let t44 : Ptr ← Mem.load Ptr t43
    let mut t51 : Bool := true
    if !(!(t44 != Ptr.null)) then
      let t45 : Ptr ← Ptr.add p_1 1 8
      let t46 : Ptr ← Mem.load Ptr t45
      let t47 : Ptr ← Mem.load Ptr key_4
      let t48 : Ptr ← Ptr.add key_4 1 8
      let t49 : U64 ← Mem.load U64 t48
      let t50 : I32 ← Ext.av_aes_init.call t46 t47 (UInt.toS 32 (t49 * (SInt.toU 64 (8 : I32)))) (0 : I32)
      t51 := (decide (t50 < (0 : I32)))
    if t51 then
      return (0 : I32)
    let t52 : Ptr ← Ptr.add p_1 1 16
    let t53 : Ptr ← Mem.load Ptr iv_5
    let t54 : Ptr ← Libc.memcpy t52 t53 (SInt.toU 64 (16 : I32))
    let t55 : Ptr ← Ptr.add stream_v 1 96
    let t56 : Agg ← Mem.loadAgg inner_url_3 16 8
    let t57 : Ptr ← Misc.Bstr_h.bstrto0 fuel stream_v t56
    Mem.store t55 t57
    return (1 : I32)
    : M I32)
  Mem.popFrame [params_2, inner_url_3, key_4, iv_5]
  pure result

/-- C function `open2`, ../.mpv/stream/stream_aes_ctr.c:141.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.av_aes_alloc] [Ext.av_aes_init] [Ext.bstr_split_tok] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let args2_3 ← Mem.alloca 48 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Talloc.ta_zalloc_size stream_v (32 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_219
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut p_1 : Ptr := t3
    Talloc.ta_set_destructor p_1 (Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor")
    let t4 : Ptr ← Ptr.add stream_v 1 80
    Mem.store t4 p_1
    let t5 : Ptr ← Ptr.add stream_v 1 8
    let t6 : Ptr := (Ptr.fn "Stream.Stream_aes_ctr_c.fill_buffer")
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add stream_v 1 32
    let t8 : Ptr := (Ptr.fn "Stream.Stream_aes_ctr_c.get_size")
    Mem.store t7 t8
    let t9 : Ptr ← Ptr.add stream_v 1 48
    let t10 : Ptr := (Ptr.fn "Stream.Stream_aes_ctr_c.s_close")
    Mem.store t9 t10
    let t11 : I32 ← Stream.Stream_aes_ctr_c.parse_url fuel stream_v
    let mut parse_ret_2 : I32 := t11
    if (parse_ret_2 != (1 : I32)) then
      return parse_ret_2
    let t12 : Agg ← Mem.loadAgg args_v 48 8
    Mem.storeAgg args2_3 t12 8
    let t13 : Ptr ← Ptr.add args2_3 1 16
    let t14 : Ptr ← Ptr.add stream_v 1 96
    let t15 : Ptr ← Mem.load Ptr t14
    Mem.store t13 t15
    let t16 : I32 ← Stream.Stream_c.stream_create_with_args fuel args2_3 p_1
    let mut inner_ret_4 : I32 := t16
    if (inner_ret_4 != (1 : I32)) then
      return inner_ret_4
    let t17 : Ptr ← Mem.load Ptr p_1
    let t18 : Ptr ← Ptr.add t17 1 144
    let t19 : Nat ← Mem.loadBits t18 5 1
    if (t19 != 0) then
      let t20 : Ptr ← Ptr.add stream_v 1 152
      let t21 : Ptr ← Mem.load Ptr t20
      let t22 : Ptr ← Mem.load Ptr p_1
      let t23 : Ptr ← Ptr.add t22 1 88
      let t24 : Ptr ← Mem.load Ptr t23
      Ext.mp_msg.call t21 (0 : I32) Statics.str_220 [(VArg.ptr "char" t24)]
      let t25 : Ptr ← Mem.load Ptr p_1
      Stream.Stream_c.free_stream fuel t25
      return (0 : I32)
    let t26 : Ptr ← Mem.load Ptr p_1
    let t27 : Ptr ← Ptr.add t26 1 144
    let t28 : Nat ← Mem.loadBits t27 1 1
    if (t28 != 0) then
      let t29 : Ptr ← Ptr.add stream_v 1 24
      let t30 : Ptr := (Ptr.fn "Stream.Stream_aes_ctr_c.seek")
      Mem.store t29 t30
      let t31 : Ptr ← Ptr.add stream_v 1 144
      let t32 : Bool := ((1 : I32) != 0)
      let t33 : Nat ← Mem.storeBits t31 1 1 (if t32 then 1 else 0)
      pure ()
    let t34 : Ptr ← Ptr.add stream_v 1 144
    let t35 : Ptr ← Mem.load Ptr p_1
    let t36 : Ptr ← Ptr.add t35 1 144
    let t37 : Nat ← Mem.loadBits t36 2 1
    let t38 : Bool := (t37 != 0)
    let t39 : Nat ← Mem.storeBits t34 2 1 (if t38 then 1 else 0)
    let t40 : Ptr ← Ptr.add stream_v 1 144
    let t41 : Ptr ← Mem.load Ptr p_1
    let t42 : Ptr ← Ptr.add t41 1 144
    let t43 : Nat ← Mem.loadBits t42 0 1
    let t44 : Bool := (t43 != 0)
    let t45 : Nat ← Mem.storeBits t40 0 1 (if t44 then 1 else 0)
    let t46 : Ptr ← Ptr.add stream_v 1 144
    let t47 : Ptr ← Mem.load Ptr p_1
    let t48 : Ptr ← Ptr.add t47 1 144
    let t49 : Nat ← Mem.loadBits t48 3 1
    let t50 : Bool := (t49 != 0)
    let t51 : Nat ← Mem.storeBits t46 3 1 (if t50 then 1 else 0)
    let t52 : Ptr ← Ptr.add stream_v 1 72
    let t53 : Ptr ← Mem.load Ptr p_1
    let t54 : Ptr ← Ptr.add t53 1 72
    let t55 : I32 ← Mem.load I32 t54
    Mem.store t52 t55
    return (1 : I32)
    : M I32)
  Mem.popFrame [args2_3]
  pure result

end Stream.Stream.Stream_aes_ctr_c
