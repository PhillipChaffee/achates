import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_c
import Stream.Stream.Stream_c
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Cookies_c

/-- C function `col_dup`, ../.mpv/stream/cookies.c:49.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def col_dup (fuel : Nat) (talloc_ctx : Ptr) (src : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut src_v : Ptr := src
  let mut length_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add src_v 1 (SInt.toInt length_1)
    let t2 : I8 ← Mem.load I8 t1
    if !(decide ((SInt.toS 32 t2) > (31 : I32))) then break
    let t3 : I32 := length_1
    let t4 : I32 ← SInt.add t3 1
    length_1 := t4
  let t5 : Ptr ← Talloc.ta_xstrndup talloc_ctx_v src_v (SInt.toU 64 length_1)
  return t5

/-- C function `parse_line`, ../.mpv/stream/cookies.c:59.
-/
def parse_line (fuel : Nat) (ptr : Ptr) (cols : Ptr) : M I32 := do
  let col_1 ← Mem.alloca 4 4
  let result : I32 ← (do
    let mut ptr_v : Ptr := ptr
    let mut cols_v : Ptr := cols
    Mem.undefine col_1 4
    let t1 : Ptr ← Ptr.add cols_v 8 (SInt.toInt (0 : I32))
    let t2 : Ptr ← Mem.load Ptr ptr_v
    Mem.store t1 t2
    let t3 : I32 := (1 : I32)
    Mem.store col_1 t3
    for _ in Fuel.mk fuel do
      let t4 : I32 ← Mem.load I32 col_1
      if !(decide (t4 < (7 : I32))) then break
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          let t5 : Ptr ← Mem.load Ptr ptr_v
          let t6 : I8 ← Mem.load I8 t5
          if !(decide ((SInt.toS 32 t6) > (31 : I32))) then break
          for _ in Once.mk do
            pure ()
          let t7 : Ptr ← Mem.load Ptr ptr_v
          let t8 : Ptr ← Ptr.add t7 1 1
          Mem.store ptr_v t8
        let t9 : Ptr ← Mem.load Ptr ptr_v
        let t10 : I8 ← Mem.load I8 t9
        if ((SInt.toS 32 t10) == (0 : I32)) then
          return (0 : I32)
        let t11 : Ptr ← Mem.load Ptr ptr_v
        let t12 : Ptr ← Ptr.add t11 1 1
        Mem.store ptr_v t12
        let t13 : Ptr ← Mem.load Ptr ptr_v
        let t14 : Ptr ← Ptr.add t13 1 (SInt.toInt (SInt.ofInt 32 (-1)))
        let t15 : I8 ← Mem.load I8 t14
        if ((SInt.toS 32 t15) != (9 : I32)) then
          return (0 : I32)
        let t16 : I32 ← Mem.load I32 col_1
        let t17 : Ptr ← Ptr.add cols_v 8 (SInt.toInt t16)
        let t18 : Ptr ← Mem.load Ptr ptr_v
        Mem.store t17 t18
      let t19 : I32 ← Mem.load I32 col_1
      let t20 : I32 ← SInt.add t19 1
      Mem.store col_1 t20
    return (1 : I32)
    : M I32)
  Mem.popFrame [col_1]
  pure result

/-- C function `load_cookies_from`, ../.mpv/stream/cookies.c:78.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def load_cookies_from [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (ctx : Ptr) (global : Ptr) (log : Ptr) (filename : Ptr) : M Ptr := do
  let data_1 ← Mem.alloca 16 8
  let ptr_2 ← Mem.alloca 8 8
  let cols_4 ← Mem.alloca 56 8
  let new_5 ← Mem.alloca 8 8
  let cl7 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut ctx_v : Ptr := ctx
    let mut global_v : Ptr := global
    let mut log_v : Ptr := log
    let mut filename_v : Ptr := filename
    Ext.mp_msg.call log_v (5 : I32) Statics.str_134 [(VArg.ptr "const char" filename_v)]
    let t1 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
    let t2 : I32 ← SInt.shl (1 : I32) (SInt.toInt (5 : I32))
    let t3 : I32 ← SInt.shl (1 : I32) (SInt.toInt (6 : I32))
    let t4 : I32 ← SInt.shl (1 : I32) (SInt.toInt (5 : I32))
    let t5 : Agg ← Stream.Stream_c.stream_read_file2 fuel filename_v ctx_v (SInt.band (SInt.bor (SInt.bor (SInt.bor t1 (0 : I32)) t2) t3) (SInt.bnot t4)) global_v (1000000 : I32)
    Mem.storeAgg data_1 t5 8
    let t6 : Ptr ← Mem.load Ptr data_1
    if (!(t6 != Ptr.null)) then
      Ext.mp_msg.call log_v (5 : I32) Statics.str_135 []
      return Ptr.null
    Mem.undefine cl7 16
    Mem.store cl7 Statics.str_62
    let t8 : Ptr ← Ptr.add cl7 1 8
    Mem.store t8 (SInt.toU 64 (1 : I32))
    let t9 : Agg ← Mem.loadAgg cl7 16 8
    Misc.Bstr_c.bstr_xappend fuel ctx_v data_1 t9
    let t10 : Ptr ← Mem.load Ptr data_1
    Mem.store ptr_2 t10
    let mut list_3 : Ptr := Ptr.null
    for _ in Fuel.mk fuel do
      let t11 : Ptr ← Mem.load Ptr ptr_2
      let t12 : I8 ← Mem.load I8 t11
      if !(t12 != 0) then break
      Mem.undefine cols_4 56
      let t13 : I32 ← Stream.Cookies_c.parse_line fuel ptr_2 cols_4
      if (t13 != 0) then
        Mem.undefine new_5 8
        let t14 : Ptr ← Talloc.ta_zalloc_size ctx_v (48 : U64)
        let t15 : Ptr ← Talloc.ta_dbg_set_loc t14 Statics.str_136
        let t16 : Ptr ← Ta.Ta_h.ta_oom_p fuel t15
        Mem.store new_5 t16
        let t17 : Ptr ← Mem.load Ptr new_5
        let t18 : Ptr ← Mem.load Ptr new_5
        let t19 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (5 : I32))
        let t20 : Ptr ← Mem.load Ptr t19
        let t21 : Ptr ← Stream.Cookies_c.col_dup fuel t18 t20
        Mem.store t17 t21
        let t22 : Ptr ← Mem.load Ptr new_5
        let t23 : Ptr ← Ptr.add t22 1 8
        let t24 : Ptr ← Mem.load Ptr new_5
        let t25 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (6 : I32))
        let t26 : Ptr ← Mem.load Ptr t25
        let t27 : Ptr ← Stream.Cookies_c.col_dup fuel t24 t26
        Mem.store t23 t27
        let t28 : Ptr ← Mem.load Ptr new_5
        let t29 : Ptr ← Ptr.add t28 1 24
        let t30 : Ptr ← Mem.load Ptr new_5
        let t31 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (2 : I32))
        let t32 : Ptr ← Mem.load Ptr t31
        let t33 : Ptr ← Stream.Cookies_c.col_dup fuel t30 t32
        Mem.store t29 t33
        let t34 : Ptr ← Mem.load Ptr new_5
        let t35 : Ptr ← Ptr.add t34 1 16
        let t36 : Ptr ← Mem.load Ptr new_5
        let t37 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (0 : I32))
        let t38 : Ptr ← Mem.load Ptr t37
        let t39 : Ptr ← Stream.Cookies_c.col_dup fuel t36 t38
        Mem.store t35 t39
        let t40 : Ptr ← Mem.load Ptr new_5
        let t41 : Ptr ← Ptr.add t40 1 32
        let t42 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (3 : I32))
        let t43 : Ptr ← Mem.load Ptr t42
        let t44 : I8 ← Mem.load I8 t43
        let mut t48 : Bool := true
        if !((SInt.toS 32 t44) == (116 : I32)) then
          let t45 : Ptr ← Ptr.add cols_4 8 (SInt.toInt (3 : I32))
          let t46 : Ptr ← Mem.load Ptr t45
          let t47 : I8 ← Mem.load I8 t46
          t48 := ((SInt.toS 32 t47) == (84 : I32))
        let t49 : I32 := (SInt.ofBool 32 t48)
        Mem.store t41 t49
        let t50 : Ptr ← Mem.load Ptr new_5
        let t51 : Ptr ← Ptr.add t50 1 40
        Mem.store t51 list_3
        let t52 : Ptr ← Mem.load Ptr new_5
        list_3 := t52
    return list_3
    : M Ptr)
  Mem.popFrame [data_1, ptr_2, cols_4, new_5, cl7]
  pure result

/-- C function `cookies_lavf`, ../.mpv/stream/cookies.c:117.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def cookies_lavf [Adjacency] [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.ta_talloc_asprintf_append_buffer] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (talloc_ctx : Ptr) (global : Ptr) (log : Ptr) (file : Ptr) : M Ptr := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut global_v : Ptr := global
  let mut log_v : Ptr := log
  let mut file_v : Ptr := file
  let t1 : Ptr ← Talloc.ta_new_context Ptr.null
  let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
  let mut tmp_1 : Ptr := t2
  let mut list_2 : Ptr := Ptr.null
  let mut t5 : Bool := false
  if (file_v != Ptr.null) then
    let t3 : Ptr ← Ptr.add file_v 1 (SInt.toInt (0 : I32))
    let t4 : I8 ← Mem.load I8 t3
    t5 := ((SInt.toS 32 t4) != 0)
  if t5 then
    let t6 : Ptr ← Stream.Cookies_c.load_cookies_from fuel tmp_1 global_v log_v file_v
    list_2 := t6
  let t7 : Ptr ← Talloc.ta_xstrdup talloc_ctx_v Statics.str_62
  let mut res_3 : Ptr := t7
  for _ in Fuel.mk fuel do
    if !(list_2 != Ptr.null) then break
    let t8 : Ptr ← Mem.load Ptr list_2
    let t9 : Ptr ← Ptr.add list_2 1 8
    let t10 : Ptr ← Mem.load Ptr t9
    let t11 : Ptr ← Ptr.add list_2 1 24
    let t12 : Ptr ← Mem.load Ptr t11
    let t13 : Ptr ← Ptr.add list_2 1 16
    let t14 : Ptr ← Mem.load Ptr t13
    let t15 : Ptr ← Ptr.add list_2 1 32
    let t16 : I32 ← Mem.load I32 t15
    let t17 : Ptr ← Ext.ta_talloc_asprintf_append_buffer.call res_3 Statics.str_137 [(VArg.ptr "char" t8), (VArg.ptr "char" t10), (VArg.ptr "char" t12), (VArg.ptr "char" t14), (VArg.ptr "char" (if (t16 != 0) then Statics.str_138 else Statics.str_62))]
    res_3 := t17
    let t18 : Ptr ← Ptr.add list_2 1 40
    let t19 : Ptr ← Mem.load Ptr t18
    list_2 := t19
  Talloc.ta_free tmp_1
  return res_3

end Stream.Stream.Cookies_c
