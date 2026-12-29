import Achates
import Stream.Statics
import Stream.Externals
import Stream.Stream.Stream_c
import Stream.Stream.Stream_h
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_concat_c

/-- C function `fill_buffer`, ../.mpv/stream/stream_concat.c:32.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def fill_buffer [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  for _ in Fuel.mk fuel do
    if !((1 : I32) != 0) then break
    let t3 : Ptr ← Mem.load Ptr p_1
    let t4 : Ptr ← Ptr.add p_1 1 24
    let t5 : I32 ← Mem.load I32 t4
    let t6 : Ptr ← Ptr.add t3 8 (SInt.toInt t5)
    let t7 : Ptr ← Mem.load Ptr t6
    let t8 : I32 ← Stream.Stream_c.stream_read_partial fuel t7 buffer_v len_v
    let mut res_2 : I32 := t8
    let mut t14 : Bool := true
    if !(res_2 != 0) then
      let t9 : Ptr ← Ptr.add p_1 1 24
      let t10 : I32 ← Mem.load I32 t9
      let t11 : Ptr ← Ptr.add p_1 1 8
      let t12 : I32 ← Mem.load I32 t11
      let t13 : I32 ← SInt.sub t12 (1 : I32)
      t14 := (t10 == t13)
    if t14 then
      return res_2
    let t15 : Ptr ← Ptr.add p_1 1 24
    let t16 : I32 ← Mem.load I32 t15
    let t17 : I32 ← SInt.add t16 (1 : I32)
    Mem.store t15 t17
    let t18 : Ptr ← Ptr.add s_v 1 144
    let t19 : Nat ← Mem.loadBits t18 1 1
    if (t19 != 0) then
      let t20 : Ptr ← Mem.load Ptr p_1
      let t21 : Ptr ← Ptr.add p_1 1 24
      let t22 : I32 ← Mem.load I32 t21
      let t23 : Ptr ← Ptr.add t20 8 (SInt.toInt t22)
      let t24 : Ptr ← Mem.load Ptr t23
      let t25 : Bool ← Stream.Stream_c.stream_seek fuel t24 (SInt.toS 64 (0 : I32))
      pure ()
  ub "control reached the end of a function that returns a value"

/-- C function `seek`, ../.mpv/stream/stream_concat.c:47.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def seek [Ext.Stream_Stream_aes_ctr_c_fill_buffer] [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_aes_ctr_c_seek] [Ext.Stream_Stream_bstr_c_bs_fill_buffer] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_bstr_c_bs_seek] [Ext.Stream_Stream_cb_c_fill_buffer] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_cb_c_seek] [Ext.Stream_Stream_concat_c_fill_buffer] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_concat_c_seek] [Ext.Stream_Stream_file_c_fill_buffer] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_file_c_seek] [Ext.Stream_Stream_file_c_write_buffer] [Ext.Stream_Stream_lavf_c_fill_buffer] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_lavf_c_seek] [Ext.Stream_Stream_lavf_c_write_buffer] [Ext.Stream_Stream_slice_c_fill_buffer] [Ext.Stream_Stream_slice_c_get_size] [Ext.Stream_Stream_slice_c_seek] [Ext.«int(*)(struct_stream*,long)»] [Ext.«int(*)(struct_stream*,void*,int)»] [Ext.«long(*)(struct_stream*)»] [Ext.mp_cancel_test] [Ext.mp_msg] [Ext.mp_round_next_power_of_2] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let mut next_pos_2 : I64 := (SInt.toS 64 (0 : I32))
  let mut base_pos_3 : I64 := (SInt.toS 64 (0 : I32))
  let mut n_4 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add p_1 1 8
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (n_4 < t4)) then break
    let mut j5 := false
    let mut j11 := false
    for _ in Once.mk do
      if (decide (next_pos_2 > newpos_v)) then
        j5 := true
        break
      base_pos_3 := next_pos_2
      let t6 : Ptr ← Ptr.add p_1 1 24
      Mem.store t6 n_4
      let t7 : Ptr ← Mem.load Ptr p_1
      let t8 : Ptr ← Ptr.add t7 8 (SInt.toInt n_4)
      let t9 : Ptr ← Mem.load Ptr t8
      let t10 : I64 ← Stream.Stream_c.stream_get_size fuel t9
      let mut size_5 : I64 := t10
      if (decide (size_5 < (SInt.toS 64 (0 : I32)))) then
        j11 := true
        break
      let t12 : I64 ← SInt.add base_pos_3 size_5
      next_pos_2 := t12
    if j5 then break
    if j11 then break
    let t13 : I32 := n_4
    let t14 : I32 ← SInt.add t13 1
    n_4 := t14
  let t15 : Ptr ← Mem.load Ptr p_1
  let t16 : Ptr ← Ptr.add p_1 1 24
  let t17 : I32 ← Mem.load I32 t16
  let t18 : Ptr ← Ptr.add t15 8 (SInt.toInt t17)
  let t19 : Ptr ← Mem.load Ptr t18
  let t20 : I64 ← SInt.sub newpos_v base_pos_3
  let t21 : Bool ← Stream.Stream_c.stream_seek fuel t19 t20
  let mut ok_6 : I32 := (SInt.ofBool 32 t21)
  let t22 : Ptr ← Ptr.add s_v 1 56
  let t23 : Ptr ← Mem.load Ptr p_1
  let t24 : Ptr ← Ptr.add p_1 1 24
  let t25 : I32 ← Mem.load I32 t24
  let t26 : Ptr ← Ptr.add t23 8 (SInt.toInt t25)
  let t27 : Ptr ← Mem.load Ptr t26
  let t28 : I64 ← Stream.Stream_h.stream_tell fuel t27
  let t29 : I64 ← SInt.add base_pos_3 t28
  Mem.store t22 t29
  return ok_6

/-- C function `get_size`, ../.mpv/stream/stream_concat.c:76.
-/
def get_size (fuel : Nat) (s : Ptr) : M I64 := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 16
  let t4 : I64 ← Mem.load I64 t3
  return t4

/-- C function `s_close`, ../.mpv/stream/stream_concat.c:82.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
-/
def s_close [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add p_1 1 8
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (n_2 < t4)) then break
    for _ in Once.mk do
      let t5 : Ptr ← Mem.load Ptr p_1
      let t6 : Ptr ← Ptr.add t5 8 (SInt.toInt n_2)
      let t7 : Ptr ← Mem.load Ptr t6
      Stream.Stream_c.free_stream fuel t7
    let t8 : I32 := n_2
    let t9 : I32 ← SInt.add t8 1
    n_2 := t9
  pure ()

/-- C function `combine_origin`, ../.mpv/stream/stream_concat.c:91.
-/
def combine_origin (fuel : Nat) (cur : I32) (new : I32) : M I32 := do
  let mut cur_v : I32 := cur
  let mut new_v : I32 := new
  let t1 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
  let mut t3 : Bool := true
  if !(cur_v == t1) then
    let t2 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
    t3 := (new_v == t2)
  if t3 then
    let t4 : I32 ← SInt.shl (4 : I32) (SInt.toInt (2 : I32))
    return t4
  let t5 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
  let mut t7 : Bool := true
  if !(cur_v == t5) then
    let t6 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
    t7 := (new_v == t6)
  if t7 then
    let t8 : I32 ← SInt.shl (3 : I32) (SInt.toInt (2 : I32))
    return t8
  let t9 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
  let mut t11 : Bool := true
  if !(cur_v == t9) then
    let t10 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
    t11 := (new_v == t10)
  if t11 then
    let t12 : I32 ← SInt.shl (2 : I32) (SInt.toInt (2 : I32))
    return t12
  return new_v

/-- C function `open2`, ../.mpv/stream/stream_concat.c:102.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open2 [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] [Ext.«long(*)(struct_stream*)»] [Ext.mp_msg] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let mut stream_v : Ptr := stream
  let mut args_v : Ptr := args
  let t1 : Ptr ← Talloc.ta_zalloc_size stream_v (32 : U64)
  let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_225
  let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
  let mut p_1 : Ptr := t3
  let t4 : Ptr ← Ptr.add stream_v 1 80
  Mem.store t4 p_1
  let t5 : Ptr ← Ptr.add stream_v 1 8
  let t6 : Ptr := (Ptr.fn "Stream.Stream_concat_c.fill_buffer")
  Mem.store t5 t6
  let t7 : Ptr ← Ptr.add stream_v 1 32
  let t8 : Ptr := (Ptr.fn "Stream.Stream_concat_c.get_size")
  Mem.store t7 t8
  let t9 : Ptr ← Ptr.add stream_v 1 48
  let t10 : Ptr := (Ptr.fn "Stream.Stream_concat_c.s_close")
  Mem.store t9 t10
  let t11 : Ptr ← Ptr.add stream_v 1 144
  let t12 : Bool := ((1 : I32) != 0)
  let t13 : Nat ← Mem.storeBits t11 1 1 (if t12 then 1 else 0)
  let t14 : Ptr ← Ptr.add args_v 1 40
  let t15 : Ptr ← Mem.load Ptr t14
  let mut list_2 : Ptr := t15
  let mut t18 : Bool := true
  if !(!(list_2 != Ptr.null)) then
    let t16 : Ptr ← Ptr.add list_2 1 8
    let t17 : I32 ← Mem.load I32 t16
    t18 := (!(t17 != 0))
  if t18 then
    let t19 : Ptr ← Ptr.add stream_v 1 152
    let t20 : Ptr ← Mem.load Ptr t19
    Ext.mp_msg.call t20 (0 : I32) Statics.str_226 []
    return (0 : I32)
  let t21 : Ptr ← Ptr.add stream_v 1 72
  let t22 : I32 := (0 : I32)
  Mem.store t21 t22
  let mut n_3 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t23 : Ptr ← Ptr.add list_2 1 8
    let t24 : I32 ← Mem.load I32 t23
    if !(decide (n_3 < t24)) then break
    for _ in Once.mk do
      let t25 : Ptr ← Mem.load Ptr list_2
      let t26 : Ptr ← Ptr.add t25 8 (SInt.toInt n_3)
      let t27 : Ptr ← Mem.load Ptr t26
      let mut sub_4 : Ptr := t27
      let t28 : Ptr ← Ptr.add sub_4 1 144
      let t29 : Nat ← Mem.loadBits t28 5 1
      if (t29 != 0) then
        let t30 : Ptr ← Ptr.add stream_v 1 152
        let t31 : Ptr ← Mem.load Ptr t30
        Ext.mp_msg.call t31 (0 : I32) Statics.str_227 [(VArg.sint "int" n_3)]
        return (0 : I32)
      let t32 : I64 ← Stream.Stream_c.stream_get_size fuel sub_4
      let mut size_5 : I64 := t32
      let t33 : Ptr ← Ptr.add list_2 1 8
      let t34 : I32 ← Mem.load I32 t33
      let t35 : I32 ← SInt.sub t34 (1 : I32)
      if ((n_3 != t35) && (decide (size_5 < (SInt.toS 64 (0 : I32))))) then
        let t36 : Ptr ← Ptr.add stream_v 1 152
        let t37 : Ptr ← Mem.load Ptr t36
        Ext.mp_msg.call t37 (2 : I32) Statics.str_228 [(VArg.sint "int" n_3)]
        let t38 : Ptr ← Ptr.add stream_v 1 144
        let t39 : Bool := ((0 : I32) != 0)
        let t40 : Nat ← Mem.storeBits t38 1 1 (if t39 then 1 else 0)
        let t41 : Ptr ← Ptr.add p_1 1 16
        let t42 : I64 := (SInt.toS 64 (SInt.ofInt 32 (-1)))
        Mem.store t41 t42
      else
        let mut t45 : Bool := false
        if (decide (size_5 ≥ (SInt.toS 64 (0 : I32)))) then
          let t43 : Ptr ← Ptr.add p_1 1 16
          let t44 : I64 ← Mem.load I64 t43
          t45 := (decide (t44 ≥ (SInt.toS 64 (0 : I32))))
        if t45 then
          let t46 : Ptr ← Ptr.add p_1 1 16
          let t47 : I64 ← Mem.load I64 t46
          let t48 : I64 ← SInt.add t47 size_5
          Mem.store t46 t48
      let t49 : Ptr ← Ptr.add sub_4 1 144
      let t50 : Nat ← Mem.loadBits t49 1 1
      if (!(t50 != 0)) then
        let t51 : Ptr ← Ptr.add stream_v 1 144
        let t52 : Bool := ((0 : I32) != 0)
        let t53 : Nat ← Mem.storeBits t51 1 1 (if t52 then 1 else 0)
        pure ()
      let t54 : Ptr ← Ptr.add stream_v 1 72
      let t55 : Ptr ← Ptr.add stream_v 1 72
      let t56 : I32 ← Mem.load I32 t55
      let t57 : Ptr ← Ptr.add sub_4 1 72
      let t58 : I32 ← Mem.load I32 t57
      let t59 : I32 ← Stream.Stream_concat_c.combine_origin fuel t56 t58
      Mem.store t54 t59
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          for _ in Fuel.mk fuel do
            for _ in Once.mk do
              let t60 : Ptr ← Ptr.add p_1 1 8
              let t61 : I32 ← Mem.load I32 t60
              let mut nextidx__6 : U64 := (SInt.toU 64 t61)
              let t62 : Ptr ← Mem.load Ptr p_1
              let t63 : U64 ← Talloc.ta_get_size t62
              let t64 : U64 ← UInt.div t63 (8 : U64)
              if (decide (nextidx__6 ≥ t64)) then
                for _ in Fuel.mk fuel do
                  for _ in Once.mk do
                    let t65 : Ptr ← Mem.load Ptr p_1
                    let t66 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__6
                    let t67 : U64 ← Talloc.ta_calc_array_size (8 : U64) t66
                    let t68 : Ptr ← Talloc.ta_xrealloc_size p_1 t65 t67
                    let t69 : Ptr ← Talloc.ta_dbg_set_loc t68 Statics.str_229
                    Mem.store p_1 t69
                  if !((0 : I32) != 0) then break
            if !((0 : I32) != 0) then break
          let t70 : Ptr ← Mem.load Ptr p_1
          let t71 : Ptr ← Ptr.add p_1 1 8
          let t72 : I32 ← Mem.load I32 t71
          let t73 : Ptr ← Ptr.add t70 8 (SInt.toInt t72)
          Mem.store t73 sub_4
          let t74 : Ptr ← Ptr.add p_1 1 8
          let t75 : I32 ← Mem.load I32 t74
          let t76 : I32 ← SInt.add t75 1
          Mem.store t74 t76
        if !((0 : I32) != 0) then break
    let t77 : I32 := n_3
    let t78 : I32 ← SInt.add t77 1
    n_3 := t78
  let t79 : Ptr ← Ptr.add stream_v 1 144
  let t80 : Nat ← Mem.loadBits t79 1 1
  if (t80 != 0) then
    let t81 : Ptr ← Ptr.add stream_v 1 24
    let t82 : Ptr := (Ptr.fn "Stream.Stream_concat_c.seek")
    Mem.store t81 t82
  return (1 : I32)

/-- C function `stream_concat_open`, ../.mpv/stream/stream_concat.c:163.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stream_concat_open [Adjacency] [Ext.Stream_Stream_aes_ctr_c_open2] [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_avdevice_c_open_f] [Ext.Stream_Stream_cb_c_open_cb] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_open2] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_edl_c_s_open] [Ext.Stream_Stream_env_c_open2] [Ext.Stream_Stream_file_c_open_f] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_lavf_c_get_safe_protocols] [Ext.Stream_Stream_lavf_c_get_unsafe_protocols] [Ext.Stream_Stream_lavf_c_open_f] [Ext.Stream_Stream_memory_c_open2] [Ext.Stream_Stream_mf_c_mf_stream_open] [Ext.Stream_Stream_mpv_c_open_mpv] [Ext.Stream_Stream_null_c_open_s] [Ext.Stream_Stream_slice_c_open2] [Ext.Stream_Stream_slice_c_s_close] [Ext.«char**(*)(void)»] [Ext.«int(*)(struct_stream*)»] [Ext.«int(*)(struct_stream*,const_struct_stream_open_args*)»] [Ext.mp_cancel_test] [Ext.mp_get_config_group] [Ext.mp_log_new] [Ext.mp_msg] [Ext.mp_msg_set_max_level] [Ext.mp_round_next_power_of_2] [Ext.strncasecmp] [Ext.«void(*)(struct_stream*)»] (fuel : Nat) (global : Ptr) (c : Ptr) (streams : Ptr) (num_streams : I32) : M Ptr := do
  let arg_1 ← Mem.alloca 32 8
  let sargs_2 ← Mem.alloca 48 8
  let s_3 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut global_v : Ptr := global
    let mut c_v : Ptr := c
    let mut streams_v : Ptr := streams
    let mut num_streams_v : I32 := num_streams
    Mem.store arg_1 streams_v
    let t1 : Ptr ← Ptr.add arg_1 1 8
    Mem.store t1 num_streams_v
    let t2 : Ptr ← Ptr.add arg_1 1 16
    Mem.zero t2 8
    let t3 : Ptr ← Ptr.add arg_1 1 24
    Mem.zero t3 4
    Mem.store sargs_2 global_v
    let t4 : Ptr ← Ptr.add sargs_2 1 8
    Mem.store t4 c_v
    let t5 : Ptr ← Ptr.add sargs_2 1 16
    Mem.store t5 Statics.str_230
    let t6 : I32 ← SInt.shl (1 : I32) (SInt.toInt (1 : I32))
    let t7 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
    let t8 : Ptr ← Ptr.add sargs_2 1 24
    Mem.store t8 (SInt.bor (SInt.bor (0 : I32) t6) t7)
    let t9 : Ptr ← Ptr.add sargs_2 1 32
    Mem.store t9 Statics.g_Stream_Stream_concat_c_stream_info_concat
    let t10 : Ptr ← Ptr.add sargs_2 1 40
    Mem.store t10 arg_1
    Mem.store s_3 Ptr.null
    let t11 : I32 ← Stream.Stream_c.stream_create_with_args fuel sargs_2 s_3
    let t12 : Ptr ← Mem.load Ptr s_3
    return t12
    : M Ptr)
  Mem.popFrame [arg_1, sargs_2, s_3]
  pure result

end Stream.Stream.Stream_concat_c
