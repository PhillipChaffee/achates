import Achates
import Stream.Statics
import Stream.Externals
import Stream.Misc.Bstr_h
import Stream.Stream.Stream_aes_ctr_c
import Stream.Stream.Stream_bstr_c
import Stream.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Stream.Stream.Stream_cb_c

/-- C function `fill_buffer`, ../.mpv/stream/stream_cb.c:23.
-/
def fill_buffer (fuel : Nat) (s : Ptr) (buffer : Ptr) (max_len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut max_len_v : I32 := max_len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 8
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : Ptr ← Mem.load Ptr p_1
  let t6 : I64 ← (match t4 with
    | Ptr.null => ub "call through a null pointer"
    | _ => unsupported "call through a pointer to a function the selection does not know with this type")
  return (SInt.toS 32 t6)

/-- C function `seek`, ../.mpv/stream/stream_cb.c:29.
-/
def seek (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 16
  let t4 : Ptr ← Mem.load Ptr t3
  let t5 : Ptr ← Mem.load Ptr p_1
  let t6 : I64 ← (match t4 with
    | Ptr.null => ub "call through a null pointer"
    | _ => unsupported "call through a pointer to a function the selection does not know with this type")
  return (SInt.ofBool 32 (decide (t6 ≥ (SInt.toS 64 (0 : I32)))))

/-- C function `get_size`, ../.mpv/stream/stream_cb.c:35.
-/
def get_size [Ext.Stream_Stream_aes_ctr_c_get_size] [Ext.Stream_Stream_bstr_c_bs_get_size] [Ext.Stream_Stream_cb_c_get_size] [Ext.Stream_Stream_concat_c_get_size] [Ext.Stream_Stream_file_c_get_size] [Ext.Stream_Stream_lavf_c_get_size] [Ext.Stream_Stream_slice_c_get_size] (fuel : Nat) (s : Ptr) : M I64 :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut s_v : Ptr := s
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add p_1 1 24
    let t4 : Ptr ← Mem.load Ptr t3
    if (t4 != Ptr.null) then
      let t5 : Ptr ← Ptr.add p_1 1 24
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Mem.load Ptr p_1
      let t8 : I64 ← (match t6 with
        | Ptr.fn "Stream.Stream_aes_ctr_c.get_size" => Stream.Stream_aes_ctr_c.get_size fuel t7
        | Ptr.fn "Stream.Stream_bstr_c.bs_get_size" => Stream.Stream_bstr_c.bs_get_size fuel t7
        | Ptr.fn "Stream.Stream_cb_c.get_size" => Stream.Stream_cb_c.get_size fuel t7
        | Ptr.fn "Stream.Stream_concat_c.get_size" => Ext.Stream_Stream_concat_c_get_size.call t7
        | Ptr.fn "Stream.Stream_file_c.get_size" => Ext.Stream_Stream_file_c_get_size.call t7
        | Ptr.fn "Stream.Stream_lavf_c.get_size" => Ext.Stream_Stream_lavf_c_get_size.call t7
        | Ptr.fn "Stream.Stream_slice_c.get_size" => Ext.Stream_Stream_slice_c_get_size.call t7
        | Ptr.null => ub "call through a null pointer"
        | _ => unsupported "call through a pointer to a function the selection does not know with this type")
      let mut size_2 : I64 := t8
      if (decide (size_2 ≥ (SInt.toS 64 (0 : I32)))) then
        return size_2
    return (SInt.toS 64 (SInt.ofInt 32 (-1)))
termination_by structural fuel

/-- C function `s_close`, ../.mpv/stream/stream_cb.c:48.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def s_close [Ext.Stream_Stream_aes_ctr_c_priv_destructor] [Ext.Stream_Stream_aes_ctr_c_s_close] [Ext.Stream_Stream_cb_c_s_close] [Ext.Stream_Stream_concat_c_s_close] [Ext.Stream_Stream_file_c_s_close] [Ext.Stream_Stream_lavf_c_close_f] [Ext.Stream_Stream_slice_c_s_close] [Ext.av_free] (fuel : Nat) (s : Ptr) : M Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let mut s_v : Ptr := s
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add p_1 1 32
    let t4 : Ptr ← Mem.load Ptr t3
    let t5 : Ptr ← Mem.load Ptr p_1
    (match t4 with
      | Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor" => Stream.Stream_aes_ctr_c.priv_destructor fuel t5
      | Ptr.fn "Stream.Stream_aes_ctr_c.s_close" => Stream.Stream_aes_ctr_c.s_close fuel t5
      | Ptr.fn "Stream.Stream_cb_c.s_close" => Stream.Stream_cb_c.s_close fuel t5
      | Ptr.fn "Stream.Stream_concat_c.s_close" => Ext.Stream_Stream_concat_c_s_close.call t5
      | Ptr.fn "Stream.Stream_file_c.s_close" => Ext.Stream_Stream_file_c_s_close.call t5
      | Ptr.fn "Stream.Stream_lavf_c.close_f" => Ext.Stream_Stream_lavf_c_close_f.call t5
      | Ptr.fn "Stream.Stream_slice_c.s_close" => Ext.Stream_Stream_slice_c_s_close.call t5
      | Ptr.null => ub "call through a null pointer"
      | _ => unsupported "call through a pointer to a function the selection does not know with this type")
    pure ()
termination_by structural fuel

/-- C function `open_cb`, ../.mpv/stream/stream_cb.c:54.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open_cb [Ext.mp_cancel_new] [Ext.mp_cancel_set_cb] [Ext.mp_cancel_set_parent] [Ext.mp_msg] [Ext.mp_split_proto] [Ext.mp_streamcb_lookup] (fuel : Nat) (stream : Ptr) : M I32 := do
  let bproto_2 ← Mem.alloca 16 8
  let user_data_4 ← Mem.alloca 8 8
  let open_fn_5 ← Mem.alloca 8 8
  let info_6 ← Mem.alloca 48 8
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let t1 : Ptr ← Talloc.ta_alloc_size stream_v (56 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_214
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut p_1 : Ptr := t3
    let t4 : Ptr ← Ptr.add stream_v 1 80
    Mem.store t4 p_1
    let t5 : Ptr ← Ptr.add stream_v 1 88
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Agg ← Misc.Bstr_h.bstr0 fuel t6
    let t8 : Agg ← Ext.mp_split_proto.call t7 Ptr.null
    Mem.storeAgg bproto_2 t8 8
    let t9 : Agg ← Mem.loadAgg bproto_2 16 8
    let t10 : Ptr ← Misc.Bstr_h.bstrto0 fuel stream_v t9
    let mut proto_3 : Ptr := t10
    Mem.undefine user_data_4 8
    Mem.undefine open_fn_5 8
    let t11 : Ptr ← Ptr.add stream_v 1 160
    let t12 : Ptr ← Mem.load Ptr t11
    let t13 : Bool ← Ext.mp_streamcb_lookup.call t12 proto_3 user_data_4 open_fn_5
    if (!t13) then
      return (SInt.ofInt 32 (-1))
    Mem.store info_6 Ptr.null
    let t14 : Ptr ← Ptr.add info_6 1 8
    Mem.zero t14 8
    let t15 : Ptr ← Ptr.add info_6 1 16
    Mem.zero t15 8
    let t16 : Ptr ← Ptr.add info_6 1 24
    Mem.zero t16 8
    let t17 : Ptr ← Ptr.add info_6 1 32
    Mem.zero t17 8
    let t18 : Ptr ← Ptr.add info_6 1 40
    Mem.zero t18 8
    let t19 : Ptr ← Mem.load Ptr open_fn_5
    let t20 : Ptr ← Mem.load Ptr user_data_4
    let t21 : Ptr ← Ptr.add stream_v 1 88
    let t22 : Ptr ← Mem.load Ptr t21
    let t23 : I32 ← (match t19 with
      | Ptr.null => ub "call through a null pointer"
      | _ => unsupported "call through a pointer to a function the selection does not know with this type")
    let mut r_7 : I32 := t23
    if (decide (r_7 < (0 : I32))) then
      if (r_7 != (SInt.ofInt 32 (-13))) then
        let t24 : Ptr ← Ptr.add stream_v 1 152
        let t25 : Ptr ← Mem.load Ptr t24
        Ext.mp_msg.call t25 (2 : I32) Statics.str_215 []
      return (0 : I32)
    let t26 : Ptr ← Ptr.add info_6 1 8
    let t27 : Ptr ← Mem.load Ptr t26
    let mut t30 : Bool := true
    if !(!(t27 != Ptr.null)) then
      let t28 : Ptr ← Ptr.add info_6 1 32
      let t29 : Ptr ← Mem.load Ptr t28
      t30 := (!(t29 != Ptr.null))
    if t30 then
      let t31 : Ptr ← Ptr.add stream_v 1 152
      let t32 : Ptr ← Mem.load Ptr t31
      Ext.mp_msg.call t32 (0 : I32) Statics.str_216 []
      return (0 : I32)
    let t33 : Agg ← Mem.loadAgg info_6 48 8
    Mem.storeAgg p_1 t33 8
    let t34 : Ptr ← Ptr.add p_1 1 16
    let t35 : Ptr ← Mem.load Ptr t34
    let mut t40 : Bool := false
    if (t35 != Ptr.null) then
      let t36 : Ptr ← Ptr.add p_1 1 16
      let t37 : Ptr ← Mem.load Ptr t36
      let t38 : Ptr ← Mem.load Ptr p_1
      let t39 : I64 ← (match t37 with
        | Ptr.null => ub "call through a null pointer"
        | _ => unsupported "call through a pointer to a function the selection does not know with this type")
      t40 := (decide (t39 ≥ (SInt.toS 64 (0 : I32))))
    if t40 then
      let t41 : Ptr ← Ptr.add stream_v 1 24
      let t42 : Ptr := (Ptr.fn "Stream.Stream_cb_c.seek")
      Mem.store t41 t42
      let t43 : Ptr ← Ptr.add stream_v 1 144
      let t44 : Bool := ((1 : I32) != 0)
      let t45 : Nat ← Mem.storeBits t43 1 1 (if t44 then 1 else 0)
      pure ()
    let t46 : Ptr ← Ptr.add stream_v 1 144
    let t47 : Bool := ((1 : I32) != 0)
    let t48 : Nat ← Mem.storeBits t46 2 1 (if t47 then 1 else 0)
    let t49 : Ptr ← Ptr.add stream_v 1 8
    let t50 : Ptr := (Ptr.fn "Stream.Stream_cb_c.fill_buffer")
    Mem.store t49 t50
    let t51 : Ptr ← Ptr.add stream_v 1 32
    let t52 : Ptr := (Ptr.fn "Stream.Stream_cb_c.get_size")
    Mem.store t51 t52
    let t53 : Ptr ← Ptr.add stream_v 1 48
    let t54 : Ptr := (Ptr.fn "Stream.Stream_cb_c.s_close")
    Mem.store t53 t54
    let t55 : Ptr ← Ptr.add p_1 1 40
    let t56 : Ptr ← Mem.load Ptr t55
    let mut t59 : Bool := false
    if (t56 != Ptr.null) then
      let t57 : Ptr ← Ptr.add stream_v 1 168
      let t58 : Ptr ← Mem.load Ptr t57
      t59 := (t58 != Ptr.null)
    if t59 then
      let t60 : Ptr ← Ptr.add p_1 1 48
      let t61 : Ptr ← Ext.mp_cancel_new.call p_1
      Mem.store t60 t61
      let t62 : Ptr ← Ptr.add p_1 1 48
      let t63 : Ptr ← Mem.load Ptr t62
      let t64 : Ptr ← Ptr.add stream_v 1 168
      let t65 : Ptr ← Mem.load Ptr t64
      Ext.mp_cancel_set_parent.call t63 t65
      let t66 : Ptr ← Ptr.add p_1 1 48
      let t67 : Ptr ← Mem.load Ptr t66
      let t68 : Ptr ← Ptr.add p_1 1 40
      let t69 : Ptr ← Mem.load Ptr t68
      let t70 : Ptr ← Mem.load Ptr p_1
      Ext.mp_cancel_set_cb.call t67 t69 t70
    return (1 : I32)
    : M I32)
  Mem.popFrame [bproto_2, user_data_4, open_fn_5, info_6]
  pure result

end Stream.Stream.Stream_cb_c
