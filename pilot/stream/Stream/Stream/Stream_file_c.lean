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

namespace Stream.Stream.Stream_file_c

/-- C function `get_size`, ../.mpv/stream/stream_file.c:102.
-/
def get_size [Ext.fstat] (fuel : Nat) (s : Ptr) : M I64 := do
  let st_2 ← Mem.alloca 144 8
  let result : I64 ← (do
    let mut s_v : Ptr := s
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    Mem.undefine st_2 144
    let t3 : I32 ← Mem.load I32 p_1
    let t4 : I32 ← Ext.fstat.call t3 st_2
    if (t4 == (0 : I32)) then
      let t5 : Ptr ← Ptr.add st_2 1 24
      let t6 : U32 ← Mem.load U32 t5
      let mut t9 : Bool := false
      if (!((UInt.band t6 (SInt.toU 32 (61440 : I32))) == (SInt.toU 32 (32768 : I32)))) then
        let t7 : Ptr ← Ptr.add s_v 1 144
        let t8 : Nat ← Mem.loadBits t7 1 1
        t9 := (!(t8 != 0))
      if t9 then
        return (SInt.toS 64 (SInt.ofInt 32 (-1)))
      let t10 : Ptr ← Ptr.add st_2 1 48
      let t11 : I64 ← Mem.load I64 t10
      if (decide (t11 ≥ (SInt.toS 64 (0 : I32)))) then
        let t12 : Ptr ← Ptr.add st_2 1 48
        let t13 : I64 ← Mem.load I64 t12
        return t13
    return (SInt.toS 64 (SInt.ofInt 32 (-1)))
    : M I64)
  Mem.popFrame [st_2]
  pure result

/-- C function `fill_buffer`, ../.mpv/stream/stream_file.c:115.
-/
def fill_buffer [Ext.fstat] [Ext.mp_cancel_get_fd] [Ext.mp_cancel_wait] [Ext.mp_msg] [Ext.poll] [Ext.read] (fuel : Nat) (s : Ptr) (buffer : Ptr) (max_len : I32) : M I32 := do
  let fds_3 ← Mem.alloca 16 4
  let result : I32 ← (do
    let mut s_v : Ptr := s
    let mut buffer_v : Ptr := buffer
    let mut max_len_v : I32 := max_len
    let t1 : Ptr ← Ptr.add s_v 1 80
    let t2 : Ptr ← Mem.load Ptr t1
    let mut p_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add p_1 1 5
    let t4 : Bool ← Mem.load Bool t3
    if t4 then
      let t5 : Ptr ← Ptr.add p_1 1 16
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : I32 ← Ext.mp_cancel_get_fd.call t6
      let mut c_2 : I32 := t7
      let t8 : I32 ← Mem.load I32 p_1
      Mem.store fds_3 t8
      let t9 : Ptr ← Ptr.add fds_3 1 4
      Mem.store t9 (SInt.toS 16 (1 : I32))
      let t10 : Ptr ← Ptr.add fds_3 1 6
      Mem.zero t10 2
      let t11 : Ptr ← Ptr.add fds_3 1 8
      Mem.store t11 c_2
      let t12 : Ptr ← Ptr.add fds_3 1 12
      Mem.store t12 (SInt.toS 16 (1 : I32))
      let t13 : Ptr ← Ptr.add fds_3 1 14
      Mem.zero t13 2
      let t14 : I32 ← Ext.poll.call fds_3 (SInt.toU 64 (if (decide (c_2 ≥ (0 : I32))) then (2 : I32) else (1 : I32))) (SInt.ofInt 32 (-1))
      let t15 : Ptr ← Ptr.add fds_3 8 (SInt.toInt (1 : I32))
      let t16 : Ptr ← Ptr.add t15 1 6
      let t17 : I16 ← Mem.load I16 t16
      if ((SInt.band (SInt.toS 32 t17) (1 : I32)) != 0) then
        return (SInt.ofInt 32 (-1))
    let mut retries_4 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      if !(decide (retries_4 < (10 : I32))) then break
      let mut j38 := false
      let mut j42 := false
      for _ in Once.mk do
        let t18 : I32 ← Mem.load I32 p_1
        let t19 : I64 ← Ext.read.call t18 buffer_v (SInt.toU 64 max_len_v)
        let mut r_5 : I32 := (SInt.toS 32 t19)
        if (decide (r_5 > (0 : I32))) then
          return r_5
        let t20 : I64 ← Stream.Stream_file_c.get_size fuel s_v
        let mut size_6 : I64 := t20
        let t21 : Ptr ← Ptr.add p_1 1 6
        let t22 : Bool ← Mem.load Bool t21
        let mut t25 : Bool := false
        if ((SInt.ofBool 32 t22) != 0) then
          let t23 : Ptr ← Ptr.add p_1 1 8
          let t24 : I64 ← Mem.load I64 t23
          t25 := (decide (size_6 > t24))
        let mut t28 : Bool := false
        if t25 then
          let t26 : Ptr ← Ptr.add p_1 1 7
          let t27 : Bool ← Mem.load Bool t26
          t28 := (!t27)
        if t28 then
          let t29 : Ptr ← Ptr.add s_v 1 152
          let t30 : Ptr ← Mem.load Ptr t29
          Ext.mp_msg.call t30 (2 : I32) Statics.str_231 []
          let t31 : Ptr ← Ptr.add p_1 1 7
          let t32 : Bool := ((1 : I32) != 0)
          Mem.store t31 t32
        let t33 : Ptr ← Ptr.add p_1 1 7
        let t34 : Bool ← Mem.load Bool t33
        let mut t37 : Bool := true
        if !(!t34) then
          let t35 : Ptr ← Ptr.add p_1 1 5
          let t36 : Bool ← Mem.load Bool t35
          t37 := ((SInt.ofBool 32 t36) != 0)
        if t37 then
          j38 := true
          break
        let t39 : Ptr ← Ptr.add p_1 1 16
        let t40 : Ptr ← Mem.load Ptr t39
        let t41 : Bool ← Ext.mp_cancel_wait.call t40 (Float.ofBits 0x3fc999999999999a)
        if t41 then
          j42 := true
          break
      if j38 then break
      if j42 then break
      let t43 : I32 := retries_4
      let t44 : I32 ← SInt.add t43 1
      retries_4 := t44
    return (0 : I32)
    : M I32)
  Mem.popFrame [fds_3]
  pure result

/-- C function `write_buffer`, ../.mpv/stream/stream_file.c:155.
-/
def write_buffer [Ext.write] (fuel : Nat) (s : Ptr) (buffer : Ptr) (len : I32) : M I32 := do
  let mut s_v : Ptr := s
  let mut buffer_v : Ptr := buffer
  let mut len_v : I32 := len
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : I32 ← Mem.load I32 p_1
  let t4 : I64 ← Ext.write.call t3 buffer_v (SInt.toU 64 len_v)
  return (SInt.toS 32 t4)

/-- C function `seek`, ../.mpv/stream/stream_file.c:161.
-/
def seek [Ext.lseek] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  let mut s_v : Ptr := s
  let mut newpos_v : I64 := newpos
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : I32 ← Mem.load I32 p_1
  let t4 : I64 ← Ext.lseek.call t3 newpos_v (0 : I32)
  return (SInt.ofBool 32 (t4 != (SInt.toS 64 (SInt.ofInt 32 (-1)))))

/-- C function `s_close`, ../.mpv/stream/stream_file.c:167.
-/
def s_close [Ext.close] (fuel : Nat) (s : Ptr) : M Unit := do
  let mut s_v : Ptr := s
  let t1 : Ptr ← Ptr.add s_v 1 80
  let t2 : Ptr ← Mem.load Ptr t1
  let mut p_1 : Ptr := t2
  let t3 : Ptr ← Ptr.add p_1 1 4
  let t4 : Bool ← Mem.load Bool t3
  if t4 then
    let t5 : I32 ← Mem.load I32 p_1
    let t6 : I32 ← Ext.close.call t5
    pure ()
  pure ()

/-- C function `mp_file_url_to_filename`, ../.mpv/stream/stream_file.c:175.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_file_url_to_filename [Ext.bstr_split_tok] [Ext.bstrcasecmp] (fuel : Nat) (talloc_ctx : Ptr) (url : Agg) : M Ptr := do
  let url_p ← Mem.alloca 16 8
  let proto_1 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    Mem.storeAgg url_p url 8
    let t1 : Agg ← Mem.loadAgg url_p 16 8
    let t2 : Agg ← Misc.Path_utils_c.mp_split_proto fuel t1 url_p
    Mem.storeAgg proto_1 t2 8
    let t3 : Agg ← Mem.loadAgg proto_1 16 8
    let t4 : I32 ← Misc.Bstr_h.bstrcasecmp0 fuel t3 Statics.str_60
    if (t4 != (0 : I32)) then
      return Ptr.null
    let t5 : Agg ← Mem.loadAgg url_p 16 8
    let t6 : Ptr ← Misc.Bstr_h.bstrto0 fuel talloc_ctx_v t5
    let mut filename_2 : Ptr := t6
    Stream.Stream_c.mp_url_unescape_inplace fuel filename_2
    return filename_2
    : M Ptr)
  Mem.popFrame [url_p, proto_1]
  pure result

/-- C function `mp_file_get_path`, ../.mpv/stream/stream_file.c:192.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_file_get_path [Ext.bstr_split_tok] [Ext.bstrcasecmp] (fuel : Nat) (talloc_ctx : Ptr) (url : Agg) : M Ptr := do
  let url_p ← Mem.alloca 16 8
  let cl2 ← Mem.alloca 16 8
  let result : Ptr ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    Mem.storeAgg url_p url 8
    let t1 : Agg ← Mem.loadAgg url_p 16 8
    Mem.undefine cl2 16
    Mem.store cl2 Ptr.null
    let t3 : Ptr ← Ptr.add cl2 1 8
    Mem.zero t3 8
    let t4 : Agg ← Misc.Path_utils_c.mp_split_proto fuel t1 cl2
    let t5 : U64 ← Agg.get U64 t4 8
    if (t5 != 0) then
      let t6 : Agg ← Mem.loadAgg url_p 16 8
      let t7 : Ptr ← Stream.Stream_file_c.mp_file_url_to_filename fuel talloc_ctx_v t6
      return t7
    else
      let t8 : Agg ← Mem.loadAgg url_p 16 8
      let t9 : Ptr ← Misc.Bstr_h.bstrto0 fuel talloc_ctx_v t8
      return t9
    : M Ptr)
  Mem.popFrame [url_p, cl2]
  pure result

/-- C function `check_stream_network`, ../.mpv/stream/stream_file.c:215.
-/
def check_stream_network [Ext.fstatfs] (fuel : Nat) (fd : I32) : M Bool := do
  let fs_1 ← Mem.alloca 120 8
  let stypes_2 ← Mem.alloca 100 4
  let result : Bool ← (do
    let mut fd_v : I32 := fd
    Mem.undefine fs_1 120
    Mem.storeList stypes_2 [(SInt.toU 32 (1397113167 : I32)), (SInt.toU 32 (1635083891 : I32)), (SInt.toU 32 (12805120 : I32)), (4283649346 : U32), (SInt.toU 32 (1937076805 : I32)), (SInt.toU 32 (428016422 : I32)), (SInt.toU 32 (1702057286 : I32)), (SInt.toU 32 (1702057283 : I32)), (SInt.toU 32 (18225520 : I32)), (SInt.toU 32 (1196443219 : I32)), (SInt.toU 32 (1799439955 : I32)), (SInt.toU 32 (198183888 : I32)), (SInt.toU 32 (22092 : I32)), (SInt.toU 32 (26985 : I32)), (SInt.toU 32 (1852207972 : I32)), (2866260714 : U32), (SInt.toU 32 (1346981957 : I32)), (SInt.toU 32 (20859 : I32)), (3203391149 : U32), (3133910204 : U32), (SInt.toU 32 (1952539503 : I32)), (4266872130 : U32), (SInt.toU 32 (1633904243 : I32)), (SInt.toU 32 (19993000 : I32)), (SInt.toU 32 (0 : I32))]
    let t1 : I32 ← Ext.fstatfs.call fd_v fs_1
    if (t1 == (0 : I32)) then
      let mut i_3 : I32 := (0 : I32)
      for _ in Fuel.mk fuel do
        let t2 : Ptr ← Ptr.add stypes_2 4 (SInt.toInt i_3)
        let t3 : U32 ← Mem.load U32 t2
        if !(t3 != 0) then break
        for _ in Once.mk do
          let t4 : Ptr ← Ptr.add stypes_2 4 (SInt.toInt i_3)
          let t5 : U32 ← Mem.load U32 t4
          let t6 : I64 ← Mem.load I64 fs_1
          if ((UInt.toS 64 t5) == t6) then
            return ((1 : I32) != 0)
        let t7 : I32 := i_3
        let t8 : I32 ← SInt.add t7 1
        i_3 := t8
    return ((0 : I32) != 0)
    : M Bool)
  Mem.popFrame [fs_1, stypes_2]
  pure result

/-- C function `open_f`, ../.mpv/stream/stream_file.c:276.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def open_f [Adjacency] [Ext.«__errno_location»] [Ext.bstr_split_tok] [Ext.bstrcasecmp] [Ext.fcntl] [Ext.fstat] [Ext.fstatfs] [Ext.lseek] [Ext.mp_cancel_new] [Ext.mp_cancel_set_parent] [Ext.mp_msg] [Ext.mp_strerror_buf] [Ext.«open»] [Ext.strstr] [Ext.strtol] (fuel : Nat) (stream : Ptr) (args : Ptr) : M I32 := do
  let v_end_10 ← Mem.alloca 8 8
  let st_12 ← Mem.alloca 144 8
  let cl4 ← Mem.alloca 24 8
  let cl90 ← Mem.alloca 80 1
  let result : I32 ← (do
    let mut stream_v : Ptr := stream
    let mut args_v : Ptr := args
    let t1 : Ptr ← Talloc.ta_alloc_size stream_v (24 : U64)
    let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_232
    let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
    let mut p_1 : Ptr := t3
    Mem.undefine cl4 24
    Mem.store cl4 (SInt.ofInt 32 (-1))
    let t5 : Ptr ← Ptr.add cl4 1 4
    Mem.zero t5 1
    let t6 : Ptr ← Ptr.add cl4 1 5
    Mem.zero t6 1
    let t7 : Ptr ← Ptr.add cl4 1 6
    Mem.zero t7 1
    let t8 : Ptr ← Ptr.add cl4 1 7
    Mem.zero t8 1
    let t9 : Ptr ← Ptr.add cl4 1 8
    Mem.zero t9 8
    let t10 : Ptr ← Ptr.add cl4 1 16
    Mem.zero t10 8
    let t11 : Agg ← Mem.loadAgg cl4 24 8
    Mem.storeAgg p_1 t11 8
    let t12 : Ptr ← Ptr.add stream_v 1 80
    Mem.store t12 p_1
    let t13 : Ptr ← Ptr.add stream_v 1 144
    let t14 : Bool := ((1 : I32) != 0)
    let t15 : Nat ← Mem.storeBits t13 4 1 (if t14 then 1 else 0)
    let t16 : Ptr ← Ptr.add args_v 1 24
    let t17 : I32 ← Mem.load I32 t16
    let t18 : I32 ← SInt.shl (1 : I32) (SInt.toInt (5 : I32))
    let mut strict_fs_2 : Bool := ((SInt.band t17 t18) != 0)
    let t19 : Ptr ← Ptr.add stream_v 1 68
    let t20 : I32 ← Mem.load I32 t19
    let t21 : I32 ← SInt.shl (1 : I32) (SInt.toInt (0 : I32))
    let mut write_3 : Bool := ((SInt.ofBool 32 (t20 == t21)) != 0)
    let mut m_4 : I32 := (SInt.bor (524288 : I32) (if ((SInt.ofBool 32 write_3) != 0) then (SInt.bor (SInt.bor (2 : I32) (64 : I32)) (512 : I32)) else (0 : I32)))
    let t22 : Ptr ← Ptr.add stream_v 1 96
    let t23 : Ptr ← Mem.load Ptr t22
    let mut filename_5 : Ptr := t23
    let mut url_6 : Ptr := Statics.str_62
    if (!strict_fs_2) then
      let t24 : Ptr ← Ptr.add stream_v 1 88
      let t25 : Ptr ← Mem.load Ptr t24
      let t26 : Agg ← Misc.Bstr_h.bstr0 fuel t25
      let t27 : Ptr ← Stream.Stream_file_c.mp_file_url_to_filename fuel stream_v t26
      let mut fn_7 : Ptr := t27
      if (fn_7 != Ptr.null) then
        let t28 : Ptr ← Ptr.add stream_v 1 96
        Mem.store t28 fn_7
        filename_5 := fn_7
      let t29 : Ptr ← Ptr.add stream_v 1 88
      let t30 : Ptr ← Mem.load Ptr t29
      url_6 := t30
    let t31 : I32 ← Libc.strncmp url_6 Statics.str_233 (SInt.toU 64 (10 : I32))
    let mut is_fdclose_8 : Bool := ((SInt.ofBool 32 (t31 == (0 : I32))) != 0)
    let t32 : I32 ← Libc.strncmp url_6 Statics.str_234 (SInt.toU 64 (5 : I32))
    if ((t32 == (0 : I32)) || ((SInt.ofBool 32 is_fdclose_8) != 0)) then
      let t33 : Ptr ← Ptr.add stream_v 1 144
      let t34 : Bool := ((0 : I32) != 0)
      let t35 : Nat ← Mem.storeBits t33 4 1 (if t34 then 1 else 0)
      let t36 : Ptr ← Ptr.add stream_v 1 88
      let t37 : Ptr ← Mem.load Ptr t36
      let t38 : Ptr ← Ext.strstr.call t37 Statics.str_156
      let t39 : Ptr ← Ptr.add t38 1 (SInt.toInt (3 : I32))
      let mut begin_9 : Ptr := t39
      Mem.store v_end_10 Ptr.null
      let t40 : I64 ← Ext.strtol.call begin_9 v_end_10 (0 : I32)
      let t41 : I32 := (SInt.toS 32 t40)
      Mem.store p_1 t41
      let t42 : Ptr ← Mem.load Ptr v_end_10
      let t43 : Bool ← Ptr.eq t42 begin_9
      let mut t47 : Bool := true
      if !t43 then
        let t44 : Ptr ← Mem.load Ptr v_end_10
        let t45 : Ptr ← Ptr.add t44 1 (SInt.toInt (0 : I32))
        let t46 : I8 ← Mem.load I8 t45
        t47 := ((SInt.toS 32 t46) != 0)
      let mut t49 : Bool := true
      if !t47 then
        let t48 : I32 ← Mem.load I32 p_1
        t49 := (decide (t48 < (0 : I32)))
      if t49 then
        let t50 : Ptr ← Ptr.add stream_v 1 152
        let t51 : Ptr ← Mem.load Ptr t50
        let t52 : Ptr ← Ptr.add stream_v 1 88
        let t53 : Ptr ← Mem.load Ptr t52
        Ext.mp_msg.call t51 (1 : I32) Statics.str_235 [(VArg.ptr "char" t53)]
        return (0 : I32)
      let t54 : I32 ← Mem.load I32 p_1
      let t55 : I32 ← Ext.fcntl.call t54 (1 : I32) []
      if (t55 == (SInt.ofInt 32 (-1))) then
        let t56 : Ptr ← Ptr.add stream_v 1 152
        let t57 : Ptr ← Mem.load Ptr t56
        let t58 : I32 ← Mem.load I32 p_1
        Ext.mp_msg.call t57 (1 : I32) Statics.str_236 [(VArg.sint "int" t58)]
        return (0 : I32)
      if is_fdclose_8 then
        let t59 : Ptr ← Ptr.add p_1 1 4
        let t60 : Bool := ((1 : I32) != 0)
        Mem.store t59 t60
    else
      let mut t62 : Bool := false
      if (!strict_fs_2) then
        let t61 : I32 ← Libc.strcmp filename_5 Statics.str_237
        t62 := (!(t61 != 0))
      if t62 then
        let t63 : Ptr ← Ptr.add stream_v 1 144
        let t64 : Bool := ((0 : I32) != 0)
        let t65 : Nat ← Mem.storeBits t63 4 1 (if t64 then 1 else 0)
        if (!write_3) then
          let t66 : Ptr ← Ptr.add stream_v 1 152
          let t67 : Ptr ← Mem.load Ptr t66
          Ext.mp_msg.call t67 (3 : I32) Statics.str_238 []
          let t68 : I32 := (0 : I32)
          Mem.store p_1 t68
        else
          let t69 : Ptr ← Ptr.add stream_v 1 152
          let t70 : Ptr ← Mem.load Ptr t69
          Ext.mp_msg.call t70 (3 : I32) Statics.str_239 []
          let t71 : I32 := (1 : I32)
          Mem.store p_1 t71
      else
        let t72 : Ptr ← Ptr.add stream_v 1 88
        let t73 : Ptr ← Mem.load Ptr t72
        let t74 : Agg ← Misc.Bstr_h.bstr0 fuel t73
        let t75 : Bool ← Misc.Bstr_h.bstr_startswith0 fuel t74 Statics.str_240
        if t75 then
          let t76 : Ptr ← Ptr.add p_1 1 7
          let t77 : Bool := ((1 : I32) != 0)
          Mem.store t76 t77
        let mut openmode_11 : U32 := (SInt.toU 32 (SInt.bor (256 : I32) (128 : I32)))
        let t78 : I32 ← SInt.shr (256 : I32) (SInt.toInt (3 : I32))
        let t79 : I32 ← SInt.shr (128 : I32) (SInt.toInt (3 : I32))
        let t80 : I32 ← SInt.shr (256 : I32) (SInt.toInt (3 : I32))
        let t81 : I32 ← SInt.shr t80 (SInt.toInt (3 : I32))
        let t82 : I32 ← SInt.shr (128 : I32) (SInt.toInt (3 : I32))
        let t83 : I32 ← SInt.shr t82 (SInt.toInt (3 : I32))
        let t84 : U32 := (UInt.bor openmode_11 (SInt.toU 32 (SInt.bor (SInt.bor (SInt.bor t78 t79) t81) t83)))
        openmode_11 := t84
        if (!write_3) then
          let t85 : I32 := (SInt.bor m_4 (2048 : I32))
          m_4 := t85
        let t86 : I32 ← Ext.«open».call filename_5 (SInt.bor m_4 (0 : I32)) [(VArg.uint "int" openmode_11)]
        Mem.store p_1 t86
        let t87 : I32 ← Mem.load I32 p_1
        if (decide (t87 < (0 : I32))) then
          let t88 : Ptr ← Ptr.add stream_v 1 152
          let t89 : Ptr ← Mem.load Ptr t88
          Mem.undefine cl90 80
          Mem.storeList cl90 [(SInt.toS 8 (0 : I32))]
          let t91 : Ptr ← Ptr.add cl90 1 1
          Mem.zero t91 79
          let t92 : Ptr ← Ext.«__errno_location».call
          let t93 : I32 ← Mem.load I32 t92
          let t94 : Ptr ← Ext.mp_strerror_buf.call cl90 (SInt.toU 64 (80 : I32)) t93
          Ext.mp_msg.call t89 (1 : I32) Statics.str_241 [(VArg.ptr "char" filename_5), (VArg.ptr "char" t94)]
          return (0 : I32)
        let t95 : Ptr ← Ptr.add p_1 1 4
        let t96 : Bool := ((1 : I32) != 0)
        Mem.store t95 t96
    Mem.undefine st_12 144
    let mut is_sock_or_fifo_13 : Bool := ((0 : I32) != 0)
    let t97 : I32 ← Mem.load I32 p_1
    let t98 : I32 ← Ext.fstat.call t97 st_12
    if (t98 == (0 : I32)) then
      let t99 : Ptr ← Ptr.add st_12 1 24
      let t100 : U32 ← Mem.load U32 t99
      if ((UInt.band t100 (SInt.toU 32 (61440 : I32))) == (SInt.toU 32 (16384 : I32))) then
        let t101 : Ptr ← Ptr.add stream_v 1 144
        let t102 : Bool := ((1 : I32) != 0)
        let t103 : Nat ← Mem.storeBits t101 5 1 (if t102 then 1 else 0)
        pure ()
      else
        let t104 : Ptr ← Ptr.add st_12 1 24
        let t105 : U32 ← Mem.load U32 t104
        if ((UInt.band t105 (SInt.toU 32 (61440 : I32))) == (SInt.toU 32 (32768 : I32))) then
          let t106 : Ptr ← Ptr.add p_1 1 6
          let t107 : Bool := ((1 : I32) != 0)
          Mem.store t106 t107
          let t108 : Ptr ← Ptr.add stream_v 1 144
          let t109 : Bool := ((1 : I32) != 0)
          let t110 : Nat ← Mem.storeBits t108 6 1 (if t109 then 1 else 0)
          let t111 : I32 ← Mem.load I32 p_1
          let t112 : I32 ← Ext.fcntl.call t111 (3 : I32) []
          let mut val_14 : I32 := (UInt.toS 32 (UInt.band (SInt.toU 32 t112) (UInt.bnot (SInt.toU 32 (2048 : I32)))))
          let t113 : I32 ← Mem.load I32 p_1
          let t114 : I32 ← Ext.fcntl.call t113 (4 : I32) [(VArg.sint "int" val_14)]
          pure ()
        else
          let t115 : Ptr ← Ptr.add st_12 1 24
          let t116 : U32 ← Mem.load U32 t115
          let mut t119 : Bool := true
          if !((UInt.band t116 (SInt.toU 32 (61440 : I32))) == (SInt.toU 32 (49152 : I32))) then
            let t117 : Ptr ← Ptr.add st_12 1 24
            let t118 : U32 ← Mem.load U32 t117
            t119 := ((UInt.band t118 (SInt.toU 32 (61440 : I32))) == (SInt.toU 32 (4096 : I32)))
          let t120 : Bool := ((SInt.ofBool 32 t119) != 0)
          is_sock_or_fifo_13 := t120
          let t121 : Ptr ← Ptr.add p_1 1 5
          let t122 : Bool := ((1 : I32) != 0)
          Mem.store t121 t122
    let t123 : I32 ← Mem.load I32 p_1
    let t124 : I64 ← Ext.lseek.call t123 (SInt.toS 64 (0 : I32)) (2 : I32)
    let mut len_15 : I64 := t124
    let t125 : I32 ← Mem.load I32 p_1
    let t126 : I64 ← Ext.lseek.call t125 (SInt.toS 64 (0 : I32)) (0 : I32)
    if (len_15 != (SInt.toS 64 (SInt.ofInt 32 (-1)))) then
      let t127 : Ptr ← Ptr.add stream_v 1 24
      let t128 : Ptr := (Ptr.fn "Stream.Stream_file_c.seek")
      Mem.store t127 t128
      let t129 : Ptr ← Ptr.add stream_v 1 144
      let t130 : Bool := ((1 : I32) != 0)
      let t131 : Nat ← Mem.storeBits t129 1 1 (if t130 then 1 else 0)
      pure ()
    let t132 : Ptr ← Ptr.add stream_v 1 144
    let t133 : Bool := ((1 : I32) != 0)
    let t134 : Nat ← Mem.storeBits t132 2 1 (if t133 then 1 else 0)
    let t135 : Ptr ← Ptr.add stream_v 1 8
    let t136 : Ptr := (Ptr.fn "Stream.Stream_file_c.fill_buffer")
    Mem.store t135 t136
    let t137 : Ptr ← Ptr.add stream_v 1 16
    let t138 : Ptr := (Ptr.fn "Stream.Stream_file_c.write_buffer")
    Mem.store t137 t138
    let t139 : Ptr ← Ptr.add stream_v 1 32
    let t140 : Ptr := (Ptr.fn "Stream.Stream_file_c.get_size")
    Mem.store t139 t140
    let t141 : Ptr ← Ptr.add stream_v 1 48
    let t142 : Ptr := (Ptr.fn "Stream.Stream_file_c.s_close")
    Mem.store t141 t142
    let mut t145 : Bool := true
    if !((SInt.ofBool 32 is_sock_or_fifo_13) != 0) then
      let t143 : I32 ← Mem.load I32 p_1
      let t144 : Bool ← Stream.Stream_file_c.check_stream_network fuel t143
      t145 := ((SInt.ofBool 32 t144) != 0)
    if t145 then
      let t146 : Ptr ← Ptr.add stream_v 1 144
      let t147 : Bool := ((1 : I32) != 0)
      let t148 : Nat ← Mem.storeBits t146 0 1 (if t147 then 1 else 0)
      pure ()
    let t149 : Ptr ← Ptr.add p_1 1 8
    let t150 : I64 ← Stream.Stream_file_c.get_size fuel stream_v
    Mem.store t149 t150
    let t151 : Ptr ← Ptr.add p_1 1 16
    let t152 : Ptr ← Ext.mp_cancel_new.call p_1
    Mem.store t151 t152
    let t153 : Ptr ← Ptr.add stream_v 1 168
    let t154 : Ptr ← Mem.load Ptr t153
    if (t154 != Ptr.null) then
      let t155 : Ptr ← Ptr.add p_1 1 16
      let t156 : Ptr ← Mem.load Ptr t155
      let t157 : Ptr ← Ptr.add stream_v 1 168
      let t158 : Ptr ← Mem.load Ptr t157
      Ext.mp_cancel_set_parent.call t156 t158
    return (1 : I32)
    : M I32)
  Mem.popFrame [v_end_10, st_12, cl4, cl90]
  pure result

end Stream.Stream.Stream_file_c
