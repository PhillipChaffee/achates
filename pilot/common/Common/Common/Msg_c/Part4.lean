import Achates
import Common.Statics
import Common.Externals
import Common.Common.Msg_c
import Common.Common.Msg_c.Part2
import Common.Common.Msg_c.Part3
import Common.Common.Msg_h
import Common.Misc.Bstr_c
import Common.Misc.Bstr_h
import Common.Misc.Codepoint_width_c

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Msg_c

/-- C function `append_terminal_line`, ../.mpv/common/msg.c:384.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def append_terminal_line [Ext.bstr_eatstart] [Ext.mp_time_sec] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (lev : I32) (text : Agg) (term_msg : Ptr) (line_w : Ptr) (term_w : I32) : M Unit := do
  let text_p ← Mem.alloca 16 8
  let cut_pos_4 ← Mem.alloca 8 8
  let rem_8 ← Mem.alloca 16 8
  let cl33 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    Mem.storeAgg text_p text 8
    let mut term_msg_v : Ptr := term_msg
    let mut line_w_v : Ptr := line_w
    let mut term_w_v : I32 := term_w
    let t1 : Ptr ← Mem.load Ptr log_v
    let mut root_1 : Ptr := t1
    let t2 : Ptr ← Ptr.add term_msg_v 1 8
    let t3 : U64 ← Mem.load U64 t2
    let mut start_2 : U64 := t3
    let t4 : Ptr ← Ptr.add root_1 1 154
    let t5 : Bool ← Mem.load Bool t4
    if t5 then
      let t6 : F64 ← Ext.mp_time_sec.call
      let t7 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel root_1 term_msg_v Statics.str_215 [(VArg.f64 t6)]
      pure ()
    let mut t10 : Bool := true
    if !(decide (lev_v ≥ (5 : I32))) then
      let t8 : Ptr ← Ptr.add root_1 1 172
      let t9 : I32 ← Mem.load I32 t8
      t10 := (t9 != 0)
    let mut t13 : Bool := true
    if !t10 then
      let t11 : Ptr ← Ptr.add root_1 1 153
      let t12 : Bool ← Mem.load Bool t11
      t13 := ((SInt.ofBool 32 t12) != 0)
    let mut t18 : Ptr := default
    if t13 then
      let t14 : Ptr ← Ptr.add log_v 1 16
      let t15 : Ptr ← Mem.load Ptr t14
      t18 := t15
    else
      let t16 : Ptr ← Ptr.add log_v 1 8
      let t17 : Ptr ← Mem.load Ptr t16
      t18 := t17
    let mut log_prefix_3 : Ptr := t18
    if (log_prefix_3 != Ptr.null) then
      let t19 : Ptr ← Ptr.add root_1 1 153
      let t20 : Bool ← Mem.load Bool t19
      if t20 then
        Common.Msg_c.pretty_print_module fuel root_1 term_msg_v log_prefix_3 lev_v
      else
        let t21 : I32 ← Misc.Bstr_c.bstr_xappend_asprintf fuel root_1 term_msg_v Statics.str_216 [(VArg.ptr "const char" log_prefix_3)]
        pure ()
    let t22 : Agg ← Mem.loadAgg text_p 16 8
    Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t22
    Mem.store cut_pos_4 Ptr.null
    let mut ellipsis_width_5 : I32 := (2 : I32)
    let t23 : Agg ← Mem.loadAgg term_msg_v 16 8
    let t24 : Ptr ← Ptr.add term_msg_v 1 8
    let t25 : U64 ← Mem.load U64 t24
    let t26 : Agg ← Misc.Bstr_c.bstr_splice fuel t23 (UInt.toS 32 start_2) (UInt.toS 32 t25)
    let t27 : I32 ← SInt.sub term_w_v ellipsis_width_5
    let t28 : I32 ← Misc.Codepoint_width_c.term_disp_width fuel t26 t27 cut_pos_4
    let mut width_6 : I32 := t28
    let t29 : Ptr ← Mem.load Ptr cut_pos_4
    if (t29 != Ptr.null) then
      let t30 : Ptr ← Mem.load Ptr cut_pos_4
      let t31 : Ptr ← Mem.load Ptr term_msg_v
      let t32 : I64 ← Ptr.diff t30 t31 1
      let mut new_len_7 : I32 := (SInt.toS 32 t32)
      Mem.undefine cl33 16
      let t34 : Ptr ← Mem.load Ptr cut_pos_4
      Mem.store cl33 t34
      let t35 : Ptr ← Ptr.add term_msg_v 1 8
      let t36 : U64 ← Mem.load U64 t35
      let t37 : Ptr ← Ptr.add cl33 1 8
      Mem.store t37 (t36 - (SInt.toU 64 new_len_7))
      let t38 : Agg ← Mem.loadAgg cl33 16 8
      let t39 : Agg ← Misc.Bstr_h.bstrdup fuel Ptr.null t38
      Mem.storeAgg rem_8 t39 8
      let t40 : Ptr ← Mem.load Ptr rem_8
      let mut ptr_9 : Ptr := t40
      let t41 : Ptr ← Ptr.add term_msg_v 1 8
      let t42 : U64 := (SInt.toU 64 new_len_7)
      Mem.store t41 t42
      let t43 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_217
      Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t43
      for _ in Fuel.mk fuel do
        let t44 : Ptr ← Ptr.add rem_8 1 8
        let t45 : U64 ← Mem.load U64 t44
        if !(t45 != 0) then break
        let t46 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel rem_8 Statics.str_73
        if t46 then
          let t47 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_73
          Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t47
          continue
        let t48 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel rem_8 Statics.str_218
        if t48 then
          let t49 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_218
          Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t49
          for _ in Fuel.mk fuel do
            let t50 : Ptr ← Ptr.add rem_8 1 8
            let t51 : U64 ← Mem.load U64 t50
            let mut t60 : Bool := false
            if (t51 != 0) then
              let t52 : Ptr ← Mem.load Ptr rem_8
              let t53 : U8 ← Mem.load U8 t52
              let mut t56 : Bool := false
              if (decide ((UInt.toS 32 t53) ≥ (64 : I32))) then
                let t54 : Ptr ← Mem.load Ptr rem_8
                let t55 : U8 ← Mem.load U8 t54
                t56 := (decide ((UInt.toS 32 t55) ≤ (126 : I32)))
              let mut t59 : Bool := true
              if !t56 then
                let t57 : Ptr ← Mem.load Ptr rem_8
                let t58 : U8 ← Mem.load U8 t57
                t59 := ((UInt.toS 32 t58) == (109 : I32))
              t60 := (!t59)
            if !t60 then break
            let t61 : Agg ← Mem.loadAgg rem_8 16 8
            let t62 : Agg ← Misc.Bstr_c.bstr_splice fuel t61 (0 : I32) (1 : I32)
            Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t62
            let t63 : Agg ← Mem.loadAgg rem_8 16 8
            let t64 : Agg ← Misc.Bstr_h.bstr_cut fuel t63 (1 : I32)
            Mem.storeAgg rem_8 t64 8
          let t65 : Agg ← Mem.loadAgg rem_8 16 8
          let t66 : Agg ← Misc.Bstr_c.bstr_splice fuel t65 (0 : I32) (1 : I32)
          Misc.Bstr_c.bstr_xappend fuel root_1 term_msg_v t66
        let t67 : Agg ← Mem.loadAgg rem_8 16 8
        let t68 : Agg ← Misc.Bstr_h.bstr_cut fuel t67 (1 : I32)
        Mem.storeAgg rem_8 t68 8
      Talloc.ta_free ptr_9
      let t69 : I32 ← SInt.add width_6 ellipsis_width_5
      width_6 := t69
    let t70 : Ptr ← Ptr.add root_1 1 167
    let t71 : I32 ← Common.Msg_c.term_msg_fileno fuel root_1 lev_v
    let t72 : Ptr ← Ptr.add t70 1 (SInt.toInt t71)
    let t73 : Bool ← Mem.load Bool t72
    let t74 : I32 := (if ((SInt.ofBool 32 t73) != 0) then width_6 else (0 : I32))
    Mem.store line_w_v t74
    pure ()
    : M Unit)
  Mem.popFrame [text_p, cut_pos_4, rem_8, cl33]
  pure result

/-- C function `write_term_msg`, ../.mpv/common/msg.c:517.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def write_term_msg [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (lev : I32) (text : Agg) (out : Ptr) : M Unit := do
  let text_p ← Mem.alloca 16 8
  let term_w_4 ← Mem.alloca 4 4
  let term_h_5 ← Mem.alloca 4 4
  let str_7 ← Mem.alloca 16 8
  let line_8 ← Mem.alloca 16 8
  let line_w_10 ← Mem.alloca 4 4
  let line_w_11 ← Mem.alloca 4 4
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    Mem.storeAgg text_p text 8
    let mut out_v : Ptr := out
    let t1 : Ptr ← Mem.load Ptr log_v
    let mut root_1 : Ptr := t1
    let t2 : Bool ← Common.Msg_c.test_terminal_level fuel log_v lev_v
    let mut print_term_2 : Bool := t2
    let t3 : I32 ← Common.Msg_c.term_msg_fileno fuel root_1 lev_v
    let mut fileno_3 : I32 := t3
    Mem.store term_w_4 (0 : I32)
    Mem.store term_h_5 (0 : I32)
    let mut t7 : Bool := false
    if ((SInt.ofBool 32 print_term_2) != 0) then
      let t4 : Ptr ← Ptr.add root_1 1 167
      let t5 : Ptr ← Ptr.add t4 1 (SInt.toInt fileno_3)
      let t6 : Bool ← Mem.load Bool t5
      t7 := ((SInt.ofBool 32 t6) != 0)
    if t7 then
      Ext.terminal_get_size.call term_w_4 term_h_5
    let t8 : Ptr ← Ptr.add out_v 1 8
    let t9 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t8 t9
    let t10 : Ptr ← Ptr.add root_1 1 264
    let t11 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t10 t11
    let mut term_msg_lines_6 : I32 := (0 : I32)
    let t12 : Agg ← Mem.loadAgg text_p 16 8
    Mem.storeAgg str_7 t12 8
    for _ in Fuel.mk fuel do
      let t13 : Ptr ← Ptr.add str_7 1 8
      let t14 : U64 ← Mem.load U64 t13
      if !(t14 != 0) then break
      let t15 : Agg ← Mem.loadAgg str_7 16 8
      let t16 : Agg ← Misc.Bstr_h.bstr_getline fuel t15 str_7
      Mem.storeAgg line_8 t16 8
      let t17 : Ptr ← Mem.load Ptr line_8
      let t18 : Ptr ← Ptr.add line_8 1 8
      let t19 : U64 ← Mem.load U64 t18
      let t20 : Ptr ← Ptr.add t17 1 (UInt.toInt (t19 - (SInt.toU 64 (1 : I32))))
      let t21 : U8 ← Mem.load U8 t20
      if ((UInt.toS 32 t21) != (10 : I32)) then
        let t22 : Ptr ← Ptr.add str_7 1 8
        let t23 : U64 ← Mem.load U64 t22
        let mut t24 : Unit := default
        if (t23 == (SInt.toU 64 (0 : I32))) then
          t24 := ()
        else
          Libc.«__assert_fail» Statics.str_223 Statics.str_205 (SInt.toU 32 (537 : I32)) Statics.str_224
          t24 := ()
        let t25 : Agg ← Mem.loadAgg line_8 16 8
        Mem.storeAgg str_7 t25 8
        break
      let t26 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel line_8 Statics.str_225
      let mut clip_9 : Bool := t26
      if print_term_2 then
        Mem.undefine line_w_10 4
        let t27 : Agg ← Mem.loadAgg line_8 16 8
        let t28 : Ptr ← Ptr.add root_1 1 256
        let mut t30 : Bool := false
        if ((SInt.ofBool 32 clip_9) != 0) then
          let t29 : I32 ← Mem.load I32 term_w_4
          t30 := (t29 != 0)
        let mut t32 : I32 := default
        if t30 then
          let t31 : I32 ← Mem.load I32 term_w_4
          t32 := t31
        else
          t32 := (2147483647 : I32)
        Common.Msg_c.append_terminal_line fuel log_v lev_v t27 t28 line_w_10 t32
        let t33 : I32 ← Mem.load I32 line_w_10
        let mut t35 : Bool := true
        if !(!(t33 != 0)) then
          let t34 : I32 ← Mem.load I32 term_w_4
          t35 := (!(t34 != 0))
        let mut t42 : I32 := default
        if t35 then
          t42 := (1 : I32)
        else
          let t36 : I32 ← Mem.load I32 line_w_10
          let t37 : I32 ← Mem.load I32 term_w_4
          let t38 : I32 ← SInt.add t36 t37
          let t39 : I32 ← SInt.sub t38 (1 : I32)
          let t40 : I32 ← Mem.load I32 term_w_4
          let t41 : I32 ← SInt.div t39 t40
          t42 := t41
        let t43 : I32 ← SInt.add term_msg_lines_6 t42
        term_msg_lines_6 := t43
      let t44 : Agg ← Mem.loadAgg line_8 16 8
      Common.Msg_c.write_msg_to_buffers fuel log_v lev_v t44
    if (lev_v == (4 : I32)) then
      Mem.store line_w_11 (0 : I32)
      let t45 : Bool ← Misc.Bstr_h.bstr_eatstart0 fuel str_7 Statics.str_225
      let mut clip_12 : Bool := t45
      let t46 : Ptr ← Ptr.add str_7 1 8
      let t47 : U64 ← Mem.load U64 t46
      if ((t47 != 0) && ((SInt.ofBool 32 print_term_2) != 0)) then
        let t48 : Agg ← Mem.loadAgg str_7 16 8
        let t49 : Ptr ← Ptr.add root_1 1 256
        let mut t51 : Bool := false
        if ((SInt.ofBool 32 clip_12) != 0) then
          let t50 : I32 ← Mem.load I32 term_w_4
          t51 := (t50 != 0)
        let mut t53 : I32 := default
        if t51 then
          let t52 : I32 ← Mem.load I32 term_w_4
          t53 := t52
        else
          t53 := (2147483647 : I32)
        Common.Msg_c.append_terminal_line fuel log_v lev_v t48 t49 line_w_11 t53
      let t54 : I32 ← Mem.load I32 term_w_4
      let mut t63 : I32 := default
      if (!(t54 != 0)) then
        let t55 : Ptr ← Ptr.add str_7 1 8
        let t56 : U64 ← Mem.load U64 t55
        t63 := (if (t56 != 0) then (1 : I32) else (0 : I32))
      else
        let t57 : I32 ← Mem.load I32 line_w_11
        let t58 : I32 ← Mem.load I32 term_w_4
        let t59 : I32 ← SInt.add t57 t58
        let t60 : I32 ← SInt.sub t59 (1 : I32)
        let t61 : I32 ← Mem.load I32 term_w_4
        let t62 : I32 ← SInt.div t60 t61
        t63 := t62
      let t64 : I32 ← SInt.add term_msg_lines_6 t63
      term_msg_lines_6 := t64
    else
      let t65 : Ptr ← Ptr.add str_7 1 8
      let t66 : U64 ← Mem.load U64 t65
      if (t66 != 0) then
        let t67 : Ptr ← Ptr.add log_v 1 48
        let t68 : Ptr ← Ptr.add t67 16 (SInt.toInt lev_v)
        let t69 : Agg ← Mem.loadAgg str_7 16 8
        Misc.Bstr_c.bstr_xappend fuel Ptr.null t68 t69
    let mut t72 : Bool := false
    if ((SInt.ofBool 32 print_term_2) != 0) then
      let t70 : Ptr ← Ptr.add root_1 1 264
      let t71 : U64 ← Mem.load U64 t70
      t72 := ((t71 != 0) || (lev_v == (4 : I32)))
    if t72 then
      Common.Msg_c.prepare_prefix fuel root_1 out_v lev_v term_msg_lines_6
      let t73 : Ptr ← Ptr.add root_1 1 164
      let t74 : Ptr ← Ptr.add t73 1 (SInt.toInt fileno_3)
      let t75 : Bool ← Mem.load Bool t74
      let mut t78 : Bool := false
      if ((SInt.ofBool 32 t75) != 0) then
        let t76 : Ptr ← Ptr.add root_1 1 264
        let t77 : U64 ← Mem.load U64 t76
        t78 := (t77 != 0)
      if t78 then
        Common.Msg_c.set_msg_color fuel root_1 out_v lev_v
        let t79 : Ptr ← Ptr.add root_1 1 256
        Common.Msg_c.set_term_color fuel root_1 t79 (SInt.ofInt 32 (-1))
      let t80 : Ptr ← Ptr.add root_1 1 256
      let t81 : Agg ← Mem.loadAgg t80 16 8
      Misc.Bstr_c.bstr_xappend fuel root_1 out_v t81
    pure ()
    : M Unit)
  Mem.popFrame [text_p, term_w_4, term_h_5, str_7, line_8, line_w_10, line_w_11]
  pure result

/-- C function `mp_msg_va`, ../.mpv/common/msg.c:653.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_va [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (lev : I32) (format : Ptr) (va : Ptr) : M Unit := do
  let text_3 ← Mem.alloca 16 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    let mut format_v : Ptr := format
    let mut va_v : Ptr := va
    let t1 : Bool ← Common.Msg_h.mp_msg_test fuel log_v lev_v
    if (!t1) then
      return ()
    let t2 : Ptr ← Mem.load Ptr log_v
    let mut root_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add root_1 1 8
    let t4 : I32 ← Ext.pthread_mutex_lock.call t3
    let t5 : Ptr ← Ptr.add root_1 1 232
    let t6 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t5 t6
    let t7 : Ptr ← Ptr.add log_v 1 48
    let t8 : Ptr ← Ptr.add t7 16 (SInt.toInt lev_v)
    let t9 : Agg ← Mem.loadAgg t8 16 8
    let t10 : U64 ← Common.Msg_c.utf8_tail_start fuel t9
    let mut sanitized_2 : U64 := t10
    let t11 : Ptr ← Ptr.add log_v 1 48
    let t12 : Ptr ← Ptr.add t11 16 (SInt.toInt lev_v)
    let t13 : Ptr ← Ptr.add t12 1 8
    let t14 : U64 ← Mem.load U64 t13
    if (t14 != 0) then
      let t15 : Ptr ← Ptr.add root_1 1 224
      let t16 : Ptr ← Ptr.add log_v 1 48
      let t17 : Ptr ← Ptr.add t16 16 (SInt.toInt lev_v)
      let t18 : Agg ← Mem.loadAgg t17 16 8
      Misc.Bstr_c.bstr_xappend fuel root_1 t15 t18
    let t19 : Ptr ← Ptr.add log_v 1 48
    let t20 : Ptr ← Ptr.add t19 16 (SInt.toInt lev_v)
    let t21 : Ptr ← Ptr.add t20 1 8
    let t22 : U64 := (SInt.toU 64 (0 : I32))
    Mem.store t21 t22
    let t23 : Ptr ← Ptr.add root_1 1 224
    let t24 : I32 ← VaList.passing va_v (Misc.Bstr_c.bstr_xappend_vasprintf fuel root_1 t23 format_v va_v)
    if (decide (t24 < (0 : I32))) then
      let t25 : Ptr ← Ptr.add root_1 1 224
      let t26 : Agg ← Misc.Bstr_h.bstr0 fuel Statics.str_226
      Misc.Bstr_c.bstr_xappend fuel root_1 t25 t26
      let t27 : Ptr ← Ptr.add root_1 1 224
      let t28 : Agg ← Misc.Bstr_h.bstr0 fuel format_v
      Misc.Bstr_c.bstr_xappend fuel root_1 t27 t28
    let t29 : Ptr ← Ptr.add root_1 1 224
    let t30 : Ptr ← Mem.load Ptr t29
    let t31 : Ptr ← Ptr.add t30 1 (UInt.toInt sanitized_2)
    Mem.store text_3 t31
    let t32 : Ptr ← Ptr.add root_1 1 232
    let t33 : U64 ← Mem.load U64 t32
    let t34 : Ptr ← Ptr.add text_3 1 8
    Mem.store t34 (t33 - sanitized_2)
    Common.Msg_c.mp_msg_sanitize fuel text_3 ((1 : I32) != 0)
    if (lev_v == (4 : I32)) then
      let t35 : Ptr ← Ptr.add root_1 1 288
      Mem.store t35 log_v
      let t36 : Ptr ← Ptr.add root_1 1 280
      let t37 : U64 := (SInt.toU 64 (0 : I32))
      Mem.store t36 t37
      let t38 : Ptr ← Ptr.add root_1 1 232
      let t39 : U64 ← Mem.load U64 t38
      if (t39 != 0) then
        let t40 : Ptr ← Ptr.add root_1 1 272
        let t41 : Ptr ← Ptr.add root_1 1 224
        let t42 : Agg ← Mem.loadAgg t41 16 8
        Misc.Bstr_c.bstr_xappend fuel root_1 t40 t42
    if (lev_v == (8 : I32)) then
      let t43 : Ptr ← Ptr.add root_1 1 224
      let t44 : Agg ← Mem.loadAgg t43 16 8
      Common.Msg_c.dump_stats fuel log_v lev_v t44
    else
      let mut t46 : Bool := false
      if (lev_v == (4 : I32)) then
        let t45 : Bool ← Common.Msg_c.test_terminal_level fuel log_v lev_v
        t46 := (!t45)
      if t46 then
        pure ()
      else
        let t47 : Ptr ← Ptr.add root_1 1 224
        let t48 : Agg ← Mem.loadAgg t47 16 8
        let t49 : Ptr ← Ptr.add root_1 1 240
        Common.Msg_c.write_term_msg fuel log_v lev_v t48 t49
        let t50 : Ptr ← Common.Msg_c.term_msg_fp fuel root_1 lev_v
        let mut stream_4 : Ptr := t50
        let t51 : Ptr ← Ptr.add root_1 1 248
        let t52 : U64 ← Mem.load U64 t51
        if (t52 != 0) then
          let t53 : Ptr ← Ptr.add root_1 1 304
          let t54 : U64 := (SInt.toU 64 (0 : I32))
          Mem.store t53 t54
          let mut t57 : Bool := false
          if (lev_v != (4 : I32)) then
            let t55 : Ptr ← Ptr.add root_1 1 280
            let t56 : U64 ← Mem.load U64 t55
            t57 := (t56 != 0)
          let mut t60 : Bool := false
          if t57 then
            let t58 : Ptr ← Ptr.add root_1 1 288
            let t59 : Ptr ← Mem.load Ptr t58
            t60 := (t59 != Ptr.null)
          let mut t62 : Bool := false
          if t60 then
            let t61 : Bool ← Common.Msg_c.is_status_output fuel root_1 lev_v
            t62 := ((SInt.ofBool 32 t61) != 0)
          let mut t66 : Bool := false
          if t62 then
            let t63 : Ptr ← Ptr.add root_1 1 288
            let t64 : Ptr ← Mem.load Ptr t63
            let t65 : Bool ← Common.Msg_c.test_terminal_level fuel t64 (4 : I32)
            t66 := ((SInt.ofBool 32 t65) != 0)
          if t66 then
            let t67 : Ptr ← Ptr.add root_1 1 288
            let t68 : Ptr ← Mem.load Ptr t67
            let t69 : Ptr ← Ptr.add root_1 1 272
            let t70 : Agg ← Mem.loadAgg t69 16 8
            let t71 : Ptr ← Ptr.add root_1 1 296
            Common.Msg_c.write_term_msg fuel t68 (4 : I32) t70 t71
          Ext.terminal_lock_output.call
          let t72 : Ptr ← Ptr.add root_1 1 240
          let t73 : Ptr ← Mem.load Ptr t72
          let t74 : Ptr ← Ptr.add root_1 1 248
          let t75 : U64 ← Mem.load U64 t74
          let t76 : U64 ← Ext.fwrite.call t73 t75 (SInt.toU 64 (1 : I32)) stream_4
          let t77 : Ptr ← Ptr.add root_1 1 304
          let t78 : U64 ← Mem.load U64 t77
          if (t78 != 0) then
            let t79 : Ptr ← Ptr.add root_1 1 296
            let t80 : Ptr ← Mem.load Ptr t79
            let t81 : Ptr ← Ptr.add root_1 1 304
            let t82 : U64 ← Mem.load U64 t81
            let t83 : U64 ← Ext.fwrite.call t80 t82 (SInt.toU 64 (1 : I32)) stream_4
            pure ()
          let t84 : I32 ← Ext.fflush.call stream_4
          Ext.terminal_unlock_output.call
    let t85 : Ptr ← Ptr.add root_1 1 8
    let t86 : I32 ← Ext.pthread_mutex_unlock.call t85
    pure ()
    : M Unit)
  Mem.popFrame [text_3]
  pure result

/-- C function `mp_msg`, ../.mpv/common/msg.c:1222.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (log : Ptr) (lev : I32) (format : Ptr) («variadic args» : List VArg) : M Unit := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let va_1 ← Mem.alloca 24 8
  let result : Unit ← (do
    let mut log_v : Ptr := log
    let mut lev_v : I32 := lev
    let mut format_v : Ptr := format
    Mem.undefine va_1 24
    VaList.start va_1 «va args» «va call»
    VaList.passing va_1 (Common.Msg_c.mp_msg_va fuel log_v lev_v format_v va_1)
    VaList.end va_1 «va call»
    pure ()
    : M Unit)
  Mem.popFrame [va_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

/-- C function `mp_msg_update_msglevels`, ../.mpv/common/msg.c:880.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def mp_msg_update_msglevels [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_copy_str_list] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.fclose] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.isatty] [Ext.mp_fopen] [Ext.mp_get_user_path] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_create] [Ext.pthread_join] [Ext.pthread_mutex_destroy] [Ext.pthread_mutex_init] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(const_struct_m_option*,void*,const_void*)»] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (global : Ptr) (opts : Ptr) : M Unit := do
  let e_4 ← Mem.alloca 8 8
  let result : Unit ← (do
    let mut global_v : Ptr := global
    let mut opts_v : Ptr := opts
    let t1 : Ptr ← Mem.load Ptr global_v
    let t2 : Ptr ← Mem.load Ptr t1
    let mut root_1 : Ptr := t2
    let t3 : Ptr ← Ptr.add root_1 1 8
    let t4 : I32 ← Ext.pthread_mutex_lock.call t3
    let t5 : Ptr ← Ptr.add root_1 1 172
    let t6 : Ptr ← Ptr.add opts_v 1 16
    let t7 : I32 ← Mem.load I32 t6
    Mem.store t5 t7
    let t8 : Ptr ← Ptr.add root_1 1 176
    let t9 : Ptr ← Ptr.add opts_v 1 20
    let t10 : Bool ← Mem.load Bool t9
    Mem.store t8 t10
    let t11 : Ptr ← Ptr.add root_1 1 153
    let t12 : Ptr ← Ptr.add opts_v 1 33
    let t13 : Bool ← Mem.load Bool t12
    Mem.store t11 t13
    let t14 : Ptr ← Ptr.add root_1 1 152
    let t15 : Ptr ← Ptr.add opts_v 1 1
    let t16 : Bool ← Mem.load Bool t15
    Mem.store t14 t16
    let t17 : Ptr ← Ptr.add root_1 1 154
    let t18 : Ptr ← Ptr.add opts_v 1 34
    let t19 : Bool ← Mem.load Bool t18
    Mem.store t17 t19
    let t20 : Ptr ← Ptr.add root_1 1 176
    let t21 : Bool ← Mem.load Bool t20
    if t21 then
      let t22 : Ptr ← Ptr.add root_1 1 160
      let t23 : I32 := (0 : I32)
      Mem.store t22 t23
    let mut i_2 : I32 := (1 : I32)
    for _ in Fuel.mk fuel do
      let mut t26 : Bool := false
      if (decide (i_2 ≤ (2 : I32))) then
        let t24 : Ptr ← Ptr.add root_1 1 152
        let t25 : Bool ← Mem.load Bool t24
        t26 := ((SInt.ofBool 32 t25) != 0)
      if !t26 then break
      for _ in Once.mk do
        let t27 : Ptr ← Ptr.add root_1 1 167
        let t28 : Ptr ← Ptr.add t27 1 (SInt.toInt i_2)
        let t29 : I32 ← Ext.isatty.call i_2
        let t30 : Bool := (t29 != 0)
        Mem.store t28 t30
        let t31 : Ptr ← Ptr.add root_1 1 164
        let t32 : Ptr ← Ptr.add t31 1 (SInt.toInt i_2)
        let t33 : Ptr ← Ptr.add opts_v 1 32
        let t34 : Bool ← Mem.load Bool t33
        let mut t38 : Bool := false
        if ((SInt.ofBool 32 t34) != 0) then
          let t35 : Ptr ← Ptr.add root_1 1 167
          let t36 : Ptr ← Ptr.add t35 1 (SInt.toInt i_2)
          let t37 : Bool ← Mem.load Bool t36
          t38 := ((SInt.ofBool 32 t37) != 0)
        let t39 : Bool := ((SInt.ofBool 32 t38) != 0)
        Mem.store t32 t39
      let t40 : I32 ← SInt.add i_2 1
      i_2 := t40
    let t41 : Ptr ← Ptr.add Statics.g_m_option_type_msglevels 1 48
    let t42 : Ptr ← Mem.load Ptr t41
    let t43 : Ptr ← Ptr.add root_1 1 144
    (match t42 with
      | Ptr.fn "Common.Encode_lavc_c.encoder_destroy" => Ext.Common_Encode_lavc_c_encoder_destroy.call t43
      | Ptr.fn "Common.Msg_c.destroy_log" => Common.Msg_c.destroy_log fuel t43
      | Ptr.fn "Common.Msg_c.wakeup_log_file" => Common.Msg_c.wakeup_log_file fuel t43
      | Ptr.fn "Common.Stats_c.stats_ctx_destroy" => Ext.Common_Stats_c_stats_ctx_destroy.call t43
      | Ptr.fn "Common.Stats_c.stats_destroy" => Ext.Common_Stats_c_stats_destroy.call t43
      | Ptr.fn "Options.M_option_c.free_str_list" => Ext.Options_M_option_c_free_str_list.call t43
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«void(*)(void*)».call t42 t43)
    let t44 : Ptr ← Ptr.add Statics.g_m_option_type_msglevels 1 40
    let t45 : Ptr ← Mem.load Ptr t44
    let t46 : Ptr ← Ptr.add root_1 1 144
    let t47 : Ptr ← Ptr.add opts_v 1 24
    (match t45 with
      | Ptr.fn "Options.M_option_c.copy_str_list" => Ext.Options_M_option_c_copy_str_list.call Ptr.null t46 t47
      | Ptr.null => ub "call through a null pointer"
      | _ => Ext.«void(*)(const_struct_m_option*,void*,const_void*)».call t45 Ptr.null t46 t47)
    let t48 : Ptr ← Ptr.add root_1 1 312
    let t49 : U64 ← Mem.load U64 t48
    let t50 : U64 := (t49 + (SInt.toU 64 (1 : I32)))
    Mem.store t48 t50
    let t51 : Ptr ← Ptr.add root_1 1 8
    let t52 : I32 ← Ext.pthread_mutex_unlock.call t51
    let t53 : Ptr ← Ptr.add opts_v 1 40
    let t54 : Ptr ← Mem.load Ptr t53
    let t55 : Ptr ← Ptr.add root_1 1 320
    let t56 : Bool ← Common.Msg_c.check_new_path fuel global_v t54 t55
    if t56 then
      Common.Msg_c.terminate_log_file_thread fuel root_1
      let t57 : Ptr ← Ptr.add root_1 1 320
      let t58 : Ptr ← Mem.load Ptr t57
      if (t58 != Ptr.null) then
        let t59 : Ptr ← Ptr.add root_1 1 344
        let t60 : Ptr ← Ptr.add root_1 1 320
        let t61 : Ptr ← Mem.load Ptr t60
        let t62 : Ptr ← Ext.mp_fopen.call t61 Statics.str_238
        Mem.store t59 t62
        let t63 : Ptr ← Ptr.add root_1 1 344
        let t64 : Ptr ← Mem.load Ptr t63
        if (t64 != Ptr.null) then
          let t65 : Ptr ← Ptr.add root_1 1 8
          let t66 : I32 ← Ext.pthread_mutex_lock.call t65
          let t67 : Ptr ← Ptr.add root_1 1 208
          let t68 : Ptr ← Mem.load Ptr t67
          let mut earlybuf_3 : Ptr := t68
          if (earlybuf_3 != Ptr.null) then
            let t69 : Ptr ← Ptr.add root_1 1 208
            let t70 : Ptr := Ptr.null
            Mem.store t69 t70
          let t71 : Ptr ← Ptr.add root_1 1 8
          let t72 : I32 ← Ext.pthread_mutex_unlock.call t71
          if (earlybuf_3 != Ptr.null) then
            Mem.undefine e_4 8
            for _ in Fuel.mk fuel do
              let t73 : Ptr ← Common.Msg_c.mp_msg_log_buffer_read fuel earlybuf_3
              Mem.store e_4 t73
              if !(t73 != Ptr.null) then break
              let t74 : Ptr ← Ptr.add root_1 1 344
              let t75 : Ptr ← Mem.load Ptr t74
              let t76 : Ptr ← Mem.load Ptr e_4
              let t77 : Ptr ← Ptr.add t76 1 8
              let t78 : I32 ← Mem.load I32 t77
              let t79 : Ptr ← Ptr.add Statics.g_mp_log_levels 8 (SInt.toInt t78)
              let t80 : Ptr ← Mem.load Ptr t79
              let t81 : Ptr ← Ptr.add t80 1 (SInt.toInt (0 : I32))
              let t82 : I8 ← Mem.load I8 t81
              let t83 : Ptr ← Mem.load Ptr e_4
              let t84 : Ptr ← Mem.load Ptr t83
              let t85 : Ptr ← Mem.load Ptr e_4
              let t86 : Ptr ← Ptr.add t85 1 16
              let t87 : Ptr ← Mem.load Ptr t86
              let t88 : I32 ← Ext.fprintf.call t75 Statics.str_236 [(VArg.f64 (Float.ofBits 0x0000000000000000)), (VArg.sint "int" (SInt.toS 32 t82)), (VArg.ptr "char" t84), (VArg.ptr "char" t87)]
              let t89 : Ptr ← Mem.load Ptr e_4
              Talloc.ta_free t89
            Common.Msg_c.mp_msg_log_buffer_destroy fuel earlybuf_3
          let t90 : Ptr ← Ptr.add root_1 1 352
          let t91 : I32 ← SInt.add (8 : I32) (2 : I32)
          let t92 : Ptr ← Common.Msg_c.mp_msg_log_buffer_new fuel global_v (100 : I32) t91 (Ptr.fn "Common.Msg_c.wakeup_log_file") root_1
          Mem.store t90 t92
          let t93 : Ptr ← Ptr.add root_1 1 360
          let t94 : Bool := ((1 : I32) != 0)
          Mem.store t93 t94
          let t95 : Ptr ← Ptr.add root_1 1 336
          let t96 : I32 ← Ext.pthread_create.call t95 Ptr.null (Ptr.fn "Common.Msg_c.log_file_thread") root_1
          if (t96 != 0) then
            let t97 : Ptr ← Ptr.add root_1 1 360
            let t98 : Bool := ((0 : I32) != 0)
            Mem.store t97 t98
            Common.Msg_c.terminate_log_file_thread fuel root_1
        else
          let t99 : Ptr ← Mem.load Ptr global_v
          let t100 : Ptr ← Ptr.add root_1 1 320
          let t101 : Ptr ← Mem.load Ptr t100
          Common.Msg_c.mp_msg fuel t99 (1 : I32) Statics.str_239 [(VArg.ptr "char" t101)]
    let t102 : Ptr ← Ptr.add opts_v 1 8
    let t103 : Ptr ← Mem.load Ptr t102
    let t104 : Ptr ← Ptr.add root_1 1 328
    let t105 : Bool ← Common.Msg_c.check_new_path fuel global_v t103 t104
    if t105 then
      let mut open_error_5 : Bool := ((0 : I32) != 0)
      let t106 : Ptr ← Ptr.add root_1 1 8
      let t107 : I32 ← Ext.pthread_mutex_lock.call t106
      let t108 : Ptr ← Ptr.add root_1 1 216
      let t109 : Ptr ← Mem.load Ptr t108
      if (t109 != Ptr.null) then
        let t110 : Ptr ← Ptr.add root_1 1 216
        let t111 : Ptr ← Mem.load Ptr t110
        let t112 : I32 ← Ext.fclose.call t111
        pure ()
      let t113 : Ptr ← Ptr.add root_1 1 216
      let t114 : Ptr := Ptr.null
      Mem.store t113 t114
      let t115 : Ptr ← Ptr.add root_1 1 328
      let t116 : Ptr ← Mem.load Ptr t115
      if (t116 != Ptr.null) then
        let t117 : Ptr ← Ptr.add root_1 1 216
        let t118 : Ptr ← Ptr.add root_1 1 328
        let t119 : Ptr ← Mem.load Ptr t118
        let t120 : Ptr ← Ext.mp_fopen.call t119 Statics.str_238
        Mem.store t117 t120
        let t121 : Ptr ← Ptr.add root_1 1 216
        let t122 : Ptr ← Mem.load Ptr t121
        let t123 : Bool := ((SInt.ofBool 32 (!(t122 != Ptr.null))) != 0)
        open_error_5 := t123
      let t124 : Ptr ← Ptr.add root_1 1 8
      let t125 : I32 ← Ext.pthread_mutex_unlock.call t124
      if open_error_5 then
        let t126 : Ptr ← Mem.load Ptr global_v
        let t127 : Ptr ← Ptr.add root_1 1 328
        let t128 : Ptr ← Mem.load Ptr t127
        Common.Msg_c.mp_msg fuel t126 (1 : I32) Statics.str_240 [(VArg.ptr "char" t128)]
    pure ()
    : M Unit)
  Mem.popFrame [e_4]
  pure result

end Common.Common.Msg_c
