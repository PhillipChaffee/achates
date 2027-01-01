import Achates
import Common.Statics
import Common.Externals
import Common.Common.Common_c
import Common.Common.Msg_c.Part4
import Common.Misc.Node_c
import Common.Osdep.Threads_posix_h
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Stats_c

/-- C function `stats_destroy`, ../.mpv/common/stats.c:70.
-/
def stats_destroy [Ext.pthread_mutex_destroy] (fuel : Nat) (p : Ptr) : M Unit := do
  let mut p_v : Ptr := p
  let mut stats_1 : Ptr := p_v
  let t1 : Ptr ← Ptr.add stats_1 1 56
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t3 : Unit := default
  if (!(t2 != Ptr.null)) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_326 Statics.str_327 (SInt.toU 32 (75 : I32)) Statics.str_328
    t3 := ()
  let t4 : Ptr ← Ptr.add stats_1 1 16
  let t5 : I32 ← Ext.pthread_mutex_destroy.call t4
  pure ()

/-- C function `stats_global_init`, ../.mpv/common/stats.c:80.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_global_init [Ext.pthread_mutex_init] [Ext.pthread_mutexattr_destroy] [Ext.pthread_mutexattr_init] [Ext.pthread_mutexattr_settype] (fuel : Nat) (global : Ptr) : M Unit := do
  let mut global_v : Ptr := global
  let t1 : Ptr ← Ptr.add global_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t3 : Unit := default
  if (!(t2 != Ptr.null)) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_329 Statics.str_327 (SInt.toU 32 (82 : I32)) Statics.str_330
    t3 := ()
  let t4 : Ptr ← Talloc.ta_zalloc_size global_v (96 : U64)
  let t5 : Ptr ← Talloc.ta_dbg_set_loc t4 Statics.str_331
  let t6 : Ptr ← Ta.Ta_h.ta_oom_p fuel t5
  let mut stats_1 : Ptr := t6
  Talloc.ta_set_destructor stats_1 (Ptr.fn "Common.Stats_c.stats_destroy")
  let t7 : Ptr ← Ptr.add stats_1 1 16
  let t8 : I32 ← Osdep.Threads_posix_h.mp_mutex_init fuel t7
  let t9 : Ptr ← Ptr.add global_v 1 32
  Mem.store t9 stats_1
  Mem.store stats_1 global_v
  pure ()

/-- C function `add_stat`, ../.mpv/common/stats.c:91.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def add_stat [Ext.vsnprintf] (fuel : Nat) (list : Ptr) (e : Ptr) (suffix : Ptr) (num_val : F64) (text : Ptr) : M Unit := do
  let cl2 ← Mem.alloca 80 1
  let result : Unit ← (do
    let mut list_v : Ptr := list
    let mut e_v : Ptr := e
    let mut suffix_v : Ptr := suffix
    let mut num_val_v : F64 := num_val
    let mut text_v : Ptr := text
    let t1 : Ptr ← Misc.Node_c.node_array_add fuel list_v (8 : I32)
    let mut ne_1 : Ptr := t1
    let mut t9 : Ptr := default
    if (suffix_v != Ptr.null) then
      Mem.undefine cl2 80
      Mem.storeList cl2 [(SInt.toS 8 (0 : I32))]
      let t3 : Ptr ← Ptr.add cl2 1 1
      Mem.zero t3 79
      let t4 : Ptr ← Ptr.add e_v 1 32
      let t5 : Ptr ← Mem.load Ptr t4
      let t6 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl2 (SInt.toU 64 (80 : I32)) Statics.str_230 [(VArg.ptr "const char" t5), (VArg.ptr "const char" suffix_v)]
      t9 := t6
    else
      let t7 : Ptr ← Ptr.add e_v 1 32
      let t8 : Ptr ← Mem.load Ptr t7
      t9 := t8
    Misc.Node_c.node_map_add_string fuel ne_1 Statics.str_332 t9
    Misc.Node_c.node_map_add_double fuel ne_1 Statics.str_333 num_val_v
    if (text_v != Ptr.null) then
      Misc.Node_c.node_map_add_string fuel ne_1 Statics.str_334 text_v
    pure ()
    : M Unit)
  Mem.popFrame [cl2]
  pure result

/-- C function `cmp_entry`, ../.mpv/common/stats.c:103.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def cmp_entry (fuel : Nat) (p1 : Ptr) (p2 : Ptr) : M I32 := do
  let mut p1_v : Ptr := p1
  let mut p2_v : Ptr := p2
  let mut e1_1 : Ptr := p1_v
  let mut e2_2 : Ptr := p2_v
  let t1 : Ptr ← Mem.load Ptr e1_1
  let t2 : Ptr ← Ptr.add t1 1 32
  let t3 : Ptr ← Mem.load Ptr t2
  let t4 : Ptr ← Mem.load Ptr e2_2
  let t5 : Ptr ← Ptr.add t4 1 32
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : I32 ← Libc.strcmp t3 t6
  return t7

/-- C function `stats_global_query`, ../.mpv/common/stats.c:110.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_global_query [Ext.clock_gettime] [Ext.format_file_size] [Ext.mp_time_ns] [Ext.pthread_getcpuclockid] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.qsort] [Ext.vsnprintf] (fuel : Nat) (global : Ptr) (out : Ptr) : M Unit := do
  let cl59 ← Mem.alloca 80 1
  let cl64 ← Mem.alloca 80 1
  let cl136 ← Mem.alloca 80 1
  let cl140 ← Mem.alloca 80 1
  let cl149 ← Mem.alloca 80 1
  let cl153 ← Mem.alloca 80 1
  let cl174 ← Mem.alloca 80 1
  let cl178 ← Mem.alloca 80 1
  let result : Unit ← (do
    let mut global_v : Ptr := global
    let mut out_v : Ptr := out
    let t1 : Ptr ← Ptr.add global_v 1 32
    let t2 : Ptr ← Mem.load Ptr t1
    let mut stats_1 : Ptr := t2
    let mut t3 : Unit := default
    if (stats_1 != Ptr.null) then
      t3 := ()
    else
      Libc.«__assert_fail» Statics.str_35 Statics.str_327 (SInt.toU 32 (113 : I32)) Statics.str_335
      t3 := ()
    let t4 : Ptr ← Ptr.add stats_1 1 16
    let t5 : I32 ← Ext.pthread_mutex_lock.call t4
    let t6 : Ptr ← Ptr.add stats_1 1 8
    Mem.store t6 ((1 : I32) != 0)
    let t7 : Ptr ← Ptr.add stats_1 1 80
    let t8 : I32 ← Mem.load I32 t7
    if (!(t8 != 0)) then
      let t9 : Ptr ← Ptr.add stats_1 1 56
      let t10 : Ptr ← Mem.load Ptr t9
      let mut ctx_2 : Ptr := t10
      for _ in Fuel.mk fuel do
        if !(ctx_2 != Ptr.null) then break
        for _ in Once.mk do
          let mut n_3 : I32 := (0 : I32)
          for _ in Fuel.mk fuel do
            let t11 : Ptr ← Ptr.add ctx_2 1 40
            let t12 : I32 ← Mem.load I32 t11
            if !(decide (n_3 < t12)) then break
            for _ in Once.mk do
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  for _ in Fuel.mk fuel do
                    for _ in Once.mk do
                      let t13 : Ptr ← Ptr.add stats_1 1 80
                      let t14 : I32 ← Mem.load I32 t13
                      let mut nextidx__4 : U64 := (SInt.toU 64 t14)
                      let t15 : Ptr ← Ptr.add stats_1 1 72
                      let t16 : Ptr ← Mem.load Ptr t15
                      let t17 : U64 ← Talloc.ta_get_size t16
                      let t18 : U64 ← UInt.div t17 (8 : U64)
                      if (decide (nextidx__4 ≥ t18)) then
                        for _ in Fuel.mk fuel do
                          for _ in Once.mk do
                            let t19 : Ptr ← Ptr.add stats_1 1 72
                            let t20 : Ptr ← Ptr.add stats_1 1 72
                            let t21 : Ptr ← Mem.load Ptr t20
                            let t22 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__4
                            let t23 : U64 ← Talloc.ta_calc_array_size (8 : U64) t22
                            let t24 : Ptr ← Talloc.ta_xrealloc_size stats_1 t21 t23
                            let t25 : Ptr ← Talloc.ta_dbg_set_loc t24 Statics.str_336
                            Mem.store t19 t25
                          if !((0 : I32) != 0) then break
                    if !((0 : I32) != 0) then break
                  let t26 : Ptr ← Ptr.add stats_1 1 72
                  let t27 : Ptr ← Mem.load Ptr t26
                  let t28 : Ptr ← Ptr.add stats_1 1 80
                  let t29 : I32 ← Mem.load I32 t28
                  let t30 : Ptr ← Ptr.add t27 8 (SInt.toInt t29)
                  let t31 : Ptr ← Ptr.add ctx_2 1 32
                  let t32 : Ptr ← Mem.load Ptr t31
                  let t33 : Ptr ← Ptr.add t32 8 (SInt.toInt n_3)
                  let t34 : Ptr ← Mem.load Ptr t33
                  Mem.store t30 t34
                  let t35 : Ptr ← Ptr.add stats_1 1 80
                  let t36 : I32 ← Mem.load I32 t35
                  let t37 : I32 ← SInt.add t36 1
                  Mem.store t35 t37
                if !((0 : I32) != 0) then break
            let t38 : I32 := n_3
            let t39 : I32 ← SInt.add t38 1
            n_3 := t39
        let t40 : Ptr ← Ptr.add ctx_2 1 24
        let t41 : Ptr ← Mem.load Ptr t40
        ctx_2 := t41
      let t42 : Ptr ← Ptr.add stats_1 1 80
      let t43 : I32 ← Mem.load I32 t42
      if (t43 != 0) then
        let t44 : Ptr ← Ptr.add stats_1 1 72
        let t45 : Ptr ← Mem.load Ptr t44
        let t46 : Ptr ← Ptr.add stats_1 1 80
        let t47 : I32 ← Mem.load I32 t46
        Ext.qsort.call t45 (SInt.toU 64 t47) (8 : U64) (Ptr.fn "Common.Stats_c.cmp_entry")
    Misc.Node_c.node_init fuel out_v (7 : I32) Ptr.null
    let t48 : I64 ← Ext.mp_time_ns.call
    let mut now_5 : I64 := t48
    let t49 : F64 ← F64.ofS (0 : I32)
    let mut t_ms_6 : F64 := t49
    let t50 : Ptr ← Ptr.add stats_1 1 88
    let t51 : I64 ← Mem.load I64 t50
    if (t51 != 0) then
      let t52 : Ptr ← Ptr.add stats_1 1 88
      let t53 : I64 ← Mem.load I64 t52
      let t54 : I64 ← SInt.sub now_5 t53
      let t55 : F64 ← F64.ofS t54
      let t56 : F64 ← F64.ofS (1000000 : I32)
      let t57 : F64 := (t55 / t56)
      t_ms_6 := t57
      let t58 : Ptr ← Misc.Node_c.node_array_add fuel out_v (8 : I32)
      let mut ne_7 : Ptr := t58
      Misc.Node_c.node_map_add_string fuel ne_7 Statics.str_332 Statics.str_337
      Misc.Node_c.node_map_add_double fuel ne_7 Statics.str_333 t_ms_6
      let mut t67 : Ptr := default
      if (decide ((0 : I32) > (0 : I32))) then
        Mem.undefine cl59 80
        Mem.storeList cl59 [(SInt.toS 8 (0 : I32))]
        let t60 : Ptr ← Ptr.add cl59 1 1
        Mem.zero t60 79
        let t61 : F64 ← F64.ofS (0 : I32)
        let t62 : F64 ← F64.ofS (100 : I32)
        let t63 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl59 (SInt.toU 64 (80 : I32)) Statics.str_338 [(VArg.f64 t_ms_6), (VArg.f64 ((t_ms_6 / t61) * t62))]
        t67 := t63
      else
        Mem.undefine cl64 80
        Mem.storeList cl64 [(SInt.toS 8 (0 : I32))]
        let t65 : Ptr ← Ptr.add cl64 1 1
        Mem.zero t65 79
        let t66 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl64 (SInt.toU 64 (80 : I32)) Statics.str_339 [(VArg.f64 t_ms_6)]
        t67 := t66
      Misc.Node_c.node_map_add_string fuel ne_7 Statics.str_334 t67
      let t68 : F64 ← F64.ofS (2000 : I32)
      if (decide (t_ms_6 > t68)) then
        let mut n_8 : I32 := (0 : I32)
        for _ in Fuel.mk fuel do
          let t69 : Ptr ← Ptr.add stats_1 1 80
          let t70 : I32 ← Mem.load I32 t69
          if !(decide (n_8 < t70)) then break
          for _ in Once.mk do
            let t71 : Ptr ← Ptr.add stats_1 1 72
            let t72 : Ptr ← Mem.load Ptr t71
            let t73 : Ptr ← Ptr.add t72 8 (SInt.toInt n_8)
            let t74 : Ptr ← Mem.load Ptr t73
            let mut e_9 : Ptr := t74
            let t75 : Ptr ← Ptr.add e_9 1 80
            let t76 : Ptr ← Ptr.add e_9 1 72
            let t77 : I64 := (SInt.toS 64 (0 : I32))
            Mem.store t76 t77
            Mem.store t75 t77
            let t78 : Ptr ← Ptr.add e_9 1 56
            let t79 : Ptr ← Ptr.add e_9 1 64
            let t80 : I64 := (SInt.toS 64 (0 : I32))
            Mem.store t79 t80
            Mem.store t78 t80
            let t81 : Ptr ← Ptr.add e_9 1 40
            let t82 : U32 ← Mem.load U32 t81
            if (t82 != (SInt.toU 32 (5 : I32))) then
              let t83 : Ptr ← Ptr.add e_9 1 40
              let t84 : U32 := (SInt.toU 32 (0 : I32))
              Mem.store t83 t84
          let t85 : I32 := n_8
          let t86 : I32 ← SInt.add t85 1
          n_8 := t86
    let t87 : Ptr ← Ptr.add stats_1 1 88
    Mem.store t87 now_5
    let mut n_10 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t88 : Ptr ← Ptr.add stats_1 1 80
      let t89 : I32 ← Mem.load I32 t88
      if !(decide (n_10 < t89)) then break
      for _ in Once.mk do
        let t90 : Ptr ← Ptr.add stats_1 1 72
        let t91 : Ptr ← Mem.load Ptr t90
        let t92 : Ptr ← Ptr.add t91 8 (SInt.toInt n_10)
        let t93 : Ptr ← Mem.load Ptr t92
        let mut e_11 : Ptr := t93
        let t94 : Ptr ← Ptr.add e_11 1 40
        let t95 : U32 ← Mem.load U32 t94
        let t96 := t95
        let t97 : Nat := if t96 == (SInt.toU 32 (1 : I32)) then 0 else if t96 == (SInt.toU 32 (2 : I32)) then 1 else if t96 == (SInt.toU 32 (3 : I32)) then 2 else if t96 == (SInt.toU 32 (4 : I32)) then 3 else if t96 == (SInt.toU 32 (5 : I32)) then 4 else 5
        for _ in Once.mk do
          if t97 ≤ 0 then
            let t98 : Ptr ← Ptr.add e_11 1 48
            let t99 : F64 ← Mem.load F64 t98
            Common.Stats_c.add_stat fuel out_v e_11 Ptr.null t99 Ptr.null
            break
          if t97 ≤ 1 then
            let t100 : Ptr ← Ptr.add e_11 1 48
            let t101 : F64 ← Mem.load F64 t100
            let t102 : I64 ← F64.toS 64 t101
            let t103 : Ptr ← Ext.format_file_size.call t102
            let mut s_12 : Ptr := t103
            let t104 : Ptr ← Ptr.add e_11 1 48
            let t105 : F64 ← Mem.load F64 t104
            Common.Stats_c.add_stat fuel out_v e_11 Ptr.null t105 s_12
            Talloc.ta_free s_12
            break
          if t97 ≤ 2 then
            let t106 : Ptr ← Ptr.add e_11 1 48
            let t107 : F64 ← Mem.load F64 t106
            Common.Stats_c.add_stat fuel out_v e_11 Ptr.null t107 Ptr.null
            let t108 : Ptr ← Ptr.add e_11 1 48
            let t109 : F64 ← F64.ofS (0 : I32)
            Mem.store t108 t109
            break
          if t97 ≤ 3 then
            let t110 : Ptr ← Ptr.add e_11 1 72
            let t111 : I64 ← Mem.load I64 t110
            if (t111 != 0) then
              let t112 : Ptr ← Ptr.add e_11 1 56
              let t113 : I64 ← Mem.load I64 t112
              let t114 : Ptr ← Ptr.add e_11 1 72
              let t115 : I64 ← Mem.load I64 t114
              let t116 : I64 ← SInt.sub now_5 t115
              let t117 : I64 ← SInt.add t113 t116
              Mem.store t112 t117
              let t118 : Ptr ← Ptr.add e_11 1 72
              Mem.store t118 now_5
              let t119 : Ptr ← Ptr.add e_11 1 88
              let t120 : U64 ← Mem.load U64 t119
              let t121 : I64 ← Osdep.Threads_posix_h.mp_thread_cpu_time_ns fuel t120
              let mut t_13 : I64 := t121
              let t122 : Ptr ← Ptr.add e_11 1 64
              let t123 : I64 ← Mem.load I64 t122
              let t124 : Ptr ← Ptr.add e_11 1 80
              let t125 : I64 ← Mem.load I64 t124
              let t126 : I64 ← SInt.sub t_13 t125
              let t127 : I64 ← SInt.add t123 t126
              Mem.store t122 t127
              let t128 : Ptr ← Ptr.add e_11 1 80
              Mem.store t128 t_13
            let t129 : Ptr ← Ptr.add e_11 1 64
            let t130 : I64 ← Mem.load I64 t129
            let t131 : F64 ← F64.ofS t130
            let t132 : F64 ← F64.ofS (1000000 : I32)
            let mut t_cpu_14 : F64 := (t131 / t132)
            let t133 : Ptr ← Ptr.add e_11 1 80
            let t134 : I64 ← Mem.load I64 t133
            if (decide (t134 ≥ (SInt.toS 64 (0 : I32)))) then
              let t135 : F64 ← F64.ofS (0 : I32)
              let mut t143 : Ptr := default
              if (decide (t_ms_6 > t135)) then
                Mem.undefine cl136 80
                Mem.storeList cl136 [(SInt.toS 8 (0 : I32))]
                let t137 : Ptr ← Ptr.add cl136 1 1
                Mem.zero t137 79
                let t138 : F64 ← F64.ofS (100 : I32)
                let t139 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl136 (SInt.toU 64 (80 : I32)) Statics.str_338 [(VArg.f64 t_cpu_14), (VArg.f64 ((t_cpu_14 / t_ms_6) * t138))]
                t143 := t139
              else
                Mem.undefine cl140 80
                Mem.storeList cl140 [(SInt.toS 8 (0 : I32))]
                let t141 : Ptr ← Ptr.add cl140 1 1
                Mem.zero t141 79
                let t142 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl140 (SInt.toU 64 (80 : I32)) Statics.str_339 [(VArg.f64 t_cpu_14)]
                t143 := t142
              Common.Stats_c.add_stat fuel out_v e_11 Statics.str_340 t_cpu_14 t143
            let t144 : Ptr ← Ptr.add e_11 1 56
            let t145 : I64 ← Mem.load I64 t144
            let t146 : F64 ← F64.ofS t145
            let t147 : F64 ← F64.ofS (1000000 : I32)
            let mut t_rt_15 : F64 := (t146 / t147)
            let t148 : F64 ← F64.ofS (0 : I32)
            let mut t156 : Ptr := default
            if (decide (t_ms_6 > t148)) then
              Mem.undefine cl149 80
              Mem.storeList cl149 [(SInt.toS 8 (0 : I32))]
              let t150 : Ptr ← Ptr.add cl149 1 1
              Mem.zero t150 79
              let t151 : F64 ← F64.ofS (100 : I32)
              let t152 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl149 (SInt.toU 64 (80 : I32)) Statics.str_338 [(VArg.f64 t_rt_15), (VArg.f64 ((t_rt_15 / t_ms_6) * t151))]
              t156 := t152
            else
              Mem.undefine cl153 80
              Mem.storeList cl153 [(SInt.toS 8 (0 : I32))]
              let t154 : Ptr ← Ptr.add cl153 1 1
              Mem.zero t154 79
              let t155 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl153 (SInt.toU 64 (80 : I32)) Statics.str_339 [(VArg.f64 t_rt_15)]
              t156 := t155
            Common.Stats_c.add_stat fuel out_v e_11 Statics.str_341 t_rt_15 t156
            let t157 : Ptr ← Ptr.add e_11 1 56
            let t158 : Ptr ← Ptr.add e_11 1 64
            let t159 : I64 := (SInt.toS 64 (0 : I32))
            Mem.store t158 t159
            Mem.store t157 t159
            break
          if t97 ≤ 4 then
            let t160 : Ptr ← Ptr.add e_11 1 88
            let t161 : U64 ← Mem.load U64 t160
            let t162 : I64 ← Osdep.Threads_posix_h.mp_thread_cpu_time_ns fuel t161
            let mut t_16 : I64 := t162
            let t163 : Ptr ← Ptr.add e_11 1 80
            let t164 : I64 ← Mem.load I64 t163
            if (!(t164 != 0)) then
              let t165 : Ptr ← Ptr.add e_11 1 80
              Mem.store t165 t_16
            let t166 : Ptr ← Ptr.add e_11 1 80
            let t167 : I64 ← Mem.load I64 t166
            let t168 : I64 ← SInt.sub t_16 t167
            let t169 : F64 ← F64.ofS t168
            let t170 : F64 ← F64.ofS (1000000 : I32)
            let mut t_msec_17 : F64 := (t169 / t170)
            let t171 : Ptr ← Ptr.add e_11 1 80
            let t172 : I64 ← Mem.load I64 t171
            if (decide (t172 ≥ (SInt.toS 64 (0 : I32)))) then
              let t173 : F64 ← F64.ofS (0 : I32)
              let mut t181 : Ptr := default
              if (decide (t_ms_6 > t173)) then
                Mem.undefine cl174 80
                Mem.storeList cl174 [(SInt.toS 8 (0 : I32))]
                let t175 : Ptr ← Ptr.add cl174 1 1
                Mem.zero t175 79
                let t176 : F64 ← F64.ofS (100 : I32)
                let t177 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl174 (SInt.toU 64 (80 : I32)) Statics.str_338 [(VArg.f64 t_msec_17), (VArg.f64 ((t_msec_17 / t_ms_6) * t176))]
                t181 := t177
              else
                Mem.undefine cl178 80
                Mem.storeList cl178 [(SInt.toS 8 (0 : I32))]
                let t179 : Ptr ← Ptr.add cl178 1 1
                Mem.zero t179 79
                let t180 : Ptr ← Common.Common_c.mp_tprintf_buf fuel cl178 (SInt.toU 64 (80 : I32)) Statics.str_339 [(VArg.f64 t_msec_17)]
                t181 := t180
              Common.Stats_c.add_stat fuel out_v e_11 Ptr.null t_msec_17 t181
            let t182 : Ptr ← Ptr.add e_11 1 80
            Mem.store t182 t_16
            break
          if t97 ≤ 5 then
            pure ()
      let t183 : I32 := n_10
      let t184 : I32 ← SInt.add t183 1
      n_10 := t184
    let t185 : Ptr ← Ptr.add stats_1 1 16
    let t186 : I32 ← Ext.pthread_mutex_unlock.call t185
    pure ()
    : M Unit)
  Mem.popFrame [cl59, cl64, cl136, cl140, cl149, cl153, cl174, cl178]
  pure result

/-- C function `stats_ctx_destroy`, ../.mpv/common/stats.c:212.
-/
def stats_ctx_destroy [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (p : Ptr) : M Unit := do
  let mut p_v : Ptr := p
  let mut ctx_1 : Ptr := p_v
  let t1 : Ptr ← Mem.load Ptr ctx_1
  let t2 : Ptr ← Ptr.add t1 1 16
  let t3 : I32 ← Ext.pthread_mutex_lock.call t2
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t4 : Ptr ← Ptr.add ctx_1 1 16
      let t5 : Ptr ← Mem.load Ptr t4
      if (t5 != Ptr.null) then
        let t6 : Ptr ← Ptr.add ctx_1 1 16
        let t7 : Ptr ← Mem.load Ptr t6
        let t8 : Ptr ← Ptr.add t7 1 24
        let t9 : Ptr ← Ptr.add ctx_1 1 24
        let t10 : Ptr ← Mem.load Ptr t9
        Mem.store t8 t10
      else
        let t11 : Ptr ← Mem.load Ptr ctx_1
        let t12 : Ptr ← Ptr.add t11 1 56
        let t13 : Ptr ← Ptr.add ctx_1 1 24
        let t14 : Ptr ← Mem.load Ptr t13
        Mem.store t12 t14
      let t15 : Ptr ← Ptr.add ctx_1 1 24
      let t16 : Ptr ← Mem.load Ptr t15
      if (t16 != Ptr.null) then
        let t17 : Ptr ← Ptr.add ctx_1 1 24
        let t18 : Ptr ← Mem.load Ptr t17
        let t19 : Ptr ← Ptr.add t18 1 16
        let t20 : Ptr ← Ptr.add ctx_1 1 16
        let t21 : Ptr ← Mem.load Ptr t20
        Mem.store t19 t21
      else
        let t22 : Ptr ← Mem.load Ptr ctx_1
        let t23 : Ptr ← Ptr.add t22 1 56
        let t24 : Ptr ← Ptr.add t23 1 8
        let t25 : Ptr ← Ptr.add ctx_1 1 16
        let t26 : Ptr ← Mem.load Ptr t25
        Mem.store t24 t26
    if !((0 : I32) != 0) then break
  let t27 : Ptr ← Mem.load Ptr ctx_1
  let t28 : Ptr ← Ptr.add t27 1 80
  let t29 : I32 := (0 : I32)
  Mem.store t28 t29
  let t30 : Ptr ← Mem.load Ptr ctx_1
  let t31 : Ptr ← Ptr.add t30 1 16
  let t32 : I32 ← Ext.pthread_mutex_unlock.call t31
  pure ()

/-- C function `stats_ctx_create`, ../.mpv/common/stats.c:222.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_ctx_create [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] (fuel : Nat) (ta_parent : Ptr) (global : Ptr) (v_prefix : Ptr) : M Ptr := do
  let mut ta_parent_v : Ptr := ta_parent
  let mut global_v : Ptr := global
  let mut v_prefix_v : Ptr := v_prefix
  let t1 : Ptr ← Ptr.add global_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  let mut base_1 : Ptr := t2
  let mut t3 : Unit := default
  if (base_1 != Ptr.null) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_342 Statics.str_327 (SInt.toU 32 (226 : I32)) Statics.str_343
    t3 := ()
  let t4 : Ptr ← Talloc.ta_zalloc_size ta_parent_v (48 : U64)
  let t5 : Ptr ← Talloc.ta_dbg_set_loc t4 Statics.str_344
  let t6 : Ptr ← Ta.Ta_h.ta_oom_p fuel t5
  let mut ctx_2 : Ptr := t6
  Mem.store ctx_2 base_1
  let t7 : Ptr ← Ptr.add ctx_2 1 8
  let t8 : Ptr ← Talloc.ta_xstrdup ctx_2 v_prefix_v
  Mem.store t7 t8
  Talloc.ta_set_destructor ctx_2 (Ptr.fn "Common.Stats_c.stats_ctx_destroy")
  let t9 : Ptr ← Ptr.add base_1 1 16
  let t10 : I32 ← Ext.pthread_mutex_lock.call t9
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t11 : Ptr ← Ptr.add ctx_2 1 16
      let t12 : Ptr ← Ptr.add base_1 1 56
      let t13 : Ptr ← Ptr.add t12 1 8
      let t14 : Ptr ← Mem.load Ptr t13
      Mem.store t11 t14
      let t15 : Ptr ← Ptr.add ctx_2 1 24
      let t16 : Ptr := Ptr.null
      Mem.store t15 t16
      let t17 : Ptr ← Ptr.add ctx_2 1 16
      let t18 : Ptr ← Mem.load Ptr t17
      if (t18 != Ptr.null) then
        let t19 : Ptr ← Ptr.add ctx_2 1 16
        let t20 : Ptr ← Mem.load Ptr t19
        let t21 : Ptr ← Ptr.add t20 1 24
        Mem.store t21 ctx_2
      else
        let t22 : Ptr ← Ptr.add base_1 1 56
        Mem.store t22 ctx_2
      let t23 : Ptr ← Ptr.add ctx_2 1 24
      let t24 : Ptr ← Mem.load Ptr t23
      if (t24 != Ptr.null) then
        let t25 : Ptr ← Ptr.add ctx_2 1 24
        let t26 : Ptr ← Mem.load Ptr t25
        let t27 : Ptr ← Ptr.add t26 1 16
        Mem.store t27 ctx_2
      else
        let t28 : Ptr ← Ptr.add base_1 1 56
        let t29 : Ptr ← Ptr.add t28 1 8
        Mem.store t29 ctx_2
    if !((0 : I32) != 0) then break
  let t30 : Ptr ← Ptr.add base_1 1 80
  let t31 : I32 := (0 : I32)
  Mem.store t30 t31
  let t32 : Ptr ← Ptr.add base_1 1 16
  let t33 : I32 ← Ext.pthread_mutex_unlock.call t32
  return ctx_2

/-- C function `find_entry`, ../.mpv/common/stats.c:241.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def find_entry [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Ptr := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add ctx_v 1 40
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Ptr.add ctx_v 1 32
      let t4 : Ptr ← Mem.load Ptr t3
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : I32 ← Libc.strcmp t6 name_v
      if (t7 == (0 : I32)) then
        let t8 : Ptr ← Ptr.add ctx_v 1 32
        let t9 : Ptr ← Mem.load Ptr t8
        let t10 : Ptr ← Ptr.add t9 8 (SInt.toInt n_1)
        let t11 : Ptr ← Mem.load Ptr t10
        return t11
    let t12 : I32 := n_1
    let t13 : I32 ← SInt.add t12 1
    n_1 := t13
  let t14 : Ptr ← Talloc.ta_zalloc_size ctx_v (96 : U64)
  let t15 : Ptr ← Talloc.ta_dbg_set_loc t14 Statics.str_345
  let t16 : Ptr ← Ta.Ta_h.ta_oom_p fuel t15
  let mut e_2 : Ptr := t16
  let t17 : I32 ← Ext.snprintf.call e_2 (32 : U64) Statics.str_94 [(VArg.ptr "const char" name_v)]
  let t18 : I32 ← Libc.strcmp e_2 name_v
  let mut t19 : Unit := default
  if (t18 == (0 : I32)) then
    t19 := ()
  else
    Libc.«__assert_fail» Statics.str_346 Statics.str_327 (SInt.toU 32 (250 : I32)) Statics.str_347
    t19 := ()
  let t20 : Ptr ← Ptr.add e_2 1 32
  let t21 : Ptr ← Ptr.add ctx_v 1 8
  let t22 : Ptr ← Mem.load Ptr t21
  let t23 : Ptr ← Ext.ta_asprintf.call e_2 Statics.str_230 [(VArg.ptr "const char" t22), (VArg.ptr "char" e_2)]
  let t24 : Ptr ← Ta.Ta_h.ta_oom_s fuel t23
  Mem.store t20 t24
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t25 : Ptr ← Ptr.add ctx_v 1 40
          let t26 : I32 ← Mem.load I32 t25
          let mut nextidx__3 : U64 := (SInt.toU 64 t26)
          let t27 : Ptr ← Ptr.add ctx_v 1 32
          let t28 : Ptr ← Mem.load Ptr t27
          let t29 : U64 ← Talloc.ta_get_size t28
          let t30 : U64 ← UInt.div t29 (8 : U64)
          if (decide (nextidx__3 ≥ t30)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t31 : Ptr ← Ptr.add ctx_v 1 32
                let t32 : Ptr ← Ptr.add ctx_v 1 32
                let t33 : Ptr ← Mem.load Ptr t32
                let t34 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__3
                let t35 : U64 ← Talloc.ta_calc_array_size (8 : U64) t34
                let t36 : Ptr ← Talloc.ta_xrealloc_size ctx_v t33 t35
                let t37 : Ptr ← Talloc.ta_dbg_set_loc t36 Statics.str_348
                Mem.store t31 t37
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t38 : Ptr ← Ptr.add ctx_v 1 32
      let t39 : Ptr ← Mem.load Ptr t38
      let t40 : Ptr ← Ptr.add ctx_v 1 40
      let t41 : I32 ← Mem.load I32 t40
      let t42 : Ptr ← Ptr.add t39 8 (SInt.toInt t41)
      Mem.store t42 e_2
      let t43 : Ptr ← Ptr.add ctx_v 1 40
      let t44 : I32 ← Mem.load I32 t43
      let t45 : I32 ← SInt.add t44 1
      Mem.store t43 t45
    if !((0 : I32) != 0) then break
  let t46 : Ptr ← Mem.load Ptr ctx_v
  let t47 : Ptr ← Ptr.add t46 1 80
  let t48 : I32 := (0 : I32)
  Mem.store t47 t48
  return e_2

/-- C function `static_value`, ../.mpv/common/stats.c:260.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def static_value [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) (val : F64) (type : U32) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let mut val_v : F64 := val
  let mut type_v : U32 := type
  let t1 : Ptr ← Mem.load Ptr ctx_v
  let t2 : Ptr ← Ptr.add t1 1 8
  let t3 : Bool ← Mem.load Bool t2
  if (!t3) then
    return ()
  let t4 : Ptr ← Mem.load Ptr ctx_v
  let t5 : Ptr ← Ptr.add t4 1 16
  let t6 : I32 ← Ext.pthread_mutex_lock.call t5
  let t7 : Ptr ← Common.Stats_c.find_entry fuel ctx_v name_v
  let mut e_1 : Ptr := t7
  let t8 : Ptr ← Ptr.add e_1 1 48
  Mem.store t8 val_v
  let t9 : Ptr ← Ptr.add e_1 1 40
  Mem.store t9 type_v
  let t10 : Ptr ← Mem.load Ptr ctx_v
  let t11 : Ptr ← Ptr.add t10 1 16
  let t12 : I32 ← Ext.pthread_mutex_unlock.call t11
  pure ()

/-- C function `stats_value`, ../.mpv/common/stats.c:272.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_value [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) (val : F64) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let mut val_v : F64 := val
  Common.Stats_c.static_value fuel ctx_v name_v val_v (SInt.toU 32 (1 : I32))
  pure ()

/-- C function `stats_size_value`, ../.mpv/common/stats.c:277.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_size_value [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) (val : F64) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let mut val_v : F64 := val
  Common.Stats_c.static_value fuel ctx_v name_v val_v (SInt.toU 32 (2 : I32))
  pure ()

/-- C function `stats_time_start`, ../.mpv/common/stats.c:282.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_time_start [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.clock_gettime] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_getcpuclockid] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_self] [Ext.snprintf] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let t1 : Ptr ← Mem.load Ptr ctx_v
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Mem.load Ptr t2
  Common.Msg_c.mp_msg fuel t3 (8 : I32) Statics.str_349 [(VArg.ptr "const char" name_v)]
  let t4 : Ptr ← Mem.load Ptr ctx_v
  let t5 : Ptr ← Ptr.add t4 1 8
  let t6 : Bool ← Mem.load Bool t5
  if (!t6) then
    return ()
  let t7 : Ptr ← Mem.load Ptr ctx_v
  let t8 : Ptr ← Ptr.add t7 1 16
  let t9 : I32 ← Ext.pthread_mutex_lock.call t8
  let t10 : Ptr ← Common.Stats_c.find_entry fuel ctx_v name_v
  let mut e_1 : Ptr := t10
  let t11 : Ptr ← Ptr.add e_1 1 40
  let t12 : U32 := (SInt.toU 32 (4 : I32))
  Mem.store t11 t12
  let t13 : Ptr ← Ptr.add e_1 1 88
  let t14 : U64 ← Ext.pthread_self.call
  Mem.store t13 t14
  let t15 : Ptr ← Ptr.add e_1 1 80
  let t16 : Ptr ← Ptr.add e_1 1 88
  let t17 : U64 ← Mem.load U64 t16
  let t18 : I64 ← Osdep.Threads_posix_h.mp_thread_cpu_time_ns fuel t17
  Mem.store t15 t18
  let t19 : Ptr ← Ptr.add e_1 1 72
  let t20 : I64 ← Ext.mp_time_ns.call
  Mem.store t19 t20
  let t21 : Ptr ← Mem.load Ptr ctx_v
  let t22 : Ptr ← Ptr.add t21 1 16
  let t23 : I32 ← Ext.pthread_mutex_unlock.call t22
  pure ()

/-- C function `stats_time_end`, ../.mpv/common/stats.c:296.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_time_end [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.clock_gettime] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_getcpuclockid] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let t1 : Ptr ← Mem.load Ptr ctx_v
  let t2 : Ptr ← Mem.load Ptr t1
  let t3 : Ptr ← Mem.load Ptr t2
  Common.Msg_c.mp_msg fuel t3 (8 : I32) Statics.str_350 [(VArg.ptr "const char" name_v)]
  let t4 : Ptr ← Mem.load Ptr ctx_v
  let t5 : Ptr ← Ptr.add t4 1 8
  let t6 : Bool ← Mem.load Bool t5
  if (!t6) then
    return ()
  let t7 : Ptr ← Mem.load Ptr ctx_v
  let t8 : Ptr ← Ptr.add t7 1 16
  let t9 : I32 ← Ext.pthread_mutex_lock.call t8
  let t10 : Ptr ← Common.Stats_c.find_entry fuel ctx_v name_v
  let mut e_1 : Ptr := t10
  let t11 : Ptr ← Ptr.add e_1 1 40
  let t12 : U32 ← Mem.load U32 t11
  let mut t15 : Bool := false
  if (t12 == (SInt.toU 32 (4 : I32))) then
    let t13 : Ptr ← Ptr.add e_1 1 72
    let t14 : I64 ← Mem.load I64 t13
    t15 := (t14 != 0)
  if t15 then
    let t16 : Ptr ← Ptr.add e_1 1 64
    let t17 : I64 ← Mem.load I64 t16
    let t18 : Ptr ← Ptr.add e_1 1 80
    let t19 : I64 ← Mem.load I64 t18
    let t20 : Ptr ← Ptr.add e_1 1 88
    let t21 : U64 ← Mem.load U64 t20
    let t22 : I64 ← Osdep.Threads_posix_h.mp_thread_cpu_time_ns fuel t21
    let t23 : Ptr ← Ptr.add e_1 1 80
    let t24 : I64 ← Mem.load I64 t23
    let t25 : I64 ← SInt.sub t22 t24
    let t26 : Ptr ← Ptr.add e_1 1 80
    let t27 : I64 ← Mem.load I64 t26
    if t27 != t19 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t28 : Ptr ← Ptr.add e_1 1 64
    if t28 != t16 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t29 : I64 ← Mem.load I64 t16
    if t29 != t17 then unsupported "operands C does not sequence: a call changed what another operand reads"
    let t30 : I64 ← SInt.add t17 t25
    Mem.store t16 t30
    let t31 : Ptr ← Ptr.add e_1 1 56
    let t32 : I64 ← Mem.load I64 t31
    let t33 : I64 ← Ext.mp_time_ns.call
    let t34 : Ptr ← Ptr.add e_1 1 72
    let t35 : I64 ← Mem.load I64 t34
    let t36 : I64 ← SInt.sub t33 t35
    let t37 : I64 ← SInt.add t32 t36
    Mem.store t31 t37
    let t38 : Ptr ← Ptr.add e_1 1 72
    let t39 : I64 := (SInt.toS 64 (0 : I32))
    Mem.store t38 t39
  let t40 : Ptr ← Mem.load Ptr ctx_v
  let t41 : Ptr ← Ptr.add t40 1 16
  let t42 : I32 ← Ext.pthread_mutex_unlock.call t41
  pure ()

/-- C function `stats_event`, ../.mpv/common/stats.c:311.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes signed-zeros: compiled with -fno-signed-zeros, so the compiled C may differ from this definition in the sign of a zero.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_event [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let t1 : Ptr ← Mem.load Ptr ctx_v
  let t2 : Ptr ← Ptr.add t1 1 8
  let t3 : Bool ← Mem.load Bool t2
  if (!t3) then
    return ()
  let t4 : Ptr ← Mem.load Ptr ctx_v
  let t5 : Ptr ← Ptr.add t4 1 16
  let t6 : I32 ← Ext.pthread_mutex_lock.call t5
  let t7 : Ptr ← Common.Stats_c.find_entry fuel ctx_v name_v
  let mut e_1 : Ptr := t7
  let t8 : Ptr ← Ptr.add e_1 1 48
  let t9 : F64 ← Mem.load F64 t8
  let t10 : F64 ← F64.ofS (1 : I32)
  let t11 : F64 := (t9 + t10)
  Mem.store t8 t11
  let t12 : Ptr ← Ptr.add e_1 1 40
  let t13 : U32 := (SInt.toU 32 (3 : I32))
  Mem.store t12 t13
  let t14 : Ptr ← Mem.load Ptr ctx_v
  let t15 : Ptr ← Ptr.add t14 1 16
  let t16 : I32 ← Ext.pthread_mutex_unlock.call t15
  pure ()

/-- C function `register_thread`, ../.mpv/common/stats.c:322.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def register_thread [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_self] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) (type : U32) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  let mut type_v : U32 := type
  let t1 : Ptr ← Mem.load Ptr ctx_v
  let t2 : Ptr ← Ptr.add t1 1 16
  let t3 : I32 ← Ext.pthread_mutex_lock.call t2
  let t4 : Ptr ← Common.Stats_c.find_entry fuel ctx_v name_v
  let mut e_1 : Ptr := t4
  let t5 : Ptr ← Ptr.add e_1 1 40
  Mem.store t5 type_v
  let t6 : Ptr ← Ptr.add e_1 1 88
  let t7 : U64 ← Ext.pthread_self.call
  Mem.store t6 t7
  let t8 : Ptr ← Mem.load Ptr ctx_v
  let t9 : Ptr ← Ptr.add t8 1 16
  let t10 : I32 ← Ext.pthread_mutex_unlock.call t9
  pure ()

/-- C function `stats_register_thread_cputime`, ../.mpv/common/stats.c:332.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_register_thread_cputime [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_self] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  Common.Stats_c.register_thread fuel ctx_v name_v (SInt.toU 32 (5 : I32))
  pure ()

/-- C function `stats_unregister_thread`, ../.mpv/common/stats.c:337.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def stats_unregister_thread [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.pthread_self] [Ext.snprintf] [Ext.ta_asprintf] (fuel : Nat) (ctx : Ptr) (name : Ptr) : M Unit := do
  let mut ctx_v : Ptr := ctx
  let mut name_v : Ptr := name
  Common.Stats_c.register_thread fuel ctx_v name_v (SInt.toU 32 (0 : I32))
  pure ()

end Common.Common.Stats_c
