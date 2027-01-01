import Achates
import Achates.Destructor
import Common.Statics
import Common.Externals
import Common.Common.Msg_c
import Common.Common.Msg_c.Part2
import Common.Common.Msg_c.Part4
import Common.Misc.Bstr_h
import Common.Misc.Path_utils_c
import Common.Misc.Random_c
import Common.Ta.Ta_h

/-! Emitted by Achates from C; do not edit. -/

set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Achates

namespace Common.Common.Playlist_c

/-- C function `playlist_entry_new`, ../.mpv/common/playlist.c:30.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_entry_new [Ext.«__errno_location»] [Ext.getcwd] [Ext.getenv] [Ext.mp_file_url_to_filename] [Ext.realpath] [Ext.stat] [Ext.ta_asprintf] [Ext.ta_talloc_strdup_append_buffer] [Ext.ta_talloc_strndup_append_buffer] (fuel : Nat) (filename : Ptr) : M Ptr := do
  let mut filename_v : Ptr := filename
  let t1 : Ptr ← Talloc.ta_zalloc_size Ptr.null (80 : U64)
  let t2 : Ptr ← Talloc.ta_dbg_set_loc t1 Statics.str_266
  let t3 : Ptr ← Ta.Ta_h.ta_oom_p fuel t2
  let mut e_1 : Ptr := t3
  let t4 : Agg ← Misc.Bstr_h.bstr0 fuel filename_v
  let t5 : Ptr ← Ext.mp_file_url_to_filename.call e_1 t4
  let mut local_filename_2 : Ptr := t5
  let t6 : Ptr ← Ptr.add e_1 1 24
  let t7 : Ptr ← Misc.Path_utils_c.mp_normalize_path fuel e_1 (if (local_filename_2 != Ptr.null) then local_filename_2 else filename_v)
  Mem.store t6 t7
  Talloc.ta_free local_filename_2
  let t8 : Ptr ← Ptr.add e_1 1 76
  let t9 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
  Mem.store t8 t9
  let t10 : Ptr ← Ptr.add e_1 1 64
  let t11 : I32 := (SInt.ofInt 32 (-1))
  Mem.store t10 t11
  return e_1

/-- C function `playlist_entry_add_param`, ../.mpv/common/playlist.c:41.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_entry_add_param (fuel : Nat) (e : Ptr) (name : Agg) (value : Agg) : M Unit := do
  let name_p ← Mem.alloca 16 8
  let value_p ← Mem.alloca 16 8
  let p_1 ← Mem.alloca 32 8
  let result : Unit ← (do
    let mut e_v : Ptr := e
    Mem.storeAgg name_p name 8
    Mem.storeAgg value_p value 8
    let t1 : Agg ← Mem.loadAgg name_p 16 8
    let t2 : Agg ← Misc.Bstr_h.bstrdup fuel e_v t1
    Mem.storeAgg p_1 t2 8
    let t3 : Agg ← Mem.loadAgg value_p 16 8
    let t4 : Agg ← Misc.Bstr_h.bstrdup fuel e_v t3
    let t5 : Ptr ← Ptr.add p_1 1 16
    Mem.storeAgg t5 t4 8
    for _ in Fuel.mk fuel do
      for _ in Once.mk do
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let t6 : Ptr ← Ptr.add e_v 1 48
            let t7 : I32 ← Mem.load I32 t6
            let mut nextidx__2 : U64 := (SInt.toU 64 t7)
            let t8 : Ptr ← Ptr.add e_v 1 40
            let t9 : Ptr ← Mem.load Ptr t8
            let t10 : U64 ← Talloc.ta_get_size t9
            let t11 : U64 ← UInt.div t10 (32 : U64)
            if (decide (nextidx__2 ≥ t11)) then
              for _ in Fuel.mk fuel do
                for _ in Once.mk do
                  let t12 : Ptr ← Ptr.add e_v 1 40
                  let t13 : Ptr ← Ptr.add e_v 1 40
                  let t14 : Ptr ← Mem.load Ptr t13
                  let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__2
                  let t16 : U64 ← Talloc.ta_calc_array_size (32 : U64) t15
                  let t17 : Ptr ← Talloc.ta_xrealloc_size e_v t14 t16
                  let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_267
                  Mem.store t12 t18
                if !((0 : I32) != 0) then break
          if !((0 : I32) != 0) then break
        let t19 : Ptr ← Ptr.add e_v 1 40
        let t20 : Ptr ← Mem.load Ptr t19
        let t21 : Ptr ← Ptr.add e_v 1 48
        let t22 : I32 ← Mem.load I32 t21
        let t23 : Ptr ← Ptr.add t20 32 (SInt.toInt t22)
        let t24 : Agg ← Mem.loadAgg p_1 32 8
        Mem.storeAgg t23 t24 8
        let t25 : Ptr ← Ptr.add e_v 1 48
        let t26 : I32 ← Mem.load I32 t25
        let t27 : I32 ← SInt.add t26 1
        Mem.store t25 t27
      if !((0 : I32) != 0) then break
    pure ()
    : M Unit)
  Mem.popFrame [name_p, value_p, p_1]
  pure result

/-- C function `playlist_entry_add_params`, ../.mpv/common/playlist.c:47.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_entry_add_params (fuel : Nat) (e : Ptr) (params : Ptr) (num_params : I32) : M Unit := do
  let mut e_v : Ptr := e
  let mut params_v : Ptr := params
  let mut num_params_v : I32 := num_params
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_1 < num_params_v)) then break
    for _ in Once.mk do
      let t1 : Ptr ← Ptr.add params_v 32 (SInt.toInt n_1)
      let t2 : Agg ← Mem.loadAgg t1 16 8
      let t3 : Ptr ← Ptr.add params_v 32 (SInt.toInt n_1)
      let t4 : Ptr ← Ptr.add t3 1 16
      let t5 : Agg ← Mem.loadAgg t4 16 8
      Common.Playlist_c.playlist_entry_add_param fuel e_v t2 t5
    let t6 : I32 := n_1
    let t7 : I32 ← SInt.add t6 1
    n_1 := t7
  pure ()

/-- C function `playlist_set_params`, ../.mpv/common/playlist.c:55.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_set_params (fuel : Nat) (pl : Ptr) (params : Ptr) (num_params : I32) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut params_v : Ptr := params
  let mut num_params_v : I32 := num_params
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add pl_v 1 8
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr pl_v
      let t4 : Ptr ← Ptr.add t3 8 (SInt.toInt n_1)
      let t5 : Ptr ← Mem.load Ptr t4
      let t6 : Ptr ← Ptr.add t5 1 48
      let t7 : I32 := (0 : I32)
      Mem.store t6 t7
      let t8 : Ptr ← Mem.load Ptr pl_v
      let t9 : Ptr ← Ptr.add t8 8 (SInt.toInt n_1)
      let t10 : Ptr ← Mem.load Ptr t9
      Common.Playlist_c.playlist_entry_add_params fuel t10 params_v num_params_v
    let t11 : I32 := n_1
    let t12 : I32 ← SInt.add t11 1
    n_1 := t12
  pure ()

/-- C function `playlist_update_indexes`, ../.mpv/common/playlist.c:64.
-/
def playlist_update_indexes (fuel : Nat) (pl : Ptr) (start : I32) (v_end : I32) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut start_v : I32 := start
  let mut v_end_v : I32 := v_end
  let t1 : I32 := (if (decide (start_v > (0 : I32))) then start_v else (0 : I32))
  start_v := t1
  let mut t9 : I32 := default
  if (decide (v_end_v < (0 : I32))) then
    let t2 : Ptr ← Ptr.add pl_v 1 8
    let t3 : I32 ← Mem.load I32 t2
    t9 := t3
  else
    let t4 : Ptr ← Ptr.add pl_v 1 8
    let t5 : I32 ← Mem.load I32 t4
    let mut t8 : I32 := default
    if (decide (v_end_v > t5)) then
      let t6 : Ptr ← Ptr.add pl_v 1 8
      let t7 : I32 ← Mem.load I32 t6
      t8 := t7
    else
      t8 := v_end_v
    t9 := t8
  v_end_v := t9
  let mut n_1 : I32 := start_v
  for _ in Fuel.mk fuel do
    if !(decide (n_1 < v_end_v)) then break
    for _ in Once.mk do
      let t10 : Ptr ← Mem.load Ptr pl_v
      let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt n_1)
      let t12 : Ptr ← Mem.load Ptr t11
      let t13 : Ptr ← Ptr.add t12 1 8
      Mem.store t13 n_1
    let t14 : I32 := n_1
    let t15 : I32 ← SInt.add t14 1
    n_1 := t15
  pure ()

/-- C function `playlist_insert_at`, ../.mpv/common/playlist.c:75.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_insert_at [Adjacency] (fuel : Nat) (pl : Ptr) (add : Ptr) (v_at : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut add_v : Ptr := add
  let mut v_at_v : Ptr := v_at
  let t1 : Ptr ← Ptr.add add_v 1 24
  let t2 : Ptr ← Mem.load Ptr t1
  let mut t3 : Unit := default
  if (t2 != Ptr.null) then
    t3 := ()
  else
    Libc.«__assert_fail» Statics.str_268 Statics.str_269 (SInt.toU 32 (78 : I32)) Statics.str_270
    t3 := ()
  let mut t6 : Bool := true
  if !(!(v_at_v != Ptr.null)) then
    let t4 : Ptr ← Mem.load Ptr v_at_v
    let t5 : Bool ← Ptr.eq t4 pl_v
    t6 := t5
  let mut t7 : Unit := default
  if t6 then
    t7 := ()
  else
    Libc.«__assert_fail» Statics.str_271 Statics.str_269 (SInt.toU 32 (79 : I32)) Statics.str_270
    t7 := ()
  let mut t12 : I32 := default
  if (v_at_v != Ptr.null) then
    let t8 : Ptr ← Ptr.add v_at_v 1 8
    let t9 : I32 ← Mem.load I32 t8
    t12 := t9
  else
    let t10 : Ptr ← Ptr.add pl_v 1 8
    let t11 : I32 ← Mem.load I32 t10
    t12 := t11
  let mut index_1 : I32 := t12
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let mut at__2 : U64 := (SInt.toU 64 index_1)
      let t13 : Ptr ← Ptr.add pl_v 1 8
      let t14 : I32 ← Mem.load I32 t13
      let mut t15 : Unit := default
      if (decide (at__2 ≤ (SInt.toU 64 t14))) then
        t15 := ()
      else
        Libc.«__assert_fail» Statics.str_272 Statics.str_269 (SInt.toU 32 (82 : I32)) Statics.str_270
        t15 := ()
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t16 : Ptr ← Ptr.add pl_v 1 8
          let t17 : I32 ← Mem.load I32 t16
          let mut nextidx__3 : U64 := (SInt.toU 64 t17)
          let t18 : Ptr ← Mem.load Ptr pl_v
          let t19 : U64 ← Talloc.ta_get_size t18
          let t20 : U64 ← UInt.div t19 (8 : U64)
          if (decide (nextidx__3 ≥ t20)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t21 : Ptr ← Mem.load Ptr pl_v
                let t22 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__3
                let t23 : U64 ← Talloc.ta_calc_array_size (8 : U64) t22
                let t24 : Ptr ← Talloc.ta_xrealloc_size pl_v t21 t23
                let t25 : Ptr ← Talloc.ta_dbg_set_loc t24 Statics.str_273
                Mem.store pl_v t25
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t26 : Ptr ← Mem.load Ptr pl_v
      let t27 : Ptr ← Ptr.add t26 8 (UInt.toInt at__2)
      let t28 : Ptr ← Ptr.add t27 8 (SInt.toInt (1 : I32))
      let t29 : Ptr ← Mem.load Ptr pl_v
      let t30 : Ptr ← Ptr.add t29 8 (UInt.toInt at__2)
      let t31 : Ptr ← Ptr.add pl_v 1 8
      let t32 : I32 ← Mem.load I32 t31
      let t33 : Ptr ← Libc.memmove t28 t30 (((SInt.toU 64 t32) - at__2) * (8 : U64))
      let t34 : Ptr ← Ptr.add pl_v 1 8
      let t35 : I32 ← Mem.load I32 t34
      let t36 : I32 ← SInt.add t35 1
      Mem.store t34 t36
      let t37 : Ptr ← Mem.load Ptr pl_v
      let t38 : Ptr ← Ptr.add t37 8 (UInt.toInt at__2)
      Mem.store t38 add_v
    if !((0 : I32) != 0) then break
  Mem.store add_v pl_v
  let t39 : Ptr ← Ptr.add add_v 1 8
  Mem.store t39 index_1
  let t40 : Ptr ← Ptr.add add_v 1 16
  let t41 : Ptr ← Ptr.add pl_v 1 40
  let t42 : U64 ← Mem.load U64 t41
  let t43 : U64 := (t42 + 1)
  Mem.store t41 t43
  Mem.store t40 t43
  let t44 : Ptr ← Ptr.add pl_v 1 8
  let t45 : I32 ← Mem.load I32 t44
  Common.Playlist_c.playlist_update_indexes fuel pl_v index_1 t45
  let t46 : Ptr ← Talloc.ta_steal_ pl_v add_v
  pure ()

/-- C function `playlist_entry_unref`, ../.mpv/common/playlist.c:93.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_entry_unref (fuel : Nat) (e : Ptr) : M Unit := do
  let mut e_v : Ptr := e
  let t1 : Ptr ← Ptr.add e_v 1 72
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 ← SInt.sub t2 1
  Mem.store t1 t3
  let t4 : Ptr ← Ptr.add e_v 1 72
  let t5 : I32 ← Mem.load I32 t4
  if (decide (t5 < (0 : I32))) then
    let t6 : Ptr ← Mem.load Ptr e_v
    let mut t7 : Unit := default
    if (!(t6 != Ptr.null)) then
      t7 := ()
    else
      Libc.«__assert_fail» Statics.str_274 Statics.str_269 (SInt.toU 32 (97 : I32)) Statics.str_275
      t7 := ()
    Talloc.ta_free e_v
  pure ()

/-- C function `playlist_entry_from_index`, ../.mpv/common/playlist.c:392.
-/
def playlist_entry_from_index (fuel : Nat) (pl : Ptr) (index : I32) : M Ptr := do
  let mut pl_v : Ptr := pl
  let mut index_v : I32 := index
  let mut t3 : Bool := false
  if (decide (index_v ≥ (0 : I32))) then
    let t1 : Ptr ← Ptr.add pl_v 1 8
    let t2 : I32 ← Mem.load I32 t1
    t3 := (decide (index_v < t2))
  let mut t7 : Ptr := default
  if t3 then
    let t4 : Ptr ← Mem.load Ptr pl_v
    let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt index_v)
    let t6 : Ptr ← Mem.load Ptr t5
    t7 := t6
  else
    t7 := Ptr.null
  return t7

/-- C function `playlist_entry_get_rel`, ../.mpv/common/playlist.c:240.
-/
def playlist_entry_get_rel (fuel : Nat) (e : Ptr) (direction : I32) : M Ptr := do
  let mut e_v : Ptr := e
  let mut direction_v : I32 := direction
  let mut t1 : Unit := default
  if ((direction_v == (SInt.ofInt 32 (-1))) || (direction_v == (1 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_284 Statics.str_269 (SInt.toU 32 (243 : I32)) Statics.str_287
    t1 := ()
  let t2 : Ptr ← Mem.load Ptr e_v
  if (!(t2 != Ptr.null)) then
    return Ptr.null
  let t3 : Ptr ← Mem.load Ptr e_v
  let t4 : Ptr ← Ptr.add e_v 1 8
  let t5 : I32 ← Mem.load I32 t4
  let t6 : I32 ← SInt.add t5 direction_v
  let t7 : Ptr ← Common.Playlist_c.playlist_entry_from_index fuel t3 t6
  return t7

/-- C function `playlist_remove`, ../.mpv/common/playlist.c:102.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_remove [Adjacency] (fuel : Nat) (pl : Ptr) (entry : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut entry_v : Ptr := entry
  let mut t3 : Bool := false
  if (pl_v != Ptr.null) then
    let t1 : Ptr ← Mem.load Ptr entry_v
    let t2 : Bool ← Ptr.eq t1 pl_v
    t3 := t2
  let mut t4 : Unit := default
  if t3 then
    t4 := ()
  else
    Libc.«__assert_fail» Statics.str_276 Statics.str_269 (SInt.toU 32 (104 : I32)) Statics.str_277
    t4 := ()
  let t5 : Ptr ← Ptr.add pl_v 1 16
  let t6 : Ptr ← Mem.load Ptr t5
  let t7 : Bool ← Ptr.eq t6 entry_v
  if t7 then
    let t8 : Ptr ← Ptr.add pl_v 1 16
    let t9 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel entry_v (1 : I32)
    Mem.store t8 t9
    let t10 : Ptr ← Ptr.add pl_v 1 24
    let t11 : Bool := ((1 : I32) != 0)
    Mem.store t10 t11
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t12 : Ptr ← Ptr.add entry_v 1 8
      let t13 : I32 ← Mem.load I32 t12
      let mut at__1 : U64 := (SInt.toU 64 t13)
      let t14 : Ptr ← Ptr.add pl_v 1 8
      let t15 : I32 ← Mem.load I32 t14
      let mut t16 : Unit := default
      if (decide (at__1 < (SInt.toU 64 t15))) then
        t16 := ()
      else
        Libc.«__assert_fail» Statics.str_278 Statics.str_269 (SInt.toU 32 (111 : I32)) Statics.str_277
        t16 := ()
      let t17 : Ptr ← Mem.load Ptr pl_v
      let t18 : Ptr ← Ptr.add t17 8 (UInt.toInt at__1)
      let t19 : Ptr ← Mem.load Ptr pl_v
      let t20 : Ptr ← Ptr.add t19 8 (UInt.toInt at__1)
      let t21 : Ptr ← Ptr.add t20 8 (SInt.toInt (1 : I32))
      let t22 : Ptr ← Ptr.add pl_v 1 8
      let t23 : I32 ← Mem.load I32 t22
      let t24 : Ptr ← Libc.memmove t18 t21 ((((SInt.toU 64 t23) - at__1) - (SInt.toU 64 (1 : I32))) * (8 : U64))
      let t25 : Ptr ← Ptr.add pl_v 1 8
      let t26 : I32 ← Mem.load I32 t25
      let t27 : I32 ← SInt.sub t26 1
      Mem.store t25 t27
    if !((0 : I32) != 0) then break
  let t28 : Ptr ← Ptr.add entry_v 1 8
  let t29 : I32 ← Mem.load I32 t28
  Common.Playlist_c.playlist_update_indexes fuel pl_v t29 (SInt.ofInt 32 (-1))
  let t30 : Ptr := Ptr.null
  Mem.store entry_v t30
  let t31 : Ptr ← Ptr.add entry_v 1 8
  let t32 : I32 := (SInt.ofInt 32 (-1))
  Mem.store t31 t32
  Talloc.ta_set_parent entry_v Ptr.null
  let t33 : Ptr ← Ptr.add entry_v 1 68
  let t34 : Bool := ((1 : I32) != 0)
  let t35 : Nat ← Mem.storeBits t33 2 1 (if t34 then 1 else 0)
  Common.Playlist_c.playlist_entry_unref fuel entry_v
  pure ()

/-- C function `playlist_clear`, ../.mpv/common/playlist.c:122.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_clear [Adjacency] (fuel : Nat) (pl : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 ← SInt.sub t2 (1 : I32)
  let mut n_1 : I32 := t3
  for _ in Fuel.mk fuel do
    if !(decide (n_1 ≥ (0 : I32))) then break
    for _ in Once.mk do
      let t4 : Ptr ← Mem.load Ptr pl_v
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      Common.Playlist_c.playlist_remove fuel pl_v t6
    let t7 : I32 := n_1
    let t8 : I32 ← SInt.sub t7 1
    n_1 := t8
  let t9 : Ptr ← Ptr.add pl_v 1 16
  let t10 : Ptr ← Mem.load Ptr t9
  let mut t11 : Unit := default
  if (!(t10 != Ptr.null)) then
    t11 := ()
  else
    Libc.«__assert_fail» Statics.str_279 Statics.str_269 (SInt.toU 32 (126 : I32)) Statics.str_280
    t11 := ()
  let t12 : Ptr ← Ptr.add pl_v 1 24
  let t13 : Bool := ((0 : I32) != 0)
  Mem.store t12 t13
  let t14 : Ptr ← Ptr.add pl_v 1 25
  let t15 : Bool := ((0 : I32) != 0)
  Mem.store t14 t15
  let t16 : Ptr ← Ptr.add pl_v 1 26
  let t17 : Bool := ((0 : I32) != 0)
  Mem.store t16 t17
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let t18 : Ptr ← Ptr.add pl_v 1 32
      let t19 : Ptr ← Mem.load Ptr t18
      Talloc.ta_free t19
      let t20 : Ptr ← Ptr.add pl_v 1 32
      let t21 : Ptr := Ptr.null
      Mem.store t20 t21
    if !((0 : I32) != 0) then break
  pure ()

/-- C function `playlist_clear_except_current`, ../.mpv/common/playlist.c:133.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_clear_except_current [Adjacency] (fuel : Nat) (pl : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I32 ← SInt.sub t2 (1 : I32)
  let mut n_1 : I32 := t3
  for _ in Fuel.mk fuel do
    if !(decide (n_1 ≥ (0 : I32))) then break
    for _ in Once.mk do
      let t4 : Ptr ← Mem.load Ptr pl_v
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_1)
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Ptr.add pl_v 1 16
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : Bool ← Ptr.ne t6 t8
      if t9 then
        let t10 : Ptr ← Mem.load Ptr pl_v
        let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt n_1)
        let t12 : Ptr ← Mem.load Ptr t11
        Common.Playlist_c.playlist_remove fuel pl_v t12
    let t13 : I32 := n_1
    let t14 : I32 ← SInt.sub t13 1
    n_1 := t14
  let t15 : Ptr ← Ptr.add pl_v 1 25
  let t16 : Bool := ((0 : I32) != 0)
  Mem.store t15 t16
  let t17 : Ptr ← Ptr.add pl_v 1 26
  let t18 : Bool := ((0 : I32) != 0)
  Mem.store t17 t18
  pure ()

/-- C function `playlist_move`, ../.mpv/common/playlist.c:144.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_move [Adjacency] (fuel : Nat) (pl : Ptr) (entry : Ptr) (v_at : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut entry_v : Ptr := entry
  let mut v_at_v : Ptr := v_at
  let t1 : Bool ← Ptr.eq entry_v v_at_v
  if t1 then
    return ()
  let mut t4 : Bool := false
  if (entry_v != Ptr.null) then
    let t2 : Ptr ← Mem.load Ptr entry_v
    let t3 : Bool ← Ptr.eq t2 pl_v
    t4 := t3
  let mut t5 : Unit := default
  if t4 then
    t5 := ()
  else
    Libc.«__assert_fail» Statics.str_281 Statics.str_269 (SInt.toU 32 (150 : I32)) Statics.str_282
    t5 := ()
  let mut t8 : Bool := true
  if !(!(v_at_v != Ptr.null)) then
    let t6 : Ptr ← Mem.load Ptr v_at_v
    let t7 : Bool ← Ptr.eq t6 pl_v
    t8 := t7
  let mut t9 : Unit := default
  if t8 then
    t9 := ()
  else
    Libc.«__assert_fail» Statics.str_271 Statics.str_269 (SInt.toU 32 (151 : I32)) Statics.str_282
    t9 := ()
  let mut t14 : I32 := default
  if (v_at_v != Ptr.null) then
    let t10 : Ptr ← Ptr.add v_at_v 1 8
    let t11 : I32 ← Mem.load I32 t10
    t14 := t11
  else
    let t12 : Ptr ← Ptr.add pl_v 1 8
    let t13 : I32 ← Mem.load I32 t12
    t14 := t13
  let mut index_1 : I32 := t14
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let mut at__2 : U64 := (SInt.toU 64 index_1)
      let t15 : Ptr ← Ptr.add pl_v 1 8
      let t16 : I32 ← Mem.load I32 t15
      let mut t17 : Unit := default
      if (decide (at__2 ≤ (SInt.toU 64 t16))) then
        t17 := ()
      else
        Libc.«__assert_fail» Statics.str_272 Statics.str_269 (SInt.toU 32 (154 : I32)) Statics.str_282
        t17 := ()
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t18 : Ptr ← Ptr.add pl_v 1 8
          let t19 : I32 ← Mem.load I32 t18
          let mut nextidx__3 : U64 := (SInt.toU 64 t19)
          let t20 : Ptr ← Mem.load Ptr pl_v
          let t21 : U64 ← Talloc.ta_get_size t20
          let t22 : U64 ← UInt.div t21 (8 : U64)
          if (decide (nextidx__3 ≥ t22)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t23 : Ptr ← Mem.load Ptr pl_v
                let t24 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__3
                let t25 : U64 ← Talloc.ta_calc_array_size (8 : U64) t24
                let t26 : Ptr ← Talloc.ta_xrealloc_size pl_v t23 t25
                let t27 : Ptr ← Talloc.ta_dbg_set_loc t26 Statics.str_283
                Mem.store pl_v t27
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t28 : Ptr ← Mem.load Ptr pl_v
      let t29 : Ptr ← Ptr.add t28 8 (UInt.toInt at__2)
      let t30 : Ptr ← Ptr.add t29 8 (SInt.toInt (1 : I32))
      let t31 : Ptr ← Mem.load Ptr pl_v
      let t32 : Ptr ← Ptr.add t31 8 (UInt.toInt at__2)
      let t33 : Ptr ← Ptr.add pl_v 1 8
      let t34 : I32 ← Mem.load I32 t33
      let t35 : Ptr ← Libc.memmove t30 t32 (((SInt.toU 64 t34) - at__2) * (8 : U64))
      let t36 : Ptr ← Ptr.add pl_v 1 8
      let t37 : I32 ← Mem.load I32 t36
      let t38 : I32 ← SInt.add t37 1
      Mem.store t36 t38
      let t39 : Ptr ← Mem.load Ptr pl_v
      let t40 : Ptr ← Ptr.add t39 8 (UInt.toInt at__2)
      Mem.store t40 entry_v
    if !((0 : I32) != 0) then break
  let t41 : Ptr ← Ptr.add entry_v 1 8
  let t42 : I32 ← Mem.load I32 t41
  let mut old_index_4 : I32 := t42
  if (decide (old_index_4 ≥ index_1)) then
    let t43 : I32 ← SInt.add old_index_4 (1 : I32)
    old_index_4 := t43
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let mut at__5 : U64 := (SInt.toU 64 old_index_4)
      let t44 : Ptr ← Ptr.add pl_v 1 8
      let t45 : I32 ← Mem.load I32 t44
      let mut t46 : Unit := default
      if (decide (at__5 < (SInt.toU 64 t45))) then
        t46 := ()
      else
        Libc.«__assert_fail» Statics.str_278 Statics.str_269 (SInt.toU 32 (159 : I32)) Statics.str_282
        t46 := ()
      let t47 : Ptr ← Mem.load Ptr pl_v
      let t48 : Ptr ← Ptr.add t47 8 (UInt.toInt at__5)
      let t49 : Ptr ← Mem.load Ptr pl_v
      let t50 : Ptr ← Ptr.add t49 8 (UInt.toInt at__5)
      let t51 : Ptr ← Ptr.add t50 8 (SInt.toInt (1 : I32))
      let t52 : Ptr ← Ptr.add pl_v 1 8
      let t53 : I32 ← Mem.load I32 t52
      let t54 : Ptr ← Libc.memmove t48 t51 ((((SInt.toU 64 t53) - at__5) - (SInt.toU 64 (1 : I32))) * (8 : U64))
      let t55 : Ptr ← Ptr.add pl_v 1 8
      let t56 : I32 ← Mem.load I32 t55
      let t57 : I32 ← SInt.sub t56 1
      Mem.store t55 t57
    if !((0 : I32) != 0) then break
  let t58 : I32 ← SInt.sub index_1 (1 : I32)
  let t59 : I32 ← SInt.sub old_index_4 (1 : I32)
  let mut t62 : I32 := default
  if (decide (t58 > t59)) then
    let t60 : I32 ← SInt.sub old_index_4 (1 : I32)
    t62 := t60
  else
    let t61 : I32 ← SInt.sub index_1 (1 : I32)
    t62 := t61
  let t63 : I32 ← SInt.add index_1 (1 : I32)
  let t64 : I32 ← SInt.add old_index_4 (1 : I32)
  let mut t67 : I32 := default
  if (decide (t63 > t64)) then
    let t65 : I32 ← SInt.add index_1 (1 : I32)
    t67 := t65
  else
    let t66 : I32 ← SInt.add old_index_4 (1 : I32)
    t67 := t66
  Common.Playlist_c.playlist_update_indexes fuel pl_v t62 t67
  pure ()

/-- C function `playlist_append_file`, ../.mpv/common/playlist.c:165.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_append_file [Adjacency] [Ext.«__errno_location»] [Ext.getcwd] [Ext.getenv] [Ext.mp_file_url_to_filename] [Ext.realpath] [Ext.stat] [Ext.ta_asprintf] [Ext.ta_talloc_strdup_append_buffer] [Ext.ta_talloc_strndup_append_buffer] (fuel : Nat) (pl : Ptr) (filename : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut filename_v : Ptr := filename
  let t1 : Ptr ← Common.Playlist_c.playlist_entry_new fuel filename_v
  Common.Playlist_c.playlist_insert_at fuel pl_v t1 Ptr.null
  pure ()

/-- C function `playlist_populate_playlist_path`, ../.mpv/common/playlist.c:170.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_populate_playlist_path (fuel : Nat) (pl : Ptr) (path : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut path_v : Ptr := path
  let t1 : Ptr ← Talloc.ta_xstrdup pl_v path_v
  let mut playlist_path_1 : Ptr := t1
  let mut n_2 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t2 : Ptr ← Ptr.add pl_v 1 8
    let t3 : I32 ← Mem.load I32 t2
    if !(decide (n_2 < t3)) then break
    for _ in Once.mk do
      let t4 : Ptr ← Mem.load Ptr pl_v
      let t5 : Ptr ← Ptr.add t4 8 (SInt.toInt n_2)
      let t6 : Ptr ← Mem.load Ptr t5
      let mut e_3 : Ptr := t6
      let t7 : Ptr ← Ptr.add e_3 1 32
      Mem.store t7 playlist_path_1
    let t8 : I32 := n_2
    let t9 : I32 ← SInt.add t8 1
    n_2 := t9
  pure ()

/-- C function `playlist_shuffle`, ../.mpv/common/playlist.c:179.
-/
def playlist_shuffle [Ext.mp_rand_seed] (fuel : Nat) (pl : Ptr) : M Unit := do
  let s_2 ← Mem.alloca 32 8
  let result : Unit ← (do
    let mut pl_v : Ptr := pl
    let mut n_1 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t1 : Ptr ← Ptr.add pl_v 1 8
      let t2 : I32 ← Mem.load I32 t1
      if !(decide (n_1 < t2)) then break
      for _ in Once.mk do
        let t3 : Ptr ← Mem.load Ptr pl_v
        let t4 : Ptr ← Ptr.add t3 8 (SInt.toInt n_1)
        let t5 : Ptr ← Mem.load Ptr t4
        let t6 : Ptr ← Ptr.add t5 1 64
        Mem.store t6 n_1
      let t7 : I32 := n_1
      let t8 : I32 ← SInt.add t7 1
      n_1 := t8
    let t9 : Agg ← Ext.mp_rand_seed.call (SInt.toU 64 (0 : I32))
    Mem.storeAgg s_2 t9 8
    let mut n_3 : I32 := (0 : I32)
    for _ in Fuel.mk fuel do
      let t10 : Ptr ← Ptr.add pl_v 1 8
      let t11 : I32 ← Mem.load I32 t10
      let t12 : I32 ← SInt.sub t11 (1 : I32)
      if !(decide (n_3 < t12)) then break
      for _ in Once.mk do
        let t13 : Ptr ← Ptr.add pl_v 1 8
        let t14 : I32 ← Mem.load I32 t13
        let t15 : U32 ← Misc.Random_c.mp_rand_in_range32 fuel s_2 (SInt.toU 32 n_3) (SInt.toU 32 t14)
        let mut j_4 : U64 := (UInt.toU 64 t15)
        for _ in Fuel.mk fuel do
          for _ in Once.mk do
            let t16 : Ptr ← Mem.load Ptr pl_v
            let t17 : Ptr ← Ptr.add t16 8 (UInt.toInt j_4)
            let t18 : Ptr ← Mem.load Ptr t17
            let mut v_SWAP_tmp_5 : Ptr := t18
            let t19 : Ptr ← Mem.load Ptr pl_v
            let t20 : Ptr ← Ptr.add t19 8 (UInt.toInt j_4)
            let t21 : Ptr ← Mem.load Ptr pl_v
            let t22 : Ptr ← Ptr.add t21 8 (SInt.toInt n_3)
            let t23 : Ptr ← Mem.load Ptr t22
            Mem.store t20 t23
            let t24 : Ptr ← Mem.load Ptr pl_v
            let t25 : Ptr ← Ptr.add t24 8 (SInt.toInt n_3)
            Mem.store t25 v_SWAP_tmp_5
          if !((0 : I32) != 0) then break
      let t26 : I32 := n_3
      let t27 : I32 ← SInt.add t26 1
      n_3 := t27
    Common.Playlist_c.playlist_update_indexes fuel pl_v (0 : I32) (SInt.ofInt 32 (-1))
    pure ()
    : M Unit)
  Mem.popFrame [s_2]
  pure result

/-- C function `cmp_unshuffle`, ../.mpv/common/playlist.c:193.
-/
def cmp_unshuffle (fuel : Nat) (a : Ptr) (b : Ptr) : M I32 := do
  let mut a_v : Ptr := a
  let mut b_v : Ptr := b
  let t1 : Ptr ← Mem.load Ptr a_v
  let mut ea_1 : Ptr := t1
  let t2 : Ptr ← Mem.load Ptr b_v
  let mut eb_2 : Ptr := t2
  let t3 : Ptr ← Ptr.add ea_1 1 64
  let t4 : I32 ← Mem.load I32 t3
  let mut t9 : Bool := false
  if (decide (t4 ≥ (0 : I32))) then
    let t5 : Ptr ← Ptr.add ea_1 1 64
    let t6 : I32 ← Mem.load I32 t5
    let t7 : Ptr ← Ptr.add eb_2 1 64
    let t8 : I32 ← Mem.load I32 t7
    t9 := (t6 != t8)
  if t9 then
    let t10 : Ptr ← Ptr.add ea_1 1 64
    let t11 : I32 ← Mem.load I32 t10
    let t12 : Ptr ← Ptr.add eb_2 1 64
    let t13 : I32 ← Mem.load I32 t12
    let mut t18 : I32 := default
    if (t11 == t13) then
      t18 := (0 : I32)
    else
      let t14 : Ptr ← Ptr.add ea_1 1 64
      let t15 : I32 ← Mem.load I32 t14
      let t16 : Ptr ← Ptr.add eb_2 1 64
      let t17 : I32 ← Mem.load I32 t16
      t18 := (if (decide (t15 > t17)) then (1 : I32) else (SInt.ofInt 32 (-1)))
    return t18
  let t19 : Ptr ← Ptr.add ea_1 1 8
  let t20 : I32 ← Mem.load I32 t19
  let t21 : Ptr ← Ptr.add eb_2 1 8
  let t22 : I32 ← Mem.load I32 t21
  let mut t27 : I32 := default
  if (t20 == t22) then
    t27 := (0 : I32)
  else
    let t23 : Ptr ← Ptr.add ea_1 1 8
    let t24 : I32 ← Mem.load I32 t23
    let t25 : Ptr ← Ptr.add eb_2 1 8
    let t26 : I32 ← Mem.load I32 t25
    t27 := (if (decide (t24 > t26)) then (1 : I32) else (SInt.ofInt 32 (-1)))
  return t27

/-- C function `playlist_unshuffle`, ../.mpv/common/playlist.c:203.
-/
def playlist_unshuffle [Ext.qsort] (fuel : Nat) (pl : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  if (t2 != 0) then
    let t3 : Ptr ← Mem.load Ptr pl_v
    let t4 : Ptr ← Ptr.add pl_v 1 8
    let t5 : I32 ← Mem.load I32 t4
    Ext.qsort.call t3 (SInt.toU 64 t5) (8 : U64) (Ptr.fn "Common.Playlist_c.cmp_unshuffle")
  Common.Playlist_c.playlist_update_indexes fuel pl_v (0 : I32) (SInt.ofInt 32 (-1))
  pure ()

/-- C function `playlist_get_first`, ../.mpv/common/playlist.c:211.
-/
def playlist_get_first (fuel : Nat) (pl : Ptr) : M Ptr := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let mut t6 : Ptr := default
  if (t2 != 0) then
    let t3 : Ptr ← Mem.load Ptr pl_v
    let t4 : Ptr ← Ptr.add t3 8 (SInt.toInt (0 : I32))
    let t5 : Ptr ← Mem.load Ptr t4
    t6 := t5
  else
    t6 := Ptr.null
  return t6

/-- C function `playlist_get_last`, ../.mpv/common/playlist.c:217.
-/
def playlist_get_last (fuel : Nat) (pl : Ptr) : M Ptr := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let mut t9 : Ptr := default
  if (t2 != 0) then
    let t3 : Ptr ← Mem.load Ptr pl_v
    let t4 : Ptr ← Ptr.add pl_v 1 8
    let t5 : I32 ← Mem.load I32 t4
    let t6 : I32 ← SInt.sub t5 (1 : I32)
    let t7 : Ptr ← Ptr.add t3 8 (SInt.toInt t6)
    let t8 : Ptr ← Mem.load Ptr t7
    t9 := t8
  else
    t9 := Ptr.null
  return t9

/-- C function `playlist_get_next`, ../.mpv/common/playlist.c:222.
-/
def playlist_get_next [Adjacency] (fuel : Nat) (pl : Ptr) (direction : I32) : M Ptr := do
  let mut pl_v : Ptr := pl
  let mut direction_v : I32 := direction
  let mut t1 : Unit := default
  if ((direction_v == (SInt.ofInt 32 (-1))) || (direction_v == (1 : I32))) then
    t1 := ()
  else
    Libc.«__assert_fail» Statics.str_284 Statics.str_269 (SInt.toU 32 (224 : I32)) Statics.str_285
    t1 := ()
  let t2 : Ptr ← Ptr.add pl_v 1 16
  let t3 : Ptr ← Mem.load Ptr t2
  let mut t6 : Bool := false
  if (!(t3 != Ptr.null)) then
    let t4 : Ptr ← Ptr.add pl_v 1 25
    let t5 : Bool ← Mem.load Bool t4
    t6 := ((SInt.ofBool 32 t5) != 0)
  if (t6 && (decide (direction_v < (0 : I32)))) then
    let t7 : Ptr ← Ptr.add pl_v 1 8
    let t8 : I32 ← Mem.load I32 t7
    let t9 : I32 ← SInt.sub t8 (1 : I32)
    let t10 : Ptr ← Common.Playlist_c.playlist_entry_from_index fuel pl_v t9
    return t10
  else
    let t11 : Ptr ← Ptr.add pl_v 1 16
    let t12 : Ptr ← Mem.load Ptr t11
    let mut t15 : Bool := false
    if (!(t12 != Ptr.null)) then
      let t13 : Ptr ← Ptr.add pl_v 1 26
      let t14 : Bool ← Mem.load Bool t13
      t15 := (!t14)
    if (t15 && (decide (direction_v > (0 : I32)))) then
      let t16 : Ptr ← Common.Playlist_c.playlist_entry_from_index fuel pl_v (0 : I32)
      return t16
    else
      let t17 : Ptr ← Ptr.add pl_v 1 16
      let t18 : Ptr ← Mem.load Ptr t17
      if (!(t18 != Ptr.null)) then
        return Ptr.null
  let t19 : Ptr ← Ptr.add pl_v 1 16
  let t20 : Ptr ← Mem.load Ptr t19
  let t21 : Ptr ← Mem.load Ptr t20
  let t22 : Bool ← Ptr.eq t21 pl_v
  let mut t23 : Unit := default
  if t22 then
    t23 := ()
  else
    Libc.«__assert_fail» Statics.str_286 Statics.str_269 (SInt.toU 32 (232 : I32)) Statics.str_285
    t23 := ()
  if (decide (direction_v < (0 : I32))) then
    let t24 : Ptr ← Ptr.add pl_v 1 16
    let t25 : Ptr ← Mem.load Ptr t24
    let t26 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel t25 (SInt.ofInt 32 (-1))
    return t26
  let t27 : Ptr ← Ptr.add pl_v 1 24
  let t28 : Bool ← Mem.load Bool t27
  let mut t34 : Ptr := default
  if ((SInt.ofBool 32 t28) != 0) then
    let t29 : Ptr ← Ptr.add pl_v 1 16
    let t30 : Ptr ← Mem.load Ptr t29
    t34 := t30
  else
    let t31 : Ptr ← Ptr.add pl_v 1 16
    let t32 : Ptr ← Mem.load Ptr t31
    let t33 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel t32 (1 : I32)
    t34 := t33
  return t34

/-- C function `playlist_get_first_in_same_playlist`, ../.mpv/common/playlist.c:267.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_get_first_in_same_playlist [Ext.ta_talloc_strdup_append] (fuel : Nat) (entry : Ptr) (current_playlist_path : Ptr) : M Ptr := do
  let tmp_1 ← Mem.alloca 8 8
  let playlist_path_2 ← Mem.alloca 8 8
  let prev_3 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut entry_v : Ptr := entry
    let mut current_playlist_path_v : Ptr := current_playlist_path
    for _ in Once.mk do
      let t1 : Ptr ← Talloc.ta_new_context Ptr.null
      let t2 : Ptr ← Ta.Ta_h.ta_oom_p fuel t1
      Mem.store tmp_1 t2
      let mut t5 : Bool := true
      if !(!(entry_v != Ptr.null)) then
        let t3 : Ptr ← Ptr.add entry_v 1 32
        let t4 : Ptr ← Mem.load Ptr t3
        t5 := (!(t4 != Ptr.null))
      if t5 then
        break
      let t6 : Ptr ← Mem.load Ptr tmp_1
      let t7 : Ptr ← Ptr.add entry_v 1 32
      let t8 : Ptr ← Mem.load Ptr t7
      let t9 : Ptr ← Talloc.ta_xstrdup t6 t8
      Mem.store playlist_path_2 t9
      let t10 : Ptr ← Mem.load Ptr playlist_path_2
      Misc.Path_utils_c.mp_path_strip_trailing_separator fuel t10
      let t11 : Agg ← Misc.Bstr_h.bstr0 fuel current_playlist_path_v
      let t12 : Ptr ← Mem.load Ptr playlist_path_2
      let t13 : Ptr ← Ext.ta_talloc_strdup_append.call t12 Statics.str_198
      let t14 : Agg ← Misc.Bstr_h.bstr0 fuel t13
      let t15 : Bool ← Misc.Bstr_h.bstr_startswith fuel t11 t14
      if t15 then
        break
      let t16 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel entry_v (SInt.ofInt 32 (-1))
      Mem.store prev_3 t16
      for _ in Fuel.mk fuel do
        let t17 : Ptr ← Mem.load Ptr prev_3
        let mut t21 : Bool := false
        if (t17 != Ptr.null) then
          let t18 : Ptr ← Mem.load Ptr prev_3
          let t19 : Ptr ← Ptr.add t18 1 32
          let t20 : Ptr ← Mem.load Ptr t19
          t21 := (t20 != Ptr.null)
        let mut t28 : Bool := false
        if t21 then
          let t22 : Ptr ← Mem.load Ptr prev_3
          let t23 : Ptr ← Ptr.add t22 1 32
          let t24 : Ptr ← Mem.load Ptr t23
          let t25 : Ptr ← Ptr.add entry_v 1 32
          let t26 : Ptr ← Mem.load Ptr t25
          let t27 : I32 ← Libc.strcmp t24 t26
          t28 := (t27 == (0 : I32))
        if !t28 then break
        let t29 : Ptr ← Mem.load Ptr prev_3
        entry_v := t29
        let t30 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel entry_v (SInt.ofInt 32 (-1))
        Mem.store prev_3 t30
    let t31 : Ptr ← Mem.load Ptr tmp_1
    Talloc.ta_free t31
    return entry_v
    : M Ptr)
  Mem.popFrame [tmp_1, playlist_path_2, prev_3]
  pure result

/-- C function `playlist_get_first_in_next_playlist`, ../.mpv/common/playlist.c:249.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_get_first_in_next_playlist [Adjacency] [Ext.ta_talloc_strdup_append] (fuel : Nat) (pl : Ptr) (direction : I32) : M Ptr := do
  let mut pl_v : Ptr := pl
  let mut direction_v : I32 := direction
  let t1 : Ptr ← Common.Playlist_c.playlist_get_next fuel pl_v direction_v
  let mut entry_1 : Ptr := t1
  if (!(entry_1 != Ptr.null)) then
    return Ptr.null
  for _ in Fuel.mk fuel do
    let mut t4 : Bool := false
    if (entry_1 != Ptr.null) then
      let t2 : Ptr ← Ptr.add entry_1 1 32
      let t3 : Ptr ← Mem.load Ptr t2
      t4 := (t3 != Ptr.null)
    let mut t9 : Bool := false
    if t4 then
      let t5 : Ptr ← Ptr.add pl_v 1 16
      let t6 : Ptr ← Mem.load Ptr t5
      let t7 : Ptr ← Ptr.add t6 1 32
      let t8 : Ptr ← Mem.load Ptr t7
      t9 := (t8 != Ptr.null)
    let mut t17 : Bool := false
    if t9 then
      let t10 : Ptr ← Ptr.add entry_1 1 32
      let t11 : Ptr ← Mem.load Ptr t10
      let t12 : Ptr ← Ptr.add pl_v 1 16
      let t13 : Ptr ← Mem.load Ptr t12
      let t14 : Ptr ← Ptr.add t13 1 32
      let t15 : Ptr ← Mem.load Ptr t14
      let t16 : I32 ← Libc.strcmp t11 t15
      t17 := (t16 == (0 : I32))
    if !t17 then break
    let t18 : Ptr ← Common.Playlist_c.playlist_entry_get_rel fuel entry_1 direction_v
    entry_1 := t18
  if (decide (direction_v < (0 : I32))) then
    let t19 : Ptr ← Ptr.add pl_v 1 16
    let t20 : Ptr ← Mem.load Ptr t19
    let t21 : Ptr ← Ptr.add t20 1 32
    let t22 : Ptr ← Mem.load Ptr t21
    let t23 : Ptr ← Common.Playlist_c.playlist_get_first_in_same_playlist fuel entry_1 t22
    entry_1 := t23
  return entry_1

/-- C function `playlist_set_stream_flags`, ../.mpv/common/playlist.c:317.
-/
def playlist_set_stream_flags (fuel : Nat) (pl : Ptr) (flags : I32) : M Unit := do
  let mut pl_v : Ptr := pl
  let mut flags_v : I32 := flags
  let mut n_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t1 : Ptr ← Ptr.add pl_v 1 8
    let t2 : I32 ← Mem.load I32 t1
    if !(decide (n_1 < t2)) then break
    for _ in Once.mk do
      let t3 : Ptr ← Mem.load Ptr pl_v
      let t4 : Ptr ← Ptr.add t3 8 (SInt.toInt n_1)
      let t5 : Ptr ← Mem.load Ptr t4
      let t6 : Ptr ← Ptr.add t5 1 76
      Mem.store t6 flags_v
    let t7 : I32 := n_1
    let t8 : I32 ← SInt.add t7 1
    n_1 := t8
  pure ()

/-- C function `playlist_transfer_entries_to`, ../.mpv/common/playlist.c:323.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_transfer_entries_to [Adjacency] (fuel : Nat) (pl : Ptr) (dst_index : I32) (source_pl : Ptr) : M I64 := do
  let mut pl_v : Ptr := pl
  let mut dst_index_v : I32 := dst_index
  let mut source_pl_v : Ptr := source_pl
  let t1 : Bool ← Ptr.ne pl_v source_pl_v
  let mut t2 : Unit := default
  if t1 then
    t2 := ()
  else
    Libc.«__assert_fail» Statics.str_288 Statics.str_269 (SInt.toU 32 (326 : I32)) Statics.str_289
    t2 := ()
  let t3 : Ptr ← Common.Playlist_c.playlist_get_first fuel source_pl_v
  let mut first_1 : Ptr := t3
  let t4 : Ptr ← Ptr.add source_pl_v 1 8
  let t5 : I32 ← Mem.load I32 t4
  let mut count_2 : I32 := t5
  for _ in Fuel.mk fuel do
    for _ in Once.mk do
      let mut at__3 : U64 := (SInt.toU 64 dst_index_v)
      let t6 : Ptr ← Ptr.add pl_v 1 8
      let t7 : I32 ← Mem.load I32 t6
      let mut t8 : Unit := default
      if (decide (at__3 ≤ (SInt.toU 64 t7))) then
        t8 := ()
      else
        Libc.«__assert_fail» Statics.str_272 Statics.str_269 (SInt.toU 32 (330 : I32)) Statics.str_289
        t8 := ()
      let mut c__4 : U64 := (SInt.toU 64 count_2)
      for _ in Fuel.mk fuel do
        for _ in Once.mk do
          let t9 : Ptr ← Ptr.add pl_v 1 8
          let t10 : I32 ← Mem.load I32 t9
          let mut nextidx__5 : U64 := ((SInt.toU 64 t10) + c__4)
          let t11 : Ptr ← Mem.load Ptr pl_v
          let t12 : U64 ← Talloc.ta_get_size t11
          let t13 : U64 ← UInt.div t12 (8 : U64)
          if (decide (nextidx__5 ≥ t13)) then
            for _ in Fuel.mk fuel do
              for _ in Once.mk do
                let t14 : Ptr ← Mem.load Ptr pl_v
                let t15 : U64 ← Talloc.ta_calc_prealloc_elems nextidx__5
                let t16 : U64 ← Talloc.ta_calc_array_size (8 : U64) t15
                let t17 : Ptr ← Talloc.ta_xrealloc_size pl_v t14 t16
                let t18 : Ptr ← Talloc.ta_dbg_set_loc t17 Statics.str_290
                Mem.store pl_v t18
              if !((0 : I32) != 0) then break
        if !((0 : I32) != 0) then break
      let t19 : Ptr ← Mem.load Ptr pl_v
      let t20 : Ptr ← Ptr.add t19 8 (UInt.toInt at__3)
      let t21 : Ptr ← Ptr.add t20 8 (UInt.toInt c__4)
      let t22 : Ptr ← Mem.load Ptr pl_v
      let t23 : Ptr ← Ptr.add t22 8 (UInt.toInt at__3)
      let t24 : Ptr ← Ptr.add pl_v 1 8
      let t25 : I32 ← Mem.load I32 t24
      let t26 : Ptr ← Libc.memmove t21 t23 (((SInt.toU 64 t25) - at__3) * (8 : U64))
      let t27 : Ptr ← Ptr.add pl_v 1 8
      let t28 : I32 ← Mem.load I32 t27
      let t29 : I32 := (UInt.toS 32 ((SInt.toU 64 t28) + c__4))
      Mem.store t27 t29
    if !((0 : I32) != 0) then break
  let mut n_6 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    if !(decide (n_6 < count_2)) then break
    for _ in Once.mk do
      let t30 : Ptr ← Mem.load Ptr source_pl_v
      let t31 : Ptr ← Ptr.add t30 8 (SInt.toInt n_6)
      let t32 : Ptr ← Mem.load Ptr t31
      let mut e_7 : Ptr := t32
      Mem.store e_7 pl_v
      let t33 : Ptr ← Ptr.add e_7 1 8
      let t34 : I32 ← SInt.add dst_index_v n_6
      Mem.store t33 t34
      let t35 : Ptr ← Ptr.add e_7 1 16
      let t36 : Ptr ← Ptr.add pl_v 1 40
      let t37 : U64 ← Mem.load U64 t36
      let t38 : U64 := (t37 + 1)
      Mem.store t36 t38
      Mem.store t35 t38
      let t39 : Ptr ← Mem.load Ptr pl_v
      let t40 : Ptr ← Ptr.add e_7 1 8
      let t41 : I32 ← Mem.load I32 t40
      let t42 : Ptr ← Ptr.add t39 8 (SInt.toInt t41)
      Mem.store t42 e_7
      let t43 : Ptr ← Talloc.ta_steal_ pl_v e_7
      let t44 : Ptr ← Ptr.add e_7 1 32
      let t45 : Ptr ← Mem.load Ptr t44
      let t46 : Ptr ← Talloc.ta_steal_ pl_v t45
      pure ()
    let t47 : I32 := n_6
    let t48 : I32 ← SInt.add t47 1
    n_6 := t48
  let t49 : I32 ← SInt.add dst_index_v count_2
  Common.Playlist_c.playlist_update_indexes fuel pl_v t49 (SInt.ofInt 32 (-1))
  let t50 : Ptr ← Ptr.add source_pl_v 1 8
  let t51 : I32 := (0 : I32)
  Mem.store t50 t51
  let t52 : Ptr ← Ptr.add pl_v 1 25
  let t53 : Ptr ← Ptr.add source_pl_v 1 25
  let t54 : Bool ← Mem.load Bool t53
  Mem.store t52 t54
  let t55 : Ptr ← Ptr.add pl_v 1 26
  let t56 : Ptr ← Ptr.add source_pl_v 1 26
  let t57 : Bool ← Mem.load Bool t56
  Mem.store t55 t57
  let mut t60 : U64 := default
  if (first_1 != Ptr.null) then
    let t58 : Ptr ← Ptr.add first_1 1 16
    let t59 : U64 ← Mem.load U64 t58
    t60 := t59
  else
    t60 := (SInt.toU 64 (0 : I32))
  return (UInt.toS 64 t60)

/-- C function `playlist_transfer_entries`, ../.mpv/common/playlist.c:356.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_transfer_entries [Adjacency] (fuel : Nat) (pl : Ptr) (source_pl : Ptr) : M I64 := do
  let mut pl_v : Ptr := pl
  let mut source_pl_v : Ptr := source_pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let mut add_at_1 : I32 := t2
  let t3 : Ptr ← Ptr.add pl_v 1 16
  let t4 : Ptr ← Mem.load Ptr t3
  if (t4 != Ptr.null) then
    let t5 : Ptr ← Ptr.add pl_v 1 16
    let t6 : Ptr ← Mem.load Ptr t5
    let t7 : Ptr ← Ptr.add t6 1 8
    let t8 : I32 ← Mem.load I32 t7
    let t9 : I32 ← SInt.add t8 (1 : I32)
    add_at_1 := t9
    let t10 : Ptr ← Ptr.add pl_v 1 24
    let t11 : Bool ← Mem.load Bool t10
    if t11 then
      let t12 : I32 ← SInt.add add_at_1 (1 : I32)
      add_at_1 := t12
  let mut t13 : Unit := default
  if (decide (add_at_1 ≥ (0 : I32))) then
    t13 := ()
  else
    Libc.«__assert_fail» Statics.str_291 Statics.str_269 (SInt.toU 32 (365 : I32)) Statics.str_292
    t13 := ()
  let t14 : Ptr ← Ptr.add pl_v 1 8
  let t15 : I32 ← Mem.load I32 t14
  let mut t16 : Unit := default
  if (decide (add_at_1 ≤ t15)) then
    t16 := ()
  else
    Libc.«__assert_fail» Statics.str_293 Statics.str_269 (SInt.toU 32 (366 : I32)) Statics.str_292
    t16 := ()
  let t17 : I64 ← Common.Playlist_c.playlist_transfer_entries_to fuel pl_v add_at_1 source_pl_v
  return t17

/-- C function `playlist_append_entries`, ../.mpv/common/playlist.c:371.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_append_entries [Adjacency] (fuel : Nat) (pl : Ptr) (source_pl : Ptr) : M I64 := do
  let mut pl_v : Ptr := pl
  let mut source_pl_v : Ptr := source_pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  let t3 : I64 ← Common.Playlist_c.playlist_transfer_entries_to fuel pl_v t2 source_pl_v
  return t3

/-- C function `playlist_entry_to_index`, ../.mpv/common/playlist.c:378.
-/
def playlist_entry_to_index [Adjacency] (fuel : Nat) (pl : Ptr) (e : Ptr) : M I32 := do
  let mut pl_v : Ptr := pl
  let mut e_v : Ptr := e
  let mut t3 : Bool := true
  if !(!(e_v != Ptr.null)) then
    let t1 : Ptr ← Mem.load Ptr e_v
    let t2 : Bool ← Ptr.ne t1 pl_v
    t3 := t2
  if t3 then
    return (SInt.ofInt 32 (-1))
  let t4 : Ptr ← Ptr.add e_v 1 8
  let t5 : I32 ← Mem.load I32 t4
  return t5

/-- C function `playlist_entry_count`, ../.mpv/common/playlist.c:385.
-/
def playlist_entry_count (fuel : Nat) (pl : Ptr) : M I32 := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 8
  let t2 : I32 ← Mem.load I32 t1
  return t2

/-- C function `playlist_parse_file`, ../.mpv/common/playlist.c:397.
Assumes alloc-succeeds: allocation never returns null; a request of 2^26 bytes or more fails as unsupported.
Assumes block-numbering: where C leaves the order of two operands open and both create objects, the two orders give the new objects different block numbers; nothing in the model reads a block number (pointers into different objects are unequal, ordering them is undefined, converting one to an integer is unsupported), so either order gives the same results up to the numbering; operands are evaluated left to right.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
Assumes external-order: where C leaves the order of two operands open and one calls a function taken as a parameter while the other reads memory, that function does not write what the other reads; operands are evaluated left to right.
Assumes sequential-atomics: atomic loads and stores are plain loads and stores; no other thread runs.
Assumes talloc-destructor: where the C type of the freed pointer says that its tree may hold a destructor, the destructor runs before any allocation of the tree is freed, while C first frees the siblings allocated after its own; two destructors in one tree, or one that is not known here, stop as unsupported.
Assumes talloc-model: talloc is modelled as allocate and free with parent ownership; freeing an allocation that has a destructor fails as unsupported.
-/
def playlist_parse_file [Adjacency] [Ext.Common_Encode_lavc_c_encoder_destroy] [Ext.Common_Stats_c_stats_ctx_destroy] [Ext.Common_Stats_c_stats_destroy] [Ext.Options_M_option_c_free_str_list] [Ext.abs] [Ext.bstr_eatstart] [Ext.bstr_splitchar] [Ext.demux_free] [Ext.demux_open_url] [Ext.fflush] [Ext.fprintf] [Ext.fwrite] [Ext.mp_get_user_path] [Ext.mp_time_ns] [Ext.mp_time_sec] [Ext.pthread_cond_broadcast] [Ext.pthread_cond_wait] [Ext.pthread_mutex_lock] [Ext.pthread_mutex_unlock] [Ext.strcasecmp] [Ext.ta_asprintf] [Ext.terminal_get_size] [Ext.terminal_in_background] [Ext.terminal_lock_output] [Ext.terminal_unlock_output] [Ext.«void(*)(void*)»] [Ext.vsnprintf] (fuel : Nat) (file : Ptr) (cancel : Ptr) (global : Ptr) : M Ptr := do
  let log_1 ← Mem.alloca 8 8
  let path_2 ← Mem.alloca 8 8
  let p_3 ← Mem.alloca 104 8
  let d_4 ← Mem.alloca 8 8
  let ret_5 ← Mem.alloca 8 8
  let result : Ptr ← (do
    let mut file_v : Ptr := file
    let mut cancel_v : Ptr := cancel
    let mut global_v : Ptr := global
    for _ in Once.mk do
      let t1 : Ptr ← Mem.load Ptr global_v
      let t2 : Ptr ← Common.Msg_c.mp_log_new fuel Ptr.null t1 Statics.str_294
      Mem.store log_1 t2
      let t3 : Ptr ← Mem.load Ptr log_1
      Common.Msg_c.mp_msg fuel t3 (5 : I32) Statics.str_295 [(VArg.ptr "const char" file_v)]
      let t4 : Ptr ← Ext.mp_get_user_path.call Ptr.null global_v file_v
      Mem.store path_2 t4
      Mem.zero p_3 1
      let t5 : Ptr ← Ptr.add p_3 1 4
      Mem.zero t5 4
      let t6 : Ptr ← Ptr.add p_3 1 8
      Mem.store t6 Statics.str_296
      let t7 : Ptr ← Ptr.add p_3 1 16
      Mem.zero t7 4
      let t8 : Ptr ← Ptr.add p_3 1 24
      Mem.zero t8 8
      let t9 : Ptr ← Ptr.add p_3 1 32
      Mem.zero t9 4
      let t10 : Ptr ← Ptr.add p_3 1 40
      Mem.zero t10 8
      let t11 : Ptr ← Ptr.add p_3 1 48
      Mem.zero t11 8
      let t12 : Ptr ← Ptr.add p_3 1 56
      Mem.zero t12 1
      let t13 : Ptr ← Ptr.add p_3 1 64
      Mem.zero t13 16
      let t14 : Ptr ← Ptr.add p_3 1 80
      Mem.zero t14 1
      let t15 : Ptr ← Ptr.add p_3 1 81
      Mem.zero t15 1
      let t16 : I32 ← SInt.shl (1 : I32) (SInt.toInt (2 : I32))
      let t17 : Ptr ← Ptr.add p_3 1 84
      Mem.store t17 t16
      let t18 : Ptr ← Ptr.add p_3 1 88
      Mem.zero t18 8
      let t19 : Ptr ← Ptr.add p_3 1 96
      Mem.zero t19 1
      let t20 : Ptr ← Ptr.add p_3 1 97
      Mem.zero t20 1
      let t21 : Ptr ← Mem.load Ptr path_2
      let t22 : Ptr ← Ext.demux_open_url.call t21 p_3 cancel_v global_v
      Mem.store d_4 t22
      Mem.store ret_5 Ptr.null
      let t23 : Ptr ← Mem.load Ptr d_4
      if (!(t23 != Ptr.null)) then
        break
      let t24 : Ptr ← Mem.load Ptr d_4
      let mut t28 : Bool := false
      if (t24 != Ptr.null) then
        let t25 : Ptr ← Mem.load Ptr d_4
        let t26 : Ptr ← Ptr.add t25 1 216
        let t27 : Ptr ← Mem.load Ptr t26
        t28 := (t27 != Ptr.null)
      if t28 then
        let t29 : Ptr ← Talloc.ta_zalloc_size Ptr.null (48 : U64)
        let t30 : Ptr ← Talloc.ta_dbg_set_loc t29 Statics.str_297
        let t31 : Ptr ← Ta.Ta_h.ta_oom_p fuel t30
        Mem.store ret_5 t31
        let t32 : Ptr ← Mem.load Ptr d_4
        let t33 : Ptr ← Ptr.add t32 1 216
        let t34 : Ptr ← Mem.load Ptr t33
        Common.Playlist_c.playlist_populate_playlist_path fuel t34 file_v
        let t35 : Ptr ← Mem.load Ptr ret_5
        let t36 : Ptr ← Mem.load Ptr d_4
        let t37 : Ptr ← Ptr.add t36 1 216
        let t38 : Ptr ← Mem.load Ptr t37
        let t39 : I64 ← Common.Playlist_c.playlist_transfer_entries fuel t35 t38
        let t40 : Ptr ← Mem.load Ptr d_4
        let t41 : Ptr ← Ptr.add t40 1 8
        let t42 : Ptr ← Mem.load Ptr t41
        let mut t47 : Bool := false
        if (t42 != Ptr.null) then
          let t43 : Ptr ← Mem.load Ptr d_4
          let t44 : Ptr ← Ptr.add t43 1 8
          let t45 : Ptr ← Mem.load Ptr t44
          let t46 : I32 ← Libc.strcmp t45 Statics.str_298
          t47 := (t46 == (0 : I32))
        if t47 then
          let t48 : Ptr ← Mem.load Ptr log_1
          Common.Msg_c.mp_msg fuel t48 (2 : I32) Statics.str_299 []
      let t49 : Ptr ← Mem.load Ptr d_4
      Ext.demux_free.call t49
      let t50 : Ptr ← Mem.load Ptr ret_5
      if (t50 != Ptr.null) then
        let t51 : Ptr ← Mem.load Ptr log_1
        Common.Msg_c.mp_msg fuel t51 (5 : I32) Statics.str_300 []
      else
        let t52 : Ptr ← Mem.load Ptr log_1
        Common.Msg_c.mp_msg fuel t52 (1 : I32) Statics.str_301 []
      let t53 : Ptr ← Mem.load Ptr ret_5
      let mut t57 : Bool := false
      if (t53 != Ptr.null) then
        let t54 : Ptr ← Mem.load Ptr ret_5
        let t55 : Ptr ← Ptr.add t54 1 8
        let t56 : I32 ← Mem.load I32 t55
        t57 := (!(t56 != 0))
      if t57 then
        let t58 : Ptr ← Mem.load Ptr log_1
        Common.Msg_c.mp_msg fuel t58 (2 : I32) Statics.str_302 []
    let t59 : Ptr ← Mem.load Ptr log_1
    Talloc.ta_free_run (fun d p => match d with
      | Ptr.fn "Common.Msg_c.destroy_log" => Common.Msg_c.destroy_log fuel p
      | _ => unsupported "a destructor that no function of the selection sets on such a tree") t59
    let t60 : Ptr ← Mem.load Ptr path_2
    Talloc.ta_free t60
    let t61 : Ptr ← Mem.load Ptr ret_5
    return t61
    : M Ptr)
  Mem.popFrame [log_1, path_2, p_3, d_4, ret_5]
  pure result

/-- C function `playlist_set_current`, ../.mpv/common/playlist.c:439.
Assumes cmp-byte-difference: memcmp, strcmp and strncmp return the difference of the first differing bytes, as glibc does on x86-64; C fixes only the sign.
-/
def playlist_set_current (fuel : Nat) (pl : Ptr) : M Unit := do
  let mut pl_v : Ptr := pl
  let t1 : Ptr ← Ptr.add pl_v 1 32
  let t2 : Ptr ← Mem.load Ptr t1
  if (!(t2 != Ptr.null)) then
    return ()
  let mut i_1 : I32 := (0 : I32)
  for _ in Fuel.mk fuel do
    let t3 : Ptr ← Ptr.add pl_v 1 8
    let t4 : I32 ← Mem.load I32 t3
    if !(decide (i_1 < t4)) then break
    let mut j26 := false
    for _ in Once.mk do
      let t5 : Ptr ← Mem.load Ptr pl_v
      let t6 : Ptr ← Ptr.add t5 8 (SInt.toInt i_1)
      let t7 : Ptr ← Mem.load Ptr t6
      let t8 : Ptr ← Ptr.add t7 1 32
      let t9 : Ptr ← Mem.load Ptr t8
      let mut t21 : Bool := false
      if (t9 != Ptr.null) then
        let t10 : Ptr ← Mem.load Ptr pl_v
        let t11 : Ptr ← Ptr.add t10 8 (SInt.toInt i_1)
        let t12 : Ptr ← Mem.load Ptr t11
        let t13 : Ptr ← Ptr.add t12 1 24
        let t14 : Ptr ← Mem.load Ptr t13
        let t15 : Ptr ← Mem.load Ptr pl_v
        let t16 : Ptr ← Ptr.add t15 8 (SInt.toInt i_1)
        let t17 : Ptr ← Mem.load Ptr t16
        let t18 : Ptr ← Ptr.add t17 1 32
        let t19 : Ptr ← Mem.load Ptr t18
        let t20 : I32 ← Libc.strcmp t14 t19
        t21 := (!(t20 != 0))
      if t21 then
        let t22 : Ptr ← Ptr.add pl_v 1 16
        let t23 : Ptr ← Mem.load Ptr pl_v
        let t24 : Ptr ← Ptr.add t23 8 (SInt.toInt i_1)
        let t25 : Ptr ← Mem.load Ptr t24
        Mem.store t22 t25
        j26 := true
        break
    if j26 then break
    let t27 : I32 ← SInt.add i_1 1
    i_1 := t27
  pure ()

end Common.Common.Playlist_c
