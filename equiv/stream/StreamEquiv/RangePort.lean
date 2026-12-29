import Equiv.LavfPort
import Equiv.MetaPort
import StreamEquiv.OpenPort

/-!
# The port's `parse_slice_range`, in one line for each step

`stream_slice.c`'s `parse_slice_range` cuts `slice://start[-end]@URL` and
parses the two ends. The port does the first half in `split_slice_range`.
-/

namespace Equiv.StreamGen
open Aeneas.Std (Slice Result)
open Aeneas.Std.alloc.vec (Vec)
open Equiv.LavfPort (step_congr lifted returned)

open rmpv_stream

/-- `Expected slice://start[-end]@URL: '%s'\n` -/
abbrev rangeForm : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 39#usize [69#u8, 120#u8, 112#u8, 101#u8, 99#u8,
    116#u8, 101#u8, 100#u8, 32#u8, 115#u8, 108#u8, 105#u8, 99#u8, 101#u8, 58#u8, 47#u8, 47#u8,
    115#u8, 116#u8, 97#u8, 114#u8, 116#u8, 91#u8, 45#u8, 101#u8, 110#u8, 100#u8, 93#u8, 64#u8,
    85#u8, 82#u8, 76#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8])

/-- `URL expected to follow 'slice://start[-end]@': '%s'.\n` -/
abbrev rangeUrl : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 53#usize [85#u8, 82#u8, 76#u8, 32#u8, 101#u8,
    120#u8, 112#u8, 101#u8, 99#u8, 116#u8, 101#u8, 100#u8, 32#u8, 116#u8, 111#u8, 32#u8, 102#u8,
    111#u8, 108#u8, 108#u8, 111#u8, 119#u8, 32#u8, 39#u8, 115#u8, 108#u8, 105#u8, 99#u8, 101#u8,
    58#u8, 47#u8, 47#u8, 115#u8, 116#u8, 97#u8, 114#u8, 116#u8, 91#u8, 45#u8, 101#u8, 110#u8,
    100#u8, 93#u8, 64#u8, 39#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 46#u8, 10#u8])

/-- `The byte range must have a start, and it can't be negative: '%s'\n` -/
abbrev rangeStart : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 65#usize [84#u8, 104#u8, 101#u8, 32#u8, 98#u8,
    121#u8, 116#u8, 101#u8, 32#u8, 114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 32#u8, 109#u8, 117#u8,
    115#u8, 116#u8, 32#u8, 104#u8, 97#u8, 118#u8, 101#u8, 32#u8, 97#u8, 32#u8, 115#u8, 116#u8,
    97#u8, 114#u8, 116#u8, 44#u8, 32#u8, 97#u8, 110#u8, 100#u8, 32#u8, 105#u8, 116#u8, 32#u8,
    99#u8, 97#u8, 110#u8, 39#u8, 116#u8, 32#u8, 98#u8, 101#u8, 32#u8, 110#u8, 101#u8, 103#u8,
    97#u8, 116#u8, 105#u8, 118#u8, 101#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8])

/-- `The byte range end can be omitted, but it can't be empty: '%s'\n` -/
abbrev rangeEmpty : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 63#usize [84#u8, 104#u8, 101#u8, 32#u8, 98#u8,
    121#u8, 116#u8, 101#u8, 32#u8, 114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 32#u8, 101#u8, 110#u8,
    100#u8, 32#u8, 99#u8, 97#u8, 110#u8, 32#u8, 98#u8, 101#u8, 32#u8, 111#u8, 109#u8, 105#u8,
    116#u8, 116#u8, 101#u8, 100#u8, 44#u8, 32#u8, 98#u8, 117#u8, 116#u8, 32#u8, 105#u8, 116#u8,
    32#u8, 99#u8, 97#u8, 110#u8, 39#u8, 116#u8, 32#u8, 98#u8, 101#u8, 32#u8, 101#u8, 109#u8,
    112#u8, 116#u8, 121#u8, 58#u8, 32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8])

/-- `The byte range end overflows: '%s'\n` -/
abbrev rangeOver : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 35#usize [84#u8, 104#u8, 101#u8, 32#u8, 98#u8,
    121#u8, 116#u8, 101#u8, 32#u8, 114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 32#u8, 101#u8, 110#u8,
    100#u8, 32#u8, 111#u8, 118#u8, 101#u8, 114#u8, 102#u8, 108#u8, 111#u8, 119#u8, 115#u8, 58#u8,
    32#u8, 39#u8, 37#u8, 115#u8, 39#u8, 10#u8])

/-- `The byte range end (%ld) can't be smaller than the start (%ld): '%s'\n` -/
abbrev rangeOrder : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 69#usize [84#u8, 104#u8, 101#u8, 32#u8, 98#u8,
    121#u8, 116#u8, 101#u8, 32#u8, 114#u8, 97#u8, 110#u8, 103#u8, 101#u8, 32#u8, 101#u8, 110#u8,
    100#u8, 32#u8, 40#u8, 37#u8, 108#u8, 100#u8, 41#u8, 32#u8, 99#u8, 97#u8, 110#u8, 39#u8,
    116#u8, 32#u8, 98#u8, 101#u8, 32#u8, 115#u8, 109#u8, 97#u8, 108#u8, 108#u8, 101#u8, 114#u8,
    32#u8, 116#u8, 104#u8, 97#u8, 110#u8, 32#u8, 116#u8, 104#u8, 101#u8, 32#u8, 115#u8, 116#u8,
    97#u8, 114#u8, 116#u8, 32#u8, 40#u8, 37#u8, 108#u8, 100#u8, 41#u8, 58#u8, 32#u8, 39#u8, 37#u8,
    115#u8, 39#u8, 10#u8])

/-- `slice_start` -/
abbrev sliceStart : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 11#usize [115#u8, 108#u8, 105#u8, 99#u8,
    101#u8, 95#u8, 115#u8, 116#u8, 97#u8, 114#u8, 116#u8])

/-- `slice_max_end` -/
abbrev sliceEnd : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 13#usize [115#u8, 108#u8, 105#u8, 99#u8,
    101#u8, 95#u8, 109#u8, 97#u8, 120#u8, 95#u8, 101#u8, 110#u8, 100#u8])

/-- `@` -/
abbrev atText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [64#u8])

/-- `-` -/
abbrev dashText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [45#u8])

/-- `+` -/
abbrev plusText : Slice Aeneas.Std.U8 :=
  Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize [43#u8])

/-- `v` with the path `p`. -/
def withPath (v : stream_h.Stream) (p : Vec Aeneas.Std.U8) : stream_h.Stream :=
  .mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin v.priv_ v.url p v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start
    v.buf_cur v.buf_end v.buffer_mask v.buffer

section
variable {H : Type} (inst : host.Host H)

/-- What the port returns: the status, the two ends, the world, the stream. -/
abbrev Ranged (H : Type) : Type := (Aeneas.Std.I32 × Aeneas.Std.I64 × Aeneas.Std.I64) × H × stream_h.Stream

/-- A range that is no range: a message with the URL, and `STREAM_ERROR`. -/
def rangeFail (v : stream_h.Stream) (t : Slice Aeneas.Std.U8) (h : H) : Result (Ranged H) :=
  Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_ERR t (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 1#usize
    [rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]))) fun h' =>
      .ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), h', v)

/-- The two ends compared: `e` is 0 where the range has no end. -/
def rangeEnds (v : stream_h.Stream) (s e : Aeneas.Std.I64) (h : H) : Result (Ranged H) :=
  if e ≠ 0#i64 then
    if e < s then
      Aeneas.Std.bind (inst.mp_msg h v.log msg.MSGL_ERR rangeOrder (Aeneas.Std.Array.to_slice
        (Aeneas.Std.Array.make 3#usize [rmpv_stream.rmpv_misc.cprintf.CArg.Long e,
          rmpv_stream.rmpv_misc.cprintf.CArg.Long s,
          rmpv_stream.rmpv_misc.cprintf.CArg.Str (some (Aeneas.Std.alloc.vec.Vec.deref v.url))]))) fun h' =>
            .ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), h', v)
    else .ok ((stream_h.STREAM_OK, s, e), h, v)
  else .ok ((stream_h.STREAM_OK, s, e), h, v)

/-- An end with a `+` counts from the start. -/
def rangeSum (v : stream_h.Stream) (s : Aeneas.Std.I64) (off : Bool) (e : Aeneas.Std.I64) (h : H) :
    Result (Ranged H) :=
  if off = true then
    Aeneas.Std.bind (Aeneas.Std.core.num.I64.MAX - s) fun i =>
      if e > i then rangeFail inst v rangeOver h
      else Aeneas.Std.bind (e + s) fun e' => rangeEnds inst v s e' h
  else rangeEnds inst v s e h

/-- The end, once the start is parsed. -/
def rangeMax (v : stream_h.Stream) (has_end : Bool) (e : Slice Aeneas.Std.U8)
    (y : (Aeneas.Std.I32 × Aeneas.Std.I64) × H) : Result (Ranged H) :=
  if y.1.1 < 0#i32 then .ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), y.2, v)
  else
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 e plusText) fun off =>
      if has_end = true then
        Aeneas.Std.bind (m_option.parse_byte_size inst y.2 v.log sliceEnd e 0#i64)
          fun z => if z.1.1 < 0#i32 then .ok ((stream_h.STREAM_ERROR, 0#i64, 0#i64), z.2, v)
            else rangeSum inst v y.1.2 off z.1.2 z.2
      else rangeSum inst v y.1.2 off 0#i64 y.2

/-- The two halves of the range. -/
def rangeCut (v : stream_h.Stream) (h : H) (has_end : Bool) (a e : Slice Aeneas.Std.U8) : Result (Ranged H) :=
  if a.length = 0 then rangeFail inst v rangeStart h
  else if has_end = true ∧ e.length = 0 then rangeFail inst v rangeEmpty h
  else Aeneas.Std.bind (m_option.parse_byte_size inst h v.log sliceStart a 0#i64)
    (rangeMax inst v has_end e)

theorem deref_mk (s : Slice Aeneas.Std.U8) : Aeneas.Std.alloc.vec.Vec.deref ⟨s⟩ = s := by
  exact Aeneas.Std.Slice.ext _ _ (Tree.deref_val _)

theorem range_port (h : H) (v : stream_h.Stream) : stream_slice.parse_slice_range inst h v =
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v.url)) fun b =>
    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_split_tok b atText) fun y =>
      if y.1 = true then
        if y.2.2.length = 0 then rangeFail inst v rangeUrl h
        else
          Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstrto0 y.2.2) fun w =>
          Aeneas.Std.bind (rmpv_stream.rmpv_misc.path_utils.mp_split_proto y.2.1 y.2.1) fun z =>
          Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_split_tok z.2 dashText) fun t =>
            rangeCut inst (withPath v w) h t.1 t.2.1 t.2.2
      else rangeFail inst v rangeForm h := by
  unfold stream_slice.parse_slice_range stream_slice.split_slice_range stream_slice.range_error
  simp only [Aeneas.Std.bind_assoc]
  refine step_congr _ fun b => lifted ?_
  refine step_congr _ fun ⟨r, p, u⟩ => ?_
  dsimp only
  cases r with
  | false =>
    simp only [Aeneas.Std.uncurry, Bool.false_eq_true, ite_false, rangeFail, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
  | true =>
    simp only [Aeneas.Std.uncurry, ite_true, MetaPort.empty_eq, Aeneas.Std.bind_ok]
    by_cases hu : u.length = 0
    · simp only [Aeneas.Std.uncurry, hu, decide_true, ite_true, rangeFail, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
    · simp only [Aeneas.Std.uncurry, hu, decide_false, Bool.false_eq_true, ite_false, Aeneas.Std.bind_assoc]
      refine step_congr _ fun w => step_congr _ fun ⟨z1, z2⟩ => lifted (step_congr _ fun ⟨t, a, e⟩ => ?_)
      simp only [to_vec_u8, Aeneas.Std.bind_ok, deref_mk]
      have he : ∀ s : Slice Aeneas.Std.U8, Aeneas.Std.alloc.vec.Vec.is_empty (⟨s⟩ : Vec Aeneas.Std.U8) = .ok (decide (s.length = 0)) := fun s => rfl
      simp only [he, Aeneas.Std.bind_ok, deref_mk]
      unfold rangeCut
      by_cases ha : a.length = 0
      · simp only [Aeneas.Std.uncurry, ha, decide_true, ite_true, rangeFail, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
        rfl
      · simp only [Aeneas.Std.uncurry, ha, decide_false, Bool.false_eq_true, ite_false]
        cases t with
        | false =>
          simp only [Aeneas.Std.uncurry, Bool.false_eq_true, false_and, ite_false, Aeneas.Std.bind_ok, deref_mk]
          refine lifted ?_
          change Aeneas.Std.bind (m_option.parse_byte_size inst h v.log sliceStart a 0#i64) _ =
            Aeneas.Std.bind (m_option.parse_byte_size inst h v.log sliceStart a 0#i64) _
          refine step_congr _ fun ⟨⟨r1, x1⟩, h1⟩ => ?_
          simp only [Aeneas.Std.uncurry, rangeMax]
          by_cases hr1 : r1 < 0#i32
          · simp only [hr1, ite_true]
            rfl
          simp only [hr1, ite_false]
          refine lifted ?_
          change Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 e plusText) _ =
            Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 e plusText) _
          refine step_congr _ fun off => ?_
          cases off <;> simp only [Aeneas.Std.uncurry, rangeSum, rangeEnds, rangeFail, Bool.false_eq_true, ite_true,
            ite_false, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, bne_iff_ne] <;> rfl
        | true =>
          by_cases hz : e.length = 0
          · simp only [Aeneas.Std.uncurry, hz, decide_true, ite_true, true_and, rangeFail, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc]
            rfl
          · simp only [Aeneas.Std.uncurry, hz, decide_false, Bool.false_eq_true, ite_false, ite_true, true_and, Aeneas.Std.bind_ok, deref_mk]
            refine lifted ?_
            change Aeneas.Std.bind (m_option.parse_byte_size inst h v.log sliceStart a 0#i64) _ =
              Aeneas.Std.bind (m_option.parse_byte_size inst h v.log sliceStart a 0#i64) _
            refine step_congr _ fun ⟨⟨r1, x1⟩, h1⟩ => ?_
            simp only [Aeneas.Std.uncurry, rangeMax]
            by_cases hr1 : r1 < 0#i32
            · simp only [hr1, ite_true]
              rfl
            simp only [hr1, ite_false]
            refine lifted ?_
            change Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 e plusText) _ =
              Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_startswith0 e plusText) _
            refine step_congr _ fun off => ?_
            simp only [ite_true]
            refine lifted ?_
            change Aeneas.Std.bind (m_option.parse_byte_size inst h1 v.log sliceEnd e 0#i64) _ =
              Aeneas.Std.bind (m_option.parse_byte_size inst h1 v.log sliceEnd e 0#i64) _
            refine step_congr _ fun ⟨⟨r2, x2⟩, h2⟩ => ?_
            by_cases h3 : r2 < 0#i32
            · simp only [Aeneas.Std.uncurry, h3, ite_true]
              rfl
            simp only [Aeneas.Std.uncurry, h3, ite_false]
            cases off <;> simp only [Aeneas.Std.uncurry, rangeSum, rangeEnds, rangeFail, Bool.false_eq_true, ite_true,
              ite_false, Aeneas.Std.lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc, bne_iff_ne] <;> rfl

end

end Equiv.StreamGen
