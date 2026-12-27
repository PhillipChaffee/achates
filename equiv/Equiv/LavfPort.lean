import StreamRec
import Equiv.CallSteps
import Equiv.CStrViews
import Equiv.PrintPort

/-!
# The port of `read_icy`

Rust gives a stream back member by member, and writes `unwrap_or_default` as
two matches; here the port is one line for each step, with the stream it was
given.
-/

namespace Equiv.LavfPort
open Aeneas Aeneas.Std Result
open rmpv_stream (tags.MpTags host.Host stream_h.Stream avio.AvioContext)

/-- `icy_metadata_headers` -/
def headers : Slice U8 := Array.to_slice (Array.make 20#usize [
  105#u8, 99#u8, 121#u8, 95#u8, 109#u8, 101#u8, 116#u8, 97#u8, 100#u8, 97#u8, 116#u8, 97#u8,
  95#u8, 104#u8, 101#u8, 97#u8, 100#u8, 101#u8, 114#u8, 115#u8])
/-- `icy_metadata_packet` -/
def packet : Slice U8 := Array.to_slice (Array.make 19#usize [
  105#u8, 99#u8, 121#u8, 95#u8, 109#u8, 101#u8, 116#u8, 97#u8, 100#u8, 97#u8, 116#u8, 97#u8,
  95#u8, 112#u8, 97#u8, 99#u8, 107#u8, 101#u8, 116#u8])
/-- `-` -/
def dash : Slice U8 := Array.to_slice (Array.make 1#usize [45#u8])

/-- The bytes of a text the world may not have. -/
def text (o : Option (alloc.vec.Vec U8)) : Slice U8 :=
  alloc.vec.Vec.deref (o.getD (alloc.vec.Vec.new U8))

/-- A step before two runs that go on alike. -/
theorem step_congr {α β : Type} (x : Result α) {f g : α → Result β} (h : ∀ a, f a = g a) :
    Aeneas.Std.bind x f = Aeneas.Std.bind x g :=
  congrArg (Aeneas.Std.bind x) (funext h)

/-- A value the port names. -/
theorem lifted {α β : Type} {x : α} {f : α → Result β} {y : Result β} (h : f x = y) :
    Aeneas.Std.bind (lift x) f = y := by
  rw [Aeneas.Std.lift, Aeneas.Std.bind_ok, h]

theorem returned {α β : Type} {x : α} {f : α → Result β} {y : Result β} (h : f x = y) :
    Aeneas.Std.bind (ok x) f = y := by
  rw [Aeneas.Std.bind_ok, h]

theorem bstr0_eq : @rmpv_stream.rmpv_misc.bstr.bstr0 = @rmpv_misc.bstr.bstr0 := by
  with_unfolding_all rfl
theorem equals0_eq : @rmpv_stream.rmpv_misc.bstr.bstr_equals0 = @rmpv_misc.bstr.bstr_equals0 := by
  with_unfolding_all rfl

/-- No text: an empty one. -/
theorem bstr0_none : rmpv_stream.rmpv_misc.bstr.bstr0 (text none) = ok (text none) := by
  rw [bstr0_eq]
  exact bstr0_lit _ fun x hx => by cases hx

theorem bstr0_dash : rmpv_stream.rmpv_misc.bstr.bstr0 dash = ok dash := by
  rw [bstr0_eq]
  exact bstr0_lit _ (by decide)

/-- The bytes before a text's first NUL are no more than the text's. -/
theorem text_short {o : Option (alloc.vec.Vec U8)} {y : Slice U8} {n : Nat} (hn : 0 < n)
    (ho : ∀ v, o = some v → 2 * v.val.length < n)
    (hy : rmpv_stream.rmpv_misc.bstr.bstr0 (text o) = ok y) : 2 * y.length < n := by
  cases o with
  | none =>
    cases Aeneas.Std.Result.ok_injective (bstr0_none.symm.trans hy)
    exact hn
  | some v =>
    rw [bstr0_eq] at hy
    have h1 : y.length = _ := congrArg List.length (bstr0_cnt hy)
    have h2 := Loop.cnt_length_le (text (some v)).val
    have h3 : (text (some v)).val.length = v.val.length :=
      congrArg List.length (PrintPort.deref_val v)
    have := ho v rfl
    omega

/-- An empty text is not the mark. -/
theorem dash_empty {s : Slice U8} (hs : s.length = 0) :
    rmpv_stream.rmpv_misc.bstr.bstr_equals0 s dash = ok false := by
  rw [equals0_eq]
  unfold rmpv_misc.bstr.bstr_equals0
  rw [bstr0_lit dash (by decide), Aeneas.Std.bind_ok]
  unfold rmpv_misc.bstr.bstr_equals
  dsimp only
  rw [if_pos]
  simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, hs]
  decide

variable {H : Type} (inst : host.Host H)

/-- What `read_icy` returns, once the packet was marked as read. -/
def finish (h : H) (pb : avio.AvioContext) (v : stream_h.Stream) (r : Option tags.MpTags) :
    Result (Option tags.MpTags × H × stream_h.Stream) :=
  if r.isSome then do
    let (_, h5) ← inst.av_opt_set h pb packet dash
    ok (r, h5, v)
  else ok (r, h, v)

theorem finish_none (h : H) (pb : avio.AvioContext) (v : stream_h.Stream) :
    finish inst h pb v none = ok (none, h, v) := if_neg Bool.false_ne_true

theorem finish_some (h : H) (pb : avio.AvioContext) (v : stream_h.Stream) (r : tags.MpTags) :
    finish inst h pb v (some r) = Aeneas.Std.bind (inst.av_opt_set h pb packet dash)
      fun x => ok (some r, x.2, v) := if_pos rfl

/-- `read_icy`, with the texts. -/
def read (h : H) (pb : avio.AvioContext) (v : stream_h.Stream) (o1 o2 : Option (alloc.vec.Vec U8)) :
    Result (Option tags.MpTags × H × stream_h.Stream) := do
  let pk ← rmpv_stream.rmpv_misc.bstr.bstr0 (text o2)
  let b ← rmpv_stream.rmpv_misc.bstr.bstr_equals0 pk dash
  if b then finish inst h pb v none
  else do
    let hd ← rmpv_stream.rmpv_misc.bstr.bstr0 (text o1)
    let (r, h5) ← rmpv_stream.network.mp_parse_icy_metadata inst h v hd pk
    finish inst h5 pb v r

theorem port_eq (h : H) (v : stream_h.Stream) (pb : avio.AvioContext)
    (hv : v.priv_ = rmpv_stream.backend.Priv.Lavf pb) :
    rmpv_stream.stream_lavf.read_icy inst h v = (do
      let (b, h1) ← inst.avio_has_av_class h pb
      if b then do
        let (o1, h2) ← inst.av_opt_get h1 pb headers
        let (o2, h3) ← inst.av_opt_get h2 pb packet
        read inst h3 pb v o1 o2
      else ok (none, h1, v)) := by
  cases v
  subst hv
  unfold rmpv_stream.stream_lavf.read_icy
  refine step_congr (inst.avio_has_av_class h pb) fun ⟨b, h1⟩ => ?_
  cases b
  · rfl
  refine (if_pos rfl).trans (Eq.trans ?_ (if_pos rfl).symm)
  refine lifted ?_
  refine step_congr (inst.av_opt_get h1 pb headers) fun ⟨o1, h2⟩ => ?_
  refine lifted ?_
  refine step_congr (inst.av_opt_get h2 pb packet) fun ⟨o2, h3⟩ => ?_
  cases o1 <;> cases o2 <;>
    (refine returned (returned ?_)
     refine step_congr _ fun pk => ?_
     refine lifted ?_
     refine step_congr _ fun b => ?_
     cases b
     · refine Eq.trans ?_ (if_neg Bool.false_ne_true).symm
       refine (congrArg (Aeneas.Std.bind · _) (if_neg Bool.false_ne_true)).trans ?_
       refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun hd => ?_)
       refine (Aeneas.Std.bind_assoc _ _ _).trans (step_congr _ fun ⟨r, h5⟩ => ?_)
       refine returned ?_
       cases r
       · exact (if_neg Bool.false_ne_true).trans (finish_none inst _ pb _).symm
       · refine (if_pos rfl).trans (Eq.trans ?_ (finish_some inst _ pb _ _).symm)
         exact lifted (lifted (step_congr _ fun _ => rfl))
     · refine Eq.trans ?_ (if_pos rfl).symm
       refine (congrArg (Aeneas.Std.bind · _) (if_pos rfl)).trans (returned ?_)
       exact (if_neg Bool.false_ne_true).trans (finish_none inst _ pb _).symm)

end Equiv.LavfPort
