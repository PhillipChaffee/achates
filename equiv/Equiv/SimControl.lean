import Equiv.AvioSeek
import Equiv.Chain
import Equiv.IcyTags
import Equiv.SimTexts
import Equiv.SimNames
import Equiv.LavfPort
import Equiv.SimLists
import Equiv.StaticRows
import Equiv.SimTexts

/-!
# `stream_lavf.c`'s `control`

* the port's three commands in one line each, and its loop over the names
  of the protocols that can seek by time, round by round;
* `Sim.past_null`: C's call through a pointer that is not NULL;
* `own_past`: `Own_stream` past a call that writes elsewhere.
-/

namespace Equiv.Control
open Achates
open rmpv_stream rmpv_stream.stream_lavf

variable {H : Type} (inst : host.Host H) (h : H)

abbrev Text := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-! ## The port -/

theorem seek_eq {s : stream_h.Stream} {pb : avio.AvioContext} (hp : s.priv_ = .Lavf pb)
    (k : stream_h.StreamAvseek) :
    stream_lavf.control inst h s 0#i32 (.Avseek k) =
      Aeneas.Std.bind (inst.avio_seek_time h pb k.stream_index k.timestamp k.flags) fun x =>
        if x.1 ≥ 0#i64 then
          Aeneas.Std.bind (stream.stream_drop_buffers inst x.2 s) fun y =>
            .ok (1#i32, y.1, y.2, .Avseek k)
        else .ok ((-1)#i32, x.2, s, .Avseek k) := by
  unfold stream_lavf.control control_avseek
  rw [if_pos (by unfold stream_h.STREAM_CTRL_AVSEEK; rfl), hp]
  cases s
  cases hp
  refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun ⟨r, h1⟩ => ?_)
  show Aeneas.Std.bind (if r ≥ 0#i64 then _ else _) _ = _
  by_cases hr : r ≥ 0#i64
  · rw [if_pos hr]
    refine Eq.trans ?_ (if_pos hr).symm
    refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun ⟨h2, s1⟩ => ?_)
    exact Aeneas.Std.bind_ok _ _
  · rw [if_neg hr]
    refine Eq.trans ?_ (if_neg hr).symm
    unfold stream_h.STREAM_UNSUPPORTED
    exact Aeneas.Std.bind_ok _ _

theorem has_eq {s : stream_h.Stream} {pb : avio.AvioContext} (hp : s.priv_ = .Lavf pb)
    (a : backend.ControlArg) :
    stream_lavf.control inst h s 1#i32 a =
      Aeneas.Std.bind (inst.avio_protocol_name h pb) fun x =>
        Aeneas.Std.bind (inst.avio_has_read_seek x.2 pb) fun y =>
          Aeneas.Std.bind has_read_seek fun l =>
            Aeneas.Std.bind (control_has_avseek_loop x.1 y.1 l false 0#usize) fun b =>
              .ok (if b then 1#i32 else (-1)#i32, y.2, s, a) := by
  unfold stream_lavf.control control_has_avseek
  rw [if_neg (by unfold stream_h.STREAM_CTRL_AVSEEK; decide),
    if_pos (by unfold stream_h.STREAM_CTRL_HAS_AVSEEK; rfl), hp]
  cases s
  cases hp
  refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun ⟨o, h1⟩ => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun ⟨b, h2⟩ => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun l => ?_)
  refine (Aeneas.Std.bind_assoc _ _ _).trans (LavfPort.step_congr _ fun b => ?_)
  unfold stream_h.STREAM_UNSUPPORTED
  cases b
  · exact Aeneas.Std.bind_ok _ _
  · exact Aeneas.Std.bind_ok _ _

theorem tags_eq (s : stream_h.Stream) (t : Option tags.MpTags) :
    stream_lavf.control inst h s 2#i32 (.Metadata t) =
      Aeneas.Std.bind (read_icy inst h s) fun x =>
        .ok (if x.1.isSome then 1#i32 else (-1)#i32, x.2.1, x.2.2, .Metadata x.1) := by
  unfold stream_lavf.control
  rw [if_neg (by unfold stream_h.STREAM_CTRL_AVSEEK; decide),
    if_neg (by unfold stream_h.STREAM_CTRL_HAS_AVSEEK; decide),
    if_pos (by unfold stream_h.STREAM_CTRL_GET_METADATA; rfl)]
  dsimp only [bind]
  refine LavfPort.step_congr _ fun ⟨o, h1, s1⟩ => ?_
  unfold stream_h.STREAM_UNSUPPORTED
  cases o <;> rfl

theorem other_eq (s : stream_h.Stream) (a : backend.ControlArg) {c : Aeneas.Std.I32}
    (h0 : c ≠ 0#i32) (h1 : c ≠ 1#i32) (h2 : c ≠ 2#i32) :
    stream_lavf.control inst h s c a = .ok ((-1)#i32, h, s, a) := by
  unfold stream_lavf.control stream_h.STREAM_CTRL_AVSEEK stream_h.STREAM_CTRL_HAS_AVSEEK
    stream_h.STREAM_CTRL_GET_METADATA stream_h.STREAM_UNSUPPORTED
  rw [if_neg h0, if_neg h1, if_neg h2]

variable {o : Option Text} {b : Bool} {l : Aeneas.Std.alloc.vec.Vec Text}

theorem loop_found (n : Aeneas.Std.Usize) : control_has_avseek_loop o b l true n = .ok true := by
  rw [control_has_avseek_loop.eq_def]
  exact if_pos rfl

theorem loop_end {n : Aeneas.Std.Usize} (hn : ¬ n.val < l.val.length) :
    control_has_avseek_loop o b l false n = .ok false := by
  rw [control_has_avseek_loop.eq_def, if_neg Bool.false_ne_true]
  exact if_neg hn

/-- A round that compares nothing. -/
theorem loop_past {n n' : Aeneas.Std.Usize} (hn : n.val < l.val.length)
    (hs : (n + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok n') (hq : o = none ∨ b = false) :
    control_has_avseek_loop o b l false n = control_has_avseek_loop o b l false n' := by
  rw [control_has_avseek_loop.eq_def, if_neg Bool.false_ne_true]
  dsimp only
  rw [if_pos (show n < Aeneas.Std.alloc.vec.Vec.len l from hn)]
  rcases hq with rfl | rfl
  · rw [Aeneas.Std.bind_ok, hs, Aeneas.Std.bind_ok]
  · cases o
    · rw [Aeneas.Std.bind_ok, hs, Aeneas.Std.bind_ok]
    · dsimp only
      rw [if_neg Bool.false_ne_true, Aeneas.Std.bind_ok, hs, Aeneas.Std.bind_ok]

/-- A round that compares. -/
theorem loop_name {n n' : Aeneas.Std.Usize} (hn : n.val < l.val.length)
    (hs : (n + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok n') {v : Text} :
    control_has_avseek_loop (some v) true l false n =
      (rmpv_misc.clib.strcmp (Aeneas.Std.alloc.vec.Vec.deref v)
        (Aeneas.Std.alloc.vec.Vec.deref l.val[n.val]) >>= fun i =>
          control_has_avseek_loop (some v) true l (decide (i = 0#i32)) n') := by
  rw [control_has_avseek_loop.eq_def, if_neg Bool.false_ne_true]
  dsimp only
  rw [if_pos (show n < Aeneas.Std.alloc.vec.Vec.len l from hn), if_pos rfl]
  rw [show Aeneas.Std.alloc.vec.Vec.index
    (Aeneas.Std.core.slice.index.SliceIndexUsizeSlice Text) l n = .ok l.val[n.val] from
      Tree.vec_index_ok l n hn, Aeneas.Std.bind_ok, Aeneas.Std.bind_assoc,
    show @rmpv_stream.rmpv_misc.clib.strcmp = @rmpv_misc.clib.strcmp by with_unfolding_all rfl]
  refine LavfPort.step_congr _ fun i => ?_
  by_cases hi : i = 0#i32
  · rw [if_pos hi, Aeneas.Std.bind_ok, hs, Aeneas.Std.bind_ok, decide_eq_true hi]
  · rw [if_neg hi, Aeneas.Std.bind_ok, hs, Aeneas.Std.bind_ok, decide_eq_false hi]

end Equiv.Control

namespace Equiv
open Achates

variable {m m' : Mem}

/-- C's call through a pointer that is not NULL. -/
theorem past_null {β : Type} {f : Ptr} {e : Achates.M β} {g : Ptr → Achates.M β}
    {x : Except Err (β × Mem)} (hf : f ≠ .null) (h : (g f).run m = x) :
    (match f with
      | .null => e
      | _ => g f).run m = x := by
  cases f <;> first | exact absurd rfl hf | exact h

/-- A member of a struct that a call left, read back. -/
theorem fieldIs_before {α : Type} [CVal α] {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b n : Nat} (hb : b < m.blocks.size) (ha : ∀ r ∈ rs, ApartAt (.obj b 0) n r.1 r.2) {o : Int}
    (h0 : 0 ≤ o) (hn : o + CVal.size α ≤ n) {x : α} (h : FieldIs m' (.obj b 0) o α x) :
    FieldIs m (.obj b 0) o α x := by
  have hp : Past rs b m' m := by
    intro b' hb'
    obtain ⟨b2, h2, hi⟩ := Past.of_unchangedIn hu b _ (Array.getElem?_eq_getElem hb)
    cases Option.some.inj (h2.symm.trans hb')
    exact ⟨_, Array.getElem?_eq_getElem hb, hi.live.symm, hi.readonly.symm, hi.align.symm,
      hi.kind.symm, hi.dtor.symm, hi.size.symm, fun j hj => (hi.data j hj).symm⟩
  refine hp.fieldIs (fun r hr => ?_) h
  simpa only [Nat.cast_one, Int.mul_one] using apartAt_sub (ha r hr) h0 hn

/-- What a member points to is still apart from what it was. -/
theorem fieldApart_past {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b n : Nat}
    (hb : b < m.blocks.size) (ha : ∀ r ∈ rs, ApartAt (.obj b 0) n r.1 r.2) {o : Int}
    (h0 : 0 ≤ o) (hn : o + 8 ≤ n) {k j : Nat} {q : Ptr} (h : FieldApart m (.obj b 0) o k q j) :
    FieldApart m' (.obj b 0) o k q j :=
  fun r hr => h r (fieldIs_before hu hb ha h0 hn hr)

/-- Two members' regions are still apart. -/
theorem ringApart_past {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b n : Nat}
    (hb : b < m.blocks.size) (ha : ∀ r ∈ rs, ApartAt (.obj b 0) n r.1 r.2) {o o' : Int}
    (h0 : 0 ≤ o) (hn : o + 8 ≤ n) (h0' : 0 ≤ o') (hn' : o' + 8 ≤ n) {k j : Nat}
    (h : RingApart m (.obj b 0) o k o' j) : RingApart m' (.obj b 0) o k o' j :=
  fun r q hr hq => h r q (fieldIs_before hu hb ha h0 hn hr) (fieldIs_before hu hb ha h0' hn' hq)

/-- `Own_stream`, one part after the other, past a call that writes
elsewhere. -/
macro "own_past " hu:term:max hb:term:max ha:term:max h:term:max : tactic => `(tactic| (
  refine And.imp ?_ ?_ $h
  repeat' refine And.imp ?_ ?_
  all_goals first
    | exact Equiv.fieldApart_past $hu $hb $ha (by decide) (by decide)
    | exact Equiv.ringApart_past $hu $hb $ha (by decide) (by decide) (by decide) (by decide)))

/-- C's read of a member: the member's address, then the load. -/
theorem FieldIs.reads {α : Type} [CVal α] {b : Nat} {o k : Int} {x : α}
    (h : FieldIs m (.obj b o) k α x) :
    (Ptr.add (.obj b o) 1 k).run m = .ok (.obj b (o + k), m) ∧
      (Mem.load α (.obj b (o + k))).run m = .ok (x, m) := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b', o', he, hq', -⟩ := run_add_ok_obj hq
  cases he
  subst hq'
  simp only [Nat.cast_one, Int.mul_one] at hq hl ⊢
  exact ⟨hq, hl⟩

/-- The first member, read at the struct's address. -/
theorem FieldIs.first {α : Type} [CVal α] {b : Nat} {o : Int} {x : α}
    (h : FieldIs m (.obj b o) 0 α x) : (Mem.load α (.obj b o)).run m = .ok (x, m) := by
  simpa only [Int.add_zero] using h.reads.2

/-- C's store of a pointer where a call may write one, and the load back,
after a call that kept the block. -/
theorem ptr_out {p : Ptr} (hw : Host.Writable m p 8 8) {v : Ptr} (hv : v = .null ∨ ∃ t, v = .obj t 0)
    (hs : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    ∃ M, (Mem.store p v).run m' = .ok ((), M) ∧ (Mem.load Ptr p).run M = .ok (v, M) ∧
      UnchangedIn m' M [(p, 8)] ∧ FieldIs M p 0 Ptr v := by
  obtain ⟨b, o, rfl, hok⟩ := hw
  have hn : CVal.noBytes v = none := by rcases hv with rfl | ⟨t, rfl⟩ <;> rfl
  have he : (CVal.encode v).size = 8 := CStr.size_encode_ptr v
  have hd : CVal.decode (α := Ptr) (CVal.encode v) = .ok v := by
    rcases hv with rfl | ⟨t, rfl⟩
    · exact decode_encode_null
    · exact CStr.decode_encode_obj _ _
  have hb : b < m.blocks.size := by
    unfold AccessOk at hok
    split at hok
    · exact getElem?_lt (by assumption)
    · exact hok.elim
  have hok' : AccessOk m' b o 8 8 true := by
    unfold AccessOk at hok ⊢
    rwa [hs b hb]
  have hok2 : AccessOk m' b o (CVal.encode v).size (CVal.align Ptr) true := by
    rw [he]
    exact hok'
  have hl := run_load_wr_encode m' b o v hok2 he hd
  refine ⟨_, by rw [run_store_if _ _ _ _ hn, if_pos hok2], hl,
    unchangedIn_wr_of (unchangedIn_refl _ _) (.inl ⟨rfl, Int.le_refl _, by rw [he]⟩),
    (fieldIs_obj_iff _ b o 0 v).mpr ⟨?_, by simpa only [Int.add_zero] using hl⟩⟩
  rw [addOk_wr]
  unfold AccessOk at hok'
  unfold AddOk
  split at hok'
  · rename_i blk hb'
    obtain ⟨h1, h2, h3, -⟩ := hok'
    exact ⟨h1, by omega, by omega⟩
  · exact hok'.elim

/-- What the C side has for the port's text: NULL for none, or its string. -/
def NameIs (m : Mem) (p : Ptr) (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  match o with
  | none => p = .null
  | some v => IsCStr m p (Aeneas.Std.alloc.vec.Vec.deref v)

theorem i64_nonneg (a : I64) :
    decide (a ≥ SInt.toS 64 (0 : I32)) = true ↔ i64 a ≥ 0#i64 := by
  rw [decide_eq_true_iff]
  exact Iff.rfl

/-- A member's struct is an object. -/
theorem FieldIs.obj {α : Type} [CVal α] {p : Ptr} {o : Int} {x : α} (h : FieldIs m p o α x) :
    ∃ b k, p = .obj b k ∧ b < m.blocks.size := by
  obtain ⟨q, hq, -⟩ := h
  obtain ⟨b, k, rfl, -, hok⟩ := run_add_ok_obj hq
  obtain ⟨blk, hb, -⟩ := addOk_live hok
  exact ⟨b, k, rfl, getElem?_lt hb⟩

/-- One step of the C side, in a block that runs once too. -/
macro "sim_in " h:term : tactic => `(tactic| first
  | sim_by $h
  | (refine Equiv.Sim.assoc ?_; sim_by $h))

end Equiv
