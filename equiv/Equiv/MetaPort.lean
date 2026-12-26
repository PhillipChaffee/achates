import Equiv.PortLen
import Equiv.HexLen
import Equiv.SimTags

/-!
# The port of `mp_parse_icy_metadata`

The lengths of what its steps leave, and its two copies of the same steps
as one: Rust compiles `if headers.is_empty() && packet.is_empty()` to two
branches, each with the rest of the function.
-/

namespace Equiv.MetaPort
open Aeneas Aeneas.Std Result ControlFlow
open rmpv_stream (tags.MpTags host.Host stream_h.Stream)
open rmpv_stream

/-! ## Lengths -/

theorem _root_.Equiv.IcyPort.hcast_len_small {s : Slice U8} (h : s.length < 2 ^ 31) :
    (UScalar.hcast .I32 (Slice.len s) : I32).val = s.length := by
  rw [hcast_small (by rw [Slice.len_val]; exact h), Slice.len_val]

theorem from_lt {s y : Slice U8} {i : Usize} (hi : 0 < i.val) (hs : 0 < s.length)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s
      { start := i } = .ok y) : y.length < s.length := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
    simp only [Slice.length, Slice.drop] at hs ⊢
    simp
    omega
  · simp at h

theorem i32_add_ok {x y z : I32} (h : (x + y : Result I32) = .ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y
  rw [show (x + y : Result I32) = IScalar.add x y from rfl] at h
  rw [show (x + y : Result I32) = IScalar.add x y from rfl, h] at this
  exact this.2.1

/-- `s` without its first `n` bytes, one or more. -/
theorem cut_lt {s y : Slice U8} {n : I32} (hn : 0 < n.val) (hs : 0 < s.length)
    (hs2 : s.length < 2 ^ 31) (h : rmpv_misc.bstr.bstr_cut s n = .ok y) : y.length < s.length := by
  unfold rmpv_misc.bstr.bstr_cut at h
  have h0 : ¬ n < 0#i32 := by scalar_tac
  simp only [h0, if_false, Aeneas.Std.lift, Aeneas.Std.bind_ok] at h
  have hv : ∀ x : I32, 0 ≤ x.val → (IScalar.hcast .Usize x).val = x.val.toNat := fun x hx => by
    rw [Loop.hcast_usize x hx, UScalar.ofNatCore_val_eq]
  have h1 := hv n (by scalar_tac)
  split at h
  · rename_i hc
    simp only [Aeneas.Std.bind_ok] at h
    refine from_lt ?_ hs h
    rw [hv _ (by rw [IcyPort.hcast_len_small hs2]; omega), IcyPort.hcast_len_small hs2]
    exact hs
  · simp only [Aeneas.Std.bind_ok] at h
    refine from_lt ?_ hs h
    omega

/-- The rest after a line of a text that is not empty. -/
theorem getline_rest {s : Slice U8} {y : Slice U8 × Slice U8} (hs : 0 < s.length)
    (hs2 : s.length < 2 ^ 30) (h : rmpv_misc.bstr.bstr_getline s = .ok y) :
    y.1.length ≤ s.length ∧ y.2.length < s.length := by
  unfold rmpv_misc.bstr.bstr_getline rmpv_misc.bstr.bstr_splitchar at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨pos, -, h⟩ := bind_eq_ok h
  obtain ⟨pos1, hp, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi, h⟩ := bind_eq_ok h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h
  cases Aeneas.Std.Result.ok_injective h
  refine ⟨splice_len hl, cut_lt ?_ hs (by omega) hr⟩
  have h1 : 0 ≤ pos1.val := by
    split at hp
    · cases Aeneas.Std.Result.ok_injective hp
      rw [IcyPort.hcast_len_small (by omega)]
      omega
    · cases Aeneas.Std.Result.ok_injective hp
      scalar_tac
  have h2 := i32_add_ok hi
  have h3 : (1#i32 : I32).val = 1 := rfl
  omega

theorem strip_linebreaks_len {s y : Slice U8}
    (h : rmpv_misc.bstr.bstr_strip_linebreaks s = .ok y) : y.length ≤ s.length := by
  unfold rmpv_misc.bstr.bstr_strip_linebreaks at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact splice_len h
  · obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      exact splice_len h
    · cases Aeneas.Std.Result.ok_injective h
      exact Nat.le_refl _

/-- A tag set adds at most one entry. -/
theorem set_bstr_len {v v' : tags.MpTags} {key value : Slice U8}
    (hv : v.values.val.length = v.keys.val.length) (hs : v.keys.val.length < allocBound)
    (h : tags.mp_tags_set_bstr v key value = .ok v') :
    v'.keys.val.length ≤ v.keys.val.length + 1 := by
  rw [Tags.set_eq] at h
  have key : ∀ (d : Nat) (n : Usize), v.keys.val.length - n.val = d → n.val ≤ v.keys.val.length →
      (tags.mp_tags_set_bstr_loop v key value n >>= Tags.out) = .ok v' →
      v'.keys.val.length ≤ v.keys.val.length + 1 := by
    intro d
    induction d with
    | zero =>
      intro n hd hn h
      rw [Tags.last_eq (by omega)] at h
      unfold Tags.pushes at h
      obtain ⟨k, -, h⟩ := bind_eq_ok h
      obtain ⟨ks, hk, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Aeneas.Std.Result.ok_injective h
      obtain ⟨l, hl, hlv⟩ := Tags.push_eq v.keys k hs
      cases Aeneas.Std.Result.ok_injective (hk.symm.trans hl)
      simp [hlv]
    | succ d ih =>
      intro n hd hn h
      obtain ⟨n1, h1, h2⟩ := Tags.round_eq (n := n) (key := key) (value := value) (by omega) hv hs
      rw [h2] at h
      obtain ⟨c, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨x, -, h⟩ := bind_eq_ok h
        cases Aeneas.Std.Result.ok_injective h
        exact Nat.le_succ _
      · exact ih n1 (by omega) (by omega) h
  exact key _ 0#usize rfl (Nat.zero_le _) h

/-! ## The port with its rest once -/

/-- What the port does after its loop over the header lines. -/
def rest {H : Type} (hostHostInst : host.Host H) (h : H) (s : stream_h.Stream)
    (packet : Slice Std.U8) (res1 : tags.MpTags) : Result ((Option tags.MpTags) × H) := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        83#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 84#u8, 105#u8, 116#u8,
        108#u8, 101#u8, 61#u8, 39#u8
        ]))
  let head ← rmpv_stream.rmpv_misc.bstr.bstr0 s1
  let i ← rmpv_stream.rmpv_misc.bstr.bstr_find packet head
  if i >= 0#i32
  then
    let i1 ← lift (IScalar.hcast .Usize i)
    let i2 := Slice.len head
    let i3 ← lift (core.num.Usize.wrapping_add i1 i2)
    let i4 ← lift (UScalar.hcast .I32 i3)
    let packet1 ← rmpv_stream.rmpv_misc.bstr.bstr_cut packet i4
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ 39#u8, 59#u8 ]))
    let s3 ← rmpv_stream.rmpv_misc.bstr.bstr0 s2
    let «end» ← rmpv_stream.rmpv_misc.bstr.bstr_find packet1 s3
    let packet2 ←
      if «end» >= 0#i32
      then rmpv_stream.rmpv_misc.bstr.bstr_splice packet1 0#i32 «end»
      else ok packet1
    let (meta_cp, h1) ← hostHostInst.get_meta_cp h s.global
    let s4 := alloc.vec.Vec.deref meta_cp
    let (charset, h2) ←
      network.charset_guess hostHostInst h1 s.log packet2 s4 0#i32
    let b1 ← rmpv_stream.rmpv_misc.charset_conv.mp_charset_is_utf8 charset
    let conv ←
      if b1
      then ok none
      else rmpv_stream.rmpv_misc.charset_conv.mp_iconv_to_utf8 packet2 charset 0#i32
    match conv with
    | none =>
      let s5 ←
        lift (Array.to_slice
          (Array.make 9#usize [
            105#u8, 99#u8, 121#u8, 45#u8, 116#u8, 105#u8, 116#u8, 108#u8,
            101#u8
            ]))
      let s6 ← rmpv_stream.rmpv_misc.bstr.bstr0 s5
      let res2 ← tags.mp_tags_set_bstr res1 s6 packet2
      ok (some res2, h2)
    | some conv1 =>
      let s5 ←
        lift (Array.to_slice
          (Array.make 9#usize [
            105#u8, 99#u8, 121#u8, 45#u8, 116#u8, 105#u8, 116#u8, 108#u8,
            101#u8
            ]))
      let s6 ← rmpv_stream.rmpv_misc.bstr.bstr0 s5
      let s7 := alloc.vec.Vec.deref conv1
      let res2 ← tags.mp_tags_set_bstr res1 s6 s7
      ok (some res2, h2)
  else ok (some res1, h)

/-- What the port looks for before the title, and after it, and the name it
gives the title. -/
def titleHead : Slice U8 := Array.to_slice (Array.make 13#usize [
  83#u8, 116#u8, 114#u8, 101#u8, 97#u8, 109#u8, 84#u8, 105#u8, 116#u8, 108#u8, 101#u8, 61#u8, 39#u8])
def titleEnd : Slice U8 := Array.to_slice (Array.make 2#usize [ 39#u8, 59#u8 ])
def titleKey : Slice U8 := Array.to_slice (Array.make 9#usize [
  105#u8, 99#u8, 121#u8, 45#u8, 116#u8, 105#u8, 116#u8, 108#u8, 101#u8])

/-- The text the title is set to: the converted one, if there is one. -/
def titleText (s : Slice U8) : Option (alloc.vec.Vec U8) → Slice U8
  | none => s
  | some v => alloc.vec.Vec.deref v

/-- The port from the title's text on. -/
def setTitle {H : Type} (h : H) (res : tags.MpTags) (text : Slice U8) :
    Result ((Option tags.MpTags) × H) :=
  Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 titleKey) fun k =>
    Aeneas.Std.bind (tags.mp_tags_set_bstr res k text) fun r => .ok (some r, h)

/-- The port from the title found on. -/
def title {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream) (res : tags.MpTags)
    (text : Slice U8) : Result ((Option tags.MpTags) × H) :=
  Aeneas.Std.bind (inst.get_meta_cp h s.global) fun g =>
    Aeneas.Std.bind (network.charset_guess inst g.2 s.log text (alloc.vec.Vec.deref g.1) 0#i32)
      fun c => Aeneas.Std.bind (rmpv_stream.rmpv_misc.charset_conv.mp_charset_is_utf8 c.1) fun b =>
        if b = true then setTitle c.2 res text
        else Aeneas.Std.bind (rmpv_stream.rmpv_misc.charset_conv.mp_iconv_to_utf8 text c.1 0#i32)
          fun conv => setTitle c.2 res (titleText text conv)

theorem rest_eq {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream)
    (packet : Slice U8) (res : tags.MpTags) : rest inst h s packet res =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 titleHead) fun head =>
        Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_find packet head) fun i =>
          if i ≥ 0#i32 then
            Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_cut packet (UScalar.hcast .I32
                (core.num.Usize.wrapping_add (IScalar.hcast .Usize i) (Slice.len head)))) fun p1 =>
              Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr0 titleEnd) fun q =>
                Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_find p1 q) fun e =>
                  if e ≥ 0#i32 then
                    Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_splice p1 0#i32 e)
                      (title inst h s res)
                  else title inst h s res p1
          else .ok (some res, h) := by
  unfold rest
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  refine congrArg (Aeneas.Std.bind _) (funext fun head => ?_)
  refine congrArg (Aeneas.Std.bind _) (funext fun i => ?_)
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  refine congrArg (Aeneas.Std.bind _) (funext fun p1 => ?_)
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  refine congrArg (Aeneas.Std.bind _) (funext fun q => ?_)
  refine congrArg (Aeneas.Std.bind _) (funext fun e => ?_)
  by_cases he : e ≥ 0#i32
  · rw [if_pos he, if_pos he]
    refine congrArg (Aeneas.Std.bind _) (funext fun text => ?_)
    unfold title
    refine congrArg (Aeneas.Std.bind _) (funext fun g => ?_)
    refine congrArg (Aeneas.Std.bind _) (funext fun c => ?_)
    refine congrArg (Aeneas.Std.bind _) (funext fun b => ?_)
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      refine congrArg (Aeneas.Std.bind _) (funext fun conv => ?_)
      cases conv <;> exact (Aeneas.Std.bind_ok _ _).trans rfl
    · rw [if_pos rfl, if_pos rfl]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      exact (Aeneas.Std.bind_ok _ _).trans rfl
  · rw [if_neg he, if_neg he]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    unfold title
    refine congrArg (Aeneas.Std.bind _) (funext fun g => ?_)
    refine congrArg (Aeneas.Std.bind _) (funext fun c => ?_)
    refine congrArg (Aeneas.Std.bind _) (funext fun b => ?_)
    cases b
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      refine congrArg (Aeneas.Std.bind _) (funext fun conv => ?_)
      cases conv <;> exact (Aeneas.Std.bind_ok _ _).trans rfl
    · rw [if_pos rfl, if_pos rfl]
      refine (Aeneas.Std.bind_ok _ _).trans ?_
      exact (Aeneas.Std.bind_ok _ _).trans rfl

theorem loop_empty (res : tags.MpTags) (headers : Slice U8) (h : headers.length = 0) :
    network.mp_parse_icy_metadata_loop0 res headers = .ok res ∧
      network.mp_parse_icy_metadata_loop1 res headers = .ok res := by
  have hb : core.slice.Slice.is_empty headers = .ok true := by
    show Result.ok _ = _
    simpa using h
  constructor
  · rw [network.mp_parse_icy_metadata_loop0.eq_def, hb]
    exact Aeneas.Std.bind_ok _ _
  · rw [network.mp_parse_icy_metadata_loop1.eq_def, hb]
    exact Aeneas.Std.bind_ok _ _

theorem empty_eq (s : Slice U8) : core.slice.Slice.is_empty s = .ok (decide (s.length = 0)) := rfl

/-- The two bytes between a header's name and its value. -/
def colon : Slice U8 := Array.to_slice (Array.make 2#usize [ 58#u8, 32#u8 ])

theorem loop_done {α : Type} {res : tags.MpTags} {headers : Slice U8} {k : tags.MpTags → Result α}
    (h : headers.length = 0) : (network.mp_parse_icy_metadata_loop1 res headers >>= k) = k res := by
  rw [(loop_empty res headers h).2]
  exact Aeneas.Std.bind_ok _ _

/-- A round of the loop: a line taken, split, and set as a tag. -/
theorem loop_round {α : Type} {res : tags.MpTags} {headers : Slice U8} {k : tags.MpTags → Result α}
    (h : ¬ headers.length = 0) : (network.mp_parse_icy_metadata_loop1 res headers >>= k) =
      Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_getline headers) fun l =>
        Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_strip_linebreaks l.1) fun line =>
          Aeneas.Std.bind (rmpv_stream.rmpv_misc.bstr.bstr_split_tok line colon) fun y =>
            if y.1 = true then
              Aeneas.Std.bind (tags.mp_tags_set_bstr res y.2.1 y.2.2) fun res1 =>
                network.mp_parse_icy_metadata_loop1 res1 l.2 >>= k
            else network.mp_parse_icy_metadata_loop1 res l.2 >>= k := by
  rw [network.mp_parse_icy_metadata_loop1.eq_def, empty_eq, decide_eq_false h]
  refine (congrArg (Aeneas.Std.bind · k) (Aeneas.Std.bind_ok _ _)).trans ?_
  rw [if_neg Bool.false_ne_true]
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun l => ?_))
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun line => ?_))
  refine (congrArg (Aeneas.Std.bind · k) (Aeneas.Std.bind_ok _ _)).trans ?_
  refine (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind _) (funext fun y => ?_))
  obtain ⟨f, n, x⟩ := y
  cases f
  · rfl
  · exact Aeneas.Std.bind_assoc _ _ _

/-- Nothing is found in nothing. -/
theorem find_empty {s n : Slice U8} (h : s.length = 0) :
    rmpv_stream.rmpv_misc.bstr.bstr_find s n = .ok (-1)#i32 := by
  show rmpv_stream.rmpv_misc.bstr.bstr_find_loop s n 0#i32 = _
  rw [rmpv_stream.rmpv_misc.bstr.bstr_find_loop.eq_def]
  refine (Aeneas.Std.bind_ok _ _).trans (if_neg fun hlt => ?_)
  have hl : (Slice.len s).val = s.length := Loop.slice_len_val s
  have h0 : (IScalar.hcast .Usize 0#i32 : Usize).val < (Slice.len s).val := hlt
  omega

theorem port_none {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream)
    (headers packet : Slice U8) (h1 : headers.length = 0) (h2 : packet.length = 0) :
    network.mp_parse_icy_metadata inst h s headers packet = .ok (none, h) := by
  unfold network.mp_parse_icy_metadata
  rw [empty_eq, empty_eq, decide_eq_true h1, decide_eq_true h2]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  exact Aeneas.Std.bind_ok _ _

theorem port_some {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream)
    (headers packet : Slice U8) (h1 : ¬ (headers.length = 0 ∧ packet.length = 0)) :
    network.mp_parse_icy_metadata inst h s headers packet =
      (network.mp_parse_icy_metadata_loop1 ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ headers >>=
        rest inst h s packet) := by
  unfold network.mp_parse_icy_metadata
  rw [empty_eq, empty_eq]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  by_cases e : headers.length = 0
  · rw [decide_eq_true e, decide_eq_false fun e2 => h1 ⟨e, e2⟩]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    rw [(loop_empty _ headers e).1, (loop_empty _ headers e).2]
    refine (Aeneas.Std.bind_ok _ _).trans (Eq.trans ?_ (Aeneas.Std.bind_ok _ _).symm)
    unfold rest
    with_unfolding_all rfl
  · rw [decide_eq_false e, if_neg Bool.false_ne_true]
    refine (Aeneas.Std.bind_ok _ _).trans ?_
    unfold rest
    with_unfolding_all rfl

end Equiv.MetaPort
