import Equiv.SimIcySteps
import Equiv.Sink
import Equiv.SimCtr
import Equiv.SimCStr
/-!
# The memory of a function that parses an ICY stream

`mp_icy_process` hands the stream's bytes on through a callback, collects
the metadata between them in the `struct mp_icy`, and appends the text of
each piece to the struct's `packet`. `IcyRun` is its memory between two
steps: the struct (`IcyAt`), the bytes it reads, the format of the text, the
callback's memory, and what the caller may see (`HeldAt`). `IcyRun.write`,
`IcyRun.append` and `IcyRun.sink` are its three kinds of steps.
-/
namespace Equiv
open Achates

section
variable {m M M' : Mem} {i : Nat} {qh qp q q' : Ptr} {v v' : Icy}

/-! ## Loads and stores of a member -/

/-- A load of a member of the struct. -/
theorem IcyAt.load {α : Type} [CVal α] (h : IcyAt M i qh qp v) {o : Int} {x : α}
    (hf : FieldIs M (.obj i 0) o α x) (h0 : 0 ≤ o) (h1 : o ≤ 4168) :
    (Mem.load α (.obj i o)).run M = .ok (x, M) := by
  obtain ⟨q, hq, hl⟩ := hf
  rw [h.add o h0 h1] at hq
  cases hq
  exact hl

local macro "icy_step" h:ident hP:ident hf:ident : tactic => `(tactic| (
  refine IcyAt.step $h ($hP _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (IcyAt.two $h) <;>
    first
      | exact .inl $hf
      | exact .inr ⟨by decide, rfl⟩
      | exact .inr ⟨by decide, rfl, rfl, fun j _ => $hP j⟩))

theorem IcyAt.put_dataRead (h : IcyAt M i qh qp v) (x : Aeneas.Std.U64) {y : U64}
    (hy : y = ⟨x.bv⟩) : ∃ M', (Mem.store (.obj i 8) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 8, 8)] ∧ IcyAt M' i qh qp { v with dataRead := x } := by
  subst hy
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U64) 8 ⟨x.bv⟩ (by decide) (by decide) (by decide) rfl
    (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, by icy_step h hP hf⟩

theorem IcyAt.put_state (h : IcyAt M i qh qp v) (n : Nat) {y : U32}
    (hy : y = UInt.ofNat 32 n) : ∃ M', (Mem.store (.obj i 16) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 16, 4)] ∧ IcyAt M' i qh qp { v with state := n } := by
  subst hy
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U32) 16 (UInt.ofNat 32 n) (by decide) (by decide)
    (by decide) rfl (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, by icy_step h hP hf⟩

theorem IcyAt.put_pending (h : IcyAt M i qh qp v) (n : Aeneas.Std.Usize) {y : U64}
    (hy : y = UInt.ofNat 64 n.val) : ∃ M', (Mem.store (.obj i 24) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 24, 8)] ∧ IcyAt M' i qh qp { v with pending := n } := by
  subst hy
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U64) 24 (UInt.ofNat 64 n.val) (by decide) (by decide)
    (by decide) rfl (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, by icy_step h hP hf⟩

theorem IcyAt.put_pos (h : IcyAt M i qh qp v) (n : Aeneas.Std.Usize) {y : U64}
    (hy : y = UInt.ofNat 64 n.val) : ∃ M', (Mem.store (.obj i 32) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 32, 8)] ∧ IcyAt M' i qh qp { v with pos := n } := by
  subst hy
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U64) 32 (UInt.ofNat 64 n.val) (by decide) (by decide)
    (by decide) rfl (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, by icy_step h hP hf⟩

/-- `packet.len = 0`. -/
theorem IcyAt.empty_packet (h : IcyAt M i qh qp v) {y : U64} (hy : y = UInt.ofNat 64 0) :
    ∃ M', (Mem.store (.obj i 4152) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 4152, 8)] ∧ IcyAt M' i qh qp { v with packet := [] } := by
  subst hy
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U64) 4152 (UInt.ofNat 64 0) (by decide) (by decide)
    (by decide) rfl (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  obtain ⟨⟨hslot, hptr, -, hbuf, hob⟩, hfit⟩ := h.packet
  have hslot' : BstrSlot M' (.obj i 4144) := by
    obtain ⟨b, o, he, hs⟩ := hslot
    cases he
    exact ⟨_, _, rfl, (hP i).accessOk hs⟩
  have hlen : FieldIs M' (.obj i 4144) 8 U64 (UInt.ofNat 64 ([] : List Aeneas.Std.U8).length) := by
    obtain ⟨p, hp, hl⟩ := hf
    obtain ⟨b, o, he, rfl, hok⟩ := run_add_ok_obj hp
    cases he
    obtain ⟨b, o, he, hs⟩ := hslot'
    cases he
    refine ⟨.obj i 4152, ?_, hl⟩
    exact s_add (m := M') (off := 4144) (es := 1) (i := 8) (by
      unfold AccessOk at hs
      unfold AddOk
      split at hs
      · rename_i blk hb
        exact ⟨hs.1, by omega, by have := hs.2.2.1; omega⟩
      · exact hs.elim)
  have hbuf' : TaBuf M' qp [] := by
    rcases PastIn.taBuf (rs := [(.obj i 4152, 8)]) (fun j _ => hP j) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      intro b1 o1 b2 o2 h1 h2
      cases h2
      exact (hob _ _ _ _ rfl h1).symm) hbuf with h | ⟨h, hr⟩
    · exact .inl ⟨h.1, rfl⟩
    · refine .inr ⟨h, ?_⟩
      obtain ⟨b, blk, rfl, -⟩ := h
      exact Loop.region_take hr 0
  have hpk : TaBstr M' (.obj i 4144) qp [] ∧ TaFits M' qp 0 := by
    refine ⟨⟨hslot', (hP i).fieldIs (fun r hr => ?_) hptr, hlen, hbuf', hob⟩,
      PastIn.taFits (rs := [(.obj i 4152, 8)]) (fun j _ => hP j) (fun j hj => h.packet.1.lt hj) hfit⟩
    rw [List.mem_singleton.mp hr]
    exact .inr (.inl (by rw [size_ptr]; decide))
  exact ⟨M', hrun, hU, by icy_step h hP hpk⟩

/-! ## The collected metadata -/

theorem IcyAt.add_buf (h : IcyAt M i qh qp v) {k : Nat} (hk : k ≤ 4081) {y : U64}
    (hy : y = UInt.ofNat 64 k) :
    (Ptr.add (.obj i 40) 1 (UInt.toInt y)).run M = .ok (.obj i (40 + k), M) := by
  subst hy
  obtain ⟨blk, hb, hl, -, -, -, hs⟩ := h.blk
  have he : UInt.toInt (UInt.ofNat 64 k : U64) = (k : Int) := by
    show (((UInt.ofNat 64 k : U64).toNat : Nat) : Int) = k
    rw [uofNat_toNat_lt (by omega)]
  have h2 := s_add (m := M) (b := i) (off := 40) (es := 1) (i := (k : Int)) (by
    unfold AddOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hs]; omega⟩)
  rw [he]
  simpa using h2

/-- The bytes `a` to `a + t` of `s` copied into the metadata at `k`. -/
theorem IcyAt.copy (h : IcyAt M i qh qp v) {s : List Aeneas.Std.U8} {b : Nat} {o : Int}
    (hs : Region M (.obj b o) s) (hb : i ≠ b) {k a t : Nat} (hk : k + t ≤ 4081)
    (ha : a + t ≤ s.length) {n : U64} (hn : n = UInt.ofNat 64 t) :
    ∃ M', (Libc.memcpy (.obj i (40 + k)) (.obj b (o + a)) n).run M =
        .ok (.obj i (40 + k), M') ∧ UnchangedIn M M' [(.obj i 40, 4081)] ∧
      IcyAt M' i qh qp { v with buf := v.buf.setSlice! k (s.slice a (a + t)) } := by
  subst hn
  have hnt : (UInt.ofNat 64 t : U64).toNat = t := uofNat_toNat_lt (by omega)
  obtain ⟨hreg, hlen⟩ := h.buf
  have hsrc : AccessOk M b (o + a) t 1 false := by
    have := LocalCStr.access_of_region (Loop.region_drop hs a (by omega)) (n := t) (by rw [List.length_drop]; omega)
    exact this
  have hdst : ∀ w, AccessOk M i (40 + k) t 1 w := by
    intro w
    obtain ⟨blk, hb, hl, -, hr, -, hz⟩ := h.blk
    unfold AccessOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hz]; omega, fun _ => hr, .inl (Nat.le_refl _)⟩
  refine ⟨wr M i (40 + k) (bytesAt M b (o + a) t), ?_, ?_, ?_⟩
  · rw [run_memcpy_if, hnt, if_pos (hdst _), if_pos hsrc, if_neg (fun h => hb h.1), if_pos (hdst _)]
  · refine unchangedIn_wr (unchangedIn_refl _ _) (List.mem_singleton.mpr rfl) (by omega) ?_
    rw [size_bytesAt hsrc]
    omega
  · have hU : UnchangedIn M (wr M i (40 + k) (bytesAt M b (o + a) t)) [(.obj i 40, 4081)] := by
      refine unchangedIn_wr (unchangedIn_refl _ _) (List.mem_singleton.mpr rfl) (by omega) ?_
      rw [size_bytesAt hsrc]
      omega
    have hP := fun j => PastIn.of_unchangedIn hU j
    have hr := region_wr_copy hreg hs (o := 40 + k) rfl (os := o + a) (n := t) (i := a) (j := a + t)
      rfl (by omega) ha (by omega) (by omega)
    have hf := And.intro hr (show (v.buf.setSlice! k (s.slice a (a + t))).length = 4081 by
      rw [List.length_setSlice!]; exact hlen)
    icy_step h hP hf

/-- `buf[k] = 0`. -/
theorem IcyAt.end_buf (h : IcyAt M i qh qp v) {k : Nat} (hk : k < 4081) {y : I8}
    (hy : CVal.encode y = #[byte 0#u8]) (hn : CVal.noBytes y = none) :
    ∃ M', (Mem.store (.obj i (40 + k)) y).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 40, 4081)] ∧
      IcyAt M' i qh qp { v with buf := v.buf.set k 0#u8 } := by
  obtain ⟨hreg, hlen⟩ := h.buf
  have hdst : AccessOk M i (40 + k) 1 1 true := by
    obtain ⟨blk, hb, hl, -, hr, -, hz⟩ := h.blk
    unfold AccessOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hz]; omega, fun _ => hr, .inl (Nat.le_refl _)⟩
  have hU : UnchangedIn M (wr M i (40 + k) #[byte 0#u8]) [(.obj i 40, 4081)] := by
    refine unchangedIn_wr (unchangedIn_refl _ _) (List.mem_singleton.mpr rfl) (by omega) ?_
    simp only [List.size_toArray, List.length_cons, List.length_nil]
    omega
  refine ⟨_, by rw [run_store_if _ _ _ _ hn, hy]; exact if_pos hdst, hU, ?_⟩
  have hP := fun j => PastIn.of_unchangedIn hU j
  have hr := region_wr_in (ds := [0#u8]) (o := 40 + k) k hreg rfl (by simp only [List.length_singleton]; omega)
  have hf := And.intro hr (show (v.buf.setSlice! k [0#u8]).length = 4081 by
    rw [List.length_setSlice!]; exact hlen)
  rw [setSlice_one _ _ _ (by omega)] at hf
  icy_step h hP hf

/-! ## Appends -/

/-- An append to the packet. -/
theorem IcyAt.grow_packet {s : List Aeneas.Std.U8} (h : IcyAt M i qh qp v)
    (hg : TaGrown M M' (.obj i 4144) qp) (hb : TaBstr M' (.obj i 4144) q' s)
    (hf : TaFits M' q' 0) (hq : TaFresh M qp q') :
    IcyAt M' i qh q' { v with packet := s } := by
  have hne : parentOf qp ≠ some i := by
    intro he
    cases qp with
    | obj qb qo => cases he; exact h.packet.1.2.2.2.2 _ _ _ _ rfl rfl rfl
    | _ => cases he
  have h2 : OtherBlock qh q' := by
    rcases hq with rfl | hq
    · exact h.two
    · rintro b o b' o' rfl h1 rfl
      have := hq _ _ h1
      have := h.headers.1.lt (j := b) rfl
      omega
  refine h.step (PastIn.of_taGrown hg hne) (.inr ⟨by decide, rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl, rfl, fun j hj => PastIn.of_taGrown hg fun he => ?_⟩)
    (.inl ⟨hb, hf⟩) (.inr ⟨.inl (by decide), rfl⟩) h2
  cases qh with
  | obj qb qo =>
    cases qp with
    | obj pb po => cases he; cases hj; exact h.two _ _ _ _ rfl rfl rfl
    | _ => cases he
  | _ => cases hj

end

/-! ## The text of a piece of metadata -/

theorem Contract.Spelled.no_args {m M : Mem} {f t : List Aeneas.Std.U8}
    (h : Contract.Spelled m f [] t) : Contract.Spelled M f [] t := by
  generalize ha : ([] : List VArg) = a at h
  induction h with
  | nil => exact .nil
  | plain h0 hc _ ih => exact .plain h0 hc (ih ha)
  | str _ _ _ => cases ha
  | prec _ _ _ _ _ => cases ha

theorem take_to_nul {l : List Aeneas.Std.U8} (h : (Loop.cnt l).length < l.length) :
    l.take ((Loop.cnt l).length + 1) = Loop.cnt l ++ [0#u8] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Loop.cnt_end l h, Option.toList_some]
  congr 1
  conv => lhs; arg 2; rw [Loop.cnt_split l]
  exact List.take_left' rfl

/-- Bytes with a NUL among them, as a C string. -/
theorem region_to_nul {m : Mem} {p : Ptr} {l : List Aeneas.Std.U8} (h : Region m p l)
    (hl : (Loop.cnt l).length < l.length) : Region m p (Loop.cnt l ++ [0#u8]) := by
  obtain ⟨b, o, blk, rfl, hr⟩ := id h
  rw [← take_to_nul hl]
  exact Loop.region_take h _

theorem cnt_append_nul (s : List Aeneas.Std.U8) : Loop.cnt (s ++ [0#u8]) = Loop.cnt s := by
  unfold Loop.cnt
  induction s with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons, ih]

theorem cnt_set_le {l : List Aeneas.Std.U8} {k : Nat} (h : k < l.length) :
    (Loop.cnt (l.set k 0#u8)).length ≤ k := by
  by_contra hc
  have hc' : k < (Loop.cnt (l.set k 0#u8)).length := Nat.lt_of_not_le hc
  have h1 := Loop.cnt_get (l.set k 0#u8) k hc'
  rw [List.getElem_set_self] at h1
  exact Loop.cnt_nz _ _ (List.getElem_mem hc') (by rw [← h1]; exact Loop.toU8_zero)

/-- A C string up to its first NUL. -/
theorem isCStr_cnt {m : Mem} {p : Ptr} {s : List Aeneas.Std.U8}
    (h : Region m p (s ++ [0#u8])) : Region m p (Loop.cnt s ++ [0#u8]) := by
  have h1 := region_to_nul h (by
    rw [cnt_append_nul, List.length_append]
    have := Loop.cnt_length_le s
    simp only [List.length_singleton]
    omega)
  rwa [cnt_append_nul] at h1

theorem cut_whole_cnt (s : List Aeneas.Std.U8) : cut s s.length = Loop.cnt s := by
  unfold cut Loop.cnt
  rw [List.take_length]

/-- The one argument of a `%s` is a string in the block of the `struct bstr`
that takes the text, before it: the append leaves it what it was. -/
theorem stay_member {i : Nat} {o o' : Int} {q : Ptr} {ty : String} {f t : List Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} (hf : sf.val = 37#u8 :: 115#u8 :: f)
    (ho : o' + t.length + 1 ≤ o) (hq : parentOf q ≠ some i) :
    Printf.ArgsStay Printf.Contract.textRel (.obj i o) q sf [.ptr ty (.obj i o')] t := by
  rintro m M ⟨fr, -, -, hg⟩ ⟨hsp, hl⟩
  refine ⟨?_, hl⟩
  rw [hf] at hsp ⊢
  cases hsp with
  | plain _ hc _ => exact absurd rfl hc
  | @str _ _ s _ _ t' hp hr =>
    have h1 := isCStr_cnt hp
    have h2 : (Loop.cnt s.val).length ≤ s.val.length := Loop.cnt_length_le _
    have hc : cut s.val s.length = Loop.cnt s.val := cut_whole_cnt _
    let s' : Aeneas.Std.Slice Aeneas.Std.U8 := .from (Loop.cnt s.val) (Nat.le_trans h2 s.property)
    have hs' : s'.val = Loop.cnt s.val := Aeneas.Std.Slice.from_val ..
    have hc' : cut s'.val s'.length = cut s.val s.length := by
      rw [hc, show s'.length = s'.val.length from rfl, cut_whole_cnt, hs', cnt_cnt]
    rw [← hc']
    refine .str (s := s') ?_ hr.no_args
    unfold IsCStr
    rw [hs']
    rw [hc] at ho
    have hlt : i < m.blocks.size := by
      obtain ⟨b, o, blk, he, hb, -⟩ := h1
      cases he
      exact (Array.getElem?_eq_some_iff.mp hb).1
    refine (PastIn.of_taGrown hg hq).region (fun r hr => ?_) (M := framed m fr) (by
      obtain ⟨b, o, blk, he, hb, hr⟩ := h1
      cases he
      exact ⟨_, _, blk, rfl, (framed_old hlt).trans hb, hr⟩)
    rw [List.mem_singleton.mp hr]
    refine .inr (.inl ?_)
    simp only [List.length_append, List.length_singleton] at ho ⊢
    omega

/-- `%s` and a plain byte, on the C string at the start of `buf`. -/
theorem spelled_line {m : Mem} {ty : String} {p : Ptr} {buf : List Aeneas.Std.U8} {k : Nat}
    {c : Aeneas.Std.U8} (hk : k < buf.length)
    (hu : (Loop.cnt (buf.set k 0#u8)).length ≤ Aeneas.Std.Usize.max) (h : Region m p (buf.set k 0#u8)) (h0 : c ≠ 0#u8)
    (hc : c ≠ 37#u8) : (Loop.cnt (buf.set k 0#u8)).length ≤ k ∧
      Contract.Spelled m [37#u8, 115#u8, c] [.ptr ty p] (Loop.cnt (buf.set k 0#u8) ++ [c]) := by
  have hle := cnt_set_le hk
  have hlen : (buf.set k 0#u8).length = buf.length := List.length_set ..
  refine ⟨hle, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Aeneas.Std.Slice Aeneas.Std.U8, s.val = Loop.cnt (buf.set k 0#u8) :=
    ⟨.from _ hu, Aeneas.Std.Slice.from_val ..⟩
  have h1 := Contract.Spelled.str (ty := ty) (s := s) (f := [c]) (a := []) (t := [c]) (m := m)
    (p := p) (by unfold IsCStr; rw [hs]; exact region_to_nul h (by omega)) (.plain h0 hc .nil)
  rwa [show s.length = s.val.length from rfl, cut_whole_cnt, hs, cnt_cnt] at h1

/-! ## The memory between two steps -/

theorem OtherBlock.apartAt {p q : Ptr} (h : OtherBlock p q) {n k : Nat} : ApartAt p n q k := by
  unfold ApartAt
  split
  · exact .inl (h _ _ _ _ rfl rfl)
  · trivial

/-- What `mp_icy_process` may write of the struct: all but `metaint` and
`headers`. -/
def icyOut (i : Nat) : List (Ptr × Nat) := [(.obj i 8, 4113), (.obj i 4144, 17)]

/-- What the function reads is apart from the struct and its packet: the
stream's bytes at `buf`, the format at `fmt`, and the callback's memory
`rs`, which is apart from all else too. -/
structure IcyApart (m : Mem) (i : Nat) (qh qp buf fmt : Ptr) (rs : List (Ptr × Nat)) : Prop where
  old : ∀ p, (p = buf ∨ p = fmt ∨ ∃ r ∈ rs, p = r.1) → InMem m p ∧ OtherBlock (.obj i 0) p ∧
    OtherBlock qp p
  sink : ∀ r ∈ rs, OtherBlock r.1 buf ∧ OtherBlock r.1 fmt ∧ OtherBlock r.1 qh

/-- The memory `M` between two steps of the function called at `m`: the
struct holds `v` and its packet is at `q`, the bytes `data` and the format
`sf` are where they were, and the callback's memory holds `c`. -/
structure IcyRun {C : Type} (rel : Mem → C → Prop) (rs : List (Ptr × Nat)) (m : Mem) (i : Nat)
    (qh qp buf fmt : Ptr) (data sf : List Aeneas.Std.U8) (q : Ptr) (M : Mem) (v : Icy) (c : C) :
    Prop where
  held : HeldAt m 0 (rs ++ icyOut i) [qp] M
  fresh : TaFresh m qp q
  icy : IcyAt M i qh q v
  data : Region M buf data
  fmt : Region M fmt sf
  rel : rel M c

section
variable {C : Type} {rel : Mem → C → Prop} {rs : List (Ptr × Nat)} {m M M' : Mem} {i : Nat}
  {qh qp buf fmt q q' : Ptr} {data sf : List Aeneas.Std.U8} {v v' : Icy} {c c' : C}

theorem OtherBlock.fresh {p : Ptr} (h : OtherBlock qp p) (hp : InMem m p) (hq : TaFresh m qp q) :
    OtherBlock q p := by
  rcases hq with rfl | hq
  · exact h
  · rintro b o b' o' h1 h2 rfl
    have := hq _ _ h1
    have := hp _ _ h2
    omega

/-- A step that keeps every block but the struct's and the packet's keeps
what the function reads and the callback's memory. -/
theorem IcyRun.keep {call : Ptr → Ptr → U64 → Achates.M Unit}
    {put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C} {ctx : Ptr} {n : Nat}
    (h : IcyRun rel rs m i qh qp buf fmt data sf q M v c) (ha : IcyApart m i qh qp buf fmt rs)
    (hs : Sink call put rel ctx n rs)
    (hP : ∀ j, j ≠ i → parentOf q ≠ some j → PastIn [] j M M') :
    Region M' buf data ∧ Region M' fmt sf ∧ rel M' c := by
  have hk : ∀ p, (p = buf ∨ p = fmt ∨ ∃ r ∈ rs, p = r.1) → ∀ j, parentOf p = some j →
      PastIn [] j M M' := by
    intro p hp j hj
    obtain ⟨hin, h1, h3⟩ := ha.old p hp
    cases p with
    | obj b o =>
      cases hj
      refine hP _ (fun he => h1 _ _ _ _ rfl rfl he.symm) fun he => ?_
      cases q with
      | obj qb qo => cases he; exact h3.fresh hin h.fresh _ _ _ _ rfl rfl rfl
      | _ => cases he
    | _ => cases hj
  have hr : ∀ {p l}, (p = buf ∨ p = fmt ∨ ∃ r ∈ rs, p = r.1) → Region M p l → Region M' p l := by
    intro p l hp hr
    obtain ⟨b, o, blk, rfl, hh⟩ := id hr
    exact (hk _ hp b rfl).region (fun _ h => nomatch h) hr
  exact ⟨hr (.inl rfl) h.data, hr (.inr (.inl rfl)) h.fmt,
    hs.keeps (fun r hm j hj => hk _ (.inr (.inr ⟨r, hm, rfl⟩)) j hj) h.rel⟩

/-- A store into the struct. -/
theorem IcyRun.write {call : Ptr → Ptr → U64 → Achates.M Unit}
    {put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C} {ctx : Ptr} {n : Nat}
    (h : IcyRun rel rs m i qh qp buf fmt data sf q M v c) (ha : IcyApart m i qh qp buf fmt rs)
    (hs : Sink call put rel ctx n rs) {o : Int} {k : Nat}
    (hU : UnchangedIn M M' [(.obj i o, k)]) (hI : IcyAt M' i qh q v')
    (ho : (8 ≤ o ∧ o + k ≤ 4121) ∨ (4144 ≤ o ∧ o + k ≤ 4161)) :
    IcyRun rel rs m i qh qp buf fmt data sf q M' v' c := by
  obtain ⟨h1, h2, h3⟩ := h.keep ha hs fun j hj _ =>
    (PastIn.of_unchangedIn hU j).other fun r hr b o' he => by
      rw [List.mem_singleton.mp hr] at he
      cases he
      exact fun h => hj h.symm
  refine ⟨h.held.write hU fun j _ => ?_, h.fresh, hI, h1, h2, h3⟩
  rcases ho with ho | ho
  · exact within_member (o' := 8) (k' := 4113) (by simp [icyOut]) ho.1 (by omega) j
  · exact within_member (o' := 4144) (k' := 17) (by simp [icyOut]) ho.1 (by omega) j

/-- An append to the packet. -/
theorem IcyRun.append {call : Ptr → Ptr → U64 → Achates.M Unit}
    {put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C} {ctx : Ptr} {n : Nat}
    (h : IcyRun rel rs m i qh qp buf fmt data sf q M v c) (ha : IcyApart m i qh qp buf fmt rs)
    (hs : Sink call put rel ctx n rs) {s : List Aeneas.Std.U8}
    (hg : TaGrown M M' (.obj i 4144) q) (hb : TaBstr M' (.obj i 4144) q' s)
    (hf : TaFits M' q' 0) (hq : TaFresh M q q') :
    IcyRun rel rs m i qh qp buf fmt data sf q' M' { v with packet := s } c := by
  obtain ⟨h1, h2, h3⟩ := h.keep ha hs fun j hj hne =>
    (PastIn.of_taGrown hg hne).other fun r hr b o' he => by
      rw [List.mem_singleton.mp hr] at he
      cases he
      exact fun h => hj h.symm
  refine ⟨h.held.grow hg ?_ fun j _ => ?_, ?_, h.icy.grow_packet hg hb hf hq, h1, h2, h3⟩
  · rcases h.fresh with rfl | hf
    · exact .inl (List.mem_singleton.mpr rfl)
    · refine .inr fun j hj => ?_
      cases q with
      | obj qb qo => cases hj; exact hf _ _ rfl
      | _ => cases hj
  · exact within_member (o' := 4144) (k' := 17) (by simp [icyOut]) (by omega) (by omega) j
  · rcases hq with rfl | hq
    · exact h.fresh
    · refine .inr fun b o hb => ?_
      have := hq _ _ hb
      have := h.held.size
      omega

/-- A call of the callback, on bytes of `data`. -/
theorem IcyRun.sink {call : Ptr → Ptr → U64 → Achates.M Unit}
    {put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C} {ctx : Ptr} {n : Nat}
    (h : IcyRun rel rs m i qh qp buf fmt data sf q M v c) (ha : IcyApart m i qh qp buf fmt rs)
    (hs : Sink call put rel ctx n rs) {b : Nat} {o : Int} {a t : Nat} (hb : buf = .obj b o)
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hv : s.val = data.slice a (a + t))
    (ht : a + t ≤ data.length) (hn : t ≤ n) :
    ∃ c' M', put c s = .ok c' ∧
      (call ctx (.obj b (o + a)) (UInt.ofNat 64 t)).run M = .ok ((), M') ∧
      IcyRun rel rs m i qh qp buf fmt data sf q M' v c' := by
  subst hb
  have hl : s.length = t := by
    show s.val.length = t
    rw [hv, List.slice_length]
    omega
  have hr : Region M (.obj b (o + a)) s.val := by
    have h1 := Loop.region_take (Loop.region_drop h.data a (by omega)) t
    rw [hv]
    have : data.slice a (a + t) = (data.drop a).take t := by
      unfold List.slice
      rw [show a + t - a = t by omega]
    rwa [this]
  obtain ⟨c', M', hput, hrun, hU, hrel⟩ := hs.call h.rel hr
    (fun r hr => by
      have := (ha.sink r hr).1
      intro b1 o1 b2 o2 h1 h2
      cases h2
      exact this _ _ _ _ h1 rfl) (by omega)
  rw [hl] at hrun
  have hP := fun j => PastIn.of_unchangedIn hU j
  have hold := fun r (hr : r ∈ rs) => ha.old r.1 (.inr (.inr ⟨r, hr, rfl⟩))
  refine ⟨c', M', hput, hrun, h.held.write hU (fun j _ x hx r hr => hx r (List.mem_append_left _ hr)),
    h.fresh, h.icy.past (rs := rs) (fun j _ => hP j) (fun r hr => ⟨(hold r hr).2.1,
      fun b1 o1 b2 o2 h1 h2 => ((ha.sink r hr).2.2 _ _ _ _ h2 h1).symm, (hold r hr).2.2.fresh (hold r hr).1 h.fresh⟩), ?_, ?_, hrel⟩
  · refine Printf.region_past hU (fun r hr => ?_) h.data
    exact OtherBlock.apartAt fun b1 o1 b2 o2 h1 h2 => ((ha.sink r hr).1 _ _ _ _ h2 h1).symm
  · refine Printf.region_past hU (fun r hr => ?_) h.fmt
    exact OtherBlock.apartAt fun b1 o1 b2 o2 h1 h2 => ((ha.sink r hr).2.1 _ _ _ _ h2 h1).symm

/-- The memory at the call. -/
theorem IcyRun.start (h : IcyAt m i qh qp v) (hd : Region m buf data) (hf : Region m fmt sf)
    (hr : rel m c) : IcyRun rel rs m i qh qp buf fmt data sf qp m v c :=
  ⟨HeldAt.unchanged ⟨Nat.le_refl _, fun j hj => Array.getElem?_eq_getElem hj,
      fun j hj hj' => absurd hj (by omega)⟩ fun q hq => by
        cases List.mem_singleton.mp hq
        exact ⟨_, _, h.packet.1⟩,
    .inl rfl, h, hd, hf, hr⟩

theorem IcyApart.of_sink {init : Achates.M Unit} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IcyAt m i qh qp v) (hs : StaticsReady init m) (hi : NotStatic init (.obj i 0))
    (hp : NotStatic init qp) (hd : Region m buf data) (h1 : OtherBlock (.obj i 0) buf)
    (h2 : OtherBlock qp buf) (hf : ∀ m, StaticsReady init m → IsCStr m fmt s)
    (ha : SinkApart init m rs [.obj i 0, qh, qp, buf]) : IcyApart m i qh qp buf fmt rs := by
  have hin : ∀ {p l}, Region m p l → InMem m p := by
    rintro p l ⟨b, o, blk, rfl, hb, -⟩ b' o' he
    cases he
    exact (Array.getElem?_eq_some_iff.mp hb).1
  have hsym : ∀ {p q}, OtherBlock p q → OtherBlock q p := fun h _ _ _ _ h1 h2 =>
    (h _ _ _ _ h2 h1).symm
  refine ⟨?_, fun r hr => ?_⟩
  · rintro p (rfl | rfl | ⟨r, hr, rfl⟩)
    · exact ⟨hin hd, h1, h2⟩
    · exact ⟨hin (hf m hs), hi.other_cstr hs hf, hp.other_cstr hs hf⟩
    · obtain ⟨h3, -, h4⟩ := ha r hr
      exact ⟨h3, hsym (h4 _ (by simp)), hsym (h4 _ (by simp))⟩
  · obtain ⟨-, h3, h4⟩ := ha r hr
    exact ⟨h4 _ (by simp), h3.other_cstr hs hf, h4 _ (by simp)⟩

/-- A pointer into the stream's bytes. -/
theorem IcyRun.add_data {b : Nat} {o : Int}
    (h : IcyRun rel rs m i qh qp (.obj b o) fmt data sf q M v c) {a : Nat} (ha : a ≤ data.length)
    (hw : a < 2 ^ 64) : (Ptr.add (.obj b o) 1 (UInt.toInt (UInt.ofNat 64 a : U64))).run M =
      .ok (.obj b (o + a), M) := by
  have he : UInt.toInt (UInt.ofNat 64 a : U64) = (a : Int) := by
    show (((UInt.ofNat 64 a : U64).toNat : Nat) : Int) = a
    rw [uofNat_toNat_lt hw]
  rw [he]
  exact s_add_frame h.data (fun _ _ => rfl) (Int.mul_one _) (by omega) (by omega)

/-- `buf[a]`. -/
theorem IcyRun.load_data {b : Nat} {o : Int}
    (h : IcyRun rel rs m i qh qp (.obj b o) fmt data sf q M v c) {a : Nat} (ha : a < data.length) :
    (Mem.load I8 (.obj b (o + a))).run M = .ok (⟨data[a].bv⟩, M) := by
  have h1 := s_load_i8_frame h.data (fun _ _ => rfl) (o' := o + a) (by omega) (by omega)
  rw [h1]
  congr 4
  simp

/-- The text of the collected metadata put into the packet, which was
emptied. -/
theorem IcyRun.text {call : Ptr → Ptr → U64 → Achates.M Unit}
    {put : C → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result C} {ctx : Ptr} {n : Nat}
    {f : Nat → Ptr → Ptr → Ptr → List VArg → Achates.M I32} (a1 a2 a3 a4 : Ptr)
    {vsn : Ptr → U64 → Ptr → Ptr → Achates.M I32}
    (hf : ∀ fuel, f fuel = Printf.asprintfC (Printf.vasprintfC (Printf.resizeC a1 a2 a3 a4) vsn))
    (contract : Printf.Contract.vsnprintfText vsn) (contract_va : Contract.vaKept vsn)
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hsf : s.val = [37#u8, 115#u8, 10#u8])
    (h : IcyRun rel rs m i qh qp buf fmt data (s.val ++ [⟨0⟩]) q M v c)
    (ha : IcyApart m i qh qp buf fmt rs) (hs : Sink call put rel ctx n rs)
    {l : List Aeneas.Std.U8} {k : Nat} (hb : v.buf = l.set k 0#u8) (hk : k < 4081)
    (hp : v.packet = []) :
    Equal (fun _ M' (_ : Unit) => ∃ q', IcyRun rel rs m i qh qp buf fmt data (s.val ++ [⟨0⟩]) q' M'
        { v with packet := Loop.cnt v.buf ++ [10#u8] } c)
      (fun fuel => f fuel (.obj i 0) (.obj i 4144) fmt [.ptr "char" (.obj i 40)]) M (.ok ()) := by
  have hl : l.length = 4081 := by
    have := h.icy.buf.2
    rwa [hb, List.length_set] at this
  have hreg := h.icy.buf.1
  rw [hb] at hreg
  have hmax := usize_max_ge
  have hle : (Loop.cnt (l.set k 0#u8)).length ≤ k := cnt_set_le (by omega)
  obtain ⟨-, htext⟩ := spelled_line (ty := "char") (c := 10#u8) (by omega) (by omega) hreg
    (by decide) (by decide)
  have hlen : (Loop.cnt (l.set k 0#u8) ++ [10#u8]).length ≤ 4081 := by
    rw [List.length_append, List.length_singleton]
    omega
  have hne : parentOf q ≠ some i := by
    intro he
    cases q with
    | obj qb qo => cases he; exact h.icy.packet.1.2.2.2.2 _ _ _ _ rfl rfl rfl
    | _ => cases he
  have h_pk := h.icy.packet
  rw [hp] at h_pk
  obtain ⟨n0, hn0⟩ := Printf.append_text_stay a1 a2 a3 a4 hf contract contract_va h.icy.parent
    h_pk.1 (sf := s) h.fmt (by rw [hsf]; exact htext)
    ⟨((ha.old _ (.inr (.inl rfl))).2.1).offset,
      (ha.old _ (.inr (.inl rfl))).2.2.fresh (ha.old _ (.inr (.inl rfl))).1 h.fresh⟩
    (stay_member hsf (by omega) hne) h_pk.2 (by
      unfold TaRoom allocBound
      rw [List.nil_append]
      omega)
  refine ⟨n0, fun fuel hn => agree_mono (hn0 fuel hn) ?_⟩
  rintro _ M' _ ⟨hg, q', hb', hf', hq'⟩
  rw [List.nil_append] at hb' hf'
  rw [← hb] at hb'
  refine ⟨q', h.append ha hs hg hb' (fun b blk he hbk => ?_) hq'⟩
  have := hf' b blk he hbk
  unfold allocBound at this ⊢
  omega

end

/-! ## `size_t` arithmetic of numbers below 2^64 -/

theorem u64_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (UInt.ofNat 64 a : U64) < UInt.ofNat 64 b ↔ a < b := by
  show (UInt.ofNat 64 a : U64).toNat < (UInt.ofNat 64 b : U64).toNat ↔ _
  rw [uofNat_toNat_lt ha, uofNat_toNat_lt hb]

theorem u64_sub {a b : Nat} (h : b ≤ a) :
    (UInt.ofNat 64 a - UInt.ofNat 64 b : U64) = UInt.ofNat 64 (a - b) := by
  refine congrArg UInt.mk (BitVec.eq_of_toNat_eq ?_)
  show (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem u64_add (a b : Nat) :
    (UInt.ofNat 64 a + UInt.ofNat 64 b : U64) = UInt.ofNat 64 (a + b) :=
  congrArg UInt.mk (BitVec.ofNat_add ..).symm

/-- `MPMIN` of a number and a `size_t`. -/
theorem u64_min {a : Nat} (ha : a < 2 ^ 64) (x : U64) :
    (if decide ((UInt.ofNat 64 a : U64) > x) = true then x else UInt.ofNat 64 a) =
      UInt.ofNat 64 (min a x.toNat) := by
  have hx : x = UInt.ofNat 64 x.toNat := congrArg UInt.mk (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt x.bv.isLt).symm))
  by_cases h : x.toNat < a
  · have h1 : (UInt.ofNat 64 a : U64) > x := by
      show x.toNat < (UInt.ofNat 64 a : U64).toNat
      rwa [uofNat_toNat_lt ha]
    rw [if_pos (decide_eq_true h1), Nat.min_eq_right (Nat.le_of_lt h)]
    exact hx
  · have h1 : ¬ (UInt.ofNat 64 a : U64) > x := by
      show ¬ x.toNat < (UInt.ofNat 64 a : U64).toNat
      rwa [uofNat_toNat_lt ha]
    rw [if_neg (fun hd => h1 (of_decide_eq_true hd)), Nat.min_eq_left (Nat.le_of_not_lt h)]

/-- `if (!c)` of a byte read as `char` and kept as `unsigned char`. -/
theorem uchar_zero {x : Aeneas.Std.U8}
    (h : (UInt.toS 32 (SInt.toU 8 (⟨x.bv⟩ : I8)) == (0 : I32)) = true) : x = 0#u8 := by
  have h1 : ∀ b : BitVec 8, (UInt.toS 32 (SInt.toU 8 (⟨b⟩ : I8)) == (0 : I32)) = true → b = 0#8 := by
    decide
  have := h1 x.bv h
  cases x
  exact congrArg Aeneas.Std.UScalar.mk this

/-- `c * 16` of such a byte. -/
theorem uchar_mul16 (x : Aeneas.Std.U8) :
    (UInt.toU 64 (SInt.toU 8 (⟨x.bv⟩ : I8)) * SInt.toU 64 (16 : I32) : U64) =
      UInt.ofNat 64 (x.val * 16) := by
  have h1 : ∀ b : BitVec 8, (UInt.toU 64 (SInt.toU 8 (⟨b⟩ : I8)) * SInt.toU 64 (16 : I32) : U64) =
      UInt.ofNat 64 (b.toNat * 16) := by
    decide
  exact h1 x.bv

end Equiv
