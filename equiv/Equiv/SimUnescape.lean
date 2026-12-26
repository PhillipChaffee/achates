import Equiv.EscapePort
import Equiv.SimEscape
import Equiv.SimFill

/-!
# The escapes of a string, taken off a `bstr` into a talloc buffer

`mp_append_escaped_string (talloc_ctx, dst, src)` appends the string at the
start of `*src`, up to its closing quote, to the buffer of `*dst` with its
escapes read, and moves `*src` to the quote. The work is done by a function
that has no port of its own (`mp_append_escaped_string_noalloc`): a loop
over a local copy of the `bstr`, which calls `mp_parse_escape` at each
backslash. That call grows the caller's buffer and moves the local copy.

The world is `Regrow` (`Equiv/SimRegrow.lean`) in both functions.
-/

namespace Equiv
open Achates


/-! ## Escapes ahead -/

/-- The string `t` has an escape (a backslash) before its first quote. -/
def EscapeFirst (t : List Aeneas.Std.U8) : Prop :=
  ∃ k, ∃ h : k < t.length, t[k] = 92#u8 ∧ ∀ j (hj : j < k), t[j] ≠ 34#u8

/-- What the loop knows of the buffer `q` at byte `n` of the string `t`: it
is no NULL, or an escape, which appends to it, is still ahead. -/
def Held (q : Ptr) (t : List Aeneas.Std.U8) (n : Nat) : Prop :=
  q ≠ .null ∨ EscapeFirst t ∧ ∀ j (h : j < t.length), j < n → t[j] ≠ 92#u8

theorem held_start {q : Ptr} {t : List Aeneas.Std.U8} (h : q ≠ .null ∨ EscapeFirst t) :
    Held q t 0 := h.imp_right fun h => ⟨h, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Held.next {q : Ptr} {t : List Aeneas.Std.U8} {n : Nat} (h : Held q t n)
    (hn : n < t.length) (hb : t[n] ≠ 92#u8) : Held q t (n + 1) := by
  refine h.imp_right fun ⟨h1, h2⟩ => ⟨h1, fun j hj hlt => ?_⟩
  by_cases he : j = n
  · subst he
    exact hb
  · exact h2 j hj (by omega)

/-- At the string's end the buffer is no NULL. -/
theorem Held.stop {q : Ptr} {t : List Aeneas.Std.U8} {n : Nat} (h : Held q t n)
    (hn : t.length ≤ n ∨ ∃ hi : n < t.length, t[n] = 34#u8) : q ≠ .null := by
  refine h.resolve_right fun ⟨⟨k, hk, hb, hq⟩, h2⟩ => ?_
  have hnk : n ≤ k := Nat.le_of_not_lt fun hlt => h2 k hk hlt hb
  rcases hn with hn | ⟨hi, hn⟩
  · omega
  · rcases Nat.lt_or_eq_of_le hnk with hlt | rfl
    · exact hq n hlt hn
    · rw [hb] at hn
      exact absurd hn (by decide)

theorem taBuf_ne_null {m : Mem} {q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf m q v)
    (hv : 0 < v.length) : q ≠ .null := by
  rintro rfl
  rcases h with ⟨-, rfl⟩ | ⟨⟨_, _, h, -⟩, -⟩
  · exact absurd hv (Nat.lt_irrefl 0)
  · cases h

/-- `q == NULL` for a buffer. -/
theorem run_isNull_buf {m : Mem} {q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf m q v) :
    (Ptr.isNull q).run m = .ok (q == .null, m) := by
  rcases h with ⟨rfl, -⟩ | ⟨⟨b, blk, rfl, hb, hl, -⟩, -⟩
  · rfl
  · unfold Ptr.isNull
    simp only [StateT.run_bind, run_live hb hl, Equiv.except_bind_ok]
    rfl

/-- The port's append of a vector's bytes to an empty one. -/
theorem xappend_new {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TaRoom w.val) :
    rmpv_misc.bstr.bstr_xappend (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) w.slice = .ok w := by
  have hw : w.val.length < 2 ^ 21 := h
  obtain ⟨y, hy, hv⟩ := xappend_ok (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) w.slice (by
    show 0 + w.val.length + 1 < 2 ^ 22
    omega)
  rw [hy, Aeneas.Std.alloc.vec.Vec.ext y w hv]

/-- The port's cursor as C's `int`. -/
theorem cursor_i32 {c : I32} {u : Aeneas.Std.Usize} (h0 : 0 ≤ SInt.toInt c)
    (h : u.val = (SInt.toInt c).toNat) : Aeneas.Std.UScalar.hcast .I32 u = i32 c := by
  apply Aeneas.Std.IScalar.eq_of_val_eq
  have hc := c.bv.toInt_lt
  have h1 : (i32 c).val = SInt.toInt c := rfl
  have h2 : SInt.toInt c < 2 ^ 31 := hc
  rw [Aeneas.Std.UScalar.hcast_val_eq, h, h1, Int.toNat_of_nonneg h0]
  exact Int.bmod_eq_of_le (by simp only [Aeneas.Std.IScalarTy.numBits]; omega)
    (by simp only [Aeneas.Std.IScalarTy.numBits]; omega)

/-- `cur >= t.len`, by the numbers. -/
theorem cursor_ge {c : I32} (h0 : 0 ≤ SInt.toInt c) (t : Aeneas.Std.Slice Aeneas.Std.U8) :
    decide (SInt.toU 64 c ≥ UInt.ofNat 64 t.length) = true ↔
      t.val.length ≤ (SInt.toInt c).toNat := by
  rw [index_ge_test t h0]
  show (Aeneas.Std.Slice.len t).val ≤ (Aeneas.Std.IScalar.hcast .Usize (i32 c)).val ↔ _
  rw [Loop.slice_len_val, (hcast_usize_val (i32 c) (by decide)).1 h0]
  exact Iff.rfl

/-! ## A view of the caller's in a local -/

section
variable {m M mb : Mem} {n j k0 : Nat} {p q q' : Ptr} {rb : Nat} {ro : Int}
  {v : List Aeneas.Std.U8} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot} {a : Agg}

/-- A view that is clear of the buffer at the call is clear of it now. -/
theorem Regrow.view_apart (hW : Regrow m k0 n p q rb ro mb q' v s M) (hcl : Clear m p q rb ro a)
    (hv : IsBstr mb a t) : TaApart p q' a := by
  refine ⟨hcl.1, fun b o vb vo hq hp hb => ?_⟩
  obtain ⟨-, pv, hpv, -, hr⟩ := hv
  rw [hp] at hpv
  cases hpv
  have hlt := region_lt hr
  rw [hW.bsize] at hlt
  have hq0 := hW.buf_old (i := b) (by omega) (by rw [hq]; rfl)
  cases q with
  | obj b0 o0 => cases hq0; exact hcl.2.1 _ o0 vb vo rfl hp hb
  | null => cases hq0
  | fn _ => cases hq0
  | addr _ => cases hq0

/-- The local `struct bstr` in slot `j`, as a callee is given it. -/
theorem St.bstrIn_regrow (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M)
    (hj : fr[j]? = some (aggS a)) (hv : IsBstr mb a t) :
    BstrIn M (.obj (m.blocks.size + j) 0) t := by
  obtain ⟨blk, hb, hl, hro, hal, hbs, hbd⟩ := hS.slots _ _ hj
  refine ⟨_, _, a, rfl, ?_, ?_, hS.bstr hv, hS.other_local_regrow hv⟩
  · unfold AccessOk
    rw [hb]
    exact ⟨hl, Int.le_refl _, by rw [hbs]; decide, fun _ => hro, Or.inr ⟨rfl, by rw [hal]⟩⟩
  · simp only [bytesAt, blockOf_eq hb]
    rw [← hbd]
    exact extract_all _ _ hbs

theorem St.apartRef_regrow (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M)
    (hj : fr[j]? = some (aggS a)) (hn : fr.length = n) (hcl : Clear m p q rb ro a)
    (hv : IsBstr mb a t) : TaApartRef M p q' (.obj (m.blocks.size + j) 0) := by
  have hW := hS.world
  obtain ⟨blk, hb, hl, hro, hal, hbs, hbd⟩ := hS.slots _ _ hj
  have hjn : j < n := hn ▸ (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨?_, fun b o b' o' hq hr => ?_, fun b o he => ?_⟩
  · cases p with
    | obj pb po =>
      have := hW.head.lt pb po rfl
      rw [hW.bsize] at this
      exact Or.inl (by omega)
    | _ => trivial
  · cases hr
    have := hW.away b (by rw [hq]; rfl)
    omega
  · cases he
    have e : bytesAt M (m.blocks.size + j) 0 16 = a.bytes := by
      simp only [bytesAt, blockOf_eq hb]
      rw [← hbd]
      exact extract_all _ _ hbs
    rw [e]
    exact hW.view_apart hcl hv

/-- A local is no static object. -/
theorem St.notStatic_regrow {init : Achates.M Unit} {o : Int}
    (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) (h : StaticsReady init mb) :
    NotStatic init (.obj (m.blocks.size + j) o) := by
  obtain ⟨m1, h1, hx⟩ := h
  intro m0 h0 b o' he
  cases he
  rw [h0] at h1
  cases h1
  have := hx.1
  rw [hS.world.bsize] at this
  omega

/-- `dst->start`. -/
theorem St.load_start (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) :
    (Mem.load Ptr p).run M = .ok (q', M) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hn, -, hal, hbal, hd0, -⟩ := hS.world.taBstr.head
  exact run_load hb hl h0 (by change o + (8 : Nat) ≤ _; omega) (Or.inr ⟨hal, hbal⟩) hd0

/-- The `struct bstr` the function moves, as a callee is given it. -/
theorem Regrow.code_in (hW : Regrow m k0 n p q rb ro mb q' v s M) :
    BstrIn M (.obj rb ro) s ∧ TaApartRef M p q' (.obj rb ro) := by
  obtain ⟨a, hacc, hby, hva, hcl⟩ := hW.code
  have hold := hW.old rb hW.rb_lt
  have hbyM : bytesAt M rb ro 16 = a.bytes := by
    rw [← hby]
    simp only [bytesAt, blockOf, hold]
  refine ⟨⟨rb, ro, a, rfl, ?_, hbyM, ?_, hcl.2.2.1⟩, hW.apart.1, fun b o b' o' hq hr he => ?_,
    fun b o he => ?_⟩
  · unfold AccessOk at hacc ⊢
    rw [hold]
    exact hacc
  · obtain ⟨h16, pv, hpv, hl, hr⟩ := hva
    obtain ⟨vb, vo, rfl⟩ := region_obj hr
    exact ⟨h16, _, hpv, hl, region_frame_at hr fun hi =>
      hW.old vb (by rw [← hW.bsize]; exact hi)⟩
  · cases hr
    exact hW.rb_ne (by rw [hq, he]; rfl)
  · cases he
    rw [hbyM]
    exact hW.view_apart hcl hva

/-- `src->start`. -/
theorem St.load_code (hS : St (Regrow m k0 n p q rb ro mb q' v s) m.blocks.size fr M) :
    ∃ x, (Mem.load Ptr (.obj rb ro)).run M = .ok (x, M) ∧ Region M x s.val := by
  obtain ⟨-, -, b, o, h, hr⟩ := hS.code_members
  exact ⟨_, h, region_frame_at hr fun hi => hS.world.old b (by rw [← hS.world.bsize]; exact hi)⟩

/-- A comparison of the buffer with a pointer to the caller's bytes: the
layout may answer it. -/
theorem run_eq_buf [Adjacency] {m : Mem} {q x : Ptr} {v w : List Aeneas.Std.U8}
    (h : TaBuf m q v) (hq : q ≠ .null) (hx : Region m x w) :
    ∃ b, (Ptr.eq q x).run m = .ok (b, m) := by
  obtain ⟨⟨_, blk, rfl, hb, hl, -⟩, -⟩ := h.resolve_left fun h => hq h.1
  obtain ⟨_, _, blk', rfl, hb', hl', -⟩ := hx
  exact ⟨_, run_eq hb hl hb' hl'⟩

/-- The bytes of a buffer that is no NULL, as the view its `struct bstr`
is once read. -/
theorem isBstr_buf {m : Mem} {q : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {a : Agg}
    (h : TaBuf m q v.val) (hq : q ≠ .null) (hsz : a.bytes.size = 16)
    (h0 : Agg.get Ptr a 0 = .ok q) (h8 : Agg.get U64 a 8 = .ok (UInt.ofNat 64 v.val.length)) :
    IsBstr m a v.slice :=
  ⟨hsz, q, h0, h8, (h.resolve_left fun h => hq h.1).2⟩

end

/-! ## The scripts -/

/-- `h`, a callee's theorem applied to all but the contracts of the
functions of libc it reaches, applied to the caller's. -/
macro "sim_contracts " h:ident : tactic => `(tactic|
  repeat replace $h := $h (by first | infer_instance | assumption))

set_option hygiene false in
/-- The end of the string, from the state `hS` at the C side's test: the C
side moves the caller's `struct bstr` to it, and appends the bytes before
it to the buffer, which is no NULL (`hheld'`). -/
macro "sim_unescape_stop" : tactic => `(tactic| (
  have hci := Equiv.cursor_i32 h0 hcv
  sim_port_at hy0 [if_true, hci]
  obtain ⟨rest, hrest, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨s, hs, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨w, hw, hy0⟩ := Equiv.r_bind_ok hy0
  cases Equiv.ok_inj hy0
  have hwl := Equiv.append_len hw
  have hsmall : s.length < 2 * Equiv.allocBound :=
    Nat.lt_of_le_of_lt (m := w.val.length) (show s.val.length ≤ _ by omega) hroom
  sim_line
  sim_line
  refine Equiv.Sim.call_ok (hcut _ a _ (hS.bstr hv) c) (by sim_fuel_mono) hrest ?_
  rintro r1 M1 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  obtain ⟨M2, hst, hS, hvk, hct, hsr⟩ := Equiv.St.regrow_store hS rfl hvw.1 (hS.view hvw hsb hv)
    (Equiv.Clear.same hcl hsb)
  refine Equiv.Sim.step hst ?_
  replace hctx := hct _ hctx
  replace hstat := hsr _ hstat hsrc
  replace hv := hvk _ _ hv hcl.2.2.1
  clear hU hvw hsb hst hct hsr hvk
  sim_line
  sim_line
  refine Equiv.Sim.call_ok (hspl _ a _ (hS.bstr hv) _ _) (by sim_fuel_mono) hs ?_
  rintro r2 M3 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  have hvs := hS.view hvw hsb hv
  have hcls := Equiv.Clear.same hcl hsb
  have hsz := hvw.1
  clear hU hvw hsb
  sim_line
  refine Equiv.Sim.step (Equiv.St.load_start hS) ?_
  refine Equiv.Sim.step (Equiv.run_isNull_buf hS.world.buf) ?_
  sim_norm
  refine Equiv.Sim.ite (fun h => absurd (eq_of_beq h) hheld') (fun _ => ?_)
  sim_line
  by_cases hs0 : s.val.length = 0
  · refine Equiv.Sim.call_ok (hxa0 _ _ _ s (hS.bstr hvs) hs0) (by sim_fuel_mono) rfl ?_
    rintro _ M4 hU
    replace hS := Equiv.St.call hS hU
    have hwv : w.val = v.val := by
      rw [Equiv.append_val hw, List.length_eq_zero_iff.mp hs0, List.append_nil]
    rw [← hwv] at hS
    sim_lines
    exact Equiv.Round.done ⟨_, _, _, _, hS, Or.inr ⟨rfl, rfl, hheld'⟩⟩
  · refine Equiv.Sim.call_ok (hxa _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ _
      hS.world.taBstr _ _ (hS.bstr hvs) (hS.world.view_apart hcls hvs) hS.world.fits
      hshort hsmall ⟨_, hw, hroom⟩ hheap) (by sim_fuel_mono) hw ?_
    rintro _ M4 ⟨hG, q1, hB, hF, hQ⟩
    replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
    sim_lines
    exact Equiv.Round.done ⟨_, _, _, _, hS, Or.inr ⟨rfl, rfl,
      Equiv.taBuf_ne_null hB.2.2.2.1 (by omega)⟩⟩))

set_option hygiene false in
/-- The loop. `hd` says that `p` is the `struct bstr` of a talloc buffer `q`
of the bytes of `v`, `hf` that its allocation is not too large, `hr` that
the port returns few bytes, `hh` that the `struct bstr` is no static
object, `ho` that the buffer is not the talloc parent `ctx` itself, and
`hq` that it holds an allocation or an escape is ahead. `hc` says that the
other `struct bstr` is a view of `s`, `ha` that the two are apart, and
`hch` that it is no static object. The callees are the cut, the splice, the
append of a `bstr`, which is the C function `cxa`, and the escape taken off
a `bstr`. -/
macro "sim_unescape " hd:ident &" buffer " p:ident q:ident v:ident &" fits " hf:ident
    &" room " hr:ident &" heap " hh:ident &" beside " ho:ident
    &" held " hq:ident &" code " hc:ident s:ident &" apart " ha:ident &" moved " hch:ident
    &" parent " hpar:ident ctx:ident &" statics " hst:ident init:ident &" mem " m:ident
    &" cut " h1:ident &" splice " h2:ident &" xappend " h3:ident cxa:ident &" escape " h4:ident
    &" port " rf:ident &" loop " rl:ident : tactic => `(tactic| (
  have h_keeps : Equiv.Keeps $init := by keeps_run
  obtain ⟨sb, so, -, rfl, -⟩ := id $hc
  obtain ⟨y0, hy0, hroom⟩ := $hr
  -- The append of no byte leaves the buffer.
  have hxa0 : ∀ M (p : Achates.Ptr) (a : Achates.Agg) (t : Aeneas.Std.Slice Aeneas.Std.U8),
      Equiv.IsBstr M a t → t.val.length = 0 →
      Equiv.Equal (fun _ M' (_ : Unit) => Equiv.Unchanged M M')
        (fun fuel => $cxa fuel $ctx p a) M (.ok ()) := by
    intro M p a t hv ht
    obtain ⟨hv_size, _, hv_ptr, hv_len, -⟩ := hv
    replace ht : t.length = 0 := ht
    rw [ht] at hv_len
    refine Equiv.Sim.equal ?_
    sim_unfold
    sim_begin
    sim_lines
    exact hS.left rfl rfl fun M' hU => hU
  refine Equiv.Sim.equal ?_
  rw [hy0]
  unfold $rf at hy0
  obtain ⟨⟨v1, t1, cur1, ok1⟩, hl0, hy0⟩ := Equiv.bind_eq_ok hy0
  have hsrc := $hch
  have hheap := $hh
  have hcut := $h1
  have hspl := $h2
  have hxa := $h3
  have h_pe := $h4
  clear $h1 $h2 $h3 $h4
  sim_unfold
  sim_begin
  replace hS := Equiv.St.regrow hS rfl $hd $hf $hc $ha
  obtain ⟨a, hla, hasz, hagg, hacl⟩ := Equiv.St.code_agg hS
  sim_lines
  refine Equiv.Sim.step hla ?_
  sim_lines
  replace hagg : Equiv.IsBstr _ _ _ := hagg
  have hlen1 := Equiv.escapes_len ($v, $s, 0#usize, true, false) _ hl0
  have hroom1 : Equiv.TaRoom v1.val := by
    cases ok1 with
    | false =>
      cases Equiv.ok_inj (hy0 : Aeneas.Std.Result.ok (none, v1) = _)
      exact hroom
    | true =>
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok (f := fun _ => _) hy0
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
      obtain ⟨w, hw, h⟩ := Equiv.bind_eq_ok h
      cases Equiv.ok_inj h
      have := Equiv.append_len hw
      exact Nat.lt_of_le_of_lt (m := w.val.length) (by omega) hroom
  refine Equiv.Sim.loop_alone
    (σ := Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize)
    (fun b M x => b = (none, false) ∧ ∃ mb q' v a c,
      Equiv.St (Equiv.Regrow $m ($v).val.length 2 $p $q sb so mb q' v.val $s) ($m).blocks.size
        [Equiv.aggS a, Equiv.valS Achates.I32 (some c)] M ∧
      Equiv.IsBstr mb a x.1 ∧ Equiv.Clear $m $p $q sb so a ∧
      0 ≤ Achates.SInt.toInt c ∧ x.2.val = (Achates.SInt.toInt c).toNat ∧
      $rl v x.1 x.2 true false = .ok (v1, t1, cur1, ok1) ∧
      Equiv.StaticsReady $init mb ∧ Equiv.TallocParent mb $ctx ∧
      Equiv.Held q' x.1.val x.2.val)
    (fun x => x.1.val.length - x.2.val)
    (fun b M _ => ∃ mb q' s fr,
      Equiv.St (Equiv.Regrow $m ($v).val.length 2 $p $q sb so mb q' y0.2.val s) ($m).blocks.size fr
          M ∧
      (b = (none, true) ∧ y0.1 = none ∧ s = $s ∨
        b = (some true, false) ∧ y0.1 = some s ∧ q' ≠ Achates.Ptr.null))
    (s := ($s, 0#usize))
    ⟨rfl, _, _, $v, a, 0, hS, hagg, hacl, by decide, rfl, hl0, $hst, $hpar,
      Equiv.held_start $hq⟩ ?_ ?_
  · clear hS
    rintro _ M ⟨t, cur⟩ ⟨rfl, mb, q', v, a, c, hS, hv, hcl, h0, hcv, hl, hstat, hctx, hheld⟩
    dsimp only at hv hcv hl hheld ⊢
    have hlenv := Equiv.escapes_len (v, t, cur, true, false) _ hl
    dsimp only at hlenv
    have hshort : Equiv.TaRoom v.val := Nat.lt_of_le_of_lt hlenv hroom1
    obtain ⟨hvsz, pv, hvp, hvl, hvr⟩ := id hv
    obtain ⟨vb, vo, rfl⟩ := Equiv.region_obj hvr
    clear hl0 hlen1 hla hagg hacl hasz
    sim_line
    sim_line
    sim_line
    sim_norm
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_)
    on_goal 2 =>
      have hstop : t.val.length ≤ cur.val := by
        rw [hcv]
        exact (Equiv.cursor_ge h0 t).mp (by simpa using hq)
      have hheld' := hheld.stop (.inl hstop)
      rw [Equiv.escapes_stop hl (.inl hstop)] at hy0
      sim_unescape_stop
    have hlt : (Achates.SInt.toInt c).toNat < t.val.length := by
      refine Nat.lt_of_not_le fun h => ?_
      rw [(Equiv.cursor_ge h0 t).mpr h] at hq
      exact absurd hq (by decide)
    have hlt' : cur.val < t.val.length := by omega
    have hbyte : t.val[(Achates.SInt.toInt c).toNat] = t.val[cur.val] := by simp only [hcv]
    sim_line
    sim_line
    sim_line
    sim_line
    rw [hbyte]
    sim_norm
    rw [Equiv.byte_test _ 34#u8 34 (by decide)]
    refine Equiv.Sim.ite (fun hq34 => ?_) (fun hq34 => ?_)
    · replace hq34 := of_decide_eq_true hq34
      have hstop : t.val.length ≤ cur.val ∨ ∃ hi : cur.val < t.val.length, t.val[cur.val] = 34#u8 :=
        .inr ⟨hlt', hq34⟩
      have hheld' := hheld.stop hstop
      rw [Equiv.escapes_stop hl hstop] at hy0
      sim_unescape_stop
    replace hq34 : ¬ t.val[cur.val] = 34#u8 := fun h => hq34 (decide_eq_true h)
    sim_line
    sim_line
    sim_line
    sim_line
    rw [hbyte]
    sim_norm
    rw [Equiv.byte_test _ 92#u8 92 (by decide)]
    refine Equiv.Sim.ite (fun hq92 => ?_) (fun hq92 => ?_)
    on_goal 2 =>
      replace hq92 : ¬ t.val[cur.val] = 92#u8 := fun h => hq92 (decide_eq_true h)
      obtain ⟨cur', hcur, hl⟩ := Equiv.escapes_next hl hlt' hq34 hq92
      sim_lines
      have hval : Achates.SInt.toInt x = Achates.SInt.toInt c + 1 := (Equiv.sadd_int hx).1
      refine Equiv.Round.yield (t, cur') rfl ⟨rfl, _, _, v, a, x, hS, hv, hcl, by omega,
        by dsimp only; omega, hl, hstat, hctx, ?_⟩ (by dsimp only; omega)
      dsimp only
      rw [hcur]
      exact hheld.next hlt' hq92
    replace hq92 := of_decide_eq_true hq92
    obtain ⟨s, w, i4, u, good, rest, w2, hs, hw, hi4, hu, hp, hl⟩ := Equiv.escapes_escape hl hlt' hq92
    have hci := Equiv.cursor_i32 h0 hcv
    rw [hci] at hs hi4
    obtain ⟨hp1, hp2, hp3⟩ := Equiv.parse_escape_read hp
    have hlw := Equiv.append_len hw
    have hlw2 := Equiv.escapes_len (w2, rest, 0#usize, good, !good) _ hl
    dsimp only at hp1 hp2 hp3 hlw2
    have hroomw2 : Equiv.TaRoom w2.val := Nat.lt_of_le_of_lt hlw2 hroom1
    have hroomw : Equiv.TaRoom w.val := Nat.lt_of_le_of_lt hp1 hroomw2
    have hsmall : s.length < 2 * Equiv.allocBound :=
      Nat.lt_of_le_of_lt (m := w.val.length) (show s.val.length ≤ _ by omega) hroomw
    sim_line
    sim_line
    refine Equiv.Sim.call_ok (hspl _ a _ (hS.bstr hv) _ _) (by sim_fuel_mono) hs ?_
    rintro r1 M1 ⟨hU, hvw, hsb⟩
    replace hS := Equiv.St.call hS hU
    have hvs := hS.view hvw hsb hv
    have hcls := Equiv.Clear.same hcl hsb
    clear hU hvw hsb
    refine Equiv.Sim.call_ok (hxa _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ _
      hS.world.taBstr _ _ (hS.bstr hvs) (hS.world.view_apart hcls hvs) hS.world.fits
      hshort hsmall ⟨_, hw, hroomw⟩ hheap) (by sim_fuel_mono) hw ?_
    rintro _ M2 ⟨hG, q1, hB, hF, hQ⟩
    have hGn := Equiv.taGrownIn_of_taGrown [] hG
    replace hv := hS.world.view_grown hGn hv hcl.1 hcl.2.1 (fun _ h => nomatch h)
    replace hstat := hS.regrow_statics hGn hstat h_keeps hheap (fun _ h => nomatch h)
    replace hctx := hS.regrow_parent hGn hctx $ho
    replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
    clear hG hGn hB hF hQ hvs hcls
    sim_line
    sim_line
    sim_line
    have hi4' : i4 = Equiv.i32 x := (Equiv.ok_inj ((Equiv.i32_add hx).symm.trans hi4)).symm
    subst hi4'
    have hval : Achates.SInt.toInt x = Achates.SInt.toInt c + 1 := (Equiv.sadd_int hx).1
    have hul := Equiv.cut_len hu (show 0 ≤ Achates.SInt.toInt x by omega)
      (show Achates.SInt.toInt x ≤ _ by omega)
    replace hul : (u.val.length : Int) + Achates.SInt.toInt x = t.val.length := hul
    refine Equiv.Sim.call_ok (hcut _ a _ (hS.bstr hv) x) (by sim_fuel_mono) hu ?_
    rintro r2 M3 ⟨hU, hvw, hsb⟩
    replace hS := Equiv.St.call hS hU
    have hvu := hS.view hvw hsb hv
    have hclu := Equiv.Clear.same hcl hsb
    have hsz := hvw.1
    clear hU hvw hsb
    sim_line
    sim_line
    have h_pe := h_pe _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ _
      hS.world.taBstr _ _ (hS.bstrIn_regrow (j := 0) rfl hvu)
      (hS.apartRef_regrow (j := 0) rfl rfl hclu hvu) hS.world.fits hroomw
      ⟨_, hp, hroomw2⟩ hheap (hS.notStatic_regrow hstat)
    sim_contracts h_pe
    refine Equiv.Sim.call_ok h_pe (by sim_fuel_mono) hp ?_
    rintro b M4 ⟨hG, hbg, hI, hV, q2, hB, hF, hQ⟩
    replace hbg : good = b := hbg
    subst hbg
    replace hstat := hS.regrow_statics hG hstat h_keeps hheap
      (fun _ h => .inr ⟨0, 0, by cases List.mem_singleton.mp h; rfl⟩)
    replace hctx := hS.regrow_parent hG hctx $ho
    obtain ⟨a', hS, hv', hcl'⟩ := Equiv.St.regrow_grow_local hS rfl (by loose) (j := 0) rfl hvu hclu
      hG hI hV hB hF hQ
    cases good with
    | false =>
      rw [Equiv.escapes_done hl] at hy0
      cases Equiv.ok_inj (hy0 : Aeneas.Std.Result.ok (none, w2) = _)
      sim_norm
      sim_lines
      exact Equiv.Round.done ⟨_, _, _, _, hS, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | true =>
      obtain ⟨hp3, hp4⟩ := hp3 rfl
      sim_norm
      sim_lines
      exact Equiv.Round.yield (rest, 0#usize) rfl ⟨rfl, _, _, w2, a', 0, hS, hv', hcl', by decide,
        rfl, hl, hstat, hctx, Or.inl (Equiv.taBuf_ne_null hB.2.2.2.1 (Nat.zero_lt_of_lt hp3))⟩
        (show rest.val.length - 0 < t.val.length - cur.val by omega)
  · clear hS
    rintro _ M ⟨mb, q', s, fr, hS, ⟨rfl, hn, rfl⟩ | ⟨rfl, hn, hne⟩⟩
    · sim_lines
      exact Equiv.St.left_regrow (n := 2) hS rfl rfl (fun M' hG hB hV hT hF hQ =>
        ⟨hG, hV, by rw [hn]; exact ⟨rfl, hB⟩, _, nofun, hT, hF, hQ⟩)
    · sim_lines
      exact Equiv.St.left_regrow (n := 2) hS rfl rfl (fun M' hG hB hV hT hF hQ =>
        ⟨hG, hV, by rw [hn]; exact ⟨rfl, hB⟩, _, fun _ => hne, hT, hF, hQ⟩)))

set_option hygiene false in
/-- The function around the loop: where the loop left the buffer's `struct
bstr` as a view of the other's bytes, the C side copies them. The buffer is
no NULL there, so no byte of it is a byte of the other's; but the layout may
answer the C side's comparison of the two pointers, where one is the end of
its bytes, and the copy is then one of the buffer. The names are
`sim_unescape`'s, and `hsh` says that the buffer's bytes are few; the
callees are the loop's function and the append of a `bstr`. -/
macro "sim_unescaped " hd:ident &" fits " hf:ident &" short " hsh:ident &" room " hr:ident
    &" heap " hh:ident &" beside " ho:ident &" held " hq:ident &" code " hc:ident
    &" apart " ha:ident &" moved " hch:ident &" parent " hpar:ident
    &" statics " hst:ident init:ident &" work " h1:ident &" xappend " h2:ident : tactic =>
  `(tactic| (
  have h_keeps : Equiv.Keeps $init := by keeps_run
  obtain ⟨sb, so, -, rfl, -⟩ := id $hc
  obtain ⟨y0, hy0, hroom⟩ := id $hr
  refine Equiv.Sim.equal ?_
  rw [hy0]
  have hxa := $h2
  have hna := $h1
  sim_unfold
  sim_begin
  replace hS := Equiv.St.regrow hS rfl $hd $hf $hc $ha
  sim_norm
  have hna := hna _ (hS.statics $hst) _ (hS.tallocParent $hpar) _ _ _
    hS.world.taBstr _ _ hS.world.code_in.1 hS.world.code_in.2 hS.world.fits $hsh $hr $hh
    $hch $ho $hq
  sim_contracts hna
  refine Equiv.Sim.call_ok hna (by sim_fuel_mono) hy0 ?_
  rintro r M1 ⟨hG, hV, hr, q', hne, hB, hF, hQ⟩
  have hstat := hS.regrow_statics hG $hst h_keeps $hh
    (fun _ h => .inl (by cases List.mem_singleton.mp h; exact $hch))
  have hctx := hS.regrow_parent hG $hpar $ho
  obtain ⟨y1, y2⟩ := y0
  cases y1 with
  | none =>
    obtain ⟨rfl, hI⟩ := hr
    replace hS := Equiv.St.regrow_grow_moved hS rfl (by loose) hG hI hV hB hF hQ
    sim_lines
    exact Equiv.St.left_regrow (n := 2) hS rfl rfl fun M' hG hB hV hT hF hQ =>
      ⟨hG, ⟨rfl, hB⟩, _, hT, hF, by first | exact hQ | exact hQ.1⟩
  | some t =>
    obtain ⟨rfl, hI⟩ := hr
    replace hne := hne rfl
    replace hS := Equiv.St.regrow_grow_moved hS rfl (by loose) hG hI hV hB hF hQ
    dsimp only at hS hroom
    sim_norm
    refine Equiv.Sim.step (Equiv.St.load_start hS) ?_
    sim_norm
    refine Equiv.Sim.ite (fun _ => ?_) (fun h => absurd (by simp [hne]) h)
    refine Equiv.Sim.step (Equiv.St.load_start hS) ?_
    sim_norm
    obtain ⟨x, hx, hxr⟩ := hS.load_code
    refine Equiv.Sim.step hx ?_
    sim_norm
    obtain ⟨same, he⟩ := Equiv.run_eq_buf hS.world.buf hne hxr
    refine Equiv.Sim.step he ?_
    sim_norm
    cases same with
    | false =>
      sim_norm
      sim_lines
      exact Equiv.St.left_regrow (n := 2) hS rfl rfl fun M' hG hB hV hT hF hQ =>
        ⟨hG, ⟨rfl, hB⟩, _, hT, hF, by first | exact hQ | exact hQ.1⟩
    | true =>
      sim_norm
      obtain ⟨w, hw, hw_size, hw_ptr, hw_len⟩ := hS.head_agg
      refine Equiv.Sim.step hw ?_
      clear hx hxr he hw
      sim_lines
      obtain ⟨M3, hst, hS, hbuf, hct, hsr⟩ := Equiv.St.regrow_reset hS rfl hv_size hv_ptr hv_len
      refine Equiv.Sim.step hst ?_
      replace hctx := hct _ hctx
      replace hstat := hsr _ hstat $hh
      sim_line
      have hvw := Equiv.isBstr_buf hbuf hne hw_size hw_ptr hw_len
      have hy := Equiv.xappend_new hroom
      refine Equiv.Sim.call_ok (hxa _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _ (Aeneas.Std.alloc.vec.Vec.new _)
        hS.world.taBstr _ _ hvw ⟨fun b o vb vo h1 h2 => ?_, fun _ _ _ _ h => nomatch h⟩ hS.world.fits
        (show (0 : Nat) < 2 * Equiv.allocBound by decide) hroom ⟨_, hy, hroom⟩ $hh) (by sim_fuel_mono) hy ?_
      · rw [hw_ptr] at h2
        cases h2
        exact hB.2.2.2.2 _ _ _ _ h1 rfl
      rintro _ M4 ⟨hG, q1, hB, hF, hQ⟩
      replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
      sim_lines
      exact Equiv.St.left_regrow (n := 2) hS rfl rfl fun M' hG hB hV hT hF hQ =>
        ⟨hG, ⟨rfl, hB⟩, _, hT, hF, by first | exact hQ | exact hQ.1⟩))

end Equiv
