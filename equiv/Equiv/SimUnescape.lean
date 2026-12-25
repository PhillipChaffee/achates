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
variable {m M mb : Mem} {n j : Nat} {p q q' : Ptr} {rb : Nat} {ro : Int}
  {v : List Aeneas.Std.U8} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {fr : List Slot} {a : Agg}

/-- A view that is clear of the buffer at the call is clear of it now. -/
theorem Regrow.view_apart (hW : Regrow m n p q rb ro mb q' v s M) (hcl : Clear m p q rb ro a)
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
theorem St.bstrIn_regrow (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M)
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

theorem St.apartRef_regrow (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M)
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
    (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) (h : StaticsReady init mb) :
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
theorem St.load_start (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) :
    (Mem.load Ptr p).run M = .ok (q', M) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hn, -, hal, hbal, hd0, -⟩ := hS.world.taBstr.head
  exact run_load hb hl h0 (by change o + (8 : Nat) ≤ _; omega) (Or.inr ⟨hal, hbal⟩) hd0

/-- The `struct bstr` the function moves, as a callee is given it. -/
theorem Regrow.code_in (hW : Regrow m n p q rb ro mb q' v s M) :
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
theorem St.load_code (hS : St (Regrow m n p q rb ro mb q' v s) m.blocks.size fr M) :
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

end Equiv
