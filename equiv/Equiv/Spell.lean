import Equiv.Asprintf
import Equiv.Printf
/-!
# Text a C function formats and a port puts together

`bstr_xappend_asprintf (ctx, s, fmt, ..)` formats through `vsnprintf` into
a talloc buffer. Where the port has no `printf` and builds the text in a
vector of its own, the contract of `vsnprintf` has no model of the port's
to name. `Contract.vsnprintfText` says what the text is instead: what the
format and the arguments spell (`Contract.Spelled`), for a format of plain
bytes, `%s` and `%.*s`. So it also covers the bytes of a `bstr` view, which
no NUL ends.

`append_text` is the theorem of such a call: the buffer took the text.
-/

namespace Equiv.Printf
open Achates

/-- The format and the arguments spell a text that an `int` counts. The
bytes it depends on are those of the format and those its pointers point
to. -/
def Contract.textRel : Contract.ArgRel Aeneas.Std.U8 where
  rel m s args t := Contract.Spelled m s.val args t ∧ t.length < 2 ^ 31
  keep := by
    rintro m m' s args cs ⟨h, hl⟩ hk
    refine ⟨?_, hl⟩
    revert hk
    clear hl
    generalize s.val = f at h ⊢
    induction h with
    | nil => exact fun _ => .nil
    | plain h0 hc _ ih => exact fun hk => .plain h0 hc (ih hk)
    | str hp _ ih =>
      intro hk
      exact .str (region_ld hp fun b o he => hk _ (.head _) _ _ rfl b o he)
        (ih fun x hx => hk x (.tail _ hx))
    | prec h0 hn hp _ ih =>
      intro hk
      exact .prec h0 hn (region_ld hp fun b o he => hk _ (.tail _ (.head _)) _ _ rfl b o he)
        (ih fun x hx => hk x (.tail _ (.tail _ hx)))

/-- The bytes, as the text a call gives. -/
def Contract.textOf (_ : Aeneas.Std.Slice Aeneas.Std.U8) (t : Aeneas.Std.Slice Aeneas.Std.U8) :
    Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) Unit) :=
  .ok (.Ok (Aeneas.Std.alloc.vec.Vec.from t.val t.property))

/-- The contract of libc's `vsnprintf`, taken as the parameter `f`, for a
format of plain bytes, `%s` and `%.*s`: from a memory where `fmt` holds the
C string `s`, the `va_list` at `ap` holds the arguments `args`, `s` and
`args` spell the text `t` (`Contract.Spelled`), which is shorter than 2^31
bytes, and `buf` has `size` writable bytes (or `size` is 0), the call
returns the length of `t`; for a `size` above 0 it writes the first
`size - 1` bytes of `t`, or all of them, and a NUL, and nothing else, and
for a `size` of 0 it writes nothing (`Contract.Printed`).

Checked against glibc by
`docs/research/contract-check/vsnprintf_text_check.c`. -/
def Contract.vsnprintfText (f : Ptr → U64 → Ptr → Ptr → M I32) : Prop :=
  Contract.vsnprintfOn Contract.textRel (fun _ => ()) f Contract.textOf

theorem vec_deref_from (l : List Aeneas.Std.U8) (h : l.length ≤ Aeneas.Std.Usize.max) :
    (Aeneas.Std.alloc.vec.Vec.from l h).deref.val = l := by
  simp only [Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val,
    Aeneas.Std.alloc.vec.Vec.from_val]

/-- The port's side of the template, where the text is `t`. -/
theorem vasprintfR_text (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (sf t : Aeneas.Std.Slice Aeneas.Std.U8) (h : v.val.length + t.val.length < 4294967295) :
    ∃ r w, vasprintfR Contract.textOf (fun _ => .ok ()) v sf t = .ok (.Ok r, w) ∧
      w.val = v.val ++ t.val := by
  unfold vasprintfR Contract.textOf
  have hle := Nat.mod_le t.val.length (2 ^ Aeneas.Std.UScalarTy.Usize.numBits)
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
    Aeneas.Std.alloc.vec.Vec.from_val, Aeneas.Std.alloc.vec.Vec.len, Aeneas.Std.lift]
  rw [r_usize_add _ _ (by
    have h1 : (Aeneas.Std.Usize.ofNatCore t.val.length (by scalar_tac)).bv.toNat = t.val.length :=
      Aeneas.Std.UScalar.ofNatCore_val_eq _
    refine Nat.le_trans (Nat.add_le_add_right (Nat.le_of_eq h1) _) ?_
    exact Nat.succ_le_of_lt (by omega))]
  simp only [Aeneas.Std.bind_ok]
  rw [extend_from_slice_u8 _ _ (by
    rw [vec_deref_from]
    omega)]
  simp only [Aeneas.Std.bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  rw [Aeneas.Std.alloc.vec.Vec.from_val, vec_deref_from]

/-- A port that returned `y`, taken for one that returned `z`. -/
theorem agree_ok_of {α β γ : Type} {Q : α → Mem → β → Prop} {R : α → Mem → γ → Prop}
    {x : Except Err (α × Mem)} {y : β} {z : γ} (h : Agree Q x (.ok y))
    (hk : ∀ a m', Q a m' y → R a m' z) : Agree R x (.ok z) := by
  rcases h with ⟨a, m', rfl, y', hy, hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', hy⟩
  · rw [Aeneas.Std.Result.ok.injEq] at hy
    subst hy
    exact Or.inl ⟨a, m', rfl, z, rfl, hk a m' hq⟩
  · exact Or.inr (Or.inl ⟨e, rfl, hu⟩)
  · simp at hy

/-- `bstr_xappend_asprintf` with a format of plain bytes, `%s` and `%.*s`:
the buffer of the `struct bstr` at `s` took the text they spell. The C side
is given by its body (`hc`), with its callee's. -/
theorem append_text_stay {c : Nat → Ptr → Ptr → Ptr → List VArg → M I32} (a1 a2 a3 a4 : Ptr)
    {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    (hc : ∀ fuel, c fuel = asprintfC (vasprintfC (resizeC a1 a2 a3 a4) vsn))
    (contract : Contract.vsnprintfText vsn) (contract_va : Contract.vaKept vsn)
    {m : Mem} {ctx s q fmt : Ptr} {v t : List Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v) (h_fmt : IsCStr m fmt sf)
    (h_args : Contract.Spelled m sf.val args t)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_args : ArgsStay Contract.textRel s q sf args t)
    (h_fits : TaFits m q v.length) (h_room : TaRoom (v ++ t)) :
    Equal (fun _ m' (_ : Unit) => TaGrown m m' s q ∧
        ∃ q', TaBstr m' s q' (v ++ t) ∧ TaFits m' q' (v ++ t).length ∧ TaFresh m q q')
      (fun fuel => c fuel ctx s fmt args) m (.ok ()) := by
  unfold TaRoom allocBound at h_room
  rw [List.length_append] at h_room
  have hmax := usize_max_ge
  have hv : v.length ≤ Aeneas.Std.Usize.max := by omega
  have ht : t.length ≤ Aeneas.Std.Usize.max := by omega
  obtain ⟨v', rfl⟩ : ∃ v' : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8, v'.val = v :=
    ⟨.from v hv, by simp⟩
  obtain ⟨t', rfl⟩ : ∃ t' : Aeneas.Std.Slice Aeneas.Std.U8, t'.val = t :=
    ⟨.from t ht, Aeneas.Std.Slice.from_val ..⟩
  obtain ⟨r, w, hr, hw⟩ := vasprintfR_text v' sf t' (by omega)
  have h := asprintf_template Contract.textRel (fun _ => ()) a1 a2 a3 a4 vsn Contract.textOf
    (fun _ => .ok ()) contract contract_va h_ctx h_s h_fmt
    ⟨h_args, by omega⟩ h_s_fmt h_s_args h_fits
    (by show v'.val.length < _; unfold allocBound; omega)
    ⟨_, hr, by
      show TaRoom w.val
      rw [hw]
      show (v'.val ++ t'.val).length < _
      unfold allocBound; rw [List.length_append]; omega⟩
    (fun e he => by simp [Contract.textOf] at he)
  refine ⟨0, fun fuel _ => ?_⟩
  dsimp only
  rw [hc fuel]
  rw [hr] at h
  refine agree_ok_of h fun _ _ hq => ?_
  rw [← hw]
  exact hq.2

/-- `append_text_stay`, where the arguments point into other blocks. -/
theorem append_text {c : Nat → Ptr → Ptr → Ptr → List VArg → M I32} (a1 a2 a3 a4 : Ptr)
    {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    (hc : ∀ fuel, c fuel = asprintfC (vasprintfC (resizeC a1 a2 a3 a4) vsn))
    (contract : Contract.vsnprintfText vsn) (contract_va : Contract.vaKept vsn)
    {m : Mem} {ctx s q fmt : Ptr} {v t : List Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v) (h_fmt : IsCStr m fmt sf)
    (h_args : Contract.Spelled m sf.val args t)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_args : ArgsApart s q args)
    (h_fits : TaFits m q v.length) (h_room : TaRoom (v ++ t)) :
    Equal (fun _ m' (_ : Unit) => TaGrown m m' s q ∧
        ∃ q', TaBstr m' s q' (v ++ t) ∧ TaFits m' q' (v ++ t).length ∧ TaFresh m q q')
      (fun fuel => c fuel ctx s fmt args) m (.ok ()) :=
  append_text_stay a1 a2 a3 a4 hc contract contract_va h_ctx h_s h_fmt h_args h_s_fmt
    (ArgsApart.stay h_s_args) h_fits h_room

end Equiv.Printf
