import Equiv.Contracts
import Equiv.Alloc
import Equiv.AllocLoop
import Equiv.TaGrow

/-!
# `ta_asprintf`

mpv's allocator formats a new string (`ta_asprintf (ta_parent, fmt, ..)`,
which `talloc_asprintf` names): `mp_path_join_bstr` joins two views with
`"%.*s%s%.*s"`. The port has no such call. It builds the same bytes in a
vector of its own, so the contract has no model of the port's to name: it
says what the text is (`Contract.Spelled`), for a format of plain bytes,
`%s` and `%.*s`.

* `Contract.Spelled`: the text of a format and its arguments.
* `Contract.taAsprintf`: the contract.
* `cut_all`, `cut_append_nul`: the bytes `%s` copies of a C string.
* `asprintf_step`: the step of a proof at such a call.
-/

namespace Equiv
open Achates

namespace Contract

/-- `t` is the text `printf` makes of the format bytes `f` and the
arguments `args`, where `f` holds only bytes that stand for themselves
(neither `%` nor a NUL), `%s` and `%.*s`:

* `%s` takes a pointer to a C string and gives its bytes up to the first
  NUL;
* `%.*s` takes an `int` that is not negative and a pointer to at least
  that many bytes, and gives as many of them, or those before the first
  NUL.

It says nothing of another conversion, a flag, a width, a negative
precision, or a precision past the bytes at the pointer. -/
inductive Spelled (m : Mem) :
    List Aeneas.Std.U8 → List VArg → List Aeneas.Std.U8 → Prop
  | nil : Spelled m [] [] []
  | plain {c : Aeneas.Std.U8} {f : List Aeneas.Std.U8} {a : List VArg} {t : List Aeneas.Std.U8}
      (h0 : c ≠ 0#u8) (hc : c ≠ 37#u8) (hr : Spelled m f a t) : Spelled m (c :: f) a (c :: t)
  | str {ty : String} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {f : List Aeneas.Std.U8}
      {a : List VArg} {t : List Aeneas.Std.U8} (hp : IsCStr m p s) (hr : Spelled m f a t) :
      Spelled m (37#u8 :: 115#u8 :: f) (.ptr ty p :: a) (cut s.val s.length ++ t)
  | prec {rank ty : String} {n : SInt 32} {p : Ptr} {bs f : List Aeneas.Std.U8} {a : List VArg}
      {t : List Aeneas.Std.U8} (h0 : 0 ≤ SInt.toInt n) (hn : (SInt.toInt n).toNat ≤ bs.length)
      (hp : Region m p bs) (hr : Spelled m f a t) :
      Spelled m (37#u8 :: 46#u8 :: 42#u8 :: 115#u8 :: f) (.sint rank n :: .ptr ty p :: a)
        (cut bs (SInt.toInt n).toNat ++ t)

/-- The contract of mpv's `ta_asprintf`, taken as the parameter `f`: from
a memory where `ctx` is a parent talloc accepts, `fmt` holds the C string
`s`, and `s` and the arguments spell the text `t` (`Spelled`), `f ctx fmt
args` allocates a block that holds just `t` and a NUL, a talloc allocation
under `ctx`, returns its start and writes nothing else. `t` is shorter
than the largest allocation the C model makes, and the call has the
memory it asks for, as every allocation of the model does.

The code is mpv's own (`ta_vasprintf_append_at` of `ta/ta_utils.c`): it
asks `vsnprintf` for the length, allocates one byte more with
`ta_realloc_size` and formats into it. Checked against that code and
glibc by `docs/research/contract-check/ta_asprintf_check.c`. -/
def taAsprintf (f : Ptr → Ptr → List VArg → M Ptr) : Prop :=
  ∀ (m : Mem) (ctx fmt : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (args : List VArg)
    (t : List Aeneas.Std.U8),
    TallocParent m ctx → IsCStr m fmt s → Spelled m s.val args t →
    t.length + 1 < Mem.allocLimit →
    (f ctx fmt args).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := (List.map byte (t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) })

end Contract

/-! ## The bytes a conversion copies -/

/-- A precision of no less than the length cuts only at the first NUL. -/
theorem cut_all {bs : List Aeneas.Std.U8} {n : Nat} (h : bs.length ≤ n) :
    cut bs n = cut bs bs.length := by
  unfold cut
  rw [List.take_of_length_le h, List.take_length]

theorem cut_nil (n : Nat) : cut [] n = [] := by simp [cut]

/-- The bytes of a literal without a NUL. -/
theorem cut_lit {bs : List Aeneas.Std.U8} (h : ∀ x ∈ bs, x ≠ 0#u8) : cut bs bs.length = bs := by
  unfold cut
  rw [List.take_length, List.takeWhile_eq_self_iff]
  intro x hx
  simpa using h x hx

end Equiv
