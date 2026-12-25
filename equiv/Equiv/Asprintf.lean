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
* `cut_all`, `cut_lit`: the bytes `%s` and `%.*s` copy.
* `asprintf_run`: the call in the memory of a run, from facts about the
  caller's; `asprintf_step` takes it, with `spelled` for the text.
* `join_step`: the steps a function that joins strings this way needs next
  to tier 3's: the calls of `talloc_strndup` on its short paths, and the
  port's vector (`push`, `extend_from_slice`).
* `join_leaf`: the two strings are one, and the memory grew by the C
  side's.
* `grown_after`, `bstr0_short`: what `mp_path_join` needs of its two calls
  of `bstr0` before it hands their views to such a function.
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
  rw [List.take_length]
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    rw [List.takeWhile_cons_of_pos (by simpa using h x (.head _)),
      ih fun y hy => h y (.tail _ hy)]

/-! ## The call in a run -/

/-- What a format spells, in a memory that keeps the caller's blocks. -/
theorem spelled_frame {m m' : Mem} {f : List Aeneas.Std.U8} {a : List VArg}
    {t : List Aeneas.Std.U8} (h : Contract.Spelled m f a t)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    Contract.Spelled m' f a t := by
  induction h with
  | nil => exact .nil
  | plain h0 hc _ ih => exact .plain h0 hc ih
  | str hp _ ih => exact .str (region_frame hp hf) ih
  | prec h0 hn hp _ ih => exact .prec h0 hn (region_frame hp hf) ih

/-- The contract at a call in the memory `m`, which keeps the blocks of the
caller's `m0`, from what `m0` holds: the parent, the bytes of the format
and what the arguments spell. -/
theorem asprintf_run {f : Ptr → Ptr → List VArg → M Ptr} (hc : Contract.taAsprintf f)
    {m0 m : Mem} {ctx fmt : Ptr} {fs : List Aeneas.Std.U8} {args : List VArg}
    {t : List Aeneas.Std.U8} (hctx : TallocParent m0 ctx) (hfmt : Region m0 fmt (fs ++ [⟨0⟩]))
    (hfs : fs.length ≤ 4294967295) (ht : Contract.Spelled m0 fs args t)
    (hl : t.length + 1 < Mem.allocLimit)
    (hf : ∀ i, i < m0.blocks.size → m.blocks[i]? = m0.blocks[i]?) :
    (f ctx fmt args).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := (List.map byte (t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  have hle : fs.length ≤ Aeneas.Std.Usize.max := Nat.le_trans hfs usize_max_ge
  have hs : IsCStr m fmt (Aeneas.Std.Slice.from fs hle) := by
    unfold IsCStr
    rw [Aeneas.Std.Slice.from_val]
    exact region_frame hfmt hf
  refine hc m ctx fmt (Aeneas.Std.Slice.from fs hle) args t (tallocParent_frame hctx hf) hs ?_ hl
  rw [Aeneas.Std.Slice.from_val]
  exact spelled_frame ht hf

/-- A length passed as an `int`, below 2^31. -/
theorem toInt_toS_len {n : Nat} (h : n < 2147483648) :
    SInt.toInt (UInt.toS 32 (UInt.ofNat 64 n)) = (n : Int) := by
  show ((BitVec.ofNat 64 n).setWidth 32).toInt = (n : Int)
  have hn : ((BitVec.ofNat 64 n).setWidth 32).toNat = n := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; omega), hn]

/-- `%.*s` with the length of the bytes at the pointer. -/
theorem spelled_whole {m : Mem} {rank ty : String} {n : Nat} {p : Ptr}
    {bs f : List Aeneas.Std.U8} {a : List VArg} {t : List Aeneas.Std.U8} (hp : Region m p bs)
    (hb : bs.length = n) (hn : n < 2147483648) (hr : Contract.Spelled m f a t) :
    Contract.Spelled m (37#u8 :: 46#u8 :: 42#u8 :: 115#u8 :: f)
      (.sint rank (UInt.toS 32 (UInt.ofNat 64 n)) :: .ptr ty p :: a) (cut bs n ++ t) := by
  have hi := toInt_toS_len hn
  have h := Contract.Spelled.prec (rank := rank) (ty := ty) (n := UInt.toS 32 (UInt.ofNat 64 n))
    (by rw [hi]; exact Int.natCast_nonneg n) (by rw [hi, Int.toNat_natCast, hb]) hp hr
  rwa [hi, Int.toNat_natCast] at h

/-- `%s` with a literal. -/
theorem spelled_lit {m : Mem} {ty : String} {p : Ptr} {s f : List Aeneas.Std.U8}
    {a : List VArg} {t : List Aeneas.Std.U8} (hp : Region m p (s ++ [⟨0⟩]))
    (hs : s.length ≤ 4294967295) (hz : ∀ x ∈ s, x ≠ 0#u8) (hr : Contract.Spelled m f a t) :
    Contract.Spelled m (37#u8 :: 115#u8 :: f) (.ptr ty p :: a) (s ++ t) := by
  have hle : s.length ≤ Aeneas.Std.Usize.max := Nat.le_trans hs usize_max_ge
  have h := Contract.Spelled.str (ty := ty) (p := p) (s := Aeneas.Std.Slice.from s hle)
    (by unfold IsCStr; rw [Aeneas.Std.Slice.from_val]; exact hp) hr
  simp only [Aeneas.Std.Slice.length, Aeneas.Std.Slice.from_val] at h
  rwa [cut_lit hz] at h

/-! ## The port's vector -/

/-- The port's `push` of a byte: the vector, then the byte. -/
theorem vec_push_u8 (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (x : Aeneas.Std.U8)
    (h : v.val.length + 1 ≤ 4294967295) :
    Aeneas.Std.alloc.vec.Vec.push v x =
      .ok (Aeneas.Std.alloc.vec.Vec.from (v.val ++ [x])
        (by have := usize_max_ge; simp only [List.length_append, List.length_singleton]; omega)) := by
  unfold Aeneas.Std.alloc.vec.Vec.push
  rw [dif_pos (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    left
    rw [Aeneas.Std.U32.max_eq]
    exact h)]
  simp only [List.concat_eq_append]

/-! ## A caller that hands two C strings on -/

/-- A callee's allocation, after calls that leave the caller's blocks as
they were. -/
theorem grown_after {m m1 m2 : Mem} {ctx : Ptr} (h : Unchanged m m1) (hg : Grown m1 m2 ctx) :
    Grown m m2 ctx := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨by omega, fun i hi => ?_, fun i hi hk hl => ?_⟩
  · have hi1 : i < m1.blocks.size := by omega
    have hb := h2 i hi
    rw [Array.getElem?_eq_getElem hi1] at hb
    rw [g2 i hi1, hb]
  · by_cases hi1 : i < m1.blocks.size
    · have hb := g2 i hi1
      rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hb
      rw [hb, h3 i hi1 hk] at hl
      exact absurd hl Bool.false_ne_true
    · exact g3 i hi (by omega) hl

/-- The port's `bstr0` gives no more bytes than it takes. -/
theorem bstr0_short {m : Mem} {p : Ptr} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hy : rmpv_misc.bstr.bstr0 s = .ok y) (h : Region m p (s.val ++ [⟨0⟩])) :
    y.val.length ≤ s.val.length := by
  obtain ⟨_, _, c, _, h1, h2, _, h3, _, _⟩ := IsCStr.elim (show IsCStr m p s from h)
  simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, h1,
    Aeneas.Std.bind_ok, h2, Aeneas.Std.Result.ok.injEq] at hy
  subst hy
  exact h3

end Equiv

open Lean Elab Tactic Meta in
/-- For each `cut bs n` in the goal, that it is no longer than `bs`. -/
elab "cut_facts" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let mut g ← getMainGoal
  let mut seen : Array Expr := #[]
  for c in ← Equiv.collectApps t ``Equiv.cut 2 do
    if c.hasLooseBVars || seen.contains c then continue
    seen := seen.push c
    let pf ← mkAppM ``Equiv.cut_length_le #[c.getArg! 0, c.getArg! 1]
    let (_, g') ← (← g.assert `hcut (← inferType pf) pf).intro1P
    g := g'
  replaceMainGoal [g]

/-- A text of the arguments' bytes and a few more is short: each argument
is (`allocBound`). -/
macro "text_short" : tactic => `(tactic| (
  try simp only [Aeneas.Std.alloc.vec.Vec.val, Aeneas.Std.alloc.vec.Vec.from,
    Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val, List.length_append,
    List.length_cons, List.length_nil]
  cut_facts
  alloc_omega))

/-- What a format of `%s` and `%.*s` and its arguments spell, one
conversion at a time: a literal of the caller's memory, or an argument's
bytes with their length. -/
macro "spelled" : tactic => `(tactic| (
  repeat' (first
    | exact Equiv.Contract.Spelled.nil
    | (apply Equiv.spelled_whole
       case hp => assumption
       case hb => rfl
       case hn => alloc_omega)
    | (apply Equiv.spelled_lit
       case hp => assumption
       case hs => decide
       case hz => decide)
    | (apply Equiv.Contract.Spelled.plain
       case h0 => decide
       case hc => decide))))

/-- The C side's call of `ta_asprintf`, once the pointers it passes are
known: the script states the bytes of the literals it names. -/
macro "asprintf_step" : tactic => `(tactic|
  rw [Equiv.asprintf_run $(Lean.mkIdent `contract_ta_asprintf) (by assumption) (by assumption)
    (by decide) (by spelled) (by text_short) (by loop_frame)])

/-- A step of a function that joins strings with `ta_asprintf`, against a
port that builds the bytes in a vector. -/
macro "join_step" : tactic => `(tactic| first
  | asprintf_step
  | sym_step_talloc
  | rw [Equiv.strndup_ok]
  | rw [Equiv.vec_push_u8 _ _ (by text_short)]
  | rw [Equiv.extend_from_slice_u8 _ _ (by text_short)])

/-- A leaf where the C side returned the string it allocated: its bytes are
the port's, whatever order the two put them together in. Or one where a
callee's theorem says so of what the callee returned. -/
macro "join_leaf" : tactic => `(tactic| (
  simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  first
    | exact ⟨Equiv.grown_after (by assumption) (by assumption), by assumption⟩
    | (refine ⟨?_, ?_⟩
       · grown_live
       · refine Equiv.isCStr_block ?_ ?_ ?_
         · simp only [Array.size_modify, Array.size_push]; omega
         · alloc_block
         · alloc_block
           try simp only [Aeneas.Std.alloc.vec.Vec.val, Aeneas.Std.alloc.vec.Vec.from,
             Aeneas.Std.alloc.vec.Vec.deref, Aeneas.Std.Slice.from_val, List.append_assoc,
             List.nil_append, List.append_nil, List.cons_append])))

macro_rules | `(tactic| sym_step_loop) => `(tactic| join_step)
macro_rules | `(tactic| loop_leaf) => `(tactic| join_leaf)

/-- What a callee that allocates asks of its arguments, at a call after
others that only read: the caller's parent, and the bound of a slice the
port's `bstr0` gave. -/
macro_rules
  | `(tactic| contract_arg) => `(tactic| (
      goal_is [Equiv.TallocParent]
      refine Equiv.tallocParent_frame (by assumption) ?_
      loop_frame))
macro_rules
  | `(tactic| contract_arg) => `(tactic|
      exact Nat.lt_of_le_of_lt (Equiv.bstr0_short (by assumption) (by assumption)) (by assumption))
