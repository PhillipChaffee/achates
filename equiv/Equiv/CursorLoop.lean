import Equiv.Cursor
import Equiv.LoopTactic
/-!
# A loop that moves a cursor forward

A C loop that reads the byte at a cursor (`char **s`: `**s`) and either
stops or moves the cursor one byte on (`*s += 1`), against a port that
takes the string as a slice and the position as a `usize` and recurses on
`pos + 1` (`json.c`'s `eat_ws`). The loop rule (`Equiv.forIn_agree`)
takes it with the invariant `At`: every byte outside the cursor's eight is
as before the loop, the cursor points `pos` bytes into the string, the
string is as it was, and `pos` is at most its length.

One pass keeps it (`At.next`): the cursor's bytes hold fragments of a
pointer, which no byte of the string is (`apart_of_load`), so the store of
the moved pointer leaves the string as it was (`store_at`); the C side
moves the cursor only past a byte of the string that is not its NUL, so
`pos + 1` is at most the length, and a `usize`.

`cursor_loop` is the script: the generator writes it for a statement with
one cursor, given back, whose C side reaches a loop and whose port reaches
one recursive function of the bytes and the position.
-/
open Achates
namespace Equiv.Cursor

/-- The bytes a pointer to an object decodes from: its eight fragments. -/
theorem decode_obj {bs : Array MByte} {b : Nat} {o : Int} (h : Ptr.decode bs = .ok (.obj b o)) :
    ∀ i, i < 8 → bs[i]? = some (.frag (.obj b o) i) := by
  unfold Ptr.decode at h
  split at h
  · rename_i p hp
    split at h
    · rename_i hall
      have hp' : p = .obj b o := by
        simp only [pure, Except.pure, Except.ok.injEq] at h
        exact h
      subst hp'
      intro i hi
      have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
      simpa using this
    · cases h
  · cases h
  · rename_i hne1 hne2
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h <;> simp [pure, Except.pure] at h

/-- The eight bytes a pointer to an object is read from are apart from a
region: they hold fragments of the pointer, and a region holds bytes. -/
theorem apart_of_load {m : Mem} {p q : Ptr} {cs : List Aeneas.Std.U8} {b : Nat} {o : Int}
    (hl : (Mem.load Ptr p).run m = .ok (.obj b o, m)) (hr : Region m q cs) (hne : 0 < cs.length) :
    ApartAt q cs.length p 8 := by
  obtain ⟨bq, oq, blk, rfl, hb, hlive, h0, hsz, hd⟩ := hr
  cases p with
  | obj bp op =>
    have hl' := hl
    rw [run_load_if] at hl'
    split at hl'
    · rename_i hacc
      have hfr := decode_obj (decode_of_run_load hl)
      unfold AccessOk at hacc
      simp only [ApartAt]
      by_contra hc
      simp only [not_or] at hc
      obtain ⟨hbb, h1, h2⟩ := hc
      have hbb' : bq = bp := by omega
      subst hbb'
      rw [hb] at hacc
      obtain ⟨-, hop, -, -, -⟩ := hacc
      -- A byte in both.
      let j : Nat := (max oq op).toNat
      have h8 : CVal.size Ptr = 8 := rfl
      have hj1 : j - oq.toNat < cs.length := by omega
      have hj2 : j - op.toNat < 8 := by omega
      have e1 := hd (j - oq.toNat) hj1
      have e2 := hfr (j - op.toNat) hj2
      simp only [bytesAt, blockOf, hb, Option.getD_some, Array.getElem?_extract] at e2
      have hk : oq.toNat + (j - oq.toNat) = op.toNat + (j - op.toNat) := by omega
      rw [hk] at e1
      have hlt : j - op.toNat < min (op.toNat + CVal.size Ptr) blk.data.size - op.toNat := by
        have : op.toNat + (j - op.toNat) < blk.data.size := by omega
        omega
      simp only [hlt, ↓reduceIte] at e2
      rw [e1] at e2
      simp [byte] at e2
    · cases hl'
  | _ =>
    simp [Mem.load, Mem.loadBytes, Mem.access, StateT.run, bind, StateT.bind,
      Except.bind, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hl

/-- The cursor moved: a store of a pointer into the string at the eight
bytes of the cursor leaves the string as it was, the cursor at the new
place, and every byte outside the cursor's eight as they were. -/
theorem store_at {m m' : Mem} {bs : Nat} {os : Int} {b : Nat} {o x y : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hu : UnchangedIn m m' [(.obj bs os, 8)])
    (hf : FieldIs m' (.obj bs os) 0 Ptr (.obj b x))
    (hs : IsCStr m' (.obj b o) s)
    (hacc : AccessOk m' bs os 8 8 true) :
    UnchangedIn m (wr m' bs os (CVal.encode (Ptr.obj b y))) [(.obj bs os, 8)] ∧
    FieldIs (wr m' bs os (CVal.encode (Ptr.obj b y))) (.obj bs os) 0 Ptr (.obj b y) ∧
    IsCStr (wr m' bs os (CVal.encode (Ptr.obj b y))) (.obj b o) s := by
  have h8 : (CVal.encode (Ptr.obj b y)).size = 8 := CStr.size_encode_ptr _
  obtain ⟨hadd, hload⟩ := fieldIs_zero.mp hf
  refine ⟨unchangedIn_wr hu (List.mem_singleton_self _) (le_refl _) (by rw [h8]), ?_, ?_⟩
  · refine fieldIs_zero.mpr ⟨?_, ?_⟩
    · rw [run_add_wr, hadd]
      rfl
    · refine run_load_wr_encode m' bs os _ ?_ (by rw [h8]; rfl) (CStr.decode_encode_obj b y)
      rw [h8]
      exact hacc
  · unfold IsCStr at hs ⊢
    refine region_wr_apart hs ?_
    rw [h8]
    exact apart_of_load hload hs (by simp)

/-- A cursor's pointer is read from an object. -/
theorem obj_of_fieldIs {m : Mem} {src x : Ptr} (h : FieldIs m src 0 Ptr x) :
    ∃ bs os, src = .obj bs os := by
  obtain ⟨-, hl⟩ := fieldIs_zero.mp h
  cases src with
  | obj bs os => exact ⟨bs, os, rfl⟩
  | _ =>
    simp [Mem.load, Mem.loadBytes, Mem.access, StateT.run, bind, StateT.bind,
      Except.bind, ub, throw, throwThe, MonadExceptOf.throw, StateT.lift] at hl

/-- A byte the C side read as `char`, widened to `int`, against a
character below 128: the byte against it. -/
theorem toS_cI8_bne_lit (x : Aeneas.Std.U8) (n : Nat) (hn : n < 128) :
    (SInt.toS 32 (Loop.cI8 x) != (no_index (OfNat.ofNat n) : Achates.I32)) =
      !decide (x.val = n) := by
  rw [bne, Loop.toS_cI8_beq_lit x n hn]

/-- `toS_cI8_bne_lit`, as an equation. -/
theorem toS_cI8_eq_lit (x : Aeneas.Std.U8) (n : Nat) (hn : n < 128) :
    (SInt.toS 32 (Loop.cI8 x) = (no_index (OfNat.ofNat n) : Achates.I32)) = (x.val = n) :=
  Loop.toS_cI8_eq x n hn

/-- The test of a C loop that runs until it breaks (`while (1)`). -/
theorem one_ne_zero : ((1 : Achates.I32) != 0) = true := by decide

/-- The C side's `1` in `*s += 1`. -/
theorem toInt_one : Achates.SInt.toInt (1 : Achates.I32) = 1 := rfl

/-- Where a loop that moves the cursor `src` stands: every byte outside
the cursor's eight is as in `m`, the cursor points `pos` bytes into the
string, which is as it was, and `pos` is at most its length. -/
def At (m m' : Mem) (src : Ptr) (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (pos : Aeneas.Std.Usize) : Prop :=
  UnchangedIn m m' [(src, 8)] ∧ FieldIs m' src 0 Ptr (.obj b (o + (pos.val : Int))) ∧
    IsCStr m' (.obj b o) s ∧ pos.val ≤ s.length

/-- Where the loop starts: the statement's hypotheses on the cursor. -/
theorem At.start {m : Mem} {src : Ptr} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {pos : Aeneas.Std.Usize} (hf : FieldIs m src 0 Ptr (.obj b (o + (pos.val : Int))))
    (hs : IsCStr m (.obj b o) s) (hp : pos.val ≤ s.length) : At m m src b o s pos :=
  ⟨unchangedIn_refl _ _, hf, hs, hp⟩

/-- The cursor one byte on, from a place before the string's end: the
port's `pos + 1` is a `usize`, and the memory after the C side's store of
the moved pointer is where the loop stands at it. -/
theorem At.next {m m' : Mem} {bs : Nat} {os : Int} {b : Nat} {o : Int}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {pos : Aeneas.Std.Usize}
    (h : At m m' (.obj bs os) b o s pos)
    (hacc : AccessOk m' bs os (CVal.encode (Ptr.obj b (o + ((pos.val : Int) + 1)))).size 8 true)
    (hlt : pos.val < s.val.length) :
    ∃ pos', (pos + 1#usize : Aeneas.Std.Result Aeneas.Std.Usize) = .ok pos' ∧
      pos'.val = pos.val + 1 ∧
      At m (wr m' bs os (CVal.encode (Ptr.obj b (o + ((pos.val : Int) + 1))))) (.obj bs os)
        b o s pos' := by
  have hb : pos.val + 1 < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
    have := Loop.length_lt_usize s
    omega
  have hv := Aeneas.Std.UScalar.ofNatCore_val_eq hb
  refine ⟨_, Loop.usize_succ pos hb, hv, ?_⟩
  have hacc8 : AccessOk m' bs os 8 8 true := by rwa [CStr.size_encode_ptr] at hacc
  obtain ⟨hu, hf, hs, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := store_at (y := o + ((pos.val : Int) + 1)) hu hf hs hacc8
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [hv]
    simpa only [Nat.cast_add, Nat.cast_one] using h2
  · rw [hv]
    simp only [Aeneas.Std.Slice.length]
    omega

end Equiv.Cursor

/-- The loop rule at a loop that moves a cursor forward, in a function
whose port recurses on the position (`loop`, of the bytes and the
position): from the cursor's hypotheses `hf`, `hs`, `hp` (its pointer,
its string `s` at `.obj b o` in `m`, and its position), the invariant
`Equiv.Cursor.At`. A pass reads the byte at the cursor on both sides; it
ends where both sides return, and goes on where the C side stores the
cursor one byte on and the port recurses on `pos + 1` (`At.next`). -/
syntax "cursor_loop" "[" Lean.Parser.Tactic.simpLemma,* "]" term:max term:max term:max term:max
  term:max term:max term:max "(" &"loop" ":=" ident ")" : tactic
macro_rules
  | `(tactic| cursor_loop [$xs,*] $m $b $o $s $hf $hs $hp (loop := $f)) => do
    let eq := Lean.mkIdent (f.getId ++ `eq_1)
    `(tactic| (
      have hstart := Equiv.Cursor.At.start $hf $hs $hp
      obtain ⟨bs, os, hsrc⟩ := Equiv.Cursor.obj_of_fieldIs $hf
      subst hsrc
      refine ⟨($s).val.length + 2, fun fuel hfuel => ?_⟩
      simp only [StateT.run_bind, Equiv.except_bind_ok, $xs,*]
      loop_apply (rf := fun (pos : Aeneas.Std.Usize) => $f $s pos)
        (inv := fun _ m' (pos : Aeneas.Std.Usize) =>
          Equiv.Cursor.At $m m' (.obj bs os) $b $o $s pos)
        (post := fun _ m' (pos : Aeneas.Std.Usize) => Equiv.UnchangedIn $m m' [(.obj bs os, 8)] ∧
          Equiv.FieldIs m' (.obj bs os) 0 Achates.Ptr (.obj $b ($o + (pos.val : Int))))
        (measure := fun (pos : Aeneas.Std.Usize) => ($s).val.length + 1 - pos.val) (start := _)
      case step =>
        intro _ m' pos hinv
        have hinv' := hinv
        obtain ⟨hu, hf', hs', hle'⟩ := hinv'
        obtain ⟨-, hl⟩ := Equiv.fieldIs_zero.mp hf'
        rw [$eq:ident]
        try simp only [Equiv.Cursor.one_ne_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        try simp only [StateT.run_bind, Equiv.except_bind_ok, eq_self, ↓reduceIte, hl]
        repeat' (first
          | (fail_if_no_progress simp only [Equiv.Cursor.toInt_one])
          | (rw [Equiv.run_storeBytes_if])
          | (fail_if_no_progress simp (disch := decide) only [Equiv.Cursor.toS_cI8_bne_lit,
              Equiv.Cursor.toS_cI8_eq_lit, Equiv.Cursor.sext_cI8_eq] at *)
          | sym_step_loop)
        all_goals first
          | (with_reducible refine Equiv.pass_done ⟨hu, hf'⟩)
          | pass_leaf
          | (exfalso; simp_all; done)
          | (obtain ⟨pos', hp', hv, hat⟩ := Equiv.Cursor.At.next hinv
               (by first | assumption | (unfold Equiv.AccessOk; simp only [eq_self]; assumption))
               (by assumption)
             rw [hp']
             simp only [Aeneas.Std.bind_ok]
             exact Equiv.pass_yield pos' hat (by omega))
      case init => exact hstart
      case fuel => simp only [Aeneas.Std.Slice.length] at *; omega
      case rest =>
        intro a m'' y hpost
        rcases a with ⟨_ | _, _⟩ <;>
          simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, StateT.run_bind,
            Equiv.except_bind_ok] <;> exact hpost))
