import Equiv.OffsetsCalls
import Equiv.Write
/-!
A `bstr` the C side reads and writes through a pointer, where the port
takes the slice and returns the new one: `bstr_eatstart(&s, prefix)`
leaves the rest of `s` in `s`, the port's `bstr_eatstart(s, prefix)`
returns it.

* `BstrIn m p s`: the 16 bytes at `p` are a `struct bstr` of `m` that the
  C side may read and write, and it holds the slice `s` in a block other
  than `p`'s (`OtherView`). `OtherBlock`: two pointers into different
  blocks, for a C string argument next to such a pointer.
* `bstr_in_cases`: such a hypothesis taken apart for the loop tier's steps:
  the block of `p`, the bytes there, the two members as reads of them, and
  the block of `p` as none of the locals the function pushes.
* `BstrIn.frame`, `BstrIn.store`: the fact carried to a memory that keeps
  the caller's blocks, and made by a store of a whole `bstr`.
* `slot_leaf`: a leaf of such a function. The memory the function leaves
  is `Unchanged` from the caller's with the stores into the `bstr` made
  (`slot_pop`); those stores keep `UnchangedIn` for the 16 bytes.
-/
open Achates
namespace Equiv

/-- The block `p` points into is not the one the start of the `bstr`
value `v` points into. -/
def OtherView (p : Ptr) (v : Agg) : Prop :=
  ∀ b o b' o', p = .obj b o → Agg.get Ptr v 0 = .ok (.obj b' o') → b ≠ b'

/-- `p` and `q` point into different blocks. -/
def OtherBlock (p q : Ptr) : Prop :=
  ∀ b o b' o', p = .obj b o → q = .obj b' o' → b ≠ b'

/-- The 16 bytes at `p` are a `struct bstr` of `m` that the C side may read
and write, and it holds the slice `s` in a block other than `p`'s. -/
def BstrIn (m : Mem) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  ∃ b o v, p = .obj b o ∧ AccessOk m b o 16 8 true ∧ bytesAt m b o 16 = v.bytes ∧
    IsBstr m v s ∧ OtherView p v

theorem extract_extract16 (d : Array MByte) (a k n : Nat) (h : k + n ≤ 16) :
    (d.extract a (a + 16)).extract k (k + n) = d.extract (a + k) (a + k + n) := by
  rw [Array.extract_extract]
  congr 1
  omega

/-- What `BstrIn` holds, as the loop tier's steps use it: the block, the
bytes, and the two members as reads of the bytes. -/
theorem BstrIn.elim {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : BstrIn m p s) :
    ∃ b o v blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ b < m.blocks.size ∧
      blk.live = true ∧ 0 ≤ o ∧ o + 16 ≤ blk.data.size ∧ blk.readonly = false ∧
      o.toNat % 8 = 0 ∧ blk.align % 8 = 0 ∧ blk.data.extract o.toNat (o.toNat + 16) = v.bytes ∧
      CVal.decode (α := Ptr) (blk.data.extract o.toNat (o.toNat + 8)) = Agg.get Ptr v 0 ∧
      CVal.decode (α := U64) (blk.data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
        Agg.get U64 v 8 ∧
      IsBstr m v s ∧ OtherView p v := by
  obtain ⟨b, o, v, hp, ha, hby, hv, hov⟩ := h
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    obtain ⟨hl, h0, hn, hro, hal⟩ := ha
    have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [bytesAt, blockOf_eq hb] at hby
    have hal' : o.toNat % 8 = 0 ∧ blk.align % 8 = 0 := by
      rcases hal with hal | hal
      · omega
      · exact hal
    have h8 : (o + 8).toNat = o.toNat + 8 := by omega
    refine ⟨b, o, v, blk, hp, hb, hlt, hl, h0, hn, hro rfl, hal'.1, hal'.2, hby, ?_, ?_, hv, hov⟩
    · show _ = CVal.decode (v.bytes.extract 0 (0 + 8))
      rw [← hby, extract_extract16 _ _ 0 8 (by omega)]
      simp only [Nat.add_zero]
    · show _ = CVal.decode (v.bytes.extract 8 (8 + 8))
      rw [← hby, extract_extract16 _ _ 8 8 (by omega), h8]
  · exact ha.elim

/-- A block of the caller's is none of the locals pushed after its blocks:
the tests `Array.getElem?_push` and `Array.getElem?_modify` leave. -/
theorem old_block_facts {b n : Nat} (h : b < n) :
    (b = n) = False ∧ (b = n + 1) = False ∧ (b = n + 1 + 1) = False ∧
      (b = n + 1 + 1 + 1) = False ∧ (n = b) = False ∧ (n + 1 = b) = False ∧
      (n + 1 + 1 = b) = False ∧ (n + 1 + 1 + 1 = b) = False := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact eq_false (by omega)

theorem BstrIn.access {m : Mem} {b : Nat} {o : Int} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m (.obj b o) s) : AccessOk m b o 16 8 true := by
  obtain ⟨b', o', v, hp, ha, -⟩ := h
  cases hp
  exact ha

/-- `BstrIn` in a memory that keeps the caller's blocks. -/
theorem BstrIn.frame {m m' : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BstrIn m p s) (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    BstrIn m' p s := by
  obtain ⟨b, o, v, hp, ha, hby, hv, hov⟩ := h
  have hlt := accessOk_lt ha
  obtain ⟨hsz, q, hq, hl, hr⟩ := hv
  refine ⟨b, o, v, hp, ?_, ?_, ⟨hsz, q, hq, hl, region_frame hr hf⟩, hov⟩
  · unfold AccessOk at ha ⊢
    rw [hf b hlt]
    exact ha
  · simp only [bytesAt, blockOf, hf b hlt] at hby ⊢
    exact hby

/-- A store of a whole `bstr` value into the 16 bytes: they hold it after,
and its slice, in another block, is as it was. The memory is written with
its fields, as the run's normal form has it. -/
theorem BstrIn.store {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc : Nat}
    {b : Nat} {o : Int} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (ha : AccessOk ⟨X, va, vl, vc⟩ b o 16 8 true) (hv : IsBstr ⟨X, va, vl, vc⟩ v s)
    (hov : OtherView (.obj b o) v) :
    BstrIn ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc⟩ (.obj b o) s := by
  have h0 : 0 ≤ o := (accessOk_facts ha).1
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc⟩ : Mem) = wr ⟨X, va, vl, vc⟩ b o v.bytes := by
    simp [wr, h0]
  rw [hw]
  obtain ⟨hsz, q, hq, hl, hr⟩ := hv
  obtain ⟨qb, qo, rfl⟩ := region_obj hr
  refine ⟨b, o, v, rfl, (accessOk_wr _ b o v.bytes b o 16 8 true).mpr ha, ?_,
    ⟨hsz, _, hq, hl, region_wr_apart hr ?_⟩, hov⟩
  · unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨-, -, hn, -, -⟩ := ha
      simp only [bytesAt, blockOf, wr_getElem?, h0, true_and, ite_true, hb, Option.map_some,
        Option.getD_some]
      exact Loop.extract_write_same _ _ _ _ (by omega) (by omega)
    · exact ha.elim
  · simp only [ApartAt]
    exact Or.inl (Ne.symm (hov b o qb qo rfl hq))

/-- A `bstr` that points into the block of a `bstr` that is in another
block than `p`'s is in another block too. -/
theorem OtherView.same {p : Ptr} {args : List Agg} {r : Agg}
    (ho : ∀ a ∈ args, OtherView p a) (hs : SameBlock args r) : OtherView p r := by
  obtain ⟨a, ha, b, o, o', hag, hr⟩ := hs
  intro b1 o1 b2 o2 hp hr'
  rw [hr] at hr'
  injection hr' with hr'
  injection hr' with hb
  subst hb
  exact ho a ha b1 o1 b o hp hag

/-- `OtherView` for the result of `bstr0` on a C string in another block. -/
theorem OtherView.ptr {p : Ptr} {ps : List Ptr} {r : Agg}
    (ho : ∀ q ∈ ps, OtherBlock p q) (hs : PtrBlock ps r) : OtherView p r := by
  obtain ⟨b, o, o', hm, hr⟩ := hs
  intro b1 o1 b2 o2 hp hr'
  rw [hr] at hr'
  injection hr' with hr'
  injection hr' with hb
  subst hb
  exact ho _ hm b1 o1 b o hp rfl

/-! ## The frame: the 16 bytes may change -/

theorem unchangedIn_unchanged {m m1 m2 : Mem} {rs : List (Ptr × Nat)} (h1 : UnchangedIn m m1 rs)
    (h2 : Unchanged m1 m2) : UnchangedIn m m2 rs := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨by omega, fun i hi => ?_, fun i hi hk => ?_⟩
  · obtain ⟨blk', h1', h2', h3', h4'⟩ := a2 i hi
    have hi1 : i < m1.blocks.size := by omega
    have he : m1.blocks[i] = blk' := by
      rw [Array.getElem?_eq_getElem hi1] at h1'
      exact Option.some.inj h1'
    exact ⟨blk', by rw [b2 i hi1, he], h2', h3', h4'⟩
  · by_cases hi1 : i < m1.blocks.size
    · have := b2 i hi1
      rw [Array.getElem?_eq_getElem hi] at this
      rw [Option.some.inj this]
      exact a3 i hi1 hk
    · exact b3 i hi (by omega)

theorem unchanged_unchangedIn {m m1 m2 : Mem} {rs : List (Ptr × Nat)} (h1 : Unchanged m m1)
    (h2 : UnchangedIn m1 m2 rs) : UnchangedIn m m2 rs := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨by omega, fun i hi => ?_, fun i hi hk => ?_⟩
  · have hi1 : i < m1.blocks.size := by omega
    have he : m1.blocks[i] = m.blocks[i] := by
      have := a2 i hi
      rw [Array.getElem?_eq_getElem hi1] at this
      exact Option.some.inj this
    obtain ⟨blk', h1', h2', h3', h4'⟩ := b2 i hi1
    rw [he] at h2' h3'
    refine ⟨blk', h1', h2', h3', fun j hj => ?_⟩
    rw [h4' j hj, he]
  · by_cases hi1 : i < m1.blocks.size
    · obtain ⟨blk', h1', h2', -, -⟩ := b2 i hi1
      have := a3 i hi1 hk
      rw [Array.getElem?_eq_getElem hi] at h1'
      rw [Option.some.inj h1']
      rw [← h2'] at this
      exact this
    · exact b3 i hi (by omega)

/-- A store inside one of the regions keeps `UnchangedIn`, as the run's
normal form writes the memory: with its fields. -/
theorem unchangedIn_write {m : Mem} {rs : List (Ptr × Nat)} {X : Array Block}
    {va : Array VaArgs} {vl : Array VaState} {vc : Nat} {b : Nat} {o : Int} {bs : Array MByte}
    (h : UnchangedIn m ⟨X, va, vl, vc⟩ rs) (h0 : 0 ≤ o) (hc : Covers rs b o bs.size) :
    UnchangedIn m ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat bs }, va, vl,
      vc⟩ rs := by
  have := unchangedIn_wr_of h hc
  simpa [wr, h0] using this

/-- The frame of a function that writes the 16 bytes: the caller's memory
with the stores made, then a memory `Unchanged` from it. -/
theorem unchangedIn_and {m m1 M : Mem} {rs : List (Ptr × Nat)} {Q : Prop}
    (hin : UnchangedIn m m1 rs) (hU : Unchanged m1 M)
    (hq : (∀ i, i < m1.blocks.size → M.blocks[i]? = m1.blocks[i]?) → Q) :
    UnchangedIn m M rs ∧ Q :=
  ⟨unchangedIn_unchanged hin hU, hq (unchanged_frame hU)⟩

end Equiv

open Lean Elab Tactic Meta in
/-- The blocks of a normal form without the locals pushed after the
caller's and the stores into them: what is left is the caller's blocks
with the stores into its blocks, each at a block named by a variable. -/
partial def Equiv.Slot.stripLocals (e : Expr) : Expr :=
  if e.isAppOfArity ``Array.push 3 then stripLocals (e.getArg! 1)
  else if e.isAppOfArity ``Array.modify 4 && !(e.getArg! 2).isFVar then
    stripLocals (e.getArg! 1)
  else e

/-- Takes a `BstrIn` hypothesis `h` apart: the block `h_b`, offset `h_o`
and bytes `h_bytes` of the 16 bytes, the members as reads (`h_f0`,
`h_f8`), the `bstr` value there (`h_view`, by `bstr_cases`), and the block
as none of the locals. `h_keep` keeps the whole. -/
macro "bstr_in_cases " h:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (h.getId.toString ++ s))
  `(tactic| (
      have $(mk "_keep") := $h:ident
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_v"), $(mk "_blk"), $(mk "_eq"), $(mk "_get"),
        $(mk "_lt"), $(mk "_live"), $(mk "_o0"), $(mk "_osz"), $(mk "_ro"), $(mk "_al"),
        $(mk "_bal"), $(mk "_bytes"), $(mk "_f0"), $(mk "_f8"), $(mk "_view"),
        $(mk "_other")⟩ := Equiv.BstrIn.elim $h:ident
      subst $(mk "_eq")
      obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts $(mk "_lt")
      bstr_cases $(mk "_view")))

/-- `pop_frame`, from a normal form with stores into the caller's blocks:
the sizes compared after `Array.size_modify`. -/
macro "slot_pop" : tactic => `(tactic| (
    refine Equiv.Loop.unchanged_of_but ?_
    repeat (refine Equiv.Loop.but_kill ?_ (by simp only [Array.size_modify]; omega))
    refine Equiv.Loop.but_trans ?_ (by unchanged_from_start)
    repeat (first
      | (refine Equiv.Loop.but_push ?_ ?_
         on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
           List.not_mem_nil, or_false, or_true, true_or] <;> omega))
      | (refine Equiv.Loop.but_modify ?_ ?_ ?_
         on_goal 2 => (simp only [Array.size_modify]; omega)
         on_goal 2 => (simp only [Array.size_push, Array.size_modify, List.mem_cons,
           List.not_mem_nil, or_false, or_true, true_or] <;> omega)))
    exact Equiv.Loop.but_refl _ _))

/-- `UnchangedIn` from the caller's memory to the normal form with the
stores into the 16 bytes made. -/
macro "slot_written" : tactic => `(tactic| (
    repeat (refine Equiv.unchangedIn_write ?_ (by omega) (by
      simp only [Equiv.Covers, true_and, and_true, or_false, Equiv.Loop.size_encode_uint,
        Nat.reduceDiv, *] <;> omega))
    exact Equiv.unchangedIn_refl _ _))

/-- `BstrIn` in the normal form: the caller's, or a `bstr` a callee
returned stored there. -/
macro "slot_bstr" : tactic => `(tactic| first
    | assumption
    | (refine Equiv.BstrIn.store ?ha ?hv ?hov
       case ha => exact Equiv.BstrIn.access (by assumption)
       case hv =>
         refine' Equiv.IsBstr.move (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs ?f1 ?f2
         case hr => assumption
         case hs => assumption
         case hargs =>
           intro a ha
           simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
           subst ha
           exact ⟨_, _, _, by with_reducible assumption, by assumption⟩
         case f1 => loop_frame
         case f2 => exact fun _ _ => rfl
       case hov =>
         refine Equiv.OtherView.same ?_ (by assumption)
         intro a ha
         simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
         subst ha
         assumption))

open Lean Elab Tactic Meta in
/-- A leaf of a function that leaves a `bstr` in 16 bytes it was given:
the memory it leaves is `Unchanged` from the normal form the run left
without its locals (`slot_pop`), which is the caller's memory with the
stores into the 16 bytes made (`slot_written`); then the result and each
`BstrIn` (`slot_bstr`). -/
elab "slot_leaf" : tactic => do
  evalTactic (← `(tactic| simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure,
    Equiv.except_bind_ok]))
  withMainContext do
    let goal ← instantiateMVars (← getMainTarget)
    let some ui := goal.find? (·.isAppOfArity ``Equiv.UnchangedIn 3)
      | throwError "slot_leaf: no `UnchangedIn` in the goal"
    let mem := ui.getArg! 1
    let mut found : Option Expr := none
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      unless ty.isAppOfArity ``Equiv.Unchanged 2 do continue
      if (ty.getArg! 0).isFVar then continue
      if (mem.find? (· == ty.getArg! 1)).isSome then found := some (ty.getArg! 0)
    let some a := found | throwError "slot_leaf: no memory the run left"
    unless a.isAppOfArity ``Achates.Mem.mk 4 do throwError "slot_leaf: not a normal form"
    let m1 ← Term.exprToSyntax (mkAppN a.getAppFn #[Equiv.Slot.stripLocals (a.getArg! 0),
      a.getArg! 1, a.getArg! 2, a.getArg! 3])
    evalTactic (← `(tactic| (
      refine Equiv.unchangedIn_and (m1 := $m1) ?hin ?hU ?hrest
      case hU => slot_pop
      case hin => slot_written
      case hrest =>
        intro hf
        repeat' (first
          | (refine Equiv.BstrIn.frame ?_ hf; slot_bstr)
          | (refine And.intro ?_ ?_)
          | rfl
          | decide))))
