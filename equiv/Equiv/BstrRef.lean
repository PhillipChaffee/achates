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
* `IsBstr.move_at`, `isBstr_at`, `block_frame`: a `bstr` in a memory where
  the 16 bytes changed, by the frame at the one block its bytes are in,
  which `other_facts` says is not theirs.
* `slot_run`: the loop tier's run with `joint_split`, which splits a test
  both sides make once and keeps the C side's overflow tests as written.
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

/-- 16 bytes at `p` the C side may write a `struct bstr` into: in a live
block it may write, aligned as a `struct bstr`. -/
def BstrSlot (m : Mem) (p : Ptr) : Prop :=
  ∃ b o, p = .obj b o ∧ AccessOk m b o 16 8 true

theorem BstrSlot.elim {m : Mem} {p : Ptr} (h : BstrSlot m p) :
    ∃ b o blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ b < m.blocks.size ∧
      blk.live = true ∧ 0 ≤ o ∧ o + 16 ≤ blk.data.size ∧ blk.readonly = false ∧
      o.toNat % 8 = 0 ∧ blk.align % 8 = 0 := by
  obtain ⟨b, o, hp, ha⟩ := h
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    obtain ⟨hl, h0, hn, hro, hal⟩ := ha
    have hal' : o.toNat % 8 = 0 ∧ blk.align % 8 = 0 := by
      rcases hal with hal | hal
      · omega
      · exact hal
    exact ⟨b, o, blk, hp, hb, (Array.getElem?_eq_some_iff.mp hb).1, hl, h0, hn, hro rfl, hal'.1,
      hal'.2⟩
  · exact ha.elim

theorem BstrSlot.access {m : Mem} {b : Nat} {o : Int} (h : BstrSlot m (.obj b o)) :
    AccessOk m b o 16 8 true := by
  obtain ⟨b', o', hp, ha⟩ := h
  cases hp
  exact ha

/-- `BstrSlot` in a memory that keeps the caller's blocks. -/
theorem BstrSlot.frame {m m' : Mem} {p : Ptr} (h : BstrSlot m p)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : BstrSlot m' p := by
  obtain ⟨b, o, hp, ha⟩ := h
  refine ⟨b, o, hp, ?_⟩
  have hlt := accessOk_lt ha
  unfold AccessOk at ha ⊢
  rw [hf b hlt]
  exact ha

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
theorem BstrIn.store {X : Array Block} {va : Array VaArgs} {vl : Array VaState} {vc w0 : Nat}
    {b : Nat} {o : Int} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (ha : AccessOk ⟨X, va, vl, vc, w0⟩ b o 16 8 true) (hv : IsBstr ⟨X, va, vl, vc, w0⟩ v s)
    (hov : OtherView (.obj b o) v) :
    BstrIn ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc, w0⟩ (.obj b o) s := by
  have h0 : 0 ≤ o := (accessOk_facts ha).1
  have hw : (⟨X.modify b fun blk => { blk with data := write blk.data o.toNat v.bytes }, va, vl,
      vc, w0⟩ : Mem) = wr ⟨X, va, vl, vc, w0⟩ b o v.bytes := by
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
    {va : Array VaArgs} {vl : Array VaState} {vc w0 : Nat} {b : Nat} {o : Int} {bs : Array MByte}
    (h : UnchangedIn m ⟨X, va, vl, vc, w0⟩ rs) (h0 : 0 ≤ o) (hc : Covers rs b o bs.size) :
    UnchangedIn m ⟨X.modify b fun blk => { blk with data := write blk.data o.toNat bs }, va, vl,
      vc, w0⟩ rs := by
  have := unchangedIn_wr_of h hc
  simpa [wr, h0] using this

/-- The frame of a function that writes the 16 bytes: the caller's memory
with the stores made, then a memory `Unchanged` from it. -/
theorem unchangedIn_and {m m1 M : Mem} {rs : List (Ptr × Nat)} {Q : Prop}
    (hin : UnchangedIn m m1 rs) (hU : Unchanged m1 M)
    (hq : (∀ i, i < m1.blocks.size → M.blocks[i]? = m1.blocks[i]?) → Q) :
    UnchangedIn m M rs ∧ Q :=
  ⟨unchangedIn_unchanged hin hU, hq (unchanged_frame hU)⟩

/-- A C side that ends with a call, as one that binds the call's result
and returns it: the form `call_step` takes. -/
theorem agree_tail_c {α β : Type} {R : α → Mem → β → Prop} {x : Except Err (α × Mem)}
    {r : Aeneas.Std.Result β} (h : Agree R (x >>= fun p => .ok p) r) : Agree R x r := by
  cases x <;> exact h

/-! ## A frame at one block: the 16 bytes' block changes, others do not -/

/-- The block `b` of `m`, in a memory `Unchanged` from one that holds it. -/
theorem unchanged_get_at {m₀ m' m : Mem} {b : Nat} (h : Unchanged m₀ m')
    (hf : m₀.blocks[b]? = m.blocks[b]?) (hb : b < m.blocks.size) :
    m'.blocks[b]? = m.blocks[b]? := by
  rw [Array.getElem?_eq_getElem hb] at hf ⊢
  exact Loop.unchanged_get h hf

/-- `Region` in a memory that holds the region's block. -/
theorem region_frame_at {m m' : Mem} {b : Nat} {o : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b o) bs) (hf : b < m.blocks.size → m'.blocks[b]? = m.blocks[b]?) :
    Region m' (.obj b o) bs := by
  obtain ⟨b', o', blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  exact ⟨_, _, blk, rfl, by rw [hf (Array.getElem?_eq_some_iff.mp hb).1, hb], hl, h0, hsz, hd⟩

/-- A `bstr` value whose members are known, in a memory that holds the
block its start points into. -/
theorem isBstr_at {m m' : Mem} {v : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} {b : Nat}
    {o : Int} (hsz : v.bytes.size = 16) (hp : Agg.get Ptr v 0 = .ok (.obj b o))
    (hl : Agg.get U64 v 8 = .ok (UInt.ofNat 64 s.length)) (hr : Region m (.obj b o) s.val)
    (hf : b < m.blocks.size → m'.blocks[b]? = m.blocks[b]?) : IsBstr m' v s :=
  ⟨hsz, _, hp, hl, region_frame_at hr hf⟩

/-- `IsBstr.move` with the frames at the block of the arguments' regions
alone: the memories may differ elsewhere, as at the 16 bytes a function
writes a `bstr` into. -/
theorem IsBstr.move_at {m m1 m2 : Mem} {args : List Agg} {r : Agg}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hs : SameBlock args r) (hr : IsBstr m1 r y)
    (hargs : ∀ a ∈ args, ∃ b o s, Agg.get Ptr a 0 = .ok (.obj b o) ∧ Region m (.obj b o) s ∧
      (b < m.blocks.size → m1.blocks[b]? = m.blocks[b]?) ∧
      (b < m.blocks.size → m2.blocks[b]? = m.blocks[b]?)) : IsBstr m2 r y := by
  obtain ⟨a, hm, b, o, o', ha, hrp⟩ := hs
  obtain ⟨b', o1, s, ha', hreg, f1, f2⟩ := hargs a hm
  have hb : b' = b := by
    have := ha'.symm.trans ha
    injection this with this
    injection this
  subst hb
  obtain ⟨_, _, blk0, he0, hb0, -⟩ := hreg
  cases he0
  have hlt : b' < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb0).1
  obtain ⟨hsz, p, hp, hl, hR⟩ := hr
  refine ⟨hsz, p, hp, hl, ?_⟩
  have hptr : p = .obj b' o' := by
    have := hp.symm.trans hrp
    injection this
  subst hptr
  obtain ⟨_, _, blk, he, hb1, rest⟩ := hR
  cases he
  exact ⟨b', o', blk, rfl, by rw [f2 hlt, ← f1 hlt, hb1], rest⟩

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

open Lean Elab Tactic Meta in
/-- `b ≠ b'` for each two blocks the hypotheses say are different:
`OtherView p v` where `v`'s start is known, and `OtherBlock p q`. Run
after the arguments are taken apart, so that `omega` sees them. -/
elab "other_facts" : tactic => withMainContext do
  let mut views : Array Expr := #[]
  let mut blocks : Array Expr := #[]
  let mut starts : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``Equiv.OtherView 2 then views := views.push d.toExpr
    else if ty.isAppOfArity ``Equiv.OtherBlock 2 then blocks := blocks.push d.toExpr
    else if let some (_, lhs, _) := ty.eq? then
      if lhs.getAppFn.constName? == some ``Achates.Agg.get then starts := starts.push d.toExpr
  for h in blocks do
    let hs ← Term.exprToSyntax h
    evalTactic (← `(tactic| try have := $hs _ _ _ _ rfl rfl))
  for h in views do
    let hs ← Term.exprToSyntax h
    for g in starts do
      let gs ← Term.exprToSyntax g
      evalTactic (← `(tactic| try have := $hs _ _ _ _ rfl $gs))

/-- A memory's block `b` as the normal form's pushes and stores leave it:
the pushes are after `b`, the stores at other blocks (`other_facts`). -/
macro "block_simp" : tactic => `(tactic|
    simp (disch := first | omega | (simp only [Array.size_push, Array.size_modify]; omega)) only
      [Array.getElem?_push, Array.getElem?_modify, Array.size_modify, Array.size_push,
        Equiv.ite_of_not])

/-- `m'.blocks[b]? = m.blocks[b]?`, `b` a block of the caller's that the
function does not write: by the normal form, or `Unchanged` from one. -/
macro "block_frame" : tactic => `(tactic| (
    try block_simp
    all_goals first
      | rfl
      | (exact Equiv.unchanged_frame (by assumption) _ (by omega))
      | (refine' Equiv.unchanged_get_at ?hU ?hf (by omega)
         case hU => unchanged_from_start
         case hf => (try block_simp); all_goals rfl)))

/-- A `bstr` in a memory where the 16 bytes may have changed: a callee's
result (`IsBstr.move_at`), or a value whose members are known
(`isBstr_at`), with the frame at the block its start points into. -/
macro "slot_isbstr" : tactic => `(tactic| first
    | assumption
    | (refine' Equiv.IsBstr.move_at (m := $(Lean.mkIdent `m)) ?hs ?hr ?hargs
       case hr => assumption
       case hs => assumption
       case hargs =>
         intro a ha
         simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
         subst ha
         exact ⟨_, _, _, by with_reducible assumption, by assumption, fun _ => by block_frame,
           fun _ => by block_frame⟩)
    | (refine Equiv.isBstr_at (m := $(Lean.mkIdent `m)) (by assumption)
         (by with_reducible assumption) (by assumption) (by assumption) fun _ => ?_
       block_frame))

/-- `BstrIn` in the normal form: the caller's, or a `bstr` a callee
returned stored there. -/
macro "slot_bstr" : tactic => `(tactic| first
    | assumption
    | (refine Equiv.BstrIn.store ?ha ?hv ?hov
       case ha =>
         first
           | exact Equiv.BstrIn.access (by assumption)
           | exact Equiv.BstrSlot.access (by assumption)
       case hv => slot_isbstr
       case hov =>
         refine Equiv.OtherView.same ?_ (by assumption)
         intro a ha
         simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
         subst ha
         assumption))

/-- Takes a `BstrSlot` hypothesis `h` apart: the block `h_b`, offset `h_o`
and the facts of the block, and the block as none of the locals. -/
macro "slot_cases " h:ident : tactic => do
  let mk (s : String) := Lean.mkIdent (Lean.Name.mkSimple (h.getId.toString ++ s))
  `(tactic| (
      obtain ⟨$(mk "_b"), $(mk "_o"), $(mk "_blk"), $(mk "_eq"), $(mk "_get"), $(mk "_lt"),
        $(mk "_live"), $(mk "_o0"), $(mk "_osz"), $(mk "_ro"), $(mk "_al"), $(mk "_bal")⟩ :=
        Equiv.BstrSlot.elim $h:ident
      subst $(mk "_eq")
      obtain ⟨_, _, _, _, _, _, _, _⟩ := Equiv.old_block_facts $(mk "_lt")))

open Lean Elab Tactic Meta in
/-- Succeeds when the goal is an application of the constant `c`. -/
elab "target_is " c:ident : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some n := t.consumeMData.getAppFn.constName? | throwError "target_is: no constant"
  unless n == (← realizeGlobalConstNoOverloadWithInfo c) do
    throwError "target_is: the goal is not `{c}`"

/-- A callee's hypothesis about a `bstr` through a pointer, at a call:
`BstrIn` or `BstrSlot` of the caller's, in the memory at the call; or the
16 bytes in another block than a `bstr` a callee returned. -/
macro_rules
  | `(tactic| bstr_arg) => `(tactic| first
      | (target_is Equiv.IsBstr
         slot_isbstr)
      | (target_is Equiv.BstrIn
         refine Equiv.BstrIn.frame (m := $(Lean.mkIdent `m)) (by assumption) ?_
         loop_frame)
      | (target_is Equiv.BstrSlot
         refine Equiv.BstrSlot.frame (m := $(Lean.mkIdent `m)) (by assumption) ?_
         loop_frame)
      | (target_is Equiv.OtherView
         refine Equiv.OtherView.ptr ?_ (by assumption)
         intro q hq
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
         subst hq
         assumption)
      | (target_is Equiv.OtherView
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
elab "slot_store_leaf" : tactic => do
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
    unless a.isAppOfArity ``Achates.Mem.mk 5 do throwError "slot_leaf: not a normal form"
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
          | (target_is Equiv.IsBstr; slot_isbstr)
          | (target_is And; refine And.intro ?_ ?_)
          | rfl
          | decide))))

/-- A leaf where a callee wrote the 16 bytes and the function returns what
the callee returned: the callee's frame after the caller's `Unchanged`
one, and the callee's result relation. -/
macro "slot_call_leaf" : tactic => `(tactic| (
    simp only [Equiv.agree_ok_ok, Equiv.except_pure, StateT.run_pure, Equiv.except_bind_ok]
    refine And.intro ?_ ?_
    · first
      | assumption
      | exact Equiv.unchanged_unchangedIn (by assumption) (by assumption)
    · repeat' (first | assumption | (refine And.intro ?_ ?_))))

/-- The first step of a side: what a run of binds starts with. -/
partial def Equiv.Slot.head (e : Lean.Expr) : Lean.Expr :=
  if e.isAppOfArity ``Bind.bind 6 then head (e.getArg! 4)
  else if e.isAppOfArity ``Aeneas.Std.bind 4 then head (e.getArg! 2)
  else e

open Lean Elab Tactic Meta in
/-- A test at the start of a side, kept as written (`hsplit`):
* a test a hypothesis already decides is taken that way, with no split;
* a test both sides make (as C's `x + 1` and the port's checked `x + 1`
  test for overflow) is split once, for both;
* the C side's overflow test is split alone, its hypothesis as written, so
  that the port's same test, met later, is taken by the first rule.
`split` would instead split each side's test apart and rewrite their
hypotheses, leaving a path where both pass on which the run first tries,
at length, to prove the path impossible. -/
elab "joint_split" : tactic => withMainContext do
  let goal := (← instantiateMVars (← getMainTarget)).consumeMData
  unless goal.isAppOfArity ``Equiv.Agree 5 do throwError "joint_split: not an `Agree` goal"
  let test (e : Expr) : Option Expr :=
    if e.isAppOfArity ``ite 5 then some (e.getArg! 1).consumeMData else none
  let c := test (Equiv.Slot.head (goal.getArg! 3))
  let r := test (Equiv.Slot.head (goal.getArg! 4))
  for t in [r, c] do
    let some p := t | continue
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty := (← instantiateMVars d.type).consumeMData
      if ty == p || ty == mkNot p then
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| first | simp only [if_pos $h] | simp only [if_neg $h]))
        return
  let some p := c | throwError "joint_split: the C side does not start with a test"
  unless r == some p || (p.find? (·.isConstOf ``BitVec.saddOverflow)).isSome do
    throwError "joint_split: no test to split as written"
  let ps ← Term.exprToSyntax p
  evalTactic (← `(tactic|
    by_cases hsplit : $ps <;> first | simp only [if_pos hsplit] | simp only [if_neg hsplit]))

/-- The loop tier's run (`calls_run`) for a function with a `bstr` through
a pointer: `(int)len` as the port's `len as i32` (`i32_toS_len`), so that
the two sides' tests of it are one, and the tests of `joint_split` before
`split`. -/
macro "slot_run" : tactic => `(tactic| (
    repeat' (first
      | call_facts
      | (simp only [Equiv.hcast_len_sub, Equiv.hcast_zero_sub_len, Equiv.Loop.sofBool_bne0,
          Equiv.Loop.i32_toS_len])
      | store_under
      | rw [Equiv.Loop.sadd_one]
      | joint_split
      | ((fail_if_success at_loop); sym_step_loop)
      | (refine Equiv.agree_tail ?_
         first | call_step | (simp only [bind_assoc]; call_step))
      | lit_call_step
      | (simp only [bind_assoc]; lit_call_step)
      | (simp only [Prod.fst, Prod.snd]))))

/-- A leaf of a function that takes a `struct bstr` through a pointer. -/
macro "slot_leaf" : tactic => `(tactic| first
    | slot_store_leaf
    | slot_call_leaf
    | (refine Equiv.agree_tail_c ?_
       call_step
       slot_call_leaf))
