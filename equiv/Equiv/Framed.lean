import Equiv.TaLoop
import Equiv.OffsetsCalls
/-!
A function's frame: the blocks of its locals, pushed after the caller's
blocks in the order the function makes them (`framed m fr`). Its steps
name the frame's blocks by their place in `fr`, so a store into a local
changes one element of the list, a load reads one, and where the frame
ends (`Mem.popFrame`) each element is ended. The caller's blocks stay as
they were (`sameOld_framed`), so what the statement says of them holds in
the frame too: the static objects, a talloc parent, a talloc buffer.

The steps take the memory up to `Unchanged`: a callee that returns may
leave blocks of its own after the frame, ended.

`taGrown_popFrame`: a callee grew a talloc buffer of the caller while the
frame was live (`TaGrown`), and the frame ends: then the memory is the
caller's with the buffer grown, as the caller's statement says.
-/
namespace Equiv
open Achates

/-- The caller's memory `m` with the blocks `fr` of a function's locals
pushed after its own, in order. -/
def framed (m : Mem) (fr : List Block) : Mem := { m with blocks := m.blocks ++ fr.toArray }

/-- A new local of `n` undefined bytes with alignment `al`. -/
def localBlk (n al : Nat) : Block :=
  { data := Array.replicate n .undef, align := al, kind := .stack }

section
variable {m m' : Mem} {fr : List Block}

@[simp] theorem framed_nil (m : Mem) : framed m [] = m := by
  simp [framed]

theorem framed_size : (framed m fr).blocks.size = m.blocks.size + fr.length := by
  simp [framed]

theorem framed_old {i : Nat} (hi : i < m.blocks.size) :
    (framed m fr).blocks[i]? = m.blocks[i]? := by
  simp only [framed]
  exact Array.getElem?_append_left hi

theorem framed_new (j : Nat) : (framed m fr).blocks[m.blocks.size + j]? = fr[j]? := by
  simp only [framed]
  rw [Array.getElem?_append_right (by omega)]
  simp

theorem sameOld_framed : SameOld m (framed m fr) := fun _ hi => framed_old hi

theorem framed_push (blk : Block) :
    ({ framed m fr with blocks := (framed m fr).blocks.push blk } : Mem) =
      framed m (fr ++ [blk]) := by
  simp [framed]

/-- A new local, as the frame's next block. -/
theorem s_alloca_framed (n al : Nat) (h : n < Mem.allocLimit) :
    (Mem.alloca n al).run (framed m fr) =
      .ok (.obj (m.blocks.size + fr.length) 0, framed m (fr ++ [localBlk n al])) := by
  rw [s_alloca n al _ h, framed_size, framed_push]
  rfl

theorem framed_modify (j : Nat) (f : Block → Block) :
    ({ framed m fr with blocks := (framed m fr).blocks.modify (m.blocks.size + j) f } : Mem) =
      framed m (fr.modify j f) := by
  simp only [framed]
  congr 1
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_modify]
  by_cases hi : i < m.blocks.size
  · rw [if_neg (by omega), Array.getElem?_append_left hi, Array.getElem?_append_left hi]
  · obtain ⟨k, rfl⟩ : ∃ k, i = m.blocks.size + k := ⟨i - m.blocks.size, by omega⟩
    rw [Array.getElem?_append_right (by omega), Array.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left, List.getElem?_toArray, List.getElem?_modify]
    by_cases hk : j = k
    · subst hk
      simp
    · rw [if_neg (by omega)]
      simp [hk]

/-- The block of the frame's local `j`. -/
theorem framed_blockOf {j : Nat} {blk : Block} (h : fr[j]? = some blk) :
    blockOf (framed m fr) (m.blocks.size + j) = blk :=
  blockOf_eq (by rw [framed_new]; exact h)

/-- Access to the frame's local `j`, as its block allows it. -/
theorem accessOk_framed {j : Nat} {blk : Block} {off : Int} {n al : Nat} {w : Bool}
    (h : fr[j]? = some blk) :
    AccessOk (framed m fr) (m.blocks.size + j) off n al w ↔
      (blk.live = true ∧ 0 ≤ off ∧ off + n ≤ blk.data.size ∧ (w = true → blk.readonly = false) ∧
        (al ≤ 1 ∨ (off.toNat % al = 0 ∧ blk.align % al = 0))) := by
  unfold AccessOk
  rw [framed_new, h]

theorem addOk_framed {j : Nat} {blk : Block} {off : Int} {es : Nat} {i : Int}
    (h : fr[j]? = some blk) :
    AddOk (framed m fr) (m.blocks.size + j) off es i ↔
      (blk.live = true ∧ 0 ≤ off + i * es ∧ off + i * es ≤ blk.data.size) := by
  unfold AddOk
  rw [framed_new, h]

/-- A store into the frame's local `j`. -/
theorem store_framed {j : Nat} {off : Int} {bs : Array MByte} {al : Nat}
    (hU : Unchanged (framed m fr) m')
    (ha : AccessOk (framed m fr) (m.blocks.size + j) off bs.size al true) :
    ∃ m'', (Mem.storeBytes (.obj (m.blocks.size + j) off) bs al).run m' = .ok ((), m'') ∧
      Unchanged (framed m (fr.modify j fun blk => { blk with data := write blk.data off.toNat bs }))
        m'' := by
  refine ⟨_, s_storeBytes (Loop.unchanged_access hU ha), ?_⟩
  have := unchanged_modify hU (accessOk_lt ha)
    (fun blk => { blk with data := write blk.data off.toNat bs })
  rwa [framed_modify] at this

/-- Every block of the caller's memory is in a memory `Unchanged` from the
frame's, as it was. -/
theorem sameOld_framed_unchanged (hU : Unchanged (framed m fr) m') : SameOld m m' := fun i hi => by
  rw [sameOld_of_unchanged hU i (by rw [framed_size]; omega), framed_old hi]

theorem staticsReady_framed {init : M Unit} (hs : StaticsReady init m)
    (hU : Unchanged (framed m fr) m') : StaticsReady init m' := by
  obtain ⟨m0, h0, hx⟩ := hs
  refine ⟨m0, h0, ?_, fun i hi => ?_⟩
  · have h1 := hU.1
    have h2 := hx.1
    rw [framed_size] at h1
    omega
  · rw [sameOld_framed_unchanged hU i (Nat.lt_of_lt_of_le hi hx.1), hx.2 i hi]

theorem tallocParent_framed {ctx : Ptr} (h : TallocParent m ctx)
    (hU : Unchanged (framed m fr) m') : TallocParent m' ctx :=
  tallocParent_frame h (sameOld_framed_unchanged hU)

theorem taBstr_framed {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaBstr m p q v)
    (hU : Unchanged (framed m fr) m') : TaBstr m' p q v :=
  taBstr_same (sameOld_framed_unchanged hU) h

theorem taFits_framed {q : Ptr} {v : List Aeneas.Std.U8} {n : Nat} (hq : TaBuf m q v)
    (hf : TaFits m q n) (hU : Unchanged (framed m fr) m') : TaFits m' q n :=
  taFits_same (sameOld_framed_unchanged hU) hq hf

/-- A pointer into a block of the caller's memory, or NULL. -/
def InMem (m : Mem) (p : Ptr) : Prop := ∀ b o, p = .obj b o → b < m.blocks.size

theorem inMem_of_taBstr {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaBstr m p q v) :
    InMem m p ∧ InMem m q := by
  obtain ⟨⟨b, o, rfl, ha⟩, -, -, hq, -⟩ := h
  refine ⟨fun b' o' he => ?_, fun b' o' he => ?_⟩
  · cases he
    exact accessOk_lt ha
  · rcases hq with ⟨rfl, -⟩ | ⟨⟨b2, blk, rfl, hb, -⟩, -⟩
    · cases he
    · cases he
      exact (Array.getElem?_eq_some_iff.mp hb).1

/-- A `bstr` whose bytes are in the frame is apart from a `struct bstr`
of the caller's memory and from its buffer. -/
theorem taApart_framed {p q : Ptr} {a : Agg} {j : Nat} {o : Int}
    (hp : InMem m p) (hq : InMem m q) (ha : Agg.get Ptr a 0 = .ok (.obj (m.blocks.size + j) o)) :
    TaApart p q a := by
  refine ⟨fun b o' b' o2 he hg => ?_, fun b o' b' o2 he hg => ?_⟩
  · rw [ha] at hg
    cases hg
    have := hp b o' he
    omega
  · rw [ha] at hg
    cases hg
    have := hq b o' he
    omega

/-- The blocks of the frame's locals, as `Mem.popFrame` takes them: the
`n` blocks from `k` on. -/
def frameOf (k n : Nat) : List Ptr := (List.range n).map fun j => .obj (k + j) 0

theorem frameOf_succ (k n : Nat) : frameOf k (n + 1) = frameOf k n ++ [.obj (k + n) 0] := by
  simp [frameOf, List.range_succ]

/-- The blocks after `Mem.popFrame` of the `n` blocks from `k`: those
ended, the others as they were. `g` is the step of the fold, as
`s_popFrame` writes it. -/
theorem popFrame_blocks (g : Array Block → Ptr → Array Block)
    (hg : ∀ bs b o, g bs (.obj b o) = bs.modify b kill) (bs : Array Block) (k n : Nat) :
    (frameOf k n).foldl g bs =
      Array.ofFn (n := bs.size) fun i => if k ≤ i.val ∧ i.val < k + n then kill bs[i] else bs[i] := by
  induction n with
  | zero =>
    simp only [frameOf, List.range_zero, List.map_nil, List.foldl_nil]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      rw [if_neg (by omega)]
      rfl
  | succ n ih =>
    rw [frameOf_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, hg]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_modify, Array.getElem_ofFn]
      by_cases h3 : k + n = i
      · subst h3
        simp
      · rw [if_neg h3]
        by_cases h4 : k ≤ i ∧ i < k + n
        · rw [if_pos h4, if_pos (by omega)]
        · rw [if_neg h4, if_neg (by omega)]

/-- Where the frame ends after a callee grew the caller's talloc buffer
(`TaGrown`) while it was live: the memory is the caller's with the buffer
grown. The frame's blocks are locals, which no talloc block has as its
parent. -/
theorem taGrown_popFrame {m1 m2 m3 : Mem} {p q : Ptr} (hU : Unchanged (framed m fr) m1)
    (hq : InMem m q) (hg : TaGrown m1 m2 p q)
    (h3 : (Mem.popFrame (frameOf m.blocks.size fr.length)).run m2 = .ok ((), m3)) :
    TaGrown m m3 p q := by
  rw [s_popFrame, popFrame_blocks _ (fun _ _ _ => rfl)] at h3
  cases h3
  obtain ⟨hsz, hold, hnew⟩ := hg
  have hs1 : m.blocks.size + fr.length ≤ m1.blocks.size := by
    have := hU.1
    rw [framed_size] at this
    exact this
  have ho := sameOld_framed_unchanged hU
  refine ⟨by simp; omega, fun i hi hpq => ?_, fun i hi hc hl => ?_⟩
  · have hi1 : i < m1.blocks.size := by omega
    have hm1 : m1.blocks[i] = m.blocks[i] :=
      Option.some.inj (by rw [← Array.getElem?_eq_getElem, ← Array.getElem?_eq_getElem hi]; exact ho i hi)
    obtain ⟨blk', hb', rest⟩ := hold i hi1 hpq
    refine ⟨blk', ?_, ?_⟩
    · have hi2 : i < m2.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
      rw [Array.getElem?_eq_getElem (by simp; omega)]
      simp only [Array.getElem_ofFn]
      rw [if_neg (by omega)]
      rw [Array.getElem?_eq_getElem hi2] at hb'
      exact hb'
    · rw [hm1] at rest
      obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := rest
      refine ⟨r1, r2, r3, r4, r5, r6, r7, ?_⟩
      rcases r8 with r8 | r8 | ⟨j, hj, hj', hv⟩
      · exact .inl r8
      · exact .inr (.inl r8)
      · exact .inr (.inr ⟨j, hj, by omega, hv⟩)
  · simp only [Array.size_ofFn] at hi
    simp only [Array.getElem_ofFn, Fin.getElem_fin] at hl ⊢
    split_ifs at hl ⊢ with hk
    · simp [kill] at hl
    · rcases hc with hc | hc
      · by_cases h1 : i < m1.blocks.size
        · -- A block after the frame that the callee did not make: ended
          -- before the call, and the callee kept it so.
          exfalso
          have hpi : parentOf q ≠ some i := by
            intro he
            cases q with
            | obj b o =>
              simp only [parentOf, Option.some.injEq] at he
              have := hq b o rfl
              omega
            | _ => simp [parentOf] at he
          obtain ⟨blk', hb', hl', -⟩ := hold i h1 hpi
          have hd : m1.blocks[i].live = false := hU.2.2 i h1 (by rw [framed_size]; omega)
          have hi2 : i < m2.blocks.size := (Array.getElem?_eq_some_iff.mp hb').1
          rw [Array.getElem?_eq_getElem hi2] at hb'
          cases hb'
          rw [hl', hd] at hl
          cases hl
        · exact hnew i hi (.inl (by omega)) hl
      · exact hnew i hi (.inr hc) hl

end

end Equiv
