import Equiv.TreeOutside
import Equiv.ViewPos

/-!
# A C string in a talloc buffer that a call appends to

A C function may take a `char **`: the caller's pointer to a string that
it makes longer (`json_append_str`). It puts the string into a local
`struct bstr`, has a callee grow that one's buffer, and stores the buffer's
start back. The port takes the string's vector and gives it back.

* `TaStr m p q v`: `p` points to the pointer `q`, which is NULL or a talloc
  buffer that holds `v` and then a NUL.
* `TaStrOut m p q v`: the same after the call, but for the NUL: the
  theorems of the callees say which bytes the buffer holds, and none says
  what is after them.
* `TaStrGrown m m' p q`: what the call may change of the caller's memory,
  as `TaGrown` for a `struct bstr`: the 8 bytes of the pointer, the buffer
  and the talloc parents of what was under it.
* `TaStr.back`: the end of such a function, from what its callee's theorem
  says of the local.
-/

namespace Equiv
open Achates

/-- The 8 bytes at `p`, which the C side may write, hold the pointer `q`,
into another block; `q` is NULL and `v` has no bytes, or `q` is the start
of a live talloc allocation that the C side may write and that holds `v`
and then a NUL. -/
def TaStr (m : Mem) (p q : Ptr) (v : List Aeneas.Std.U8) : Prop :=
  PtrSlot m p ∧ FieldIs m p 0 Ptr q ∧ OtherBlock p q ∧
    ((q = .null ∧ v = []) ∨
      ((∃ b blk, q = .obj b 0 ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧
        blk.kind = .talloc ∧ blk.readonly = false) ∧ Region m q (v ++ [⟨0⟩])))

/-- The 8 bytes at `p`, which the C side may write, hold the pointer `q`
to a talloc buffer of the bytes of `v` (`TaBuf`) in another block. -/
def TaStrOut (m : Mem) (p q : Ptr) (v : List Aeneas.Std.U8) : Prop :=
  PtrSlot m p ∧ FieldIs m p 0 Ptr q ∧ OtherBlock p q ∧ TaBuf m q v

/-- `m'` is `m` after the talloc buffer at `q`, which the pointer at `p`
holds, grew or took more bytes: `TaGrown`, with the 8 bytes of a pointer at
`p` for the 16 of a `struct bstr`. -/
def TaStrGrown (m m' : Mem) (p q : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), parentOf q ≠ some i → ∃ blk', m'.blocks[i]? = some blk' ∧
    blk'.live = m.blocks[i].live ∧ blk'.readonly = m.blocks[i].readonly ∧
    blk'.align = m.blocks[i].align ∧ blk'.kind = m.blocks[i].kind ∧
    blk'.dtor = m.blocks[i].dtor ∧ blk'.data.size = m.blocks[i].data.size ∧
    (∀ j : Nat, ApartAt (.obj i j) 1 p 8 → blk'.data[j]? = m.blocks[i].data[j]?) ∧
    (blk'.parent = m.blocks[i].parent ∨
      ((parentOf q).isSome ∧ m.blocks[i].parent = parentOf q ∧ m.blocks[i].live = true) ∨
      ∃ j, m.blocks[i].parent = some j ∧ m.blocks.size ≤ j ∧ m.blocks[i].live = true)) ∧
  (∀ i (h : i < m'.blocks.size), (m.blocks.size ≤ i ∨ parentOf q = some i) →
    m'.blocks[i].live = true → m'.blocks[i].kind = .talloc)

theorem TaStr.block {m : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaStr m p q v) {i : Nat}
    (hi : parentOf q = some i) : i < m.blocks.size := by
  rcases h.2.2.2 with ⟨rfl, -⟩ | ⟨⟨b, blk, rfl, hb, -⟩, -⟩
  · cases hi
  · cases hi; exact (Array.getElem?_eq_some_iff.mp hb).1

/-- The string up to its first NUL, as the `struct bstr` made of it holds
it. -/
theorem TaStr.buf {m : Mem} {p q : Ptr} {v : List Aeneas.Std.U8} (h : TaStr m p q v) :
    TaBuf m q (Loop.cnt v) := by
  rcases h.2.2.2 with ⟨rfl, rfl⟩ | ⟨hb, hr⟩
  · exact .inl ⟨rfl, rfl⟩
  · refine .inr ⟨hb, ?_⟩
    obtain ⟨b, -, rfl, -⟩ := hb
    have h1 := Loop.region_take hr (Loop.cnt v).length
    have h2 : Loop.cnt v = v.take (Loop.cnt v).length :=
      List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
    rw [List.take_append_of_le_length (Loop.cnt_length_le v)] at h1
    exact h2.symm ▸ h1

section
variable {m M1 M2 : Mem} {p q q' : Ptr} {v w : List Aeneas.Std.U8}

/-- The end of a function with one local, a `struct bstr` at the block
`m.blocks.size`: a callee grew the buffer of the local, the function
stores the buffer's start at `p`, and the local ends. -/
theorem TaStr.back (h : TaStr m p q v) (hsz : m.blocks.size + 1 ≤ M1.blocks.size)
    (hold : ∀ i, i < m.blocks.size → M1.blocks[i]? = m.blocks[i]?)
    (hdead : ∀ i blk, m.blocks.size + 1 ≤ i → M1.blocks[i]? = some blk → blk.live = false)
    (hg : TaGrown M1 M2 (.obj m.blocks.size 0) q) (hb : TaBstr M2 (.obj m.blocks.size 0) q' w)
    (hf : TaFits M2 q' w.length) (hr : TaFresh M1 q q') :
    ∃ M3 M4, (Mem.store p q').run M2 = .ok ((), M3) ∧
      (Mem.popFrame [.obj m.blocks.size 0]).run M3 = .ok ((), M4) ∧
      TaStrGrown m M4 p q ∧ TaStrOut M4 p q' w ∧ TaFits M4 q' w.length ∧ TaFresh m q q' := by
  have hqs := fun i => h.block (i := i)
  obtain ⟨⟨pb, po, rfl, ha⟩, -, hpq, -⟩ := id h
  have hpb : pb < m.blocks.size := by
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb'; exact (Array.getElem?_eq_some_iff.mp hb').1
    · exact ha.elim
  have hqp : parentOf q ≠ some pb := fun e => by
    cases q with
    | obj b o => cases e; exact hpq _ _ _ _ rfl rfl rfl
    | _ => cases e
  have hM1 : ∀ i (hi : i < m.blocks.size) (hi' : i < M1.blocks.size),
      M1.blocks[i] = m.blocks[i] := fun i hi hi' => by
    have := hold i hi
    rw [Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi'] at this
    exact Option.some.inj this
  obtain ⟨g1, g2, g3⟩ := hg
  -- The block of the pointer, after the callee.
  obtain ⟨blk, hblk, l, ro, al, kd, dt, sz, x, par⟩ := g2 pb (by omega) hqp
  rw [hM1 pb hpb (by omega)] at l ro al kd dt sz x par
  have ha2 : AccessOk M2 pb po 8 8 true := by
    unfold AccessOk at ha ⊢
    rw [Array.getElem?_eq_getElem hpb] at ha
    rw [hblk]
    dsimp only at ha ⊢
    rw [l, ro, al, sz]
    exact ha
  have hsz8 : (CVal.encode q').size = 8 := CStr.size_encode_ptr q'
  have hst := s_storeBytes (m := M2) (b := pb) (off := po) (bs := CVal.encode q') (al := 8)
    (by rw [hsz8]; exact ha2)
  refine ⟨_, _, hst, s_popFrame _ _, ?_⟩
  simp only [List.foldl_cons, List.foldl_nil]
  -- Each block of the last memory.
  let M4 : Mem := { M2 with blocks := ((M2.blocks.modify pb fun blk =>
    { blk with data := write blk.data po.toNat (CVal.encode q') }).modify m.blocks.size kill) }
  have hsz4 : M4.blocks.size = M2.blocks.size := by simp only [M4, Array.size_modify]
  have hother : ∀ i, i ≠ pb → i ≠ m.blocks.size → M4.blocks[i]? = M2.blocks[i]? := fun i h1 h2 => by
    simp only [M4, Array.getElem?_modify, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  have hown : M4.blocks[pb]? =
      some { blk with data := write blk.data po.toNat (CVal.encode q') } := by
    simp only [M4, Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size = pb by omega),
      ↓reduceIte, hblk, Option.map_some]
  have hloc : ∀ x, M4.blocks[m.blocks.size]? = some x → x.live = false := fun x hx => by
    simp only [M4, Array.getElem?_modify, ↓reduceIte,
      ite_eq_right (show ¬ pb = m.blocks.size by omega)] at hx
    cases hM : M2.blocks[m.blocks.size]? with
    | none => rw [hM] at hx; cases hx
    | some b => rw [hM] at hx; cases hx; rfl
  have hacc := id ha2
  unfold AccessOk at hacc
  rw [hblk] at hacc
  obtain ⟨c1, c2, c3, c4, c5⟩ := hacc
  -- The new buffer is in none of the two blocks.
  obtain ⟨-, -, -, hbuf, hbo⟩ := hb
  have hq' : ∀ b o, q' = .obj b o → b ≠ pb ∧ b ≠ m.blocks.size := fun b o he => by
    refine ⟨?_, fun e => hbo _ _ _ _ rfl he e.symm⟩
    rcases hr with rfl | hr
    · exact fun e => hpq _ _ _ _ rfl he e.symm
    · have := hr b o he; omega
  show TaStrGrown m M4 (.obj pb po) q ∧ TaStrOut M4 (.obj pb po) q' w ∧ TaFits M4 q' w.length ∧ _
  refine ⟨⟨by omega, fun i hi hqi => ?_, fun i hi hc hl => ?_⟩, ⟨⟨pb, po, rfl, ?_⟩, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · by_cases hip : i = pb
    · subst hip
      refine ⟨_, hown, l, ro, al, kd, dt, (Loop.size_write _ _ _).trans sz, fun j hj => ?_, ?_⟩
      · dsimp only
        rw [Loop.write_get, ite_eq_right ?_]
        · exact x j (.inl (by omega))
        · rw [hsz8]
          simp only [ApartAt] at hj
          omega
      · rcases par with h1 | h1 | ⟨j, h1, h2, h3⟩
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr ⟨j, h1, by omega, h3⟩)
    · obtain ⟨blk', hb', l', ro', al', kd', dt', sz', x', par'⟩ := g2 i (by omega) hqi
      rw [hM1 i hi (by omega)] at l' ro' al' kd' dt' sz' x' par'
      refine ⟨blk', (hother i hip (by omega)).trans hb', l', ro', al', kd', dt', sz',
        fun j _ => x' j (.inl (by omega)), ?_⟩
      rcases par' with h1 | h1 | ⟨j, h1, h2, h3⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨j, h1, by omega, h3⟩)
  · have hi' := Array.getElem?_eq_getElem hi
    by_cases hik : i = m.blocks.size
    · subst hik; rw [hloc _ hi'] at hl; cases hl
    · have hip : i ≠ pb := by
        rintro rfl
        rcases hc with hc | hc
        · omega
        · exact hqp hc
      have e := (hother i hip hik).symm.trans hi'
      obtain ⟨hi2, e2⟩ := Array.getElem?_eq_some_iff.mp e
      rw [← e2] at hl ⊢
      by_cases hqi : parentOf q = some i
      · exact g3 i hi2 (.inr hqi) hl
      · by_cases hi1 : i < M1.blocks.size
        · obtain ⟨blk', hb', l', -⟩ := g2 i hi1 hqi
          have hd := hdead i _ (by have := hqs i; rcases hc with hc | hc <;>
              [omega; exact (hqi hc).elim])
            (Array.getElem?_eq_getElem hi1)
          rw [e] at hb'
          cases hb'
          rw [e2] at hl
          rw [l', hd] at hl
          cases hl
        · exact g3 i hi2 (.inl (by omega)) hl
  · unfold AccessOk
    rw [hown]
    exact ⟨c1, c2, by dsimp only; rw [Loop.size_write]; exact c3, c4, c5⟩
  · refine Tree.fieldIs_blk.mpr ⟨_, hown, c1, by omega, ?_, ?_, ?_⟩
    · dsimp only
      rw [Loop.size_write, Int.add_zero]
      exact c3
    · rw [Int.add_zero]
      exact c5
    · dsimp only
      rw [Int.add_zero, extract_write_same _ _ _ (CVal.size Ptr) hsz8 (by
        show po.toNat + 8 ≤ _
        omega)]
      rcases hbuf with ⟨rfl, -⟩ | ⟨⟨b, -, rfl, -⟩, -⟩
      · exact decode_encode_null
      · exact CStr.decode_encode_obj b 0
  · rintro b1 o1 b2 o2 h1 h2 rfl
    cases h1
    exact (hq' _ _ h2).1 rfl
  · rcases hbuf with h1 | ⟨⟨b, bk, rfl, h2, h3⟩, h4⟩
    · exact .inl h1
    · have e := hother b (hq' b 0 rfl).1 (hq' b 0 rfl).2
      exact .inr ⟨⟨b, bk, rfl, e.trans h2, h3⟩, region_frame_at h4 fun _ => e⟩
  · rintro b bk rfl hbk
    rw [hother b (hq' b 0 rfl).1 (hq' b 0 rfl).2] at hbk
    exact hf b bk rfl hbk
  · rcases hr with h1 | h1
    · exact .inl h1
    · exact .inr fun b o he => by have := h1 b o he; omega

end

end Equiv
