import Equiv.TaGrow
/-!
A call that makes room in a talloc buffer and writes no byte of it
(`resize_append(talloc_ctx, s, append_min)`), against a port whose vector
makes its own room: the port's function takes the count alone and only
tests it. The `struct bstr` holds the bytes it held, in its buffer or in a
new one, and that buffer has room for the count after them.

* `TaSpace`: the room a buffer has.
* `taBstr_room`: the `struct bstr` of the final memory, with a buffer that
  has the room and keeps the bound of `Equiv/TaBuf.lean` (`TaFits`).
* `tabuf_room`, the closer of such a call, tried before `tabuf_leaf`'s in
  the files that import this module.
-/
open Achates
namespace Equiv

/-- The talloc buffer at `q` has room for `n` bytes: `q` is NULL and `n`
is 0, or the allocation at `q` holds `n` bytes or more. -/
def TaSpace (m : Mem) (q : Ptr) (n : Nat) : Prop :=
  (q = .null → n = 0) ∧
    ∀ b blk, q = .obj b 0 → m.blocks[b]? = some blk → n ≤ blk.data.size

/-- NULL has room for no byte. -/
theorem taSpace_null (m : Mem) {n : Nat} (h : n = 0) : TaSpace m .null n :=
  ⟨fun _ => h, fun _ _ h => by cases h⟩

/-- `TaSpace` of a block of the final memory, from its size. -/
theorem taSpace_block {M : Mem} {b n : Nat} (hb : b < M.blocks.size)
    (h : n ≤ (blockOf M b).data.size) : TaSpace M (.obj b 0) n := by
  refine ⟨fun h => (nomatch h), fun b' blk he hg => ?_⟩
  cases he
  rw [Array.getElem?_eq_getElem hb] at hg
  cases hg
  simpa [blockOf, Array.getElem?_eq_getElem hb] using h

/-- `TaBstr` of the final memory, with the `start` member the C side
stored as the buffer, which has room for `n` bytes, fits that number, and
is the buffer before the call or a block the call made. -/
theorem taBstr_room {M m : Mem} {sb : Nat} {o : Int} {w : List Aeneas.Std.U8} {q0 : Ptr} {n : Nat}
    (q : Ptr)
    (hd0 : CVal.decode (α := Ptr) ((blockOf M sb).data.extract o.toNat (o.toNat + 8)) = .ok q)
    (hslot : AccessOk M sb o 16 8 true)
    (hd8 : CVal.decode (α := U64) ((blockOf M sb).data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 w.length))
    (hbuf : TaBuf M q w) (hob : OtherBlock (.obj sb o) q) (hfits : TaFits M q n)
    (hspace : TaSpace M q n) (hfresh : TaFresh m q0 q) :
    ∃ q', TaBstr M (.obj sb o) q' w ∧ TaFits M q' n ∧ TaSpace M q' n ∧ TaFresh m q0 q' :=
  ⟨q, taBstr_of hslot hd0 hd8 hbuf hob, hfits, hspace, hfresh⟩

end Equiv

/-- The `struct bstr` of the final memory holds the bytes it held, in a
buffer with room for the count after them: `tabuf_bstr` with the room. -/
macro "tabuf_room" : tactic => `(tactic| (
  apply Equiv.taBstr_room
  case hd0 => (tabuf_mem; try rfl)
  case hslot => tabuf_side
  case hd8 => (tabuf_mem
               all_goals ((try simp only [Except.ok.injEq])
                          (try simp only [equiv_nat, Achates.UInt.mk.injEq] at *)
                          first | done | rfl | omega))
  case hbuf => first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inl ⟨rfl, by assumption⟩
    | (apply Equiv.taBuf_block
       all_goals (tabuf_mem; try first | tabuf_arith | rfl))
  case hob => first
    | exact Equiv.otherBlock_null _
    | (apply Equiv.otherBlock_obj; omega)
  case hfits => first
    | exact Equiv.taFits_null _ _
    | (apply Equiv.taFits_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hspace => first
    | (refine Equiv.taSpace_null _ ?_; tabuf_arith)
    | (apply Equiv.taSpace_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hfresh => first
    | exact Equiv.taFresh_self _ _
    | exact Equiv.taFresh_null _ _
    | (apply Equiv.taFresh_new; tabuf_side)))

/-- The allocation tier's leaf, with that of a call that makes room tried
first, in the files that import this module. -/
macro_rules
  | `(tactic| alloc_leaf) => `(tactic| (
      simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
      refine ⟨?_, ?_⟩
      · tabuf_grown
      · tabuf_room))
