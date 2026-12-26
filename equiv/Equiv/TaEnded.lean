import Equiv.TaGrow
import Equiv.TaLoop
import Equiv.FrameSteps
/-!
The NUL after the bytes of a talloc buffer. `bstr_xappend` writes one after
the bytes it appends, so that `start` is a C string too: a function that
takes such a buffer and grows it with that function alone leaves one.

* `TaEnd`: a NUL follows the bytes of the buffer, or the buffer is NULL.
* `TaFreshEnd`: `TaFresh`, and a NUL follows the buffer's bytes after the
  call if one did before it. Only the functions that read escapes say it
  (`src/equiv/ended.rs`), for the function that hands the bytes on as a C
  string.
* `tabuf_ended`, the closer of a call that says so, tried before
  `tabuf_leaf`'s in the files that import this module.
-/
open Achates
namespace Equiv

/-- A NUL follows the `n` bytes of the buffer `q`. -/
def TaEnd (m : Mem) (q : Ptr) (n : Nat) : Prop :=
  ∀ b blk, q = .obj b 0 → m.blocks[b]? = some blk → blk.data[n]? = some (.byte 0)

/-- The buffer after the call, `q'` of `n'` bytes, is the one before it, `q`
of `n` bytes, or a block the call made; and a NUL follows its bytes if one
followed the bytes before the call. -/
def TaFreshEnd (m m' : Mem) (q : Ptr) (n : Nat) (q' : Ptr) (n' : Nat) : Prop :=
  TaFresh m q q' ∧ (TaEnd m q n → TaEnd m' q' n')

theorem taEnd_null (m : Mem) (n : Nat) : TaEnd m .null n := fun _ _ h => by cases h

/-- `TaEnd` reads the buffer's block alone. -/
theorem taEnd_at {m m' : Mem} {q : Ptr} {n : Nat}
    (h : ∀ b, parentOf q = some b → m'.blocks[b]? = m.blocks[b]?) (he : TaEnd m q n) :
    TaEnd m' q n := by
  rintro b blk rfl hb
  exact he b blk rfl ((h b rfl).symm.trans hb)

theorem taEnd_same {m m' : Mem} (h : SameOld m m') {q : Ptr} {v : List Aeneas.Std.U8} {n : Nat}
    (hq : TaBuf m q v) (he : TaEnd m q n) : TaEnd m' q n := by
  refine taEnd_at (fun b hb => h b ?_) he
  rcases hq with ⟨rfl, -⟩ | ⟨⟨b', blk', rfl, hb', -⟩, -⟩
  · cases hb
  · cases hb
    exact (Array.getElem?_eq_some_iff.mp hb').1

/-- `TaEnd` of a block of the final memory, from its byte. -/
theorem taEnd_block {M : Mem} {b n : Nat} (hb : b < M.blocks.size)
    (h : (blockOf M b).data.extract n (n + 1) = #[.byte 0]) : TaEnd M (.obj b 0) n := by
  intro b' blk he hg
  cases he
  rw [Array.getElem?_eq_getElem hb] at hg
  cases hg
  have h1 := congrArg (·[0]?) h
  simp only [blockOf, Array.getElem?_eq_getElem hb, Option.getD_some, Array.getElem?_extract] at h1
  split at h1
  · simpa using h1
  · cases h1

/-- The NUL just written, `Z` over `X` at `o`. -/
theorem nul_written {X Z : Array MByte} {o n : Nat} (hz : Z = #[.byte 0]) (ho : o = n)
    (hs : n < X.size) : (write X o Z).extract n (n + 1) = #[.byte 0] := by
  subst hz ho
  exact Loop.extract_write_same _ _ _ _ rfl hs

/-- The NUL that followed the bytes of a block still as it was. -/
theorem nul_before {m : Mem} {b n : Nat} {blk : Block} (h : TaEnd m (.obj b 0) n)
    (hb : m.blocks[b]? = some blk) : blk.data.extract n (n + 1) = #[.byte 0] := by
  have h1 := h b blk rfl hb
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract]
  rcases i with - | i
  · have h2 := (Array.getElem?_eq_some_iff.mp h1).1
    rw [if_pos (by omega)]
    exact h1
  · rw [if_neg (by omega)]
    rfl

/-- `taBstr_next`, with the NUL. -/
theorem taBstr_ended {M m : Mem} {sb : Nat} {o : Int} {w : List Aeneas.Std.U8} {q0 : Ptr} {k : Nat}
    (q : Ptr)
    (hd0 : CVal.decode (α := Ptr) ((blockOf M sb).data.extract o.toNat (o.toNat + 8)) = .ok q)
    (hslot : AccessOk M sb o 16 8 true)
    (hd8 : CVal.decode (α := U64) ((blockOf M sb).data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 w.length))
    (hbuf : TaBuf M q w) (hob : OtherBlock (.obj sb o) q) (hfits : TaFits M q w.length)
    (hfresh : TaFresh m q0 q) (hend : TaEnd m q0 k → TaEnd M q w.length) :
    ∃ q', TaBstr M (.obj sb o) q' w ∧ TaFits M q' w.length ∧ TaFreshEnd m M q0 k q' w.length :=
  ⟨q, taBstr_of hslot hd0 hd8 hbuf hob, hfits, hfresh, hend⟩

/-- `frame_end`, with the NUL. -/
theorem frame_ended {m m1 m2 m3 : Mem} {fr : List Block} {p q q' : Ptr} {k : Nat}
    {v w : List Aeneas.Std.U8} (h0 : TaBuf m q w)
    (hU : Unchanged (framed m fr) m1) (hp : InMem m p) (hq : InMem m q)
    (hg : TaGrown m1 m2 p q) (hb : TaBstr m2 p q' v) (hf : TaFits m2 q' v.length)
    (hfr : TaFreshEnd m1 m2 q k q' v.length)
    (h3 : (Mem.popFrame (frameOf m.blocks.size fr.length)).run m2 = .ok ((), m3)) :
    TaGrown m m3 p q ∧ ∃ q'', TaBstr m3 p q'' v ∧ TaFits m3 q'' v.length ∧
      TaFreshEnd m m3 q k q'' v.length := by
  have hs1 : m.blocks.size + fr.length ≤ m1.blocks.size := by
    have := hU.1
    rwa [framed_size] at this
  have hq' : ∀ b o, q' = .obj b o → m3.blocks[b]? = m2.blocks[b]? := by
    intro b o he
    apply popFrame_other h3
    rcases hfr.1 with rfl | hn
    · exact .inl (hq b o he)
    · exact .inr (Nat.le_trans hs1 (hn b o he))
  refine ⟨taGrown_popFrame hU hq hg h3, q', taBstr_on hb (fun b o he => popFrame_other h3
    (.inl (hp b o he))) hq', taFits_on hf hq', ?_, fun he => ?_⟩
  · exact taFresh_trans (taFresh_self m q) (by omega) hfr.1
  · refine taEnd_at (fun b hb' => ?_) (hfr.2 (taEnd_same (sameOld_framed_unchanged hU) h0 he))
    cases q' with
    | obj b1 o1 => cases hb'; exact hq' _ o1 rfl
    | null => cases hb'
    | fn _ => cases hb'
    | addr _ => cases hb'

end Equiv

set_option hygiene false in
/-- `tabuf_bstr` with the NUL: the C side wrote it after the bytes, or the
buffer is as it was. -/
macro "tabuf_ended" : tactic => `(tactic| (
  apply Equiv.taBstr_ended
  case hd0 => (tabuf_mem; try rfl)
  case hslot => tabuf_side
  case hd8 => (tabuf_mem
               all_goals ((try simp only [Except.ok.injEq])
                          (try simp only [equiv_nat, Achates.UInt.mk.injEq, List.length_append] at
                              *)
                          omega))
  case hbuf => first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inl ⟨rfl, by assumption⟩
    | (apply Equiv.taBuf_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hob => first
    | exact Equiv.otherBlock_null _
    | (apply Equiv.otherBlock_obj; omega)
  case hfits => first
    | exact Equiv.taFits_null _ _
    | (apply Equiv.taFits_block
       all_goals (tabuf_mem; try tabuf_arith))
  case hfresh => first
    | exact Equiv.taFresh_self _ _
    | exact Equiv.taFresh_null _ _
    | (apply Equiv.taFresh_new; tabuf_side)
  case hend => first
    | exact fun _ => Equiv.taEnd_null _ _
    | (intro he
       apply Equiv.taEnd_block
       case hb => (tabuf_mem; tabuf_arith)
       case h => (tabuf_mem
                  first
                    | exact Equiv.nul_before he (by assumption)
                    | (apply Equiv.nul_written
                       case hz => rfl
                       case ho => tabuf_arith
                       case hs => tabuf_arith)))))

/-- The allocation tier's leaf, with that of a call that leaves a NUL tried
first, in the files that import this module. -/
macro_rules
  | `(tactic| alloc_leaf) => `(tactic| (
      simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
      refine ⟨?_, ?_⟩
      on_goal 2 => tabuf_ended
      tabuf_grown))
