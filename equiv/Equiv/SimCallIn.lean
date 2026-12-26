import Equiv.SimWords
import Equiv.SimOuts
import Equiv.Several

/-!
# A callee that writes its caller's bytes and a local

`St.call_local` takes a callee that wrote a local and nothing else, and
`St.call` one that wrote nothing. Here a callee may write some of the
regions the function itself may write (`errno`'s word, say) and a local
beside them. The caller's memory is then another one, which differs from
the last in those regions alone.
-/

namespace Equiv
open Achates

section
variable {m mb M M' : Mem} {n k j : Nat} {rs qs : List (Ptr × Nat)} {fr fr' : List Slot}

/-- A block no written region lies in is as it was. -/
theorem unchangedIn_other (hU : UnchangedIn M M' qs) {i : Nat} (hi : i < M.blocks.size)
    (h : ∀ r ∈ qs, ∃ b o, r.1 = .obj b o ∧ b ≠ i) : M'.blocks[i]? = M.blocks[i]? := by
  obtain ⟨blk, hb, he, -, hd⟩ := hU.2.1 i hi
  have hdata : blk.data = M.blocks[i].data := Array.ext_getElem? fun q => hd q fun r hr => by
    obtain ⟨b, o, e, hne⟩ := h r hr
    rw [e]
    exact Or.inl (Ne.symm hne)
  rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]

/-- After a callee that wrote the regions `qs`, each one the function may
write or in one of its locals: the caller's memory is `mb'` now, which
differs from `mb` in the regions `ps` of its own at most, and of the locals
is known what `fr'` says. -/
theorem St.call_writes {ps : List (Ptr × Nat)} (hS : St (Wrote m n rs mb) k fr M)
    (hk : k = m.blocks.size) (hn : fr.length = n) (hU : UnchangedIn M M' qs)
    (hq : ∀ r ∈ qs, (r ∈ ps ∧ ∃ b o, r.1 = .obj b o ∧ b < k) ∨
      ∃ i o, i < n ∧ r.1 = .obj (k + i) o)
    (hps : ∀ r ∈ ps, r ∈ rs) (hn' : fr'.length = n)
    (hs : ∀ (i : Nat) (t : Slot), fr'[i]? = some t → ∃ blk, M'.blocks[k + i]? = some blk ∧ t blk) :
    ∃ mb', St (Wrote m n rs mb') k fr' M' ∧ UnchangedIn mb mb' ps ∧
      mb'.blocks.size = mb.blocks.size := by
  subst hk
  have hW := hS.world
  have h1 := hW.size
  have h2 := hW.bsize
  have h3 := hU.1
  have hsz : (callerOf m.blocks.size M').blocks.size = m.blocks.size := callerOf_size (by omega)
  have hF : UnchangedIn mb (callerOf m.blocks.size M') ps := by
    refine ⟨by omega, fun i hi => ?_, fun i hi hk => absurd hi (by omega)⟩
    have hi' : i < m.blocks.size := by omega
    have hiM : i < M.blocks.size := by omega
    obtain ⟨blk, hb, he, hd, hj⟩ := hU.2.1 i hiM
    have hold : M.blocks[i] = mb.blocks[i] := by
      have := hW.old i hi'
      rwa [Array.getElem?_eq_getElem hiM, Array.getElem?_eq_getElem hi, Option.some.injEq] at this
    rw [hold] at he hd hj
    refine ⟨blk, (callerOf_get hi').trans hb, he, hd, fun t ht => hj t fun r hr => ?_⟩
    rcases hq r hr with ⟨hr', -⟩ | ⟨l, o, hl, e⟩
    · exact ht r hr'
    · rw [e]
      exact Or.inl (by omega)
  refine ⟨callerOf m.blocks.size M', ⟨⟨hsz, unchangedIn_then hW.frame hF (hsz.trans h2.symm) hps,
    by omega, fun i hi => (callerOf_get hi).symm, fun i blk hi hb => ?_⟩, hs,
    fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩, hF, hsz.trans h2.symm⟩
  by_cases hM : i < M.blocks.size
  · have he := unchangedIn_other hU hM fun r hr => ?_
    · exact hW.past i blk hi (he.symm.trans hb)
    · rcases hq r hr with ⟨-, b, o, e, hb⟩ | ⟨l, o, hl, e⟩
      · exact ⟨b, o, e, by omega⟩
      · exact ⟨_, o, e, by omega⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 i hlt (by omega)

/-- A callee that wrote regions of the function's caller alone. -/
theorem St.call_caller (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) (hU : UnchangedIn M M' qs)
    (hq : ∀ r ∈ qs, r ∈ rs ∧ ∃ b o, r.1 = .obj b o ∧ b < k) :
    ∃ mb', St (Wrote m n rs mb') k fr M' ∧ UnchangedIn mb mb' qs ∧
      mb'.blocks.size = mb.blocks.size := by
  refine hS.call_writes hk hn hU (fun r hr => Or.inl ⟨hr, (hq r hr).2⟩) (fun r hr => (hq r hr).1)
    hn fun i t hi => ?_
  obtain ⟨blk, hb, hs⟩ := hS.slots i t hi
  refine ⟨blk, (unchangedIn_other hU (Array.getElem?_eq_some_iff.mp hb).1 fun r hr => ?_).trans hb,
    hs⟩
  obtain ⟨b, o, e, hlt⟩ := (hq r hr).2
  exact ⟨b, o, e, by omega⟩

/-- A callee that wrote one region of the function's caller and its local
`j`, of which is known what the callee says. -/
theorem St.call_both {b : Nat} {o : Int} {c sz al : Nat} {Q Q' : Array MByte → Prop}
    (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    (hj : fr[j]? = some (slotS sz al Q))
    (hU : UnchangedIn M M' [(.obj b o, c), (.obj (k + j) 0, sz)]) (hb : b < k)
    (hr : (.obj b o, c) ∈ rs)
    (hQ : ∀ blk, M'.blocks[k + j]? = some blk → blk.data.size = sz → Q' blk.data) :
    ∃ mb', St (Wrote m n rs mb') k (fr.set j (slotS sz al Q')) M' ∧
      UnchangedIn mb mb' [(.obj b o, c)] ∧ mb'.blocks.size = mb.blocks.size := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  refine hS.call_writes hk hn hU (fun r hr => ?_) (fun r h => ?_) (by simpa using hn)
    fun i t hi => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl ⟨List.mem_singleton_self _, b, o, rfl, hb⟩
    · exact Or.inr ⟨j, 0, by omega, rfl⟩
  · obtain rfl := List.mem_singleton.mp h
    exact hr
  · rw [List.getElem?_set] at hi
    by_cases h : j = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left hjn] at hi
      cases hi
      obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.slots _ _ hj
      obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨blk', hb', he, hs, -⟩ := hU.2.1 _ hlt
      exact ⟨blk', hb', (congrArg Block.live he).trans hl, (congrArg Block.readonly he).trans hro,
        (congrArg Block.align he).trans hal, hs.trans hsz, hQ _ hb' (hs.trans hsz)⟩
    · rw [ite_eq_right h] at hi
      obtain ⟨blk, hb', hs⟩ := hS.slots i t hi
      refine ⟨blk, (unchangedIn_other hU (Array.getElem?_eq_some_iff.mp hb').1
        fun r hr => ?_).trans hb', hs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨b, o, rfl, by omega⟩
      · exact ⟨_, 0, rfl, by omega⟩

/-- A region of the caller's that the function's memory holds, back in the
caller's. -/
theorem St.region_mb (hS : St (Wrote m n rs mb) k fr M) {b : Nat} {o : Int}
    {bs : List Aeneas.Std.U8} (h : Region M (.obj b o) bs) (hb : b < mb.blocks.size) :
    Region mb (.obj b o) bs := hS.region_back (m := mb) h hb

end
end Equiv
