import Equiv.Asprintf
import Equiv.BytesAt
import Equiv.Files
import Equiv.SimTempName

/-!
# A file made under another name and then put in its place

The facts of the script `sim_save` for `misc/io_utils.c`'s
`mp_save_to_file`: the name of the file printed with six characters more, a
file made under a name like that (`mp_mkostemps`), written as a stream and
renamed, or removed again where a call fails.

* `Fresh`: the memory of a function that has made its locals and no block
  after them, so the next block's place is known.
* `heldS`: the allocation that holds the name, kept as one more local
  until `ta_free` ends it.
* `temp_text`: the port's `mp_mkostemps` puts no NUL in the name.
* `SaveInv`: what is known of the caller's memory between the calls.
-/

namespace Equiv
open Achates

/-! ## The next block's place -/

/-- No live block from the `k`th on has a parent. -/
def Bare (k : Nat) (M : Mem) : Prop :=
  ∀ i blk, k ≤ i → M.blocks[i]? = some blk → blk.live = true → blk.parent = none

theorem Bare.modify {k : Nat} {M : Mem} (h : Bare k M) {j : Nat} {f : Block → Block}
    (hf : ∀ blk, M.blocks[j]? = some blk → { f blk with data := blk.data } = blk) :
    Bare k { M with blocks := M.blocks.modify j f } := by
  intro i blk hi hb hl
  simp only [Array.getElem?_modify] at hb
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_left rfl] at hb
    cases hM : M.blocks[j]? with
    | none => rw [hM] at hb; cases hb
    | some b0 =>
      rw [hM] at hb
      cases hb
      have hq := hf b0 hM
      have h1 : (f b0).parent = b0.parent := (congrArg Block.parent hq :)
      have h2 : (f b0).live = b0.live := (congrArg Block.live hq :)
      rw [h1]
      exact h j b0 hi hM (h2 ▸ hl)
  · rw [ite_eq_right hj] at hb
    exact h i blk hi hb hl

theorem Bare.call {k : Nat} {M M' : Mem} {qs : List (Ptr × Nat)} (h : Bare k M)
    (hU : UnchangedIn M M' qs) : Bare k M' := by
  intro i blk hi hb hl
  by_cases hM : i < M.blocks.size
  · obtain ⟨blk', hb', he, -⟩ := hU.2.1 i hM
    rw [hb] at hb'
    cases hb'
    have h1 := congrArg Block.parent he
    have h2 := congrArg Block.live he
    have h1' : blk.parent = M.blocks[i].parent := h1
    have h2' : blk.live = M.blocks[i].live := h2
    rw [h1']
    exact h i _ hi (Array.getElem?_eq_getElem hM) (h2'.symm.trans hl)
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    have := hU.2.2 i hlt (by omega)
    rw [hl] at this
    cases this

/-- The memory `M` of a function called at `m` that has made `n` blocks, its
locals, and changed none of its caller's. -/
structure Fresh (m : Mem) (n : Nat) (M : Mem) : Prop where
  size : M.blocks.size = m.blocks.size + n
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  bare : Bare m.blocks.size M

theorem Begin.fresh {m M : Mem} {fr : List Slot} (h : Begin m fr M) {n : Nat} (hn : fr.length = n) :
    St (Fresh m n) m.blocks.size fr M := by
  subst hn
  refine ⟨⟨h.size, h.old, fun i blk hi hb _ => h.bare i blk hi hb⟩, h.slots,
    fun M' j f _ hf hW => ⟨?_, fun i hi => ?_, hW.bare.modify hf⟩⟩
  · simpa only [Array.size_modify] using hW.size
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + j = i by omega)]
    exact hW.old i hi

/-- A talloc allocation under no parent and with no destructor, whose first
bytes are `t` and a NUL. -/
def heldS (t : List Aeneas.Std.U8) : Slot := fun blk =>
  blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = none ∧
    t.length + 1 ≤ blk.data.size ∧
    ∀ i (h : i < (t ++ [(⟨0⟩ : Aeneas.Std.U8)]).length),
      blk.data[i]? = some (byte ((t ++ [(⟨0⟩ : Aeneas.Std.U8)])[i]'h))

/-- The world `Wrote` of a function none of whose own blocks has a parent. -/
structure Own (m : Mem) (n : Nat) (rs : List (Ptr × Nat)) (mb M : Mem) : Prop where
  wrote : Wrote m n rs mb M
  bare : Bare m.blocks.size M

section
variable {m mb M M' : Mem} {n k j : Nat} {rs : List (Ptr × Nat)} {fr : List Slot}
  {t : List Aeneas.Std.U8}

instance : Quiet (Own m n rs mb) mb :=
  ⟨fun h => Quiet.size h.wrote, fun h => Quiet.old h.wrote, fun {M _} h hU =>
    ⟨h.wrote.call hU, fun i blk hi hb hl => by
      by_cases hM : i < M.blocks.size
      · exact h.bare i blk hi ((sameOld_of_unchanged hU i hM).symm.trans hb) hl
      · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        have := hU.2.2 i hlt (Nat.not_lt.mp hM)
        rw [hl] at this
        cases this⟩⟩

theorem St.wrote (hS : St (Own m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) :
    St (Wrote m n rs mb) k fr M := by
  subst hk hn
  exact ⟨hS.world.wrote, hS.slots, fun M1 i f hi _ hW => hW.modify hi f⟩

theorem St.own (hS : St (Wrote m n rs mb) k fr M) (hB : Bare m.blocks.size M)
    (hk : k = m.blocks.size) (hn : fr.length = n) : St (Own m n rs mb) k fr M := by
  subst hk hn
  exact ⟨⟨hS.world, hB⟩, hS.slots, fun M1 i f hi hf hW => ⟨hW.wrote.modify hi f, hW.bare.modify hf⟩⟩

/-- The state after the function's first allocation, kept as one more
local. -/
theorem St.push (hS : St (Fresh m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    {blk : Block} {s : Slot} (hs : s blk) (hp : blk.parent = none) (rs : List (Ptr × Nat)) :
    St (Own m (n + 1) rs m) k (fr ++ [s]) { M with blocks := M.blocks.push blk } := by
  subst hk hn
  have hW := hS.world
  have hsz := hW.size
  refine St.own ?_ (fun i b hi hb hl => ?_) rfl (by simp)
  on_goal 2 =>
    simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact hp
    · exact hW.bare i b hi hb hl
  refine ⟨⟨rfl, unchangedIn_refl _ _, ?_, fun i hi => ?_, fun i b hi hb => ?_⟩, fun i u hu => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by simpa using hi) f⟩
  · simp only [Array.size_push]
    omega
  · simp only [Array.getElem?_push, ite_eq_right (show ¬ i = M.blocks.size by omega)]
    exact hW.old i hi
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · simp only [Array.getElem?_push, hsz]
    by_cases hi : i < fr.length
    · rw [List.getElem?_append_left hi] at hu
      rw [ite_eq_right (by omega)]
      exact hS.slots i u hu
    · have hi' : i = fr.length := by
        have := (List.getElem?_eq_some_iff.mp hu).1
        simp only [List.length_append, List.length_singleton] at this
        omega
      subst hi'
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hu
      cases hu
      exact ⟨blk, ite_eq_left rfl, hs⟩

/-- A C `bool` kept in a local. -/
theorem St.store_bool {W : Mem → Prop} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS 1 1 Q)) (b : Bool) :
    ∃ M', (Mem.store (.obj (k + j) 0) b).run M = .ok ((), M') ∧
      St W k (fr.set j (valS Bool (some b))) M' := by
  have h := St.store_val (x := b) (hS.raw_val Bool hj)
    (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hj).1) (by cases b <;> rfl)
    (by cases b <;> rfl) (by cases b <;> rfl)
  rwa [List.set_set] at h

/-- The block `ta_asprintf` makes for the text `t` under no parent. -/
theorem heldS_new (t : List Aeneas.Std.U8) :
    heldS t { data := (List.map byte (t ++ [⟨0⟩])).toArray, align := 16, kind := .talloc } := by
  refine ⟨rfl, rfl, rfl, rfl, by simp, fun i h => ?_⟩
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some]

/-- The text of `"%sXXXXXX"`. -/
theorem spelled_name {ty : String} {p : Ptr} {y : Aeneas.Std.Slice Aeneas.Std.U8}
    (hy : IsCStr m p y) (h0 : ∀ c ∈ y.val, c ≠ ⟨0⟩) :
    Contract.Spelled m ([37#u8, 115#u8] ++ exes) [.ptr ty p] (y.val ++ exes) := by
  have hx : Contract.Spelled m exes [] exes :=
    .plain (by decide) (by decide) <| .plain (by decide) (by decide) <|
      .plain (by decide) (by decide) <| .plain (by decide) (by decide) <|
      .plain (by decide) (by decide) <| .plain (by decide) (by decide) .nil
  have h := Contract.Spelled.str (ty := ty) hy hx
  rwa [show cut y.val y.length = y.val from cut_lit h0] at h

/-- The call that prints the text `t` under no parent, as the function's first
allocation. -/
theorem St.print_held {f : Ptr → Ptr → List VArg → Achates.M Ptr} (hc : Contract.taAsprintf f)
    (hS : St (Fresh m n) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n) {fmt : Ptr}
    {fs t : List Aeneas.Std.U8} {args : List VArg} (hfmt : Region m fmt (fs ++ [⟨0⟩]))
    (hfs : fs.length ≤ 4294967295) (ht : Contract.Spelled m fs args t)
    (hl : t.length + 1 < Mem.allocLimit) (rs : List (Ptr × Nat)) :
    ∃ M', (f .null fmt args).run M = .ok (.obj (k + n) 0, M') ∧
      St (Own m (n + 1) rs m) k (fr ++ [heldS t]) M' := by
  have h := asprintf_run hc (Or.inl rfl) hfmt hfs ht hl hS.world.old
  rw [hS.world.size, ← hk] at h
  exact ⟨_, h, hS.push hk hn (heldS_new t) rfl rs⟩

/-- The block of the slot is where the C string is. -/
theorem St.held_cstr {W : Mem → Prop} {t : Aeneas.Std.Slice Aeneas.Std.U8} (hS : St W k fr M)
    (hj : fr[j]? = some (heldS t.val)) : IsCStr M (.obj (k + j) 0) t := by
  obtain ⟨blk, hb, hl, -, -, -, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨_, 0, blk, rfl, hb, hl, le_refl _, ?_, fun i h => ?_⟩
  · simp only [List.length_append, List.length_singleton]
    push_cast
    omega
  · rw [Int.toNat_zero, Nat.zero_add]
    exact hd i h

/-- The slot after a callee that wrote the string in it. -/
theorem heldS_of_region {t t' : List Aeneas.Std.U8} {b : Nat} {blk blk' : Block} (h : heldS t blk)
    (hb : M'.blocks[b]? = some blk') (he : { blk' with data := blk.data } = blk)
    (hr : Region M' (.obj b 0) (t' ++ [⟨0⟩])) : heldS t' blk' := by
  obtain ⟨hl, hkd, hd, hp, -, -⟩ := h
  obtain ⟨b1, o1, blk1, h1, hb1, -, -, hsz, hby⟩ := hr
  cases h1
  rw [hb] at hb1
  cases hb1
  refine ⟨(congrArg Block.live he :).trans hl, (congrArg Block.kind he :).trans hkd,
    (congrArg Block.dtor he :).trans hd, (congrArg Block.parent he :).trans hp, ?_,
    fun i hi => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hsz
    push_cast at hsz
    omega
  · have := hby i hi
    rwa [Int.toNat_zero, Nat.zero_add] at this

/-- The state after a callee that wrote `errno` alone. -/
theorem St.own_call {e : Ptr} (hS : St (Own m n rs mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) (hU : UnchangedIn M M' [(e, 4)]) (hw : Host.Writable mb e 4 4)
    (hr : (e, 4) ∈ rs) :
    ∃ mb', St (Own m n rs mb') k fr M' ∧ UnchangedIn mb mb' [(e, 4)] := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  have hbs := hS.world.wrote.bsize
  have hlt : b < k := by have := accessOk_lt hacc; omega
  obtain ⟨mb', h1, h2, -⟩ := (hS.wrote hk hn).call_caller hk hn hU fun r h => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨hr, b, o, rfl, hlt⟩
  exact ⟨mb', h1.own (hS.world.bare.call hU) hk hn, h2⟩

/-- The state after a callee that wrote `errno` and the string of the slot
`n`, where it left the string `t'`. -/
theorem St.held_call {e : Ptr} {l : Nat} {t t' : List Aeneas.Std.U8}
    (hS : St (Own m (n + 1) rs mb) k fr M) (hj : fr[n]? = some (heldS t)) (hk : k = m.blocks.size)
    (hn : fr.length = n + 1) (hU : UnchangedIn M M' [(.obj (k + n) 0, l), (e, 4)])
    (hw : Host.Writable mb e 4 4) (hr : (e, 4) ∈ rs)
    (ht : Region M' (.obj (k + n) 0) (t' ++ [⟨0⟩])) :
    ∃ mb', St (Own m (n + 1) rs mb') k (fr.set n (heldS t')) M' ∧
      UnchangedIn mb mb' [(e, 4)] := by
  have hB := hS.world.bare.call hU
  replace hS := hS.wrote hk hn
  obtain ⟨b, o, rfl, hacc⟩ := hw
  have hbs := hS.world.bsize
  have hlt : b < k := by have := accessOk_lt hacc; omega
  refine Exists.elim (hS.call_writes (fr' := fr.set n (heldS t')) (ps := [(.obj b o, 4)]) hk
    hn hU (fun r h => ?_) (fun r h => ?_) (by simpa using hn) fun i u hi => ?_)
    fun mb' h => ⟨mb', h.1.own hB hk (by simpa using hn), h.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact Or.inr ⟨n, 0, by omega, rfl⟩
    · exact Or.inl ⟨List.mem_singleton_self _, b, o, rfl, hlt⟩
  · obtain rfl := List.mem_singleton.mp h
    exact hr
  · rw [List.getElem?_set] at hi
    by_cases h : n = i
    · subst h
      rw [ite_eq_left rfl, ite_eq_left (by omega)] at hi
      cases hi
      obtain ⟨blk, hb, hs⟩ := hS.slots _ _ hj
      obtain ⟨hltM, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      obtain ⟨blk', hb', he, -⟩ := hU.2.1 _ hltM
      exact ⟨blk', hb', heldS_of_region hs hb' he ht⟩
    · rw [ite_eq_right h] at hi
      obtain ⟨blk, hb, hs⟩ := hS.slots i u hi
      refine ⟨blk, (unchangedIn_other hU (Array.getElem?_eq_some_iff.mp hb).1
        fun r hr' => ?_).trans hb, hs⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨_, 0, rfl, by omega⟩
      · exact ⟨b, o, rfl, by omega⟩

/-- The state once the last slot's block has ended. -/
theorem St.end_last {s : Slot} (hS : St (Own m (n + 1) rs mb) k fr M) (hj : fr[n]? = some s)
    (hk : k = m.blocks.size) (hn : fr.length = n + 1) :
    St (Wrote m n rs mb) k (fr.take n) { M with blocks := M.blocks.modify (k + n) kill } := by
  subst hk
  have hW := hS.world.wrote
  obtain ⟨blk, hb, -⟩ := hS.slots _ _ hj
  have hsz := hW.size
  refine ⟨⟨hW.bsize, hW.frame, ?_, fun i hi => ?_, fun i b hi hb' => ?_⟩, fun i u hu => ?_,
    fun M1 i f hi _ hW1 => hW1.modify (by rw [List.length_take] at hi; omega) f⟩
  · simp only [Array.size_modify]
    omega
  · simp only [Array.getElem?_modify, ite_eq_right (show ¬ m.blocks.size + n = i by omega)]
    exact hW.old i hi
  · simp only [Array.getElem?_modify] at hb'
    by_cases h : m.blocks.size + n = i
    · subst h
      rw [ite_eq_left rfl, hb] at hb'
      cases hb'
      rfl
    · rw [ite_eq_right h] at hb'
      exact hW.past i b (by omega) hb'
  · have hi := (List.getElem?_eq_some_iff.mp hu).1
    rw [List.length_take] at hi
    obtain ⟨b, h1, h2⟩ := hS.slots i u (by rwa [List.getElem?_take_of_lt (by omega)] at hu)
    refine ⟨b, ?_, h2⟩
    simp only [Array.getElem?_modify,
      ite_eq_right (show ¬ m.blocks.size + n = m.blocks.size + i by omega)]
    exact h1

/-- `ta_free` of the last slot's allocation, which nothing is under. -/
theorem St.free_held (hS : St (Own m (n + 1) rs mb) k fr M) (hj : fr[n]? = some (heldS t))
    (hk : k = m.blocks.size) (hn : fr.length = n + 1) (hp : ParentsIn m) :
    ∃ M', (Talloc.ta_free (.obj (k + n) 0)).run M = .ok ((), M') ∧
      St (Wrote m n rs mb) k (fr.take n) M' := by
  have hE := hS.end_last hj hk hn
  subst hk
  have hW := hS.world.wrote
  obtain ⟨blk, hb, hl, hkd, hd, -⟩ := hS.slots _ _ hj
  obtain ⟨hlt, hbe⟩ := Array.getElem?_eq_some_iff.mp hb
  have hleaf : TaLeaf M (m.blocks.size + n) := by
    refine ⟨by rw [blockOf_eq hb]; exact hkd, by rw [blockOf_eq hb]; exact hd,
      fun i hi hli _ q hq => ?_⟩
    by_cases h : i < m.blocks.size
    · have h1 := hW.old i h
      have hi' : i < mb.blocks.size := by rw [hW.bsize]; exact h
      obtain ⟨blk', hb', he, -⟩ := hW.frame.2.1 i h
      rw [Array.getElem?_eq_getElem hi, hb', Option.some.injEq] at h1
      have h2 : M.blocks[i].parent = m.blocks[i].parent := by
        rw [h1]
        exact (congrArg Block.parent he :)
      have := hp i h ((congrArg Block.live he :).symm.trans (h1 ▸ hli)) q (h2.symm.trans hq)
      omega
    · have := hS.world.bare i _ (by omega) (Array.getElem?_eq_getElem hi) hli
      rw [this] at hq
      cases hq
  exact ⟨_, run_ta_free_leaf hleaf hlt (by rw [hbe]; exact hl), hE⟩

end

/-! ## The caller's memory between the calls -/

/-- `errno`'s word at `e` may be written, the C string `s` is at `p`, the
bytes `d` are at `q`, and the stream's mode `"wb"` is at `w`. -/
structure SaveInv (mb : Mem) (e p q w : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (d : List Aeneas.Std.U8) : Prop where
  err : Host.Writable mb e 4 4
  path : IsCStr mb p s
  bytes : BytesAt mb q d
  mode : ReadOnlyAt mb w [119#u8, 98#u8, ⟨0⟩]

theorem SaveInv.errno {mb mb' : Mem} {e p q w : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {d : List Aeneas.Std.U8} (h : SaveInv mb e p q w s d) (hU : UnchangedIn mb mb' [(e, 4)])
    (hA : ApartAt e 4 p (s.length + 1)) (hD : ApartAt e 4 q d.length) :
    SaveInv mb' e p q w s d := by
  obtain ⟨b, o, rfl, hacc⟩ := h.err
  refine ⟨⟨b, o, rfl, accessOk_in hU hacc⟩, region_past hU ?_ h.path, ?_, h.mode.past hU ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨pb, po, rfl⟩ := region_obj h.path
    simp only [ApartAt, List.length_append, List.length_singleton] at hA ⊢
    have : s.val.length = s.length := rfl
    omega
  · rcases h.bytes with hb | hb
    · refine Or.inl (region_past hU ?_ hb)
      intro r hr
      obtain rfl := List.mem_singleton.mp hr
      obtain ⟨pb, po, rfl⟩ := region_obj hb
      simp only [ApartAt] at hD ⊢
      omega
    · exact Or.inr hb
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨blk, hb, hro⟩ := accessOk_writable hacc
    exact ⟨b, o, blk, rfl, hb, hro⟩

/-! ## The port's name has no NUL -/

section
open Aeneas.Std rmpv_misc
variable {H : Type}

theorem uadd_inv {ty : UScalarTy} {x y z : UScalar ty} (h : (x + y : Result (UScalar ty)) = .ok z) :
    z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem update_inv {α : Type} {n : Usize} {a b : Array α n} {i : Usize} {x : α}
    (h : Array.update a i x = .ok b) : i.val < n.val ∧ b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y hy
    cases Result.ok_injective h
    refine ⟨?_, by simp⟩
    have h1 := (List.getElem?_eq_some_iff.mp hy).1
    exact h1.trans_eq a.property

theorem index_inv {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = .ok x) : x ∈ a.val := by
  unfold Array.index_usize at h
  split at h
  · exact absurd h fail_not_ok
  · rename_i y hy
    cases Result.ok_injective h
    exact List.mem_of_getElem? hy

theorem digits_text (k : Nat) :
    ∀ (d : Array Aeneas.Std.U8 16#usize) (n : Usize) (rest : Aeneas.Std.U64)
      (y : Array Aeneas.Std.U8 16#usize × Usize), 16 - n.val ≤ k → (∀ c ∈ d.val, c ≠ ⟨0⟩) →
      io_utils.mkostemps_name_loop0 d n rest = .ok y → ∀ c ∈ y.1.val, c ≠ ⟨0⟩ := by
  induction k with
  | zero =>
    intro d n rest y hk hd h
    rw [io_utils.mkostemps_name_loop0] at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, ha, h⟩ := bind_eq_ok h
      have := (update_inv ha).1
      have : (16#usize : Usize).val = 16 := rfl
      omega
    · cases Result.ok_injective h
      exact hd
  | succ k ih =>
    intro d n rest y hk hd h
    rw [io_utils.mkostemps_name_loop0] at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨u, -, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      have hn1' := uadd_inv hn1
      have h1 : (1#usize : Usize).val = 1 := rfl
      refine ih _ _ _ y (by omega) (fun x hx => ?_) h
      rw [(update_inv ha).2] at hx
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hd x hx
      · have h48 : 48 ≤ x.val := by
          split at hc
          · have := uadd_inv hc
            have : (48#u8 : Aeneas.Std.U8).val = 48 := rfl
            omega
          · obtain ⟨w, -, hc⟩ := bind_eq_ok hc
            have := uadd_inv hc
            have : (97#u8 : Aeneas.Std.U8).val = 97 := rfl
            omega
        rintro rfl
        revert h48
        decide
    · cases Result.ok_injective h
      exact hd

theorem chars_text (k : Nat) :
    ∀ (d : Array Aeneas.Std.U8 16#usize) (w : Usize) (o : Array Aeneas.Std.U8 6#usize) (i : Usize)
      (y : Array Aeneas.Std.U8 6#usize), 6 - i.val ≤ k → (∀ c ∈ d.val, c ≠ ⟨0⟩) →
      (∀ c ∈ o.val.take i.val, c ≠ ⟨0⟩) →
      io_utils.mkostemps_name_loop1 d w o i = .ok y → ∀ c ∈ y.val, c ≠ ⟨0⟩ := by
  have h6 : (6#usize : Usize).val = 6 := rfl
  induction k with
  | zero =>
    intro d w o i y hk hd ho h
    rw [io_utils.mkostemps_name_loop1] at h
    rw [ite_eq_right (show ¬ i < 6#usize from fun hh => by
      have : i.val < (6#usize : Usize).val := hh
      omega)] at h
    cases Result.ok_injective h
    rwa [List.take_of_length_le (by rw [o.property]; omega)] at ho
  | succ k ih =>
    intro d w o i y hk hd ho h
    rw [io_utils.mkostemps_name_loop1] at h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨a, ha, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have hi1' := uadd_inv hi1
      have h1 : (1#usize : Usize).val = 1 := rfl
      obtain ⟨hlt, ha'⟩ := update_inv ha
      refine ih _ _ _ _ y (by omega) hd (fun x hx => ?_) h
      rw [ha', hi1', h1, List.take_add_one] at hx
      have hl := o.property
      rw [List.take_set_of_le (le_refl _), List.getElem?_set_self (by omega)] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ho x hx
      · obtain rfl : x = c := by simpa using hx
        exact hd _ (index_inv hc)
    · rename_i hlt
      have : ¬ i.val < (6#usize : Usize).val := hlt
      cases Result.ok_injective h
      rwa [List.take_of_length_le (by rw [o.property]; omega)] at ho

/-- The port's six characters are digits. -/
theorem name_text {v : Aeneas.Std.U64} {y : Array Aeneas.Std.U8 6#usize}
    (h : io_utils.mkostemps_name v = .ok y) : ∀ c ∈ y.val, c ≠ ⟨0⟩ := by
  unfold io_utils.mkostemps_name at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨w, -, h⟩ := bind_eq_ok h
  refine chars_text _ _ _ _ _ _ (le_refl _) (digits_text _ _ _ _ _ (le_refl _) ?_ hp) ?_ h
  · intro c hc
    rw [show (Array.repeat 16#usize 48#u8).val = List.replicate 16 48#u8 from rfl] at hc
    obtain ⟨-, rfl⟩ := List.mem_replicate.mp hc
    decide
  · intro c hc
    rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero] at hc
    cases hc

/-- The string after the six characters are written in it. -/
theorem put_text {t : Slice Aeneas.Std.U8} {i : Nat} {y : Array Aeneas.Std.U8 6#usize}
    (ht : ∀ c ∈ t.val, c ≠ ⟨0⟩) (hy : ∀ c ∈ y.val, c ≠ ⟨0⟩) :
    ∀ c ∈ (t.setSlice! i y.val).val, c ≠ ⟨0⟩ := by
  intro c hc
  rw [Slice.setSlice!_val, List.setSlice!] at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact ht c (List.mem_of_mem_take hc)
  · exact hy c (List.mem_of_mem_take hc)
  · exact ht c (List.mem_of_mem_drop hc)

theorem temp_loop_text (inst : host.Host H) (n : Nat) :
    ∀ (h : H) (t : Slice Aeneas.Std.U8) (flags : Aeneas.Std.I32) (i : Usize)
      (s : random.MpRandState) (r : Aeneas.Std.I32) (a : Aeneas.Std.U64)
      (y : H × Slice Aeneas.Std.U8 × Aeneas.Std.I32 × Bool), 4294967295 - a.val ≤ n →
      i.val + 6 ≤ t.length → (∀ c ∈ t.val, c ≠ ⟨0⟩) →
      io_utils.mp_mkostemps_loop inst h t flags i s r false a = .ok y →
      ∀ c ∈ y.2.1.val, c ≠ ⟨0⟩ := by
  induction n with
  | zero =>
    intro h t flags i s r a y ha _ ht he
    rw [temp_end inst h t flags i s r a (by omega)] at he
    cases Result.ok_injective he
    exact ht
  | succ n ih =>
    intro h t flags i s r a y ha hi ht he
    by_cases hlt : a.val < 4294967295
    · obtain ⟨a', ha', hr⟩ := temp_round inst h t flags i s r a hlt hi
      rw [hr] at he
      obtain ⟨x, -, he⟩ := bind_eq_ok he
      obtain ⟨z, hz, he⟩ := bind_eq_ok he
      obtain ⟨p, -, he⟩ := bind_eq_ok he
      obtain ⟨w, -, he⟩ := bind_eq_ok he
      have ht' := put_text (i := i.val) ht (name_text hz)
      split at he
      · cases Result.ok_injective he
        exact ht'
      · obtain ⟨u, -, he⟩ := bind_eq_ok he
        split at he
        · cases Result.ok_injective he
          exact ht'
        · refine ih _ _ _ _ _ _ _ y (by omega) ?_ ht' he
          rw [show (t.setSlice! i.val z.val).length = t.length by simp [Slice.length]]
          exact hi
    · rw [temp_end inst h t flags i s r a hlt] at he
      cases Result.ok_injective he
      exact ht

/-- The name `mp_mkostemps` gives back has no NUL where the one it is given
has none. -/
theorem temp_text (inst : host.Host H) {h : H}
    {s : Slice Aeneas.Std.U8} {suf flags : Aeneas.Std.I32}
    {y : Aeneas.Std.I32 × H × Slice Aeneas.Std.U8} (hs : ∀ c ∈ s.val, c ≠ ⟨0⟩)
    (he : io_utils.mp_mkostemps inst h s suf flags = .ok y) : ∀ c ∈ y.2.2.val, c ≠ ⟨0⟩ := by
  by_cases hL : (Loop.cnt s.val).length <
      (IScalar.hcast .Usize (core.num.I32.wrapping_add 6#i32 suf)).val
  · rw [temp_short inst h s suf flags hL] at he
    obtain ⟨w, -, he⟩ := bind_eq_ok he
    cases Result.ok_injective he
    exact hs
  · obtain ⟨i, hi, hr⟩ := temp_start inst h s suf flags hL
    rw [hr] at he
    split at he
    · obtain ⟨w, -, he⟩ := bind_eq_ok he
      cases Result.ok_injective he
      exact hs
    · rename_i h0
      have hle := Loop.cnt_length_le s.val
      have hfit := temp_fits (s := s.val) (i := i.val) (by omega) (not_not.mp h0)
      obtain ⟨x, -, he⟩ := bind_eq_ok he
      obtain ⟨z, hz, he⟩ := bind_eq_ok he
      have ht := temp_loop_text inst _ _ _ _ _ _ _ _ _ (le_refl _) hfit hs hz
      split at he
      · cases Result.ok_injective he
        exact ht
      · obtain ⟨w, -, he⟩ := bind_eq_ok he
        cases Result.ok_injective he
        exact ht

/-- What a C string holds as the port reads it. -/
theorem path_text {m : Mem} {p : Ptr} {s : Slice Aeneas.Std.U8} (h : IsCStr m p s) :
    ∃ y, bstr.bstr0 s = .ok y ∧ IsCStr m p y ∧ (∀ c ∈ y.val, c ≠ ⟨0⟩) ∧ y.length ≤ s.length := by
  obtain ⟨y, hy, hv⟩ := bstr0_ok s
  refine ⟨y, hy, h.content hy, fun c hc e => ?_, ?_⟩
  · rw [hv] at hc
    subst e
    exact Loop.cnt_nz _ _ hc rfl
  · show y.val.length ≤ s.val.length
    rw [hv]
    exact Loop.cnt_length_le _

/-- The name with six characters more. -/
theorem name_of {y : Slice Aeneas.Std.U8} (h : ∀ c ∈ y.val, c ≠ ⟨0⟩) (hl : y.length < allocBound) :
    ∃ t : Slice Aeneas.Std.U8, t.val = y.val ++ exes ∧ (∀ c ∈ t.val, c ≠ ⟨0⟩) ∧
      t.length = y.length + 6 := by
  have h6 : exes.length = 6 := rfl
  have hl' : y.val.length < 2 ^ 20 := hl
  have hle : (y.val ++ exes).length ≤ Usize.max := by
    have := usize_max_ge
    rw [List.length_append]
    omega
  refine ⟨Slice.from _ hle, Slice.from_val _ _, fun c hc => ?_, ?_⟩
  · rw [Slice.from_val] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c hc
    · obtain ⟨-, rfl⟩ := List.mem_replicate.mp hc
      decide
  · show (Slice.from _ hle).val.length = _
    rw [Slice.from_val, List.length_append]
    rfl

/-- The port's `"wb"`. -/
def writeMode : Slice Aeneas.Std.U8 := Array.to_slice (Array.make 2#usize [119#u8, 98#u8])

theorem writeMode_val : writeMode.val = [119#u8, 98#u8] := by
  unfold writeMode
  rw [Array.val_to_slice]
  rfl

/-- The port, its strings by their bytes: `t` is the name it prints, and `y`
the C string's content. -/
theorem save_port (inst : host.Host H) (h : H) (s d y t : Slice Aeneas.Std.U8)
    (hy : bstr.bstr0 s = .ok y) (ht : t.val = y.val ++ exes) (hl : y.val.length + 6 ≤ 4294967295) :
    io_utils.mp_save_to_file inst h s d =
      Aeneas.Std.bind (io_utils.mp_mkostemps inst h t 0#i32 524288#i32) fun p =>
      if p.1 < 0#i32 then .ok (false, p.2.1) else
      Aeneas.Std.bind (inst.fdopen p.2.1 p.1 writeMode) fun o =>
      match o.1 with
      | none =>
        Aeneas.Std.bind (inst.close o.2 p.1) fun c =>
        Aeneas.Std.bind (inst.unlink c.2 p.2.2) fun u => .ok (false, u.2)
      | some fs =>
        Aeneas.Std.bind (if d.length = 0 then .ok (1#usize, o.2) else inst.fwrite o.2 d fs) fun w =>
        Aeneas.Std.bind (inst.fclose w.2 fs) fun c =>
        if w.1 > 0#usize ∧ c.1 = 0#i32 then
          Aeneas.Std.bind (inst.rename c.2 p.2.2 y) fun q => .ok (decide (q.1 = 0#i32), q.2)
        else Aeneas.Std.bind (inst.unlink c.2 p.2.2) fun u => .ok (false, u.2) := by
  unfold io_utils.mp_save_to_file
  rw [hy, Aeneas.Std.bind_ok]
  have hx : (Array.to_slice (Array.repeat 6#usize 88#u8)).val = exes := by
    rw [Array.val_to_slice]
    rfl
  obtain ⟨v, hv, hvt⟩ : ∃ v : alloc.vec.Vec Aeneas.Std.U8,
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ⟨y⟩
        (Array.to_slice (Array.repeat 6#usize 88#u8)) = .ok v ∧ v.slice = t := by
    refine ⟨_, extend_from_slice_u8 _ _ (by rw [hx]; exact hl), Slice.ext _ _ ?_⟩
    rw [ht]
    exact (alloc.vec.Vec.from_val _ _).trans (congrArg (y.val ++ ·) hx)
  have hd : ∀ s : Slice Aeneas.Std.U8, alloc.vec.Vec.deref ⟨s⟩ = s := fun s => 
    Slice.ext _ _ (Slice.from_val _ _)
  simp only [lift, Aeneas.Std.bind_ok, to_vec_u8, hv, alloc.vec.Vec.deref_mut, hvt, hd,
    io_utils.O_CLOEXEC, core.slice.Slice.is_empty, decide_eq_true_eq, uncurry_apply_pair]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨fd, h1, s2⟩ := p
  show (if fd < 0#i32 then _ else _) = (if fd < 0#i32 then _ else _)
  by_cases hfd : fd < 0#i32
  · rw [ite_eq_left hfd, ite_eq_left hfd]
  rw [ite_eq_right hfd, ite_eq_right hfd]
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨o, h2⟩ := o
  cases o with
  | none => rfl
  | some fs =>
    show Aeneas.Std.bind (if d.length = 0 then _ else _) _ =
      Aeneas.Std.bind (if d.length = 0 then _ else _) _
    have tail : ∀ (w : Usize) (h3 : H), (Aeneas.Std.bind (inst.fclose h3 fs) fun c =>
        if w > 0#usize then
          if c.1 = 0#i32 then
            Aeneas.Std.bind (inst.rename c.2 s2 y) fun q => .ok (decide (q.1 = 0#i32), q.2)
          else Aeneas.Std.bind (inst.unlink c.2 s2) fun u => .ok (false, u.2)
        else Aeneas.Std.bind (inst.unlink c.2 s2) fun u => .ok (false, u.2)) =
        Aeneas.Std.bind (inst.fclose h3 fs) fun c =>
        if w > 0#usize ∧ c.1 = 0#i32 then
          Aeneas.Std.bind (inst.rename c.2 s2 y) fun q => .ok (decide (q.1 = 0#i32), q.2)
        else Aeneas.Std.bind (inst.unlink c.2 s2) fun u => .ok (false, u.2) := by
      intro w h3
      refine congrArg _ (funext fun c => ?_)
      by_cases h1 : w > 0#usize
      · by_cases h2 : c.1 = 0#i32
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 h.2]
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]
    by_cases h0 : d.length = 0
    · rw [ite_eq_left h0, ite_eq_left h0, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok]
      exact tail 1#usize h2
    · rw [ite_eq_right h0, ite_eq_right h0, Aeneas.Std.bind_assoc]
      exact congrArg _ (funext fun w => (Aeneas.Std.bind_ok _ _).trans (tail w.1 w.2))
end

/-! ## The tests of the two sides -/

theorem mode_at {m : Mem} {p : Ptr} (h : Region m p [119#u8, 98#u8, ⟨0⟩]) :
    IsCStr m p writeMode := by
  unfold IsCStr
  rw [writeMode_val]
  exact h

theorem mode_text : ∀ c ∈ writeMode.val, c ≠ ⟨0⟩ := by
  rw [writeMode_val]
  decide

theorem fd_test (r : I32) : decide (r < (0 : I32)) = true ↔ i32 r < 0#i32 := by
  rw [decide_eq_true_iff]
  rfl

theorem not_null_test {p : Ptr} : (!(p != Ptr.null)) = true ↔ p = .null := by
  cases p <;> simp [bne]

/-- C's test for bytes to write, and the port's. -/
theorem some_bytes_test {m : Mem} {p : Ptr} {n : U64} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : BytesAt m p s.val) (hn : n.toNat = s.length) :
    ((p != Ptr.null) && (n != 0)) = true ↔ ¬ s.length = 0 := by
  rcases h with h | ⟨rfl, h⟩
  · obtain ⟨b, o, rfl⟩ := region_obj h
    have h1 : ((Ptr.obj b o) != Ptr.null) = true := rfl
    rw [h1, Bool.true_and, bne_iff_ne, Ne, not_iff_not]
    constructor
    · rintro rfl
      exact hn.symm
    · intro h0
      obtain ⟨bv⟩ := n
      exact congrArg UInt.mk (BitVec.eq_of_toNat_eq (hn.trans h0))
  · have : s.length = 0 := by
      show s.val.length = 0
      rw [h]
      rfl
    simp [this]

/-- `written > 0` and `!ret`. -/
theorem count_test {n : U64} {w : Aeneas.Std.Usize} (h : w.val = n.toNat) :
    decide (n > SInt.toU 64 (0 : I32)) = true ↔ w > 0#usize := by
  rw [decide_eq_true_iff]
  show (SInt.toU 64 (0 : I32)).toNat < n.toNat ↔ (0#usize : Aeneas.Std.Usize).val < w.val
  rw [h]
  rfl

theorem zero_test (r : I32) : (!(r != 0)) = true ↔ i32 r = 0#i32 := by
  have := i32_eq_test r 0
  rw [show (!(r != 0)) = (r == 0) by simp [bne]]
  exact this

theorem zero_truth (r : I32) : ((SInt.ofBool 32 (!(r != 0))) != 0) = decide (i32 r = 0#i32) := by
  have h := zero_test r
  cases hb : !(r != 0) with
  | true => rw [decide_eq_true (h.mp hb)]; rfl
  | false =>
    rw [decide_eq_false fun h0 => by rw [h.mpr h0] at hb; cases hb]
    rfl

/-! ## The script -/

set_option hygiene false in
/-- The state after a call that wrote `errno` at most, from what the call's
contract says of the memory (`hU`). -/
macro "save_called " hap:ident had:ident : tactic => `(tactic| (
  obtain ⟨mb', hS', hUb⟩ := hS.own_call rfl rfl hU hI.err (List.mem_singleton_self _)
  replace hI := hI.errno hUb $hap $had
  clear hS hU hUb
  have hS := hS'
  clear hS'
  try dsimp only
  sim_lines))

set_option hygiene false in
/-- The end of the function: the name is freed and the result read. -/
macro "save_end " hp:ident : tactic => `(tactic| (
  sim_lines
  refine Equiv.Sim.step_ex (hS.free_held (n := 6) rfl rfl rfl $hp) fun M9 hS9 => ?_
  clear hS
  have hS := hS9
  clear hS9
  simp only [List.take_succ_cons, List.take_zero] at hS
  sim_lines
  refine hS.left_wrote rfl rfl fun M' hU hU' => ⟨Equiv.unchangedIn_unchanged hU hU', ?_⟩
  first | rfl | exact (Equiv.zero_truth _).symm))


set_option hygiene false in
/-- The file removed by its name, which is freed. -/
macro "save_unlink " hu:ident had:ident : tactic => `(tactic| (
  refine Equiv.Sim.call ($hu _ _ _ t1 ((hS.wrote rfl rfl).writable_mb hI.err)
    (hS.held_cstr (j := 6) rfl) ht1) (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
  rintro _ M5 ⟨_, w5⟩ - ⟨hU, -⟩
  save_called hap $had
  save_end h_parents))

set_option hygiene false in
/-- The script of `mp_save_to_file`: `fp` is the file's path and `tx` its
bytes, `dt` the bytes to write and `dx` the port's, `sz` their number; `fm`
and `md` are the format of the name and the mode of the stream, `oom` is
talloc's test of an allocation, `mk` the theorem of `mp_mkostemps`, and the
rest are the contracts of the world's calls. -/
macro "sim_save " fp:ident tx:ident ht:ident &" small " hsm:ident &" apart " hap:ident
    &" bytes " dt:ident dx:ident hd:ident &" count " sz:ident hc:ident &" apart " had:ident
    &" format " fm:ident &" mode " md:ident &" checked " oom:ident &" make " mk:ident
    &" print " pr:ident &" open " ho:ident &" write " hw:ident &" end " he:ident
    &" close " hcl:ident &" rename " hr:ident &" unlink " hu:ident : tactic => `(tactic| (
  have hF : Equiv.Region m $fm (([37#u8, 115#u8] ++ Equiv.exes) ++ [⟨0⟩]) := by
    clear * - h_statics; static_region h_statics
  have hW : Equiv.ReadOnlyAt m $md [119#u8, 98#u8, ⟨0⟩] := by
    clear * - h_statics
    obtain ⟨m0, h0, hx⟩ := h_statics
    refine Equiv.ReadOnlyAt.of_block (Equiv.Eff.init (by eff_run) h0) hx ?_
    decide +kernel
  obtain ⟨y, hy, hfp, hy0, hyl⟩ := Equiv.path_text $ht
  obtain ⟨t, ht, ht0, htl⟩ := Equiv.name_of hy0 (Nat.lt_of_le_of_lt hyl $hsm)
  have hsm : y.val.length < Equiv.allocBound := Nat.lt_of_le_of_lt hyl $hsm
  rw [Equiv.save_port inst h $tx $dx y t hy ht (by unfold Equiv.allocBound at hsm; omega)]
  have hap := Equiv.apartAt_mono $hap (Nat.add_le_add_right hyl 1)
  obtain ⟨fb, atOff, rfl⟩ := Equiv.region_obj $ht
  have hoom : ∀ fuel b, $oom fuel (.obj b 0) = pure (.obj b 0) := by
    intro fuel b
    unfold $oom
    rfl
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_begin_as Equiv.Begin.fresh
  sim_norm
  refine Equiv.Sim.once ?_
  sim_norm
  sim_norm
  refine Equiv.Sim.assoc (Equiv.Sim.step_ex (hS.store_bool (j := 0) rfl _) fun M1 hS1 => ?_)
  clear hS
  have hS := hS1
  clear hS1
  simp only [List.set] at hS
  sim_norm
  have hspell : Equiv.Contract.Spelled m ([37#u8, 115#u8] ++ Equiv.exes)
      [.ptr "const char" (.obj fb atOff)] t.val := by
    rw [ht]
    exact Equiv.spelled_name hfp hy0
  have hroom : t.val.length + 1 < Achates.Mem.allocLimit := by
    have h1 : t.val.length = y.val.length + 6 := htl
    have h2 : Equiv.allocBound + 7 < Achates.Mem.allocLimit := by decide
    omega
  refine Equiv.Sim.assoc (Equiv.Sim.step_ex (hS.print_held $pr rfl rfl hF (by decide)
    hspell hroom [(p_errno, 4)]) fun M2 hS2 => ?_)
  clear hS
  have hS := hS2
  clear hS2
  simp only [List.cons_append, List.nil_append] at hS
  simp only [hoom]
  sim_lines
  have h31 : t.length < 2 ^ 31 := by
    have h2 : Equiv.allocBound + 6 < 2 ^ 31 := by decide
    have h1 : y.val.length = y.length := rfl
    omega
  have hn6 : ∀ l, Equiv.ApartAt p_errno 4 (.obj (m.blocks.size + 6) 0) l := by
    obtain ⟨eb, eo, rfl, hacc⟩ := id h_errno
    have := Equiv.accessOk_lt hacc
    exact fun _ => Or.inl (by omega)
  have hI : Equiv.SaveInv m p_errno (.obj fb atOff) $dt $md y ($dx).val :=
    ⟨h_errno, hfp, $hd, hW⟩
  refine Equiv.Sim.call_eq ($mk h _ (hS.statics h_statics) _ t
    (hS.held_cstr (j := 6) rfl) (0 : Achates.I32) (524288 : Achates.I32) h31
    h_random p_errno ((hS.wrote rfl rfl).writable_mb hI.err)
    h_errno_static (hn6 _) _ (by assumption) (by assumption) _ (by assumption) _ (by assumption) _
    (by assumption) _ (by assumption)) (by sim_fuel_mono) rfl ?_
  rintro r M2 ⟨fd, w1, t1⟩ heq ⟨hU, hfd, hT, -⟩
  have ht1 := Equiv.temp_text inst ht0 heq
  obtain ⟨mb, hS2, hUb⟩ := hS.held_call (n := 6) rfl rfl rfl hU hI.err
    (List.mem_singleton_self _) hT
  replace hI := hI.errno hUb hap $had
  clear hS hU hT hUb heq
  have hS := hS2
  clear hS2
  dsimp only at hfd ht1
  subst hfd
  simp only [List.set] at hS
  try dsimp only
  sim_lines
  sim_if Equiv.fd_test r
  · save_end h_parents
  sim_norm
  sim_lines
  refine Equiv.Sim.call ($ho _ w1 r _ Equiv.writeMode ((hS.wrote rfl rfl).writable_mb hI.err)
    (Equiv.mode_at (hS.region (m := mb) hI.mode.1)) Equiv.mode_text)
    (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
  rintro c M3 ⟨o, w2⟩ - ⟨hU, hback, hnull, hname⟩
  have hback : Achates.CVal.decode (α := Achates.Ptr) (Achates.CVal.encode c) = .ok c := hback
  dsimp only at hnull hname
  save_called hap $had
  cases o with
  | none =>
    obtain rfl := hnull.mpr rfl
    sim_lines
    refine Equiv.Sim.call ($hcl _ _ r ((hS.wrote rfl rfl).writable_mb hI.err))
      (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
    rintro _ M4 ⟨_, w3⟩ - ⟨hU, -⟩
    save_called hap $had
    save_unlink $hu $had
  | some fs =>
    have hc0 : ¬ (!(c != Achates.Ptr.null)) = true := fun h => by
      have := hnull.mp (Equiv.not_null_test.mp h)
      cases this
    refine Equiv.Sim.ite_bind (fun h => absurd h hc0) (fun _ => ?_)
    try dsimp only
    rw [Equiv.port_ite_bind]
    sim_if Equiv.some_bytes_test hI.bytes $hc
    · sim_lines
      have hD := hI.bytes.resolve_right fun h => hq (show ($dx).val.length = 0 by rw [h.2]; rfl)
      refine Equiv.Sim.call ($hw _ _ $dt $sz $dx c fs
        ((hS.wrote rfl rfl).writable_mb hI.err) (hS.region (m := mb') hD) $hc
        (Nat.pos_of_ne_zero hq) (hname fs rfl)) (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
      rintro n M4 ⟨w, w3⟩ - ⟨hU, hn⟩
      have hcnt := Equiv.count_test hn
      save_called hap $had
      refine Equiv.Sim.call ($he _ _ c fs ((hS.wrote rfl rfl).writable_mb hI.err)
        (hname fs rfl)) (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
      rintro r2 M5 ⟨c2, w4⟩ - ⟨hU, hr2⟩
      dsimp only at hr2
      subst hr2
      save_called hap $had
      refine Equiv.Sim.ite_bind (fun h1 => ?_) (fun h1 => ?_)
      · sim_lines
        sim_if (show (!(r2 != 0)) = true ↔ (_ ∧ Equiv.i32 r2 = 0#i32) from
          ⟨fun h => ⟨hcnt.mp h1, (Equiv.zero_test r2).mp h⟩, fun h => (Equiv.zero_test r2).mpr h.2⟩)
        · sim_lines
          refine Equiv.Sim.call ($hr _ _ _ _ t1 y ((hS.wrote rfl rfl).writable_mb hI.err)
            (hS.held_cstr (j := 6) rfl) ht1 (hS.region (m := mb') hI.path) hy0)
            (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
          rintro r3 M6 ⟨q, w5⟩ - ⟨hU, hq'⟩
          dsimp only at hq'
          subst hq'
          save_called hap $had
          refine Equiv.Sim.step_ex (hS.store_bool (j := 0) rfl _) fun M7 hS7 => ?_
          clear hS
          have hS := hS7
          clear hS7
          simp only [List.set] at hS
          save_end h_parents
        · sim_lines
          save_unlink $hu $had
      · sim_norm
        rw [ite_eq_right (show ¬ (_ ∧ Equiv.i32 r2 = 0#i32) from fun h => h1 (hcnt.mpr h.1))]
        sim_lines
        save_unlink $hu $had
    · rw [Aeneas.Std.bind_ok]
      have hcnt := Equiv.count_test (n := Achates.SInt.toU 64 (1 : Achates.I32)) (w := 1#usize) rfl
      sim_lines
      refine Equiv.Sim.call ($he _ _ c fs ((hS.wrote rfl rfl).writable_mb hI.err)
        (hname fs rfl)) (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
      rintro r2 M5 ⟨c2, w4⟩ - ⟨hU, hr2⟩
      dsimp only at hr2
      subst hr2
      save_called hap $had
      sim_lines
      sim_if (show (!(r2 != 0)) = true ↔ (_ ∧ Equiv.i32 r2 = 0#i32) from
        ⟨fun h => ⟨hcnt.mp rfl, (Equiv.zero_test r2).mp h⟩, fun h => (Equiv.zero_test r2).mpr h.2⟩)
      · sim_lines
        refine Equiv.Sim.call ($hr _ _ _ _ t1 y ((hS.wrote rfl rfl).writable_mb hI.err)
          (hS.held_cstr (j := 6) rfl) ht1 (hS.region (m := mb') hI.path) hy0)
          (Equiv.FuelMono.of_const fun _ _ => rfl) ?_
        rintro r3 M6 ⟨q, w5⟩ - ⟨hU, hq'⟩
        dsimp only at hq'
        subst hq'
        save_called hap $had
        refine Equiv.Sim.step_ex (hS.store_bool (j := 0) rfl _) fun M7 hS7 => ?_
        clear hS
        have hS := hS7
        clear hS7
        simp only [List.set] at hS
        save_end h_parents
      · sim_lines
        save_unlink $hu $had))

end Equiv
