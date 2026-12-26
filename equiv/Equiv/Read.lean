import Equiv.CursorLoop
import Equiv.CStrBack
import Equiv.TreeApart
import Equiv.TreeBuild
import Equiv.Alloc
import Equiv.TreeGrowAt
import Equiv.LoopCStr

/-!
# A function that reads a value off a text it may write

`json.c`'s readers take the text through a cursor (`char **src`), move
the cursor on, end the strings they find in the text itself with a NUL
where they can, and allocate what does not fit there under `ta_parent`.
The value they read (`struct mpv_node *dst`) then points into the text
and into the blocks made. The port takes the text as a slice and the
position as a `usize`, and gives both back.

* `GrownUnder`: the frame of such a call. What it made hangs off the
  parent, at any depth; of the memory it was given, it wrote only the
  regions named.
* `Room`: the cursor and the text can be written, and lie apart.
* `At`: where such a function stands, a cursor `pos` bytes into the text
  as it is by now.
* `Stays`: the value read is there, and stays there while the blocks made
  since the call and the text before the cursor are kept, wherever the
  value's own bytes are moved. A caller that puts the value in an array
  and reads on needs it.
* `Gives`: what the theorem of a reader says of its return.
-/

namespace Equiv.Read
open Achates Equiv.Tree

/-! ## The frame -/

/-- `m'` is `m` after a call that allocated under `ctx` and wrote the
regions `rs`: every block of `m` is in `m'` with everything but its bytes,
and each byte outside the regions as it was; every block after them that
is live, but for the locals `ks` of a call under way, is a talloc
allocation whose parent is `ctx`'s block or another block after them. -/
def GrownUnder (m m' : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) (ks : List Nat := []) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i blk, m.blocks[i]? = some blk → ∃ blk', m'.blocks[i]? = some blk' ∧
    { blk' with data := blk.data } = blk ∧ blk'.data.size = blk.data.size ∧
    ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = blk.data[j]?) ∧
  (∀ i blk, m.blocks.size ≤ i → i ∉ ks → m'.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ (blk.parent = parentOf ctx ∨ ∃ j, blk.parent = some j ∧ m.blocks.size ≤ j))

section
variable {m M M' : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat}

theorem grown_refl (m : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) : GrownUnder m m ctx rs [] :=
  ⟨Nat.le_refl _, fun i blk h => ⟨blk, h, rfl, rfl, fun _ _ => rfl⟩,
    fun i blk hi _ hb _ => by
      have := (Array.getElem?_eq_some_iff.mp hb).1
      omega⟩

/-- What two blocks that differ in their bytes alone share. -/
theorem block_but_data {blk blk' : Block} (e : { blk' with data := blk.data } = blk) :
    blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
      blk'.kind = blk.kind ∧ blk'.dtor = blk.dtor ∧ blk'.parent = blk.parent := by
  rw [← e]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the caller could access, it still can. -/
theorem GrownUnder.access (h : GrownUnder m M ctx rs ks) {b : Nat} {o : Int} {n al : Nat} {w : Bool}
    (ha : AccessOk m b o n al w) : AccessOk M b o n al w := by
  unfold AccessOk at ha ⊢
  split at ha
  · rename_i blk hb
    obtain ⟨blk', hb', e, hsz, -⟩ := h.2.1 b blk hb
    obtain ⟨e1, e2, e3, -⟩ := block_but_data e
    rw [hb']
    simp only [e1, e2, e3, hsz]
    exact ha
  · exact ha.elim

theorem GrownUnder.parent (h : GrownUnder m M ctx rs ks) {q : Ptr} (hq : TallocParent m q) :
    TallocParent M q := by
  rcases hq with rfl | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact .inl rfl
  · obtain ⟨blk', hb', e, -⟩ := h.2.1 b blk hb
    obtain ⟨e1, -, -, e4, -⟩ := block_but_data e
    exact .inr ⟨b, blk', rfl, hb', e1.trans hl, e4.trans hk⟩

/-- A write inside one of the regions. -/
theorem GrownUnder.wr_in (h : GrownUnder m M ctx rs ks) {b : Nat} {o o0 : Int} {n : Nat}
    {bs : Array MByte} (hr : ((Ptr.obj b o0, n) : Ptr × Nat) ∈ rs) (h0 : o0 ≤ o)
    (h1 : o + bs.size ≤ o0 + n) : GrownUnder m (wr M b o bs) ctx rs ks := by
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simpa using hs, fun i blk hb => ?_, fun i blk hi hni hb hl => ?_⟩
  · obtain ⟨blk', hb', he, hsz, hj⟩ := hk i blk hb
    rw [wr_getElem?, hb']
    by_cases hc : 0 ≤ o ∧ b = i
    · rw [ite_eq_left hc]
      refine ⟨{ blk' with data := write blk'.data o.toNat bs }, rfl, he, ?_, fun j hj' => ?_⟩
      · simpa only [Loop.size_write] using hsz
      · rw [Loop.write_get, ite_eq_right ?_]
        · exact hj j hj'
        · have := hj' _ hr
          simp only [ApartAt, hc.2, ne_eq, not_true_eq_false, false_or] at this
          omega
    · rw [ite_eq_right hc]
      exact ⟨blk', rfl, he, hsz, hj⟩
  · rw [wr_getElem?] at hb
    split at hb
    · cases hx : M.blocks[i]? with
      | none => rw [hx] at hb; cases hb
      | some b0 =>
        rw [hx] at hb
        cases hb
        exact hn i b0 hi hni hx hl
    · exact hn i blk hi hni hb hl

/-- A write to a block made since. -/
theorem GrownUnder.wr_new (h : GrownUnder m M ctx rs ks) {b : Nat} (hb : m.blocks.size ≤ b)
    (o : Int) (bs : Array MByte) : GrownUnder m (wr M b o bs) ctx rs ks := by
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simpa using hs, fun i blk hb' => ?_, fun i blk hi hni hb' hl => ?_⟩
  · obtain ⟨blk', hb1, rest⟩ := hk i blk hb'
    have := (Array.getElem?_eq_some_iff.mp hb').1
    exact ⟨blk', by rw [wr_getElem?, ite_eq_right (by omega)]; exact hb1, rest⟩
  · rw [wr_getElem?] at hb'
    split at hb'
    · cases hx : M.blocks[i]? with
      | none => rw [hx] at hb'; cases hb'
      | some b0 =>
        rw [hx] at hb'
        cases hb'
        exact hn i b0 hi hni hx hl
    · exact hn i blk hi hni hb' hl

/-- A block pushed: a talloc allocation under the parent or under a block
made since. -/
theorem GrownUnder.push (h : GrownUnder m M ctx rs ks) (x : Block)
    (hx : x.live = true → x.kind = .talloc ∧
      (x.parent = parentOf ctx ∨ ∃ j, x.parent = some j ∧ m.blocks.size ≤ j)) :
    GrownUnder m { M with blocks := M.blocks.push x } ctx rs ks := by
  obtain ⟨hs, hk, hn⟩ := h
  refine ⟨by simp only [Array.size_push]; omega, fun i blk hb => ?_, fun i blk hi hni hb hl => ?_⟩
  · obtain ⟨blk', hb1, rest⟩ := hk i blk hb
    refine ⟨blk', ?_, rest⟩
    have := (Array.getElem?_eq_some_iff.mp hb1).1
    simp only [Array.getElem?_push, show ¬ i = M.blocks.size by omega, ite_false]
    exact hb1
  · simp only [Array.getElem?_push] at hb
    split at hb
    · cases hb
      exact hx hl
    · exact hn i blk hi hni hb hl

/-- One call after another: the second allocated under the parent of the
first or under a block made since, and wrote, of what the first call's
caller has, only what the first may write. -/
theorem GrownUnder.trans (h : GrownUnder m M ctx rs ks) {ctx' : Ptr} {rs' : List (Ptr × Nat)}
    (h' : GrownUnder M M' ctx' rs') (hc : parentOf ctx' = parentOf ctx ∨
      ∃ j, parentOf ctx' = some j ∧ m.blocks.size ≤ j)
    (hr : ∀ i j : Nat, i < m.blocks.size → (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) →
      ∀ r ∈ rs', ApartAt (.obj i j) 1 r.1 r.2) : GrownUnder m M' ctx rs ks := by
  obtain ⟨hs, hk, hn⟩ := h
  obtain ⟨hs', hk', hn'⟩ := h'
  refine ⟨by omega, fun i blk hb => ?_, fun i blk hi hni hb hl => ?_⟩
  · obtain ⟨b1, h1, e1, z1, d1⟩ := hk i blk hb
    obtain ⟨b2, h2, e2, z2, d2⟩ := hk' i b1 h1
    have hi := (Array.getElem?_eq_some_iff.mp hb).1
    refine ⟨b2, h2, ?_, z2.trans z1, fun j hj => (d2 j (hr i j hi hj)).trans (d1 j hj)⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := block_but_data e1
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := block_but_data e2
    cases blk
    cases b1
    cases b2
    simp only at a1 a2 a3 a4 a5 a6 c1 c2 c3 c4 c5 c6
    simp only [a1, a2, a3, a4, a5, a6, c1, c2, c3, c4, c5, c6]
  · by_cases hlt : i < M.blocks.size
    · obtain ⟨b2, h2, e2, -⟩ := hk' i _ (Array.getElem?_eq_getElem hlt)
      rw [hb] at h2
      cases h2
      obtain ⟨c1, -, -, c4, -, c6⟩ := block_but_data e2
      rw [c4, c6]
      exact hn i _ hi hni (Array.getElem?_eq_getElem hlt) (c1 ▸ hl)
    · obtain ⟨k1, p1⟩ := hn' i blk (by omega) (List.not_mem_nil) hb hl
      refine ⟨k1, ?_⟩
      rcases p1 with p1 | ⟨j, p1, hj⟩
      · rcases hc with hc | ⟨j, hc, hj⟩
        · exact .inl (p1.trans hc)
        · exact .inr ⟨j, p1.trans hc, hj⟩
      · exact .inr ⟨j, p1, by omega⟩

end

/-! ## The cursor and the text -/

/-- The cursor at `.obj bs os` and the text of `n` bytes and its NUL at
`.obj b o`: both can be written (the text's NUL need not), and lie apart. -/
structure Room (m : Mem) (bs : Nat) (os : Int) (b : Nat) (o : Int) (n : Nat) : Prop where
  src : AccessOk m bs os 8 8 true
  text : AccessOk m b o n 1 true
  apart : ApartAt (.obj bs os) 8 (.obj b o) (n + 1)

/-- Where a reader stands: the frame so far, the cursor `pos` bytes into
the text, and the text, `s`, as it is by now. -/
structure At (m M : Mem) (ctx : Ptr) (rs : List (Ptr × Nat)) (ks : List Nat) (bs : Nat) (os : Int)
    (b : Nat) (o : Int) (s : List Aeneas.Std.U8) (pos : Nat) : Prop where
  grown : GrownUnder m M ctx rs ks
  room : Room M bs os b o s.length
  src : FieldIs M (.obj bs os) 0 Ptr (.obj b (o + (pos : Int)))
  text : Region M (.obj b o) (s ++ [⟨0⟩])
  le : pos ≤ s.length
  srcIn : ((Ptr.obj bs os, 8) : Ptr × Nat) ∈ rs
  textIn : ((Ptr.obj b o, s.length) : Ptr × Nat) ∈ rs

section
variable {m M M' : Mem} {ctx : Ptr} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int}
  {b : Nat} {o : Int} {s : List Aeneas.Std.U8} {pos : Nat}

theorem Room.wr {n : Nat} (h : Room M bs os b o n) (b' : Nat) (o' : Int) (x : Array MByte) :
    Room (wr M b' o' x) bs os b o n :=
  ⟨(accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.src, (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.text, h.apart⟩

/-- `*src`. -/
theorem At.load (h : At m M ctx rs ks bs os b o s pos) :
    (Mem.load Ptr (.obj bs os)).run M = .ok (.obj b (o + (pos : Int)), M) :=
  (fieldIs_zero.mp h.src).2

/-- `**src`. -/
theorem At.char (h : At m M ctx rs ks bs os b o s pos) :
    (Mem.load I8 (.obj b (o + (pos : Int)))).run M = .ok (Loop.cI8 (Loop.cat s pos), M) :=
  Loop.walk_load h.text (fun _ _ => rfl) pos h.le

/-- A byte of the text, at any place up to its NUL. -/
theorem At.char_at (h : At m M ctx rs ks bs os b o s pos) {k : Nat} (hk : k ≤ s.length) :
    (Mem.load I8 (.obj b (o + (k : Int)))).run M = .ok (Loop.cI8 (Loop.cat s k), M) :=
  Loop.walk_load h.text (fun _ _ => rfl) k hk

/-- A pointer into the text, moved on. -/
theorem At.add (h : At m M ctx rs ks bs os b o s pos) {k d : Nat} (hk : k + d ≤ s.length + 1) :
    (Ptr.add (.obj b (o + (k : Int))) 1 (d : Int)).run M =
      .ok (.obj b (o + ((k + d : Nat) : Int)), M) := by
  obtain ⟨b1, o1, blk, he, hb, hl, h0, hsz, -⟩ := h.text
  cases he
  simp only [List.length_append, List.length_singleton] at hsz
  have ha : AddOk M b (o + (k : Int)) 1 (d : Int) := by
    unfold AddOk
    rw [hb]
    exact ⟨hl, by omega, by push_cast at hsz ⊢; omega⟩
  rw [s_add ha]
  congr 3
  push_cast
  omega

/-- `*src = p`, for a pointer `p` into the text. -/
theorem At.move (h : At m M ctx rs ks bs os b o s pos) {k : Nat} (hk : k ≤ s.length) :
    ∃ M', (Mem.store (.obj bs os) (Ptr.obj b (o + (k : Int)))).run M = .ok ((), M') ∧
      At m M' ctx rs ks bs os b o s k ∧ M' = wr M bs os (CVal.encode (Ptr.obj b (o + (k : Int)))) := by
  have h8 : (CVal.encode (Ptr.obj b (o + (k : Int)))).size = 8 := CStr.size_encode_ptr _
  refine ⟨_, ?_, ?_, rfl⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h8]
    exact h.room.src
  · have hap := h.room.apart
    refine ⟨h.grown.wr_in h.srcIn (Int.le_refl _) (by rw [h8]), h.room.wr _ _ _,
      fieldIs_wr_encode h.room.src rfl (by omega) (Int.le_refl _) (by decide) (by decide)
        (CStr.size_encode_ptr _) (CStr.decode_encode_obj b _),
      region_wr_apart h.text ?_, hk, h.srcIn, h.textIn⟩
    rw [h8]
    simp only [ApartAt, List.length_append, List.length_singleton] at hap ⊢
    omega

/-- `**src = 0`, before the text's end: the text with a NUL there. -/
theorem At.nul (h : At m M ctx rs ks bs os b o s pos) {k : Nat} (hk : k < s.length) :
    ∃ M', (Mem.store (.obj b (o + (k : Int))) (⟨0#8⟩ : I8)).run M = .ok ((), M') ∧
      At m M' ctx rs ks bs os b o (s.set k ⟨0⟩) pos ∧
      M' = wr M b (o + (k : Int)) (CVal.encode (⟨0#8⟩ : I8)) := by
  have he : CVal.encode (⟨0#8⟩ : I8) = (([⟨0⟩] : List Aeneas.Std.U8).map byte).toArray := by decide
  have h1 : (CVal.encode (⟨0#8⟩ : I8)).size = 1 := by decide
  have hacc : AccessOk M b (o + (k : Int)) 1 1 true := by
    have := h.room.text
    unfold AccessOk at this ⊢
    split at this
    · exact ⟨this.1, by omega, by omega, this.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact this.elim
  have hap := h.room.apart
  refine ⟨_, ?_, ⟨h.grown.wr_in h.textIn (by omega) (by rw [h1]; omega), ?_, ?_, ?_, ?_,
    h.srcIn, ?_⟩, rfl⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h1]
    exact hacc
  · rw [List.length_set]
    exact h.room.wr _ _ _
  · refine fieldIs_wr_apart h.src ?_
    rw [h1]
    simp only [ApartAt] at hap
    show _ ∨ os + 0 + (8 : Nat) ≤ _ ∨ _
    omega
  · rw [he, ← Loop.setSlice_one hk]
    exact region_wr_in k h.text rfl (by simp; omega)
  · rw [List.length_set]
    exact h.le
  · rw [List.length_set]
    exact h.textIn

/-- A write to the slot `.obj bd od` of `n` bytes, which lies apart from
the cursor and the text. -/
theorem At.wr_slot (h : At m M ctx rs ks bs os b o s pos) {bd : Nat} {od o' : Int} {n : Nat}
    {x : Array MByte} (hr : ((Ptr.obj bd od, n) : Ptr × Nat) ∈ rs ∨ m.blocks.size ≤ bd)
    (hs : ApartAt (.obj bd od) n (.obj bs os) 8)
    (ht : ApartAt (.obj bd od) n (.obj b o) (s.length + 1)) (h0 : od ≤ o')
    (h1 : o' + x.size ≤ od + n) : At m (wr M bd o' x) ctx rs ks bs os b o s pos := by
  simp only [ApartAt] at hs ht
  refine ⟨?_, h.room.wr _ _ _, fieldIs_wr_apart h.src ?_, region_wr_apart h.text ?_, h.le,
    h.srcIn, h.textIn⟩
  · rcases hr with hr | hr
    · exact h.grown.wr_in hr h0 h1
    · exact h.grown.wr_new hr _ _
  · show _ ∨ os + 0 + (8 : Nat) ≤ _ ∨ _
    omega
  · simp only [ApartAt, List.length_append, List.length_singleton]
    omega

/-- Through a callee that leaves every block of the memory as it was. -/
theorem At.same (h : At m M ctx rs ks bs os b o s pos) (hU : Unchanged M M') :
    At m M' ctx rs ks bs os b o s pos := by
  have hf : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hU.2.1 i hi]
    simp [hi]
  have hg : GrownUnder M M' ctx [] :=
    ⟨hU.1, fun i blk hb => ⟨blk, by
        rw [hf i (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, rfl, rfl, fun _ _ => rfl⟩,
      fun i blk hi _ hb hl => by
        obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
        rw [hU.2.2 i hlt hi] at hl
        cases hl⟩
  exact ⟨h.grown.trans hg (.inl rfl) (fun _ _ _ _ r hr => absurd hr List.not_mem_nil),
    ⟨hg.access h.room.src, hg.access h.room.text, h.room.apart⟩,
    fieldIs_local (hf _ (accessOk_lt h.room.src)) h.src, region_frame h.text hf, h.le, h.srcIn,
    h.textIn⟩

/-- A block pushed: a talloc allocation of the call's. -/
theorem At.push (h : At m M ctx rs ks bs os b o s pos) (x : Block)
    (hx : x.live = true → x.kind = .talloc ∧
      (x.parent = parentOf ctx ∨ ∃ j, x.parent = some j ∧ m.blocks.size ≤ j)) :
    At m { M with blocks := M.blocks.push x } ctx rs ks bs os b o s pos := by
  have hf : ∀ i, i < M.blocks.size →
      ({ M with blocks := M.blocks.push x } : Mem).blocks[i]? = M.blocks[i]? := fun i hi => by
    simp only [Array.getElem?_push, show ¬ i = M.blocks.size by omega, ite_false]
  refine ⟨h.grown.push x hx, ⟨?_, ?_, h.room.apart⟩, fieldIs_push x h.src, region_frame h.text hf,
    h.le, h.srcIn, h.textIn⟩
  · exact (accessOk_push M x (accessOk_lt h.room.src) _ _ _ _).mpr h.room.src
  · exact (accessOk_push M x (accessOk_lt h.room.text) _ _ _ _).mpr h.room.text

theorem takeWhile_same {p : Aeneas.Std.U8 → Bool} {l : List Aeneas.Std.U8}
    (h : ∀ x ∈ l, p x = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.takeWhile_cons, ite_eq_left (h a List.mem_cons_self),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- `talloc_strndup (ctx, start, *src - start)`, for `start` a place in the
text before the cursor, with no NUL between them: the bytes between in a
new allocation under `ctx`. -/
theorem At.strndup (h : At m M ctx rs ks bs os b o s pos) (hc : TallocParent M ctx) {k : Nat}
    (hk : k ≤ pos) (hnul : ∀ x ∈ (s.drop k).take (pos - k), x ≠ 0#u8)
    (hs : s.length + 2 < Mem.allocLimit) {n : U64} (hn : n.toNat = pos - k) :
    ∃ M', (Talloc.ta_xstrndup ctx (.obj b (o + (k : Int))) n).run M =
        .ok (.obj M.blocks.size 0, M') ∧
      At m M' ctx rs ks bs os b o s pos ∧ M'.blocks.size = M.blocks.size + 1 ∧
      Region M' (.obj M.blocks.size 0) ((s.drop k).take (pos - k) ++ [⟨0⟩]) := by
  have hle := h.le
  have hr : Region M (.obj b (o + (k : Int))) ((s ++ [(⟨0⟩ : Aeneas.Std.U8)]).drop k) :=
    Loop.region_drop h.text k (by simp; omega)
  have hcut : cut ((s ++ [(⟨0⟩ : Aeneas.Std.U8)]).drop k) n.toNat = (s.drop k).take (pos - k) := by
    unfold cut
    rw [hn, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact takeWhile_same fun x hx => by simpa using hnul x hx
  have hrun := run_ta_xstrndup hc hr (n := n) (by simp; omega) (by simp; omega)
  rw [hcut] at hrun
  refine ⟨_, hrun, h.push _ (fun _ => ⟨rfl, .inl rfl⟩), by simp, ?_⟩
  refine ⟨_, 0, _, rfl, Array.getElem?_push_size, rfl, Int.le_refl _, by simp, fun i hi => ?_⟩
  simp only [Int.toNat_zero, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some]

end

/-! ## The value read -/

/-- `v` is at `p` by `R`, and is at any place the `n` bytes at `p` are
moved to, in every memory that keeps the blocks not in `X` and the text's
first `k` bytes, those before the cursor. -/
def Stays {α : Type} (R : Mem → Ptr → α → Prop) (n al : Nat) (X : Nat → Prop) (b : Nat) (o : Int)
    (k : Nat) (m : Mem) (p : Ptr) (v : α) : Prop :=
  ∀ m' p', KeptBut X m m' → Tree.SameBytes n al m p m' p' →
    Tree.SameBytes k 1 m (.obj b o) m' (.obj b o) → R m' p' v

/-- What the theorem of a reader says of its return, from the cursor `pos`
bytes into the text `s` at `.obj b o`: the port returns the same number,
0 or -1; the call wrote only the cursor, the `n` bytes at `dst` and the
text's bytes, and what it made hangs off `ta_parent`; the cursor is where
the port's position is, not before `pos`, and the text is the port's, as
long as it was and the same up to `pos`. Where the number is 0, the value
read is at `dst` and stays there. Where it is -1, `dst` holds nothing to
speak of (`json.h`: "`*dst` is invalid"). -/
def Gives {α : Type} (R : Mem → Ptr → α → Prop) (n al : Nat) (m : Mem) (ta_parent dst src : Ptr)
    (b : Nat) (o : Int) (s : Aeneas.Std.Slice Aeneas.Std.U8) (pos : Aeneas.Std.Usize) (r : I32)
    (m' : Mem) (y : Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize) :
    Prop :=
  y.1 = i32 r ∧ (r = 0 ∨ r = SInt.ofInt 32 (-1)) ∧
  GrownUnder m m' ta_parent [(src, 8), (dst, n), (.obj b o, s.length)] ∧
  FieldIs m' src 0 Ptr (.obj b (o + (y.2.2.2.val : Int))) ∧ IsCStr m' (.obj b o) y.2.2.1 ∧
  y.2.2.1.length = s.length ∧ pos.val ≤ y.2.2.2.val ∧ y.2.2.2.val ≤ s.length ∧
  y.2.2.1.val.take pos.val = s.val.take pos.val ∧
  (r = 0 → R m' dst y.2.1 ∧
    Stays R n al (fun j => j < m.blocks.size) b o y.2.2.2.val m' dst y.2.1)

section
variable {α : Type} {R : Mem → Ptr → α → Prop} {n al : Nat} {X : Nat → Prop} {b : Nat} {o : Int}
  {k : Nat} {m m' : Mem} {p : Ptr} {v : α}

/-- What stays is there. -/
theorem Stays.here (h : Stays R n al X b o k m p v) {b' : Nat} {o' : Int} {w w' : Bool}
    (hp : p = .obj b' o') (ha : AccessOk m b' o' n al w) (hal : 1 < al)
    (ht : AccessOk m b o k 1 w') : R m p v := by
  subst hp
  have same : ∀ {b n al o} {w : Bool}, AccessOk m b o n al w → al = 1 ∨ 1 < al →
      Tree.SameBytes n al m (.obj b o) m (.obj b o) := by
    intro b n al o w ha hal
    unfold AccessOk at ha
    split at ha
    · rename_i blk hb
      obtain ⟨hl, h0, hn, -, h1⟩ := ha
      rcases hal with rfl | hal
      · exact sameBytes_refl hb hl h0 hn (Nat.mod_one _) (Nat.mod_one _)
      · rcases h1 with h1 | ⟨h1, h2⟩
        · omega
        · exact sameBytes_refl hb hl h0 hn h1 h2
    · exact ha.elim
  exact h m _ (keptBut_refl _ _) (same ha (.inr hal)) (same ht (.inl rfl))

/-- A region of the text's first `k` bytes stays with them. -/
theorem region_same {m m' : Mem} {b : Nat} {o : Int} {k a : Nat} {x : List Aeneas.Std.U8}
    (h : Region m (.obj b (o + (a : Int))) x) (h0 : 0 ≤ o) (hk : a + x.length ≤ k)
    (hs : Tree.SameBytes k 1 m (.obj b o) m' (.obj b o)) : Region m' (.obj b (o + (a : Int))) x := by
  obtain ⟨b1, o1, blk, he, hb, hl, h1, hsz, hd⟩ := h
  cases he
  obtain ⟨b2, o2, blk2, b3, o3, blk3, he2, hb2, -, -, he3, hb3, hl3, -, hn3, -, -, hd3⟩ := hs
  cases he2
  cases he3
  rw [hb] at hb2
  cases hb2
  refine ⟨_, _, blk3, rfl, hb3, hl3, h1, by omega, fun i hi => ?_⟩
  have := hd3 (a + i) (by omega)
  rw [show (o + (a : Int)).toNat + i = o.toNat + (a + i) by omega, this,
    ← hd i hi]
  congr 1
  omega

/-- A node that holds a string stays, whose bytes and NUL are in the
text's first `k` bytes or in a block that is kept. `R` is what the tag
and the pointer say. -/
theorem stays_string {x : List Aeneas.Std.U8} {q : Ptr} {t : U32}
    (hR : ∀ m p, FieldIs m p 8 U32 t → CStrField m p 0 x → R m p v)
    (h0 : FieldIs m p 0 Ptr q) (h8 : FieldIs m p 8 U32 t)
    (hq : (∃ a : Nat, q = .obj b (o + (a : Int)) ∧ 0 ≤ o ∧ a + x.length + 1 ≤ k ∧
        Region m q (x ++ [⟨0⟩])) ∨
      (∃ c, q = .obj c 0 ∧ ¬ X c ∧ Region m q (x ++ [⟨0⟩]))) :
    Stays R 16 8 X b o k m p v := by
  intro m' p' hk hs ht
  refine hR m' p' (Tree.fieldIs_same hs h8 (by decide) (by decide) (by decide))
    ⟨q, Tree.fieldIs_same hs h0 (by decide) (by decide) (by decide), ?_⟩
  rcases hq with ⟨a, rfl, ho, ha, hr⟩ | ⟨c, rfl, hx, hr⟩
  · exact region_same hr ho (by simp; omega) ht
  · exact region_keptBut hk hx hr

end

end Equiv.Read
