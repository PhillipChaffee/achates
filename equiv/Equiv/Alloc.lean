import Equiv.Tier2
import Equiv.StructFrame
import Equiv.MiscCopy
/-!
Allocation: a C function that takes a talloc parent and returns what it
allocated under it, against a port function that returns an owned value
(a `Vec`, an `Option` of one, a struct).

The theorem binds the parent, which the port has no counterpart for, with
`TallocParent`: NULL or the start of a live talloc allocation, the only
parents talloc accepts. What the C call may do to memory is `Grown`: every
block that was there is unchanged, and every block the call made that is
still live is a talloc allocation under the parent, so freeing the parent
frees it. The result relation says what the allocation holds.

The C model refuses an allocation of `Mem.allocLimit` (2^26) bytes or more
as `unsupported`, which agrees with nothing, so these theorems take each
byte argument shorter than `allocBound`.
-/
open Achates
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv

/-- The block a talloc parent names, as `Talloc.block` finds it: none for
NULL. -/
def parentOf : Ptr → Option Nat
  | .obj b _ => some b
  | _ => none

/-- `ctx` is a parent talloc accepts: NULL, or the start of a live talloc
allocation (`Talloc.block`). -/
def TallocParent (m : Mem) (ctx : Ptr) : Prop :=
  ctx = .null ∨ ∃ b blk, ctx = .obj b 0 ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧
    blk.kind = .talloc

/-- The byte arguments of an allocating function are shorter than this
(1 MiB) in its theorem: the C model refuses an allocation of 2^26 bytes
or more, and these functions allocate at most a few times the length of
their arguments. -/
def allocBound : Nat := 2 ^ 20

/-- `m'` is `m` and what a call allocated under `ctx`: every block of `m`
is unchanged, and every block after them that is live is a talloc
allocation whose parent is `ctx`'s block (none for NULL). -/
def Grown (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
  (∀ i (h : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
  (∀ i (h : i < m'.blocks.size), m.blocks.size ≤ i → m'.blocks[i].live = true →
    m'.blocks[i].kind = .talloc ∧ m'.blocks[i].parent = parentOf ctx)

/-- A `char *` result the port returns as an `Option`: NULL for `none`,
and for `some s` the bytes of `s` and then a NUL. -/
def OptCStr (m : Mem) (p : Ptr) : Option (List Aeneas.Std.U8) → Prop
  | none => p = .null
  | some s => Region m p (s ++ [⟨0⟩])

/-- The bytes `talloc_strndup` keeps of `bs` with the count `n`, and the
port's `strndup`: at most `n`, up to the first NUL. -/
def cut (bs : List Aeneas.Std.U8) (n : Nat) : List Aeneas.Std.U8 :=
  (bs.take n).takeWhile fun x => x != 0#u8

theorem cut_length_le (bs : List Aeneas.Std.U8) (n : Nat) : (cut bs n).length ≤ bs.length :=
  Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [List.length_take]; omega)

/-! ## The parent -/

theorem tallocParent_frame {m m' : Mem} {ctx : Ptr} (h : TallocParent m ctx)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : TallocParent m' ctx := by
  rcases h with h | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact .inl h
  · have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
    exact .inr ⟨b, blk, rfl, by rw [hf b hlt, hb], hl, hk⟩

theorem tallocParent_null (m : Mem) : TallocParent m .null := .inl rfl

theorem run_block {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (what : String) :
    (Talloc.block what ctx).run m = .ok (parentOf ctx, m) := by
  rcases h with rfl | ⟨b, blk, rfl, hb, hl, hk⟩
  · rfl
  · unfold Talloc.block
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hb,
      pure, StateT.pure, Except.pure, Except.bind, hl, hk, Bool.not_true, Bool.false_eq_true,
      ite_false, bne_self_eq_false, parentOf]

/-- The block a talloc allocation was just pushed as. -/
theorem run_block_new {m : Mem} (x : Block) (hl : x.live = true) (hk : x.kind = .talloc)
    (what : String) :
    (Talloc.block what (.obj m.blocks.size 0)).run { m with blocks := m.blocks.push x } =
      .ok (some m.blocks.size, { m with blocks := m.blocks.push x }) := by
  unfold Talloc.block
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
    Array.getElem?_push_size, pure, StateT.pure, Except.pure, Except.bind, hl, hk,
    Bool.not_true, Bool.false_eq_true, ite_false, bne_self_eq_false]

theorem push_modify_size {α : Type} (a : Array α) (x : α) (f : α → α) :
    (a.push x).modify a.size f = a.push (f x) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.size_push, Array.size_modify] at h1 h2
    rw [Array.getElem_modify, Array.getElem_push, Array.getElem_push]
    by_cases hi : i < a.size
    · simp [hi, show ¬ a.size = i by omega]
    · have : i = a.size := by omega
      subst this; simp

theorem run_setParent_new (m : Mem) (x : Block) (par : Option Nat) :
    (Talloc.setParent m.blocks.size par).run { m with blocks := m.blocks.push x } =
      .ok ((), { m with blocks := m.blocks.push { x with parent := par } }) := by
  unfold Talloc.setParent
  simp only [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure]
  rw [push_modify_size]

/-- `ta_set_parent` on an allocation just pushed. -/
theorem run_ta_set_parent_new {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (x : Block)
    (hl : x.live = true) (hk : x.kind = .talloc) :
    (Talloc.ta_set_parent (.obj m.blocks.size 0) ctx).run { m with blocks := m.blocks.push x } =
      .ok ((), { m with blocks := m.blocks.push { x with parent := parentOf ctx } }) := by
  have h' : TallocParent { m with blocks := m.blocks.push x } ctx :=
    tallocParent_frame h fun i hi => by simp [Array.getElem?_push_lt hi]
  unfold Talloc.ta_set_parent
  simp only [StateT.run_bind, run_block_new x hl hk, except_bind_ok, run_block h',
    run_setParent_new]

theorem run_discard {α : Type} {x : M α} {m m' : Mem} {a : α} (h : x.run m = .ok (a, m')) :
    (discard x).run m = .ok ((), m') := by
  simp only [discard, Functor.mapConst, StateT.run, StateT.map, Function.comp_apply,
    Function.const] at h ⊢
  rw [h]
  rfl

theorem run_ta_alloc_size {m : Mem} {ctx : Ptr} (h : TallocParent m ctx) (size : U64)
    (hs : size.toNat < Mem.allocLimit) :
    (Talloc.ta_alloc_size ctx size).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := Array.replicate size.toNat .undef, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  unfold Talloc.ta_alloc_size
  simp only [StateT.run_bind, run_discard (run_block h _), except_bind_ok,
    run_alloc _ _ _ _ _ hs]
  rw [run_ta_set_parent_new h _ rfl rfl]
  rfl

end Equiv

namespace Equiv

/-! ## `talloc_strndup` -/

/-- What `Talloc.strnBytes` reads at `.obj b off`, at most `k` bytes from
index `i`: those of `bs` from `i`, up to the first NUL. -/
theorem strnBytes_go {m : Mem} {b : Nat} {off : Int} {blk : Block} {bs : List Aeneas.Std.U8}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ off)
    (hsz : off + bs.length ≤ blk.data.size)
    (hd : ∀ i (h : i < bs.length), blk.data[off.toNat + i]? = some (byte bs[i])) :
    ∀ k i acc, i + k ≤ bs.length →
      (Talloc.strnBytes (.obj b off) k i acc).run m =
        .ok (acc.reverse ++ (((bs.drop i).take k).takeWhile fun x => x != 0#u8).map toU8, m) := by
  intro k
  induction k with
  | zero => intro i acc _; simp [Talloc.strnBytes]; rfl
  | succ k ih =>
    intro i acc hk
    rw [Talloc.strnBytes]
    simp only [StateT.run_bind]
    have hadd := run_add (off := off) (es := 1) (i := (i : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega)
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    have hi : i < bs.length := by omega
    have hx := hd i hi
    have ht : (off + (i : Int) * ((1 : Nat) : Int)).toNat = off.toNat + i := by push_cast; omega
    rw [run_loadByte (off := off + (i : Int) * ((1 : Nat) : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega) (by rw [ht]; exact hx)]
    simp only [Equiv.except_bind_ok]
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.takeWhile_cons]
    by_cases hz : bs[i] = 0#u8
    · have : toU8 bs[i] = 0 := by rw [hz]; rfl
      rw [if_pos this]; simp [hz]; rfl
    · have : toU8 bs[i] ≠ 0 := fun h => hz (toU8_inj (by rw [h]; rfl))
      rw [if_neg this, ih (i + 1) _ (by omega)]
      simp [hz]

theorem bytes_nul (c : List Aeneas.Std.U8) :
    (c.map toU8 ++ [0]).toArray.map MByte.byte = (List.map byte (c ++ [⟨0⟩])).toArray := by
  simp only [List.map_toArray, List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem run_ta_xstrndup {m : Mem} {ctx p : Ptr} {bs : List Aeneas.Std.U8} {n : U64}
    (hc : TallocParent m ctx) (hr : Region m p bs) (hn : n.toNat ≤ bs.length)
    (hs : bs.length + 1 < Mem.allocLimit) :
    (Talloc.ta_xstrndup ctx p n).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := (List.map byte (cut bs n.toNat ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := hr
  have hread : (Talloc.strnBytes (.obj b off) n.toNat 0 []).run m =
      .ok ((cut bs n.toNat).map toU8, m) := by
    rw [strnBytes_go hb hl h0 hsz hd n.toNat 0 [] (by omega)]; rfl
  have hL := cut_length_le bs n.toNat
  generalize cut bs n.toNat = c at hread hL ⊢
  unfold Talloc.ta_xstrndup
  rw [if_neg (by simp)]
  simp only [StateT.run_bind, hread, except_bind_ok]
  have hsz' : (UInt.ofNat 64 ((c.map toU8).length + 1)).toNat = c.length + 1 := by
    simp only [List.length_map, UInt.toNat, UInt.ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [Mem.allocLimit] at hs; omega)
  rw [run_ta_alloc_size (tallocParent_null m) _ (by rw [hsz']; omega)]
  simp only [except_bind_ok]
  rw [hsz']
  rw [run_storeBytes (b := m.blocks.size) (off := 0) Array.getElem?_push_size rfl (le_refl _)
    (by simp) rfl (.inl (le_refl _))]
  simp only [except_bind_ok, push_modify_size, Int.toNat_zero]
  rw [write_fresh' _ _ _ (by simp)]
  rw [run_ta_set_parent_new hc _ rfl rfl]
  simp only [except_bind_ok, bytes_nul]
  rfl

/-! ## `talloc_memdup` -/

/-- The bytes of a region, as `memcpy` reads them. -/
theorem bytesAt_all {m : Mem} {b : Nat} {off : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b off) bs) : bytesAt m b off bs.length = (bs.map byte).toArray := by
  have := bytesAt_region h 0 bs.length (by omega)
  simpa [List.slice] using this

theorem accessOk_region {m : Mem} {b : Nat} {off : Int} {bs : List Aeneas.Std.U8}
    (h : Region m (.obj b off) bs) : AccessOk m b off bs.length 1 false := by
  obtain ⟨b', off', blk, he, hb, hl, h0, hsz, hd⟩ := h
  cases he
  unfold AccessOk
  rw [hb]
  exact ⟨hl, h0, hsz, by simp, .inl (le_refl _)⟩

theorem run_ta_xmemdup {m : Mem} {ctx : Ptr} {b : Nat} {off : Int} {bs : List Aeneas.Std.U8}
    {n : U64} (hc : TallocParent m ctx) (hr : Region m (.obj b off) bs) (hn : n.toNat = bs.length)
    (hs : n.toNat < Mem.allocLimit) :
    (Talloc.ta_xmemdup ctx (.obj b off) n).run m =
      .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (
        { data := (bs.map byte).toArray, align := 16, kind := .talloc,
          parent := parentOf ctx } : Block) }) := by
  have hlt := region_lt hr
  have hacc := accessOk_region hr
  rw [← hn] at hacc
  let T : Block :=
    { data := Array.replicate n.toNat .undef, align := 16, kind := .talloc, parent := parentOf ctx }
  have h1 : ∀ w, AccessOk { m with blocks := m.blocks.push T } m.blocks.size 0 n.toNat 1 w := by
    intro w
    rw [accessOk_push_new]
    simp [T]
  have h2 : AccessOk { m with blocks := m.blocks.push T } b off n.toNat 1 false :=
    (accessOk_push m T hlt off _ _ _).mpr hacc
  have h3 : ¬ (m.blocks.size = b ∧ n.toNat > 0 ∧ (0 : Int) < off + n.toNat ∧ off < 0 + n.toNat) := by
    intro h; omega
  have hm : (Libc.memcpy (.obj m.blocks.size 0) (.obj b off) n).run
      { m with blocks := m.blocks.push T } =
      .ok (.obj m.blocks.size 0, wr { m with blocks := m.blocks.push T } m.blocks.size 0
        (bytesAt { m with blocks := m.blocks.push T } b off n.toNat)) := by
    rw [run_memcpy_if, if_pos (h1 false), if_pos h2, if_neg h3, if_pos (h1 true)]
  unfold Talloc.ta_xmemdup
  rw [if_neg (by simp)]
  simp only [StateT.run_bind, run_ta_alloc_size hc n hs, except_bind_ok]
  rw [run_discard hm]
  simp only [except_bind_ok, StateT.run_pure, except_pure, wr, le_refl, ite_true,
    push_modify_size, Int.toNat_zero, bytesAt_push m T hlt, hn, bytesAt_all hr]
  rw [write_fresh' _ _ _ (by simp [hn])]

/-- `ta_dbg_set_loc` (a debug name for an allocation) leaves memory
alone and returns its pointer. -/
theorem run_ta_dbg_set_loc {m : Mem} {p : Ptr} (h : TallocParent m p) (loc : Ptr) :
    (Talloc.ta_dbg_set_loc p loc).run m = .ok (p, m) := by
  unfold Talloc.ta_dbg_set_loc
  simp only [StateT.run_bind, run_discard (run_block h _), except_bind_ok]
  rfl

theorem tallocParent_obj {m : Mem} {b : Nat} (hb : b < m.blocks.size)
    (hl : (m.blocks[b]'hb).live = true) (hk : (m.blocks[b]'hb).kind = .talloc) :
    TallocParent m (.obj b 0) :=
  .inr ⟨b, m.blocks[b]'hb, rfl, Array.getElem?_eq_getElem hb, hl, hk⟩

/-! ## The frame -/

/-- Block `i` of `bs`, when live, is a talloc allocation whose parent is
`par`. -/
def OwnedAt (bs : Array Block) (par : Option Nat) (i : Nat) : Prop :=
  ∀ blk, bs[i]? = some blk → blk.live = true → blk.kind = .talloc ∧ blk.parent = par

/-- `CStr.Fr` for a call that allocates under the parent block `par`: `bs`
holds the caller's blocks `bs0` unchanged and then `k` pushed blocks, each
of which, when live, is numbered in `L` (counting from the first pushed)
or is a talloc allocation under `par`. One lemma for each push, change
and `kill`, as for `CStr.Fr`. -/
def FrA (par : Option Nat) (bs0 bs : Array Block) (k : Nat) (L : List Nat) : Prop :=
  bs.size = bs0.size + k ∧ CStr.Kept bs0 bs ∧
    ∀ i, bs0.size ≤ i → CStr.liveAt bs i = true → (i - bs0.size) ∈ L ∨ OwnedAt bs par i

theorem fra_refl (par : Option Nat) (bs : Array Block) : FrA par bs bs 0 [] :=
  ⟨rfl, CStr.kept_refl bs, fun i hi h => by rw [CStr.liveAt_ge bs i hi] at h; cases h⟩

theorem ownedAt_push {bs : Array Block} {par : Option Nat} {i : Nat} (h : OwnedAt bs par i)
    (hi : i < bs.size) (x : Block) : OwnedAt (bs.push x) par i := by
  intro blk hb hl
  rw [Array.getElem?_push_lt hi] at hb
  exact h blk (by rw [Array.getElem?_eq_getElem hi]; exact hb) hl

theorem fra_push {par : Option Nat} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : FrA par bs0 bs k L) (x : Block) : FrA par bs0 (bs.push x) (k + 1) (k :: L) := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_push, hs]; omega, CStr.kept_push hk x, ?_⟩
  intro i hi h
  rw [CStr.liveAt_push] at h
  split_ifs at h with he
  · left
    have : i - bs0.size = k := by omega
    rw [this]; exact List.mem_cons_self
  · have hlt : i < bs.size := by
      unfold CStr.liveAt at h
      rcases Nat.lt_or_ge i bs.size with h1 | h1
      · exact h1
      · rw [Array.getElem?_eq_none h1] at h; cases h
    rcases hl i hi h with h1 | h1
    · exact .inl (List.mem_cons_of_mem _ h1)
    · exact .inr (ownedAt_push h1 hlt x)

/-- A push of a talloc allocation under `par`. -/
theorem fra_push_owned {par : Option Nat} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : FrA par bs0 bs k L) (x : Block) (hk : x.kind = .talloc) (hp : x.parent = par) :
    FrA par bs0 (bs.push x) (k + 1) L := by
  obtain ⟨hs, hkp, hl⟩ := h
  refine ⟨by rw [Array.size_push, hs]; omega, CStr.kept_push hkp x, ?_⟩
  intro i hi h
  rw [CStr.liveAt_push] at h
  split_ifs at h with he
  · right
    intro blk hb _
    rw [he, Array.getElem?_push_size] at hb
    cases hb
    exact ⟨hk, hp⟩
  · have hlt : i < bs.size := by
      unfold CStr.liveAt at h
      rcases Nat.lt_or_ge i bs.size with h1 | h1
      · exact h1
      · rw [Array.getElem?_eq_none h1] at h; cases h
    rcases hl i hi h with h1 | h1
    · exact .inl h1
    · exact .inr (ownedAt_push h1 hlt x)

/-- A change to a block that keeps its `live` flag, kind and parent, as a
store does. -/
theorem fra_modify {par : Option Nat} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : FrA par bs0 bs k L) (j : Nat) (f : Block → Block) (hj : bs0.size ≤ j)
    (hf : ∀ b, (f b).live = b.live ∧ (f b).kind = b.kind ∧ (f b).parent = b.parent) :
    FrA par bs0 (bs.modify j f) k L := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_modify, hs], CStr.kept_modify hk j f hj, ?_⟩
  intro i hi h
  rw [CStr.liveAt_modify bs j f (fun b => (hf b).1)] at h
  rcases hl i hi h with h1 | h1
  · exact .inl h1
  · right
    intro blk hb hlv
    rw [Array.getElem?_modify] at hb
    split_ifs at hb with he
    · cases hx : bs[i]? with
      | none => rw [hx] at hb; cases hb
      | some b0 =>
        rw [hx] at hb
        cases hb
        obtain ⟨e1, e2, e3⟩ := hf b0
        rw [e1] at hlv
        obtain ⟨r1, r2⟩ := h1 b0 hx hlv
        exact ⟨by rw [e2, r1], by rw [e3, r2]⟩
    · exact h1 blk hb hlv

theorem fra_kill {par : Option Nat} {bs0 bs : Array Block} {k : Nat} {L : List Nat}
    (h : FrA par bs0 bs k L) (j : Nat) (hj : bs0.size ≤ j) :
    FrA par bs0 (bs.modify j kill) k (L.erase (j - bs0.size)) := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_modify, hs], CStr.kept_modify hk j kill hj, ?_⟩
  intro i hi h
  rw [CStr.liveAt_kill] at h
  split_ifs at h with he
  rcases hl i hi h with h1 | h1
  · exact .inl ((List.mem_erase_of_ne (by omega)).mpr h1)
  · right
    intro blk hb hlv
    rw [Array.getElem?_modify, if_neg he] at hb
    exact h1 blk hb hlv

/-- A call that left none of its blocks live but talloc allocations under
`ctx` grew the caller's memory by them. -/
theorem grown_of_fra {m m' : Mem} {ctx : Ptr} {k : Nat} {L : List Nat}
    (h : FrA (parentOf ctx) m.blocks m'.blocks k L) (hL : L = []) : Grown m m' ctx := by
  obtain ⟨hs, hk, hl⟩ := h
  subst hL
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [hk i hi, Array.getElem?_eq_getElem hi]
  · intro i hi hn hlive
    have hla : CStr.liveAt m'.blocks i = true := by
      unfold CStr.liveAt; rw [Array.getElem?_eq_getElem hi]; exact hlive
    rcases hl i hn hla with h1 | h1
    · cases h1
    · exact h1 _ (Array.getElem?_eq_getElem hi) hlive

/-- The region of a whole block that holds the bytes `bs`. -/
theorem region_block {m : Mem} {b : Nat} {bs : List Aeneas.Std.U8}
    (hb : b < m.blocks.size) (hl : (m.blocks[b]'hb).live = true)
    (hd : (m.blocks[b]'hb).data = (List.map byte bs).toArray) :
    Region m (.obj b 0) bs := by
  refine ⟨b, 0, m.blocks[b]'hb, rfl, Array.getElem?_eq_getElem hb, hl, le_refl _, ?_, ?_⟩
  · rw [hd]; simp
  · intro i hi
    rw [hd, Int.toNat_zero, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl

/-- `IsCStr` of a block that holds the bytes of `s` and a NUL. -/
theorem isCStr_block {m : Mem} {b : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hb : b < m.blocks.size) (hl : (m.blocks[b]'hb).live = true)
    (hd : (m.blocks[b]'hb).data = (List.map byte (s.val ++ [⟨0⟩])).toArray) :
    IsCStr m (.obj b 0) s := by
  refine ⟨b, 0, m.blocks[b]'hb, rfl, Array.getElem?_eq_getElem hb, hl, le_refl _, ?_, ?_⟩
  · rw [hd]; simp
  · intro i hi
    rw [hd, Int.toNat_zero, Nat.zero_add, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_eq_getElem hi]
    rfl

/-! ## The port's `strndup` -/

theorem strndup_loop_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∀ k (len : Aeneas.Std.Usize), len.val + k = min n.val s.length →
      ∃ r : Aeneas.Std.Usize, rmpv_misc.clib.strndup_loop s n len = .ok r ∧
        r.val = len.val + (((s.val.drop len.val).take k).takeWhile fun x => x != 0#u8).length := by
  intro k
  induction k with
  | zero =>
    intro len hk
    refine ⟨len, ?_, by simp⟩
    rw [rmpv_misc.clib.strndup_loop]
    by_cases h1 : len.val < n.val
    · have h2 : ¬ len.val < s.length := by
        simp only [Aeneas.Std.Slice.length] at hk ⊢; omega
      rw [if_pos (by scalar_tac), if_neg (by simp only [Aeneas.Std.Slice.len]; scalar_tac)]
    · rw [if_neg (by scalar_tac)]
  | succ k ih =>
    intro len hk
    have h1 : len.val < n.val := by omega
    have h2 : len.val < s.length := by omega
    rw [rmpv_misc.clib.strndup_loop, if_pos (by scalar_tac),
      if_pos (by simp only [Aeneas.Std.Slice.len]; scalar_tac)]
    rw [Equiv.index_ok s len h2]
    simp only [Aeneas.Std.bind_ok]
    rw [List.drop_eq_getElem_cons h2, List.take_succ_cons, List.takeWhile_cons]
    by_cases hz : s.val[len.val] = 0#u8
    · rw [if_neg (by simp [hz])]
      exact ⟨len, rfl, by simp [hz]⟩
    · rw [if_pos (by simpa using hz)]
      obtain ⟨len1, hl1, hv1⟩ := Equiv.succ_ok len (by scalar_tac)
      rw [hl1]
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨r, hr, hv⟩ := ih len1 (by omega)
      refine ⟨r, hr, ?_⟩
      rw [hv, hv1]
      simp [hz]
      omega

theorem takeWhile_eq_take {α : Type} (p : α → Bool) :
    ∀ l : List α, l.takeWhile p = l.take (l.takeWhile p).length
  | [] => rfl
  | a :: t => by
    rw [List.takeWhile_cons]
    split
    · rw [List.length_cons, List.take_succ_cons, ← takeWhile_eq_take p t]
    · rfl

/-- The port's `strndup`: a vector of at most `n` bytes of `s`, up to the
first NUL. -/
theorem strndup_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    rmpv_misc.clib.strndup s n =
      .ok ⟨Aeneas.Std.Slice.from (cut s.val n.val)
        (Nat.le_trans (cut_length_le _ _) s.property)⟩ := by
  obtain ⟨r, hr, hv⟩ := strndup_loop_ok s n (min n.val s.length) 0#usize (by simp)
  rw [rmpv_misc.clib.strndup, hr]
  simp only [Aeneas.Std.bind_ok, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  have h0 : (0#usize : Aeneas.Std.Usize).val = 0 := rfl
  rw [h0, Nat.zero_add, List.drop_zero, ← List.take_take, List.take_length] at hv
  have hlen : ((s.val.take n.val).takeWhile fun x => x != 0#u8).length ≤ n.val :=
    Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [List.length_take]; omega)
  have hlen' : ((s.val.take n.val).takeWhile fun x => x != 0#u8).length ≤ s.val.length :=
    Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [List.length_take]; omega)
  have hcut : cut s.val n.val = s.val.take r.val := by
    rw [hv, cut]
    conv_lhs => rw [takeWhile_eq_take]
    rw [List.take_take, Nat.min_eq_left hlen]
  rw [if_pos (by show r.val ≤ s.val.length; omega)]
  simp only [Aeneas.Std.bind_ok, to_vec_u8]
  congr 3
  rw [hcut]
  simp [List.slice]

/-- `strndup_ok` where the port's `strndup` was unfolded, as the
definitions a theorem unfolds include it. -/
theorem strndup_body_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    (do
      let len ← rmpv_misc.clib.strndup_loop s n 0#usize
      let s1 ← Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s { «end» := len }
      Aeneas.Std.alloc.slice.Slice.to_vec Aeneas.Std.core.clone.CloneU8 s1) =
      Aeneas.Std.Result.ok ⟨Aeneas.Std.Slice.from (cut s.val n.val)
        (Nat.le_trans (cut_length_le _ _) s.property)⟩ :=
  strndup_ok s n

theorem uofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt.ofNat 64 n).toNat = n := by
  simp only [UInt.toNat, UInt.ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

/-! ## A `struct bstr` the C side fills in -/

/-- A write at the start of bytes, over a prefix of the same size: the
bytes written, then the rest. -/
theorem write_front (a d b : Array MByte) (h : a.size = b.size) :
    write (a ++ d) 0 b = b ++ d := by
  apply Array.ext'
  rw [write_toList _ _ _ (by simp only [Array.size_append]; omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, Array.toList_append]
  rw [List.drop_left' (by simp [h])]

/-- A pointer stored over the pointer that starts a struct's bytes, as
`r.start = p` does on a `struct bstr r`. -/
theorem write_ptr_front (p q : Ptr) (d : Array MByte) :
    write (CVal.encode p ++ d) 0 (CVal.encode q) = CVal.encode q ++ d :=
  write_front _ _ _ (by rw [CStr.size_encode_ptr, CStr.size_encode_ptr])

/-- The 16 bytes of a `struct bstr` read back whole. -/
theorem extract_ptr_u64 (q : Ptr) (x : U64) :
    (CVal.encode q ++ CVal.encode x).extract 0 16 = CVal.encode q ++ CVal.encode x :=
  extract_all _ _ (by simp only [Array.size_append, CStr.size_encode_ptr, CStr.size_encode_uint])

end Equiv

/-! ## The tactic -/

open Lean Elab Tactic Meta in
/-- Fails on an agreement whose two sides have both returned. No step has
anything left to run there, and a step tried on the results only unfolds
them: `extract_all`'s side condition, closed by `assumption` at default
transparency, unfolds the `write` of a pointer's bytes. -/
elab "sym_running" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless t.isAppOfArity ``Equiv.Agree 5 do return
  let isOne (x : Expr) (ns : List Name) : Bool := ns.any x.isAppOf
  let rust := [``Aeneas.Std.Result.ok, ``Aeneas.Std.Result.fail, ``Aeneas.Std.Result.div]
  if isOne (t.getArg! 3) [``Except.ok, ``Except.error] && isOne (t.getArg! 4) rust then
    throwError "sym_running: both sides returned"

/-- A side condition of an allocation: the count `talloc_strndup` takes,
and the size it allocates, against the lengths of the slices
(`allocBound`), or of a C string's bytes and NUL. -/
macro "alloc_omega" : tactic => `(tactic| (
  (try simp only [Equiv.allocBound, Achates.Mem.allocLimit, Aeneas.Std.Slice.length,
    List.length_append, List.length_singleton, Int.toNat_natCast] at *)
  (try simp (disch := omega) only [Equiv.uofNat_toNat_lt])
  all_goals omega))

/-- A fact of one block of the final memory, read through the pushes and
changes that made it. -/
macro "alloc_block" : tactic => `(tactic| (
  simp (disch := omega) only [Array.getElem_modify, Array.getElem_push, Array.size_modify,
    Array.size_push, Equiv.ite_of_not, dite_false, dite_true, Nat.lt_irrefl, lt_self_iff_false,
    Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.length]
  (try simp (disch := omega) only [Equiv.uofNat_toNat_lt])))

/-- One allocation of the C side: `talloc_strndup` of bytes of the
caller's memory, under the parent the theorem takes, into a block pushed
on the current memory. -/
macro "sym_step_talloc" : tactic => `(tactic| first
  | (rw [Equiv.run_ta_xstrndup (Equiv.tallocParent_frame ?hc ?fc) (Equiv.region_frame ?r ?f) ?hn ?hs]
     case hc => assumption
     case fc => frame
     case r => assumption
     case f => frame
     case hn => alloc_omega
     case hs => alloc_omega)
  | (rw [Equiv.run_ta_xmemdup (Equiv.tallocParent_frame ?hc ?fc) (Equiv.region_frame ?r ?f) ?hn ?hs]
     case hc => assumption
     case fc => frame
     case r => assumption
     case f => frame
     case hn => alloc_omega
     case hs => alloc_omega)
  | (rw [Equiv.run_ta_dbg_set_loc (Equiv.tallocParent_obj ?hb ?hl ?hk)]
     case hb => (simp only [Array.size_modify, Array.size_push]; omega)
     case hl => alloc_block
     case hk => alloc_block))

/-- `Grown` in one pass over the final memory, with one lemma for each
push, store and `kill` (`Equiv.FrA`): a push of a talloc allocation under
the parent stays live, every other block the call pushed must be killed. -/
macro "grown_live" : tactic => `(tactic| (
  apply Equiv.grown_of_fra
  · try dsimp only
    repeat' (first
      | ((with_reducible apply Equiv.fra_push_owned)
         on_goal 2 => rfl
         on_goal 2 => rfl)
      | (with_reducible apply Equiv.fra_push)
      | ((with_reducible apply Equiv.fra_kill); on_goal 2 => omega)
      | ((with_reducible apply Equiv.fra_modify)
         on_goal 2 => omega
         on_goal 2 => (intro _; exact ⟨rfl, rfl, rfl⟩))
      | (with_reducible exact Equiv.fra_refl _ _))
  · (try simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel_left, Nat.sub_self,
      Nat.zero_add]) <;> first | rfl | decide))

/-- A C string result in a block of the final memory: its bounds, that it
is live, and its bytes, read through the pushes and changes that made the
memory. -/
macro "alloc_cstr" : tactic => `(tactic| (
  refine Equiv.isCStr_block ?_ ?_ ?_
  · simp only [Array.size_modify, Array.size_push]; omega
  · alloc_block
  · alloc_block))

/-- A `bstr` result whose start is a block of the final memory: its bytes
joined into a pointer and a length first, where the C side stored the
start over a `struct bstr` it built. -/
macro "alloc_bstr" : tactic => `(tactic| (
  (try rw [Equiv.write_ptr_front])
  (try rw [Equiv.extract_ptr_u64])
  with_reducible refine Equiv.isBstr_app ?_ (Equiv.region_block ?_ ?_ ?_)
  · rfl
  · simp only [Array.size_modify, Array.size_push]; omega
  · alloc_block
  · alloc_block))

/-- A leaf where the C side returned what it allocated: the memory grew by
talloc allocations under the parent, and the result holds the port's
bytes. -/
macro "alloc_leaf" : tactic => `(tactic| (
  simp only [Equiv.agree_ok_ok, StateT.run_pure, Equiv.except_bind_ok, Equiv.except_pure]
  refine ⟨?_, ?_⟩
  · grown_live
  · first | alloc_cstr | alloc_bstr))

/-- One step of tier 2's symbolic execution, or of an allocation. -/
macro "alloc_step" : tactic => `(tactic| first
  | sym_step_ub | sym_step_memcmp | sym_step_cstr | sym_step_eq | sym_step_byte | sym_step_off
  | sym_step_prune | sym_step_talloc | sym_step_mem | sym_step_slice | sym_stuck_abort)

/-- Tier 2 for a C side that allocates under a talloc parent the theorem
takes (`Equiv.TallocParent`): its steps, then the allocations
(`sym_step_talloc`) against the port's library functions that allocate
(`strndup_ok`, and `to_vec_u8` once `strndup` is gone), and at the leaves
`Grown` and the allocated result (`alloc_leaf`) before tier 2's closers.
Stepping stops on a leaf whose two sides have returned (`sym_running`).
A copy of the misc port's library functions is the original
(`miscCopy`), which the lemmas name. -/
syntax "equiv_alloc" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| equiv_alloc [$xs,*]) => `(tactic| (
      tier2_intro [$xs,*, Equiv.strndup_ok, Equiv.strndup_body_ok, Equiv.miscCopy]
      all_goals try simp only [Equiv.to_vec_u8]
      repeat obj_region
      repeat' (sym_running; alloc_step)
      all_goals try alloc_leaf
      all_goals try (first | leaf_same | leaf_view | leaf_any)
      all_goals try simp only [Equiv.drop_val]
      all_goals try off_canon
      leaf_close
      all_goals off_arith))
