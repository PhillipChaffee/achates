import Equiv.CookiePort
import Equiv.Dups
import Equiv.Env
import Equiv.Freed
import Equiv.SimFill
import Equiv.SimMade

/-!
# The list of cookies in the C side's memory

`load_cookies_from` returns a list of structs, the file's last cookie
first; the port returns a vector in the file's order. All it allocates is
under `ctx`: the file's bytes, a struct for each cookie, and the four texts
of a cookie under its struct. `cookies_lavf` reads the list and frees it
with `ctx`.

* `ListAt M lo hi p l`: the structs from `p` on are the cookies `l`, all of
  it in blocks from `lo` on and before `hi`;
* `TwoDeep m m' ctx`: a call from `m` to `m'` changed no block it was given,
  and each allocation it left is a talloc child of `ctx`, or a child of
  such a one, with no destructor; the world may have made memory of its own
  (`WorldOwn`), as the file is read by a stream;
* `Loaded`: the world of `load_cookies_from` between two lines; `Making`:
  the same with a struct it has not put into the list yet, the block `c`.
-/

namespace Equiv
open Achates

/-- Memory of the world's, under no allocation. -/
def WorldOwn (blk : Block) : Prop := WorldBlock blk ∧ blk.parent = none

/-- The blocks of `M` from `lo` on and before `hi` that are live are the
world's own (`WorldOwn`), or talloc allocations with no destructor, each with
the parent `par`, or with a parent among them that has the parent `par`. -/
def Below (par : Option Nat) (lo hi : Nat) (M : Mem) : Prop :=
  ∀ (i : Nat) (blk : Block), lo ≤ i → i < hi → M.blocks[i]? = some blk → blk.live = true →
    WorldOwn blk ∨ blk.kind = .talloc ∧ blk.dtor = none ∧ (blk.parent = par ∨ ∃ j b, blk.parent = some j ∧
      lo ≤ j ∧ j < hi ∧ M.blocks[j]? = some b ∧ b.live = true ∧ b.kind = .talloc ∧ b.parent = par)

/-- What a function leaves that allocated a tree of two levels under `ctx`:
no block of its caller's changed, and each allocation it left is under
`ctx`, or under one that is, and has no destructor; or is the world's own. -/
def TwoDeep (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧ (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧
    Below (parentOf ctx) m.blocks.size m'.blocks.size m'

/-- As `Grown`, where the world may have made memory of its own, and no
allocation left has a destructor. -/
def GrownOr (m m' : Mem) (ctx : Ptr) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧ (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧
    ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      WorldOwn blk ∨ blk.kind = .talloc ∧ blk.parent = parentOf ctx ∧ blk.dtor = none

namespace Cookies

abbrev Text := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8

/-- The C string `v` at `p`, in a block from `lo` on and before `hi`. -/
def TextAt (M : Mem) (lo hi : Nat) (p : Ptr) (v : Text) : Prop :=
  ∃ b o, p = .obj b o ∧ lo ≤ b ∧ b < hi ∧ IsCStr M p v.slice

/-- The struct in block `b` is the cookie `c`, and its `next` is `q`. -/
structure CookieAt (M : Mem) (lo hi b : Nat) (c : Cookie) (q : Ptr) : Prop where
  «name» : ∃ p, FieldIs M (.obj b 0) ((0 : Nat) : Int) Ptr p ∧ TextAt M lo hi p c.name
  value : ∃ p, FieldIs M (.obj b 0) ((8 : Nat) : Int) Ptr p ∧ TextAt M lo hi p c.value
  domain : ∃ p, FieldIs M (.obj b 0) ((16 : Nat) : Int) Ptr p ∧ TextAt M lo hi p c.domain
  path : ∃ p, FieldIs M (.obj b 0) ((24 : Nat) : Int) Ptr p ∧ TextAt M lo hi p c.path
  secure : ∃ s, FieldIs M (.obj b 0) ((32 : Nat) : Int) I32 s ∧ i32 s = c.secure
  next : FieldIs M (.obj b 0) ((40 : Nat) : Int) Ptr q

/-- The structs from `p` on are the cookies of the list, in blocks from
`lo` on and before `hi`. -/
def ListAt (M : Mem) (lo hi : Nat) : Ptr → List Cookie → Prop
  | p, [] => p = .null
  | p, c :: l => ∃ b q, p = .obj b 0 ∧ lo ≤ b ∧ b < hi ∧ CookieAt M lo hi b c q ∧ ListAt M lo hi q l

section
variable {M M' : Mem} {lo hi lo' hi' b : Nat}

theorem _root_.Equiv.FieldIs.same {α : Type} [CVal α] {o k : Int} {v : α}
    (h : FieldIs M (.obj b o) k α v) (hb : M'.blocks[b]? = M.blocks[b]?) : FieldIs M' (.obj b o) k α v := by
  obtain ⟨blk, h1, h2⟩ := Tree.fieldIs_blk.mp h
  exact Tree.fieldIs_blk.mpr ⟨blk, hb.trans h1, h2⟩

theorem TextAt.keep {p : Ptr} {v : Text} (h : TextAt M lo hi p v) (hl : lo' ≤ lo) (hh : hi ≤ hi')
    (hs : ∀ i, lo ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) : TextAt M' lo' hi' p v := by
  obtain ⟨b, o, rfl, h1, h2, h3⟩ := h
  exact ⟨b, o, rfl, by omega, by omega, region_frame_at h3 fun _ => hs b h1 h2⟩

theorem CookieAt.keep {c : Cookie} {q : Ptr} (h : CookieAt M lo hi b c q) (hb : lo ≤ b ∧ b < hi)
    (hl : lo' ≤ lo) (hh : hi ≤ hi') (hs : ∀ i, lo ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) :
    CookieAt M' lo' hi' b c q := by
  have hb := hs b hb.1 hb.2
  exact ⟨h.1.imp fun _ h => ⟨h.1.same hb, h.2.keep hl hh hs⟩,
    h.2.imp fun _ h => ⟨h.1.same hb, h.2.keep hl hh hs⟩,
    h.3.imp fun _ h => ⟨h.1.same hb, h.2.keep hl hh hs⟩,
    h.4.imp fun _ h => ⟨h.1.same hb, h.2.keep hl hh hs⟩,
    h.5.imp fun _ h => ⟨h.1.same hb, h.2⟩, h.6.same hb⟩

theorem ListAt.keep {l : List Cookie} (hl : lo' ≤ lo) (hh : hi ≤ hi')
    (hs : ∀ i, lo ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) :
    ∀ {p : Ptr}, ListAt M lo hi p l → ListAt M' lo' hi' p l := by
  induction l with
  | nil => exact fun h => h
  | cons c l ih =>
    rintro p ⟨b, q, rfl, h1, h2, h3, h4⟩
    exact ⟨b, q, rfl, by omega, by omega, h3.keep ⟨h1, h2⟩ hl hh hs, ih h4⟩

theorem _root_.Equiv.Below.keep {par : Option Nat} (h : Below par lo hi M)
    (hs : ∀ i, lo ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?) (hh : hi ≤ hi')
    (hd : ∀ i blk, hi ≤ i → i < hi' → M'.blocks[i]? = some blk → blk.live = false) :
    Below par lo hi' M' := by
  intro i blk h1 h2 hb hl
  by_cases hi2 : i < hi
  · refine (h i blk h1 hi2 ((hs i h1 hi2).symm.trans hb) hl).imp id fun ⟨g1, g2, g3⟩ => ?_
    refine ⟨g1, g2, g3.imp id ?_⟩
    rintro ⟨j, x, e1, e2, e3, e4, e5⟩
    exact ⟨j, x, e1, e2, by omega, (hs j e2 e3).trans e4, e5⟩
  · rw [hd i blk (by omega) h2 hb] at hl
    cases hl

end

/-! ## The world between two lines -/

/-- `M` is `m` after `load_cookies_from`, with `n` locals, read the file
into block `d` and made the list `l` at `p`: all of that is in the blocks
before `hi`. -/
structure Upto (par : Option Nat) (m : Mem) (n d : Nat) (v : List Aeneas.Std.U8) (hi : Nat) (p : Ptr)
    (l : List Cookie) (M : Mem) : Prop where
  size : hi ≤ M.blocks.size
  lo : m.blocks.size + n ≤ d
  under : d < hi
  old : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?
  data : Region M (.obj d 0) (v ++ [⟨0⟩])
  list : ListAt M (m.blocks.size + n) hi p l
  kids : Below par (m.blocks.size + n) hi M

section
variable {par : Option Nat} {m M M' : Mem} {n d hi hi' k c j : Nat} {v : List Aeneas.Std.U8} {p : Ptr}
  {l : List Cookie} {fr : List Slot}

/-- Another memory with the same blocks before `hi`, but the locals, and
whose blocks from `hi` to `hi'` are dead. -/
theorem Upto.keep (h : Upto par m n d v hi p l M) (hh : hi ≤ hi') (hsz : hi' ≤ M'.blocks.size)
    (hs : ∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → i < hi → M'.blocks[i]? = M.blocks[i]?)
    (hd : ∀ i blk, hi ≤ i → i < hi' → M'.blocks[i]? = some blk → blk.live = false) :
    Upto par m n d v hi' p l M' := by
  have h1 := h.lo
  have h2 := h.under
  exact ⟨hsz, h1, by omega, fun i hi => (hs i (.inl hi) (by omega)).trans (h.old i hi),
    region_frame_at h.data fun _ => hs d (.inr h1) h2,
    h.list.keep (Nat.le_refl _) hh fun i h1 h2 => hs i (.inr h1) h2,
    h.kids.keep (fun i h1 h2 => hs i (.inr h1) h2) hh hd⟩

/-- The world of `load_cookies_from` between two lines. -/
def Loaded (par : Option Nat) (m : Mem) (n d : Nat) (v : List Aeneas.Std.U8) (p : Ptr)
    (l : List Cookie) (M : Mem) : Prop := Upto par m n d v M.blocks.size p l M

theorem modify_other {M : Mem} {j i : Nat} {f : Block → Block} (h : i ≠ j) :
    ({ M with blocks := M.blocks.modify j f } : Mem).blocks[i]? = M.blocks[i]? := by
  simp only [Array.getElem?_modify, ite_eq_right (Ne.symm h)]

theorem Loaded.modify (h : Loaded par m n d v p l M) (hj : j < n) (f : Block → Block) :
    Loaded par m n d v p l { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  unfold Loaded at h ⊢
  rw [show ({ M with blocks := M.blocks.modify (m.blocks.size + j) f } : Mem).blocks.size = M.blocks.size
    from Array.size_modify]
  exact h.keep (Nat.le_refl _) (by simp) (fun i hi _ => modify_other (by omega))
    fun i _ h1 h2 => absurd h1 (by omega)

theorem dead_past (hU : Unchanged M M') : ∀ i blk, M.blocks.size ≤ i → i < M'.blocks.size →
    M'.blocks[i]? = some blk → blk.live = false := fun i blk h1 h2 hb => by
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  exact hU.2.2 i h h1

instance : Quiet (Loaded par m n d v p l) m :=
  ⟨fun h => by have := h.lo; have := h.under; omega, fun h => h.old, fun {M M'} h hU =>
    Upto.keep h hU.1 (Nat.le_refl _) (fun i _ hi => Loop.unchanged_get hU (Array.getElem?_eq_getElem hi)
      |>.trans (Array.getElem?_eq_getElem hi).symm) (dead_past hU)⟩

/-- A byte of the file, or the 0 after it. -/
theorem _root_.Equiv.St.file {W : Mem → Prop} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Upto par m n d s.val hi p l M) : IsCStr M (.obj d 0) s := h.data

/-! ## A struct that is not in the list yet -/

/-- The world while the struct in block `c` is filled: it is as `Upto`
before the block; the struct has the texts of `ts` at their offsets, and
its number, once `q` has it; every later allocation is under the struct. -/
structure Making (par : Option Nat) (m : Mem) (n d : Nat) (v : List Aeneas.Std.U8) (p : Ptr)
    (l : List Cookie) (c : Nat) (ts : List (Nat × Text)) (q : Option I32) (M : Mem) : Prop where
  upto : Upto par m n d v c p l M
  own : ∃ blk, M.blocks[c]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.readonly = false ∧
    blk.align = 16 ∧ blk.dtor = none ∧ blk.parent = par ∧ blk.data.size = 48
  kids : ∀ i blk, c < i → M.blocks[i]? = some blk → blk.live = true →
    blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some c
  texts : ∀ o t, (o, t) ∈ ts → ∃ r, FieldIs M (.obj c 0) ((o : Nat) : Int) Ptr r ∧
    TextAt M (c + 1) M.blocks.size r t
  num : ∀ s, q = some s → FieldIs M (.obj c 0) ((32 : Nat) : Int) I32 s

variable {ts : List (Nat × Text)} {q : Option I32}

theorem Making.lt (h : Making par m n d v p l c ts q M) : c < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h.own
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem Making.keep (h : Making par m n d v p l c ts q M) (hsz : M.blocks.size ≤ M'.blocks.size)
    (hs : ∀ i, i < m.blocks.size ∨ m.blocks.size + n ≤ i → i < M.blocks.size →
      M'.blocks[i]? = M.blocks[i]?)
    (hk : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true →
      blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some c) :
    Making par m n d v p l c ts q M' := by
  have hc := h.lt
  have h1 := h.upto.lo
  have h2 := h.upto.under
  have hcs := hs c (.inr (by omega)) hc
  obtain ⟨blk, hb, rest⟩ := h.own
  refine ⟨h.upto.keep (Nat.le_refl _) (by omega) (fun i hi hlt => hs i hi (by omega))
      fun i _ h1 h2 => absurd h1 (by omega), ⟨blk, hcs.trans hb, rest⟩, fun i blk hi hb hl => ?_,
    fun o t ho => (h.texts o t ho).imp fun r hr => ⟨hr.1.same hcs, hr.2.keep (Nat.le_refl _) hsz
      fun i h1 h2 => hs i (.inr (by omega)) h2⟩, fun s hq => (h.num s hq).same hcs⟩
  by_cases hlt : i < M.blocks.size
  · exact h.kids i blk hi ((hs i (.inr (by omega)) hlt).symm.trans hb) hl
  · exact hk i blk (by omega) hb hl

theorem Making.modify (h : Making par m n d v p l c ts q M) (hj : j < n) (f : Block → Block) :
    Making par m n d v p l c ts q { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  refine h.keep (by simp) (fun i hi _ => modify_other (by omega)) fun i blk hi hb _ => ?_
  have := (Array.getElem?_eq_some_iff.mp hb).1
  simp only [Array.size_modify] at this
  omega

instance : Quiet (Making par m n d v p l c ts q) m :=
  ⟨fun h => by have := h.upto.lo; have := h.upto.under; have := h.lt; omega, fun h => h.upto.old,
    fun {M M'} h hU => h.keep hU.1 (fun i _ hi => Loop.unchanged_get hU (Array.getElem?_eq_getElem hi)
      |>.trans (Array.getElem?_eq_getElem hi).symm) fun i blk hi hb hl => by
        rw [dead_past hU i blk hi (Array.getElem?_eq_some_iff.mp hb).1 hb] at hl
        cases hl⟩

/-- `talloc_zero (ctx, struct cookie_list_type)`. -/
theorem _root_.Equiv.St.new_cookie (hS : St (Loaded par m n d v p l) m.blocks.size fr M)
    (hn : fr.length = n) {ctx : Ptr} (hc : TallocParent m ctx) (hp : parentOf ctx = par) :
    ∃ c M', (Talloc.ta_zalloc_size ctx 48).run M = .ok (.obj c 0, M') ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj c 0) loc).run M' = .ok (.obj c 0, M')) ∧
      St (Making par m n d v p l c [] none) m.blocks.size fr M' := by
  have hW : Upto par m n d v M.blocks.size p l M := hS.world
  have h1 := hW.lo
  have h2 := hW.under
  have hget : ∀ (x : Block) i, i ≠ M.blocks.size → (M.blocks.push x)[i]? = M.blocks[i]? :=
    fun x i hi => by rw [Array.getElem?_push, if_neg hi]
  have hself : ∀ x : Block, (M.blocks.push x)[M.blocks.size]? = some x := fun x => by simp
  refine ⟨M.blocks.size, _, run_ta_zalloc_size (hS.tallocParent hc) 48 (by decide), fun loc =>
    run_ta_dbg_set_loc (.inr ⟨_, _, rfl, hself _, rfl, rfl⟩) loc, ⟨⟨hW.keep (Nat.le_refl _)
      (by simp only [Array.size_push]; omega) (fun i _ hi => hget _ i (by omega))
      fun i _ h1 h2 => absurd h1 (by omega),
      ⟨_, hself _, rfl, rfl, rfl, rfl, rfl, hp, by simp only [Array.size_replicate]; decide⟩,
      fun i blk hi hb _ => ?_, fun o t h => by simp at h, fun s h => by cases h⟩, fun j s hj => ?_,
      fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩⟩
  · have := (Array.getElem?_eq_some_iff.mp hb).1
    simp only [Array.size_push] at this
    omega
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ _ (by have := (Array.getElem?_eq_some_iff.mp hb).1; omega)).trans hb, hs⟩

/-- The struct, as the parent of its texts. -/
theorem _root_.Equiv.St.cookie_parent (hS : St (Making par m n d v p l c ts q) k fr M) :
    TallocParent M (.obj c 0) := by
  obtain ⟨blk, hb, hl, hk, -⟩ := hS.world.own
  exact .inr ⟨c, blk, rfl, hb, hl, hk⟩

/-- A text copied under the struct (`Equal.dups` of `col_dup`'s theorem). -/
theorem _root_.Equiv.St.cookie_text (hS : St (Making par m n d v p l c ts q) m.blocks.size fr M)
    (hn : fr.length = n) {r : Ptr} {t : Text} (hG : Grown M M' (.obj c 0)) (hr : IsCStr M' r t.slice)
    (hd : r = .null ∨ (r = .obj M.blocks.size 0 ∧
      ∃ blk, M'.blocks = M.blocks.push blk ∧ blk.dtor = none)) :
    St (Making par m n d v p l c ts q) m.blocks.size fr M' ∧ TextAt M' (c + 1) M'.blocks.size r t := by
  obtain ⟨rfl, blk, hb, hd⟩ := hd.resolve_left fun h => by
    obtain ⟨_, _, _, h1, -⟩ := hr
    rw [h] at h1
    cases h1
  have hc := hS.world.lt
  have hsz : M'.blocks.size = M.blocks.size + 1 := by rw [hb, Array.size_push]
  have hget : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hb, Array.getElem?_push, if_neg (by omega)]
  refine ⟨⟨hS.world.keep hG.1 (fun i _ hi => hget i hi) fun i x hi hx hl => ?_, fun j s hj => ?_,
    fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩, _, _, rfl, by omega, by omega, hr⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    obtain ⟨h1, h2⟩ := hG.2.2 i hlt hi hl
    refine ⟨h1, ?_, h2⟩
    obtain rfl : i = M.blocks.size := by omega
    have : M'.blocks[M.blocks.size]? = some blk := by rw [hb, Array.getElem?_push, if_pos rfl]
    rw [hx] at this
    rw [Option.some.inj this]
    exact hd
  · obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
    exact ⟨blk, (hget _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hs⟩

/-- A member of the struct, by its offset. -/
theorem _root_.Equiv.St.cookie_add (hS : St (Making par m n d v p l c ts q) k fr M) {o : Nat} (ho : o ≤ 48) :
    (Ptr.add (.obj c 0) 1 ((o : Nat) : Int)).run M = .ok (.obj c ((o : Nat) : Int), M) := by
  obtain ⟨blk, hb, hl, -, -, -, -, -, hsz⟩ := hS.world.own
  rw [run_add hb hl (by omega) (by rw [hsz]; omega)]
  simp

theorem Making.access (h : Making par m n d v p l c ts q M) {o sz al : Nat} (ho : o + sz ≤ 48)
    (ha : al ≤ 1 ∨ (o % al = 0 ∧ 16 % al = 0)) : AccessOk M c ((o : Nat) : Int) sz al true := by
  obtain ⟨blk, hb, hl, -, hro, hal, -, -, hsz⟩ := h.own
  unfold AccessOk
  rw [hb]
  exact ⟨hl, by omega, by rw [hsz]; omega, fun _ => hro, by rw [hal]; exact ha⟩

/-- A store into the struct that spares what is there: the world after. -/
theorem Making.wr (h : Making par m n d v p l c ts q M) {o : Nat} {bs : Array MByte}
    (ht : ∀ o' t, (o', t) ∈ ts → o' + 8 ≤ o ∨ o + bs.size ≤ o')
    (hq : q = none ∨ 36 ≤ o ∨ o + bs.size ≤ 32) :
    Making par m n d v p l c ts q (wr M c ((o : Nat) : Int) bs) := by
  have hget : ∀ i, i ≠ c → (Equiv.wr M c ((o : Nat) : Int) bs).blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [wr_getElem?, if_neg (by omega)]
  have hsz : (Equiv.wr M c ((o : Nat) : Int) bs).blocks.size = M.blocks.size := by
    unfold Equiv.wr
    split
    · exact Array.size_modify
    · rfl
  obtain ⟨blk, hb, h1, h2, h3, h4, h5, h6, h7⟩ := h.own
  refine ⟨h.upto.keep (Nat.le_refl _) (by rw [hsz]; exact h.upto.size) (fun i _ hi => hget i (by omega))
      fun i _ h1 h2 => absurd h1 (by omega), ?_, fun i blk hi hb hl => h.kids i blk hi
      ((hget i (by omega)).symm.trans hb) hl, fun o' t ho => ?_, fun s hs => ?_⟩
  · refine ⟨{ blk with data := write blk.data ((o : Nat) : Int).toNat bs }, ?_, h1, h2, h3, h4, h5, h6, ?_⟩
    · rw [wr_getElem?, if_pos ⟨by omega, rfl⟩, hb]
      rfl
    · simp only [size_write]
      exact h7
  · obtain ⟨r, hr, hx⟩ := h.texts o' t ho
    refine ⟨r, Tree.fieldIs_wr_apart hr (.inr ?_), ?_⟩
    · have := ht o' t ho
      rw [show CVal.size Ptr = 8 from rfl]
      omega
    · rw [hsz]
      exact hx.keep (Nat.le_refl _) (Nat.le_refl _) fun i hi _ => hget i (by omega)
  · refine Tree.fieldIs_wr_apart (h.num s hs) (.inr ?_)
    rw [show CVal.size I32 = 4 from rfl]
    rcases hq with hq | hq
    · rw [hs] at hq
      cases hq
    · omega

/-- The state after a store into the struct. -/
theorem _root_.Equiv.St.cookie_wr (hS : St (Making par m n d v p l c ts q) m.blocks.size fr M)
    (hn : fr.length = n) {o : Int} {bs : Array MByte} {ts' : List (Nat × Text)} {q' : Option I32}
    (hW : Making par m n d v p l c ts' q' (wr M c o bs)) :
    St (Making par m n d v p l c ts' q') m.blocks.size fr (wr M c o bs) := by
  refine ⟨hW, fun j s hj => ?_, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩
  obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
  have hj := (List.getElem?_eq_some_iff.mp hj).1
  have := hS.world.upto.lo
  have := hS.world.upto.under
  exact ⟨blk, by rw [wr_getElem?, if_neg (by omega)]; exact hb, hs⟩

/-- A text's pointer stored in the struct. -/
theorem _root_.Equiv.St.cookie_put (hS : St (Making par m n d v p l c ts q) m.blocks.size fr M)
    (hn : fr.length = n) {r : Ptr} {t : Text} (hr : TextAt M (c + 1) M.blocks.size r t) {o : Nat}
    (ho : o + 8 ≤ 48) (ha : o % 8 = 0) (ht : ∀ o' t, (o', t) ∈ ts → o' + 8 ≤ o ∨ o + 8 ≤ o')
    (hq : q = none) :
    ∃ M', (Mem.store (.obj c ((o : Nat) : Int)) r).run M = .ok ((), M') ∧
      St (Making par m n d v p l c ((o, t) :: ts) q) m.blocks.size fr M' := by
  have hacc := hS.world.access (sz := 8) (al := 8) ho (.inr ⟨ha, by decide⟩)
  have hrun : (Mem.store (.obj c ((o : Nat) : Int)) r).run M =
      .ok ((), wr M c ((o : Nat) : Int) (CVal.encode r)) := by
    rw [CStr.s_store_ptr, s_storeBytes (by rw [CStr.size_encode_ptr]; exact hacc)]
    unfold wr
    rw [if_pos (by omega)]
  refine ⟨_, hrun, hS.cookie_wr hn ?_⟩
  have hW := hS.world.wr (o := o) (bs := CVal.encode r) (by rw [CStr.size_encode_ptr]; exact ht) (.inl hq)
  refine ⟨hW.upto, hW.own, hW.kids, fun o' t' h => ?_, hW.num⟩
  rcases List.mem_cons.mp h with e | h
  · cases e
    obtain ⟨b, ob, rfl, h1, h2, h3⟩ := hr
    have hsz : (wr M c ((o : Nat) : Int) (CVal.encode (Ptr.obj b ob))).blocks.size = M.blocks.size := by
      unfold wr
      split
      · exact Array.size_modify
      · rfl
    refine ⟨_, Tree.fieldIs_wr_encode (hS.world.access (o := 0) (sz := 48) (al := 8) (by omega)
      (.inr ⟨rfl, by decide⟩)) rfl (Int.zero_add _).symm (by omega) (by simp only [CVal.size]; omega)
      (.inr ⟨by decide, by simp [CVal.align], by simp only [CVal.align]; omega⟩)
      (by simp [CVal.encode, CVal.size]) (Loop.decode_encode_obj _ _), b, ob, rfl, h1, by omega,
      region_frame_at h3 fun _ => by rw [wr_getElem?, if_neg (by omega)]⟩
  · exact hW.texts o' t' h

/-- The flag stored in the struct. -/
theorem _root_.Equiv.St.cookie_flag (hS : St (Making par m n d v p l c ts q) m.blocks.size fr M)
    (hn : fr.length = n) (s : I32) (ht : ∀ o' t, (o', t) ∈ ts → o' + 8 ≤ 32) (hq : q = none) :
    ∃ M', (Mem.store (.obj c ((32 : Nat) : Int)) s).run M = .ok ((), M') ∧
      St (Making par m n d v p l c ts (some s)) m.blocks.size fr M' := by
  have hacc := hS.world.access (o := 32) (sz := 4) (al := 4) (by omega) (.inr ⟨rfl, by decide⟩)
  have hrun : (Mem.store (.obj c ((32 : Nat) : Int)) s).run M =
      .ok ((), wr M c ((32 : Nat) : Int) (CVal.encode s)) := by
    rw [CStr.s_store_sint, s_storeBytes (by rw [CStr.size_encode_sint]; exact hacc)]
    unfold wr
    rw [if_pos (by omega)]
  refine ⟨_, hrun, hS.cookie_wr hn ?_⟩
  have hW := hS.world.wr (o := 32) (bs := CVal.encode s) (fun o' t h => .inl (ht o' t h)) (.inl hq)
  refine ⟨hW.upto, hW.own, hW.kids, hW.texts, fun s' h => ?_⟩
  cases h
  exact Tree.fieldIs_wr_encode (hS.world.access (o := 0) (sz := 48) (al := 4) (by omega)
      (.inr ⟨rfl, by decide⟩)) rfl (Int.zero_add _).symm (by omega) (by simp only [CVal.size]; omega)
    (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
    (by rw [CStr.size_encode_sint]; rfl) (decode_encode_i32 s)

/-- The list's pointer stored in the struct, which is the list's first now. -/
theorem _root_.Equiv.St.cookie_link {x : Cookie} {s : I32}
    (hS : St (Making par m n d v p l c ts (some s)) m.blocks.size fr M) (hn : fr.length = n)
    (h0 : (0, x.name) ∈ ts) (h1 : (8, x.value) ∈ ts) (h2 : (16, x.domain) ∈ ts) (h3 : (24, x.path) ∈ ts)
    (h4 : i32 s = x.secure) (ht : ∀ o' t, (o', t) ∈ ts → o' + 8 ≤ 40) :
    ∃ M', (Mem.store (.obj c ((40 : Nat) : Int)) p).run M = .ok ((), M') ∧
      St (Loaded par m n d v (.obj c 0) (x :: l)) m.blocks.size fr M' := by
  have hacc := hS.world.access (o := 40) (sz := 8) (al := 8) (by omega) (.inr ⟨rfl, by decide⟩)
  have hrun : (Mem.store (.obj c ((40 : Nat) : Int)) p).run M =
      .ok ((), wr M c ((40 : Nat) : Int) (CVal.encode p)) := by
    rw [CStr.s_store_ptr, s_storeBytes (by rw [CStr.size_encode_ptr]; exact hacc)]
    unfold wr
    rw [if_pos (by omega)]
  refine ⟨_, hrun, ?_⟩
  have hW := hS.world.wr (o := 40) (bs := CVal.encode p) (fun o' t h => .inl (ht o' t h)) (.inr (.inl (by omega)))
  have hS' := hS.cookie_wr hn hW
  have hdec : CVal.decode (α := Ptr) (CVal.encode p) = .ok p := by
    cases l with
    | nil =>
      obtain rfl : p = .null := hS.world.upto.list
      exact decode_encode_null
    | cons _ _ =>
      obtain ⟨b, _, rfl, -⟩ := hS.world.upto.list
      exact Loop.decode_encode_obj _ _
  have hnext : FieldIs (wr M c ((40 : Nat) : Int) (CVal.encode p)) (.obj c 0) ((40 : Nat) : Int) Ptr p :=
    Tree.fieldIs_wr_encode (hS.world.access (o := 0) (sz := 48) (al := 8) (by omega)
      (.inr ⟨rfl, by decide⟩)) rfl (Int.zero_add _).symm (by omega) (by simp only [CVal.size]; omega)
      (.inr ⟨by decide, by simp [CVal.align], by simp [CVal.align]⟩)
      (by rw [CStr.size_encode_ptr]; rfl) hdec
  clear hrun
  generalize wr M c ((40 : Nat) : Int) (CVal.encode p) = M' at hW hS' hnext ⊢
  have hlt := hW.lt
  have hlo := hW.upto.lo
  have hhi := hW.upto.under
  refine ⟨⟨Nat.le_refl _, hlo, by omega, hW.upto.old, hW.upto.data, ?_, fun i blk hi1 hi2 hb hl => ?_⟩,
    hS'.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩
  · have hg : ∀ {o : Nat} {t : Text}, (o, t) ∈ ts → ∃ r, FieldIs M' (.obj c 0) ((o : Nat) : Int) Ptr r ∧
        TextAt M' (m.blocks.size + n) M'.blocks.size r t := fun h =>
      (hW.texts _ _ h).imp fun _ h => ⟨h.1, h.2.keep (by omega) (Nat.le_refl _) fun _ _ _ => rfl⟩
    exact ⟨c, p, rfl, by omega, hlt, ⟨hg h0, hg h1, hg h2, hg h3, ⟨s, hW.num s rfl, h4⟩, hnext⟩,
      hW.upto.list.keep (Nat.le_refl _) (by omega) fun _ _ _ => rfl⟩
  · obtain ⟨cb, hcb, g1, g2, -, -, g5, g6, -⟩ := hW.own
    rcases Nat.lt_trichotomy i c with h | rfl | h
    · refine (hW.upto.kids i blk hi1 h hb hl).imp id fun ⟨e1, e2, e3⟩ => ?_
      refine ⟨e1, e2, e3.imp id ?_⟩
      rintro ⟨j, b, a1, a2, a3, a4⟩
      exact ⟨j, b, a1, a2, by omega, a4⟩
    · cases hcb.symm.trans hb
      exact .inr ⟨g2, g5, .inl g6⟩
    · obtain ⟨e1, e2, e3⟩ := hW.kids i blk h hb hl
      exact .inr ⟨e1, e2, .inr ⟨c, cb, e3, by omega, hlt, hcb, g1, g2, g6⟩⟩

/-! ## The end -/

theorem _root_.Equiv.St.left_loaded {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (Loaded par m n d v p l) m.blocks.size fr M) {ctx : Ptr}
    (hc : parentOf ctx = par) (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y)
    (h : ∀ M', TwoDeep m M' ctx → ListAt M' m.blocks.size M'.blocks.size p l → R a M' y) :
    Left ps R a M r := by
  subst hps hc
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW : Upto (parentOf ctx) m n d v M.blocks.size p l M := hS.world
  have h1 := hW.lo
  have h2 := hW.under
  have hs : ∀ i, m.blocks.size + n ≤ i → M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [hget, if_neg (by omega)]
  refine ⟨y, hr, M', hrun, h M' ⟨by omega, fun i hi => ?_, fun i blk hi hlt hb hl => ?_⟩ ?_⟩
  · rw [hget, if_neg (by omega), hW.old i hi]
  · by_cases e : i < m.blocks.size + n
    · rw [hget, if_pos (by omega)] at hb
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hb; cases hb
      | some x => rw [hM] at hb; cases hb; cases hl
    · refine (hW.kids i blk (by omega) (by omega) ((hs i (by omega)).symm.trans hb) hl).imp id fun ⟨g1, g2, g3⟩ => ?_
      refine ⟨g1, g2, g3.imp id ?_⟩
      rintro ⟨j, b, a1, a2, a3, a4, a5⟩
      exact ⟨j, b, a1, by omega, by omega, (hs j a2).trans a4, a5⟩
  · rw [hsz]
    exact hW.list.keep (by omega) (Nat.le_refl _) fun i hi _ => hs i hi

end

end Cookies

end Equiv
