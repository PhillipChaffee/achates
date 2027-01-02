import CommonEquiv.StrArray
import Equiv.Freed
import CommonRec

/-!
# mpv's playlists against the port's table

`common/playlist.c` keeps playlists and their entries as talloc blocks that
point to each other. The port (`playlist.rs`) keeps them in two vectors and
names each by its place: a freed one leaves `None`, and no place is used
again.

* `Names`: which block each number stands for, and what each block is to
  the table (`Role`). A block with no role belongs to nobody in the table.
* `Table N P H M w`: the blocks of `M` hold the table `w`. Every live entry
  and list of `w` is a live talloc block whose members hold the port's
  values, and every `None` is a dead block. A pointer to an entry or a list
  holds the block of its number, and that one may be dead: C may keep such a
  pointer, and a read through it is undefined. `P` is the list that the
  talloc parent of each entry is. `H` marks the places of an array that hold
  nothing in C yet.
* `Play N M w`: the same with every place of the arrays in use, and the
  talloc parent of each entry the list it is in, or none.
* `After X N m N' M`: what a call may do to the rest of the memory: a block
  whose role is not in `X`, and a block with no role, is as it was, and every
  live block made since has a role.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.Playlist

open rmpv_common.playlist (Playlists)
abbrev Entry := rmpv_common.playlist.PlaylistEntry
abbrev Lst := rmpv_common.playlist.Playlist
abbrev EntryPtr := rmpv_common.playlist.EntryPtr
abbrev ListPtr := rmpv_common.playlist.PlaylistPtr
abbrev Param := rmpv_common.playlist.PlaylistParam

/-- What a block is to the table: an entry, a list, a list's array of
entries, its directory, an entry's array of parameters, a string of an
entry, or a path that entries share. -/
inductive Role where
  | ent (k : Nat)
  | lst (j : Nat)
  | arr (j : Nat)
  | dir (j : Nat)
  | par (k : Nat)
  | part (k : Nat)
  | path
  deriving DecidableEq

/-- The number in the role is one of the table's, which has `ne` entries
and `nl` lists. -/
def Role.In (ne nl : Nat) : Role → Prop
  | .ent k | .par k | .part k => k < ne
  | .lst j | .arr j | .dir j => j < nl
  | .path => True

/-- The block of each number, and the role of each block. -/
structure Names where
  ent : Nat → Nat
  lst : Nat → Nat
  role : Nat → Option Role

/-- The pointer C has for the port's. -/
def Names.entP (N : Names) : Option EntryPtr → Ptr
  | none => .null
  | some e => .obj (N.ent e.id.val) 0

def Names.lstP (N : Names) : Option ListPtr → Ptr
  | none => .null
  | some l => .obj (N.lst l.id.val) 0

/-- What may hang under a block of each role: the array and the strings of
an entry under it or under one of its strings, and nothing under the others
but a list. -/
def Kid : Role → Option Role → Prop
  | .lst _, _ => True
  | .ent k, r => r = some (.par k) ∨ r = some (.part k)
  | .part k, r => r = some (.part k)
  | _, _ => False

/-- The talloc parent of a block of each role. Nothing is said of the
parent of a list, of an entry (`Table` does) or of a shared path. -/
def Up (N : Names) : Role → Option Nat → Prop
  | .arr j, p | .dir j, p => p = some (N.lst j)
  | .par k, p => p = some (N.ent k)
  | .part k, p => ∃ q, p = some q ∧ (q = N.ent k ∨ N.role q = some (.part k))
  | _, _ => True

/-- A talloc allocation as mpv makes it, live or not. -/
def Good (blk : Block) : Prop :=
  blk.kind = .talloc ∧ blk.readonly = false ∧ blk.align = 16 ∧ blk.dtor = none

/-- The blocks with a role: talloc allocations with no destructor, under
the blocks they belong to, with nothing else under them. -/
structure Heap (N : Names) (M : Mem) : Prop where
  good : ∀ i r, N.role i = some r → ∃ blk, M.blocks[i]? = some blk ∧ (blk.live = true → Good blk)
  kids : ∀ (i : Nat) (blk : Block) (p : Nat) (r : Role), M.blocks[i]? = some blk → blk.live = true →
    blk.parent = some p → N.role p = some r → Kid r (N.role i)
  up : ∀ (i : Nat) (blk : Block) (r : Role), N.role i = some r → M.blocks[i]? = some blk →
    blk.live = true → Up N r blk.parent
  parents : ParentsIn M

/-- The block `c` is live. -/
def Alive (M : Mem) (c : Nat) : Prop := ∃ blk, M.blocks[c]? = some blk ∧ blk.live = true

/-- C's value of a number of the port. -/
def ci32 (x : Aeneas.Std.I32) : I32 := ⟨x.bv⟩
def cu64 (x : Aeneas.Std.U64) : U64 := ⟨x.bv⟩

/-- The string the pointer at byte `o` of block `b` holds: NULL for `None`,
else the start of a block of the role `r`. A shared path may be freed while
an entry still points to it. Then nothing is said of its bytes. -/
def StrF (N : Names) (M : Mem) (b o : Nat) (r : Role) : Option Str → Prop
  | none => FieldIs M (.obj b 0) o Ptr .null
  | some s => ∃ c, FieldIs M (.obj b 0) o Ptr (.obj c 0) ∧ N.role c = some r ∧
      (r ≠ .path → Alive M c) ∧ (Alive M c → IsCStr M (.obj c 0) s.slice)

/-- The `struct bstr` at byte `o` of block `b`: the bytes `s`, in a block
of the role `r`. -/
def BstrF (N : Names) (M : Mem) (b o : Nat) (r : Role) (s : Str) : Prop :=
  ∃ c, FieldIs M (.obj b 0) o Ptr (.obj c 0) ∧
    FieldIs M (.obj b 0) ((o + 8 : Nat) : Int) U64 (UInt.ofNat 64 s.val.length) ∧
    N.role c = some r ∧ Region M (.obj c 0) s.val

/-- The array of the parameters `ps` of entry `k`, in block `a`. -/
def ParAt (N : Names) (M : Mem) (k a : Nat) (ps : List Param) : Prop :=
  N.role a = some (.par k) ∧ Alive M a ∧ 32 * ps.length ≤ (blockOf M a).data.size ∧
    ∀ (i : Nat) (x : Param), ps[i]? = some x →
      BstrF N M a (32 * i) (.part k) x.name ∧ BstrF N M a (32 * i + 16) (.part k) x.value

/-- The four flags of an entry, as the bits of a byte. -/
def flags (e : Entry) : Nat :=
  (if e.playlist_prev_attempt then 1 else 0) + (if e.init_failed then 2 else 0) +
    (if e.removed then 4 else 0) + (if e.reloading then 8 else 0)

/-- The `struct playlist_entry` in the block of the number `k`. -/
structure EntAt (N : Names) (M : Mem) (k : Nat) (e : Entry) : Prop where
  alive : Alive M (N.ent k)
  room : 80 ≤ (blockOf M (N.ent k)).data.size
  pl : FieldIs M (.obj (N.ent k) 0) (0 : Nat) Ptr (N.lstP e.pl)
  pl_index : FieldIs M (.obj (N.ent k) 0) (8 : Nat) I32 (ci32 e.pl_index)
  id : FieldIs M (.obj (N.ent k) 0) (16 : Nat) U64 (cu64 e.id)
  filename : StrF N M (N.ent k) 24 (.part k) e.filename
  path : StrF N M (N.ent k) 32 .path e.playlist_path
  params : (FieldIs M (.obj (N.ent k) 0) (40 : Nat) Ptr .null ∧ e.params.val = []) ∨
    ∃ a, FieldIs M (.obj (N.ent k) 0) (40 : Nat) Ptr (.obj a 0) ∧ ParAt N M k a e.params.val
  num : ∃ n : I32, FieldIs M (.obj (N.ent k) 0) (48 : Nat) I32 n ∧ n.toInt = e.params.val.length
  title : StrF N M (N.ent k) 56 (.part k) e.title
  original : FieldIs M (.obj (N.ent k) 0) (64 : Nat) I32 (ci32 e.original_index)
  bits : ∃ B : Achates.U8, FieldIs M (.obj (N.ent k) 0) (68 : Nat) Achates.U8 B ∧ B.toNat % 16 = flags e
  reserved : FieldIs M (.obj (N.ent k) 0) (72 : Nat) I32 (ci32 e.reserved)
  stream : FieldIs M (.obj (N.ent k) 0) (76 : Nat) I32 (ci32 e.stream_flags)

/-- The array of the entries `es` of list `j`, in block `a`. -/
def ArrAt (N : Names) (H : Nat → Prop) (M : Mem) (j a : Nat) (es : List EntryPtr) : Prop :=
  N.role a = some (.arr j) ∧ Alive M a ∧ 8 * es.length ≤ (blockOf M a).data.size ∧
    ∀ (i : Nat) (e : EntryPtr), es[i]? = some e → ¬ H i →
      FieldIs M (.obj a 0) ((8 * i : Nat) : Int) Ptr (.obj (N.ent e.id.val) 0)

/-- The `struct playlist` in the block of the number `j`. -/
structure LstAt (N : Names) (H : Nat → Prop) (M : Mem) (j : Nat) (l : Lst) : Prop where
  alive : Alive M (N.lst j)
  room : 48 ≤ (blockOf M (N.lst j)).data.size
  entries : (FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr .null ∧ l.entries.val = []) ∨
    ∃ a, FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr (.obj a 0) ∧ ArrAt N H M j a l.entries.val
  num : ∃ n : I32, FieldIs M (.obj (N.lst j) 0) (8 : Nat) I32 n ∧ n.toInt = l.entries.val.length
  current : FieldIs M (.obj (N.lst j) 0) (16 : Nat) Ptr (N.entP l.current)
  replaced : FieldIs M (.obj (N.lst j) 0) (24 : Nat) Bool l.current_was_replaced
  completed : FieldIs M (.obj (N.lst j) 0) (25 : Nat) Bool l.playlist_completed
  started : FieldIs M (.obj (N.lst j) 0) (26 : Nat) Bool l.playlist_started
  dir : StrF N M (N.lst j) 32 (.dir j) l.playlist_dir
  ids : FieldIs M (.obj (N.lst j) 0) (40 : Nat) U64 (cu64 l.id_alloc)

/-- The place `k` of the table's entries: a live entry, whose talloc parent
is the list `P k`, or a dead block. -/
def EntO (N : Names) (P : Nat → Option Nat) (M : Mem) (nl k : Nat) (oe : Option Entry) : Prop :=
  N.role (N.ent k) = some (.ent k) ∧
  match oe with
  | none => ¬ Alive M (N.ent k)
  | some e => EntAt N M k e ∧ (∀ blk, M.blocks[N.ent k]? = some blk → blk.parent = (P k).map N.lst) ∧
      (∀ p, e.pl = some p → p.id.val < nl)

/-- The place `j` of the table's lists. -/
def LstO (N : Names) (H : Nat → Nat → Prop) (M : Mem) (ne j : Nat) (ol : Option Lst) : Prop :=
  N.role (N.lst j) = some (.lst j) ∧
  match ol with
  | none => ¬ Alive M (N.lst j)
  | some l => LstAt N (H j) M j l ∧ (∀ c, l.current = some c → c.id.val < ne) ∧
      (∀ c ∈ l.entries.val, c.id.val < ne)

/-- The memory `M` holds the table `w`. -/
structure Table (N : Names) (P : Nat → Option Nat) (H : Nat → Nat → Prop) (M : Mem) (w : Playlists) : Prop where
  heap : Heap N M
  within : ∀ i r, N.role i = some r → r.In w.entries.val.length w.lists.val.length
  ent : ∀ k oe, w.entries.val[k]? = some oe → EntO N P M w.lists.val.length k oe
  lst : ∀ j ol, w.lists.val[j]? = some ol → LstO N H M w.entries.val.length j ol

/-- The list that entry `k` of the table says it is in. -/
def owner (w : Playlists) (k : Nat) : Option Nat :=
  ((w.entries.val[k]?).join.bind (·.pl)).map (·.id.val)

def noHole : Nat → Nat → Prop := fun _ _ => False

/-- The memory holds the table, each entry under the list it is in. -/
def Play (N : Names) (M : Mem) (w : Playlists) : Prop := Table N (owner w) noHole M w

/-- `M` is `m` after steps that left alone each block whose role is not in
`X`, and each with none. `E` lists the live blocks made since that have no
role: the locals of a function that still runs. -/
structure Mid (E : List Nat) (X : Role → Prop) (N : Names) (m : Mem) (N' : Names) (M : Mem) : Prop where
  size : m.blocks.size ≤ M.blocks.size
  same : ∀ i, i < m.blocks.size → (∀ r, N.role i = some r → ¬ X r) → M.blocks[i]? = m.blocks[i]?
  role : ∀ i, i < m.blocks.size → N'.role i = N.role i
  new : ∀ i, m.blocks.size ≤ i → Alive M i → N'.role i ≠ none ∨ i ∈ E
  ent : ∀ k, N.role (N.ent k) = some (.ent k) → N'.ent k = N.ent k
  lst : ∀ j, N.role (N.lst j) = some (.lst j) → N'.lst j = N.lst j

/-- `Mid` for a whole call, whose locals have ended. -/
abbrev After (X : Role → Prop) (N : Names) (m : Mem) (N' : Names) (M : Mem) : Prop := Mid [] X N m N' M

/-! ## Blocks that are the same but for their parent -/

/-- The block `i` of `M'` is that of `M` but for its talloc parent. -/
def SameB (M M' : Mem) (i : Nat) : Prop :=
  ∀ blk, M.blocks[i]? = some blk → ∃ p, M'.blocks[i]? = some { blk with parent := p }

section
variable {M M' : Mem} {b c i : Nat} {N N' : Names}

theorem SameB.of_eq (h : M'.blocks[i]? = M.blocks[i]?) : SameB M M' i := fun blk hb => ⟨blk.parent, h.trans hb⟩

theorem SameB.refl : SameB M M i := .of_eq rfl

theorem SameB.field {α : Type} [CVal α] {k : Int} {x : α} (h : SameB M M' b) (hf : FieldIs M (.obj b 0) k α x) :
    FieldIs M' (.obj b 0) k α x := by
  rw [Tree.fieldIs_blk] at hf ⊢
  obtain ⟨blk, hb, rest⟩ := hf
  obtain ⟨p, hp⟩ := h blk hb
  exact ⟨_, hp, rest⟩

theorem SameB.region {o : Int} {bs : List Aeneas.Std.U8} (h : SameB M M' b) (hr : Region M (.obj b o) bs) :
    Region M' (.obj b o) bs := by
  obtain ⟨b', o', blk, he, hb, rest⟩ := hr
  cases he
  obtain ⟨p, hp⟩ := h blk hb
  exact ⟨b, o, _, rfl, hp, rest⟩

theorem SameB.alive (h : SameB M M' b) (ha : Alive M b) : Alive M' b := by
  obtain ⟨blk, hb, hl⟩ := ha
  obtain ⟨p, hp⟩ := h blk hb
  exact ⟨_, hp, hl⟩

theorem SameB.alive_iff (h : SameB M M' b) (hlt : b < M.blocks.size) : Alive M' b ↔ Alive M b := by
  obtain ⟨p, hp⟩ := h _ (Array.getElem?_eq_getElem hlt)
  refine ⟨fun ⟨blk, hb, hl⟩ => ?_, h.alive⟩
  rw [hp] at hb
  cases hb
  exact ⟨_, Array.getElem?_eq_getElem hlt, hl⟩

theorem SameB.size (h : SameB M M' b) (ha : Alive M b) : (blockOf M' b).data.size = (blockOf M b).data.size := by
  obtain ⟨blk, hb, hl⟩ := ha
  obtain ⟨p, hp⟩ := h blk hb
  rw [blockOf_eq hb, blockOf_eq hp]

theorem Alive.lt (h : Alive M b) : b < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem Heap.lt (h : Heap N M) {r : Role} (hr : N.role i = some r) : i < M.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h.good i r hr
  exact (Array.getElem?_eq_some_iff.mp hb).1

theorem Heap.own (h : Heap N M) {r : Role} (hr : N.role i = some r) (ha : Alive M i) : Own M i := by
  obtain ⟨blk, hb, hg⟩ := h.good i r hr
  obtain ⟨blk', hb', hl⟩ := ha
  rw [hb] at hb'
  cases hb'
  obtain ⟨h1, h2, h3, h4⟩ := hg hl
  exact ⟨blk, hb, hl, h1, h2, h3, h4⟩

/-! ## The relation through steps that leave its blocks alone -/

/-- `N'` has the names of `N` for the roles that `R` takes. -/
structure Keeps (R : Role → Prop) (N N' : Names) (M M' : Mem) : Prop where
  role : ∀ i r, N.role i = some r → R r → N'.role i = some r
  same : ∀ i r, N.role i = some r → R r → SameB M M' i

theorem StrF.keep {R : Role → Prop} {o : Nat} {r : Role} {s : Option Str} (hk : Keeps R N N' M M')
    (hh : Heap N M) (hb : SameB M M' b) (hr : R r) (h : StrF N M b o r s) : StrF N' M' b o r s := by
  cases s with
  | none => exact hb.field h
  | some s =>
    obtain ⟨c, h1, h2, h3, h4⟩ := h
    have hc := hk.same c r h2 hr
    exact ⟨c, hb.field h1, hk.role c r h2 hr, fun h => hc.alive (h3 h),
      fun h => hc.region (h4 ((hc.alive_iff (hh.lt h2)).mp h))⟩

theorem BstrF.keep {R : Role → Prop} {o : Nat} {r : Role} {s : Str} (hk : Keeps R N N' M M')
    (hb : SameB M M' b) (hr : R r) (h : BstrF N M b o r s) : BstrF N' M' b o r s := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  exact ⟨c, hb.field h1, hb.field h2, hk.role c r h3 hr, (hk.same c r h3 hr).region h4⟩

theorem ParAt.keep {R : Role → Prop} {k a : Nat} {ps : List Param} (hk : Keeps R N N' M M')
    (h1 : R (.par k)) (h2 : R (.part k)) (h : ParAt N M k a ps) : ParAt N' M' k a ps := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have ha := hk.same a _ g1 h1
  exact ⟨hk.role a _ g1 h1, ha.alive g2, by rw [ha.size g2]; exact g3, fun i x hx =>
    ⟨(g4 i x hx).1.keep hk ha h2, (g4 i x hx).2.keep hk ha h2⟩⟩

/-- The roles of the blocks of entry `k`. -/
def ofEnt (k : Nat) (r : Role) : Prop := r = .ent k ∨ r = .par k ∨ r = .part k

/-- The roles of the blocks of list `j`. -/
def ofLst (j : Nat) (r : Role) : Prop := r = .lst j ∨ r = .arr j ∨ r = .dir j

/-- An entry through steps that keep its blocks, but for the array of its
parameters, of which `hp` says what is kept. -/
theorem EntAt.keep_par {k : Nat} {e : Entry} (hk : Keeps (fun r => r = .ent k ∨ r = .part k ∨ r = .path) N N' M M')
    (hh : Heap N M) (hr : N.role (N.ent k) = some (.ent k)) (he : N'.ent k = N.ent k) (hl : N'.lstP e.pl = N.lstP e.pl)
    (hp : ∀ a, ParAt N M k a e.params.val → ParAt N' M' k a e.params.val) (h : EntAt N M k e) : EntAt N' M' k e := by
  have hb := hk.same _ _ hr (.inl rfl)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  rw [← he] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hb
  have hpart : (.part k : Role) = .ent k ∨ (.part k : Role) = .part k ∨ (.part k : Role) = .path := .inr (.inl rfl)
  refine ⟨hb.alive h1, by rw [hb.size h1]; exact h2, by rw [hl]; exact hb.field h3, hb.field h4, hb.field h5,
    h6.keep hk hh hb hpart, h7.keep hk hh hb (.inr (.inr rfl)), ?_, ?_, h10.keep hk hh hb hpart,
    hb.field h11, ?_, hb.field h13, hb.field h14⟩
  · rcases h8 with ⟨g1, g2⟩ | ⟨a, g1, g2⟩
    · exact .inl ⟨hb.field g1, g2⟩
    · exact .inr ⟨a, hb.field g1, hp a g2⟩
  · obtain ⟨n, g1, g2⟩ := h9
    exact ⟨n, hb.field g1, g2⟩
  · obtain ⟨n, g1, g2⟩ := h12
    exact ⟨n, hb.field g1, g2⟩

theorem EntAt.keep {k : Nat} {e : Entry} (hk : Keeps (fun r => ofEnt k r ∨ r = .path) N N' M M') (hh : Heap N M)
    (hr : N.role (N.ent k) = some (.ent k)) (he : N'.ent k = N.ent k) (hl : N'.lstP e.pl = N.lstP e.pl)
    (h : EntAt N M k e) : EntAt N' M' k e :=
  h.keep_par ⟨fun i r hi hr => hk.role i r hi (by rcases hr with h | h | h <;> simp [ofEnt, h]),
    fun i r hi hr => hk.same i r hi (by rcases hr with h | h | h <;> simp [ofEnt, h])⟩ hh hr he hl
    fun a hp => hp.keep hk (.inl (.inr (.inl rfl))) (.inl (.inr (.inr rfl)))

theorem ArrAt.keep {R : Role → Prop} {H : Nat → Prop} {j a : Nat} {es : List EntryPtr} (hk : Keeps R N N' M M')
    (h1 : R (.arr j)) (he : ∀ c ∈ es, N'.ent c.id.val = N.ent c.id.val) (h : ArrAt N H M j a es) :
    ArrAt N' H M' j a es := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  have ha := hk.same a _ g1 h1
  exact ⟨hk.role a _ g1 h1, ha.alive g2, by rw [ha.size g2]; exact g3, fun i x hx hn => by
    rw [he x (List.mem_of_getElem? hx)]
    exact ha.field (g4 i x hx hn)⟩

theorem LstAt.keep {H : Nat → Prop} {j : Nat} {l : Lst} (hk : Keeps (ofLst j) N N' M M') (hh : Heap N M)
    (hr : N.role (N.lst j) = some (.lst j)) (he : N'.lst j = N.lst j) (hc : N'.entP l.current = N.entP l.current)
    (hes : ∀ c ∈ l.entries.val, N'.ent c.id.val = N.ent c.id.val) (h : LstAt N H M j l) : LstAt N' H M' j l := by
  have hb := hk.same _ _ hr (.inl rfl)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [← he] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hb
  refine ⟨hb.alive h1, by rw [hb.size h1]; exact h2, ?_, ?_, by rw [hc]; exact hb.field h5, hb.field h6, hb.field h7,
    hb.field h8, h9.keep hk hh hb (.inr (.inr rfl)), hb.field h10⟩
  · rcases h3 with ⟨g1, g2⟩ | ⟨a, g1, g2⟩
    · exact .inl ⟨hb.field g1, g2⟩
    · exact .inr ⟨a, hb.field g1, g2.keep hk (.inr (.inl rfl)) hes⟩
  · obtain ⟨n, g1, g2⟩ := h4
    exact ⟨n, hb.field g1, g2⟩
end

end Equiv.Playlist
