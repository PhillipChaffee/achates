import CommonEquiv.PlaylistSame
import Common.Common.Playlist_c

/-!
# Writes of a table of playlists, on both sides

* `Done X`: what a call that writes guarantees: the memory holds the port's
  new table, and only blocks of a role in `X` have changed.
* `Entries w j`: the entries that list `j` of the table `w` holds, which are
  the roles a walk of the list writes.
* `Play.hold`: an entry of the table and its block, to write a member.
-/

open Achates Equiv.Tags
set_option linter.unusedVariables false
namespace Equiv.Playlist
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-- After a call the memory holds the table `w`, each number that was has the
block it had, and only blocks whose role is in `X` have changed. -/
def Done (X : Role → Prop) (N : Names) (m M : Mem) (w : Playlists) : Prop :=
  ∃ N', After X N m N' M ∧ Play N' M w

/-- The same where `P` says the talloc parent of each entry: inside a
function an entry can be in a list that is not its parent yet. -/
def DoneP (X : Role → Prop) (N : Names) (P : Nat → Option Nat) (m M : Mem) (w : Playlists) : Prop :=
  ∃ N', After X N m N' M ∧ Table N' P noHole M w

/-- The role of an entry that list `j` of the table holds. -/
def Entries (w : Playlists) (j : Nat) (r : Role) : Prop :=
  ∃ l, w.lists.val[j]? = some (some l) ∧ ∃ p ∈ l.entries.val, r = .ent p.id.val

/-- The same for the entries and their arrays of parameters. -/
def Params (w : Playlists) (j : Nat) (r : Role) : Prop :=
  ∃ l, w.lists.val[j]? = some (some l) ∧ ∃ p ∈ l.entries.val, r = .ent p.id.val ∨ r = .par p.id.val

section
variable {N : Names} {P : Nat → Option Nat} {H : Nat → Nat → Prop} {m M : Mem} {w w' : Playlists} {k : Usize} {e e' : Entry} {X : Role → Prop}

theorem Table.own_ent (T : Table N P H M w) (hk : w.entries.val[k.val]? = some (some e)) : Own M (N.ent k.val) :=
  (T.entry hk).own T.heap (T.ent _ _ hk).1

theorem Table.own_lst (T : Table N P H M w) {l : Lst} (hk : w.lists.val[k.val]? = some (some l)) : Own M (N.lst k.val) :=
  (T.list hk).own T.heap (T.lst _ _ hk).1

theorem Table.lt (T : Table N P H M w) : ∀ i r, N.role i = some r → i < M.blocks.size := fun _ _ h => T.heap.lt h

/-- The entries of a list are numbers of the table. -/
theorem Table.held (T : Table N P H M w) {j : Nat} {l : Lst} (hl : w.lists.val[j]? = some (some l)) {p : EntryPtr}
    (hp : p ∈ l.entries.val) : p.id.val < w.entries.val.length := (T.lst _ _ hl).2.2.2 p hp

/-- The place of a list that C's `int` names, as the port's `usize`. -/
theorem place_at {n : I32} {es : List EntryPtr} (h0 : 0 ≤ n.toInt) (hi : n.toInt.toNat < es.length) :
    es[(Aeneas.Std.IScalar.hcast .Usize (i32 n)).val]? = some es[n.toInt.toNat] := by
  have h : (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val = n.toInt.toNat := Equiv.index_i32 h0
  rw [h]
  exact List.getElem?_eq_getElem hi

/-- A list of the table holds fewer entries than an `int` can count. -/
theorem LstAt.small {H : Nat → Prop} {j : Nat} {l : Lst} (h : LstAt N H M j l) : l.entries.val.length < 2 ^ 31 := by
  obtain ⟨n, -, hn⟩ := h.num
  have h1 : n.bv.toInt < 2 ^ 31 := BitVec.toInt_lt
  have h2 : n.toInt = n.bv.toInt := rfl
  omega
end

end Equiv.Playlist

set_option hygiene false in
/-- C's `pl->entries[i]` of a list whose `LstAt.cell` is open as `h1`,
`h2` and `h3`: `h` says which place `i` is. -/
macro "sim_cell " h:term : tactic => `(tactic| (sim_first h1; sim_by h2 _ $h; sim_by h3 (fun h => h)))

/-- The next step stores the value in a member of a block the table holds:
`h` says the block is one to write, and `hr` how big it is. -/
macro "sim_store " h:term ", " hr:term ", " hv:term : tactic => `(tactic|
  sim_by (Equiv.Playlist.store_field $h (Nat.le_trans (by decide) $hr) (by decide) $hv))
