import CommonEquiv.PlaylistHand

/-!
# All entries of a list handed to another

What `playlist_transfer_entries_to` needs around the steps of one entry.

* `gap_le`, `gap_nat`: `(size_t)dst_index` against the port's cast of it.
* `Table.open_gap`: the gap in the array, whose places C has not written.
* `Going`: what holds before each round of the loop.
* `Table.emptied`: the source's count set to zero.
* `HandedOver`: what the theorems say about the memory after the call.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists PlaylistPtr)
open Aeneas.Std (Usize)

theorem store_dead {α : Type} [CVal α] {M : Mem} {b : Nat} (h : ¬ Alive M b) (o : Int) {v : α} (hv : Plain v) :
    ∃ s, (Mem.store (.obj b o) v).run M = .error (.ub s) := by
  have hb : ∀ (bs : Array MByte) (al : Nat), ∃ s, (Mem.storeBytes (.obj b o) bs al).run M = .error (.ub s) := by
    intro bs al
    unfold Mem.storeBytes Mem.access
    simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind]
    cases hb : M.blocks[b]? with
    | none => exact ⟨_, rfl⟩
    | some blk =>
      cases hl : blk.live with
      | true => exact absurd ⟨blk, hb, hl⟩ h
      | false => simp only [hl, Bool.not_false, ite_true]; exact ⟨_, rfl⟩
  unfold Mem.store
  rw [hv.3]
  exact hb _ _

/-- A sum that an `int` holds. -/
theorem int_plus {a b : I32} (h0 : 0 ≤ a.toInt + b.toInt) (h : a.toInt + b.toInt < 2 ^ 31) :
    ∃ c, SInt.add a b = .ok c ∧ c.toInt = a.toInt + b.toInt := by
  rcases int_add a b with h1 | ⟨s, h1⟩
  · exact h1
  · unfold SInt.add SInt.checked at h1
    rw [ite_eq_left ⟨by omega, by omega⟩] at h1
    cases h1

section
variable {x c : I32} {n : Nat}

theorem gap_le (hc : c.toInt = n) :
    decide (SInt.toU 64 x ≤ SInt.toU 64 c) = true ↔ (Aeneas.Std.IScalar.hcast .Usize (i32 x)).val ≤ n := by
  have h0 : c.toInt < 2 ^ 31 := BitVec.toInt_lt (x := c.bv)
  have h1 := toU_len hc (by omega)
  have h3 : x.toInt < 2 ^ 31 := BitVec.toInt_lt (x := x.bv)
  rw [decide_eq_true_iff]
  show (SInt.toU 64 x).toNat ≤ (SInt.toU 64 c).toNat ↔ _
  rw [h1]
  by_cases hx : 0 ≤ x.toInt
  · have h2 : (Aeneas.Std.IScalar.hcast .Usize (i32 x)).val = x.toInt.toNat := (Equiv.hcast_usize_val (i32 x) (by decide)).1 hx
    rw [toU_len (n := x) (k := x.toInt.toNat) (by omega) (by omega), h2]
  · have h2 := (Equiv.hcast_usize_val (i32 x) (by decide)).2 (show x.toInt < 0 by omega)
    have h3 := toU_neg (n := x) (by omega)
    constructor <;> intro h <;> omega

/-- The place, where the assertion holds. -/
theorem gap_nat (h : (Aeneas.Std.IScalar.hcast .Usize (i32 x)).val ≤ n) (hn : n < 2 ^ 31) :
    x.toInt = ((Aeneas.Std.IScalar.hcast .Usize (i32 x)).val : Int) ∧
      (SInt.toU 64 x).toNat = (Aeneas.Std.IScalar.hcast .Usize (i32 x)).val := by
  have h3 : x.toInt < 2 ^ 31 := BitVec.toInt_lt (x := x.bv)
  by_cases hx : 0 ≤ x.toInt
  · have h2 : (Aeneas.Std.IScalar.hcast .Usize (i32 x)).val = x.toInt.toNat := (Equiv.hcast_usize_val (i32 x) (by decide)).1 hx
    have h4 := toU_len (n := x) (k := x.toInt.toNat) (by omega) (by omega)
    omega
  · have h2 := (Equiv.hcast_usize_val (i32 x) (by decide)).2 (show x.toInt < 0 by omega)
    omega
end

/-- The sizes the C code works out for the gap, as numbers. -/
theorem gap_sizes {d num cnt : I32} {len c i : Nat} (hd : (SInt.toU 64 d).toNat = i) (hi : i ≤ len) (hn : num.toInt = len) (hc : cnt.toInt = c)
    (hs : len + c < 2 ^ 31) :
    ((SInt.toU 64 num - SInt.toU 64 d) * (8 : U64)).toNat = 8 * (len - i) ∧ (SInt.toU 64 num + SInt.toU 64 cnt).toNat = len + c ∧
      (UInt.toS 32 (SInt.toU 64 num + SInt.toU 64 cnt)).toInt = ((len + c : Nat) : Int) ∧ UInt.toInt (SInt.toU 64 d) = i ∧ UInt.toInt (SInt.toU 64 cnt) = c := by
  have h1 := toU_len hn (by omega)
  have h2 := toU_len hc (by omega)
  have h3 : (SInt.toU 64 num + SInt.toU 64 cnt).toNat = len + c := by
    show (_ + _) % 2 ^ 64 = _
    rw [show (SInt.toU 64 num).bv.toNat = len from h1, show (SInt.toU 64 cnt).bv.toNat = c from h2]
    omega
  refine ⟨?_, h3, ?_, congrArg Int.ofNat hd, congrArg Int.ofNat h2⟩
  · have h4 : ((8 : U64)).bv.toNat = 8 := rfl
    have h5 : ((SInt.toU 64 num - SInt.toU 64 d) * (8 : U64)).toNat = ((SInt.toU 64 num).bv - (SInt.toU 64 d).bv).toNat * 8 % 2 ^ 64 := rfl
    rw [h5, BitVec.toNat_sub_of_le (by show (SInt.toU 64 d).toNat ≤ (SInt.toU 64 num).toNat; omega)]
    show ((SInt.toU 64 num).toNat - (SInt.toU 64 d).toNat) * 8 % 2 ^ 64 = _
    rw [h1, hd]; omega
  · show (BitVec.setWidth 32 (SInt.toU 64 num + SInt.toU 64 cnt).bv).toInt = _
    have h6 : (BitVec.setWidth 32 (SInt.toU 64 num + SInt.toU 64 cnt).bv).toNat = len + c := by
      rw [BitVec.toNat_setWidth]
      show (SInt.toU 64 num + SInt.toU 64 cnt).toNat % _ = _
      rw [h3]; omega
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [h6]; omega), h6]

theorem insert_n_no {v : Aeneas.Std.alloc.vec.Vec EntryPtr} {at_ c : Usize} {x : EntryPtr} (h : ¬ at_.val ≤ v.val.length) :
    ∃ e, rmpv_common.playlist.insert_n_at v at_ c x = .fail e := by
  refine ⟨.assertionFailure, ?_⟩
  unfold rmpv_common.playlist.insert_n_at
  exact massert_no fun g => h (by
    have g' : at_.val ≤ (Aeneas.Std.alloc.vec.Vec.len v).val := g
    rwa [Aeneas.Std.alloc.vec.Vec.len_val] at g')

section
variable {N : Names} {P : Nat → Option Nat} {M : Mem} {w : Playlists}

/-- The places of a gap of `c` at `i`. -/
def Gap (i c x : Nat) : Prop := i ≤ x ∧ x < i + c

/-- The entries from `i` on moved by `c`, and the count written. -/
theorem Table.open_gap (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {a i c : Nat}
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0)) (hi : i ≤ l.entries.val.length)
    (hroom : 8 * (l.entries.val.length + c) ≤ (blockOf M a).data.size) {v : Aeneas.Std.alloc.vec.Vec EntryPtr}
    (hlen : v.val.length = l.entries.val.length + c) (h1 : ∀ x, x < i → v.val[x]? = l.entries.val[x]?)
    (h2 : ∀ x, i + c ≤ x → v.val[x]? = l.entries.val[x - c]?) (hes : ∀ p ∈ v.val, p.id.val < w.entries.val.length) :
    (∀ x : Int, x = i → (Ptr.add (.obj a 0) 8 x).run M = .ok (.obj a ((8 * i : Nat) : Int), M)) ∧
      (∀ x : Int, x = c → (Ptr.add (.obj a ((8 * i : Nat) : Int)) 8 x).run M = .ok (.obj a ((8 * (i + c) : Nat) : Int), M)) ∧
      ∀ (n : U64) (n' : I32), n.toNat = 8 * (l.entries.val.length - i) → n'.toInt = ((l.entries.val.length + c : Nat) : Int) →
        ∃ M1, (Libc.memmove (.obj a ((8 * (i + c) : Nat) : Int)) (.obj a ((8 * i : Nat) : Int)) n).run M = .ok (.obj a ((8 * (i + c) : Nat) : Int), M1) ∧
          LstAt N (fun _ => True) M1 j.val l ∧
          (Mem.store (.obj (N.lst j.val) ((8 : Nat) : Int)) n').run M1 = .ok ((), wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
          Mid [] (fun r => r = .lst j.val ∨ r = .arr j.val) N M N (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
          Table N P (Holes noHole j.val (Gap i c)) (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) (setL w j (some { l with entries := v })) := by
  have gal : Alive M a := by
    rcases (T.list hj).entries with ⟨g, -⟩ | ⟨b, g, -, gb, -⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact gb
  have hadd : ∀ (o : Nat) (x : Int) (o' : Nat), (o' : Int) = o + x * 8 → o' ≤ (blockOf M a).data.size →
      (Ptr.add (.obj a (o : Int)) 8 x).run M = .ok (.obj a (o' : Int), M) := by
    intro o x o' h1 h2
    obtain ⟨blk, hb, hl⟩ := gal
    rw [blockOf_eq hb] at h2
    rw [run_add hb hl (by omega) (by omega)]
    congr 3
    omega
  refine ⟨fun x hx => hadd 0 x _ (by omega) (by omega), fun x hx => hadd _ _ _ (by push_cast; omega) (by omega), fun n n' g1 g2 => ?_⟩
  obtain ⟨M1, q1, q2, q3, q4, q5, -, -⟩ := T.move_arr hj hf (s := i) (d := i + c) (c := l.entries.val.length - i) (by omega) (by omega) g1
    (es := v) (n' := n') (by rw [g2, hlen]) (by omega) hes (K := Gap i c) (fun k e hk hn => by
      unfold Gap at hn
      by_cases e0 : k < i
      · exact .inr ⟨.inl (by omega), (h1 k e0).symm.trans hk, fun h => h⟩
      · have hlt := (List.getElem?_eq_some_iff.mp hk).1
        refine .inl ⟨k - (i + c), by omega, by omega, ?_, fun h => h⟩
        rw [← hk, h2 k (by omega)]
        congr 1
        omega)
  exact ⟨M1, q1, q2, q3, q4, q5⟩
end

/-! ## The loop -/

/-- The roles of the blocks that change when list `s` is handed to `j`. -/
def Across (w : Playlists) (j s : Nat) (r : Role) : Prop :=
  r = .lst j ∨ r = .arr j ∨ r = .lst s ∨ Entries w j r ∨ Entries w s r ∨ r = .path

/-- What holds after `n` of the `c` entries of `ls` went to the gap at `i`. -/
structure Going (N : Names) (m : Mem) (w : Playlists) (j s : Nat) (l ls : Lst) (i n : Nat) (N1 : Names) (M : Mem) (z : Playlists) : Prop where
  mid : Mid [] (Across w j s) N m N1 M
  tab : Table N1 (owner z) (Holes noHole j (Gap (i + n) (ls.entries.val.length - n))) M z
  lists : z.lists.val.length = w.lists.val.length
  len : z.entries.val.length = w.entries.val.length
  src : z.lists.val[s]? = some (some ls)
  dst : ∃ l' : Lst, z.lists.val[j]? = some (some l') ∧ l'.entries.val.length = l.entries.val.length + ls.entries.val.length ∧
    ∀ (x : Nat) (p : EntryPtr), l'.entries.val[x]? = some p → ¬ Gap (i + n) (ls.entries.val.length - n) x → p ∈ l.entries.val ∨ p ∈ ls.entries.val
  live : ∀ (k : Nat) (e : Entry), z.entries.val[k]? = some (some e) → ∃ e0 : Entry, w.entries.val[k]? = some (some e0)
  stolen : Stolen N m M (PathOf N m (ls.entries.val.take n)) (N.lst j)
  paths : ∀ (x : Nat) (q : Ptr), N.role (N.ent x) = some (.ent x) → FieldIs m (.obj (N.ent x) 0) (32 : Nat) Ptr q → FieldIs M (.obj (N.ent x) 0) (32 : Nat) Ptr q

/-- One more entry, once its steps are done: `M6` is after them but for the
directory string, `M7` after that. -/
theorem Going.next {N N1 : Names} {m M M6 M7 : Mem} {w z : Playlists} {pl : PlaylistPtr} {s : Nat} {l ls l' : Lst} {i n : Nat} {k : EntryPtr} {e : Entry}
    (T0 : Play N m w) (hsrc : w.lists.val[s]? = some (some ls)) (hne : s ≠ pl.id.val)
    (G : Going N m w pl.id.val s l ls i n N1 M z) (hn : n < ls.entries.val.length) (hk : ls.entries.val[n]? = some k) (hl' : z.lists.val[pl.id.val]? = some (some l'))
    (he : z.entries.val[k.id.val]? = some (some e)) {v : Aeneas.Std.alloc.vec.Vec EntryPtr} (hv : v.val = l'.entries.val.set (i + n) k)
    {id : Aeneas.Std.U64} {idx : Aeneas.Std.I32}
    (hM : Mid [] (fun r => r = .lst pl.id.val ∨ r = .arr pl.id.val ∨ r = .ent k.id.val) N1 M N1 M6)
    (hkeep : ∀ (x : Nat) (q : Ptr), N1.role (N1.ent x) = some (.ent x) → FieldIs M (.obj (N1.ent x) 0) (32 : Nat) Ptr q → FieldIs M6 (.obj (N1.ent x) 0) (32 : Nat) Ptr q)
    {z' : Playlists} (hz : z' = setE (setL z pl.id (some { l' with entries := v, id_alloc := id })) k.id (some (handed e pl idx id)))
    (hT : Table N1 (owner z') (Holes noHole pl.id.val fun x => Gap (i + n) (ls.entries.val.length - n) x ∧ x ≠ i + n) M6 z')
    {q : Ptr} (hq : FieldIs M6 (.obj (N1.ent k.id.val) 0) (32 : Nat) Ptr q)
    (hp : (q = .null ∧ M7 = M6) ∨ ∃ c, q = .obj c 0 ∧ M7 = reparentMem M6 c (some (N1.lst pl.id.val)) ∧ N1.role c = some .path ∧
      Mid [] (fun r => r = .path) N1 M6 N1 M7 ∧ Table N1 (owner z') (Holes noHole pl.id.val fun x => Gap (i + n) (ls.entries.val.length - n) x ∧ x ≠ i + n) M7 z') :
    Going N m w pl.id.val s l ls i (n + 1) N1 M7 z' := by
  have hjl : pl.id.val < w.lists.val.length := G.lists ▸ (List.getElem?_eq_some_iff.mp hl').1
  have hkl : k.id.val < z.entries.val.length := (List.getElem?_eq_some_iff.mp he).1
  have hr0 := T0.role_ent (G.len ▸ hkl)
  have hent : N1.ent k.id.val = N.ent k.id.val := G.mid.ent _ hr0
  have hlst : N1.lst pl.id.val = N.lst pl.id.val := G.mid.lst _ (T0.role_lst hjl)
  have hks : k ∈ ls.entries.val := List.mem_of_getElem? hk
  have hgap : ∀ x, (Gap (i + n) (ls.entries.val.length - n) x ∧ x ≠ i + n) → Gap (i + (n + 1)) (ls.entries.val.length - (n + 1)) x := fun x h => by
    unfold Gap at *; omega
  have hH : ∀ a b, Holes noHole pl.id.val (fun x => Gap (i + n) (ls.entries.val.length - n) x ∧ x ≠ i + n) a b → Holes noHole pl.id.val (Gap (i + (n + 1)) (ls.entries.val.length - (n + 1))) a b := fun a b h => by
    unfold Holes at *
    by_cases e : a = pl.id.val
    · rw [ite_eq_left e] at h ⊢; exact hgap _ h
    · rw [ite_eq_right e] at h ⊢; exact h
  have hin : ∀ r, (r = .lst pl.id.val ∨ r = .arr pl.id.val ∨ r = .ent k.id.val) → Across w pl.id.val s r := fun r h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inl ⟨ls, hsrc, k, hks, h⟩))))
  have hm6 := G.mid.trans hM T0.lt fun _ r _ _ h => hin r h
  have hpaths : ∀ (x : Nat) (q : Ptr), N.role (N.ent x) = some (.ent x) → FieldIs m (.obj (N.ent x) 0) (32 : Nat) Ptr q → FieldIs M6 (.obj (N.ent x) 0) (32 : Nat) Ptr q := fun x q h1 h2 => by
    have h3 : N1.ent x = N.ent x := G.mid.ent _ h1
    have h4 := hkeep x q (by rw [h3, G.mid.role _ (T0.lt _ _ h1)]; exact h1) (by rw [h3]; exact G.paths x q h1 h2)
    rwa [h3] at h4
  have hst6 : Stolen N m M6 (PathOf N m (ls.entries.val.take n)) (N.lst pl.id.val) := G.stolen.keep fun c hc =>
    hM.old G.tab.heap ((G.mid.role c (T0.lt _ _ hc)).trans hc) (by simp)
  -- the entry's directory string, as it was before the call
  obtain ⟨e0, he0⟩ := G.live _ _ he
  have hq0 : FieldIs m (.obj (N.ent k.id.val) 0) (32 : Nat) Ptr q := by
    have h1 := (T0.entry he0).path
    cases hd : e0.playlist_path with
    | none =>
      rw [hd] at h1
      have := Tree.fieldIs_inj (hent ▸ hq) (hpaths _ _ hr0 h1)
      rw [this]; exact h1
    | some d =>
      rw [hd] at h1
      obtain ⟨c, h1, -⟩ := h1
      have := Tree.fieldIs_inj (hent ▸ hq) (hpaths _ _ hr0 h1)
      rw [this]; exact h1
  have hset : ∀ c, PathOf N m (ls.entries.val.take (n + 1)) c ↔ PathOf N m (ls.entries.val.take n) c ∨ q = .obj c 0 := fun c => by
    have ht : ls.entries.val.take (n + 1) = ls.entries.val.take n ++ [k] := by
      rw [List.take_add_one, hk]; rfl
    unfold PathOf
    rw [ht]
    constructor
    · rintro ⟨p, h1, h2⟩
      rcases List.mem_append.mp h1 with h1 | h1
      · exact .inl ⟨p, h1, h2⟩
      · cases List.mem_singleton.mp h1
        exact .inr (Tree.fieldIs_inj hq0 h2)
    · rintro (⟨p, h1, h2⟩ | h)
      · exact ⟨p, List.mem_append_left _ h1, h2⟩
      · exact ⟨k, List.mem_append_right _ (List.mem_singleton_self k), h ▸ hq0⟩
  have hrest : Mid [] (Across w pl.id.val s) N m N1 M7 ∧ Table N1 (owner z') (Holes noHole pl.id.val (Gap (i + (n + 1)) (ls.entries.val.length - (n + 1)))) M7 z' ∧
      Stolen N m M7 (PathOf N m (ls.entries.val.take (n + 1))) (N.lst pl.id.val) ∧
      ∀ (x : Nat) (q : Ptr), N.role (N.ent x) = some (.ent x) → FieldIs m (.obj (N.ent x) 0) (32 : Nat) Ptr q → FieldIs M7 (.obj (N.ent x) 0) (32 : Nat) Ptr q := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl, hc, h1, h2⟩
    · exact ⟨hm6, hT.holes hH, hst6.iff fun c => (hset c).trans (or_iff_left (by simp)), hpaths⟩
    · refine ⟨hm6.trans h1 T0.lt fun _ r _ _ h => .inr (.inr (.inr (.inr (.inr h)))), h2.holes hH, ?_, fun x q h3 h4 => (reparent_same _ _ _ _).field (hpaths x q h3 h4)⟩
      rw [hlst]
      refine (hst6.step c).iff fun c' => (hset c').trans (or_congr Iff.rfl ?_)
      constructor
      · intro h; cases h; rfl
      · rintro rfl; rfl
  obtain ⟨r1, r2, r3, r4⟩ := hrest
  subst hz
  obtain ⟨l1, g1, g2, g3⟩ := G.dst
  rw [hl'] at g1
  cases g1
  refine ⟨r1, r2, by simpa using G.lists, by simpa using G.len, ?_, ⟨{ l' with entries := v, id_alloc := id }, setL_get (w := z) (G.lists ▸ hjl) _, by
    show v.val.length = _
    rw [hv, List.length_set, g2], fun x p hx hg => ?_⟩, fun k' e' h => ?_, r3, r4⟩
  · rw [setE_lists, setL_lists, List.getElem?_set_ne (Ne.symm hne)]
    exact G.src
  · have hx' : v.val[x]? = some p := hx
    rw [hv, List.getElem?_set] at hx'
    split at hx'
    · split at hx'
      · cases hx'; exact .inr hks
      · cases hx'
    · exact g3 x p hx' fun h => hg (hgap x ⟨h, by omega⟩)
  · rw [setE_entries, setL_entries, List.getElem?_set] at h
    split at h
    · rename_i e1
      rw [← e1]
      exact ⟨e0, he0⟩
    · exact G.live k' e' h

/-! ## The port's step, and the end of the call -/

theorem transfer_entry_ok {z : Playlists} {pl src : PlaylistPtr} {ls l' : Lst} {idx : Aeneas.Std.I32} {n : Usize} {k : EntryPtr} {e : Entry}
    (hs : z.lists.val[src.id.val]? = some (some ls)) (hk : ls.entries.val[n.val]? = some k) (hl : z.lists.val[pl.id.val]? = some (some l'))
    (hi : (Aeneas.Std.IScalar.hcast .Usize idx).val < l'.entries.val.length) (he : z.entries.val[k.id.val]? = some (some e)) :
    ∃ v, rmpv_common.playlist.transfer_entry z pl idx src n = .ok (setE (setL z pl.id (some { l' with entries := v, id_alloc := u64 (cu64 l'.id_alloc + 1) })) k.id
      (some (handed e pl idx (u64 (cu64 l'.id_alloc + 1))))) ∧ v.val = l'.entries.val.set (Aeneas.Std.IScalar.hcast .Usize idx).val k := by
  refine ⟨Aeneas.Std.alloc.vec.Vec.set l'.entries (Aeneas.Std.IScalar.hcast .Usize idx) k, ?_, set_val _ _ _⟩
  unfold rmpv_common.playlist.transfer_entry
  rw [list_ref_ok hs, Aeneas.Std.bind_ok, vec_at _ _ hk, Aeneas.Std.bind_ok, list_mut_ok hl, Aeneas.Std.bind_ok]
  dsimp only
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]
  refine (congrArg (Aeneas.Std.bind · _) (vec_mut_at _ _ (List.getElem?_eq_getElem hi))).trans ((Aeneas.Std.bind_ok _ _).trans ?_)
  have hm := entry_mut_ok (w := setL z pl.id (some { l' with entries := Aeneas.Std.alloc.vec.Vec.set l'.entries (Aeneas.Std.IScalar.hcast .Usize idx) k, id_alloc := u64 (cu64 l'.id_alloc + 1) })) (p := k) (e := e) he
  refine Eq.trans (b := Aeneas.Std.bind (rmpv_common.playlist.entry_mut (setL z pl.id (some { l' with entries := Aeneas.Std.alloc.vec.Vec.set l'.entries (Aeneas.Std.IScalar.hcast .Usize idx) k, id_alloc := u64 (cu64 l'.id_alloc + 1) })) k) _) rfl ?_
  rw [hm, Aeneas.Std.bind_ok]
  rfl

section
variable {N : Names} {P : Nat → Option Nat} {M : Mem} {w : Playlists}

/-- `source_pl->num_entries = 0`. The array stays. -/
theorem Table.emptied (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) :
    Table N P noHole (wr M (N.lst j.val) (8 : Nat) (CVal.encode (0 : I32))) (setL w j (some { l with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })) := by
  have hr := (T.lst _ _ hj).1
  have hL := T.list hj
  have ho := T.own_lst hj
  have hs := (plain_i32 (0 : I32)).size
  have hroom := hL.room
  have hnil : (Aeneas.Std.alloc.vec.Vec.new EntryPtr).val = [] := rfl
  refine T.wr_lst hj ?_ (fun c h => T.current_lt hj c h) (fun c hc => by rw [hnil] at hc; cases hc)
  constructor
  case alive => exact (wr_alive ..).mpr hL.alive
  case room => exact hL.room_wr ..
  case entries =>
    rcases hL.entries with ⟨g1, g2⟩ | ⟨a, g1, g2⟩
    · exact .inl ⟨field_apart hs g1 (by decide), hnil⟩
    · refine .inr ⟨a, field_apart hs g1 (by decide), ?_⟩
      obtain ⟨k1, k2, k3, k4⟩ := g2.apart (b := N.lst j.val) (o := 8) (bs := CVal.encode (0 : I32)) (by rw [hr]; simp)
      exact ⟨k1, k2, Nat.zero_le _, fun i e he => by rw [hnil] at he; cases he⟩
  case num => exact ⟨0, field_wr ho (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 _), rfl⟩
  case current => exact field_apart hs hL.current (by decide)
  case replaced => exact field_apart hs hL.replaced (by decide)
  case completed => exact field_apart hs hL.completed (by decide)
  case started => exact field_apart hs hL.started (by decide)
  case dir => exact hL.dir.apart hs (by rw [hr]; simp) (by decide)
  case ids => exact field_apart hs hL.ids (by decide)
end

/-- What `playlist_transfer_entries_to` leaves: the port's table in the blocks
named, and the directory strings of the entries under their new list. -/
def HandedOver (N : Names) (m : Mem) (w : Playlists) (j s : Nat) (M : Mem) (y : Playlists) : Prop :=
  Done (Across w j s) N m M y ∧ ∀ ls : Lst, w.lists.val[s]? = some (some ls) → Stolen N m M (PathOf N m ls.entries.val) (N.lst j)

/-- The loop's state before its first round. -/
theorem Going.start {N N1 : Names} {m M M1 : Mem} {w : Playlists} {pl : PlaylistPtr} {s : Nat} {l ls : Lst} {i : Nat}
    (T0 : Play N m w) (hl : w.lists.val[pl.id.val]? = some (some l)) (hsrc : w.lists.val[s]? = some (some ls)) (hne : s ≠ pl.id.val)
    (hM1 : Mid [] (fun r => r = .lst pl.id.val ∨ r = .arr pl.id.val) N m N1 M1) (hM2 : Mid [] (fun r => r = .lst pl.id.val ∨ r = .arr pl.id.val) N1 M1 N1 M)
    {v : Aeneas.Std.alloc.vec.Vec EntryPtr} (hlen : v.val.length = l.entries.val.length + ls.entries.val.length)
    (h1 : ∀ x, x < i → v.val[x]? = l.entries.val[x]?) (h2 : ∀ x, i + ls.entries.val.length ≤ x → v.val[x]? = l.entries.val[x - ls.entries.val.length]?)
    (hT : Table N1 (owner w) (Holes noHole pl.id.val (Gap i ls.entries.val.length)) M (setL w pl.id (some { l with entries := v }))) :
    Going N m w pl.id.val s l ls i 0 N1 M (setL w pl.id (some { l with entries := v })) := by
  have hM := hM1.trans hM2 T0.lt fun _ _ _ _ h => h
  have hjl := (List.getElem?_eq_some_iff.mp hl).1
  refine ⟨hM.mono fun r h => h.elim .inl (.inr ∘ .inl), hT, by simp, rfl, ?_, ⟨_, setL_get hjl _, hlen, fun x p hx hg => .inl ?_⟩, fun k e h => ⟨e, h⟩, ?_, fun x q hx h => ?_⟩
  · rw [setL_lists, List.getElem?_set_ne (Ne.symm hne)]
    exact hsrc
  · have hx' : v.val[x]? = some p := hx
    unfold Gap at hg
    by_cases e : x < i
    · rw [h1 x e] at hx'; exact List.mem_of_getElem? hx'
    · rw [h2 x (by omega)] at hx'; exact List.mem_of_getElem? hx'
  · refine (Stolen.refl fun c => ?_).keep fun c hc => hM.old T0.heap hc (by simp)
    rintro ⟨p, hp, -⟩
    simp at hp
  · exact Tree.fieldIs_local (hM.old T0.heap hx (by simp)) h

theorem first_port {w : Playlists} {pl : PlaylistPtr} {l : Lst} (hl : w.lists.val[pl.id.val]? = some (some l)) {y : Option EntryPtr}
    (h : rmpv_common.playlist.playlist_get_first w pl = .ok y) : ∀ c, y = some c → c ∈ l.entries.val := by
  rintro c rfl
  unfold rmpv_common.playlist.playlist_get_first at h
  rw [list_ref_ok hl, Aeneas.Std.bind_ok, is_empty_eq, Aeneas.Std.bind_ok] at h
  split at h
  · cases Aeneas.Std.Result.ok_injective h
  · rename_i hc
    have hi : 0 < l.entries.val.length := Nat.pos_of_ne_zero fun h0 => hc (by simp [List.length_eq_zero_iff.mp h0])
    rw [vec_at l.entries 0#usize (List.getElem?_eq_getElem hi), Aeneas.Std.bind_ok] at h
    cases Aeneas.Std.Result.ok_injective h
    exact List.getElem_mem hi

/-- The end of the call, after the places are written: the source emptied and
its two marks copied. -/
theorem Going.finish {N N1 N3 : Names} {m M M3 : Mem} {w y y3 : Playlists} {pl src : PlaylistPtr} {l ls : Lst} {i : Nat}
    (T0 : Play N m w) (hl : w.lists.val[pl.id.val]? = some (some l)) (hsrc : w.lists.val[src.id.val]? = some (some ls)) (hne : src.id.val ≠ pl.id.val)
    (G : Going N m w pl.id.val src.id.val l ls i ls.entries.val.length N1 M y)
    (hM3 : Mid [] (Entries y pl.id.val) N1 M N3 M3) (T3 : Table N3 (owner y) noHole M3 y3) (hmv : Moved y y3) :
    ∃ (l' : Lst) (M4 M5 M6 : Mem), N3.lst pl.id.val = N.lst pl.id.val ∧ N3.lst src.id.val = N.lst src.id.val ∧ y3.lists.val[src.id.val]? = some (some ls) ∧
      (setL y3 src.id (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })).lists.val[pl.id.val]? = some (some l') ∧
      (Ptr.add (.obj (N3.lst src.id.val) 0) 1 8).run M3 = .ok (.obj (N3.lst src.id.val) ((8 : Nat) : Int), M3) ∧
      (Mem.store (.obj (N3.lst src.id.val) ((8 : Nat) : Int)) (0 : I32)).run M3 = .ok ((), M4) ∧
      (Ptr.add (.obj (N3.lst pl.id.val) 0) 1 25).run M4 = .ok (.obj (N3.lst pl.id.val) ((25 : Nat) : Int), M4) ∧
      FieldIs M4 (.obj (N3.lst src.id.val) 0) (25 : Nat) Bool ls.playlist_completed ∧
      (Mem.store (.obj (N3.lst pl.id.val) ((25 : Nat) : Int)) ls.playlist_completed).run M4 = .ok ((), M5) ∧
      (Ptr.add (.obj (N3.lst pl.id.val) 0) 1 26).run M5 = .ok (.obj (N3.lst pl.id.val) ((26 : Nat) : Int), M5) ∧
      FieldIs M5 (.obj (N3.lst src.id.val) 0) (26 : Nat) Bool ls.playlist_started ∧
      (Mem.store (.obj (N3.lst pl.id.val) ((26 : Nat) : Int)) ls.playlist_started).run M5 = .ok ((), M6) ∧
      (let y6 := setL (setL y3 src.id (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })) pl.id
        (some { l' with playlist_completed := ls.playlist_completed, playlist_started := ls.playlist_started })
      Play N3 M6 y6 ∧ HandedOver N m w pl.id.val src.id.val M6 y6) := by
  have hjl := (List.getElem?_eq_some_iff.mp hl).1
  have hsl := (List.getElem?_eq_some_iff.mp hsrc).1
  have e1 : N1.lst pl.id.val = N.lst pl.id.val := G.mid.lst _ (T0.role_lst hjl)
  have e2 : N1.lst src.id.val = N.lst src.id.val := G.mid.lst _ (T0.role_lst hsl)
  have e3 : N3.lst pl.id.val = N1.lst pl.id.val := hM3.lst _ (G.tab.role_lst (G.lists ▸ hjl))
  have e4 : N3.lst src.id.val = N1.lst src.id.val := hM3.lst _ (G.tab.role_lst (G.lists ▸ hsl))
  obtain ⟨l', k1, k2, k3⟩ := G.dst
  have hs3 : y3.lists.val[src.id.val]? = some (some ls) := by rw [hmv.lists]; exact G.src
  have hp3 : y3.lists.val[pl.id.val]? = some (some l') := by rw [hmv.lists]; exact k1
  have hp4 : (setL y3 src.id (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })).lists.val[pl.id.val]? = some (some l') := by
    rw [setL_lists, List.getElem?_set_ne hne]
    exact hp3
  have hs4 := setL_get (List.getElem?_eq_some_iff.mp hs3).1 (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })
  have L3 := T3.list hs3
  have T4 := T3.emptied hs3
  have L4 := T4.list hp4
  have hrp := (T4.lst _ _ hp4).1
  have hrs := (T4.lst _ _ hs4).1
  have L5 := L4.put_completed (T4.own_lst hp4) hrp ls.playlist_completed
  have T5 := T4.wr_lst hp4 L5 (fun c h => T4.current_lt hp4 c h) fun c => T4.held hp4
  have hp5 := setL_get (List.getElem?_eq_some_iff.mp hp4).1 (some { l' with playlist_completed := ls.playlist_completed })
  have hs5 : (setL (setL y3 src.id (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr })) pl.id (some { l' with playlist_completed := ls.playlist_completed })).lists.val[src.id.val]? =
      some (some { ls with entries := Aeneas.Std.alloc.vec.Vec.new EntryPtr }) := by
    rw [setL_lists, List.getElem?_set_ne (Ne.symm hne)]
    exact hs4
  have L6 := (T5.list hp5).put_started (T5.own_lst hp5) hrp ls.playlist_started
  have T6 := T5.wr_lst hp5 L6 (fun c h => T5.current_lt hp5 c h) fun c => T5.held hp5
  rw [setL_setL] at T6
  have hout : Mid [] (Across w pl.id.val src.id.val) N1 M N3 (wr (wr (wr M3 (N3.lst src.id.val) (8 : Nat) (CVal.encode (0 : I32))) (N3.lst pl.id.val) (25 : Nat) (CVal.encode ls.playlist_completed)) (N3.lst pl.id.val) (26 : Nat) (CVal.encode ls.playlist_started)) := by
    refine (((hM3.mono ?_).wr G.tab.lt hrs _ _ (.inr (.inr (.inl rfl)))).wr G.tab.lt hrp _ _ (.inl rfl)).wr G.tab.lt hrp _ _ (.inl rfl)
    rintro r ⟨l2, h1, p, h2, h3⟩
    rw [k1] at h1
    cases h1
    obtain ⟨x, hx⟩ := List.getElem?_of_mem h2
    rcases k3 x p hx (by unfold Gap; omega) with h | h
    · exact .inr (.inr (.inr (.inl ⟨l, hl, p, h, h3⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨ls, hsrc, p, h, h3⟩))))
  refine ⟨l', _, _, _, e3.trans e1, e4.trans e2, hs3, hp4, L3.alive.add L3.room (by decide), store_field (T3.own_lst hs3) (Nat.le_trans (by decide) L3.room) (by decide) (plain_i32 _),
    L4.alive.add L4.room (by decide), (T4.list hs4).completed, store_field (T4.own_lst hp4) (Nat.le_trans (by decide) L4.room) (by decide) (plain_bool _),
    L5.alive.add L5.room (by decide), (T5.list hs5).started, store_field (T5.own_lst hp5) (Nat.le_trans (by decide) L5.room) (by decide) (plain_bool _), ?_⟩
  have hP := T6
  rw [← hmv.owner] at hP
  refine ⟨hP, ⟨N3, G.mid.trans hout T0.lt fun _ _ _ _ h => h, hP⟩, fun ls' h => ?_⟩
  rw [hsrc] at h
  cases h
  have hall : ls.entries.val.take ls.entries.val.length = ls.entries.val := List.take_length
  rw [← hall]
  refine G.stolen.keep fun c hc => ?_
  have hc1 : N1.role c = some .path := (G.mid.role c (T0.lt _ _ hc)).trans hc
  have hc3 : N3.role c = some .path := (hM3.role c (G.tab.lt _ _ hc1)).trans hc1
  rw [wr_same hrp _ _ c _ hc3 (by simp), wr_same hrp _ _ c _ hc3 (by simp), wr_same hrs _ _ c _ hc3 (by simp)]
  refine hM3.old G.tab.heap hc1 ?_
  rintro ⟨_, _, _, _, h⟩
  cases h

end Equiv.Playlist
