import CommonEquiv.PlaylistWalk

/-!
# The array of a list's entries

* `Table.grow_arr`: the array of a list moved to a bigger block.
* `Table.set_lst`: a list changed by writes in its block and its array.
* `LstAt.wr_arr`: what a write in the array leaves of the list.
* `move_run`, `slot_held`, `slot_put`, `slot_moved`: `memmove` and a store
  in the array, and each place after them.
* `remove_at_ok`, `insert_ok`: what the port's own moves give.
-/

set_option linter.unusedVariables false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

section
variable {N : Names} {M M1 M2 : Mem} {w : Playlists} {P : Nat → Option Nat} {H H' : Nat → Nat → Prop} {q : Ptr} {S : Nat}

/-- A list after steps that change only its block and its array. -/
theorem Table.set_lst {N' : Names} (T : Table N P H M w) {j : Usize} {l l' : Lst} (hj : w.lists.val[j.val]? = some (some l)) (hh : Heap N' M2)
    (hin : ∀ i r, N'.role i = some r → r.In w.entries.val.length w.lists.val.length)
    (hrole : ∀ i r, N.role i = some r → N'.role i = some r) (hent : N'.ent = N.ent) (hlst : N'.lst = N.lst)
    (hsame : ∀ i r, N.role i = some r → r ≠ .lst j.val → r ≠ .arr j.val → r ≠ .dir j.val → M2.blocks[i]? = M.blocks[i]?)
    (hH : ∀ i, i ≠ j.val → H' i = H i) (hl : LstAt N' (H' j.val) M2 j.val l')
    (hc : ∀ c, l'.current = some c → c.id.val < w.entries.val.length)
    (hes : ∀ c ∈ l'.entries.val, c.id.val < w.entries.val.length) : Table N' P H' M2 (setL w j (some l')) := by
  have hr := (T.lst _ _ hj).1
  refine T.upd (ofLst j.val) hh (fun i r hi => ?_) hrole (fun _ _ => by rw [hent]) hlst
    (fun i r hi hx _ => hsame i r hi (fun e => hx (.inl e)) (fun e => hx (.inr (.inl e))) fun e => hx (.inr (.inr e)))
    (fun i hi => .of_eq (hsame i _ hi (by simp) (by simp) (by simp)))
    (Nat.le_refl _) (by simp) (fun k oe h => .inl ⟨h, fun r hr => by rcases hr with rfl | rfl | rfl <;> simp [ofLst], rfl⟩)
    fun j' ol h => ?_
  · simpa using hin i r hi
  · rw [setL_lists, List.getElem?_set] at h
    split at h
    · rename_i e0
      subst e0
      split at h
      · cases h
        exact .inr ⟨by rw [hlst]; exact hrole _ _ hr, hl, hc, hes⟩
      · cases h
    · rename_i e0
      refine .inl ⟨h, fun r hr => ?_, hH _ (Ne.symm e0)⟩
      rcases hr with rfl | rfl | rfl <;> simp [ofLst, Ne.symm e0]

theorem setL_self {w : Playlists} {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) : setL w j (some l) = w := by
  have h : (setL w j (some l)).lists = w.lists := Aeneas.Std.alloc.vec.Vec.ext _ _ (by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hj
    rw [setL_lists, ← h2]
    exact List.set_getElem_self h1)
  show { w with lists := (setL w j (some l)).lists } = w
  rw [h]

/-- The entries of a list moved to a block of `S` bytes. -/
theorem Table.grow_arr (T : Table N P H M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l))
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr q) (R : Regrown M (N.lst j.val) q S M1)
    (hS : 8 * l.entries.val.length ≤ S) :
    (Mem.store (.obj (N.lst j.val) 0) (Ptr.obj M.blocks.size 0)).run M1 =
        .ok ((), wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) ∧
      Mid [] (fun r => r = .lst j.val ∨ r = .arr j.val) N M (N.add M.blocks.size (.arr j.val))
        (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) ∧
      Table (N.add M.blocks.size (.arr j.val)) P H (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) w ∧
      FieldIs (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (.obj (N.lst j.val) 0) (0 : Nat) Ptr
        (.obj M.blocks.size 0) ∧
      (blockOf (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) M.blocks.size).data.size = S := by
  obtain ⟨hr, hL, hcl, hel⟩ := T.lst _ _ hj
  have hlt := T.heap.lt hr
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hq : q = .null ∨ ∃ a, q = .obj a 0 ∧ N.role a = some (.arr j.val) := by
    rcases hL.entries with ⟨g, -⟩ | ⟨a, g, ga, -⟩
    · exact .inl (Tree.fieldIs_inj hf g)
    · exact .inr ⟨a, Tree.fieldIs_inj hf g, ga⟩
  have hb1 : M1.blocks[N.lst j.val]? = M.blocks[N.lst j.val]? := R.other hq hr (by simp) hlt
  have hrole : ∀ i r, N.role i = some r → (N.add M.blocks.size (.arr j.val)).role i = some r := fun i r hi =>
    (Names.add_old (Nat.ne_of_lt (T.heap.lt hi))).trans hi
  have hh1 := T.heap.regrown hr R (ra := .arr j.val) (fun N' h1 h2 h3 => by show _ = _; rw [h2]) trivial
  have hown : Own M1 (N.lst j.val) := (hL.own T.heap hr).same hb1
  have hroom : 48 ≤ (blockOf M1 (N.lst j.val)).data.size := by rw [blockOf_local hb1]; exact hL.room
  have hs : (CVal.encode (Ptr.obj M.blocks.size 0)).size = CVal.size Ptr := (plain_obj _).size
  have hnew := field_wr hown (k := 0) (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_obj M.blocks.size)
  obtain ⟨B, hB, hBl, hg, hBp, hsz⟩ := R.new
  have hne : M.blocks.size ≠ N.lst j.val := by omega
  have hB2 : (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))).blocks[M.blocks.size]? = some B :=
    (Tree.wr_other M1 _ _ hne).trans hB
  refine ⟨store_field hown (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_obj _), R.mid T.heap hr hq _ _, ?_, hnew,
    by rw [blockOf_eq hB2]; exact hsz⟩
  have hT := T.set_lst (M2 := wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (N' := N.add M.blocks.size (.arr j.val)) (H' := H) (l' := l) hj (hh1.wr _ _ _) (fun i r hi => ?_) hrole rfl rfl
    (fun i r hi h1 h2 _ => ?_) (fun _ _ => rfl) ?_ hcl hel
  · rwa [setL_self hj] at hT
  · by_cases e : i = M.blocks.size
    · subst e; rw [Names.add_new] at hi; cases hi; exact hjl
    · rw [Names.add_old e] at hi; exact T.within i r hi
  · rw [Tree.wr_other M1 _ _ (ne_of_role hi hr h1)]
    exact R.other hq hi h2 (T.heap.lt hi)
  · have hf1 : ∀ {α : Type} [CVal α] (c : Nat) (x : α), FieldIs M (.obj (N.lst j.val) 0) (c : Int) α x → 8 ≤ c →
        FieldIs (wr M1 (N.lst j.val) (0 : Nat) (CVal.encode (Ptr.obj M.blocks.size 0))) (.obj (N.lst j.val) 0) (c : Int) α x :=
      fun c x h h3 => field_apart hs (Tree.fieldIs_local hb1 h) (.inr (by simpa [CVal.size] using h3))
    constructor
    case alive => exact (wr_alive ..).mpr ((SameB.of_eq hb1).alive hL.alive)
    case room => show 48 ≤ (blockOf (wr _ _ _ _) (N.lst j.val)).data.size; rw [wr_size_block _ _ _ _ _ hown.lt]; exact hroom
    case entries =>
      refine .inr ⟨_, hnew, Names.add_new, ⟨B, hB2, hBl⟩, by rw [blockOf_eq hB2, hsz]; exact hS, fun i x hx hn => ?_⟩
      rcases hL.entries with ⟨-, g⟩ | ⟨a, g, ga, gal, groom, gc⟩
      · rw [g] at hx; cases hx
      have hi := (List.getElem?_eq_some_iff.mp hx).1
      exact Tree.fieldIs_wr_apart (R.held a _ _ _ (Tree.fieldIs_inj hf g) (by simp only [CVal.size]; omega) (gc i x hx hn)) (.inl (Ne.symm hne))
    case num =>
      obtain ⟨n, g1, g2⟩ := hL.num
      exact ⟨n, hf1 8 _ g1 (by decide), g2⟩
    case current => exact hf1 16 _ hL.current (by decide)
    case replaced => exact hf1 24 _ hL.replaced (by decide)
    case completed => exact hf1 25 _ hL.completed (by decide)
    case started => exact hf1 26 _ hL.started (by decide)
    case dir =>
      have h' : StrF (N.add M.blocks.size (.arr j.val)) M1 (N.lst j.val) 32 (.dir j.val) l.playlist_dir := hL.dir.keep (R := fun x => x = .dir j.val)
        ⟨fun i x hi _ => hrole i x hi, fun i x hi e => .of_eq (R.other hq hi (by rw [e]; simp) (T.heap.lt hi))⟩ T.heap (.of_eq hb1) rfl
      exact h'.apart hs (by rw [hrole _ _ hr]; simp) (.inr (by decide))
    case ids => exact hf1 40 _ hL.ids (by decide)

/-! ## The places of an array -/

/-- What a write in the array of a list leaves of the list, all but its
entries. -/
theorem LstAt.wr_arr {K : Nat → Prop} {j a : Nat} {l l' : Lst} (h : LstAt N K M j l) (hr : N.role (N.lst j) = some (.lst j))
    (ha : N.role a = some (.arr j)) (o : Int) (bs : Array MByte) (he : l' = { l with entries := l'.entries }) (hn : l'.entries.val.length = l.entries.val.length)
    (hf : FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr (.obj a 0)) {K' : Nat → Prop} (hA : ArrAt N K' (wr M a o bs) j a l'.entries.val) :
    LstAt N K' (wr M a o bs) j l' := by
  have hb : (wr M a o bs).blocks[N.lst j]? = M.blocks[N.lst j]? := Tree.wr_other M o bs (ne_of_role hr ha (by simp))
  have hsb : SameB M (wr M a o bs) (N.lst j) := .of_eq hb
  rw [he]
  constructor
  case alive => exact hsb.alive h.alive
  case room => rw [hsb.size h.alive]; exact h.room
  case entries => exact .inr ⟨a, hsb.field hf, hA⟩
  case num =>
    obtain ⟨n, g1, g2⟩ := h.num
    exact ⟨n, hsb.field g1, g2.trans (by rw [hn])⟩
  case current => exact hsb.field h.current
  case replaced => exact hsb.field h.replaced
  case completed => exact hsb.field h.completed
  case started => exact hsb.field h.started
  case dir =>
    cases hd : l.playlist_dir with
    | none => have := h.dir; rw [hd] at this; exact hsb.field this
    | some s =>
      have := h.dir
      rw [hd] at this
      obtain ⟨d, h1, h2, h3, h4⟩ := this
      have hd : (wr M a o bs).blocks[d]? = M.blocks[d]? := Tree.wr_other M _ _ (ne_of_role h2 ha (by simp))
      exact ⟨d, hsb.field h1, h2, fun h => (wr_alive ..).mpr (h3 h), fun h => region_at_block hd (h4 ((wr_alive ..).mp h))⟩
  case ids => exact hsb.field h.ids

/-- A list whose array and then whose count are written. -/
theorem LstAt.rearr {K K' : Nat → Prop} {j a : Nat} {l : Lst} (h : LstAt N K M j l) (hr : N.role (N.lst j) = some (.lst j))
    (ha : N.role a = some (.arr j)) (o : Int) (bs : Array MByte) {es : Aeneas.Std.alloc.vec.Vec EntryPtr} {n' : I32} (hn : n'.toInt = es.val.length)
    (ho : Own M (N.lst j)) (hf : FieldIs M (.obj (N.lst j) 0) (0 : Nat) Ptr (.obj a 0)) (hA : ArrAt N K' (wr M a o bs) j a es.val) :
    LstAt N K' (wr (wr M a o bs) (N.lst j) (8 : Nat) (CVal.encode n')) j { l with entries := es } := by
  have hb : (wr M a o bs).blocks[N.lst j]? = M.blocks[N.lst j]? := Tree.wr_other M o bs (ne_of_role hr ha (by simp))
  have hsb : SameB M (wr M a o bs) (N.lst j) := .of_eq hb
  have ho1 : Own (wr M a o bs) (N.lst j) := ho.same hb
  have hroom : 48 ≤ (blockOf (wr M a o bs) (N.lst j)).data.size := by rw [hsb.size h.alive]; exact h.room
  have hs := (plain_i32 n').size
  constructor
  case alive => exact (wr_alive ..).mpr (hsb.alive h.alive)
  case room => rw [wr_size_block _ _ _ _ _ ho1.lt]; exact hroom
  case entries => exact .inr ⟨a, field_apart hs (hsb.field hf) (by decide), hA.apart (by rw [hr]; simp)⟩
  case num => exact ⟨n', field_wr ho1 (Nat.le_trans (by decide) hroom) (.inr (by decide)) (plain_i32 n'), hn⟩
  case current => exact field_apart hs (hsb.field h.current) (by decide)
  case replaced => exact field_apart hs (hsb.field h.replaced) (by decide)
  case completed => exact field_apart hs (hsb.field h.completed) (by decide)
  case started => exact field_apart hs (hsb.field h.started) (by decide)
  case dir =>
    refine StrF.apart hs ?_ (by rw [hr]; simp) (by decide)
    cases hd : l.playlist_dir with
    | none => have := h.dir; rw [hd] at this; exact hsb.field this
    | some s =>
      have := h.dir
      rw [hd] at this
      obtain ⟨d, h1, h2, h3, h4⟩ := this
      have hd : (wr M a o bs).blocks[d]? = M.blocks[d]? := Tree.wr_other M _ _ (ne_of_role h2 ha (by simp))
      exact ⟨d, hsb.field h1, h2, fun h => (wr_alive ..).mpr (h3 h), fun h => region_at_block hd (h4 ((wr_alive ..).mp h))⟩
  case ids => exact field_apart hs (hsb.field h.ids) (by decide)

/-- `memmove` of `c` pointers in an array, from the place `s` to the place
`d`, and each place after it. -/
theorem move_run {a s d c : Nat} (ho : Own M a) (hs : 8 * (s + c) ≤ (blockOf M a).data.size) (hd : 8 * (d + c) ≤ (blockOf M a).data.size)
    {n : U64} (hn : n.toNat = 8 * c) :
    (Libc.memmove (.obj a ((8 * d : Nat) : Int)) (.obj a ((8 * s : Nat) : Int)) n).run M =
      .ok (.obj a ((8 * d : Nat) : Int), wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) ∧
    (∀ (i : Nat) (p : Ptr), i < c → FieldIs M (.obj a 0) ((8 * (s + i) : Nat) : Int) Ptr p →
      FieldIs (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) (.obj a 0) ((8 * (d + i) : Nat) : Int) Ptr p) ∧
    ∀ (i : Nat) (p : Ptr), i < d ∨ d + c ≤ i → FieldIs M (.obj a 0) ((8 * i : Nat) : Int) Ptr p →
      FieldIs (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) (.obj a 0) ((8 * i : Nat) : Int) Ptr p := by
  have h1 : AccessOk M a ((8 * d : Nat) : Int) (8 * c) 8 true := ho.access (by omega) (.inr ⟨by omega, by decide⟩) true
  have h1' : AccessOk M a ((8 * d : Nat) : Int) (8 * c) 1 true := ho.access (by omega) (.inl (by omega)) true
  have h2 : AccessOk M a ((8 * s : Nat) : Int) (8 * c) 1 false := ho.access (by omega) (.inl (by omega)) false
  have hsz := size_bytesAt h2
  refine ⟨?_, fun i p hi hp => ?_, fun i p hi hp => ?_⟩
  · rw [s_memmove' (by rw [hn]; exact h1') (by rw [hn]; exact h2), hn]
    unfold wr
    rw [ite_eq_left (by omega)]
  · have hp' : FieldIs M (.obj a ((8 * s : Nat) : Int)) ((8 * i : Nat) : Int) Ptr p := by
      obtain ⟨blk, k1, k2, k3, k4, k5, k6⟩ := Tree.fieldIs_blk.mp hp
      have e : ((8 * s : Nat) : Int) + ((8 * i : Nat) : Int) = (0 : Int) + ((8 * (s + i) : Nat) : Int) := by push_cast; omega
      exact Tree.fieldIs_blk.mpr ⟨blk, k1, k2, by rw [e]; exact k3, by rw [e]; exact k4, by rw [e]; exact k5, by rw [e]; exact k6⟩
    have := Tree.fieldIs_wr_copy hp' h1 h2 (by omega) (by simp only [CVal.size]; omega) (.inr ⟨by decide, by decide, by simp only [CVal.align]; omega⟩)
    have := field_shift this
    rwa [show 8 * d + 8 * i = 8 * (d + i) by omega] at this
  · exact Tree.fieldIs_wr_apart hp (.inr (by rw [hsz]; simp only [CVal.size]; omega))

/-- The holes of list `j` alone are `K`. -/
def Holes (H : Nat → Nat → Prop) (j : Nat) (K : Nat → Prop) (i k : Nat) : Prop := if i = j then K k else H i k

theorem holes_self {j : Nat} {K : Nat → Prop} : Holes H j K j = K := by funext k; simp [Holes]
theorem holes_ne {i j : Nat} {K : Nat → Prop} (h : i ≠ j) : Holes H j K i = H i := by funext k; simp [Holes, h]

/-- The pointers of a list moved in its array, and the count written: a new
list `es` of which the places `K` hold nothing yet. -/
theorem Table.move_arr (T : Table N P H M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {a : Nat}
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0)) {s d c : Nat}
    (hs : 8 * (s + c) ≤ (blockOf M a).data.size) (hd : 8 * (d + c) ≤ (blockOf M a).data.size) {n : U64} (hn : n.toNat = 8 * c)
    {es : Aeneas.Std.alloc.vec.Vec EntryPtr} {n' : I32} (hn' : n'.toInt = es.val.length) (hroom : 8 * es.val.length ≤ (blockOf M a).data.size)
    (hes : ∀ e ∈ es.val, e.id.val < w.entries.val.length) {K : Nat → Prop}
    (hK : ∀ i e, es.val[i]? = some e → ¬ K i → (∃ k, k < c ∧ i = d + k ∧ l.entries.val[s + k]? = some e ∧ ¬ H j.val (s + k)) ∨
      ((i < d ∨ d + c ≤ i) ∧ l.entries.val[i]? = some e ∧ ¬ H j.val i)) :
    ∃ M1, (Libc.memmove (.obj a ((8 * d : Nat) : Int)) (.obj a ((8 * s : Nat) : Int)) n).run M = .ok (.obj a ((8 * d : Nat) : Int), M1) ∧
      LstAt N (fun _ => True) M1 j.val l ∧ (Mem.store (.obj (N.lst j.val) ((8 : Nat) : Int)) n').run M1 = .ok ((), wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
      Mid [] (fun r => r = .lst j.val ∨ r = .arr j.val) N M N (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) ∧
      Table N P (Holes H j.val K) (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) (setL w j (some { l with entries := es })) ∧
      FieldIs (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0) ∧
      (blockOf (wr M1 (N.lst j.val) (8 : Nat) (CVal.encode n')) a).data.size = (blockOf M a).data.size := by
  obtain ⟨hr, hL, hcl, hel⟩ := T.lst _ _ hj
  have hA : ArrAt N (H j.val) M j.val a l.entries.val := by
    rcases hL.entries with ⟨g, -⟩ | ⟨b, g, gb⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact gb
  obtain ⟨ga, gal, gsz, gc⟩ := hA
  obtain ⟨hrun, hmov, hkeep⟩ := move_run (T.heap.own ga gal) hs hd hn
  have hne := ne_of_role hr ga (by simp)
  have hb : (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))).blocks[N.lst j.val]? = M.blocks[N.lst j.val]? := Tree.wr_other M _ _ hne
  have hL1 : LstAt N (fun _ => True) (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) j.val l :=
    hL.wr_arr hr ga _ _ rfl rfl hf ⟨ga, (wr_alive ..).mpr gal, by rw [wr_size_block _ _ _ _ _ gal.lt]; exact gsz, fun _ _ _ h => (h trivial).elim⟩
  have ho := hL.own T.heap hr
  have hA2 : ArrAt N K (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) j.val a es.val := by
    refine ⟨ga, (wr_alive ..).mpr gal, by rw [wr_size_block _ _ _ _ _ gal.lt]; exact hroom, fun i e hi hk => ?_⟩
    rcases hK i e hi hk with ⟨k, h1, rfl, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact hmov k _ h1 (gc _ e h3 h4)
    · exact hkeep i _ h1 (gc _ e h2 h3)
  have hL2 := hL.rearr hr ga _ _ hn' ho hf hA2
  have hMid : Mid [] (fun r => r = .lst j.val ∨ r = .arr j.val) N M N (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) := mid_wr ga _ _ (.inr rfl)
  have hH : Heap N (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) := T.heap.wr _ _ _
  have hsz : (blockOf (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))) a).data.size = (blockOf M a).data.size := wr_size_block _ _ _ _ _ gal.lt
  have hsz1 : a < (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))).blocks.size := by rw [wr_size]; exact gal.lt
  have hoth : ∀ i, i ≠ a → (wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c))).blocks[i]? = M.blocks[i]? := fun i h => Tree.wr_other M _ _ h
  generalize wr M a ((8 * d : Nat) : Int) (bytesAt M a ((8 * s : Nat) : Int) (8 * c)) = M1 at *
  have ho1 : Own M1 (N.lst j.val) := ho.same hb
  refine ⟨M1, hrun, hL1, store_field ho1 (Nat.le_trans (by decide) hL1.room) (.inr (by decide)) (plain_i32 n'),
    hMid.trans (mid_wr hr _ _ (.inl rfl)) (fun i r h => T.heap.lt h) fun _ _ _ _ h => h, ?_,
    field_apart (plain_i32 n').size (Tree.fieldIs_local hb hf) (by decide), ?_⟩
  · refine T.set_lst hj (hH.wr _ _ _) T.within (fun _ _ h => h) rfl rfl (fun i r hi h1 h2 _ => ?_) (fun i hi => holes_ne hi)
      (by rw [holes_self]; exact hL2) hcl hes
    rw [Tree.wr_other _ _ _ (ne_of_role hi hr h1)]
    exact hoth i (ne_of_role hi ga h2)
  · rw [wr_size_block _ _ _ _ _ hsz1, hsz]

/-- A place of a list's array written with the entry the list has there. -/
theorem Table.fill (T : Table N P H M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {a : Nat}
    (hf : FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0)) {i : Nat} (hi : i < l.entries.val.length) :
    (Ptr.add (.obj a 0) 8 (i : Int)).run M = .ok (.obj a ((8 * i : Nat) : Int), M) ∧
    ∃ M1, (Mem.store (.obj a ((8 * i : Nat) : Int)) (Ptr.obj (N.ent l.entries.val[i].id.val) 0)).run M = .ok ((), M1) ∧
      Mid [] (fun r => r = .arr j.val) N M N M1 ∧ Table N P (Holes H j.val fun k => H j.val k ∧ k ≠ i) M1 w ∧
      FieldIs M1 (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0) := by
  obtain ⟨hr, hL, hcl, hel⟩ := T.lst _ _ hj
  have hA : ArrAt N (H j.val) M j.val a l.entries.val := by
    rcases hL.entries with ⟨g, -⟩ | ⟨b, g, gb⟩
    · cases Tree.fieldIs_inj hf g
    · cases Tree.fieldIs_inj hf g; exact gb
  obtain ⟨ga, gal, gsz, gc⟩ := hA
  have ho := T.heap.own ga gal
  have hne := ne_of_role hr ga (by simp)
  have hk : 8 * i + CVal.size Ptr ≤ (blockOf M a).data.size := by simp only [CVal.size]; omega
  have hal : CVal.align Ptr ≤ 1 ∨ (8 * i % CVal.align Ptr = 0 ∧ 16 % CVal.align Ptr = 0) := .inr ⟨by simp only [CVal.align]; omega, by decide⟩
  have hv := plain_obj (N.ent l.entries.val[i].id.val)
  have hs := hv.size
  refine ⟨?_, _, store_field ho hk hal hv, mid_wr ga _ _ rfl, ?_, Tree.fieldIs_local (Tree.wr_other M _ _ hne) hf⟩
  · obtain ⟨blk, hb, hl⟩ := gal
    rw [blockOf_eq hb] at gsz
    rw [run_add hb hl (by omega) (by omega)]
    congr 3
    omega
  · have hT := T.set_lst (M2 := wr M a (8 * i : Nat) (CVal.encode (Ptr.obj (N.ent l.entries.val[i].id.val) 0)))
      (H' := Holes H j.val fun k => H j.val k ∧ k ≠ i) (l' := l) hj (T.heap.wr _ _ _) T.within (fun _ _ h => h) rfl rfl
      (fun i r hi h1 h2 _ => Tree.wr_other _ _ _ (ne_of_role hi ga h2)) (fun i hi => holes_ne hi) (by
        rw [holes_self]
        refine hL.wr_arr hr ga _ _ rfl rfl hf ⟨ga, (wr_alive ..).mpr gal, by rw [wr_size_block _ _ _ _ _ gal.lt]; exact gsz, fun k e hk' hn => ?_⟩
        by_cases e0 : k = i
        · subst e0
          rw [List.getElem?_eq_getElem hi] at hk'
          cases hk'
          exact field_wr ho hk hal hv
        · exact field_apart hs (gc k e hk' fun h => hn ⟨h, e0⟩) (by simp only [CVal.size]; omega)) hcl hel
    rwa [setL_self hj] at hT

theorem Table.holes (T : Table N P H M w) (h : ∀ i k, H i k → H' i k) : Table N P H' M w := by
  refine ⟨T.heap, T.within, T.ent, fun j ol hj => ?_⟩
  obtain ⟨h1, h2⟩ := T.lst j ol hj
  refine ⟨h1, ?_⟩
  cases ol with
  | none => exact h2
  | some l =>
    obtain ⟨hL, h3, h4⟩ := h2
    refine ⟨?_, h3, h4⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hL
    refine ⟨g1, g2, ?_, g4, g5, g6, g7, g8, g9, g10⟩
    rcases g3 with g | ⟨a, g, k1, k2, k3, k4⟩
    · exact .inl g
    · exact .inr ⟨a, g, k1, k2, k3, fun i x hx hn => k4 i x hx fun e => hn (h _ _ e)⟩
end
end Equiv.Playlist
