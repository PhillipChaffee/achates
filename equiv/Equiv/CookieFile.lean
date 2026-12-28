import Equiv.Cookies

/-!
# The file `load_cookies_from` reads

`stream_read_file2` opens a stream, reads all of it into an allocation under
the caller's `talloc_ctx`, and frees the stream. Its theorem says so, and
that a stream may have left memory of the world's. This module has the state
of `load_cookies_from` from there to the first line: the file's bytes in one
allocation (`FileLeft`), which the function then appends a NUL to.
`StreamEquiv/CookieRead.lean` takes `FileLeft` from the theorem.
-/

namespace Equiv
open Achates

/-- A call at `M` that left `M'` changed no block, and made only memory of the
world's (`WorldOwn`) that lives. -/
structure OwnLeft (M M' : Mem) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  old : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?
  past : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → WorldOwn blk

/-- As `OwnLeft`, and an allocation under `par`, the block `d`, which holds
the bytes `v` and a NUL. -/
structure FileLeft (par : Option Nat) (M M' : Mem) (d : Nat) (v : List Aeneas.Std.U8) : Prop where
  size : M.blocks.size ≤ M'.blocks.size
  old : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]?
  past : ∀ i blk, M.blocks.size ≤ i → M'.blocks[i]? = some blk → blk.live = true → i = d ∨ WorldOwn blk
  lo : M.blocks.size ≤ d
  own : ∃ blk, M'.blocks[d]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧
    blk.readonly = false ∧ blk.parent = par ∧ blk.data.size = v.length + 1
  text : Region M' (.obj d 0) (v ++ [⟨0⟩])

/-- A block that is the world's own where it is live. -/
def OwnIf (blk : Block) : Prop := blk.live = true → WorldOwn blk

/-- A block a function leaves its caller: where it is live, the world's own,
or a talloc allocation under `par` with no destructor. -/
def KinOr (par : Option Nat) (blk : Block) : Prop :=
  blk.live = true → WorldOwn blk ∨ blk.kind = .talloc ∧ blk.parent = par ∧ blk.dtor = none

section
variable {par : Option Nat} {m M M' : Mem} {n j : Nat} {q q' : Ptr} {fr : List Slot} {ctx : Ptr}
  {v w : List Aeneas.Std.U8}

theorem kinOr_dead (blk : Block) (h : blk.live = false) : KinOr par blk := fun hl => by
  rw [h] at hl
  cases hl

/-- `Filling`, where the world may have made memory of its own, and no
allocation of the function's has a destructor. -/
structure FileFilled (par : Option Nat) (m : Mem) (n : Nat) (q : Ptr) (v : List Aeneas.Std.U8) (M : Mem) : Prop where
  world : World (KinOr par) m n M
  buf : TaBuf M q v
  fits : TaFits M q v.length
  past : ∀ b, parentOf q = some b → m.blocks.size + n ≤ b

theorem FileFilled.modify (h : FileFilled par m n q v M) (hj : j < n)
    (f : Block → Block) : FileFilled par m n q v { M with blocks := M.blocks.modify (m.blocks.size + j) f } := by
  have hq : ∀ b, parentOf q = some b →
      (M.blocks.modify (m.blocks.size + j) f)[b]? = M.blocks[b]? := fun b hb => by
    have := h.past b hb
    rw [Array.getElem?_modify, if_neg (by omega)]
  exact ⟨h.world.modify hj f, taBuf_at hq h.buf, taFits_at hq h.fits, h.past⟩

instance : Quiet (FileFilled par m n q v) m :=
  ⟨fun h => Nat.le_trans (Nat.le_add_right _ _) h.world.size, fun h => h.world.old, fun h hU =>
    ⟨h.world.trans hU, taBuf_same (sameOld_of_unchanged hU) h.buf,
      taFits_same (sameOld_of_unchanged hU) h.buf h.fits, h.past⟩⟩

/-- The state of a function with `n` locals once `stream_read_file2` found no
file. -/
theorem St.file_none (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n) (hR : OwnLeft M M') :
    St (World OwnIf m n) m.blocks.size fr M' := by
  have hsz := hS.world.size
  refine ⟨⟨by have := hR.size; omega, fun i hi => (hR.old i (by omega)).trans (hS.world.old i hi), fun i b hi hb hl => ?_,
    fun b h hl => by rw [h] at hl; cases hl⟩, fun j s hj => ?_, fun M1 j f hj _ hW => hW.modify (hn ▸ hj) f⟩
  · by_cases h : i < M.blocks.size
    · rw [hS.world.past i b hi ((hR.old i h).symm.trans hb)] at hl
      cases hl
    · exact hR.past i b (by omega) hb hl
  · obtain ⟨b, hb, hs⟩ := hS.slots j s hj
    exact ⟨b, (hR.old _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hs⟩

/-- The state once it gave a file: the allocation is a buffer the function
may append to. -/
theorem St.file_read {d : Nat} (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n)
    (hR : FileLeft par M M' d v) : St (FileFilled par m n (.obj d 0) v) m.blocks.size fr M' := by
  obtain ⟨h1, h2, h3, h4, ⟨blk, h6, h7, h8, h9, h10, h12, h13⟩, h14⟩ := hR
  have hsz := hS.world.size
  refine ⟨⟨⟨by omega, fun i hi => (h2 i (by omega)).trans (hS.world.old i hi), fun i b hi hb hl => ?_,
    kinOr_dead⟩, .inr ⟨⟨d, blk, rfl, h6, h7, h8, h10⟩, ?_⟩, ?_, fun b hb => ?_⟩, fun j s hj => ?_,
    fun M1 j f hj _ hW => hW.modify (hn ▸ hj) f⟩
  · by_cases h : i < M.blocks.size
    · rw [hS.world.past i b hi ((h2 i h).symm.trans hb)] at hl
      cases hl
    · rcases h3 i b (by omega) hb hl with rfl | h
      · cases h6.symm.trans hb
        exact .inr ⟨h8, h12, h9⟩
      · exact .inl h
  · exact Printf.region_prefix h14
  · rintro b blk' hq hb
    cases hq
    cases h6.symm.trans hb
    rw [h13]
    omega
  · cases hb
    omega
  · obtain ⟨b, hb, hs⟩ := hS.slots j s hj
    exact ⟨b, (h2 _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hs⟩

/-- The world after a call that grew the buffer of the function's local `j`. -/
theorem FileFilled.grow (h : FileFilled par m n q v M) (hj : j < n) (hm : ParentsIn m)
    (hG : TaGrown M M' (.obj (m.blocks.size + j) 0) q) (hQ : TaFresh M q q')
    (hB : TaBuf M' q' w) (hF : TaFits M' q' w.length)
    (hK : KinStep par (m.blocks.size + n) M M') : FileFilled par m n q' w M' := by
  have hsz := h.world.size
  have hlive : ∀ i, i < m.blocks.size + n → LiveAt M i → LiveAt M' i := by
    rintro c hc ⟨blk0, hb0, hl0⟩
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
    obtain ⟨blk', hb', l, -⟩ := hG.2.1 c hlt fun hq => by have := h.past c hq; omega
    exact ⟨blk', hb', l.trans hl0⟩
  refine ⟨⟨Nat.le_trans hsz hG.1, fun i hi => ?_, fun i blk hi hb hl => ?_, h.world.dead⟩, hB, hF,
    fun b hb => ?_⟩
  · have hi' : i < M.blocks.size := by omega
    have hM : M.blocks[i]? = some M.blocks[i] := Array.getElem?_eq_getElem hi'
    have he : M.blocks[i] = m.blocks[i] := by
      have := h.world.old i hi
      rw [hM, Array.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    rw [← h.world.old i hi, hM]
    refine hG.same (l := m.blocks.size + n) hi'
      (fun hq => by have := h.past i hq; omega) (by omega) (fun hl c hc => ?_) h.past hsz
    rw [he] at hc hl
    have := hm i hi hl c hc
    omega
  · have hkin : blk.kind = .talloc → WorldOwn blk ∨ blk.kind = .talloc ∧ blk.parent = par ∧ blk.dtor = none := fun hk =>
      .inr ⟨hk, hK.kin hlive (fun i blk hi hb hl hk => ((h.world.past i blk hi hb hl).resolve_left fun hw => by
          rw [hw.1.1] at hk; cases hk).2.1) i blk hi hb hl hk,
        hK.plain hlive (fun i blk hi hb hl => (h.world.past i blk hi hb hl).elim (·.1.2.2) (·.2.2)) i blk hi hb hl⟩
    by_cases hc : i < M.blocks.size ∧ parentOf q ≠ some i
    · obtain ⟨p, hb', hp⟩ := hG.other hc.1 hc.2 (by omega)
      have hget := Array.getElem?_eq_getElem hc.1
      rw [hb'] at hb
      obtain rfl := Option.some.inj hb
      rcases h.world.past i _ hi hget hl with hw | hw
      · refine .inl ⟨hw.1, ?_⟩
        rcases hp with hp | ⟨hs, hp, -⟩ | ⟨c, hp, -⟩
        · exact hp.trans hw.2
        · rw [← hp, hw.2] at hs
          cases hs
        · rw [hw.2] at hp
          cases hp
      · exact hkin hw.1
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
      refine hkin (hG.2.2 i hlt ?_ hl)
      by_cases hlt' : i < M.blocks.size
      · exact .inr (Decidable.byContradiction fun hne => hc ⟨hlt', hne⟩)
      · exact .inl (by omega)
  · rcases hQ with rfl | hQ
    · exact h.past b hb
    · cases q' with
      | obj b' o =>
        cases hb
        have := hQ _ o rfl
        omega
      | _ => cases hb

/-- `St.grow` with `FileFilled`. -/
theorem St.grow_filled {p0 : Option Ptr} {n0 : Option U64}
    (hS : St (FileFilled par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS p0 n0)) (hL : Loose fr) (hm : ParentsIn m)
    (hG : TaGrown M M' (.obj (m.blocks.size + j) 0) q)
    (hB : TaBstr M' (.obj (m.blocks.size + j) 0) q' w) (hF : TaFits M' q' w.length)
    (hQ : TaFresh M q q') (hK : KinStep par (m.blocks.size + n) M M') :
    St (FileFilled par m n q' w) m.blocks.size
      (fr.set j (bstrS (some q') (some (UInt.ofNat 64 w.length)))) M' := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have hsz := hS.world.world.size
  have hlocal : ∀ i, i < n → m.blocks.size + i < M.blocks.size ∧
      parentOf q ≠ some (m.blocks.size + i) := fun i hi =>
    ⟨by omega, fun h => by have := hS.world.past _ h; omega⟩
  refine ⟨hS.world.grow (by omega) hm hG hQ hB.2.2.2.1 hF hK, fun i s hi => ?_,
    fun M1 i f hi _ hW => hW.modify (by simpa [hn] using hi) f⟩
  rw [List.getElem?_set] at hi
  by_cases h : j = i
  · subst h
    rw [if_pos rfl, if_pos hjn] at hi
    cases hi
    obtain ⟨blk, hb, hl, hro, hal, hsz', -⟩ := hS.slots _ _ hj
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', l, r, a, -, -, d, -⟩ :=
      hG.2.1 _ (hlocal j (by omega)).1 (hlocal j (by omega)).2
    obtain ⟨_, _, blk1, he, hb1, -, -, -, -, -, -, -, hp, hlen, -⟩ := hB.elim
    cases he
    obtain rfl : blk' = blk1 := Option.some.inj (hb'.symm.trans hb1)
    refine ⟨blk', hb', l.trans hl, r.trans hro, a.trans hal, d.trans hsz', fun x hx => ?_,
      fun x hx => ?_⟩
    · cases hx
      exact hp
    · cases hx
      exact hlen
  · rw [if_neg h] at hi
    obtain ⟨blk, hb, hs⟩ := hS.slots i s hi
    have hin : i < n := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      omega
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨p, hb', -⟩ := hG.other (hlocal i hin).1 (hlocal i hin).2 (by omega)
    exact ⟨_, hb', hL s (List.mem_of_getElem? hi) _ p hs⟩

/-- `St.taBstr` with `FileFilled`. -/
theorem St.file_bstr (hS : St (FileFilled par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS (some q) (some (UInt.ofNat 64 v.length)))) :
    TaBstr M (.obj (m.blocks.size + j) 0) q v := by
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨blk, hb, -, -, -, -, hp, hl⟩ := hS.slots _ _ hj
  refine taBstr_of (hS.access hj (Int.le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩)) ?_ ?_ hS.world.buf ?_
  · rw [blockOf_eq hb]
    exact hp q rfl
  · rw [blockOf_eq hb]
    exact hl _ rfl
  · intro b o b' o' h1 h2
    cases h1
    have := hS.world.past b' (by rw [h2]; rfl)
    omega

/-- `St.taApart` with `FileFilled`. -/
theorem St.file_apart (hS : St (FileFilled par m n q v) m.blocks.size fr M) {a : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m a s) : TaApart (.obj (m.blocks.size + j) 0) q a := by
  refine ⟨h.other_local, ?_⟩
  obtain ⟨-, p, hp, -, b, o, blk, rfl, hb, -⟩ := h
  intro b1 o1 b2 o2 h1 h2
  rw [hp] at h2
  cases h2
  have := hS.world.past b1 (by rw [h1]; rfl)
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

/-- The state of `load_cookies_from` before its first line: the buffer it
filled is the file's bytes and a NUL. -/
theorem St.cut_file (hS : St (FileFilled par m n q (v ++ [⟨0⟩])) m.blocks.size fr M)
    (hn : fr.length = n) :
    ∃ d, q = .obj d 0 ∧ St (Cookies.Loaded par m n d v .null []) m.blocks.size fr M := by
  rcases hS.world.buf with ⟨-, h⟩ | ⟨⟨d, blk, rfl, hb, -⟩, hr⟩
  · simp at h
  · have hd := (Array.getElem?_eq_some_iff.mp hb).1
    exact ⟨d, rfl, ⟨⟨Nat.le_refl _, hS.world.past d rfl, hd, hS.world.world.old, hr, rfl, fun i b h1 h2 hb hl =>
      (hS.world.world.past i b h1 hb hl).imp id fun ⟨g1, g2, g3⟩ => ⟨g1, g3, .inl g2⟩⟩,
      hS.slots, fun M1 j f hj _ hW => Cookies.Loaded.modify hW (hn ▸ hj) f⟩⟩

/-- The end of a function that made nothing: its locals go, and what is left
is the world's own. -/
theorem St.left_worlds {α γ : Type} {R : α → Mem → γ → Prop} {ps : List Ptr} {a : α}
    {r : Aeneas.Std.Result γ} {y : γ} (hS : St (World OwnIf m n) m.blocks.size fr M)
    (hps : ps = localsOf m.blocks.size n) (hr : r = .ok y) (h : ∀ M', OwnLeft m M' → R a M' y) : Left ps R a M r := by
  subst hps
  obtain ⟨M', hrun, hsz, hget⟩ := run_popFrame M m.blocks.size n
  have hW := hS.world
  have h1 := hW.size
  refine ⟨y, hr, M', hrun, h M' ⟨by omega, fun i hi => ?_, fun i blk hi hb hl => ?_⟩⟩
  · rw [hget, if_neg (by omega), hW.old i hi]
  · by_cases e : i < m.blocks.size + n
    · rw [hget, if_pos (by omega)] at hb
      cases hM : M.blocks[i]? with
      | none => rw [hM] at hb; cases hb
      | some x => rw [hM] at hb; cases hb; cases hl
    · rw [hget, if_neg (by omega)] at hb
      exact hW.past i blk (by omega) hb hl

end

end Equiv

namespace Equiv.Cookies
open Aeneas Aeneas.Std Result rmpv_stream

/-- `"Loading cookie file: %s\n"`. -/
def kLoading : Slice U8 := (Array.make 24#usize [
  76#u8, 111#u8, 97#u8, 100#u8, 105#u8, 110#u8, 103#u8, 32#u8, 99#u8, 111#u8, 111#u8, 107#u8,
  105#u8, 101#u8, 32#u8, 102#u8, 105#u8, 108#u8, 101#u8, 58#u8, 32#u8, 37#u8, 115#u8, 10#u8]).to_slice

/-- `"Error reading\n"`. -/
def kUnread : Slice U8 := (Array.make 14#usize [
  69#u8, 114#u8, 114#u8, 111#u8, 114#u8, 32#u8, 114#u8, 101#u8, 97#u8, 100#u8, 105#u8, 110#u8,
  103#u8, 10#u8]).to_slice

/-- The flags the port reads the file with. -/
def fileFlags : Achates.I32 := ⟨BitVec.ofNat 32 68⟩

/-- The port once the file is read, or not. -/
def cutFile {H : Type} (inst : host.Host H) (log : msg.MpLog) (x : Option Text × H) :
    Result (alloc.vec.Vec Cookie × H) :=
  match x with
  | (none, h2) => Aeneas.Std.bind (inst.mp_msg h2 log (Equiv.i32 5) kUnread (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice)
      fun h3 => ok (alloc.vec.Vec.new Cookie, h3)
  | (some t, h2) => Aeneas.Std.bind (cookies.load_cookies_from_data_loop (alloc.vec.Vec.deref t) 0#usize (alloc.vec.Vec.new Cookie))
      fun v => ok (v, h2)

theorem cut_none {H : Type} (inst : host.Host H) (log : msg.MpLog) (h2 : H) :
    cutFile inst log (none, h2) = Aeneas.Std.bind (inst.mp_msg h2 log (Equiv.i32 5) kUnread
      (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice) fun h3 =>
        ok (alloc.vec.Vec.new Cookie, h3) := rfl

theorem cut_some {H : Type} (inst : host.Host H) (log : msg.MpLog) (h2 : H) (t : Text) :
    cutFile inst log (some t, h2) = Aeneas.Std.bind (cookies.load_cookies_from_data_loop
      (alloc.vec.Vec.deref t) 0#usize (alloc.vec.Vec.new Cookie)) fun v => ok (v, h2) := rfl

theorem flags_eq : Aeneas.Std.bind stream_h.STREAM_LOCAL_FS_ONLY (fun i => Aeneas.Std.bind (lift (~~~ i)) fun i1 =>
    Aeneas.Std.bind stream_h.STREAM_READ_FILE_FLAGS_DEFAULT fun i2 => lift (i2 &&& i1)) = ok (Equiv.i32 fileFlags) := by
  unfold stream_h.STREAM_READ_FILE_FLAGS_DEFAULT stream_h.STREAM_LOCAL_FS_ONLY stream_h.STREAM_ORIGIN_DIRECT
    stream_h.STREAM_READ stream_h.STREAM_LESS_NOISE
  rw [show (1#i32 <<< 5#i32 : Result I32) = ok 32#i32 from rfl, show (1#i32 <<< 2#i32 : Result I32) = ok 4#i32 from rfl,
    show (1#i32 <<< 6#i32 : Result I32) = ok 64#i32 from rfl]
  unfold lift
  simp only [Aeneas.Std.bind_ok]
  exact congrArg ok (by decide)

theorem load_eq {H : Type} (inst : host.Host H) (h : H) (g : global.MpvGlobal) (log : msg.MpLog)
    (s : Slice U8) : cookies.load_cookies_from inst h g log s =
      Aeneas.Std.bind (inst.mp_msg h log (Equiv.i32 5) kLoading
        (Array.make 1#usize [rmpv_misc.cprintf.CArg.Str (some s)]).to_slice) fun h1 =>
      Aeneas.Std.bind (stream.stream_read_file2 inst h1 s (Equiv.i32 fileFlags) g (Equiv.i32 1000000)) (cutFile inst log) := by
  rw [cookies.load_cookies_from.eq_def]
  have hf := flags_eq
  have hm : cookies.MAX_FILE_SIZE = Equiv.i32 1000000 := by
    unfold cookies.MAX_FILE_SIZE
    rfl
  have hv : msg.MSGL_V = Equiv.i32 5 := by
    unfold msg.MSGL_V
    rfl
  rw [hm, hv]
  obtain ⟨i, h1', hf⟩ := Equiv.bind_eq_ok hf
  obtain ⟨i1, h2, hf⟩ := Equiv.bind_eq_ok hf
  obtain ⟨i2, h3, hf⟩ := Equiv.bind_eq_ok hf
  unfold lift
  simp only [Aeneas.Std.bind_ok]
  refine LavfPort.step_congr _ fun h1 => ?_
  have hf' := Result.ok_injective hf
  have h2' := Result.ok_injective h2
  simp only [h1', h3, Aeneas.Std.bind_ok, h2', hf']
  refine LavfPort.step_congr _ fun ⟨data, h2⟩ => ?_
  cases data <;> rfl

/-- The NUL the C side appends to the file's bytes. -/
def kNul : Slice U8 := (Array.make 1#usize [0#u8]).to_slice

theorem nul_region {m : Achates.Mem} {p : Achates.Ptr} {s : Slice U8} (hs : s.val = [])
    (h : Equiv.IsCStr m p s) : Equiv.Region m p kNul.val := by
  unfold Equiv.IsCStr at h
  rw [hs] at h
  exact h

end Equiv.Cookies
