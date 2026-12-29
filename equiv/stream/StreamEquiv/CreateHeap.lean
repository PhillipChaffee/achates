import StreamEquiv.Backends
import Equiv.HeapBorn
import Equiv.MadeHost
import Equiv.CStrWorld
import StreamEquiv.CreatePort

/-!
# The struct that `stream_create_instance` fills

The allocation it starts from is all zeros (`zeroC`), and each store writes one
member (`St.stream_set`, `St.stream_flag`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A `struct stream` of zeros. -/
def zeroC : CStream where
  fill := .null
  write := .null
  seek := .null
  size := .null
  control := .null
  close := .null
  pos := 0
  eof := 0
  mode := 0
  origin := 0
  priv := .null
  url := .null
  path := .null
  effective := .null
  mime := .null
  server := .null
  demuxer := .null
  lavf := .null
  bits0 := 0
  bits1 := 0
  log := .null
  cancel := .null
  read := 0
  seeks := 0
  ask := 0
  start := 0
  cur := 0
  stop := 0
  mask := 0
  buffer := .null

/-- The struct once `stream_create_instance` has filled it. -/
def madeC (lp cq : Ptr) (ub pb : Nat) (md org ask : I32) (y0 y1 : UInt8) : CStream :=
  { zeroC with log := lp, cancel := cq, url := .obj ub 0, path := .obj pb 0, mode := md, origin := org, ask := ask, bits0 := y0, bits1 := y1 }

/-- `!args->sinfo` and `!!(flags & STREAM_ALLOW_PARTIAL_READ)`, in the struct. -/
theorem made_flags {q : Ptr} {a : stream_h.StreamOpenArgs} (h : q = .null ↔ a.sinfo = none) (f : Bool) (x y : I32)
    (hf : (SInt.band x y != 0) = f) :
    FlagsAre (UInt8.ofNat (setBitsNat (UInt8.ofNat (setBitsNat (0 : UInt8).toNat 1 1
        (if ((SInt.ofBool 32 (!(q != Ptr.null))) != 0) = true then 1 else 0))).toNat 0 1
      (if (SInt.band x y != 0) = true then 1 else 0))) [f, a.sinfo.isNone] := by
  have h0 : FlagsAre 0 [false, false] := fun s b hs => by
    match s, hs with
    | 0, hs | 1, hs => cases hs; rfl
  have h1 := flagsAre_set (s := 1) (v := if ((SInt.ofBool 32 (!(q != Ptr.null))) != 0) = true then 1 else 0)
    (f := a.sinfo.isNone) h0 (by decide) (by decide) (by
      cases hs : a.sinfo with
      | none => rw [h.2 hs]; rfl
      | some x =>
        have : q ≠ .null := fun he => by rw [h.1 he] at hs; cases hs
        have h2 : (q != Ptr.null) = true := by simpa using this
        rw [h2]; rfl)
  refine flagsAre_set (s := 0) (f := f) h1 (by decide) (by simp) ?_
  rw [hf]
  cases f <;> rfl

/-- What `ta_zalloc_size (NULL, 224)` makes. -/
theorem zero_stream : streamS zeroC (headCells .null .null)
    { data := Array.replicate 224 (.byte 0), align := 16, kind := .talloc, parent := none } := by
  refine ⟨rfl, rfl, rfl, by simp, rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [streamCells, headCells, zeroC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact rfl

section
variable {m M : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr : List Slot} {j j' i : Nat}
  {c c' : CStream} {ip gp ip' gp' : Ptr}

/-- A member of the stream written, `info` and `global` among them. -/
theorem _root_.Equiv.St.stream_set {α : Type} [CVal α] (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    (hj : E[j]? = some (i, streamS c (headCells ip gp))) (o : Nat) {x y : α} (hb : CVal.noBytes x = none)
    (hsz : (CVal.encode x).size = CVal.size α) (hx : CVal.decode (CVal.encode x) = .ok x)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y))
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o x) = streamCells c' ++ headCells ip' gp')
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o (CVal.size α) = true)
    (h1 : o + CVal.size α ≤ 224) (h2 : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0) :
    ∃ M', (Mem.store (.obj i o) x).run M = .ok ((), M') ∧
      St (Heap m n b R (E.set j (i, streamS c' (headCells ip' gp')))) m.blocks.size fr M' := by
  obtain ⟨M', hrun, hS⟩ := hS.obj_store hn hj hc (o := o) (x := x) rfl hb hsz hx ha h1 h2
  exact ⟨M', hrun, by rw [hc'] at hS; exact hS⟩

/-! ## The world while the struct is filled -/

/-- The world of a call made at `m`, with a new stream `c` in the block `b`,
the allocations `E` under it, and none that has a destructor. -/
abbrev NewSt (m : Mem) (b : Nat) (c : CStream) (ip gp : Ptr) (E : List (Nat × Slot)) (M : Mem) : Prop :=
  St (Heap m 0 b ⟨[], fun _ => False, fun _ => False⟩ ((b, streamS c (headCells ip gp)) :: E)) m.blocks.size [] M

variable {E' : List (Nat × Slot)} {M' : Mem}

/-- `ta_zalloc_size (NULL, sizeof(struct stream))`. -/
theorem NewSt.make (hp : ParentsIn m) (hU : Unchanged m M) :
    ∃ b M', (Talloc.ta_zalloc_size .null 224).run M = .ok (.obj b 0, M') ∧ NewSt m b zeroC .null .null [] M' :=
  ⟨_, _, run_ta_zalloc_size (.inl rfl) 224 (by decide), (Heap.born hp hU zero_stream rfl rfl rfl).st⟩

/-- `ta_oom_p` of an allocation that worked. -/
theorem oom_obj (f b : Nat) (o : Int) : Stream.Ta.Ta_h.ta_oom_p f (.obj b o) = pure (.obj b o) := funext fun _ => rfl

/-- A member written. -/
theorem NewSt.put {α : Type} [CVal α] {x y : α} (h : NewSt m b c ip gp E M) (o j' : Nat) (c' : CStream) (ip' gp' : Ptr)
    (hx : CVal.decode (CVal.encode x) = .ok x)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o y) := by exact rfl)
    (hc' : (streamCells c ++ headCells ip gp).set j' (valC o x) = streamCells c' ++ headCells ip' gp' := by exact rfl)
    (hsz : (CVal.encode x).size = CVal.size α := by first | rfl | exact Equiv.CStr.size_encode_ptr _)
    (hb : CVal.noBytes x = none := by rfl)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o (CVal.size α) = true := by exact rfl)
    (h1 : o + CVal.size α ≤ 224 := by decide)
    (h2 : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0 := by decide) :
    ∃ M', (Mem.store (.obj b o) x).run M = .ok ((), M') ∧ NewSt m b c' ip' gp' E M' :=
  h.stream_set (j := 0) rfl rfl o hb hsz hx hc hc' ha h1 h2

/-- A flag written. -/
theorem NewSt.flag (h : NewSt m b c ip gp E M) (o j' : Nat) (c' : CStream) {y : UInt8} {s v : Nat}
    (hs : s < 8 := by decide)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (bitsC o y) := by exact rfl)
    (hc' : (streamCells c ++ headCells ip gp).set j'
      (bitsC o (UInt8.ofNat (setBitsNat y.toNat s 1 v))) = streamCells c' ++ headCells ip gp := by exact rfl)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 1 = true := by exact rfl)
    (h1 : o + 1 ≤ 224 := by decide) :
    ∃ M', (Mem.storeBits (.obj b o) s 1 v).run M = .ok (v % 2 ^ 1, M') ∧ NewSt m b c' ip gp E M' :=
  h.stream_bit (j := 0) rfl rfl o hc hs hc' ha h1

/-- A member read. -/
theorem NewSt.get {α : Type} [CVal α] {x : α} (h : NewSt m b c ip gp E M) (o j' : Nat)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (valC o x) := by exact rfl)
    (h1 : o + CVal.size α ≤ 224 := by decide)
    (h2 : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ 16 % CVal.align α = 0 := by decide) :
    (Mem.load α (.obj b o)).run M = .ok (x, M) :=
  h.obj_load (j := 0) rfl hc h1 h2

theorem NewSt.old (h : NewSt m b c ip gp E M) (i : Nat) (hi : i < m.blocks.size) : M.blocks[i]? = m.blocks[i]? :=
  h.world.old i hi List.not_mem_nil

theorem NewSt.new_le (h : NewSt m b c ip gp E M) : m.blocks.size ≤ b := by
  rcases h.world.root.1 with h | h
  · cases h
  · exact h

theorem NewSt.parent (h : NewSt m b c ip gp E M) : TallocParent M (.obj b 0) := h.stream_parent (j := 0) rfl

theorem NewSt.add (h : NewSt m b c ip gp E M) (o : Int) (h0 : 0 ≤ o) (h1 : o ≤ 224) :
    (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) := h.obj_add (j := 0) rfl h0 h1

/-- A member of a struct of the caller's. -/
theorem NewSt.field (h : NewSt m b c ip gp E M) {α : Type} [CVal α] {p : Ptr} {o : Int} {x : α}
    (hx : FieldIs m p o α x) : FieldIs M p o α x := hx.frame h.old

/-- The place of a member of a struct of the caller's. -/
theorem NewSt.field_add (h : NewSt m b c ip gp E M) {α : Type} [CVal α] {i : Nat} {o : Int} {x : α}
    (hx : FieldIs m (.obj i 0) o α x) : (Ptr.add (.obj i 0) 1 o).run M = .ok (.obj i o, M) := by
  obtain ⟨h1, -⟩ := (h.field hx).reads
  simpa using h1

/-- The address of an object of the world's, or NULL, is read as it was written. -/
theorem named_encode {wd : World} (hw : ∀ p n, wd.names p n → CVal.decode (CVal.encode p) = .ok p) {p : Ptr}
    {o : Option Aeneas.Std.U64} (h : Host.Named wd.names p o) : CVal.decode (CVal.encode p) = .ok p := by
  cases o with
  | none => cases (show p = .null from h); rfl
  | some n => exact hw p n h

theorem NewSt.cstr (h : NewSt m b c ip gp E M) {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hx : IsCStr m p s) : IsCStr M p s := region_frame hx h.old

theorem NewSt.statics (h : NewSt m b c ip gp E M) {init : Achates.M Unit} (hs : StaticsReady init m) :
    StaticsReady init M := by
  obtain ⟨m0, h0, h1, h2⟩ := hs
  refine ⟨m0, h0, Nat.le_trans h1 h.world.size, fun i hi => ?_⟩
  rw [h.old i (Nat.lt_of_lt_of_le hi h1)]
  exact h2 i hi

/-- A callee of the world's that logs. -/
theorem NewSt.unchanged (h : NewSt m b c ip gp E M) (hU : Unchanged M M') : NewSt m b c ip gp E M' :=
  h.heap_grew rfl (.unchanged hU)

theorem NewSt.fewer (h : NewSt m b c ip gp E M) (hE : E'.Sublist E) : NewSt m b c ip gp E' M :=
  h.heap_fewer rfl (hE.cons_cons _)

/-- An object of the world's made under the stream. -/
theorem NewSt.under (h : NewSt m b c ip gp E M) {k : Nat} {cs : List Cell} {r : Ptr}
    (h1 : OneUnder k cs (.obj b 0) M M' r) :
    ∃ nb n, r = .obj nb 0 ∧ k ≤ n ∧ NewSt m b c ip gp (E ++ [(nb, objS (some b) n cs)]) M' ∧
      OneMade (fun _ => False) M M' nb (objS (some b) n cs) := by
  obtain ⟨nb, n, h2, h3, h4⟩ := h1
  exact ⟨nb, n, h2, h3, h.one_made rfl h4 .root fun blk hb => ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩, h4⟩

/-- `ta_xstrdup` of a text of the caller's. -/
theorem NewSt.dup (h : NewSt m b c ip gp E M) {p : Ptr} {t : List Aeneas.Std.U8}
    (hr : Region m p (t ++ [⟨0⟩])) (hz : ∀ x ∈ t, x ≠ 0#u8) (hl : t.length < allocBound) :
    ∃ nb M', (Talloc.ta_xstrdup (.obj b 0) p).run M = .ok (.obj nb 0, M') ∧
      NewSt m b c ip gp (E ++ [(nb, txtS (some b) (t ++ [⟨0⟩]))]) M' := by
  obtain ⟨i, o, rfl⟩ := region_obj hr
  exact ⟨_, _, Regrow.run_ta_xstrdup h.parent (region_frame hr h.old) hz hl,
    h.heap_push rfl .root txtS_new rfl rfl rfl⟩

/-- The bytes of a C string up to its first NUL. -/
theorem cnt_region {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) :
    Region m p (Loop.cnt s.val ++ [⟨0⟩]) := by
  obtain ⟨-, -, c, hc, hr, -⟩ := Equiv.isCStr_world.1 h
  obtain ⟨c', hc', hv⟩ := cstr_cnt s
  rw [show @rmpv_stream.rmpv_misc.clib.cstr = @rmpv_misc.clib.cstr by with_unfolding_all rfl, hc] at hc'
  cases Aeneas.Std.Result.ok_injective hc'
  rw [← hv]
  exact hr

/-- The bytes from a place inside such a string. -/
theorem drop_region {p q : Ptr} {t : List Aeneas.Std.U8} {k : Aeneas.Std.Usize} (h : Region m p (t ++ [⟨0⟩]))
    (hq : MovedBy p q k) (hk : k.val ≤ t.length) : Region m q (t.drop k.val ++ [⟨0⟩]) := by
  obtain ⟨i, o, rfl, rfl⟩ := hq
  have := Loop.region_drop h k.val (by simp; omega)
  rwa [List.drop_append_of_le_length hk] at this

/-- A flag written changes bytes alone. -/
theorem Meta.bits {Q : Nat → Option Nat → Prop} {o : Int} {s v x : Nat} (h : Meta Q M) (hs : s < 8)
    (hd : ByteDef M b o) (hr : (Mem.storeBits (.obj b o) s 1 v).run M = .ok (x, M')) : Meta Q M' := by
  have hk : Mem.bitBytes s 1 = 1 := by unfold Mem.bitBytes; omega
  have hmask : ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255 :=
    (by decide : ∀ s < 8, ((2 ^ 1 - 1) <<< s >>> (8 * 0)) % 256 ≠ 255) s hs
  rw [run_storeBits_byte M b o s 1 v hk hmask hd] at hr
  split at hr
  · cases hr
    unfold Meta
    intro i blk hb hl
    unfold wr at hb
    split at hb
    · rw [Array.getElem?_modify] at hb
      split at hb
      · obtain ⟨blk0, h1, rfl⟩ := Option.map_eq_some_iff.mp hb
        exact h i blk0 h1 hl
      · exact h i blk hb hl
    · exact h i blk hb hl
  · cases hr

/-- An object of the world's under the stream that is read, whose value goes in
a flag of the stream, and that is then freed. -/
theorem NewSt.flag_free (h : NewSt m b c ip gp E M) {k : Nat} {cs : List Cell} {r : Ptr}
    (h1 : OneUnder k cs (.obj b 0) M M' r) (o j' : Nat) (c' : CStream) {y : UInt8} {s v : Nat}
    (hs : s < 8 := by decide)
    (hc : (streamCells c ++ headCells ip gp)[j']? = some (bitsC o y) := by exact rfl)
    (hc' : (streamCells c ++ headCells ip gp).set j'
      (bitsC o (UInt8.ofNat (setBitsNat y.toNat s 1 v))) = streamCells c' ++ headCells ip gp := by exact rfl)
    (ha : apartBut (places (streamCells c ++ headCells ip gp)) j' o 1 = true := by exact rfl)
    (h2 : o + 1 ≤ 224 := by decide) :
    ∃ M1 M2, (Mem.storeBits (.obj b o) s 1 v).run M' = .ok (v % 2 ^ 1, M1) ∧
      (Talloc.ta_free r).run M1 = .ok ((), M2) ∧ NewSt m b c' ip gp E M2 := by
  obtain ⟨nb, n, rfl, -, hS1, hO⟩ := h.under h1
  obtain ⟨M1, e1, hS2⟩ := hS1.flag (v := v) o j' c' hs hc hc' ha h2
  obtain ⟨blk, hb, hx⟩ := hS1.world.ent (j := 0) rfl
  have hy : bytesAt M' b o 1 = #[.byte y] := by
    have := hx.2.2.2.2.2.2.2.get hc
    unfold bytesAt blockOf
    rw [hb]
    simpa [bitsC] using this
  have hne : nb ≠ b := fun he => hS1.world.ent_ne (j := 0) (j' := E.length + 1) rfl
    (show _ = some (nb, objS (some b) n cs) by simp) (by simp) he
  have hkids : Meta (fun _ q => q ≠ some nb) M' := no_kids h.world.parents hO
    (fun blk hb he => hne (Option.some.inj (he.symm.trans hb.2.2.2.2.2.2.1)))
    (fun i hi => Array.getElem?_eq_getElem hi) fun i blk hi hb _ =>
      absurd (Array.getElem?_eq_some_iff.mp hb).1 (Nat.not_lt_of_le hi)
  have hkids1 := hkids.bits hs ⟨y, hy⟩ e1
  obtain ⟨M2, e2, -, -, hS3⟩ := hS2.heap_free (j := E.length + 1) (i := nb) (s := objS (some b) n cs) rfl (by simp) hne
    List.not_mem_nil (fun blk hb => ⟨hb.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩) hkids1
  refine ⟨M1, M2, e1, e2, ?_⟩
  simpa using hS3

/-- What a call that made no stream left: its own blocks freed. -/
theorem created_none {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {rb : Nat} {ro : Int}
    (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M') (hp : ParentsIn M') :
    Created init wd K G m rb ro M' none := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsz : (wr m rb ro (CVal.encode Ptr.null)).blocks.size = m.blocks.size := wr_size ..
  rw [hsz] at h1
  refine ⟨.null, fun i hi => ?_, h1, hp, rfl, fun i blk hi hb hl => .inl (h3 i blk (by rw [hsz]; exact hi) hb hl)⟩
  rw [h2 i (by rw [hsz]; exact hi), Array.getElem?_eq_getElem]

/-- `talloc_free (s)`, before a backend has opened the stream. -/
theorem NewSt.free (h : NewSt m b c ip gp E M) (hp : ParentsIn m) {run : Ptr → Ptr → Achates.M Unit}
    (hrun : ∀ M i, AesHeld M i → QuietRun M ((run aesPrivDtor (.obj i 0)).run M)) :
    (∃ M', (Talloc.ta_free_run run (.obj b 0)).run M = .ok ((), M') ∧ Host.WorldGrown m M' ∧ ParentsIn M') ∨
      ∃ e, (Talloc.ta_free_run run (.obj b 0)).run M = .error e ∧ Undefined e := by
  obtain ⟨blk, hb, hs⟩ := h.world.ent (j := 0) rfl
  exact h.world.free_all rfl hp (fun _ h => h) ⟨blk, hb, hs.1, hs.2.2.2.2.1⟩ (fun _ _ h => h.elim) (fun h => h)
    (fun _ _ _ h => h.elim) hrun

end

end Equiv.StreamGen
