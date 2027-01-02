import StreamEquiv.TreeWhole

/-! # The steps of a function that returns what it read

`Gather` is `Reading` (`StreamEquiv.TreeWhole`) with the function's own
objects: an `int` for the size it asks for, and the `bstr`s it returns. Each
step of the C side is a lemma from one `Gather` to the next. Then the port's
side: its vector, and its loop, which Aeneas writes twice.
-/

namespace Equiv
open Achates

namespace StreamGen
open rmpv_stream

variable {m M m' : Mem} {ctx : Ptr} {nb sz : Nat} {A A' : List Nat} {W : Nat → Nat → Prop}
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 : Mem}
  {N0 N L : List Nat} {s q : Ptr} {t t' : List Aeneas.Std.U8} {v v' : stream_h.Stream}

/-! ## The function's own objects -/

/-- The function's own objects are an `int` at `nl`, and the blocks `O` of
16 bytes each, for the `bstr`s it returns; and it has done no more. -/
structure Owns (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (s ctx : Ptr)
    (v : stream_h.Stream) (N0 : List Nat) (nl : Nat) (O : List Nat) (M : Mem) : Prop where
  locals : Locals init wd K d m0 s v N0 (nl :: O) M
  parents : ParentsIn M
  par : TallocParent M ctx
  int : Host.Writable M (.obj nl 0) 4 4
  views : ∀ c ∈ O, Host.Writable M (.obj c 0) 16 8
  apart : (nl :: O).Nodup

theorem Owns.first (h : Tree wd K d m0 s v N0) (hk : KeptIn init K m0) (hp : ParentsIn m0)
    (hc : TallocParent m0 ctx) :
    ∃ M nl, (Mem.alloca 4 4).run m0 = .ok (.obj nl 0, M) ∧ Owns init wd K d m0 s ctx v N0 nl [] M := by
  obtain ⟨M, nb, h1, h2, h3, -, -, h6⟩ := (Locals.none h hk).push (sz := 4) (al := 4) (by decide)
  exact ⟨M, nb, h1, h2, hp.moved h6, parent_moved hc h6 (by simp), h3, by simp, by simp⟩

theorem Owns.more {nl : Nat} {O : List Nat} (h : Owns init wd K d m0 s ctx v N0 nl O M) :
    ∃ M' c, (Mem.alloca 16 8).run M = .ok (.obj c 0, M') ∧ Owns init wd K d m0 s ctx v N0 nl (O ++ [c]) M' := by
  obtain ⟨M', c, h1, h2, h3, -, h5, h6⟩ := h.locals.push (sz := 16) (al := 8) (by decide)
  refine ⟨M', c, h1, h2, h.parents.moved h6, parent_moved h.par h6 (by simp), h.int.moved h6 (by simp),
    fun i hi => ?_, ?_⟩
  · rcases List.mem_append.mp hi with hi | hi
    · exact (h.views i hi).moved h6 (by simp)
    · simp only [List.mem_singleton] at hi; subst hi; exact h3
  · have := h.apart
    rw [← List.cons_append]
    exact List.nodup_append.mpr ⟨this, by simp, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact h5 ha⟩

/-- The state while the function reads (`Reading`), with its own objects:
the `int` is `x`, or not yet one. -/
structure Gather (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem)
    (N0 : List Nat) (nl : Nat) (O : List Nat) (s ctx q : Ptr) (sz : Nat) (t : List Aeneas.Std.U8)
    (v : stream_h.Stream) (N : List Nat) (x : Option Achates.I32) (M : Mem) : Prop where
  read : Reading init wd K d m0 N0 (nl :: O) s ctx q sz t v N M
  int : Host.Writable M (.obj nl 0) 4 4
  val : ∀ y, x = some y → (Mem.load Achates.I32 (.obj nl 0)).run M = .ok (y, M)
  views : ∀ c ∈ O, Host.Writable M (.obj c 0) 16 8
  apart : (nl :: O).Nodup

variable {nl : Nat} {O : List Nat} {x : Option Achates.I32}

theorem Owns.gather (h : Owns init wd K d m0 s ctx v N0 nl O M) (ho : Outside K N0 ctx) :
    Gather init wd K d M N0 nl O s ctx .null 0 [] v N0 none M :=
  ⟨Reading.start h.locals.tree h.locals.kept h.parents h.par ho fun i hi =>
    ⟨(h.locals.apart i hi).2.2, (h.locals.apart i hi).1, (h.locals.apart i hi).2.1⟩,
    h.int, by simp, h.views, h.apart⟩

theorem writable_same {m m' : Mem} {b n al : Nat} {o : Int} (h : m'.blocks[b]? = m.blocks[b]?)
    (hw : Host.Writable m (.obj b o) n al) : Host.Writable m' (.obj b o) n al := by
  obtain ⟨_, _, he, h1⟩ := hw
  cases he
  refine ⟨_, _, rfl, ?_⟩
  unfold AccessOk at h1 ⊢
  rwa [h]

theorem load_same {m m' : Mem} {b : Nat} {y : Achates.I32} (h : m'.blocks[b]? = m.blocks[b]?)
    (hl : (Mem.load Achates.I32 (.obj b 0)).run m = .ok (y, m)) :
    (Mem.load Achates.I32 (.obj b 0)).run m' = .ok (y, m') := by
  rw [run_load_local h, hl]; rfl

theorem Gather.carry (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {q' : Ptr} {sz' : Nat}
    {N' : List Nat} (hr : Reading init wd K d m0 N0 (nl :: O) s ctx q' sz' t' v' N' m')
    (hs : ∀ i ∈ nl :: O, m'.blocks[i]? = M.blocks[i]?) :
    Gather init wd K d m0 N0 nl O s ctx q' sz' t' v' N' x m' :=
  ⟨hr, writable_same (hs nl (by simp)) h.int, fun y hy => load_same (hs nl (by simp)) (h.val y hy),
    fun c hc => writable_same (hs c (by simp [hc])) (h.views c hc), h.apart⟩

/-- The `int` is declared, or takes a value. -/
theorem Gather.undefine (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) :
    ∃ M', (Mem.undefine (.obj nl 0) 4).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx q sz t v N none M' := by
  obtain ⟨_, _, he, hok⟩ := id h.int
  cases he
  have hok' : AccessOk M nl 0 (Array.replicate 4 MByte.undef).size 1 true := by
    rw [Array.size_replicate]
    unfold AccessOk at hok ⊢
    split at hok
    · exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact hok
  have hm : Moved M (wr M nl 0 (Array.replicate 4 MByte.undef)) [] [] (Span (.obj nl 0) 4) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  refine ⟨_, ?_, ⟨h.read.wrote (by simp) hm, h.int.moved hm (by simp), by simp,
    fun c hc => (h.views c hc).moved hm (by simp), h.apart⟩⟩
  unfold Mem.undefine Mem.fill
  rw [run_storeBytes_if, if_pos hok']

theorem Gather.set (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) (y : Achates.I32) :
    ∃ M', (Mem.store (.obj nl 0) y).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx q sz t v N (some y) M' := by
  obtain ⟨_, _, he, hok⟩ := id h.int
  cases he
  have hsz : (CVal.encode y).size = 4 := CStr.size_encode_sint _
  have hm : Moved M (wr M nl 0 (CVal.encode y)) [] [] (Span (.obj nl 0) 4) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by omega⟩
  have hs : (Mem.store (.obj nl 0) y).run M = .ok ((), wr M nl 0 (CVal.encode y)) := by
    rw [run_store_if _ _ _ _ rfl, if_pos (by rw [hsz]; exact hok)]
  refine ⟨_, hs, ⟨h.read.wrote (by simp) hm, h.int.moved hm (by simp), ?_,
    fun c hc => (h.views c hc).moved hm (by simp), h.apart⟩⟩
  rintro _ ⟨⟩
  exact run_load_wr_same M nl 0 _ y (by rw [hsz]; exact hok) hsz (Loop.decode_encode_sint (by decide) y)

/-- The function returns a `bstr` made in one of its own objects. -/
theorem Gather.literal (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {c : Nat} (hc : c ∈ O)
    (p : Ptr) (n : U64) (hn : CVal.noBytes p = none) (hd : CVal.decode (CVal.encode p) = .ok p) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) p).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) n).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      (a.bytes.size = 16 ∧ Agg.get Ptr a 0 = .ok p ∧ Agg.get U64 a 8 = .ok n) ∧
      Reading init wd K d m0 N0 (nl :: O) s ctx q sz t v N m3 := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := bstr_literal (h.views c hc) p n hn hd
  exact ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h.read.wrote (by simp [hc]) h7⟩

/-- The stream's own blocks, to do the steps on its struct. -/
theorem Gather.held {b : Nat} (h : Gather init wd K d m0 N0 nl O (.obj b 0) ctx q sz t v N x M) :
    ∃ r pp P, N = b :: r :: P ∧
      Held init wd K d M N Nowhere b r pp P v (numsOf v) v.buffer.val v.buf_end.val v.buffer_mask.val M := by
  obtain ⟨b', r, pp, P, he, h1, h2⟩ := h.read.tree.held h.read.kept Nowhere
  cases he
  exact ⟨r, pp, P, h1, h2⟩

/-- The test of `s->allow_partial_read`. -/
theorem Gather.asks {b : Nat} (h : Gather init wd K d m0 N0 nl O (.obj b 0) ctx q sz t v N x M) :
    (Ptr.add (.obj b 0) 1 145).run M = .ok (.obj b 145, M) ∧
      (Mem.loadBits (.obj b 145) 0 1).run M = .ok (v.allow_partial_read.toNat, M) := by
  obtain ⟨r, pp, P, -, hS⟩ := h.held
  exact ⟨hS.struct.add _ (by decide), hS.struct.load_allow_partial_read⟩

theorem Gather.after (h : Gather init wd K d m0 N0 nl O s ctx .null 0 [] v N x M)
    (ha : After wd K d M s N Nowhere m' v') :
    ∃ N', Gather init wd K d m0 N0 nl O s ctx .null 0 [] v' N' x m' := by
  obtain ⟨N', hT, hm⟩ := ha
  have hle := h.read.le
  have hN : ∀ {i : Nat}, i < m0.blocks.size → i ∉ N0 → i ∉ N := fun a b => h.read.new a b
  have hs : ∀ i ∈ nl :: O, m'.blocks[i]? = M.blocks[i]? := fun i hi =>
    hm.same (Nat.lt_of_lt_of_le (h.read.locs i hi).1 hle) (hN (h.read.locs i hi).1 (h.read.locs i hi).2.1)
      fun j hs => hs.elim
  obtain ⟨h1, h2, h3, h4, h5, h6, mq, hq, ⟨-, -, rfl⟩ | ⟨nb, hc, -⟩⟩ := h.read
  · exact ⟨N', h.carry ⟨hT, h2.moved hm (fun i hi => (h1.apart i hi).2) (fun _ _ h => h.elim), h3.moved hm,
      parent_moved h4 hm (fun c hc => hN (h5 c hc).1 (h5 c hc).2.1), h5, h6, m',
      hq.trans (hm.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h) fun _ _ h => h.elim),
      .inl ⟨rfl, rfl, rfl⟩⟩ hs⟩
  · cases hc

/-- The size of a buffer that is not negative and less than the model's limit,
as `ta_xrealloc_size` gets it. -/
theorem room_small {y : Aeneas.Std.I32} (h0 : 0 ≤ y.val) (h1 : y.val < 2 ^ 26) :
    (SInt.toU 64 (imI32 y)).toNat < Mem.allocLimit := by
  have h2 : (SInt.toU 64 (imI32 y)).toNat = (y.val % 2 ^ 64).toNat := by
    change (BitVec.signExtend 64 y.bv).toNat = _
    unfold BitVec.signExtend; rw [BitVec.toNat_ofInt]; rfl
  unfold Mem.allocLimit
  omega

/-- `ta_xrealloc_size` to the size `y`, an `int` that is no more than C's
largest allocation once it is a `size_t`. -/
theorem Gather.grow (h : Gather init wd K d m0 N0 nl O s ctx q sz t v N x M) {y : Aeneas.Std.I32}
    (h0 : y.val ≠ 0) (hs : (SInt.toU 64 (imI32 y)).toNat < Mem.allocLimit) (hl : (t.length : Int) ≤ y.val ∨ t = []) :
    0 < y.val ∧ y.val < 2 ^ 26 ∧ ∃ M' nb, (Talloc.ta_xrealloc_size ctx q (SInt.toU 64 (imI32 y))).run M = .ok (.obj nb 0, M') ∧
      Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) y.val.toNat t v N x M' := by
  have h1 : (SInt.toU 64 (imI32 y)).toNat = (y.val % 2 ^ 64).toNat := by
    change (BitVec.signExtend 64 y.bv).toNat = _
    unfold BitVec.signExtend; rw [BitVec.toNat_ofInt]; rfl
  have h2 := ImageOmega.i32_in y
  have h3 : 0 < y.val ∧ y.val < 2 ^ 26 := by
    unfold Mem.allocLimit at hs; omega
  have h4 : (SInt.toU 64 (imI32 y)).toNat = y.val.toNat := by omega
  obtain ⟨M', nb, g1, g2, g3⟩ := h.read.grow (size := SInt.toU 64 (imI32 y)) (by omega) hs
    (by rcases hl with hl | rfl <;> [omega; exact Nat.zero_le _])
  rw [h4] at g2
  exact ⟨h3.1, h3.2, M', nb, g1, h.carry g2 g3⟩

theorem Gather.loc (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) (p : Ptr) :
    (Talloc.ta_dbg_set_loc (.obj nb 0) p).run M = .ok (.obj nb 0, M) :=
  run_ta_dbg_set_loc h.read.own.2.2.2.1.parent p

/-- The place past the bytes so far. -/
theorem Gather.past (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {y : Aeneas.Std.I32}
    (h0 : 0 ≤ y.val ∧ y.val ≤ sz) :
    (Ptr.add (.obj nb 0) 1 (SInt.toInt (imI32 y))).run M = .ok (.obj nb y.val, M) := by
  obtain ⟨blk, h1, h2, -, -, -, -, -, h8⟩ := h.read.own.2.2.2.1.block
  have hi : SInt.toInt (imI32 y) = y.val := rfl
  rw [run_add h1 h2 (by rw [hi]; omega) (by rw [hi]; omega), hi]
  simp

theorem Gather.free (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) :
    ∃ M', (Talloc.ta_free (.obj nb 0)).run M = .ok ((), M') ∧
      Gather init wd K d m0 N0 nl O s ctx .null 0 [] v N x M' := by
  obtain ⟨M', g1, g2, g3⟩ := h.read.free
  exact ⟨M', g1, h.carry g2 g3⟩

/-- What a callee read past the bytes so far. -/
theorem Gather.more (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {o : Int} {k : Nat}
    (ho : o = t.length) (ha : After wd K d M s N (Span (.obj nb o) k) m' v') (hr : Region m' (.obj nb o) t') :
    ∃ N', Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ t') v' N' x m' := by
  obtain ⟨N', g1, g2⟩ := h.read.read ho ha hr
  exact ⟨N', h.carry g1 g2⟩

/-- Fewer of the bytes. -/
theorem Gather.cut (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) (k : Nat) :
    Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t.take k) v N x M := by
  refine h.carry ?_ fun _ _ => rfl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h.read.own
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h.read
  exact ⟨h1, h2, h3, h4, h5, h6, _, g6, .inr ⟨nb, rfl, g1, g2, g3, g4, region_prefix g5 k, rfl⟩⟩

/-- `memset(buf + total, 0, 1)`. -/
theorem Gather.nul (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz t v N x M) {o : Int}
    (ho : o = t.length) (hs : t.length + 1 ≤ sz) {c : Achates.I32} (hc : c = 0) {n : U64} (hn : n.toNat = 1) :
    ∃ M' N', (Libc.memset (.obj nb o) c n).run M = .ok (.obj nb o, M') ∧
      Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ [0#u8]) v N' x M' := by
  subst hc
  obtain ⟨g1, g2, g3, g4, -⟩ := h.read.own
  have hok : AccessOk M nb o 1 1 true := g4.access (by omega) (by omega)
  have hok' : AccessOk M nb o (Array.replicate 1 (MByte.byte 0)).size 1 true := by simpa using hok
  have hm : Moved M (wr M nb o (Array.replicate 1 (MByte.byte 0))) N N (Span (.obj nb o) 1) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  have hsp : ∀ i j, Span (.obj nb o) 1 i j → i = nb := fun i j h => h.1
  have hoff : Off K M [] (Span (.obj nb o) 1) := h.read.kept.off (by simp) fun i j hs => hsp i j hs ▸ g3
  have hm' : Moved M (wr M nb o (Array.replicate 1 (MByte.byte 0))) [] [] (Span (.obj nb o) 1) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  have hT := h.read.tree.moved hm' hoff fun i hi => ⟨by simp, fun j hs => g2 (hsp i j hs ▸ hi)⟩
  have hr : Region (wr M nb o (Array.replicate 1 (MByte.byte 0))) (.obj nb o) [0#u8] := by
    have h0 : Region M (.obj nb o) [] := (h.read.room (k := 1) hs ho).1.nil
    exact region_wr_after (a := []) (d := [0#u8]) h0 (by simp) hok
  obtain ⟨N', g⟩ := h.more ho ⟨N, hT, hm⟩ hr
  refine ⟨_, N', ?_, g⟩
  obtain ⟨blk, b1, b2, -, -, b5, -, -, b8⟩ := g4.block
  have ha := run_access (al := 1) (w := true) (n := 1) (off := o) b1 b2 (by omega) (by omega) (fun _ => b5) (.inl (Nat.le_refl _))
  unfold Libc.memset
  rw [hn]
  simp only [CStr.ptr_obj_beq_null, Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_bind, run_discard ha,
    except_bind_ok]
  unfold Mem.fill
  rw [run_storeBytes_if, if_pos (by simpa using hok)]
  rfl

/-- The end of the function with its allocation. -/
theorem Gather.done (h : Gather init wd K d m0 N0 nl O s ctx (.obj nb 0) sz (t ++ [0#u8]) v N x M) {c : Nat}
    (hc : c ∈ O) {o : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (ho : o.val = t) (hsz : sz = t.length + 1)
    {w : U64} (hw : w.toNat = t.length) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) (.obj nb 0 : Ptr)).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) w).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      Handed wd K d m0 s N0 (InBlocks (nl :: O)) ctx a (some o) m3 v := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.literal hc (.obj nb 0) w rfl (Loop.decode_encode_obj _ _)
  refine ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h7.handed ho hsz ?_⟩
  rwa [show w = UInt.ofNat 64 t.length from congrArg UInt.mk (BitVec.eq_of_toNat_eq (by
    have := w.bv.isLt
    rw [BitVec.toNat_ofNat, ← hw]; exact (Nat.mod_eq_of_lt this).symm))] at h6

/-- The end of the function without one. -/
theorem Gather.none (h : Gather init wd K d m0 N0 nl O s ctx .null sz t v N x M) {c : Nat} (hc : c ∈ O) :
    ∃ m1 m2 m3 a, (Mem.undefine (.obj c 0) 16).run M = .ok ((), m1) ∧
      (Mem.store (.obj c 0) Ptr.null).run m1 = .ok ((), m2) ∧
      (Ptr.add (.obj c 0) 1 8).run m2 = .ok (.obj c 8, m2) ∧
      (Mem.store (.obj c 8) (SInt.toU 64 (0 : Achates.I32))).run m2 = .ok ((), m3) ∧
      (Mem.loadAgg (.obj c 0) 16 8).run m3 = .ok (a, m3) ∧
      Handed wd K d m0 s N0 (InBlocks (nl :: O)) ctx a none m3 v := by
  obtain ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.literal hc .null (SInt.toU 64 (0 : Achates.I32)) rfl rfl
  exact ⟨m1, m2, m3, a, h1, h2, h3, h4, h5, h7.none h6⟩

/-! ## The port's vector -/

/-- `Vec::resize` with zeros, which cannot fail for a length that is one. -/
theorem port_resize (t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    ∃ t' : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8,
      Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 t n 0#u8 = .ok t' ∧
      t'.val.length = n.val ∧ ∀ k, k ≤ t.val.length → k ≤ n.val → t'.val.take k = t.val.take k := by
  obtain ⟨t', h1, h2⟩ := spec_exists (Aeneas.Std.alloc.vec.Vec.resize_spec Aeneas.Std.core.clone.CloneU8 t n 0#u8 rfl)
  refine ⟨t', h1, by rw [h2, List.resize_length], fun k h3 h4 => ?_⟩
  rw [h2]
  unfold List.resize
  rw [if_pos (Nat.zero_le _), List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
    Nat.min_eq_left h4]

/-- The rest of a vector, and the vector with bytes put back in its place. -/
theorem port_vec_from {t : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {i : Aeneas.Std.Usize} (h : i.val ≤ t.val.length) :
    ∃ (s1 : Aeneas.Std.Slice Aeneas.Std.U8) (back : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
      Aeneas.Std.alloc.vec.Vec.index_mut
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) t { start := i } =
        .ok (s1, back) ∧ s1.length + i.val = t.val.length ∧
      ∀ s' : Aeneas.Std.Slice Aeneas.Std.U8, s'.val.length = s1.length → (back s').val = t.val.take i.val ++ s'.val := by
  refine ⟨t.slice.drop i, fun s' => ⟨.from (List.setSlice! t.val i.val s'.val) (by simp)⟩, ?_, ?_, fun s' hs => ?_⟩
  · simp only [Aeneas.Std.alloc.vec.Vec.index_mut, Aeneas.Std.core.slice.index.Slice.index_mut,
      Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut]
    rw [if_pos (show i.val ≤ t.slice.length from h)]
    simp only [Aeneas.Std.bind_tc_ok]
    rfl
  · change (t.slice.drop i).val.length + i.val = t.val.length
    rw [show (t.slice.drop i).val = t.val.drop i.val by simp; rfl, List.length_drop]
    exact Nat.sub_add_cancel h
  · change (Aeneas.Std.Slice.from (List.setSlice! t.val i.val s'.val) _).val = _
    rw [Aeneas.Std.Slice.from_val]
    have h1 : (t.slice.drop i).length = t.val.length - i.val := by
      change (t.slice.drop i).val.length = _
      rw [show (t.slice.drop i).val = t.val.drop i.val by simp; rfl, List.length_drop]
    simp only [List.setSlice!]
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (Nat.le_refl _), List.drop_of_length_le (by omega),
      List.append_nil]

/-! ## The port's loop

Aeneas writes the port's one loop twice, once for each way to it: in the one
the stream is taken apart into its members. Both are a fixed point of
`wholeRound`, and after both the port does `wholeRest`. -/

/-- What the port's loop is from one round to the next. -/
abbrev WholeLoop (H : Type) : Type :=
  H → stream_h.Stream → Aeneas.Std.I32 → Aeneas.Std.I32 → Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.I32 →
    Aeneas.Std.Result (H × stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32)

/-- One round of the port's loop, that goes on with `go`. -/
def wholeRound {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (go : WholeLoop H) : WholeLoop H :=
  fun h s bufsize total_read buf state => do
    if state = 0#i32
    then
      let i ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize bufsize)
      let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i 0#u8
      let i1 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read)
      let (s1, index_mut_back) ←
        Aeneas.Std.alloc.vec.Vec.index_mut (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice
          Aeneas.Std.U8) buf1 { start := i1 }
      let i2 ← bufsize - total_read
      let (readsize, h1, s2, s3) ← stream.stream_read inst h s s1 i2
      let total_read1 ← total_read + readsize
      let state1 ← stream.read_complete_state s2.allow_partial_read total_read1 bufsize max_size
      if state1 = 0#i32
      then
        let i3 ← bufsize >>> 1#i32
        let i4 ← bufsize + i3
        let i5 ← max_size + 1#i32
        let bufsize1 ← stream.min_int i4 i5
        let buf2 := index_mut_back s3
        go h1 s2 bufsize1 total_read1 buf2 state1
      else
        let buf2 := index_mut_back s3
        go h1 s2 bufsize total_read1 buf2 state1
    else Aeneas.Std.Result.ok (h, s, total_read, buf, state)

/-- `STREAM_MAX_READ_SIZE` as the number it is. -/
theorem max_read_size : rmpv_stream.stream_h.STREAM_MAX_READ_SIZE = .ok 2147483646#i32 := by
  unfold rmpv_stream.stream_h.STREAM_MAX_READ_SIZE
  with_unfolding_all rfl

/-- Half of an `int`, on both sides. -/
theorem half_both (x : Aeneas.Std.I32) : ∃ y : Aeneas.Std.I32,
    (x >>> 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok y ∧
      SInt.shr (imI32 x) (SInt.toInt (1 : Achates.I32)) = .ok (imI32 y) ∧ y.val = x.val / 2 := by
  refine ⟨⟨x.bv.sshiftRight 1⟩, rfl, rfl, ?_⟩
  change (x.bv.sshiftRight 1).toInt = x.bv.toInt / 2
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl

/-- Where the port's loop goes after a round. -/
theorem port_state (p : Bool) (t b m : Aeneas.Std.I32) : ∃ st, stream.read_complete_state p t b m = .ok st ∧
    ((m.val ≤ t.val ∧ p = true → st = 1#i32) ∧ (¬ (m.val ≤ t.val ∧ p = true) → t.val < b.val → st = 2#i32) ∧
      (¬ (m.val ≤ t.val ∧ p = true) → ¬ t.val < b.val → m.val < b.val → st = 3#i32) ∧
      (¬ (m.val ≤ t.val ∧ p = true) → ¬ t.val < b.val → ¬ m.val < b.val → st = 0#i32)) := by
  unfold stream.read_complete_state
  have e1 : (t ≥ m) ↔ m.val ≤ t.val := Iff.rfl
  have e2 : (t < b) ↔ t.val < b.val := Iff.rfl
  have e3 : (b > m) ↔ m.val < b.val := Iff.rfl
  simp only [e1, e2, e3]
  by_cases h1 : m.val ≤ t.val <;> cases p <;> by_cases h2 : t.val < b.val <;> by_cases h3 : m.val < b.val <;>
    simp [h1, h2, h3]

theorem wholeRound_end {H : Type} {inst : host.Host H} {max_size : Aeneas.Std.I32} {go : WholeLoop H}
    (hgo : go = wholeRound inst max_size go) {st : Aeneas.Std.I32} (hst : st ≠ 0#i32) (h : H) (s : stream_h.Stream)
    (b t : Aeneas.Std.I32) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : go h s b t v st = .ok (h, s, t, v, st) := by
  rw [hgo]; unfold wholeRound; exact if_neg hst

/-- The port after its loop. -/
def wholeEnd {H : Type} (max_size : Aeneas.Std.I32) :
    H × stream_h.Stream × Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 × Aeneas.Std.I32 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H × stream_h.Stream) :=
  fun (h2, s2, total_read, buf, state) => do
    if state = 3#i32
    then Aeneas.Std.Result.ok (none, h2, s2)
    else
      let total_read1 ←
        if state = 1#i32
        then Aeneas.Std.Result.ok max_size
        else Aeneas.Std.Result.ok total_read
      let i4 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
      let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i4 0#u8
      Aeneas.Std.Result.ok (some buf1, h2, s2)

/-- The port from its loop on. -/
def wholeRest {H : Type} (max_size : Aeneas.Std.I32) (go : WholeLoop H) (h : H) (s : stream_h.Stream)
    (size : Aeneas.Std.I64) : Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H × stream_h.Stream) :=
  Aeneas.Std.bind (stream.read_complete_bufsize s size max_size) fun bufsize =>
    Aeneas.Std.bind (go h s bufsize 0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32) (wholeEnd max_size)

/-- The loop as it stands. -/
def wholeLoop {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) : WholeLoop H :=
  fun h s bufsize total_read buf state =>
    stream.stream_read_complete_loop1 inst h s max_size bufsize total_read buf state

theorem wholeLoop_eq {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) :
    wholeLoop inst max_size = wholeRound inst max_size (wholeLoop inst max_size) := by
  funext h s bufsize total_read buf state
  unfold wholeLoop wholeRound
  rw [stream.stream_read_complete_loop1]

/-- The loop on the members of the stream, with the stream put together
after it. -/
def wholeApart {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) : WholeLoop H :=
  fun h s1 bufsize total_read buf state => do
    let (h2, sir, fbf, wbf, sf, gsf, cf, cf1, i4, i5, i6, i7, p, v, v1, o,
      o1, o2, o3, o4, b, b1, b2, b3, b4, b5, b6, b7, b8, b9, ml, mg, c, i8,
      i9, i10, i11, i12, i13, i14, v2, total_read, buf, state) ←
      stream.stream_read_complete_loop0 inst h s1.info
        s1.fill_buffer s1.write_buffer s1.seek s1.get_size s1.control
        s1.close s1.pos s1.eof s1.mode s1.stream_origin s1.priv_
        s1.url s1.path s1.effective_url s1.mime_type s1.server_filename
        s1.demuxer s1.lavf_type s1.streaming s1.seekable s1.fast_skip
        s1.is_network s1.is_local_fs s1.is_directory s1.is_regular
        s1.access_references s1.allow_partial_read s1.autoprobed
        s1.log s1.global s1.cancel s1.total_unbuffered_read_bytes
        s1.total_stream_seeks s1.requested_buffer_size s1.buf_start
        s1.buf_cur s1.buf_end s1.buffer_mask s1.buffer max_size bufsize
        total_read buf state
    Aeneas.Std.Result.ok (h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5 i6
      i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8 i9
      i10 i11 i12 i13 i14 v2, total_read, buf, state)

theorem bind_under {γ δ ε : Type} {x : Aeneas.Std.Result δ} {f : δ → Aeneas.Std.Result ε}
    {g : ε → Aeneas.Std.Result γ} {f' : δ → Aeneas.Std.Result γ} (h : ∀ a, Aeneas.Std.bind (f a) g = f' a) :
    Aeneas.Std.bind (Aeneas.Std.bind x f) g = Aeneas.Std.bind x f' :=
  (Aeneas.Std.bind_assoc _ _ _).trans (congrArg (Aeneas.Std.bind x) (funext h))

theorem wholeApart_eq {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) :
    wholeApart inst max_size = wholeRound inst max_size (wholeApart inst max_size) := by
  funext h s bufsize total_read buf state
  conv => lhs; unfold wholeApart; rw [stream.stream_read_complete_loop0]
  unfold wholeRound
  by_cases h0 : state = 0#i32
  · rw [if_pos h0, if_pos h0]
    refine bind_under fun x1 => bind_under fun x2 => bind_under fun x3 => bind_under fun x4 => ?_
    refine bind_under fun x5 => ?_
    cases s
    refine bind_under fun x6 => bind_under fun x7 => bind_under fun x8 => ?_
    by_cases h1 : x8 = 0#i32
    · rw [if_pos h1, if_pos h1]
      refine bind_under fun x9 => bind_under fun x10 => bind_under fun x11 => bind_under fun x12 => ?_
      rfl
    · rw [if_neg h1, if_neg h1]
      rfl
  · rw [if_neg h0, if_neg h0]
    cases s
    exact Aeneas.Std.bind_ok _ _

theorem wholeRest_loop {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (h1 : H) (s1 : stream_h.Stream)
    (size : Aeneas.Std.I64) :
    wholeRest max_size (wholeLoop inst max_size) h1 s1 size = (do
      let bufsize ← stream.read_complete_bufsize s1 size max_size
      let (h2, s2, total_read, buf, state) ←
        stream.stream_read_complete_loop1 inst h1 s1 max_size bufsize
          0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32
      if state = 3#i32
      then Aeneas.Std.Result.ok (none, h2, s2)
      else
        let total_read1 ←
          if state = 1#i32
          then Aeneas.Std.Result.ok max_size
          else Aeneas.Std.Result.ok total_read
        let i4 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
        let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i4 0#u8
        Aeneas.Std.Result.ok (some buf1, h2, s2)) := rfl

theorem wholeRest_apart {H : Type} (inst : host.Host H) (max_size : Aeneas.Std.I32) (h1 : H) (s1 : stream_h.Stream)
    (size : Aeneas.Std.I64) :
    wholeRest max_size (wholeApart inst max_size) h1 s1 size = (do
      let bufsize ← stream.read_complete_bufsize s1 size max_size
      let (h2, sir, fbf, wbf, sf, gsf, cf, cf1, i4, i5, i6, i7, p, v, v1, o,
        o1, o2, o3, o4, b, b1, b2, b3, b4, b5, b6, b7, b8, b9, ml, mg, c, i8,
        i9, i10, i11, i12, i13, i14, v2, total_read, buf, state) ←
        stream.stream_read_complete_loop0 inst h1 s1.info
          s1.fill_buffer s1.write_buffer s1.seek s1.get_size s1.control
          s1.close s1.pos s1.eof s1.mode s1.stream_origin s1.priv_
          s1.url s1.path s1.effective_url s1.mime_type s1.server_filename
          s1.demuxer s1.lavf_type s1.streaming s1.seekable s1.fast_skip
          s1.is_network s1.is_local_fs s1.is_directory s1.is_regular
          s1.access_references s1.allow_partial_read s1.autoprobed
          s1.log s1.global s1.cancel s1.total_unbuffered_read_bytes
          s1.total_stream_seeks s1.requested_buffer_size s1.buf_start
          s1.buf_cur s1.buf_end s1.buffer_mask s1.buffer max_size bufsize
          0#i32 (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) 0#i32
      if state = 3#i32
      then
        Aeneas.Std.Result.ok (none, h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5 i6
          i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8 i9
          i10 i11 i12 i13 i14 v2)
      else
        let total_read1 ←
          if state = 1#i32
          then Aeneas.Std.Result.ok max_size
          else Aeneas.Std.Result.ok total_read
        let i15 ← Aeneas.Std.lift (Aeneas.Std.IScalar.hcast .Usize total_read1)
        let buf1 ← Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 buf i15 0#u8
        Aeneas.Std.Result.ok (some buf1, h2, stream_h.Stream.mk sir fbf wbf sf gsf cf cf1 i4 i5
          i6 i7 p v v1 o o1 o2 o3 o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9 ml mg c i8
          i9 i10 i11 i12 i13 i14 v2)) :=
  congrArg (Aeneas.Std.bind _) (funext fun _ => bind_under fun _ => Aeneas.Std.bind_ok _ _)

/-- The text is no longer than the caller asked for, where it asked for 999
bytes or more. Of a stream whose size is not known, the C code reads up to
999 bytes at first, whatever `max_size` is, and hands them all back. -/
def ShortOf (max_size : Aeneas.Std.I32) (o : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ∀ t, o = some t → 999 ≤ max_size.val → ((t.val.length : Nat) : Int) ≤ max_size.val

/-- The function's own objects end where it returns. `S` is what else the body
leaves, which is to hold of the memory without them. -/
theorem Locals.pop_handed_keeps {γ : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M Agg}
    {g : Aeneas.Std.Result γ} {o : γ → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {f : γ → stream_h.Stream}
    {Q : γ → Prop} {S : Mem → γ → Prop} (hS : ∀ m' y, S m' y → S (killAll m' L) y)
    (hb : Sim (Ret fun x m' y => (Handed wd K d M s N0 (InBlocks L) ctx x (o y) m' (f y) ∧ Q y) ∧ S m' y) body M g) :
    Sim (Ret fun x m' y => (Handed wd K d m0 s N0 Nowhere ctx x (o y) m' (f y) ∧ Q y) ∧ S m' y)
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g := by
  have hN : ∀ {m' : Mem} {N'}, Moved M m' N0 N' (InBlocks L) → ∀ i ∈ N', i ∉ L := by
    intro m' N' hm i hi hl
    rcases hm.own i hi with h1 | h1
    · exact (h.apart i hl).1 h1
    · exact absurd (h.apart i hl).2.2 (by omega)
  have hk : ∀ {m' : Mem} {N'}, Moved M m' N0 N' (InBlocks L) → ∀ i ∈ L, ∀ h : i < m'.blocks.size,
      m'.blocks[i].live = true → m'.blocks[i].kind = .stack := fun hm i hi =>
    hm.stack (h.apart i hi).2.2 (h.stack i hi (h.apart i hi).2.2)
  have pop : ∀ {m' : Mem} {N'}, Moved M m' N0 N' (InBlocks L) → Moved m0 (killAll m' L) N0 N' Nowhere := by
    intro m' N' hm
    have hN' := hN hm
    have hx : Moved m' (killAll m' L) (L ++ N') N' Nowhere :=
      moved_killAll (by simp +contextual) (fun i hi => ⟨by simp [hi], hN' i hi⟩)
        (fun i hi hn => (List.mem_append.mp hi).resolve_right hn) (hk hm) _
    refine h.moved.trans (Moved.trans (hm.widen (by simp +contextual) (by simp +contextual) (fun i hi => ?_)
      (fun i hi hn => ?_) (fun i j hi => .inl (by simp only [List.mem_append]; exact .inl hi))) hx)
    · simp only [List.mem_append] at hi ⊢; tauto
    · simp only [List.mem_append, not_or] at hi hn; tauto
  have tree : ∀ {m' : Mem} {N'} {v'}, (∀ i ∈ L, ∀ h : i < m'.blocks.size, m'.blocks[i].live = true → m'.blocks[i].kind = .stack) →
      KeptIn init K m' → (∀ i ∈ N', i ∉ L) → Tree wd K d m' s v' N' →
      Tree wd K d (killAll m' L) s v' N' := by
    intro m' N' v' hks hkept hN' hT
    have hx' : Moved m' (killAll m' L) L [] Nowhere :=
      moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) hks _
    exact hT.moved hx' (hkept.off (fun i hi => (h.apart i hi).2.1) fun _ _ h => h.elim)
      (fun i hi => ⟨hN' i hi, fun _ h => h⟩)
  have kept : ∀ {m' : Mem} {N'}, Moved M m' N0 N' (InBlocks L) → KeptIn init K m' := fun hm =>
    h.kept.moved hm (fun i hi => (h.tree.apart i hi).2) (fun i j hi => (h.apart i hi).2.1)
  refine Sim.cut hb ?_
  rintro x m' ⟨y, hy, ⟨hq, hQ⟩, hs⟩
  refine Sim.step (run_popFrame_map m' L) (Sim.leaf ⟨y, hy, ⟨?_, hQ⟩, hS _ _ hs⟩)
  cases he : o y with
  | none =>
    rw [he] at hq
    obtain ⟨h1, N', h2, h3⟩ := hq
    exact ⟨h1, N', tree (hk h3) (kept h3) (hN h3) h2, pop h3⟩
  | some t =>
    rw [he] at hq
    obtain ⟨nb, h1, h2, h3, h4, h5, N', h6, h7, h8⟩ := hq
    have hnL : nb ∉ L := fun hc => absurd (h.apart nb hc).2.2 (by omega)
    have hk8 : ∀ i ∈ L, ∀ h : i < m'.blocks.size, m'.blocks[i].live = true → m'.blocks[i].kind = .stack := by
      intro i hi hlt hl
      have he : (without m' nb).blocks[i]'(by rw [without_size]; exact hlt) = m'.blocks[i] := by
        have := without_get m' nb i
        rw [if_neg (fun hc => hnL (by cases hc; exact hi)), Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem (by rw [without_size]; exact hlt)] at this
        exact Option.some.inj this
      have := hk h8 i hi (by rw [without_size]; exact hlt)
      rw [he] at this
      exact this hl
    have hx : Moved m' (killAll m' L) L [] Nowhere :=
      moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) hk8 _
    refine ⟨nb, h1, Nat.le_trans h.moved.size h2, h3.moved hx hnL, h4.moved hx,
      hx.region hnL (fun _ h => h) h5, N', tree hk8 ?_ (hN h8) h6, h7, ?_⟩
    · obtain ⟨g1, m0, g2, g3, g4⟩ := kept h8
      rw [without_size] at g1
      refine ⟨g1, m0, g2, ⟨by simpa [without_size] using g3.1, fun i hi => ?_⟩, g4⟩
      have := g3.2 i hi
      rw [without_get, if_neg (by have := h.kept.1 i (g4 i hi); omega)] at this
      exact this
    have hc : without (killAll m' L) nb = killAll (without m' nb) L := by
      have : (without (killAll m' L) nb).blocks = (killAll (without m' nb) L).blocks := by
        apply Array.ext_getElem?
        intro i
        rw [without_get, killAll_get, killAll_get, without_get]
        by_cases hi : nb = i
        · subst hi; simp [hnL]
        · simp [hi]
      cases h1 : without (killAll m' L) nb; cases h2 : killAll (without m' nb) L
      rw [h1, h2] at this
      simp only at this
      simp_all [without, killAll]
    rw [hc]
    exact pop h8

/-- The function's own objects end where it returns. -/
theorem Locals.pop_handed {γ : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M Agg}
    {g : Aeneas.Std.Result γ} {o : γ → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {f : γ → stream_h.Stream}
    {Q : γ → Prop} (hb : Sim (Ret fun x m' y => Handed wd K d M s N0 (InBlocks L) ctx x (o y) m' (f y) ∧ Q y) body M g) :
    Sim (Ret fun x m' y => Handed wd K d m0 s N0 Nowhere ctx x (o y) m' (f y) ∧ Q y)
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g := by
  refine Sim.mono (h.pop_handed_keeps (ctx := ctx) (o := o) (f := f) (Q := Q) (S := fun _ _ => True) (fun _ _ _ => trivial) (Sim.mono hb ?_)) ?_
  · rintro x m' ⟨y, hy, hq⟩
    exact ⟨y, hy, hq, trivial⟩
  · rintro x m' ⟨y, hy, hq, -⟩
    exact ⟨y, hy, hq⟩

/-- As `Locals.pop_handed`, where the body also says how the world is seen. -/
theorem Locals.pop_handed_seen {γ H : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M Agg}
    {g : Aeneas.Std.Result γ} {o : γ → Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)} {f : γ → stream_h.Stream}
    {Q : γ → Prop} {sees : Nat → H → Prop} {st : γ → H}
    (hb : Sim (Ret fun x m' y => (Handed wd K d M s N0 (InBlocks L) ctx x (o y) m' (f y) ∧ Q y) ∧
      sees m'.world (st y)) body M g) :
    Sim (Ret fun x m' y => (Handed wd K d m0 s N0 Nowhere ctx x (o y) m' (f y) ∧ Q y) ∧ sees m'.world (st y))
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g :=
  h.pop_handed_keeps (S := fun m' y => sees m'.world (st y)) (fun _ _ h => h) hb

end StreamGen
end Equiv
