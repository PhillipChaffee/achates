import StreamEquiv.CreateTail

/-!
# The stream that `stream_create_instance` gives back

`Opened` says what the memory holds from the moment the new stream has its
backend and its ring: the stream is a tree of new blocks (or of those of the
streams it was given), and the caller's blocks are as they were. It holds
after each message (`Opened.unchanged`), gives what the end of the function
reads, and ends in what the function leaves (`Opened.created`).
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- A stream that was made allows partial reads just where the flags of the
open ask for them (`STREAM_ALLOW_PARTIAL_READ`): no backend changes it. -/
def PartialAs (flags : Aeneas.Std.I32) (o : Option stream_h.Stream) : Prop :=
  ∀ v, o = some v → v.allow_partial_read = (flags &&& 128#i32 != 0#i32)

section

variable {m M M' : Mem} {b : Nat} {c : CStream} {ip gp : Ptr} {init : Achates.M Unit} {wd : World} {K : Nat → Prop}
  {G : List Nat} {v : stream_h.Stream}

/-- The stream `v` in the block `b`, made and opened since the memory was `m`. -/
def Opened (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (b : Nat)
    (v : stream_h.Stream) (M : Mem) : Prop :=
  ∃ d K' N, KeptIn init K' M ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧
    Tree wd K' d M (.obj b 0) v N ∧ (∀ i ∈ N, m.blocks.size ≤ i ∨ i ∈ G) ∧ OthersAre N m.blocks.size M ∧
    (∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?) ∧ m.blocks.size ≤ M.blocks.size ∧ ParentsIn M

theorem OthersAre.unchanged {N : List Nat} {k : Nat} (h : OthersAre N k M) (hU : Unchanged M M') :
    OthersAre N k M' := by
  intro i blk hi hb hl
  obtain ⟨h1, he⟩ := Array.getElem?_eq_some_iff.mp hb
  by_cases hi' : i < M.blocks.size
  · have hb' := hb
    rw [hU.2.1 i hi'] at hb'
    refine (h i blk hi (by rw [Array.getElem?_eq_getElem hi']; exact hb') hl).imp_right ?_
    rintro ⟨r, hr, ht⟩
    refine ⟨r, hr, inTree_keep ht fun j x hx _ => ?_⟩
    obtain ⟨h2, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
    exact hU.2.1 j h2
  · have := hU.2.2 i h1 (by omega)
    rw [he, hl] at this
    cases this

theorem Opened.unchanged (h : Opened init wd K G m b v M) (hU : Unchanged M M') : Opened init wd K G m b v M' := by
  obtain ⟨d, K', N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hm : Moved M M' [] [] Nowhere := moved_unchanged hU [] Nowhere
  refine ⟨d, K', N, h1.moved hm (by simp) (fun _ _ h => h.elim), h2, h3,
    h4.moved hm (h1.off (by simp) fun _ _ h => h.elim) (fun i _ => ⟨by simp, fun _ h => h.elim⟩), h5, h6.unchanged hU,
    fun i hi => ?_, Nat.le_trans h8 hU.1, h9.unchanged hU⟩
  rw [hU.2.1 i (by omega), ← h7 i hi, Array.getElem?_eq_getElem]

theorem Opened.at (h : Opened init wd K G m b v M) : ∃ K' q pp, At wd.names K' M b v (numsOf v) q pp := by
  obtain ⟨d, K', N, -, -, -, ⟨⟨b', r, pp, P, he, -, hA, -⟩, -⟩, -⟩ := h
  cases he
  exact ⟨K', _, pp, hA⟩

theorem Opened.add (h : Opened init wd K G m b v M) (o : Nat) (ho : o ≤ 224) :
    (Ptr.add (.obj b 0) 1 (o : Int)).run M = .ok (.obj b o, M) := by
  obtain ⟨_, _, _, hA⟩ := h.at
  exact hA.struct.add o ⟨by omega, by omega⟩

theorem Opened.seekable (h : Opened init wd K G m b v M) :
    (Mem.loadBits (.obj b 144) 1 1).run M = .ok (v.seekable.toNat, M) := by
  obtain ⟨_, _, _, hA⟩ := h.at
  exact hA.load_seekable

theorem Opened.seek (h : Opened init wd K G m b v M) :
    (Mem.load Ptr (.obj b 24)).run M = .ok (fn_backend_SeekFn v.seek, M) := by
  obtain ⟨_, _, _, hA⟩ := h.at
  exact hA.load_seek

theorem Opened.log (h : Opened init wd K G m b v M) : ∃ c, (Mem.load Ptr (.obj b 152)).run M = .ok (c, M) := by
  obtain ⟨_, _, _, hA⟩ := h.at
  obtain ⟨c, hc, -⟩ := hA.load_log
  exact ⟨c, hc⟩

/-- A text of the stream's that may be missing, as the messages take it. -/
def TextOr (M : Mem) (p : Ptr) : Option FText → Prop
  | none => p = .null
  | some s => p ≠ .null ∧ IsCStr M p s.deref

theorem textOr_of {K' : Nat → Prop} {o : Int} {x : Option FText}
    (h : OptStrIn K' M (.obj b 0) o (x.map (·.val))) :
    ∃ p, (Mem.load Ptr (.obj b o)).run M = .ok (p, M) ∧ TextOr M p x := by
  cases x with
  | none => exact ⟨.null, by simpa using (show FieldIs M (.obj b 0) o Ptr .null from h).reads.2, rfl⟩
  | some s =>
    obtain ⟨i, j, h1, h2, -⟩ := h
    exact ⟨_, by simpa using h1.reads.2, Ptr.noConfusion, by rw [IsCStr, Tree.deref_val]; exact h2⟩

theorem Opened.mime (h : Opened init wd K G m b v M) :
    ∃ p, (Mem.load Ptr (.obj b 112)).run M = .ok (p, M) ∧ TextOr M p v.mime_type := by
  obtain ⟨_, _, _, hA⟩ := h.at
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hA.fixed
  exact textOr_of h

theorem Opened.server (h : Opened init wd K G m b v M) :
    ∃ p, (Mem.load Ptr (.obj b 120)).run M = .ok (p, M) ∧ TextOr M p v.server_filename := by
  obtain ⟨_, _, _, hA⟩ := h.at
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hA.fixed
  exact textOr_of h

/-- `!!s->seek`, on both sides. -/
theorem has_seek_is (v : stream_h.Stream) : backend.has_seek v = .ok (fn_backend_SeekFn v.seek != Ptr.null) := by
  unfold backend.has_seek
  cases v.seek <;> rfl

/-- The second of two writes of the same bytes is the one that stays. -/
theorem write_again (d x y : Array MByte) (o : Nat) (hs : x.size = y.size) : write (write d o x) o y = write d o y := by
  refine Array.ext_getElem? fun i => ?_
  simp only [getElem?_write, size_write, hs]
  split <;> rfl

/-- A write leaves every block in the tree it was in. -/
theorem inTree_wr {r i : Nat} (h : InTree M r i) (rb : Nat) {ro : Int} (h0 : 0 ≤ ro) (x : Array MByte) :
    InTree (wr M rb ro x) r i := by
  induction h with
  | root => exact .root
  | child hb hl hk hp _ ih =>
    obtain ⟨blk', h1, h2, -⟩ := Tree.wr_block M rb x h0 hb
    exact .child h1 (by rw [← h2] at hl; exact hl) (by rw [← h2] at hk; exact hk) (by rw [← h2] at hp; exact hp) ih

/-- `*ret = s`. -/
theorem Opened.created {rb : Nat} {ro : Int} (h : Opened init wd K G (wr m rb ro (CVal.encode Ptr.null)) b v M)
    (hr : AccessOk m rb ro 8 8 true) (hK : ¬ K rb) (hG : rb ∉ G) :
    ∃ M', (Mem.store (.obj rb ro) (Ptr.obj b 0)).run M = .ok ((), M') ∧
      Created init wd K G m rb ro M' (some v) := by
  obtain ⟨d, K', N, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hrb : rb < m.blocks.size := accessOk_lt hr
  rw [wr_size] at h3 h5 h6 h7 h8
  have hK' : ¬ K' rb := fun h => (h3 rb h).elim hK (by omega)
  have hN : rb ∉ N := fun h => (h5 rb h).elim (by omega) hG
  have hacc : AccessOk M rb ro 8 8 true := by
    have := (accessOk_wr m rb ro (CVal.encode Ptr.null) rb ro 8 8 true).2 hr
    unfold AccessOk at this ⊢
    rwa [h7 rb hrb]
  have hm : Moved M (wr M rb ro (CVal.encode (Ptr.obj b 0))) [rb] [rb] Nowhere := moved_wr (by simp) _ _ _
  refine ⟨wr M rb ro (CVal.encode (Ptr.obj b 0)), (run_store_if _ _ _ _ rfl).trans (if_pos hacc), .obj b 0,
    fun i hi => ?_, by rw [wr_size]; exact h8, h9.moved hm, d, K', N, h1.moved hm (by simpa using hK') (fun _ _ h => h.elim),
    h2, h3, h4.moved hm (h1.off (by simpa using hK') fun _ _ h => h.elim)
      (fun i hi => ⟨fun he => hN (List.mem_singleton.mp he ▸ hi), fun _ h => h.elim⟩), h5, fun i blk hi hb hl => ?_⟩
  · rw [wr_getElem?, h7 i hi, wr_getElem?, wr_getElem?]
    split
    · next hc =>
      cases m.blocks[i]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some]
        rw [write_again _ _ _ _ (by rfl)]
    · rfl
  · have hne : rb ≠ i := by omega
    rw [wr_getElem?, if_neg (fun h => hne h.2)] at hb
    refine (h6 i blk hi hb hl).imp_right ?_
    rintro ⟨r, hr', ht⟩
    exact ⟨r, hr', inTree_wr ht rb (by unfold AccessOk at hacc; split at hacc <;> first | exact hacc.2.1 | exact hacc.elim) _⟩

/-- A stream with no ring yet, and the size its first one is to have. -/
def NoRing (v : stream_h.Stream) : Prop :=
  v.buf_start = 0#u32 ∧ v.buf_cur = 0#u32 ∧ v.buf_end = 0#u32 ∧ v.buffer_mask = 0#u32 ∧ v.buffer.val = [] ∧
    2 ^ 12 ≤ v.requested_buffer_size.val ∧ v.requested_buffer_size.val ≤ 2 ^ 24

/-- What the first ring is made from, once a backend has opened the stream, and
what stands when it is made. -/
theorem NewSt.open_ready {ob ub pb : Nat} {s0 : Slot} {ut pt : List Aeneas.Std.U8} {v' : stream_h.Stream}
    (h : NewSt m b c ip gp [(ob, s0), (ub, txtS (some b) ut), (pb, txtS (some b) pt)] M)
    (hp : ParentsIn m) (hK : KeptIn init K m) (hv : NoRing v)
    (ho : OpenLeft init wd (withTexts K ub pb) G M b c ip gp v 1 M' v') (hbG : b ∉ G) :
    ∃ c', ParentsIn M' ∧ StaticsReady init M' ∧ (∃ blk, M'.blocks[b]? = some blk ∧ streamS c' (headCells ip gp) blk) ∧
      (c'.start = 0 ∧ c'.cur = 0 ∧ c'.stop = 0 ∧ c'.mask = 0 ∧ c'.buffer = .null) ∧
      c'.ask = imI32 v'.requested_buffer_size ∧ NoRing v' ∧ v'.allow_partial_read = v.allow_partial_read ∧
      ∀ (M2 : Mem) (k : Aeneas.Std.U32) (buf : FText) (nb : Nat),
        Heap M' 0 b (openRim b) [(b, streamS (ringC c' k (.obj nb 0)) (headCells ip gp)),
          (nb, objS (some b) buf.val.length [])] M2 →
        Ring M2 nb buf.val 0 k.val → Moved M' M2 [b] [b, nb] Nowhere →
        Opened init wd K G m b (ringV v' k buf) M2 := by
  obtain ⟨R, c', hR, hW, hd, -, h1⟩ := ho
  obtain ⟨k1, k2, k3, K', d, P, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := h1 rfl
  obtain ⟨⟨t1, -⟩, t2, -⟩ := h.texts
  have hH := h.opened hR hW
  have hbm : m.blocks.size ≤ b := by simpa using h.world.root.1
  have hbK : ¬ withTexts K ub pb b := by
    rintro (h1 | h1 | h1)
    · have := hK.1 _ h1; omega
    · exact h.texts.1.2.1 h1.symm
    · exact h.texts.2.2.1 h1.symm
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := hv
  have hnum := congrArg Prod.fst k2
  have hreq := congrArg (fun x => x.2.1) k2
  have hpart := congrArg (fun x => x.2.2) k2
  dsimp only at hnum hreq hpart
  have y1 : v'.buf_start = 0#u32 := (congrArg Nums.start hnum).trans z1
  have y2 : v'.buf_cur = 0#u32 := (congrArg Nums.cur hnum).trans z2
  have y3 : v'.buf_end = 0#u32 := (congrArg Nums.stop hnum).trans z3
  have y4 : v'.buffer_mask = 0#u32 := (congrArg Nums.mask hnum).trans z4
  refine ⟨c', hW.parents, k4.ready, hW.ent (j := 0) rfl, ⟨by rw [k7.start, y1]; rfl, by rw [k7.cur, y2]; rfl,
    by rw [k7.stop, y3]; rfl, by rw [k7.mask, y4]; rfl, k1⟩, k7.ask, ⟨y1, y2, y3, y4, by rw [k3]; exact z5, by rw [hreq]; exact z6⟩, hpart,
    fun M2 k buf nb hW1 hRing hM => ?_⟩
  obtain ⟨j1, j2, j3⟩ := opened_ring hp (R := (⟨[], fun _ => False, fun _ => False⟩ : Rim).and R) (R' := R) (fun i hi => hi.resolve_left id) (fun i hi => hi.resolve_left id) hH rfl hd
    h.world.size h.world.root.2.1 hbK hbG k4 k6 k7 k8 k9 k10 k11 k12 hW1 hRing hM
  have s1 := h.world.size
  have s2 := hW.size
  have s3 := hW1.size
  refine ⟨d, K', _, j1, fun i hi => k5 i (.inl hi), fun i hi => ?_, j2, ?_, j3, fun i hi => ?_, by omega, hW1.parents⟩
  · rcases k6 i hi with (h | rfl | rfl) | h
    · exact .inl h
    · exact .inr t1
    · exact .inr t2
    · exact .inr (by omega)
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact .inl hbm
    · refine .inl ?_
      have := (hW1.ent_at (j := 1) rfl).1
      rcases this with h | h
      · obtain rfl := List.mem_singleton.mp h; exact hbm
      · omega
    · exact (k10 i hi).1.imp_left (by omega)
  · rw [hW1.old i (by omega) (fun h => by obtain rfl := List.mem_singleton.mp h; omega),
      hH.old i hi List.not_mem_nil]

/-- The streams an open is given are none it makes. -/
theorem ArgsAt.apart {p : Ptr} {a : stream_h.StreamOpenArgs} (h : ArgsAt wd K G m b p a) : b ∉ G := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  cases hs : a.special_arg with
  | Null => rw [hs] at h; rw [h.2]; exact List.not_mem_nil
  | Bstr w => rw [hs] at h; rw [h.1]; exact List.not_mem_nil
  | Concat w => rw [hs] at h; exact h.1

/-- `s->seekable == !!s->seek`. -/
theorem seek_flag (x y : Bool) : (SInt.ofBool 32 (x.toNat != 0) == SInt.ofBool 32 (!(!y))) = decide (x = y) := by
  cases x <;> cases y <;> decide

theorem massert_no {p : Prop} [Decidable p] (h : ¬ p) {γ : Type} (k : Unit → Aeneas.Std.Result γ) :
    Aeneas.Std.bind (Aeneas.Std.massert p) k = .fail .assertionFailure := by
  simp [Aeneas.Std.massert, h]

/-- The stream as the port puts it together again. -/
theorem stream_again (v : stream_h.Stream) :
    stream_h.Stream.mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
      v.stream_origin v.priv_ v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer v.lavf_type
      v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory v.is_regular v.access_references
      v.allow_partial_read v.autoprobed v.log v.global v.cancel v.total_unbuffered_read_bytes v.total_stream_seeks
      v.requested_buffer_size v.buf_start v.buf_cur v.buf_end v.buffer_mask v.buffer = v := by
  cases v
  rfl

theorem Opened.ready (h : Opened init wd K G m b v M) : StaticsReady init M := by
  obtain ⟨_, _, _, h, -⟩ := h
  exact h.ready

end

end Equiv.StreamGen
