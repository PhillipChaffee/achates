import StreamEquiv.CreateHeap
import StreamEquiv.Backends
import StreamEquiv.CbSteps
import Equiv.Closing

/-!
# The ends of `stream_create_instance`

What the proof of `stream_create_instance` takes of its calls to `talloc_free`
and of the two ways it ends: with no stream, and with the stream that a
backend opened.
-/

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

section

variable {m M M' : Mem} {b : Nat} {c : CStream} {ip gp : Ptr} {E : List (Nat × Slot)}
  {α β : Type} {P : α → Mem → β → Prop} {γ : Type}

theorem no_match : stream_h.STREAM_NO_MATCH = i32 (SInt.ofInt 32 (-2)) := by
  unfold stream_h.STREAM_NO_MATCH
  rfl

theorem unsafe_is : stream_h.STREAM_UNSAFE = i32 (SInt.ofInt 32 (-3)) := by
  unfold stream_h.STREAM_UNSAFE
  rfl

theorem error_is : stream_h.STREAM_ERROR = i32 (0 : I32) := by
  unfold stream_h.STREAM_ERROR
  rfl

/-- A call that made nothing but dead blocks made only the world's. -/
theorem grown_unchanged (h : Unchanged m M) : Host.WorldGrown m M := by
  refine ⟨h.1, h.2.1, fun i blk hi hb hl => ?_⟩
  obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  rw [h.2.2 i h1 hi] at hl
  cases hl

/-- `talloc_free` of a stream that has only been made, by a function whose
destructor does not depend on the fuel. -/
theorem NewSt.freed {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
    (h : NewSt m b c ip gp E M) (hp : ParentsIn m) {run : Nat → Ptr → Ptr → Achates.M Unit}
    (h0 : ∀ f, run f = run 0) (hrun : ∀ M i, AesHeld M i → QuietRun M ((run 0 aesPrivDtor (.obj i 0)).run M))
    {k : Nat → Unit → Achates.M α}
    (hk : ∀ M', Host.WorldGrown m M' → ParentsIn M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => Talloc.ta_free_run (run f) (.obj b 0) >>= k f) M r := by
  simp only [h0]
  refine Sim.step_or (Q := fun _ M' => Host.WorldGrown m M' ∧ ParentsIn M') ?_ fun _ M' hq => hk M' hq.1 hq.2
  exact (h.free hp hrun).imp_left fun ⟨M', h1, h2⟩ => ⟨(), M', h1, h2⟩

/-- The length `stream_create_instance` compares with `INT_MAX / 8`. -/
theorem strlen_short {p : Ptr} {t : List Aeneas.Std.U8} (h : Region M p (t ++ [⟨0⟩])) (hz : ∀ x ∈ t, x ≠ 0#u8) :
    (Libc.strlen p).run M = .ok (UInt.ofNat 64 t.length, M) :=
  run_strlen ⟨h, fun x hx => (by
    intro he
    exact hz x hx (Aeneas.Std.UScalar.eq_of_val_eq (by simpa [toU8] using congrArg UInt8.toNat he)))⟩

/-- A path shorter than the model's `strdup` takes is not one of the lengths
that `stream_create_instance` turns away. -/
theorem long_url {n : Nat} (h : n < allocBound) : ¬ decide (UInt.ofNat 64 n > SInt.toU 64 (268435455 : I32)) = true := by
  have h1 : allocBound = 1048576 := by decide
  rw [decide_eq_true_eq]
  show ¬ (268435455#64 < BitVec.ofNat 64 n)
  have h2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have h3 : (268435455#64).toNat = 268435455 := by decide
  rw [BitVec.lt_def, h2, h3]
  omega

theorem NewSt.region (h : NewSt m b c ip gp E M) {p : Ptr} {t : List Aeneas.Std.U8} (hx : Region m p t) :
    Region M p t := region_frame hx h.old

theorem cI32_ne (x : Aeneas.Std.I32) : (Tree.cI32 x != 0) = (x != 0#i32) := by
  show (imI32 x != imI32 0#i32) = _
  rw [img_sbne32]
  by_cases h : x = 0#i32
  · rw [h]; rfl
  · rw [decide_eq_false h, Bool.not_false, bne_iff_ne.2 h]

theorem cI32_zero {x : Aeneas.Std.I32} (h : (!(imI32 x != 0)) = true) : x = 0#i32 := by
  have h1 := cI32_ne x
  rw [show Tree.cI32 x = imI32 x from rfl] at h1
  rw [h1] at h
  simpa using h

/-! ### What a backend's open is handed -/

section

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {ob ub pb : Nat} {s0 : Slot}
  {ut pt : List Aeneas.Std.U8}

/-- The blocks the backend may take to stay: the caller's, the URL and the
path. -/
abbrev withTexts (K : Nat → Prop) (ub pb : Nat) : Nat → Prop := fun i => K i ∨ i = ub ∨ i = pb

theorem NewSt.kept (h : NewSt m b c ip gp E M) (hK : KeptIn init K m) : KeptIn init K M := by
  obtain ⟨h1, m0, h2, h3, h4⟩ := hK
  have hsz := h.world.size
  refine ⟨fun i hi => by have := h1 i hi; omega, m0, h2, ⟨by have := h3.1; omega, fun i hi => ?_⟩, h4⟩
  have := h3.1
  rw [h.world.old i (by omega) List.not_mem_nil, h3.2 i hi]

theorem NewSt.texts (h : NewSt m b c ip gp [(ob, s0), (ub, txtS (some b) ut), (pb, txtS (some b) pt)] M) :
    (m.blocks.size ≤ ub ∧ ub ≠ b ∧ ∃ blk, M.blocks[ub]? = some blk ∧ txtS (some b) ut blk) ∧
      (m.blocks.size ≤ pb ∧ pb ≠ b ∧ ∃ blk, M.blocks[pb]? = some blk ∧ txtS (some b) pt blk) := by
  have h2 := h.world.ents _ (show (ub, txtS (some b) ut) ∈ _ by simp)
  have h3 := h.world.ents _ (show (pb, txtS (some b) pt) ∈ _ by simp)
  have hn := h.world.apart
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or] at hn
  exact ⟨⟨by simpa using h2.1.1, fun he => hn.1.2.1 he.symm, h2.2⟩, ⟨by simpa using h3.1.1, fun he => hn.1.2.2.1 he.symm, h3.2⟩⟩

theorem NewSt.kept_texts (h : NewSt m b c ip gp [(ob, s0), (ub, txtS (some b) ut), (pb, txtS (some b) pt)] M)
    (hK : KeptIn init K m) : KeptIn init (withTexts K ub pb) M := by
  obtain ⟨⟨-, -, x1, hx1, -⟩, -, -, x2, hx2, -⟩ := h.texts
  obtain ⟨h1, m0, h2, h3, h4⟩ := h.kept hK
  refine ⟨fun i hi => ?_, m0, h2, h3, fun i hi => .inl (h4 i hi)⟩
  rcases hi with hi | rfl | rfl
  · exact h1 i hi
  · exact (Array.getElem?_eq_some_iff.mp hx1).1
  · exact (Array.getElem?_eq_some_iff.mp hx2).1

/-- The arguments of the open, seen from the stream it is given. -/
theorem NewSt.args {rb : Nat} {p : Ptr} {a : stream_h.StreamOpenArgs}
    (h : NewSt m b c ip gp [(ob, s0), (ub, txtS (some b) ut), (pb, txtS (some b) pt)] M)
    (hp : ParentsIn m) (hK : KeptIn init K m) (hr : ¬ K rb) (ha : ArgsAt wd K G m rb p a) :
    ArgsAt wd (withTexts K ub pb) G M b p a := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := h.texts
  obtain ⟨x, hx, hs⟩ := h.world.ent (j := 0) rfl
  obtain ⟨A', -, hm⟩ := h.world.moved rfl hp (fun _ h => h) (fun _ h => h) (fun blk hb => by
    obtain rfl := Option.some.inj (hb.symm.trans hx)
    exact hs.2.2.2.2.2.2.1) [rb]
  refine ha.moved hm (fun i hi => ⟨hK.1 i hi, fun he => hr (he ▸ hi)⟩) (fun i hi => .inl hi) (fun i hi => ?_)
    (.inr (by simpa using h.world.root.1))
  rcases hi with hi | rfl | rfl
  · exact .inl hi
  · exact .inr h1
  · exact .inr h2

/-- The stream `stream_create_instance` hands to a backend. -/
theorem NewSt.newborn {lp cq : Ptr} {a : stream_h.StreamOpenArgs} {si : backend.StreamInfoRef} {u pv : FText}
    {lg : msg.MpLog} {o ask : Aeneas.Std.I32} {refs : Bool} {y0 y1 : UInt8} {v : stream_h.Stream}
    (h : NewSt m b c ip gp [(ob, s0), (ub, txtS (some b) (u.val ++ [⟨0⟩])), (pb, txtS (some b) (pv.val ++ [⟨0⟩]))] M)
    (hK : KeptIn init K m)
    (hc : c = { madeC lp cq ub pb (imI32 (a.flags &&& 1#i32)) 0 (imI32 ask) y0 y1 with origin := imI32 o })
    (hv : v = originV (newV si u pv a lg 0#i32 ask refs) o)
    (hg : GlobalArg wd K m gp a.global) (hcq : Host.Named wd.names cq a.cancel.ptr)
    (h0 : FlagsAre y0 [false, false, false, false, false, false, false, refs])
    (h1 : FlagsAre y1 [a.flags &&& 128#i32 != 0#i32, a.sinfo.isNone])
    (h_ask : 2 ^ 12 ≤ ask.val ∧ ask.val ≤ 2 ^ 24) (hu : u.val.length + 8 < allocBound) (hpl : pv.val.length + 8 < allocBound)
    (hip : ip = infoPtr si) (huz : ∀ x ∈ u.val, x ≠ 0#u8) :
    Newborn init wd (withTexts K ub pb) M b c ip gp v := by
  obtain ⟨⟨k1, k2, k3⟩, k4, k5, k6⟩ := h.texts
  have hb : m.blocks.size ≤ b := by simpa using h.world.root.1
  have r1 : Region M (.obj ub 0) (u.val ++ [⟨0⟩]) := by obtain ⟨x, hx, hs⟩ := k3; exact hs.region hx
  have r2 : Region M (.obj pb 0) (pv.val ++ [⟨0⟩]) := by obtain ⟨x, hx, hs⟩ := k6; exact hs.region hx
  subst hc hv
  refine ⟨h.kept_texts hK, h.world.parents, h.world.ent (j := 0) rfl, ?_, ?_, ?_, hu, hpl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hip, huz⟩
  · rintro (h | h | h)
    · have := hK.1 _ h; omega
    · exact k2 h.symm
    · exact k5 h.symm
  · exact {
      fill := rfl, write := rfl, seek := rfl, size := rfl, control := rfl, close := rfl, mode := rfl, origin := rfl
      url := ⟨ub, 0, rfl, r1, .inr (.inl rfl)⟩, path := ⟨pb, 0, rfl, r2, .inr (.inr rfl)⟩
      effective := rfl, mime := rfl, server := rfl, demuxer := rfl, lavf := rfl, bits0 := h0, bits1 := h1, ask := rfl
      cancel := hcq, pos := rfl, eof := rfl, read := rfl, seeks := rfl, start := rfl, cur := rfl, stop := rfl, mask := rfl
      asks := ⟨Int.le_trans (by decide) h_ask.1, h_ask.2⟩
      held := by
        intro p hp i o he
        simp only [CStream.texts, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases he
        · exact heldBy_of_txtS k3
        · exact heldBy_of_txtS k6 }
  · exact hg.moved (fun i hi => .inl hi) fun i hi => h.world.old i (hK.1 i hi) List.not_mem_nil

end

/-- `demux_opts->access_references`, in the struct. -/
theorem flags_refs (refs : Bool) : FlagsAre (UInt8.ofNat (setBitsNat (0 : UInt8).toNat 7 1 (if refs = true then 1 else 0)))
    [false, false, false, false, false, false, false, refs] := by
  have h0 : FlagsAre 0 [false, false, false, false, false, false, false, false] := fun s b hs => by
    match s, hs with
    | 0, hs | 1, hs | 2, hs | 3, hs | 4, hs | 5, hs | 6, hs | 7, hs => cases hs; rfl
  exact flagsAre_set (s := 7) (f := refs) h0 (by decide) (by decide) (by cases refs <;> rfl)

/-- The buffer size `stream_opts` holds, as an `int`. -/
theorem ask_cast {n : Aeneas.Std.I64} (h : 2 ^ 12 ≤ n.val ∧ n.val ≤ 2 ^ 24) :
    2 ^ 12 ≤ (Aeneas.Std.IScalar.cast .I32 n).val ∧ (Aeneas.Std.IScalar.cast .I32 n).val ≤ 2 ^ 24 := by
  have h1 : (Aeneas.Std.IScalar.cast .I32 n).val = n.val := by
    refine Aeneas.Std.IScalar.val_mod_pow_inBounds .I32 n ?_ ?_ <;> simp <;> omega
  rw [h1]
  exact h

/-! ### The port's choice of an open -/

theorem instance_open2 {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream) (a : stream_h.StreamOpenArgs)
    {I : backend.StreamInfo} {f : backend.Open2Fn} (h2 : I.open2 = f) (hf : f ≠ .Null) :
    stream.instance_open inst h s I a = backend.call_open2 inst h f s a := by
  unfold stream.instance_open
  rw [h2]
  cases f <;> first | exact absurd rfl hf | rfl

theorem instance_open1 {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream) (a : stream_h.StreamOpenArgs)
    {I : backend.StreamInfo} (h2 : I.open2 = .Null) (ha : a.special_arg = .Null) :
    stream.instance_open inst h s I a =
      Aeneas.Std.bind (backend.call_open inst h I.«open» s) fun y => .ok (y.1, y.2.1, y.2.2, a) := by
  unfold stream.instance_open
  rw [h2, ha]
  rfl

theorem instance_open0 {H : Type} (inst : host.Host H) (h : H) (s : stream_h.Stream) (a : stream_h.StreamOpenArgs)
    {I : backend.StreamInfo} (h2 : I.open2 = .Null) (ha : a.special_arg ≠ .Null) :
    stream.instance_open inst h s I a = .ok (stream_h.STREAM_UNSUPPORTED, h, s, a) := by
  unfold stream.instance_open
  rw [h2]
  cases hs : a.special_arg with
  | Null => exact absurd hs ha
  | _ => rfl

/-- A pointer to a `special_arg` that is one. -/
theorem special_set {wd : World} {K : Nat → Prop} {G : List Nat} {q : Ptr} {x : backend.SpecialArg} (hx : x ≠ .Null)
    (h : SpecialAt wd K G M b q x) : ¬ (!(q != Ptr.null)) = true := by
  cases x with
  | Null => exact absurd rfl hx
  | Bstr w => obtain ⟨-, i, o, _, rfl, -⟩ := h; exact fun h => by simp at h
  | Concat w => obtain ⟨-, i, rfl, -⟩ := h; exact fun h => by simp at h

/-- No backend was asked. -/
theorem Newborn.unopened {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {v : stream_h.Stream}
    (h : Newborn init wd K m b c ip gp v) {r : I32} (hr : r ≠ 1) : OpenLeft init wd K G m b c ip gp v r m v :=
  h.opened_failed hr (h.begin (Begin.nil m) rfl).world rfl (fun _ h => h) (fun _ h => h)

theorem ne_ok {r : I32} (h : r ≠ 1) : (i32 r != stream_h.STREAM_OK) = true := by
  rw [open_ok, bne_iff_ne]
  exact fun he => h (by cases r; cases (show _ = _ from congrArg Aeneas.Std.IScalar.bv he); rfl)

/-- The memory of the caller once a backend has had the stream. -/
theorem NewSt.opened (h : NewSt m b c ip gp E M) {R : Rim} {c' : CStream} (hR : R.own = [b])
    (hW : Heap M 0 b R [(b, streamS c' (headCells ip gp))] M') :
    Heap m 0 b ((⟨[], fun _ => False, fun _ => False⟩ : Rim).and R) ((b, streamS c' (headCells ip gp)) :: E) M' := by
  have hn := h.world.apart
  simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
  refine (h.heap_call rfl hW (fun i hi => ⟨.inr ?_, fun h => h⟩) (List.sublist_cons_self _ _) fun e he hx => ?_).world
  · rw [hR] at hi
    obtain rfl := List.mem_singleton.mp hi
    simpa using h.world.root.1
  · rw [hR] at hx
    exact hn.1 e he (List.mem_singleton.mp hx)

/-- `talloc_free` of a stream that no backend opened. -/
theorem NewSt.freed_open {P : α → Mem → Aeneas.Std.Result γ → Prop} {x : Aeneas.Std.Result γ} {init : Achates.M Unit}
    {wd : World} {K : Nat → Prop} {G : List Nat} {v v' : stream_h.Stream} {r : I32}
    (h : NewSt m b c ip gp E M) (hp : ParentsIn m) (ho : OpenLeft init wd K G M b c ip gp v r M' v') (hr : r ≠ 1)
    {run : Nat → Ptr → Ptr → Achates.M Unit}
    (h0 : ∀ f, run f = run 0) (hrun : ∀ M i, AesHeld M i → QuietRun M ((run 0 aesPrivDtor (.obj i 0)).run M))
    {k : Nat → Unit → Achates.M α}
    (hk : ∀ M', Host.WorldGrown m M' → ParentsIn M' → Sim P (fun f => k f ()) M' x) :
    Sim P (fun f => Talloc.ta_free_run (run f) (.obj b 0) >>= k f) M' x := by
  obtain ⟨R, c', hR, hW, ⟨d1, d2, d3⟩, hf, -⟩ := ho
  have hH := h.opened hR hW
  obtain ⟨blk, hb, hs⟩ := hH.ent (j := 0) rfl
  simp only [h0]
  refine Sim.step_or (Q := fun _ M' => Host.WorldGrown m M' ∧ ParentsIn M') ?_ fun _ M' hq => hk M' hq.1 hq.2
  refine (hH.free_all rfl hp (fun i h => h.elim id (hf hr i)) ⟨blk, hb, hs.1, hs.2.2.2.2.1⟩
    (fun i j hi hj => d1 i j (hi.resolve_left id) (hj.resolve_left id)) (fun h => h.elim id d2)
    (fun i blk d hi => d3 i blk d (hi.resolve_left id)) hrun).imp_left fun ⟨M', h1, h2⟩ => ⟨(), M', h1, h2⟩

end

end Equiv.StreamGen
