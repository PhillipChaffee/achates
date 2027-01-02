import Equiv.HostSeenMore
import Equiv.InwardMisc
import Equiv.SimSeen
import StreamEquiv.TreeStill

/-!
# A backend's other functions in a world that goes on between calls

The functions of `StreamEquiv/TreeStill.lean` and `StreamEquiv/TreeWrite.lean`
that call the outside, each with the contracts of `Equiv/HostSeen.lean`: what
the number of the world is seen as before the call and after it is the port's
state then. The other three (`bs_seek`, and `get_size` of `stream_bstr.c` and
of `stream_concat.c`) call nothing outside.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The end of a function's locals leaves the world outside as it was. -/
theorem _root_.Equiv.Left.seen {α γ H : Type} {sees : Nat → H → Prop} {ps : List Ptr} {R : α → Mem → γ → Prop} {a : α} {M : Mem}
    {r : Aeneas.Std.Result γ} {f : γ → H} (h : Left ps R a M r) (hs : ∀ y, r = .ok y → sees M.world (f y)) :
    Left ps (fun a m y => R a m y ∧ sees m.world (f y)) a M r := by
  obtain ⟨y, hy, M', hrun, hR⟩ := h
  exact ⟨y, hy, M', hrun, hR, seen_carry (hs y hy) (Mem.popFrame.inward ps M () M' hrun)⟩

variable {H : Type} {sees : Nat → H → Prop} (inst : host.Host H) {init : Achates.M Unit} {wd : World} {K : Nat → Prop}
  {d : Nat}

/-- `file_size_made` in a world that goes on. -/
theorem file_size_made_seen (h : H) [Stream.Ext.fstat]
    (contract_fstat : Host.Seen.fstat sees Stream.Ext.fstat.call inst.fstat) {m : Mem} (h_sees : sees m.world h) {b q : Nat} {fd : I32} {s : Bool}
    (h1 : FieldIs m (.obj b 0) 80 Ptr (.obj q 0)) (h2 : FieldIs m (.obj q 0) 0 I32 fd)
    (h3 : BitsAre m (.obj b 0) 144 1 1 s.toNat) :
    Equal (fun r m' y => (Unchanged m m' ∧ y.1 = i64 r) ∧ sees m'.world y.2)
      (fun fuel => Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)) m (fileSize inst h (i32 fd) s) := by
  refine Sim.equal ?_
  sim_unfold
  carry refine Sim.step_ex (Begin.alloca (Begin.nil m) (j := 0) rfl (by decide)) fun M0 hS => ?_
  replace hS := hS.st (n := 1) rfl
  refine Sim.body ?_
  obtain ⟨q', e1, e2⟩ := fieldIs_of_block (hS.world.old b (fieldIs_lt h1)) h1
  refine Sim.step e1 ?_
  sim_norm
  refine Sim.step e2 ?_
  sim_norm
  carry refine Sim.step_ex (hS.undefine (j := 0) rfl) fun M1 hS => ?_
  sim_norm
  refine Sim.step ((fieldIs_of_block (hS.world.old q (fieldIs_lt h2)) h2).load0) ?_
  sim_norm
  unfold fileSize
  replace hS : St (Still m 1) m.blocks.size [rawS 144 8] M1 := hS
  refine Sim.call (contract_fstat M1 h fd _ h_sees (hS.writable (j := 0) rfl)) (by sim_fuel_mono) ?_
  rintro r M2 ⟨⟨ok, md, sz⟩, h4⟩ - ⟨⟨hU, ho, hf⟩, h_sees⟩
  replace hS := hS.call_filled (j := 0) rfl hU
  replace hS : St (Still m 1) m.blocks.size [rawS 144 8] M2 := hS
  dsimp only at ho hf ⊢
  have hend : ∀ (x : I64) (y : Aeneas.Std.I64), y = i64 x → Sim (Left [Ptr.obj (m.blocks.size + 0) 0] fun r m' (y : Aeneas.Std.I64 × H) => (Unchanged m m' ∧ y.1 = i64 r) ∧ sees m'.world y.2)
      (fun _ => (pure x : Achates.M I64)) M2 (.ok (y, h4)) := fun x y he =>
    Sim.leaf ((hS.left rfl rfl fun _ hU => ⟨hU, he⟩).seen fun _ hy => by
      cases Aeneas.Std.Result.ok_injective hy
      exact h_sees)
  sim_norm
  refine Sim.ite (fun hr => ?_) (fun hr => ?_)
  rotate_left
  · rw [if_neg fun h => hr ((found_test ho).mpr h.1)]
    exact hend _ _ rfl
  have hok : ok = true := (found_test ho).mp hr
  obtain ⟨⟨t1, f1, f2⟩, t2, f3, f4⟩ := hf hok
  sim_norm
  refine Sim.step f1 ?_
  sim_norm
  refine Sim.step f2 ?_
  sim_norm
  rw [mode_test md (k' := 32768#u32) rfl]
  have hread : ((md &&& 61440#u32) = 32768#u32 ∨ s = true) →
      Sim (Left [Ptr.obj (m.blocks.size + 0) 0] fun r m' (y : Aeneas.Std.I64 × H) => (Unchanged m m' ∧ y.1 = i64 r) ∧ sees m'.world y.2)
        (fun _ => do
          let t10 ← (Ptr.obj (m.blocks.size + 0) 0).add 1 48
          let t11 ← Mem.load I64 t10
          if decide (t11 ≥ SInt.toS 64 (0 : I32)) = true then do
              let t12 ← (Ptr.obj (m.blocks.size + 0) 0).add 1 48
              Mem.load I64 t12
            else pure (SInt.toS 64 (SInt.ofInt 32 (-1)))) M2
        (.ok (if ok = true ∧ ((md &&& 61440#u32) = 32768#u32 ∨ s = true) ∧ sz ≥ 0#i64 then sz else (-1)#i64, h4)) := by
    intro hc
    refine Sim.step f3 (Sim.step f4 ?_)
    refine Sim.ite (fun hz => ?_) (fun hz => ?_)
    · rw [if_pos ⟨hok, hc, of_decide_eq_true hz⟩]
      refine Sim.step f3 (Sim.tail (Sim.step f4 (hend _ _ rfl)))
    · rw [if_neg fun h => hz (decide_eq_true h.2.2)]
      exact hend _ _ rfl
  by_cases hm : md &&& 61440#u32 = 32768#u32
  · refine Sim.if_false (by simp [hm]) ?_
    exact Sim.if_false (by decide) (hread (.inl hm))
  · refine Sim.if_true (by simp [hm]) ?_
    obtain ⟨t7, g1, g2⟩ := bitsAre_same (hS.world.old b (fieldIs_lt h1)) h3
    refine Sim.step g1 (Sim.step g2 ?_)
    cases s
    · refine Sim.if_true (by decide) ?_
      rw [if_neg fun h => h.2.1.elim hm (by decide)]
      exact hend _ _ rfl
    · exact Sim.if_false (by decide) (hread (.inr rfl))

/-- `file_stays` in a world that goes on. -/
theorem file_stays_seen [Stream.Ext.fstat] (hc : Host.Seen.fstat sees Stream.Ext.fstat.call inst.fstat)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.get_size = .FileGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1) (fun fuel => Stream.Stream.Stream_file_c.get_size fuel s) m
      (stream_file.get_size inst h v) := by
  obtain ⟨b, c, w, rfl, hp, h1, ⟨h2, -⟩, h3⟩ := hs.file (.inr (.inr hv))
  rw [size_port inst h v w hp]
  obtain ⟨n, hn⟩ := file_size_made_seen inst h hc h_sees h1 h2 h3
  refine ⟨n, fun fuel hf => ?_⟩
  have := hn fuel hf
  rw [show i32 (⟨w.fd.bv⟩ : I32) = w.fd from rfl] at this
  rw [← bind_pure ((Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)).run m)]
  refine agree_bind this fun r m1 y ⟨⟨hU, hy⟩, h_sees⟩ =>
    .inl ⟨r, m1, rfl, (y.1, y.2, v), rfl, ⟨⟨hy, OnlyPriv.refl v⟩, hU, (hs.still hk hU).1⟩, h_sees⟩

/-- `file_seeks` in a world that goes on. -/
theorem file_seeks_seen [Stream.Ext.lseek] (hc : Host.Seen.lseekSet sees Stream.Ext.lseek.call inst.lseek_set)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .FileSeek) :
    Equal (fun r m' y => (y.1 = i32 r ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_file_c.seek fuel s pos) m (stream_file.seek inst h v (i64 pos)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨h3, -⟩, -⟩ := hs.file (.inr (.inl hv))
  unfold Stream.Stream.Stream_file_c.seek stream_file.seek stream_file.priv_fd
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3.load0 ?_)))
  refine Sim.call (hc m h ⟨w.fd.bv⟩ pos h_sees) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
  obtain ⟨x, h'⟩ := y
  obtain ⟨⟨hU, hy⟩, h_sees⟩ := hy
  dsimp only at hy ⊢
  subst hy
  obtain ⟨g1, -, g2⟩ := hs.still hk hU
  by_cases hr : r = SInt.toS 64 (SInt.ofInt 32 (-1))
  · subst hr
    exact Sim.leaf ⟨(0#i32, h', v), rfl, ⟨(by decide : 0#i32 = i32 (SInt.ofBool 32 (SInt.toS 64 (SInt.ofInt 32 (-1)) != SInt.toS 64 (SInt.ofInt 32 (-1))))), h_sees⟩, _, g1, g2⟩
  · refine Sim.leaf ⟨(1#i32, h', v), if_neg (fun he => hr (by cases r; exact congrArg SInt.mk (congrArg Aeneas.Std.IScalar.bv he))), ⟨?_, h_sees⟩, _, g1, g2⟩
    dsimp only
    rw [bne_iff_ne.mpr hr]
    rfl

/-- `file_writes` in a world that goes on. -/
theorem file_writes_seen [Stream.Ext.write] (hc : Host.Seen.write sees Stream.Ext.write.call inst.write)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.write_buffer = .FileWriteBuffer)
    (hb : Region m buf (t.val.take (SInt.toInt len).toNat)) (h0 : 0 < SInt.toInt len) (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => ((y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_file_c.write_buffer fuel s buf len) m
      (stream_file.write_buffer inst h v t (i32 len)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨h3, -⟩, -⟩ := hs.file (.inl hv)
  unfold Stream.Stream.Stream_file_c.write_buffer stream_file.write_buffer stream_file.priv_fd
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3.load0 ?_)))
  refine Sim.call (hc m h ⟨w.fd.bv⟩ buf t len h_sees hb (by omega) hl) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
  obtain ⟨x, h'⟩ := y
  obtain ⟨⟨hU, hy, hr1, hr2⟩, h_sees⟩ := hy
  dsimp only at hy ⊢
  subst hy
  obtain ⟨g1, -, g2⟩ := hs.still hk hU
  refine Sim.leaf ⟨_, rfl, ⟨⟨rfl, ?_⟩, h_sees⟩, _, g1, g2⟩
  have h4 : SInt.toInt len < 2 ^ 31 := BitVec.toInt_lt (x := len.bv)
  have h5 : (SInt.toS 32 r).toInt = Int.bmod r.toInt (2 ^ 32) := by
    simp only [SInt.toS, SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt]
  rw [h5, Int.bmod_eq_of_le (by omega) (by omega)]
  exact hr2

/-- `lavf_stays` in a world that goes on. -/
theorem lavf_stays_seen [Stream.Ext.avio_size] (hc : Host.Seen.avioSize sees wd.names Stream.Ext.avio_size.call inst.avio_size)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.get_size = .LavfGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1)
      (fun fuel => Stream.Stream.Stream_lavf_c.get_size fuel s) m (stream_lavf.get_size inst h v) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inr (.inr hv))
  obtain ⟨b, i, rfl, -, -, -, -, -, ⟨q, h1, h2⟩, hn, -⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.get_size stream_lavf.get_size
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal (Sim.step h1 (Sim.step h2 ?_))
  rw [show (fun _ : Nat => Stream.Ext.avio_size.call (.obj i 0)) = fun _ => Stream.Ext.avio_size.call (.obj i 0) >>= pure
    from funext fun _ => (bind_pure _).symm]
  refine Sim.call (hc m h _ pb h_sees hn) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ ⟨⟨hU, hy⟩, h_sees⟩ => ?_
  obtain ⟨x, h'⟩ := y
  dsimp only at hy
  subst hy
  exact Sim.leaf ⟨_, rfl, ⟨⟨rfl, OnlyPriv.refl v⟩, hU, (hs.still hk hU).1⟩, h_sees⟩

/-- `cb_stays` in a world that goes on. -/
theorem cb_stays_seen [Stream.Ext.«long(*)(void*)»] (hc : Host.Seen.sizeFn sees wd.cbs Stream.Ext.«long(*)(void*)».call inst.size_fn)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.get_size = .CbGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1) (fun fuel => Stream.Stream.Stream_cb_c.get_size fuel s) m
      (stream_cb.get_size inst h v) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, h3, -, -, ⟨q', h4, h5⟩, -, -, -, -, h6, -⟩ := hs.cb (.inr hv)
  unfold Stream.Stream.Stream_cb_c.get_size stream_cb.get_size client.has_size_fn
  simp only [stream_eta]
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  replace hc := hc m h w.info h_sees
  revert hc h6 h5
  generalize (wd.cbs w.info.id).size = pz
  intro h5 h6 hc
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h4 (Sim.step h5 ?_))))
  have hnone : Sim (Ret fun r m' y => Stays wd K d m (.obj b 0) v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1) (fun _ => (pure (SInt.toS 64 (SInt.ofInt 32 (-1))) : Achates.M I64)) m
      (.ok ((-1)#i64, h, v)) := Sim.leaf ⟨_, rfl, ⟨⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), OnlyPriv.refl v⟩, unchanged_refl _, hs⟩, h_sees⟩
  cases pz with
  | null =>
    rw [if_neg (by simp), if_neg (by simp [h6])]
    exact hnone
  | _ =>
    rw [if_pos (by simp), if_pos (by simp [h6])]
    refine Sim.step h4 (Sim.step h5 (Sim.step h3.load0 ?_))
    refine Sim.call hc (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
    obtain ⟨x, h'⟩ := y
    obtain ⟨⟨hU, hy⟩, h_sees⟩ := hy
    dsimp only at hy ⊢
    subst hy
    have g1 := (hs.still hk hU).1
    refine Sim.ite_same (i64_nonneg r) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨rfl, OnlyPriv.refl v⟩, hU, g1⟩, h_sees⟩)
      fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), OnlyPriv.refl v⟩, hU, g1⟩, h_sees⟩

/-- `cb_seeks` in a world that goes on. -/
theorem cb_seeks_seen [Stream.Ext.«long(*)(void*,long)»] (hc : Host.Seen.seekFn sees wd.cbs Stream.Ext.«long(*)(void*,long)».call inst.seek_fn)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .CbSeek) :
    Equal (fun r m' y => (y.1 = i32 r ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_cb_c.seek fuel s pos) m (stream_cb.seek inst h v (i64 pos)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, h3, -, ⟨q', h4, h5⟩, -⟩ := hs.cb (.inl hv)
  unfold Stream.Stream.Stream_cb_c.seek stream_cb.seek
  simp only [stream_eta]
  rw [hp]
  dsimp only
  replace hc := hc m h w.info pos h_sees
  revert hc h5
  generalize (wd.cbs w.info.id).seek = pz
  intro h5 hc
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h4 (Sim.step h5 (Sim.step h3.load0 ?_)))))
  cases pz with
  | null => exact Sim.undef (Host.run_ub _ _) trivial
  | _ =>
    refine Sim.call hc (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
    obtain ⟨x, h'⟩ := y
    obtain ⟨⟨hU, hy⟩, h_sees⟩ := hy
    dsimp only at hy ⊢
    subst hy
    obtain ⟨g1, -, g2⟩ := hs.still hk hU
    by_cases hr : i64 r ≥ 0#i64
    · refine Sim.leaf ⟨(1#i32, h', v), if_pos hr, ⟨?_, h_sees⟩, _, g1, g2⟩
      dsimp only
      rw [(i64_nonneg r).mpr hr]
      rfl
    · refine Sim.leaf ⟨(0#i32, h', v), if_neg hr, ⟨?_, h_sees⟩, _, g1, g2⟩
      dsimp only
      rw [Bool.eq_false_iff.mpr fun h => hr ((i64_nonneg r).mp h)]
      rfl

/-- `lavf_writes` in a world that goes on. -/
theorem lavf_writes_seen [Stream.Ext.avio_flush] [Stream.Ext.avio_write]
    (hw : Host.Seen.avioWrite sees wd.names Stream.Ext.avio_write.call inst.avio_write)
    (hf : Host.Seen.avioFlush sees inst.avio_error wd.names Stream.Ext.avio_flush.call inst.avio_flush)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : Achates.I32) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.write_buffer = .LavfWriteBuffer)
    (hb : Region m buf (t.val.take (SInt.toInt len).toNat)) (h0 : 0 < SInt.toInt len) (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => ((y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.write_buffer fuel s buf len) m
      (stream_lavf.write_buffer inst h v t (i32 len)) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inl hv)
  obtain ⟨b, i, rfl, -, -, -, -, -, ⟨q, h1, h2⟩, hn, hT⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.write_buffer stream_lavf.write_buffer
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal ?_
  refine Sim.step h1 (Sim.step h2 ?_)
  refine Sim.call (hw _ _ _ pb _ t len h_sees hn hb (by omega) hl) (FuelMono.of_const fun _ _ => rfl) fun _ m1 h1 _ ⟨hu1, h_sees⟩ => ?_
  refine Sim.call (hf m1 h1 _ pb h_sees hn) (FuelMono.of_const fun _ _ => rfl) fun _ m2 h2 _ h_flushed => ?_
  obtain ⟨hu2, e, h3, ⟨h_error, q2, h_add2, h_load2⟩, h_sees⟩ := h_flushed
  refine Sim.step h_add2 (Sim.step h_load2 ?_)
  refine Sim.port (show _ = _ from congrArg (Aeneas.Std.bind · _) h_error) ?_
  rw [Aeneas.Std.bind_ok]
  obtain ⟨g1, -, g2⟩ := hT m2 _ (unchangedIn_trans hu1 hu2)
  refine Sim.ite_same (i32_ne_zero_test e) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨rfl, ?_⟩, h_sees⟩, _, g1, g2⟩)
    fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨rfl, le_refl _⟩, h_sees⟩, _, g1, g2⟩
  exact Int.le_trans (by decide) (Int.le_of_lt h0)

/-- `lavf_seeks` in a world that goes on. -/
theorem lavf_seeks_seen [Stream.Ext.avio_seek] (hc : Host.Seen.avioSeek sees wd.names Stream.Ext.avio_seek.call inst.avio_seek)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : Achates.I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .LavfSeek) :
    Equal (fun r m' y => (y.1 = i32 r ∧ sees m'.world y.2.1) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_lavf_c.seek fuel s pos) m (stream_lavf.seek inst h v (i64 pos)) := by
  obtain ⟨pb, hp⟩ := hs.lavf (.inr (.inl hv))
  obtain ⟨b, i, rfl, -, -, -, -, -, ⟨q, h1, h2⟩, hn, hT⟩ := hs.context hk hp
  unfold Stream.Stream.Stream_lavf_c.seek stream_lavf.seek avio.SEEK_SET
  simp only [lavf_back]
  rw [hp]
  refine Sim.equal (Sim.step h1 (Sim.step h2 ?_))
  refine Sim.call (hc m h _ pb pos h_sees hn) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ ⟨⟨hU, hy⟩, h_sees⟩ => ?_
  obtain ⟨x, h'⟩ := y
  dsimp only at hy
  subst hy
  obtain ⟨g1, -, g2⟩ := hT m1 _ hU
  refine Sim.ite_same (show _ from by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, h_sees⟩, _, g1, g2⟩)
    fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, h_sees⟩, _, g1, g2⟩

/-- `AllStays` in a world that goes on. -/
structure AllStaysSeen (sees : Nat → H → Prop) (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat)
    (inst : host.Host H) (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat), sees m.world h →
    KeptIn init K m → Tree wd K d m s v N → v.get_size = f →
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1) (fun fuel => c f fuel s) m
      (backend.call_get_size inst h v)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)

theorem AllStaysSeen.size {c : SizeFns} (h : AllStaysSeen sees init wd K d inst c) : AllSizeSeen sees init wd K d inst c :=
  ⟨fun f hf m h1 s v N hw hk hs hv => (h.does f hf m h1 s v N hw hk hs hv).imp fun _ m' _ ⟨⟨⟨g1, g4⟩, g2, g3⟩, hw⟩ =>
    ⟨⟨⟨g1, g4, same_block g2 hs⟩, hw⟩, N, g3, (hs.still hk g2).2.2⟩, h.mono⟩

section
variable [Stream.Ext.«long(*)(struct_stream*)»]

/-- `AllStays.inner` in a world that goes on. -/
theorem AllStaysSeen.inner {c : SizeFns} (h : AllStaysSeen sees Stream.Statics.init wd K d inst c) (m : Mem) (h1 : H) (h_sees : sees m.world h1) (s : Ptr)
    (v : stream_h.Stream) (N : List Nat) (hk : KeptIn Stream.Statics.init K m) (hs : Tree wd K d m s v N) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1)
      (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨c .AesCtrGetSize fuel⟩ ⟨c .BsGetSize fuel⟩ ⟨c .CbGetSize fuel⟩ ⟨c .ConcatGetSize fuel⟩ ⟨c .FileGetSize fuel⟩ ⟨c .LavfGetSize fuel⟩ ⟨c .SliceGetSize fuel⟩ _ fuel s) m
      (stream.stream_get_size inst h1 v) :=
  stream_get_size_by inst h1 hs c (fun h0 => h.does _ h0 m h1 s v N h_sees hk hs rfl) (h.mono _ s)
    ⟨⟨⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), OnlyPriv.refl v⟩, unchanged_refl _, hs⟩, h_sees⟩

/-- `get_size_mono` in a world that goes on. -/
theorem get_size_mono_seen {init : Achates.M Unit} {c : SizeFns} (h_size : AllStaysSeen sees init wd K d inst c) (s : Ptr) :
    FuelMono (fun fuel => @Stream.Stream.Stream_c.stream_get_size ⟨c .AesCtrGetSize fuel⟩ ⟨c .BsGetSize fuel⟩ ⟨c .CbGetSize fuel⟩ ⟨c .ConcatGetSize fuel⟩ ⟨c .FileGetSize fuel⟩ ⟨c .LavfGetSize fuel⟩ ⟨c .SliceGetSize fuel⟩ _ fuel s) := by
  intro fuel
  unfold Stream.Stream.Stream_c.stream_get_size
  tree_fuel

/-- `aes_stays` in a world that goes on. -/
theorem aes_stays_seen {c : SizeFns} (hc : AllStaysSeen sees Stream.Statics.init wd K d inst c)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn Stream.Statics.init K m) (hs : Tree wd K (d + 1) m s v N)
    (hv : v.get_size = .AesCtrGetSize) :
    Equal (fun r m' y => Stays wd K (d + 1) m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1)
      (fun fuel => @Stream.Stream.Stream_aes_ctr_c.get_size ⟨c .AesCtrGetSize fuel⟩ ⟨c .BsGetSize fuel⟩ ⟨c .CbGetSize fuel⟩ ⟨c .ConcatGetSize fuel⟩ ⟨c .FileGetSize fuel⟩ ⟨c .LavfGetSize fuel⟩ ⟨c .SliceGetSize fuel⟩ _ fuel s) m
      (stream_aes_ctr.get_size inst h v) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hL, -⟩ := hs.loose hk
  obtain ⟨q, h1, h2⟩ := hL.struct.priv
  obtain ⟨c', w, ip, iv, Ni, hp, hin, rfl, -, h3, hI⟩ := hL.aes (.inr (.inr hv))
  unfold Stream.Stream.Stream_aes_ctr_c.get_size stream_aes_ctr.get_size
  rw [hp]
  dsimp only
  rw [hin]
  dsimp only
  rw [show ∀ (g : Nat → Ptr → Achates.M I64), (fun fuel => ((Ptr.obj b 0).add 1 80 >>= fun t => Mem.load Ptr t >>= fun p => Mem.load Ptr p >>= fun i => g fuel i)) =
    (fun fuel => ((Ptr.obj b 0).add 1 80 >>= fun t => Mem.load Ptr t >>= fun p => Mem.load Ptr p >>= fun i => g fuel i >>= pure)) from
      fun g => by simp only [bind_pure]]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3.load0 ?_)))
  refine Sim.call (hc.inner inst m h h_sees ip iv Ni hk hI.tree) (get_size_mono_seen inst hc ip) fun x m1 y _ hy => ?_
  obtain ⟨x', h', iv'⟩ := y
  obtain ⟨⟨⟨hx, -⟩, hU, hT⟩, h_sees⟩ := hy
  exact Sim.leaf ⟨_, rfl, ⟨⟨hx, rfl⟩, hU, hs.rewrap hk hU hL hI hT⟩, h_sees⟩

/-- `slice_stays` in a world that goes on. -/
theorem slice_stays_seen {c : SizeFns} (hc : AllStaysSeen sees Stream.Statics.init wd K d inst c)
    (m : Mem) (h : H) (h_sees : sees m.world h) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn Stream.Statics.init K m) (hs : Tree wd K (d + 1) m s v N)
    (hv : v.get_size = .SliceGetSize) :
    Equal (fun r m' y => Stays wd K (d + 1) m s v N r m' y.1 y.2.2 ∧ sees m'.world y.2.1)
      (fun fuel => @Stream.Stream.Stream_slice_c.get_size ⟨c .AesCtrGetSize fuel⟩ ⟨c .BsGetSize fuel⟩ ⟨c .CbGetSize fuel⟩ ⟨c .ConcatGetSize fuel⟩ ⟨c .FileGetSize fuel⟩ ⟨c .LavfGetSize fuel⟩ ⟨c .SliceGetSize fuel⟩ _ fuel s) m
      (stream_slice.get_size inst h v) := by
  obtain ⟨b, r, pp, P, rfl, rfl, hL, -⟩ := hs.loose hk
  obtain ⟨q, h1, h2⟩ := hL.struct.priv
  obtain ⟨c', start, stop, ip, iv, Ni, hp, rfl, h0, g1, g2, ⟨q', h3, h4⟩, hI⟩ := hL.slice (.inr (.inr hv))
  unfold Stream.Stream.Stream_slice_c.get_size
  rw [stream_slice.get_size, hp]
  dsimp only
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3 (Sim.step h4 ?_))))
  refine Sim.call (hc.inner inst m h h_sees ip iv Ni hk hI.tree) (get_size_mono_seen inst hc ip) fun x m1 y _ hy => ?_
  obtain ⟨x', h', iv'⟩ := y
  obtain ⟨⟨⟨hx, -⟩, hU, hT⟩, h_sees⟩ := hy
  have hw := hs.rewrap hk hU hL hI hT
  have e : m1.blocks[c']? = m.blocks[c']? := (hU.2.1 c' h0.lt).trans (Array.getElem?_eq_getElem h0.lt).symm
  replace g1 := fieldIs_of_block e g1
  replace g2 := fieldIs_of_block e g2
  dsimp only at hx ⊢
  subst hx
  refine Sim.ite_same (by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨rfl, rfl⟩, hU, hw⟩, h_sees⟩) fun _ _ => ?_
  refine Sim.step g1.load0 ?_
  refine Sim.ite_same (by rw [decide_eq_true_iff]; exact Iff.rfl) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨⟨rfl, rfl⟩, hU, hw⟩, h_sees⟩) fun _ _ => ?_
  obtain ⟨q2, h5, h6⟩ := g2
  refine Sim.step h5 (Sim.step h6 ?_)
  have hend : ∀ z : I64, Sim (Ret fun r' m' y => Stays wd K (d + 1) m (.obj b 0) v (b :: r :: P) r' m' y.1 y.2.2 ∧ sees m'.world y.2.1)
      (fun _ => Mem.load I64 (.obj c' 0) >>= fun t => (liftM (SInt.sub z t) : Achates.M I64)) m1
      (Aeneas.Std.bind (i64 z - start) fun size2 => .ok (size2, h', withPriv v (.Slicing ⟨start, stop, some iv'⟩))) := by
    intro z
    refine Sim.step g1.load0 ?_
    rcases sub64 z (imI64 start) with ⟨e, he, hu⟩ | ⟨r', he, hr⟩
    · exact .inr (.inl ⟨0, fun _ _ => ⟨e, by rw [he]; rfl, hu⟩⟩)
    · refine .inl ⟨0, r', m1, fun _ _ => by rw [he]; rfl, ?_⟩
      rw [show (i64 z - start : Aeneas.Std.Result Aeneas.Std.I64) = _ from hr, Aeneas.Std.bind_ok]
      exact ⟨(i64 r', h', withPriv v (.Slicing ⟨start, stop, some iv'⟩)), rfl, ⟨⟨rfl, rfl⟩, hU, hw⟩, h_sees⟩
  have hne : (imI64 stop != 0) = true ↔ (stop != 0#i64) = true := by
    rw [bne_iff_ne, bne_iff_ne]
    exact not_congr ⟨fun h => congrArg i64 h, fun h => by rw [h]; rfl⟩
  rw [show (stream_slice.Priv.mk start stop (some iv)).slice_max_end = stop from rfl,
    show (stream_slice.Priv.mk start stop (some iv)).slice_start = start from rfl]
  refine Sim.ite (fun h0 => ?_) fun h0 => ?_
  · rw [if_pos (hne.mp h0)]
    refine Sim.step h5 (Sim.step h6 ?_)
    refine Sim.ite (fun h7 => ?_) fun h7 => ?_
    · rw [if_pos (show i64 x > stop from of_decide_eq_true h7)]
      simp only [Aeneas.Std.bind_ok]
      exact Sim.step h5 (Sim.step h6 (hend (imI64 stop)))
    · rw [if_neg (show ¬ i64 x > stop from fun h => h7 (decide_eq_true h))]
      simp only [Aeneas.Std.bind_ok]
      exact hend x
  · rw [if_neg (mt hne.mpr h0)]
    simp only [Aeneas.Std.bind_ok]
    exact hend x
end

end Equiv.StreamGen
