import StreamEquiv.TreeLeaf

/-! # A backend's read with locals of its own

`stream_file.c` has a local for `poll` and one for `fstat`. `Sim.scope` runs
the body of a function that has one, `Loose.enter` and `Loose.leave` take
the stream in and out of it, and `Loose.file` opens the `priv`.
-/

namespace Equiv
open Achates

/-- A function whose one local is made where it starts and ends where it
returns: its body is run with the local's block, and what holds after it
holds once that block is gone. Neither step changes the world outside. -/
theorem Sim.scope_seen {α γ : Type} {R : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {g : Aeneas.Std.Result γ}
    {sz al : Nat} (hsz : sz < Mem.allocLimit) {body : Nat → Ptr → Achates.M α}
    (hb : ∀ nb M, m.blocks.size ≤ nb → nb < M.blocks.size → Moved m M [] [nb] Nowhere →
      Host.Writable M (.obj nb 0) sz al → M.world = m.world →
      Sim (fun x m' y => ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) →
        m''.world = m'.world → R x m'' y) (fun fu => body fu (.obj nb 0)) M g) :
    Sim R (fun fu => Mem.alloca sz al >>= fun p => body fu p >>= fun x =>
      Mem.popFrame [p] >>= fun _ => pure x) m g := by
  refine Sim.step (s_alloca sz al m hsz) ?_
  have hw : Host.Writable { m with blocks := m.blocks.push { data := Array.replicate sz .undef, align := al, kind := .stack } }
      (.obj m.blocks.size 0) sz al := by
    refine ⟨_, _, rfl, ?_⟩
    unfold AccessOk
    rw [push_get_new]
    refine ⟨rfl, Int.le_refl _, by simp, fun _ => rfl, ?_⟩
    rcases Nat.lt_or_ge 1 al with h1 | h1
    · exact .inr ⟨by simp, Nat.mod_self _⟩
    · exact .inl h1
  refine Sim.cut (hb m.blocks.size _ (Nat.le_refl _) (by simp) (moved_push_stack [] (by simp) (by simp) Nowhere) hw rfl) ?_
  intro x m' h
  have h1 := run_popFrame_map m' [m.blocks.size]
  refine Sim.step h1 (Sim.leaf (h _ (fun A A' W hm => moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) (fun i hi => by
    obtain rfl := List.mem_singleton.mp hi
    exact hm.stack (by simp) (by simp)) _) rfl))

/-- `Sim.scope_seen` where nothing is said of the world outside. -/
theorem Sim.scope {α γ : Type} {R : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {g : Aeneas.Std.Result γ}
    {sz al : Nat} (hsz : sz < Mem.allocLimit) {body : Nat → Ptr → Achates.M α}
    (hb : ∀ nb M, m.blocks.size ≤ nb → nb < M.blocks.size → Moved m M [] [nb] Nowhere →
      Host.Writable M (.obj nb 0) sz al →
      Sim (fun x m' y => ∀ m'', (∀ A A' W, Moved M m' A A' W → Moved m' m'' [nb] [] Nowhere) → R x m'' y) (fun fu => body fu (.obj nb 0)) M g) :
    Sim R (fun fu => Mem.alloca sz al >>= fun p => body fu p >>= fun x =>
      Mem.popFrame [p] >>= fun _ => pure x) m g :=
  Sim.scope_seen hsz fun nb M h1 h2 h3 h4 _ => (hb nb M h1 h2 h3 h4).mono fun _ _ h m'' h5 _ => h m'' h5

/-- What two branches both go on with, proved once for every state they may
leave. The proof of the branches, which comes first, says what that is. -/
theorem Sim.joined {α γ σ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {c T : Nat → Achates.M α}
    {r0 : Aeneas.Std.Result γ} (Inv : Mem → σ → Prop) (r : σ → Aeneas.Std.Result γ)
    (h : (∀ m s, Inv m s → Sim P T m (r s)) → Sim P c m r0) (hT : ∀ m s, Inv m s → Sim P T m (r s)) :
    Sim P c m r0 := h hT

/-- An `if` of the C side against the port's, each with what comes after it. -/
theorem Sim.ite_binds {α β γ δ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {p q : Prop}
    [Decidable p] [Decidable q] {a b : Nat → Achates.M β} {k : Nat → β → Achates.M α}
    {ra rb : Aeneas.Std.Result δ} {rk : δ → Aeneas.Std.Result γ} (h : p ↔ q)
    (ht : q → Sim P (fun f => a f >>= k f) m (Aeneas.Std.bind ra rk))
    (he : ¬ q → Sim P (fun f => b f >>= k f) m (Aeneas.Std.bind rb rk)) :
    Sim P (fun f => (if p then a f else b f) >>= k f) m (Aeneas.Std.bind (if q then ra else rb) rk) := by
  by_cases hp : p
  · simp only [if_pos hp, if_pos (h.mp hp)]; exact ht (h.mp hp)
  · simp only [if_neg hp, if_neg (mt h.mpr hp)]; exact he (mt h.mpr hp)

/-- `Sim.loop_end` where the loop's last round is known by what the rest of the C side does with it. -/
theorem Sim.loop_into {α β γ σ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {rf : σ → Aeneas.Std.Result γ}
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) {body : Nat → Unit → β → Achates.M (ForInStep β)}
    {k : Nat → β → Achates.M α} {b : β} {m : Mem} {s : σ} (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round (fun b m' g => Sim P (fun f => k f b) m' g) rf Inv μ (μ s)) (fun f => body f () b) m (rf s)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (rf s) :=
  Sim.loop_end Inv μ _ hI hbody fun _ _ h => h

/-- An access within bytes that may be written. -/
theorem Host.Writable.part {m : Mem} {b N AL : Nat} (hw : Host.Writable m (.obj b 0) N AL) {k : Int} {n al : Nat}
    (hk : 0 ≤ k ∧ k + n ≤ N) (ha : al ≤ 1 ∨ (1 < AL ∧ k.toNat % al = 0 ∧ AL % al = 0)) :
    AccessOk m b k n al true := by
  obtain ⟨_, _, he, h⟩ := hw
  cases he
  unfold AccessOk at h ⊢
  split at h
  · refine ⟨h.1, hk.1, by have := h.2.2.1; omega, h.2.2.2.1, ?_⟩
    rcases ha with ha | ⟨h1, h2, h3⟩
    · exact .inl ha
    · rcases h.2.2.2.2 with h4 | h4
      · omega
      · exact .inr ⟨h2, Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3)
          (Nat.dvd_of_mod_eq_zero h4.2))⟩
  · exact h.elim

theorem Host.Writable.add {m : Mem} {b N AL : Nat} (hw : Host.Writable m (.obj b 0) N AL) {k : Int}
    (hk : 0 ≤ k ∧ k ≤ N) : (Ptr.add (.obj b 0) 1 k).run m = .ok (.obj b k, m) := by
  obtain ⟨_, _, he, h⟩ := hw
  cases he
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    have hlt := (Array.getElem?_eq_some_iff.mp hb)
    have := run_add (off := 0) (es := 1) (i := k) hb h.1 (by omega) (by have := h.2.2.1; omega)
    simpa using this
  · exact h.elim

/-- `Host.Writable.add` from another place in the bytes. -/
theorem Host.Writable.step {m : Mem} {b N AL : Nat} (hw : Host.Writable m (.obj b 0) N AL) {o k : Int} {es : Nat}
    (ho : 0 ≤ o ∧ o ≤ N) (hk : 0 ≤ o + k * es ∧ o + k * es ≤ N) :
    (Ptr.add (.obj b o) es k).run m = .ok (.obj b (o + k * es), m) := by
  obtain ⟨_, _, he, h⟩ := hw
  cases he
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    exact run_add hb h.1 (by have := h.2.2.1; omega) (by have := h.2.2.1; omega)
  · exact h.elim

/-- A member of a local whose bytes a callee wrote. -/
theorem FieldIs.load_add {α : Type} [CVal α] {m : Mem} {b : Nat} {k : Int} {x : α}
    (h : FieldIs m (.obj b 0) k α x) : (Ptr.add (.obj b 0) 1 k).run m = .ok (.obj b k, m) := by
  have := ((Equiv.fieldIs_obj_iff m b 0 k x).mp h).1
  have h2 := h
  obtain ⟨q, hq, -⟩ := h2
  obtain ⟨b', off', he, rfl, -⟩ := run_add_ok_obj hq
  cases he
  rw [hq]
  simp

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m M m' m'' : Mem}
  {N0 : List Nat} {W W1 : Nat → Nat → Prop} {b : Nat} {q pp : Ptr} {P P' : List Nat}
  {v v' : stream_h.Stream} {n n' : Nums}

/-- A stream the port built again with another `priv`. -/
theorem stream_priv (v : stream_h.Stream) (p : backend.Priv) : stream_h.Stream.mk v.info v.fill_buffer v.write_buffer v.seek v.get_size v.control v.close v.pos v.eof v.mode
    v.stream_origin p v.url v.path v.effective_url v.mime_type v.server_filename v.demuxer
    v.lavf_type v.streaming v.seekable v.fast_skip v.is_network v.is_local_fs v.is_directory
    v.is_regular v.access_references v.allow_partial_read v.autoprobed v.log v.global v.cancel
    v.total_unbuffered_read_bytes v.total_stream_seeks v.requested_buffer_size v.buf_start v.buf_cur
    v.buf_end v.buffer_mask v.buffer = withPriv v p := rfl

theorem withPriv_twice (v : stream_h.Stream) (p p' : backend.Priv) : withPriv (withPriv v p) p' = withPriv v p' := rfl

/-- The stream where a local was made. -/
theorem Loose.enter (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hm : Moved m M [] [nb] Nowhere)
    (W1 : Nat → Nat → Prop) : Loose init wd K d M (b :: P) W1 b q pp P v n M := by
  have hoff : Off K m [] Nowhere := h.kept.off (by simp) fun _ _ h => h.elim
  exact ⟨h.struct.moved hm hoff (by simp) (fun _ h => h), h.back.moved hm hoff fun _ _ => ⟨by simp, fun _ h => h⟩,
    h.nodup, fun i hi => ⟨hm.lt (h.apart i hi).1, (h.apart i hi).2⟩, h.kept.moved hm (by simp) (fun _ _ h => h.elim),
    Moved.refl _ _ _⟩

/-- The stream where the local is gone. -/
theorem Loose.leave (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hnb : m.blocks.size ≤ nb)
    (hlt : nb < M.blocks.size) (h1 : Moved m M [] [nb] Nowhere)
    (hL : Loose init wd K d M (b :: P) (fun i j => i = nb ∨ W1 i j) b q pp P' v' n' m')
    (h2 : Moved m' m'' [nb] [] Nowhere) (hW : ∀ i j, W1 i j → W i j) :
    Loose init wd K d m0 N0 W b q pp P' v' n' m'' := by
  have hP : nb ∉ b :: P := fun hc => absurd (h.apart _ hc).1 (by omega)
  have hP' : nb ∉ b :: P' := fun hc => by
    rcases hL.moved.own _ hc with hc | hc
    · exact hP hc
    · omega
  have hK : ¬ K nb := fun hc => absurd (h.kept.1 _ hc) (by omega)
  have hoff : Off K m' [nb] Nowhere := hL.kept.off (by simpa using hK) fun _ _ h => h.elim
  have hne : ∀ i ∈ b :: P', i ∉ [nb] ∧ ∀ j, ¬ Nowhere i j := fun i hi =>
    ⟨by simp only [List.mem_singleton]; rintro rfl; exact hP' hi, fun _ h => h⟩
  refine ⟨hL.struct.moved h2 hoff (hne b (by simp)).1 (fun _ h => h),
    hL.back.moved h2 hoff (fun i hi => hne i (by simp [hi])), hL.nodup,
    fun i hi => ⟨h2.lt (hL.apart i hi).1, (hL.apart i hi).2⟩,
    hL.kept.moved h2 (by simpa using hK) (fun _ _ h => h.elim), h.moved.trans ?_⟩
  have e1 : Moved m M (b :: P) (nb :: b :: P) W := h1.widen (by simp) (by simp)
    (fun i hi => by simp only [List.mem_cons] at hi ⊢; tauto)
    (fun i hi hn => absurd (List.mem_cons_of_mem _ hi) hn) (fun _ _ h => h.elim)
  have e2 : Moved M m' (nb :: b :: P) (nb :: b :: P') W := hL.moved.widen (fun _ h => List.mem_cons_of_mem _ h)
    (fun _ h => List.mem_cons_of_mem _ h) (fun i hi => by simp only [List.mem_cons] at hi ⊢; tauto)
    (fun i hi hn => by simp only [List.mem_cons] at hi hn ⊢; tauto)
    (fun i j hw => by rcases hw with rfl | hw
                      · exact .inl (by simp)
                      · exact .inr (hW i j hw))
  have e3 : Moved m' m'' (nb :: b :: P') (b :: P') W := h2.widen (by simp) (by simp)
    (fun i hi => .inr (List.mem_cons_of_mem _ hi))
    (fun i hi hn => by simp only [List.mem_cons] at hi hn ⊢; tauto) (fun _ _ h => h.elim)
  exact e1.trans (e2.trans e3)

/-- A call that wrote nothing. -/
theorem Loose.quiet (h : Loose init wd K d m0 N0 W b q pp P v n m) (hu : Unchanged m m') :
    Loose init wd K d m0 N0 W b q pp P v n m' :=
  h.wrote (W' := Nowhere) (fun A => moved_unchanged hu A _) (fun _ _ h => h.elim) W (fun _ _ h => h) fun _ _ h => h.elim

/-- Room for more to be written. -/
theorem Loose.widen (h : Loose init wd K d m0 N0 W b q pp P v n m) (W1 : Nat → Nat → Prop)
    (h1 : ∀ i j, W i j → W1 i j) : Loose init wd K d m0 N0 W1 b q pp P v n m :=
  h.wrote (W' := Nowhere) (fun A => Moved.refl _ _ _) (fun _ _ h => h.elim) W1 h1 fun _ _ h => h.elim

/-- After a read among other calls: what it wrote is among what may be written. -/
theorem Loose.read_on (h : Loose init wd K d m0 N0 W b q pp P v n m) {p : Ptr} {l x : Int}
    {t t' : List Aeneas.Std.U8} (hr : Host.ReadInto m m' p l x t t') (hw : Host.Writable m p l.toNat 1)
    (hp : ∀ c o, p = .obj c o → c ∉ b :: P ∧ ¬ K c) (W1 : Nat → Nat → Prop) (h1 : ∀ i j, W i j → W1 i j)
    (h2 : ∀ i j, Span p x.toNat i j → W1 i j) :
    Loose init wd K d m0 N0 W1 b q pp P v n m' ∧ BufFilled m' p l x t t' := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := hr
  obtain ⟨c, o, rfl, -⟩ := hw
  exact ⟨h.wrote (fun A => (moved_unchangedIn g3 [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h)) (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hp _ _ rfl) _
    h1 h2, ⟨g1, g2, g4, g5⟩⟩

/-- A read of nothing leaves the port's buffer. -/
theorem _root_.Equiv.Host.ReadInto.nothing {p : Ptr} {l x : Int} {t t' : List Aeneas.Std.U8}
    (h : Host.ReadInto m m' p l x t t') (hx : x ≤ 0) : t' = t := by
  have := h.2.2.2.2
  rwa [show x.toNat = 0 by omega] at this

/-- The end of a read where the function has a local: once that is gone, the stream and the caller's buffer
are as the read left them. -/
theorem Loose.read_scoped {v0 v1 v2 : stream_h.Stream} {buf : Ptr} {l : Int} {t t' : List Aeneas.Std.U8}
    {r : Achates.I32} {x : Aeneas.Std.I32} {len' : Achates.I32} {nb k : Nat}
    (h : Loose init wd K d m0 N0 Nowhere b q pp P v n m) (hnb : m.blocks.size ≤ nb) (hlt : nb < M.blocks.size)
    (h1 : Moved m M [] [nb] Nowhere) (hb : Host.Writable m buf k 1)
    (hL : Loose init wd K d M (b :: P) (fun i j => i = nb ∨ Span buf (SInt.toInt r).toNat i j) b q pp P' v1 n' m')
    (hF : BufFilled m' buf l (SInt.toInt r) t t') (hx : x = i32 r) (hl : l ≤ SInt.toInt len')
    (hv : v2 = withNums v1 n' v2.buffer) (hp : v2 = withPriv v0 v2.priv_) {m'' : Mem}
    (h2 : Moved m' m'' [nb] [] Nowhere) :
    ReadOf wd K d m0 (.obj b 0) q N0 buf len' t r m'' x v2 t' ∧ v2 = withPriv v0 v2.priv_ := by
  have h3 := (h.widen (Span buf (SInt.toInt r).toNat) (fun _ _ h => h.elim)).leave hnb hlt h1 hL h2 fun _ _ h => h
  obtain ⟨c, o, rfl, hw⟩ := hb
  have hc : c < m.blocks.size := Host.Writable.lt ⟨c, o, rfl, hw⟩
  exact h3.read_end hx (hF.moved h2 (by simp only [List.mem_singleton]; omega) fun _ _ _ h => h) hl
    (fun _ _ h => h) hv hp

/-- A call that wrote to a local. -/
theorem Loose.local_wrote (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb k : Nat} {o : Int}
    (hu : UnchangedIn m m' [(.obj nb o, k)]) (hn : nb ∉ b :: P) (hK : ¬ K nb) (hW : ∀ j, W nb j) :
    Loose init wd K d m0 N0 W b q pp P v n m' :=
  h.wrote (fun A => (moved_unchangedIn hu [] (by simp) (by simp)).widen (by simp) (by simp)
      (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun _ _ h => .inr h))
    (fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact ⟨hn, hK⟩) W (fun _ _ h => h)
    fun i j hi => by obtain ⟨rfl, -⟩ := hi; exact hW j

/-- A write to a local. -/
theorem Loose.local_bytes (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hn : nb ∉ b :: P)
    (hK : ¬ K nb) (hW : ∀ j, W nb j) (k : Int) (bs : Array MByte) :
    Loose init wd K d m0 N0 W b q pp P v n (wr m nb k bs) :=
  h.wrote (W' := fun i _ => i = nb) (fun A => moved_wr_at A _ _ fun _ _ _ => rfl)
    (fun i j hi => by obtain rfl := hi; exact ⟨hn, hK⟩) W (fun _ _ h => h) fun i j hi => by obtain rfl := hi; exact hW j

/-- A local whose declaration is reached. -/
theorem Loose.local_undefine (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hn : nb ∉ b :: P)
    (hK : ¬ K nb) (hW : ∀ j, W nb j) {N AL : Nat} (hw : Host.Writable m (.obj nb 0) N AL) :
    ∃ m', (Mem.undefine (.obj nb 0) N).run m = .ok ((), m') ∧ Loose init wd K d m0 N0 W b q pp P v n m' ∧
      Host.Writable m' (.obj nb 0) N AL := by
  refine ⟨wr m nb 0 (Array.replicate N MByte.undef), ?_, h.local_bytes hn hK hW _ _,
    hw.moved (moved_wr_at (W := fun i _ => i = nb) [] _ _ fun _ _ _ => rfl) (by simp)⟩
  unfold Mem.undefine Mem.fill
  rw [run_storeBytes_if, if_pos (hw.part (by simp) (.inl (Nat.le_refl _)))]

/-- A store to a member of a local. -/
theorem Loose.local_store (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hn : nb ∉ b :: P)
    (hK : ¬ K nb) (hW : ∀ j, W nb j) {N AL : Nat} (hw : Host.Writable m (.obj nb 0) N AL)
    {α : Type} [CVal α] (k : Int) (x : α) (hx : CVal.noBytes x = Option.none) (hsz : (CVal.encode x).size = CVal.size α)
    (hdec : CVal.decode (α := α) (CVal.encode x) = .ok x) (hk : 0 ≤ k ∧ k + CVal.size α ≤ N)
    (ha : 1 < AL ∧ k.toNat % CVal.align α = 0 ∧ AL % CVal.align α = 0) :
    (Mem.store (.obj nb k) x).run m = .ok ((), wr m nb k (CVal.encode x)) ∧
      Loose init wd K d m0 N0 W b q pp P v n (wr m nb k (CVal.encode x)) ∧
      Host.Writable (wr m nb k (CVal.encode x)) (.obj nb 0) N AL ∧
      FieldIs (wr m nb k (CVal.encode x)) (.obj nb 0) k α x := by
  have hacc : AccessOk m nb k (CVal.encode x).size (CVal.align α) true := hw.part (by rw [hsz]; exact hk) (.inr ha)
  have hw' : Host.Writable (wr m nb k (CVal.encode x)) (.obj nb 0) N AL :=
    hw.moved (moved_wr_at (W := fun i _ => i = nb) [] _ _ fun _ _ _ => rfl) (by simp)
  refine ⟨by rw [run_store_if _ _ _ _ hx, if_pos hacc], h.local_bytes hn hK hW _ _, hw', .obj nb k, ?_,
    run_load_wr_encode m nb k x hacc hsz hdec⟩
  exact hw'.add ⟨hk.1, by omega⟩

/-- From `m` to `m'` the members of the local `nb` that have no byte among the `l` at `k` are what they were. -/
def Kept (m m' : Mem) (nb : Nat) (k : Int) (l : Nat) : Prop :=
  ∀ (α : Type) [CVal α] (k' : Int) (x : α), FieldIs m (.obj nb 0) k' α x →
    k' + CVal.size α ≤ k ∨ k + l ≤ k' → FieldIs m' (.obj nb 0) k' α x

/-- A store of a number to a member of a local, named `t` where the C side takes its address first. -/
theorem Loose.local_num (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hn : nb ∉ b :: P)
    (hK : ¬ K nb) (hW : ∀ j, W nb j) {N AL w : Nat} (hw : Host.Writable m (.obj nb 0) N AL) (hwd : 8 * (w / 8) = w)
    (k : Int) (x : Achates.SInt w) (hk : 0 ≤ k ∧ k + CVal.size (Achates.SInt w) ≤ N)
    (ha : 1 < AL ∧ k.toNat % CVal.align (Achates.SInt w) = 0 ∧ AL % CVal.align (Achates.SInt w) = 0) :
    ∃ m', (Mem.store (.obj nb k) x).run m = .ok ((), m') ∧ Loose init wd K d m0 N0 W b q pp P v n m' ∧
      Host.Writable m' (.obj nb 0) N AL ∧ FieldIs m' (.obj nb 0) k (Achates.SInt w) x ∧
      Kept m m' nb k (CVal.size (Achates.SInt w)) := by
  have h1 := Equiv.CStr.size_encode_sint x
  obtain ⟨e1, e2, e3, e4⟩ := h.local_store hn hK hW hw k x rfl h1 (Equiv.Loop.decode_encode_sint hwd _) hk ha
  exact ⟨_, e1, e2, e3, e4, fun _ _ k' x' hf ha' => hf.wr_apart (by rw [h1]; exact ha')⟩

/-- Two bytes of a local set to 0. -/
theorem Loose.local_zero (h : Loose init wd K d m0 N0 W b q pp P v n m) {nb : Nat} (hn : nb ∉ b :: P)
    (hK : ¬ K nb) (hW : ∀ j, W nb j) {N AL : Nat} (hw : Host.Writable m (.obj nb 0) N AL)
    (k : Int) (hk : 0 ≤ k ∧ k + 2 ≤ N) (ha : 1 < AL ∧ k.toNat % 2 = 0 ∧ AL % 2 = 0) :
    ∃ m', (Mem.zero (.obj nb k) 2).run m = .ok ((), m') ∧ Loose init wd K d m0 N0 W b q pp P v n m' ∧
      Host.Writable m' (.obj nb 0) N AL ∧ FieldIs m' (.obj nb 0) k Achates.I16 0 ∧ Kept m m' nb k 2 := by
  have he : CVal.encode (0 : Achates.I16) = Array.replicate 2 (MByte.byte 0) := by decide
  have h6 := h.local_store hn hK hW hw k (0 : Achates.I16) rfl (Equiv.CStr.size_encode_sint _)
    (Equiv.Loop.decode_encode_sint (by decide) _) hk ha
  rw [he] at h6
  refine ⟨_, ?_, h6.2.1, h6.2.2.1, h6.2.2.2, fun _ _ k' x' hf ha' => hf.wr_apart ha'⟩
  unfold Mem.zero Mem.fill
  rw [run_storeBytes_if, if_pos (hw.part (by simpa using hk) (.inl (Nat.le_refl _)))]

/-- The `priv` of `stream_file.c`. -/
theorem Loose.file (h : Loose init wd K d m0 N0 W b q pp P v n m) (hf : v.fill_buffer = .FileFillBuffer) :
    ∃ c w, pp = .obj c 0 ∧ v.priv_ = .File w := by
  rcases h.back.leaf (.inl hf) with ⟨h1, -⟩ | ⟨_, _, _, _, -, -, -, h1, -⟩ |
    ⟨c, _, w, rfl, -, h2, h1, -⟩ | ⟨_, _, -, -, -, h1, -⟩ | ⟨_, _, -, -, -, h1, -⟩
  case inr.inr.inl => exact ⟨c, w, rfl, h2⟩
  all_goals (exfalso; simp [hf] at h1)

/-- What the `priv` of `stream_file.c` holds, and its `appending` set. -/
theorem Loose.file_at {c : Nat} {w : stream_file.Priv}
    (h : Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File w)) n m)
    (hf : v.fill_buffer = .FileFillBuffer) :
    ∃ k, StructAt m c 24 ∧ Rel_priv_stream_file m (.obj c 0) w ∧ FieldIs m (.obj c 0) 16 Ptr k ∧
      Host.Named wd.names k w.cancel.ptr ∧
      ∃ m', (Mem.store (.obj c 7) true).run m = .ok ((), m') ∧
        Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File { w with appending := true })) n m' := by
  have hnd := h.nodup
  have hap := h.apart
  have hf' : (withPriv v (.File w)).fill_buffer = .FileFillBuffer := hf
  rcases h.back.leaf (.inl hf') with ⟨h1, -⟩ | ⟨_, _, _, _, -, -, -, h1, -⟩ |
    ⟨c', k, w', hc', hP, h1, h2, h3, h4, h5, ⟨g1, g2, g3, g4, g5, g6⟩, h7, h8⟩ | ⟨_, _, -, -, -, h1, -⟩ | ⟨_, _, -, -, -, h1, -⟩
  case inr.inr.inl =>
    cases hc'
    cases hP
    obtain rfl : w = w' := by injection h1
    have hsz : (Achates.CVal.encode true).size = 1 := by decide
    obtain ⟨e1, e2⟩ := h5.store (k := 7) true rfl hsz (by rfl) (by decide) (by decide)
    have hc := hap c (by simp)
    have hbc : b ≠ c := fun hc => by subst hc; simp at hnd
    have hm : ∀ A W, c ∈ A → Moved m (wr m c 7 (Achates.CVal.encode true)) A A W := fun A W hA => moved_wr hA _ _ _
    have h1c := hm [c] Nowhere (by simp)
    have hoff : Off K m [c] Nowhere := h.kept.off (by simpa using hc.2) fun _ _ h => h.elim
    refine ⟨k, h5, ⟨g1, g2, g3, g4, g5, g6⟩, h7, h8, _, e1,
      (h.struct.moved h1c hoff (by simpa using hbc) (fun _ h => h)).withPriv _ (by same_record), ?_, hnd,
      fun i hi => ⟨h1c.lt (hap i hi).1, (hap i hi).2⟩,
      h.kept.moved h1c (by simpa using hc.2) (fun _ _ h => h.elim), h.moved.trans (hm _ _ (by simp))⟩
    have hl : Leaf wd K (wr m c 7 (Achates.CVal.encode true)) (.obj c 0) v.fill_buffer v.seek v.get_size
        (.File { w with appending := true }) [c] := by
      refine .inr (.inr (.inl ⟨c, k, _, rfl, rfl, rfl, h2, h3, h4, h5.wr _ _, ⟨?_, ?_, ?_, ?_, e2, ?_⟩,
        h7.wr_apart (by rw [hsz]; decide), h8⟩))
      · exact g1.wr_apart (by rw [hsz]; decide)
      · exact g2.wr_apart (by rw [hsz]; decide)
      · exact g3.wr_apart (by rw [hsz]; decide)
      · exact g4.wr_apart (by rw [hsz]; decide)
      · exact g6.wr_apart (by rw [hsz]; decide)
    cases d with
    | zero => exact hl
    | succ d => exact .inl hl
  all_goals (exfalso; simp [hf'] at h1)

open Equiv.TreeTactic Equiv.SimTactic in
/-- `get_size` of `stream_file.c` on both sides, for a stream without its ring, which a read hands it. Its own
theorem is about a stream that has one. The world goes on between the calls
outside. -/
theorem stream_file_get_size_owned_seen (H : Type) (inst : rmpv_stream.host.Host H) (h : H) {sees : Nat → H → Prop} {init : Achates.M Unit}
    {wd : World} {K : Nat → Prop} {d : Nat} {m0 m : Mem} {N0 : List Nat} {W : Nat → Nat → Prop} {b c : Nat} {q : Ptr}
    {P : List Nat} {v : rmpv_stream.stream_h.Stream} {w : rmpv_stream.stream_file.Priv} {n : Nums}
    (h_seen : sees m.world h) (hS0 : Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File w)) n m)
    (hf : v.fill_buffer = .FileFillBuffer) [Stream.Ext.fstat]
    (contract_fstat : Host.Seen.fstat sees Stream.Ext.fstat.call inst.fstat) :
    Equal (fun r m' y => ((y.1 = i64 r ∧ y.2.2 = withPriv v (.File w)) ∧ sees m'.world y.2.1) ∧
        Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File w)) n m')
      (fun fuel => Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)) m
      (rmpv_stream.stream_file.get_size inst h (withPriv v (.File w))) := by
  refine Sim.equal ?_
  tree_unfold
  unfold rmpv_stream.stream_file.get_size rmpv_stream.stream_file.priv_fd
  refine Sim.scope_seen (by decide) ?_
  intro nb M hnb hlt hm hw hwd
  have h_sees : sees M.world h := seen_carry h_seen hwd
  have hS := hS0.enter hm (fun i j => i = nb ∨ Nowhere i j)
  have hn : nb ∉ b :: P := fun hc => absurd (hS0.apart _ hc).1 (by omega)
  have hK : ¬ K nb := fun hc => absurd (hS0.kept.1 _ hc) (by omega)
  generalize hP : (fun (x : Achates.I64) (m' : Mem) (y : Aeneas.Std.Result _) => _) = P0
  inner_run1
  inner_run1
  obtain ⟨M1, e1, hS1, hw1⟩ := hS.local_undefine hn hK (fun _ => .inl rfl) hw
  carry refine Sim.step e1 ?_
  clear hS
  have hS := hS1
  obtain ⟨k, hA, ⟨h_fd, -⟩, -⟩ := hS.file_at hf
  inner_run1
  host_call
  clear h_sees
  rintro r M2 ⟨⟨ok, mode, size⟩, h1⟩ - ⟨⟨hu, hr, hv⟩, h_sees⟩
  dsimp only at hr hv ⊢
  replace hS := hS.local_wrote hu hn hK (fun _ => .inl rfl)
  replace hv : ok = true → FieldIs M2 (.obj nb 0) 24 Achates.U32 (imU32 mode) ∧ FieldIs M2 (.obj nb 0) 48 Achates.I64 (imI64 size) := hv
  obtain ⟨r, rfl⟩ := ex_i32 r
  have hend : ∀ (x : Achates.I64) (y : Aeneas.Std.I64), y = i64 x →
      Sim P0 (fun _ => pure x) M2 (.ok (y, h1, withPriv v (.File w))) := by
    intro x y hx
    subst hP
    exact Sim.leaf fun m'' h2 h3 => ⟨_, rfl, ⟨⟨hx, rfl⟩, seen_carry h_sees h3⟩, hS0.leave hnb hlt hm hS (h2 _ _ _ hS.moved) fun _ _ h => h.elim⟩
  cases ok with
  | false =>
    rw [if_neg (by simpa using hr)]
    exact hend _ _ rfl
  | true =>
    obtain ⟨h_mode, h_size⟩ := hv rfl
    obtain rfl : r = 0#i32 := by
      have h2 : (0 : Achates.I32) = imI32 0#i32 := by decide
      have h3 := hr.1 rfl
      rw [h2] at h3
      exact congrArg i32 h3
    have h_reg : (Achates.UInt.band (imU32 mode) (Achates.SInt.toU 32 (61440 : Achates.I32)) == Achates.SInt.toU 32 (32768 : Achates.I32)) =
        !((mode &&& rmpv_stream.stream_file.S_IFMT) != rmpv_stream.stream_file.S_IFREG) := by
      have h2 : rmpv_stream.stream_file.S_IFMT = 61440#u32 := by unfold rmpv_stream.stream_file.S_IFMT; rfl
      have h3 : rmpv_stream.stream_file.S_IFREG = 32768#u32 := by unfold rmpv_stream.stream_file.S_IFREG; rfl
      rw [h2, h3]
      have h4 : Achates.UInt.band (imU32 mode) (Achates.SInt.toU 32 (61440 : Achates.I32)) = imU32 (mode &&& 61440#u32) := rfl
      have h5 : Achates.SInt.toU 32 (32768 : Achates.I32) = imU32 32768#u32 := by decide
      rw [h4, h5, bne, Bool.not_not, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact ⟨fun h => congrArg u32 h, fun h => congrArg imU32 h⟩
    rw [if_pos (by decide)]
    refine Sim.step h_mode.load_add (Sim.step h_mode.load ?_)
    rw [h_reg]
    have h_tail : Sim P0 (fun f => do
        let t10 ← Ptr.add (.obj nb 0) 1 48
        let t11 ← Mem.load Achates.I64 t10
        if decide (t11 ≥ Achates.SInt.toS 64 (0 : Achates.I32)) = true then do
            let t12 ← Ptr.add (.obj nb 0) 1 48
            Mem.load Achates.I64 t12
          else pure (Achates.SInt.toS 64 (Achates.SInt.ofInt 32 (-1)))) M2
        (if size ≥ 0#i64 then .ok (size, h1, withPriv v (.File w)) else .ok ((-1)#i64, h1, withPriv v (.File w))) := by
      refine Sim.step h_size.load_add (Sim.step h_size.load ?_)
      refine Sim.ite_same (by simp only [img, decide_eq_true_eq]) (fun _ _ => ?_) (fun _ _ => hend _ _ (by decide))
      exact Sim.step h_size.load_add (Sim.tail (Sim.step h_size.load (hend _ _ rfl)))
    tree_port
    try simp only [if_true]
    tree_port
    cases h_r : ((mode &&& rmpv_stream.stream_file.S_IFMT) != rmpv_stream.stream_file.S_IFREG) with
    | false => simpa using h_tail
    | true =>
      simp only [Bool.not_true, Bool.not_false, if_true]
      refine Sim.step (hS.struct.struct.add _ (by decide)) (Sim.step hS.struct.load_seekable ?_)
      cases h_k : (withPriv v (.File w)).seekable with
      | false => simpa using hend _ (-1)#i64 (by decide)
      | true => simpa using h_tail

/-- `stream_file_get_size_owned_seen` for a world that answers a call by its
arguments alone. -/
theorem stream_file_get_size_owned (H : Type) (inst : rmpv_stream.host.Host H) (h : H) {init : Achates.M Unit}
    {wd : World} {K : Nat → Prop} {d : Nat} {m0 m : Mem} {N0 : List Nat} {W : Nat → Nat → Prop} {b c : Nat} {q : Ptr}
    {P : List Nat} {v : rmpv_stream.stream_h.Stream} {w : rmpv_stream.stream_file.Priv} {n : Nums}
    (hS0 : Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File w)) n m)
    (hf : v.fill_buffer = .FileFillBuffer) [Stream.Ext.fstat]
    (contract_fstat : Host.fstat Stream.Ext.fstat.call inst.fstat) :
    Equal (fun r m' y => (y.1 = i64 r ∧ y.2.2 = withPriv v (.File w)) ∧
        Loose init wd K d m0 N0 W b q (.obj c 0) P (withPriv v (.File w)) n m')
      (fun fuel => Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)) m
      (rmpv_stream.stream_file.get_size inst h (withPriv v (.File w))) :=
  (stream_file_get_size_owned_seen H inst h (sees := Host.Seen.Still) trivial hS0 hf
    ((Host.Seen.fstat_still _ _).mpr contract_fstat)).imp fun _ _ _ ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩

end StreamGen
end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta

/-- The port with its next operation at its head. -/
elab "port_norm" : tactic => portNorm

/-- Names the memory the stream is in. -/
elab "mem_is " x:ident : tactic => do
  let g ← getMainGoal
  let g' ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `hS | throwError "mem_is: no stream"
    let .fvar f := (← instantiateMVars d.type).appArg! | throwError "mem_is: the memory has no name"
    g.rename f x.getId
  replaceMainGoal [g']

/-- A number put into the local at `nb`: the member's address, if it is not
the first, and the store. `f` is what the member holds then, and the members
`fs` hold what they held. -/
elab "local_put " k:term:max ppSpace x:term:max ppSpace f:ident " keeps " "[" fs:ident,* "]" : tactic => do
  let hS := mkIdent `hS
  let hw := mkIdent `hw
  let hn := mkIdent `hn
  let hK := mkIdent `hK
  let hz := mkIdent `h_kept
  let hr := mkIdent `h_run
  evalTactic (← `(tactic| (
    try refine Equiv.Sim.step (($hw).add (k := $k) (by decide)) ?_
    first
      | (obtain ⟨_, $hr, $hS, $hw, $f, $hz⟩ := ($hS).local_num $hn $hK
          (fun _ => .inl rfl) $hw (by decide) $k $x (by decide) (by decide)
         carry refine Equiv.Sim.step $hr ?_)
      | (obtain ⟨_, $hr, $hS, $hw, $f, $hz⟩ := ($hS).local_zero $hn $hK
          (fun _ => .inl rfl) $hw $k (by decide) (by decide)
         carry refine Equiv.Sim.step $hr ?_))))
  for g in fs.getElems do
    evalTactic (← `(tactic| replace $g:ident := $hz _ _ _ $g (by decide)))

/-- What the `priv` of `stream_file.c` holds now. -/
macro "file_reopen" : tactic => `(tactic| (
  try clear $(mkIdent `h_fd) $(mkIdent `h_poll) $(mkIdent `h_reg) $(mkIdent `h_app) $(mkIdent `h_orig) $(mkIdent `h_cancel) $(mkIdent `h_named) $(mkIdent `h_priv)
  obtain ⟨k0, $(mkIdent `h_priv), ⟨$(mkIdent `h_fd), -, $(mkIdent `h_poll), $(mkIdent `h_reg), $(mkIdent `h_app), $(mkIdent `h_orig)⟩, $(mkIdent `h_cancel), $(mkIdent `h_named), -⟩ :=
    ($(mkIdent `hS)).file_at $(mkIdent `h_fn)
  replace $(mkIdent `h_fd) : FieldIs _ _ 0 Achates.I32 (imI32 _) := $(mkIdent `h_fd)
  replace $(mkIdent `h_orig) : FieldIs _ _ 8 Achates.I64 (imI64 _) := $(mkIdent `h_orig)))

/-- `file_reopen`, unless what is known of the `priv` is of the memory the goal is in. -/
elab "file_open" : tactic => withMainContext do
  let M := (← Equiv.SimTactic.goalArgs)[4]!
  let known := match (← getLCtx).findFromUserName? `h_fd with
    | some h => (h.type.find? (· == M)).isSome
    | none => false
  unless known do evalTactic (← `(tactic| file_reopen))

/-- A message without arguments: its format is a text of the program's. -/
macro "host_text" : tactic => `(tactic| first
  | exact (trivial : Equiv.Host.ArgsAre (A := rmpv_stream.rmpv_misc.cprintf.CArg) _ [] [])
  | (refine (?_ : Equiv.IsCStr _ _ _)
     have h_statics := ($(mkIdent `hS)).kept.ready
     clear * - h_statics
     static_region h_statics))

macro_rules | `(tactic| host_side) => `(tactic| host_text)

/-- Decides the tests of what is known. -/
macro "file_known" : tactic => `(tactic| try simp only [img, i64_imI64, global_simps, gt_iff_lt, Equiv.StreamGen.withPriv_twice, decide_true, decide_false,
  Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true, $(mkIdent `h_sz):ident])

/-- The end of a round after a read of nothing. -/
macro "file_end" : tactic => `(tactic| (
  refine Equiv.Sim.val ?_
  sim_norm
  file_known
  iterate 6 (try (tree_port; file_known))
  refine Equiv.Sim.port (Equiv.bind_ok_of $(mkIdent `h_rt1) _) ?_
  first
    | (refine Equiv.Sim.port ($(mkIdent `h_last) _ _ _ _ _) ?_
       refine Equiv.Sim.leaf ?_
       first
         | exact $(mkIdent `h_stop) _ _ _ $(mkIdent `hS)
         | exact $(mkIdent `h_stop) _ _ _ $(mkIdent `hS) $(mkIdent `h_sees))
    | (refine Equiv.Sim.add32 fun c hc _ => ?_
       rw [show c = $(mkIdent `rt1) by rw [$(mkIdent `h_rt1):ident] at hc; exact (by simpa using hc : _ = _).symm]
       refine Equiv.Sim.leaf ?_
       first
         | exact $(mkIdent `h_on) _ _ _ $(mkIdent `hfd) $(mkIdent `hS)
         | exact $(mkIdent `h_on) _ _ _ $(mkIdent `hfd) $(mkIdent `hS) $(mkIdent `h_sees))))

/-- A call outside in the rest of a round: it changes no memory of the program's. -/
macro "file_call" : tactic => `(tactic| (
  host_call
  first
    | (rintro x M4 ⟨y, h4⟩ - ⟨hq, h_same⟩
       try dsimp only at h_same ⊢
       subst h_same
       replace $(mkIdent `hS) := ($(mkIdent `hS)).quiet hq
       cases y)
    | (rintro x M4 h4 - hq
       try dsimp only at hq ⊢
       replace $(mkIdent `hS) := ($(mkIdent `hS)).quiet hq)
    | (clear $(mkIdent `h_sees)
       rintro x M4 ⟨y, h4⟩ - ⟨⟨hq, h_same⟩, $(mkIdent `h_sees)⟩
       try dsimp only at h_same $(mkIdent `h_sees):ident ⊢
       subst h_same
       replace $(mkIdent `hS) := ($(mkIdent `hS)).quiet hq
       cases y)
    | (clear $(mkIdent `h_sees)
       rintro x M4 h4 - ⟨hq, $(mkIdent `h_sees)⟩
       try dsimp only at hq $(mkIdent `h_sees):ident ⊢
       replace $(mkIdent `hS) := ($(mkIdent `hS)).quiet hq)
  all_goals file_known))

/-- `p->appending = true;`. -/
macro "file_grows" : tactic => `(tactic| (
  obtain ⟨_, -, -, -, -, M5, h_run, $(mkIdent `hS)⟩ := ($(mkIdent `hS)).file_at $(mkIdent `h_fn)
  carry refine Equiv.Sim.step h_run ?_
  try dsimp only at $(mkIdent `hS):ident
  file_known))

/-- The rest of a round after a read of nothing, where the members of the `priv` that are tested are known. -/
elab "file_run1" : tactic => Tactic.withoutRecover do
  simNorm
  let op ← withMainContext do return (← Equiv.SimTactic.nextOp).bind (·.getAppFn.constName?)
  match op with
  | some ``Pure.pure => evalTactic (← `(tactic| file_end))
  | some ``Achates.Mem.store => evalTactic (← `(tactic| file_grows))
  | _ =>
    let s ← saveState
    try evalTactic (← `(tactic| (file_open; inner_run1; file_known)))
    catch _ =>
      s.restore
      evalTactic (← `(tactic| first | file_call | (tree_port; file_known)))

end Equiv.TreeTactic
