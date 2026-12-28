import StreamEquiv.ConcatSize
import StreamEquiv.TreeWrite
import StreamEquiv.FileSteps

/-!
# A backend's other functions, for a stream that wraps none

`seek`, `get_size` and `write_buffer` of `stream_bstr.c`, `stream_cb.c` and
`stream_file.c`, and `get_size` of `stream_concat.c`, against the port's, in
the form of `Seeks`, `Still` and `Writes`. None of them writes a byte of the
memory it was called with.
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

def Host.writeN {H : Type} (f : I32 → Ptr → U64 → Achates.M I64)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (buf : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32),
    Region m buf (s.val.take (SInt.toInt len).toNat) → 0 ≤ SInt.toInt len → SInt.toInt len ≤ (s.length : Int) →
    Equal (fun r m' y => Unchanged m m' ∧ y.1 = i32 (SInt.toS 32 r) ∧ -1 ≤ SInt.toInt r ∧ SInt.toInt r ≤ SInt.toInt len)
      (fun _ => f fd buf (SInt.toU 64 len)) m (g h (i32 fd) s (i32 len))

variable {H : Type} (inst : host.Host H) {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m m' : Mem}
  {N : List Nat} {p : Ptr} {v : stream_h.Stream}

/-! ## The stream each is handed -/

/-- A stream with a function of `stream_file.c`'s has its backend. -/
theorem Tree.file (h : Tree wd K d m p v N) (hf : v.write_buffer = .FileWriteBuffer ∨ v.seek = .FileSeek ∨
    v.get_size = .FileGetSize) : ∃ b c w, p = .obj b 0 ∧ v.priv_ = .File w ∧ FieldIs m (.obj b 0) 80 Ptr (.obj c 0) ∧
      Rel_priv_stream_file m (.obj c 0) w ∧ BitsAre m (.obj b 0) 144 1 1 v.seekable.toNat := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  replace hf : (∃ w, v.priv_ = .File w) ∨ v.seek = .FileSeek ∨ v.get_size = .FileGetSize := hf.imp_left fun hf => by
    have := h1.clan.pens
    rw [hf] at this
    revert this
    cases v.priv_ <;> intro this <;> first | exact ⟨_, rfl⟩ | exact this.elim
  have h6 := h1.fixed
  unfold FixedAt at h6
  replace h6 := h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h7 := h1.priv
  have key : ∀ {P : List Nat}, Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P → ∃ c w, pp = .obj c 0 ∧
      v.priv_ = .File w ∧ Rel_priv_stream_file m (.obj c 0) w := by
    rintro P (⟨-, g1, g2, -, g3⟩ | ⟨_, _, _, _, -, -, g3, -, g1, g2, -⟩ | ⟨c, _, w, rfl, -, g3, -, g1, g2, -, g5, -⟩ |
      ⟨_, _, -, -, g3, -, g1, g2, -⟩ | ⟨_, _, -, -, g3, -, g1, g2, -⟩)
    case inr.inr.inl => exact ⟨c, w, rfl, g3, g5⟩
    all_goals (exfalso; rcases hf with ⟨w', hf⟩ | hf | hf <;> simp [hf] at g1 g2 g3)
  have h8 : ∃ c w, pp = .obj c 0 ∧ v.priv_ = .File w ∧ Rel_priv_stream_file m (.obj c 0) w := by
    cases d with
    | zero => exact key h3
    | succ d =>
      rcases h3 with h3 | ⟨_, _, _, _, _, -, -, g3, -, g1, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, g3, -, g1, g2, -⟩ |
        ⟨_, _, _, _, _, -, -, g3, -, g1, g2, -⟩
      · exact key h3
      all_goals (exfalso; rcases hf with ⟨w', hf⟩ | hf | hf <;> simp [hf] at g1 g2 g3)
  obtain ⟨c, w, rfl, g1, g2⟩ := h8
  exact ⟨b, c, w, rfl, g1, h7, g2, h6⟩

/-- A stream with a function of `stream_cb.c`'s has its backend. -/
theorem Tree.cb (h : Tree wd K d m p v N) (hf : v.seek = .CbSeek ∨ v.get_size = .CbGetSize) :
    ∃ b c w, p = .obj b 0 ∧ v.priv_ = .Cb w ∧ FieldIs m (.obj b 0) 80 Ptr (.obj c 0) ∧
      Host.CbInfoAt wd.cbs m (.obj c 0) w.info := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  have h7 := h1.priv
  have key : ∀ {P : List Nat}, Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P → ∃ c w, pp = .obj c 0 ∧
      v.priv_ = .Cb w ∧ Host.CbInfoAt wd.cbs m (.obj c 0) w.info := by
    rintro P (⟨-, g1, g2, -, g3⟩ | ⟨_, _, _, _, -, -, g3, -, g1, g2, -⟩ | ⟨_, _, _, -, -, g3, -, g1, g2, -⟩ |
      ⟨_, _, -, -, g3, -, g1, g2, -⟩ | ⟨c, w, rfl, -, g3, -, g1, g2, -, g5⟩)
    case inr.inr.inr.inr => exact ⟨c, w, rfl, g3, g5⟩
    all_goals (exfalso; rcases hf with hf | hf <;> simp [hf] at g1 g2)
  have h8 : ∃ c w, pp = .obj c 0 ∧ v.priv_ = .Cb w ∧ Host.CbInfoAt wd.cbs m (.obj c 0) w.info := by
    cases d with
    | zero => exact key h3
    | succ d =>
      rcases h3 with h3 | ⟨_, _, _, _, _, -, -, g3, -, g1, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, g3, -, g1, g2, -⟩ |
        ⟨_, _, _, _, _, -, -, g3, -, g1, g2, -⟩
      · exact key h3
      all_goals (exfalso; rcases hf with hf | hf <;> simp [hf] at g1 g2)
  obtain ⟨c, w, rfl, g1, g2⟩ := h8
  exact ⟨b, c, w, rfl, g1, h7, g2⟩

/-- A stream whose `get_size` is that of `stream_bstr.c` has its backend. -/
theorem Tree.bstr (h : Tree wd K d m p v N) (hf : v.get_size = .BsGetSize) :
    ∃ b c w, p = .obj b 0 ∧ v.priv_ = .Bstr w ∧ FieldIs m (.obj b 0) 80 Ptr (.obj c 0) ∧
      FieldIs m (.obj c 0) 8 U64 (UInt.ofNat 64 w.data.val.length) := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  have h7 := h1.priv
  have key : ∀ {P : List Nat}, Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P → ∃ c w, pp = .obj c 0 ∧
      v.priv_ = .Bstr w ∧ FieldIs m (.obj c 0) 8 U64 (UInt.ofNat 64 w.data.val.length) := by
    rintro P (⟨-, -, g2, -, -⟩ | ⟨c, _, _, w, rfl, -, g3, -, -, g2, -, -, g5, -⟩ | ⟨_, _, _, -, -, -, -, -, g2, -⟩ |
      ⟨_, _, -, -, -, -, -, g2, -⟩ | ⟨_, _, -, -, -, -, -, g2, -⟩)
    case inr.inl => exact ⟨c, w, rfl, g3, g5⟩
    all_goals simp [hf] at g2
  have h8 : ∃ c w, pp = .obj c 0 ∧ v.priv_ = .Bstr w ∧ FieldIs m (.obj c 0) 8 U64 (UInt.ofNat 64 w.data.val.length) := by
    cases d with
    | zero => exact key h3
    | succ d =>
      rcases h3 with h3 | ⟨_, _, _, _, _, -, -, -, -, -, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, g2, -⟩ |
        ⟨_, _, _, _, _, -, -, -, -, -, g2, -⟩
      · exact key h3
      all_goals simp [hf] at g2
  obtain ⟨c, w, rfl, g1, g2⟩ := h8
  exact ⟨b, c, w, rfl, g1, h7, g2⟩

/-- A stream whose `get_size` is that of `stream_concat.c` has its backend. -/
theorem Tree.strung (h : Tree wd K d m p v N) (hf : v.get_size = .ConcatGetSize) :
    ∃ b c w, p = .obj b 0 ∧ v.priv_ = .Concat w ∧ FieldIs m (.obj b 0) 80 Ptr (.obj c 0) ∧
      Rel_priv_stream_concat m (.obj c 0) w := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  have h7 := h1.priv
  have key : ∀ {P : List Nat}, ¬ Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P := by
    rintro P (⟨-, -, g2, -, -⟩ | ⟨_, _, _, _, -, -, -, -, -, g2, -⟩ | ⟨_, _, _, -, -, -, -, -, g2, -⟩ |
      ⟨_, _, -, -, -, -, -, g2, -⟩ | ⟨_, _, -, -, -, -, -, g2, -⟩)
    all_goals simp [hf] at g2
  cases d with
  | zero => exact (key h3).elim
  | succ d =>
    rcases h3 with h3 | ⟨_, _, _, _, _, -, -, -, -, -, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, g2, -⟩ |
      ⟨c, w, _, _, _, rfl, -, g1, -, -, -, -, g3, -⟩
    · exact (key h3).elim
    · simp [hf] at g2
    · simp [hf] at g2
    · exact ⟨b, c, w, rfl, g1, h7, g3⟩

/-! ## What is left -/

/-- The length of a `struct bstr` as `get_size` returns it. -/
theorem size_of_len (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Aeneas.Std.UScalar.hcast .I64 (Aeneas.Std.alloc.vec.Vec.len w) = i64 (UInt.toS 64 (UInt.ofNat 64 w.val.length)) := by
  apply congrArg Aeneas.Std.IScalar.mk
  apply BitVec.eq_of_toNat_eq
  have h1 : (Aeneas.Std.alloc.vec.Vec.len w).val = w.val.length := Aeneas.Std.alloc.vec.Vec.len_val w
  have h2 : (Aeneas.Std.alloc.vec.Vec.len w).bv.toNat = w.val.length := h1
  show (BitVec.setWidth 64 _).toNat = (BitVec.ofNat 64 _).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact congrArg (· % 2 ^ 64) h2

/-- What a `get_size` leaves: the port's answer, the stream but for what its
backend holds of its own, and every block as it was. -/
def Stays (wd : World) (K : Nat → Prop) (d : Nat) (m : Mem) (s : Ptr) (v : stream_h.Stream) (N : List Nat)
    (r : I64) (m' : Mem) (x : Aeneas.Std.I64) (v' : stream_h.Stream) : Prop :=
  (x = i64 r ∧ OnlyPriv v v') ∧ Unchanged m m' ∧ Tree wd K d m' s v' N

/-- Each `get_size` does what the port's does and changes no memory that was
in use (`Stays`), and more fuel changes no run of it. -/
structure AllStays (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (inst : host.Host H) (c : SizeFns) : Prop where
  does : ∀ f, f ≠ .Null → ∀ (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat), KeptIn init K m → Tree wd K d m s v N →
    v.get_size = f → Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2) (fun fuel => c f fuel s) m (backend.call_get_size inst h v)
  mono : ∀ f s, FuelMono (fun fu => c f fu s)


/-- A call that changes no block of the memory it was called with leaves
the stream. -/
theorem Tree.still (h : Tree wd K d m p v N) (hk : KeptIn init K m) (hU : Unchanged m m') :
    Tree wd K d m' p v N ∧ KeptIn init K m' ∧ Moved m m' N N Nowhere := by
  have hm : ∀ A : List Nat, (∀ i ∈ A, i < m.blocks.size) → Moved m m' A A Nowhere := fun A _ => moved_unchanged hU A Nowhere
  have h0 := hm [] (by simp)
  have hK := hk.off (A := []) (W := Nowhere) (by simp) (fun _ _ h => h.elim)
  exact ⟨⟨h.node.moved h0 hK (fun hB => Backing.moved h0 hK hB) (fun i _ => ⟨by simp, fun _ h => h⟩), h.nodup,
      fun i hi => ⟨h0.lt (h.apart i hi).1, (h.apart i hi).2⟩⟩,
    hk.moved h0 (by simp) (fun _ _ h => h.elim), hm N fun i hi => (h.apart i hi).1⟩

theorem same_block (hU : Unchanged m m') (h : Tree wd K d m p v N) : SameBlock m m' p := by
  rintro b o he
  obtain ⟨⟨b', _, _, _, h1, rfl, -⟩, -, h5⟩ := h
  cases h1.symm.trans he
  have hb := (h5 b (by simp)).1
  exact (hU.2.1 b hb).trans (Array.getElem?_eq_getElem hb).symm

theorem AllStays.still {c : SizeFns} (h : AllStays init wd K d inst c) : AllStill init wd K d inst c :=
  ⟨fun f hf m h1 s v N hk hs hv => (h.does f hf m h1 s v N hk hs hv).imp fun _ _ _ ⟨⟨g1, _⟩, g2, g3⟩ => ⟨g1, g2, g3⟩, h.mono⟩

theorem AllStays.size {c : SizeFns} (h : AllStays init wd K d inst c) : AllSize init wd K d inst c :=
  ⟨fun f hf m h1 s v N hk hs hv => (h.does f hf m h1 s v N hk hs hv).imp fun _ m' _ ⟨⟨g1, g4⟩, g2, g3⟩ =>
    ⟨⟨g1, g4, same_block g2 hs⟩, N, g3, (hs.still hk g2).2.2⟩, h.mono⟩

/-! ## The functions -/

/-- `get_size` of `stream_bstr.c`. -/
theorem bs_stays (m : Mem) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hs : Tree wd K d m s v N) (hv : v.get_size = .BsGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2) (fun fuel => Stream.Stream.Stream_bstr_c.bs_get_size fuel s) m
      (stream_bstr.bs_get_size v) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨q', h3, h4⟩⟩ := hs.bstr hv
  unfold Stream.Stream.Stream_bstr_c.bs_get_size stream_bstr.bs_get_size
  simp only [stream_eta]
  rw [hp]
  dsimp only [Aeneas.Std.lift]
  rw [Aeneas.Std.bind_ok]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3 (Sim.step h4 ?_))))
  refine Sim.leaf ⟨(_, v), rfl, ⟨?_, OnlyPriv.refl v⟩, unchanged_refl _, hs⟩
  dsimp only
  exact size_of_len _

/-- `seek` of `stream_bstr.c`. -/
theorem bs_seeks (m : Mem) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : I64) (hs : Tree wd K d m s v N) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2) (fun fuel => Stream.Stream.Stream_bstr_c.bs_seek fuel s pos) m
      (stream_bstr.bs_seek v (i64 pos)) :=
  Sim.equal (Sim.leaf ⟨_, rfl, rfl, N, hs, Moved.refl _ _ _⟩)

/-- `get_size` of `stream_concat.c`. -/
theorem concat_stays (m : Mem) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hs : Tree wd K d m s v N) (hv : v.get_size = .ConcatGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2) (fun fuel => Stream.Stream.Stream_concat_c.get_size fuel s) m
      (stream_concat.get_size v) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨q', h3, h4⟩, -⟩ := hs.strung hv
  unfold Stream.Stream.Stream_concat_c.get_size stream_concat.get_size
  simp only [stream_eta]
  rw [hp]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3 ?_)))
  rw [show (fun _ : Nat => Mem.load I64 q') = fun _ => Mem.load I64 q' >>= pure from funext fun _ => (bind_pure _).symm]
  exact Sim.step h4 (Sim.leaf ⟨(_, v), rfl, ⟨rfl, OnlyPriv.refl v⟩, unchanged_refl _, hs⟩)

/-- `get_size` of `stream_file.c`. -/
theorem file_stays [Stream.Ext.fstat] (hc : Host.fstat Stream.Ext.fstat.call inst.fstat)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.get_size = .FileGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2) (fun fuel => Stream.Stream.Stream_file_c.get_size fuel s) m
      (stream_file.get_size inst h v) := by
  obtain ⟨b, c, w, rfl, hp, h1, ⟨h2, -⟩, h3⟩ := hs.file (.inr (.inr hv))
  rw [size_port inst h v w hp]
  obtain ⟨n, hn⟩ := file_size_made inst h hc h1 h2 h3
  refine ⟨n, fun fuel hf => ?_⟩
  have := hn fuel hf
  rw [show i32 (⟨w.fd.bv⟩ : I32) = w.fd from rfl] at this
  rw [← bind_pure ((Stream.Stream.Stream_file_c.get_size fuel (.obj b 0)).run m)]
  refine agree_bind this fun r m1 y ⟨hU, hy⟩ => .inl ⟨r, m1, rfl, (y.1, y.2, v), rfl, ⟨hy, OnlyPriv.refl v⟩, hU, (hs.still hk hU).1⟩

/-- `seek` of `stream_file.c`. -/
theorem file_seeks [Stream.Ext.lseek] (hc : Host.lseekSet Stream.Ext.lseek.call inst.lseek_set)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .FileSeek) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_file_c.seek fuel s pos) m (stream_file.seek inst h v (i64 pos)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨h3, -⟩, -⟩ := hs.file (.inr (.inl hv))
  unfold Stream.Stream.Stream_file_c.seek stream_file.seek stream_file.priv_fd
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3.load0 ?_)))
  refine Sim.call (hc m h ⟨w.fd.bv⟩ pos) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
  obtain ⟨x, h'⟩ := y
  obtain ⟨hU, hy⟩ := hy
  dsimp only at hy ⊢
  subst hy
  obtain ⟨g1, -, g2⟩ := hs.still hk hU
  by_cases hr : r = SInt.toS 64 (SInt.ofInt 32 (-1))
  · subst hr
    exact Sim.leaf ⟨(0#i32, h', v), rfl, (by decide : 0#i32 = i32 (SInt.ofBool 32 (SInt.toS 64 (SInt.ofInt 32 (-1)) != SInt.toS 64 (SInt.ofInt 32 (-1))))), _, g1, g2⟩
  · refine Sim.leaf ⟨(1#i32, h', v), if_neg (fun he => hr (by cases r; exact congrArg SInt.mk (congrArg Aeneas.Std.IScalar.bv he))), ?_, _, g1, g2⟩
    dsimp only
    rw [bne_iff_ne.mpr hr]
    rfl

/-- `write_buffer` of `stream_file.c`. -/
theorem file_writes [Stream.Ext.write] (hc : Host.writeN Stream.Ext.write.call inst.write)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (buf : Ptr)
    (t : Aeneas.Std.Slice Aeneas.Std.U8) (len : I32) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.write_buffer = .FileWriteBuffer)
    (hb : Region m buf (t.val.take (SInt.toInt len).toNat)) (h0 : 0 < SInt.toInt len) (hl : SInt.toInt len ≤ t.length) :
    Equal (fun r m' y => (y.1 = i32 r ∧ SInt.toInt r ≤ SInt.toInt len) ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_file_c.write_buffer fuel s buf len) m
      (stream_file.write_buffer inst h v t (i32 len)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, ⟨h3, -⟩, -⟩ := hs.file (.inl hv)
  unfold Stream.Stream.Stream_file_c.write_buffer stream_file.write_buffer stream_file.priv_fd
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h3.load0 ?_)))
  refine Sim.call (hc m h ⟨w.fd.bv⟩ buf t len hb (by omega) hl) (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
  obtain ⟨x, h'⟩ := y
  obtain ⟨hU, hy, hr1, hr2⟩ := hy
  dsimp only at hy ⊢
  subst hy
  obtain ⟨g1, -, g2⟩ := hs.still hk hU
  refine Sim.leaf ⟨_, rfl, ⟨rfl, ?_⟩, _, g1, g2⟩
  have h4 : SInt.toInt len < 2 ^ 31 := BitVec.toInt_lt (x := len.bv)
  have h5 : (SInt.toS 32 r).toInt = Int.bmod r.toInt (2 ^ 32) := by
    simp only [SInt.toS, SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt]
  rw [h5, Int.bmod_eq_of_le (by omega) (by omega)]
  exact hr2

/-- `get_size` of `stream_cb.c`. -/
theorem cb_stays [Stream.Ext.«long(*)(void*)»] (hc : Host.sizeFn wd.cbs Stream.Ext.«long(*)(void*)».call inst.size_fn)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (hk : KeptIn init K m) (hs : Tree wd K d m s v N)
    (hv : v.get_size = .CbGetSize) :
    Equal (fun r m' y => Stays wd K d m s v N r m' y.1 y.2.2) (fun fuel => Stream.Stream.Stream_cb_c.get_size fuel s) m
      (stream_cb.get_size inst h v) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, h3, -, -, ⟨q', h4, h5⟩, -, -, -, -, h6, -⟩ := hs.cb (.inr hv)
  unfold Stream.Stream.Stream_cb_c.get_size stream_cb.get_size client.has_size_fn
  simp only [stream_eta]
  rw [hp]
  dsimp only
  rw [Aeneas.Std.bind_ok]
  replace hc := hc m h w.info
  revert hc h6 h5
  generalize (wd.cbs w.info.id).size = pz
  intro h5 h6 hc
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h4 (Sim.step h5 ?_))))
  have hnone : Sim (Ret fun r m' y => Stays wd K d m (.obj b 0) v N r m' y.1 y.2.2) (fun _ => (pure (SInt.toS 64 (SInt.ofInt 32 (-1))) : Achates.M I64)) m
      (.ok ((-1)#i64, h, v)) := Sim.leaf ⟨_, rfl, ⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), OnlyPriv.refl v⟩, unchanged_refl _, hs⟩
  cases pz with
  | null =>
    rw [if_neg (by simp), if_neg (by simp [h6])]
    exact hnone
  | _ =>
    rw [if_pos (by simp), if_pos (by simp [h6])]
    refine Sim.step h4 (Sim.step h5 (Sim.step h3.load0 ?_))
    refine Sim.call hc (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
    obtain ⟨x, h'⟩ := y
    obtain ⟨hU, hy⟩ := hy
    dsimp only at hy ⊢
    subst hy
    have g1 := (hs.still hk hU).1
    refine Sim.ite_same (i64_nonneg r) (fun _ _ => Sim.leaf ⟨_, rfl, ⟨rfl, OnlyPriv.refl v⟩, hU, g1⟩)
      fun _ _ => Sim.leaf ⟨_, rfl, ⟨(by decide : (-1)#i64 = i64 (SInt.toS 64 (SInt.ofInt 32 (-1)))), OnlyPriv.refl v⟩, hU, g1⟩

/-- `seek` of `stream_cb.c`. -/
theorem cb_seeks [Stream.Ext.«long(*)(void*,long)»] (hc : Host.seekFn wd.cbs Stream.Ext.«long(*)(void*,long)».call inst.seek_fn)
    (m : Mem) (h : H) (s : Ptr) (v : stream_h.Stream) (N : List Nat) (pos : I64) (hk : KeptIn init K m)
    (hs : Tree wd K d m s v N) (hv : v.seek = .CbSeek) :
    Equal (fun r m' y => y.1 = i32 r ∧ After wd K d m s N Nowhere m' y.2.2)
      (fun fuel => Stream.Stream.Stream_cb_c.seek fuel s pos) m (stream_cb.seek inst h v (i64 pos)) := by
  obtain ⟨b, c, w, rfl, hp, ⟨q, h1, h2⟩, h3, -, ⟨q', h4, h5⟩, -⟩ := hs.cb (.inl hv)
  unfold Stream.Stream.Stream_cb_c.seek stream_cb.seek
  simp only [stream_eta]
  rw [hp]
  dsimp only
  replace hc := hc m h w.info pos
  revert hc h5
  generalize (wd.cbs w.info.id).seek = pz
  intro h5 hc
  refine Sim.equal (Sim.step h1 (Sim.step h2 (Sim.step h4 (Sim.step h5 (Sim.step h3.load0 ?_)))))
  cases pz with
  | null => exact Sim.undef (Host.run_ub _ _) trivial
  | _ =>
    refine Sim.call hc (FuelMono.of_const fun _ _ => rfl) fun r m1 y _ hy => ?_
    obtain ⟨x, h'⟩ := y
    obtain ⟨hU, hy⟩ := hy
    dsimp only at hy ⊢
    subst hy
    obtain ⟨g1, -, g2⟩ := hs.still hk hU
    by_cases hr : i64 r ≥ 0#i64
    · refine Sim.leaf ⟨(1#i32, h', v), if_pos hr, ?_, _, g1, g2⟩
      dsimp only
      rw [(i64_nonneg r).mpr hr]
      rfl
    · refine Sim.leaf ⟨(0#i32, h', v), if_neg hr, ?_, _, g1, g2⟩
      dsimp only
      rw [Bool.eq_false_iff.mpr fun h => hr ((i64_nonneg r).mp h)]
      rfl

end Equiv.StreamGen
