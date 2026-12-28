import StreamEquiv.FirstRing
import StreamEquiv.Infos
import StreamEquiv.TreeClose

/-!
# What `stream_create_instance` asks of a backend, and what it leaves

`AllOpen` is the contract of the `open` and `open2` functions the statics of
`Infos.lean` point to: each does with a new stream what the port's does
(`OpenSpec`). A backend that wraps a stream calls
`stream_create_with_args` for it, so the contract is taken of the functions
at one depth of such calls by those at the next.

`Created` is what is left of the memory where a stream was made and where
none was, and `opened_ring` the step to it from an open that worked
(`OpenLeft`) and the ring made after it (`ring_first`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-! ## The opens -/

/-- The C side's functions for each `open` and `open2`, by their fuel. -/
abbrev OpenFns := backend.OpenFn → Nat → Ptr → M I32
abbrev Open2Fns := backend.Open2Fn → Nat → Ptr → Ptr → M I32

/-- And for each `close`. -/
abbrev CloseFns := backend.CloseFn → Nat → Ptr → M Unit

/-- The `special_arg` that mpv hands to the `open2` `f`: `stream_memory.c`
is never handed the list of `stream_concat.c`, and `stream_concat.c` never a
`struct bstr`. The two that open the stream under them, `stream_slice.c` and
`stream_aes_ctr.c`, hand their arguments on, and mpv only ever finds them by
the URL: they are given no `sinfo` and no `special_arg`. -/
def SpecialFits (f : backend.Open2Fn) (a : stream_h.StreamOpenArgs) : Prop :=
  (f = .MemoryOpen2 → ∀ ss, a.special_arg ≠ .Concat ss) ∧ (f = .ConcatOpen2 → ∀ w, a.special_arg ≠ .Bstr w) ∧
    ((f = .SliceOpen2 ∨ f = .AesCtrOpen2) → a.sinfo = none ∧ a.special_arg = .Null)

/-- As `OpenSpec`, for an `open`, which is handed the stream alone. -/
def OpenSpec1 {H : Type} (init : M Unit) (wd : World) (K : Nat → Prop) (f : Nat → Ptr → M I32)
    (g : H → stream_h.Stream → Aeneas.Std.Result (Aeneas.Std.I32 × H × stream_h.Stream)) : Prop :=
  ∀ (m : Mem) (h : H) (b : Nat) (c : CStream) (ip gp : Ptr) (v : stream_h.Stream),
    Newborn init wd K m b c ip gp v →
    Equal (fun r m' y => y.1 = i32 r ∧ OpenLeft init wd K [] m b c ip gp v r m' y.2.2)
      (fun fuel => f fuel (.obj b 0)) m (g h v)

/-- Each backend opens a new stream as the port's does, whatever the blocks
it may only read (`K`), and more fuel changes no run of it. -/
structure AllOpen {H : Type} (init : M Unit) (wd : World) (inst : host.Host H) (c1 : OpenFns) (c2 : Open2Fns) :
    Prop where
  opens : ∀ f, f ≠ .Null → ∀ K, OpenSpec1 init wd K (c1 f) (fun h v => backend.call_open inst h f v)
  opens2 : ∀ f, f ≠ .Null → ∀ K, OpenSpec init wd K (SpecialFits f) (c2 f)
    (fun h v a => backend.call_open2 inst h f v a)
  mono : ∀ f s, FuelMono fun fu => c1 f fu s
  mono2 : ∀ f s a, FuelMono fun fu => c2 f fu s a

/-! ## What is left -/

/-- A block of the world's that a call left live. -/
def OthersAre (N : List Nat) (k : Nat) (m : Mem) : Prop :=
  ∀ (i : Nat) (blk : Block), k ≤ i → m.blocks[i]? = some blk → blk.live = true →
    (WorldBlock blk ∧ blk.parent = none) ∨ ∃ r ∈ N, InTree m r i

/-- What a function that makes a stream, called at `m`, leaves at `m'`: the
pointer to it is where the caller asked for it, at byte `ro` of the block
`rb`, no other byte of the caller's is changed, and all that is new and live
is the stream's or the world's. `none` is NULL there. The stream's own blocks
are new, or of the streams it was given (`G`). -/
def Created (init : M Unit) (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (rb : Nat) (ro : Int)
    (m' : Mem) (o : Option stream_h.Stream) : Prop :=
  ∃ p, (∀ i, i < m.blocks.size → m'.blocks[i]? = (wr m rb ro (CVal.encode p)).blocks[i]?) ∧
    m.blocks.size ≤ m'.blocks.size ∧ ParentsIn m' ∧
    match o with
    | none => p = .null ∧ OthersAre [] m.blocks.size m'
    | some v => ∃ d K' N, KeptIn init K' m' ∧ (∀ i, K i → K' i) ∧ (∀ i, K' i → K i ∨ m.blocks.size ≤ i) ∧
        Tree wd K' d m' p v N ∧ (∀ i ∈ N, m.blocks.size ≤ i ∨ i ∈ G) ∧ OthersAre N m.blocks.size m'

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m m1 M M' : Mem} {b nb rb : Nat} {ro : Int}
  {c : CStream} {ip gp : Ptr} {v v' : stream_h.Stream} {R R' : Rim} {E : List (Nat × Slot)}
  {k : Aeneas.Std.U32} {buf : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}

/-- A block stays in a tree where every block that has a parent is as it was. -/
theorem inTree_keep {r i : Nat} (h : InTree M r i)
    (hs : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.parent ≠ none → M'.blocks[i]? = some blk) : InTree M' r i := by
  induction h with
  | root => exact .root
  | child hb hl hk hp _ ih => exact .child (hs _ _ hb (by rw [hp]; exact nofun)) hl hk hp ih

/-- The members of the C struct with its ring. -/
theorem StreamFits.ring (h : StreamFits wd.names K m b c v) (p : Ptr) :
    StreamFits wd.names K m b (ringC c k p) (ringV v k buf) :=
  { h with start := rfl, cur := rfl, stop := rfl, mask := rfl }

/-- The stream that an open left, once it has its ring. -/
theorem opened_ring (hp : ParentsIn m) (h0 : ∀ i, R.dt i → R'.dt i) (h1 : ∀ i, R.far i → R'.far i)
    (hW : Heap m 0 b R ((b, streamS c (headCells ip gp)) :: E) M) (ho : R.own = [])
    (hd : DtorsOk R' b M) (hsz : m.blocks.size ≤ m1.blocks.size) (hbm : b < m1.blocks.size) (hbK : ¬ K b)
    (hbG : b ∉ G) {K' : Nat → Prop} {d : Nat} {P : List Nat} (hK : KeptIn init K' M)
    (hK' : ∀ i, K' i → K i ∨ m1.blocks.size ≤ i) (hF : StreamFits wd.names K' M b c v')
    (hB : Backing wd K' M d c.priv v'.fill_buffer v'.seek v'.get_size v'.priv_ P) (hP : P.Nodup)
    (hP' : ∀ i ∈ P, (m1.blocks.size ≤ i ∨ i ∈ G) ∧ i < M.blocks.size ∧ ¬ K' i)
    (hH : Housed R' M b c.priv v') (hf : ∀ i, R'.far i → ∃ r ∈ P, InTree M r i)
    (hW1 : Heap M 0 b (openRim b) [(b, streamS (ringC c k (.obj nb 0)) (headCells ip gp)),
      (nb, objS (some b) buf.val.length [])] M')
    (hR : Ring M' nb buf.val 0 k.val) (hM : Moved M M' [b] [b, nb] Nowhere) :
    KeptIn init K' M' ∧ Tree wd K' d M' (.obj b 0) (ringV v' k buf) (b :: nb :: P) ∧
      OthersAre (b :: nb :: P) m.blocks.size M' := by
  have hbK' : ¬ K' b := fun h => (hK' b h).elim hbK (by omega)
  have hbP : b ∉ P := fun h => (hP' b h).1.elim (by omega) hbG
  have hoff : Off K' M [b] Nowhere := hK.off (by simpa using hbK') (fun _ _ h => h.elim)
  have hsame : ∀ i, i < M.blocks.size → i ≠ b → M'.blocks[i]? = M.blocks[i]? := fun i hi hn =>
    hW1.old i hi fun h => hn (List.mem_singleton.mp h)
  have hne := hW1.ent_ne (j := 0) (j' := 1) rfl rfl (by decide)
  have hnb : M.blocks.size ≤ nb := (hW1.ent_at (j := 1) rfl).1.resolve_left
    fun h => hne (List.mem_singleton.mp h)
  obtain ⟨blk0, hb0, hs0⟩ := hW.ent (j := 0) rfl
  obtain ⟨blk, hb, hs⟩ := hW1.ent (j := 0) rfl
  obtain ⟨blk', hb', hs'⟩ := hW1.ent (j := 1) rfl
  have hbM := (Array.getElem?_eq_some_iff.mp hb0).1
  have hnM := (Array.getElem?_eq_some_iff.mp hb').1
  have hKM : KeptIn init K' M' := hK.moved hM (by simpa using hbK') (fun _ _ h => h.elim)
  have hkeep : ∀ (i : Nat) (blk : Block), M.blocks[i]? = some blk → blk.parent ≠ none → M'.blocks[i]? = some blk :=
    fun i blk h2 h3 => by
      rw [hsame i (Array.getElem?_eq_some_iff.mp h2).1 (fun he => ?_), h2]
      subst he
      obtain rfl := Option.some.inj (hb0.symm.trans h2)
      exact h3 hs0.2.2.2.2.2.2.1
  have hclan : Clan M' b (ringV v' k buf) (.obj nb 0) c.priv := by
    refine ⟨hW1.parents, ⟨blk, hb, hs.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.1⟩, fun r j he => by
      cases he; exact kid_of_objS ⟨blk', hb', hs'⟩, fun r j he => ?_, hH.fits, hH.pens, fun i x e hi hx he => ?_⟩
    · have hkid := hH.kid r j he
      have hrb : r ≠ b := by
        rintro rfl
        obtain ⟨x, h2, h3⟩ := hkid.held
        obtain rfl := Option.some.inj (hb0.symm.trans h2)
        obtain ⟨_, _, -, h4⟩ := h3 hs0.1 hs0.2.2.2.2.1
        rw [hs0.2.2.2.2.2.2.1] at h4
        cases h4
      exact hkid.same (hsame r hkid.held.lt hrb)
    · have hin : i ≠ nb ∧ i ≠ b := by
        constructor <;> rintro rfl
        · obtain rfl := Option.some.inj (hb'.symm.trans hx)
          rw [hs'.2.2.2.2.2.1] at he
          cases he
        · obtain rfl := Option.some.inj (hb.symm.trans hx)
          rw [hs.2.2.2.2.2.1] at he
          cases he
      have hiM : i < M.blocks.size := by
        by_contra hc
        have hl : x.live = true := by
          cases hi with
          | root => exact absurd rfl hin.2
          | child h2 h3 => obtain rfl := Option.some.inj (h2.symm.trans hx); exact h3
        obtain ⟨h2, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
        have := hM.fresh i h2 (by omega) (by simp [hin.1, hin.2])
        rw [hl] at this
        cases this
      have hx' := (hsame i hiM hin.2).symm.trans hx
      have hi' : InTree M b i := hM.inTree hW.parents hi hbM hiM
      have hl : x.live = true := by
        cases hi with
        | root => exact absurd rfl hin.2
        | child h2 h3 => obtain rfl := Option.some.inj (h2.symm.trans hx); exact h3
      have hdt : R'.dt i := by
        rcases hW.new i x (hW.tree_new ho hp hi') hx' hl with ⟨h2, -⟩ | ⟨-, h2, -⟩ | h2
        · rw [h2.2.2] at he; cases he
        · exact h0 i (h2.resolve_left fun h => by rw [h] at he; cases he)
        · exact absurd h2 (hW.not_far hi')
      exact ⟨(hd.2.2 i x e hdt hx' he).1, hH.heir i hdt⟩
  have hmem : ∀ i ∈ P, i ∉ [b] := fun i hi h => hbP (List.mem_singleton.mp h ▸ hi)
  refine ⟨hKM, ⟨⟨b, nb, c.priv, P, rfl, rfl, ?_, hR, ?_⟩, ?_, fun i hi => ?_⟩, fun i x hi hx hl => ?_⟩
  · exact at_of_cells hb hs ((hF.mono (fun _ h => h) fun i hi => hsame i (hK.1 i hi)
      fun he => hbK' (he ▸ hi)).ring _) hclan
  · exact hB.moved hM hoff fun i hi => ⟨hmem i hi, fun _ h => h.elim⟩
  · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun h => ?_, hP⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => hne h.symm, hbP⟩
    · have := (hP' nb h).2.1
      omega
  · simp only [List.mem_cons] at hi
    rcases hi with rfl | rfl | hi
    · exact ⟨(Array.getElem?_eq_some_iff.mp hb).1, hbK'⟩
    · exact ⟨hnM, fun h => by have := hK.1 _ h; omega⟩
    · exact ⟨hM.lt (hP' i hi).2.1, (hP' i hi).2.2⟩
  · by_cases hib : i = b
    · exact .inr ⟨b, by simp, hib ▸ .root⟩
    by_cases hin : i = nb
    · exact .inr ⟨nb, by simp, hin ▸ .root⟩
    have hiM : i < M.blocks.size := by
      by_contra hc
      obtain ⟨h2, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
      have := hM.fresh i h2 (by omega) (by simp [hib, hin])
      rw [hl] at this
      cases this
    have hx' := (hsame i hiM hib).symm.trans hx
    rcases hW.new i x (by omega) hx' hl with h2 | ⟨-, -, h2⟩ | h2
    · exact .inl h2
    · exact .inr ⟨b, by simp, inTree_keep h2 hkeep⟩
    · obtain ⟨r, h3, h4⟩ := hf i (h1 i h2)
      exact .inr ⟨r, by simp [h3], inTree_keep h4 hkeep⟩

end

end Equiv.StreamGen
