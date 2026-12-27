import StreamEquiv.CallArgs
import StreamEquiv.CreateEnd
import StreamEquiv.Strings
import StreamEquiv.TreeSteps
import StreamEquiv.Infos
import Equiv.CStrMoved
import Equiv.IcyTags

/-!
# Arguments made of the program's own objects

`stream_memory_open` and `stream_concat_open` hand `stream_create_with_args`
a string literal for a URL, the `stream_info` of their backend and a local
struct of theirs for `special_arg`.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- The C side stops, and the port fails. -/
theorem _root_.Equiv.Sim.stops {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {x : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result γ} {e : Aeneas.Std.Error} (hs : ∀ f, Stops (x f) m) (hr : r = .fail e) : Sim P x m r :=
  .inr (.inr ⟨0, fun f _ => hs f, e, hr⟩)

/-- C's assert against the port's, in a function with locals. -/
theorem _root_.Equiv.Sim.assert_in {α β γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem}
    {c p : Prop} [Decidable c] [Decidable p] {x y : Nat → M β} {k : Nat → β → M α}
    {rk : Unit → Aeneas.Std.Result γ} (hc : c ↔ p) (hs : ∀ f, Stops (y f) m)
    (h : p → Sim P (fun f => x f >>= k f) m (rk ())) :
    Sim P (fun f => (if c then x f else y f) >>= k f) m (Aeneas.Std.bind (Aeneas.Std.massert p) rk) := by
  have h' := Sim.assert (y := fun f => y f >>= k f) hc (fun f => (hs f).bind _) h
  refine (congrArg (fun z => Sim P z m _) (funext fun f => ?_)).mp h'
  split <;> rfl

theorem stops_abort {m : Mem} : Stops Libc.abort m := ⟨_, rfl, trivial⟩

/-- An `int` length of the caller's, that is not negative: as the port's `usize` and as C's `size_t`. -/
theorem len_in {l : Aeneas.Std.I32} (h : 0 ≤ l.val) :
    (Aeneas.Std.IScalar.hcast .Usize l).val = l.val.toNat ∧ SInt.toU 64 (imI32 l) = UInt.ofNat 64 l.val.toNat := by
  refine ⟨?_, Loop.toU64_cI32 l h⟩
  rw [Loop.hcast_usize l h, Aeneas.Std.UScalar.ofNatCore_val_eq]

/-- The backends of the two functions open their streams with their own `open2`. -/
theorem memory_open2 {I : backend.StreamInfo} (h : backend.stream_info .Memory = .ok I) : I.open2 = .MemoryOpen2 := by
  obtain ⟨I', h1, h2⟩ : ∃ I, stream_memory.stream_info_memory = .ok I ∧ I.open2 = .MemoryOpen2 := by
    port_rows
    rfl
  change stream_memory.stream_info_memory = _ at h
  rw [h1] at h
  rw [Aeneas.Std.Result.ok.injEq] at h
  subst h
  exact h2

theorem concat_open2 {I : backend.StreamInfo} (h : backend.stream_info .Concat = .ok I) : I.open2 = .ConcatOpen2 := by
  obtain ⟨I', h1, h2⟩ : ∃ I, stream_concat.stream_info_concat = .ok I ∧ I.open2 = .ConcatOpen2 := by
    port_rows
    rfl
  change stream_concat.stream_info_concat = _ at h
  rw [h1] at h
  rw [Aeneas.Std.Result.ok.injEq] at h
  subst h
  exact h2

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {m M : Mem} {n : Nat}

/-- A string literal. -/
theorem KeptIn.text (h : KeptIn init K m) {p : Ptr} {s : List Aeneas.Std.U8}
    (ht : ∀ M, StaticsReady init M → Region M p (s ++ [⟨0⟩])) : StrAt K m p s := by
  obtain ⟨-, m0, h0, hx, hK⟩ := h
  have hr := ht m ⟨m0, h0, hx⟩
  obtain ⟨b, i, blk, rfl, hb, -⟩ := ht m0 ⟨m0, h0, Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi⟩
  exact ⟨b, i, rfl, hr, hK b (Array.getElem?_eq_some_iff.mp hb).1⟩

/-- A `struct bstr` in a local, by its two members. -/
theorem isBstr_fields {b : Nat} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} 
    (h0 : FieldIs M (.obj b 0) 0 Ptr p) (h8 : FieldIs M (.obj b 0) 8 U64 (UInt.ofNat 64 s.length)) (hr : Region M p s.val) :
    Agg.get Ptr ⟨bytesAt M b 0 16⟩ 0 = .ok p ∧ IsBstr M ⟨bytesAt M b 0 16⟩ s := by
  obtain ⟨blk, hb, -, k0, k1, -, k2⟩ := Tree.fieldIs_blk.mp h0
  obtain ⟨blk', hb', -, j0, j1, -, j2⟩ := Tree.fieldIs_blk.mp h8
  cases Option.some.inj (hb.symm.trans hb')
  rw [size_ptr] at k1 k2
  rw [size_uint] at j1 j2
  have hsz : (bytesAt M b 0 16).size = 16 := by
    simp only [bytesAt, blockOf_eq hb, Array.size_extract]
    omega
  have hg : ∀ k n : Nat, k + n ≤ 16 → (bytesAt M b 0 16).extract k (k + n) =
      blk.data.extract k (k + n) := fun k n hk => by
    simp only [bytesAt, blockOf_eq hb]
    rw [extract_extract16 _ _ _ _ hk]
    congr 1 <;> omega
  have hp : Agg.get Ptr ⟨bytesAt M b 0 16⟩ 0 = .ok p := by
    unfold Agg.get
    rw [size_ptr]
    exact (congrArg CVal.decode (hg 0 8 (by omega))).trans k2
  refine ⟨hp, hsz, p, hp, ?_, hr⟩
  · unfold Agg.get
    rw [size_uint]
    exact (congrArg CVal.decode (hg 8 8 (by omega))).trans j2

/-- `special_arg` is a local `struct bstr`. -/
theorem special_bstr {fr : List Slot} {jb jr : Nat} {dp : Ptr} {s : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hS : St (OnlyLocals m n) m.blocks.size fr M)
    (hj : fr[jb]? = some (structS 16 [valC 0 dp, valC 8 (UInt.ofNat 64 s.val.length)])) (hne : jb ≠ jr)
    (hr : Region m dp s.val) (hlen : s.val.length < allocBound) :
    SpecialAt wd K [] M (m.blocks.size + jr) (.obj (m.blocks.size + jb) 0) (.Bstr s) := by
  obtain ⟨db, dof, blk, rfl, hb, hrest⟩ := id hr
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  have hd : s.deref.val = s.val := Tree.deref_val s
  have hl : s.val.length = s.deref.length := by rw [← hd]
  rw [hl] at hj
  rw [← hd] at hrest
  obtain ⟨hp, hB⟩ := isBstr_fields (s := s.deref) (hS.local_field hj 0 rfl (by decide) (by decide))
    (hS.local_field hj 1 rfl (by decide) (by decide))
    ⟨db, dof, blk, rfl, by rw [hS.world.still.old db hlt]; exact hb, hrest⟩
  refine ⟨rfl, _, 0, ⟨bytesAt M (m.blocks.size + jb) 0 16⟩, rfl, by omega,
    hS.access hj (by decide) (by decide) (.inr ⟨rfl, rfl⟩), rfl, hB, fun j o' h => ?_, hlen⟩
  cases hp.symm.trans h
  omega

/-- A member stored with zeros that nothing reads. -/
theorem _root_.Equiv.St.put_zeros {W : Mem → Prop} {k j n : Nat} {fr : List Slot} {cs : List Cell} (hS : St W k fr M)
    (hj : fr[j]? = some (structS n cs)) (i : Nat) {o sz : Nat}
    (hi : ∃ P, cs[i]? = some ⟨o, sz, P⟩) (ha : apartBut (places cs) i o sz = true) (hn : o + sz ≤ n) :
    ∃ M', (Mem.zero (.obj (k + j) (o : Nat)) sz).run M = .ok ((), M') ∧ St W k (fr.set j (structS n (cs.set i (anyC o sz)))) M' := by
  obtain ⟨P, hi⟩ := hi
  exact hS.put_bytes hj hi (c' := anyC o sz) (bs := Array.replicate sz (.byte 0)) ⟨rfl, by simp [anyC]⟩ trivial
    (by simpa using ha) (by simpa using hn) (.inl (Nat.le_refl _))

/-- The array at `p` of the pointers of the streams `ss`, whose blocks are `G`: the caller's, for `stream_concat_open`. -/
def StreamList (wd : World) (K : Nat → Prop) (G : List Nat) (m : Mem) (p : Ptr) (ss : List stream_h.Stream) : Prop :=
  ∃ (ab : Nat) (ps : List Ptr) (Ns : List (List Nat)) (d : Nat), p = .obj ab 0 ∧ ab < m.blocks.size ∧ ss.length < 2 ^ 20 ∧
    ps.length = ss.length ∧ Ns.length = ss.length ∧ List.flatten Ns = G ∧ G.Nodup ∧
    ∀ (j : Nat) (hv : j < ss.length) (hp : j < ps.length) (hN : j < Ns.length),
      FieldIs m (.obj ab 0) (8 * j : Nat) Ptr ps[j] ∧ Tree wd K d m ps[j] ss[j] Ns[j]

theorem StreamList.lt {p : Ptr} {ss : List stream_h.Stream} {G : List Nat} (h : StreamList wd K G m p ss) : ∀ g ∈ G, g < m.blocks.size ∧ ¬ K g := by
  obtain ⟨ab, ps, Ns, d, -, -, -, h1, h2, rfl, -, h3⟩ := h
  intro g hg
  obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  exact (h3 k (by omega) (by omega) hk).2.apart g hi

/-- `special_arg` is a local `struct priv` of `stream_concat.c` with the caller's array of streams. -/
theorem special_concat {fr : List Slot} {jb jr : Nat} {p : Ptr} {ss : Aeneas.Std.alloc.vec.Vec stream_h.Stream} {G : List Nat} {c1 c2 : Cell}
    (hS : St (OnlyLocals m n) m.blocks.size fr M) (hK : ∀ i, K i → i < m.blocks.size)
    (hj : fr[jb]? = some (structS 32 [valC 0 p, valC 8 (SInt.ofInt 32 ss.val.length), c1, c2])) (hne : jb ≠ jr)
    (hs : StreamList wd K G m p ss.val) : SpecialAt wd K G M (m.blocks.size + jr) (.obj (m.blocks.size + jb) 0) (.Concat ss) := by
  have hG := hs.lt
  obtain ⟨ab, ps, Ns, d, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := hs
  obtain ⟨A', hm⟩ := hS.world.moved
  have hsz := hS.world.still.size
  refine ⟨fun h => by have := (hG _ h).1; omega, _, rfl, ab, ps, Ns, d, by omega, by omega, by omega,
    hS.local_field hj 0 rfl (by decide) (by decide), hS.local_field hj 1 rfl (by decide) (by decide), h2, h3, h4, h5, h6, fun j a b c => ?_⟩
  obtain ⟨g1, g2⟩ := h7 j a b c
  have g1' : FieldIs M (.obj ab 0) (8 * j : Nat) Ptr ps[j] := by
    obtain ⟨blk, hb, hr⟩ := Tree.fieldIs_blk.mp g1
    exact Tree.fieldIs_blk.mpr ⟨blk, (hS.world.still.old ab h1).trans hb, hr⟩
  exact ⟨g1', g2.moved hm (fun i hi => ⟨hK i hi, by simp, fun _ h => h⟩) fun i _ => ⟨by simp, fun _ h => h⟩⟩

end

end Equiv.StreamGen
