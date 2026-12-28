import StreamEquiv.CloseFuel
import StreamEquiv.TreeClose
import Equiv.Frees

/-!
# A stream made and freed by one function

`open_output_stream` and `stream_read_file2` make a stream (`Made`) and free
it. What is then left of it: nothing, and what the world left in memory stays.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

theorem Equiv.frees_all {H : Type} {inst : rmpv_stream.host.Host H}
    (h : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) : Equiv.frees inst = inst := by
  have h' : (Equiv.frees inst).talloc_free = inst.talloc_free := by
    funext h1 v1
    obtain ⟨h2, e⟩ := h h1 v1
    rw [Equiv.frees_eq e, e]
  change { inst with talloc_free := (Equiv.frees inst).talloc_free } = inst
  rw [h']

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

section
variable {wd : World} {K : Nat → Prop} {m : Mem} {b r : Nat}

theorem _root_.Equiv.StructAt.tal {n : Nat} (h : StructAt m b n) : Tal m b := by
  obtain ⟨blk, h1, h2, -, -, -, h3⟩ := h
  exact ⟨blk, h1, h2, h3⟩

theorem Ring.tal {s : List Aeneas.Std.U8} {n k : Nat} (h : Ring m r s n k) : Tal m r := by
  obtain ⟨⟨⟨_, _, blk, he, h1, h2, -⟩, -, -, -, h3, -⟩, -⟩ := h
  cases he
  rw [blockOf_eq h1] at h3
  exact ⟨blk, h1, h2, h3⟩

/-- A block of a stream: a live talloc allocation, or an `AVIOContext`. -/
def Owned (m : Mem) (i : Nat) : Prop := Tal m i ∨ CtxAt m i

theorem Leaf.tals {pp : Ptr} {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn} {pv : backend.Priv}
    {P : List Nat} (h : Leaf wd K m pp f s g pv P) : ∀ i ∈ P, Owned m i := by
  rcases h with ⟨-, -, -, rfl, -⟩ | ⟨_, _, _, _, -, rfl, -, -, -, -, h, -⟩ | ⟨_, _, _, -, rfl, -, -, -, -, h, -⟩ |
    ⟨_, _, -, rfl, -, -, -, -, h, -⟩ | ⟨_, _, -, rfl, -, -, -, -, h, -⟩ <;> intro i hi
  · cases hi
  · obtain rfl := List.mem_singleton.mp hi; exact .inl h.tal
  · obtain rfl := List.mem_singleton.mp hi; exact .inl h.tal
  · obtain rfl := List.mem_singleton.mp hi; exact .inr h
  · obtain rfl := List.mem_singleton.mp hi; exact .inl h.tal

theorem Owned.alone {i : Nat} (h : Owned m i) : Tal m i ∨ ∀ j, InTree m i j → j = i := h.imp_right fun h _ => h.alone

/-- What is in the tree of a context is the world's. -/
theorem CtxAt.world_own {r i : Nat} {blk : Block} (h : CtxAt m r) (ht : InTree m r i) (hb : m.blocks[i]? = some blk) :
    WorldBlock blk ∧ blk.parent = none := by
  obtain rfl := h.alone ht
  obtain ⟨⟨x, h1, -, h2⟩, -⟩ := h
  obtain rfl := Option.some.inj (h1.symm.trans hb)
  exact h2

/-- Every block of a stream is a live talloc allocation or a context. -/
theorem Node.tals : ∀ {d : Nat} {p : Ptr} {v : stream_h.Stream} {N : List Nat},
    Node (Backing wd K m d) wd K m p v N → ∀ i ∈ N, Owned m i := by
  intro d
  induction d with
  | zero =>
    rintro p v N ⟨b, r, pp, P, rfl, rfl, hA, hR, hB⟩ i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl hA.struct.tal
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl hR.tal
    · exact Leaf.tals hB i hi
  | succ d ih =>
    rintro p v N ⟨b, r, pp, P, rfl, rfl, hA, hR, hB⟩ i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl hA.struct.tal
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inl hR.tal
    rcases hB with hB | ⟨c, w, ip, iv, Ni, rfl, rfl, -, -, -, -, h5, -, -, -, h9⟩ |
      ⟨c, w, ip, a, iv, Ni, rfl, rfl, -, -, -, -, h5, -, -, -, -, -, h11⟩ |
      ⟨c, w, ab, ps, Ns, rfl, rfl, -, -, -, -, h5, -, -, -, -, -, -, -, h13, h14, h15⟩
    · exact Leaf.tals hB i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact .inl h5.tal
      · exact ih h9 i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact .inl h5.tal
      · exact ih h11 i hi
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact .inl h5.tal
      · obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp hi
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
        exact ih (h15 k (by omega) (by omega) hk).2 i hi

theorem inTree_trans {a c i : Nat} (h : InTree m a c) (h' : InTree m c i) : InTree m a i := by
  induction h' with
  | root => exact h
  | child hb hl hk hp _ ih => exact .child hb hl hk hp ih

/-- `free_stream` of a stream made since `m`: `rs` are the roots it frees, and
after it all that is new since `m` and live is the world's. -/
theorem Made.freed {init : M Unit} {m m' : Mem} {p : Ptr} {o : Option stream_h.Stream} (hp : ParentsIn m)
    (h : Made init wd K [] m m' p o) :
    ∃ rs, Chain_free_stream wd.names wd.cbs m' p o rs ∧ ∀ m'', Freed m' m'' rs → Made init wd K [] m m'' .null none := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  -- the trees freed are new
  have key : ∀ rs : List Nat, (∀ r ∈ rs, m.blocks.size ≤ r) →
      (∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
        (WorldBlock blk ∧ blk.parent = none) ∨ ∃ r ∈ rs, InTree m' r i) →
      ∀ m'', Freed m' m'' rs → Made init wd K [] m m'' .null none := by
    intro rs hrs hall m'' hF
    have hold : ∀ r ∈ rs, ∀ i, InTree m' r i → m.blocks.size ≤ i := by
      intro r hr i hi
      induction hi with
      | root => exact hrs r hr
      | @child i j blk hb hl _ hq _ ih =>
        by_contra hc
        have hlt : i < m.blocks.size := Nat.lt_of_not_le hc
        have he := (h1 i hlt).symm.trans hb
        rw [Array.getElem?_eq_getElem hlt] at he
        cases he
        exact absurd (hp i hlt hl j hq) (Nat.not_lt.mpr ih)
    refine ⟨fun i hi => ?_, Nat.le_trans h2 hF.1, ?_, rfl, ?_⟩
    · rw [hF.2.1 i (Nat.lt_of_lt_of_le hi h2) fun r hr ht => absurd (hold r hr i ht) (Nat.not_le.mpr hi)]
      exact h1 i hi
    · intro i hi hl q hq
      obtain ⟨hb, -⟩ := freed_live hF (Array.getElem?_eq_getElem hi) hl
      obtain ⟨hi', hb'⟩ := Array.getElem?_eq_some_iff.mp hb
      exact Nat.lt_of_lt_of_le (h3 i hi' (by rw [hb']; exact hl) q (by rw [hb']; exact hq)) hF.1
    · intro i blk hi hb hl
      obtain ⟨hb', hn⟩ := freed_live hF hb hl
      rcases hall i blk hi hb' hl with h | ⟨r, hr, ht⟩
      · exact .inl h
      · exact absurd ht (hn r hr)
  cases o with
  | none =>
    obtain ⟨rfl, h4⟩ := h4
    refine ⟨[], ⟨rfl, rfl⟩, key [] (by simp) fun i blk hi hb hl => ?_⟩
    exact h4 i blk hi hb hl
  | some v =>
    obtain ⟨d, K', N, -, -, -, hT, hN, hO⟩ := h4
    obtain ⟨rs, g1, g2, g3⟩ := hT.closable
    refine ⟨rs, g3, key rs (fun r hr => (hN r (g1 r hr).1).resolve_right (by simp)) fun i blk hi hb hl => ?_⟩
    refine (hO i blk hi hb hl).elim .inl ?_
    rintro ⟨r, hr, ht⟩
    rcases hT.node.tals r hr with h | h
    · obtain ⟨r', hr', ht'⟩ := g2 r hr h
      exact .inr ⟨r', hr', inTree_trans ht' ht⟩
    · exact .inl (h.world_own ht hb)

/-- The bit `is_directory` of a stream. -/
theorem Made.directory {init : M Unit} {m m' : Mem} {p : Ptr} {v : stream_h.Stream} (h : Made init wd K [] m m' p (some v)) :
    ∃ b, p = .obj b 0 ∧ (Ptr.add (.obj b 0) 1 144).run m' = .ok (.obj b 144, m') ∧ (Mem.loadBits (.obj b 144) 5 1).run m' = .ok (v.is_directory.toNat, m') := by
  obtain ⟨-, -, -, d, K', N, -, -, -, hT, -⟩ := h
  obtain ⟨b, r, pp, P, rfl, -, hA, -⟩ := hT.node
  obtain ⟨blk, h1, h2, h3, -⟩ := hA.struct
  exact ⟨b, rfl, run_add h1 h2 (by omega) (by omega), hA.load_is_directory⟩

end

section
variable [Stream.Ext.av_free] [Stream.Ext.«void(*)(void*)»] [Stream.Ext.close] [Stream.Ext.avio_close] [Stream.Ext.«void(*)(struct_stream*)»]

/-- `free_stream`, whose closes are `closeFns cyc`. -/
abbrev freeOver (cyc : Nat → Cyc) (n : Nat) (s : Ptr) : M Unit :=
  @Stream.Stream.Stream_c.free_stream ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨closeFns cyc .AesCtrClose n⟩ ⟨closeFns cyc .CbClose n⟩ ⟨closeFns cyc .ConcatClose n⟩ ⟨closeFns cyc .FileClose n⟩ ⟨closeFns cyc .LavfCloseF n⟩ ⟨closeFns cyc .SliceClose n⟩ _ n s

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem free_stream_le (n : Nat) {g1 g2 g3 g1' g2' g3' : Ptr → M Unit} (h1 : ∀ s, FuelLe (g1 s) (g1' s)) (h2 : ∀ s, FuelLe (g2 s) (g2' s))
    (h3 : ∀ s, FuelLe (g3 s) (g3' s)) (s : Ptr) :
    FuelLe (@Stream.Stream.Stream_c.free_stream ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨g3⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨g1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨g2⟩ _ n s)
      (@Stream.Stream.Stream_c.free_stream ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨g3'⟩ ⟨Stream.Stream.Stream_cb_c.s_close (n + 1)⟩ ⟨g1'⟩ ⟨Stream.Stream.Stream_file_c.s_close (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.close_f (n + 1)⟩ ⟨g2'⟩ _ (n + 1) s) := by
  tree_fuel

theorem freeOver_mono {cyc : Nat → Cyc} (h : ∀ n, CycLe (cyc n) (cyc (n + 1))) (s : Ptr) : FuelMono fun n => freeOver cyc n s :=
  fun n => free_stream_le n (h n).1 (h n).2.1 (h n).2.2 s

end

end Equiv.StreamGen
