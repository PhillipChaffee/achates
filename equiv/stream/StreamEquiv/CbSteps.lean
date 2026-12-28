import StreamEquiv.OpenSteps
import StreamEquiv.BstrTo0
import StreamEquiv.CbPort
import Equiv.OpenHost
import Equiv.SimTexts
import Equiv.SimControl

/-!
# The steps of an open that asks a client

`stream_cb.c`'s `open_cb` keeps a `struct mpv_stream_cb_info` in a local, has
the client fill it, and copies it to the start of its `priv`: a local that is
a struct (`CellsS` of its bytes), a callee that writes several locals, a
struct copied over the first bytes of an allocation, and what is left when
the backend's `priv` is the one block it made (`Newborn.opened_own`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-! ## A callee that writes several locals -/

theorem unchangedIn_other {m m' : Mem} {rs : List (Ptr × Nat)} (hU : UnchangedIn m m' rs) {i : Nat}
    (hi : i < m.blocks.size) (h : ∀ r ∈ rs, ∃ k o, r.1 = Ptr.obj k o ∧ k ≠ i) :
    m'.blocks[i]? = m.blocks[i]? := by
  obtain ⟨blk, hb, he, -, hd⟩ := hU.2.1 i hi
  have hdata : blk.data = m.blocks[i].data := Array.ext_getElem? fun a => hd a fun r hr => by
    obtain ⟨k, o, h1, h2⟩ := h r hr
    rw [h1]
    exact .inl (Ne.symm h2)
  rw [hb, Array.getElem?_eq_getElem hi, ← he, ← hdata]

theorem _root_.Equiv.HeapGrew.of_in {M M' : Mem} {b : Nat} {rs : List (Ptr × Nat)} {W : Nat → Prop}
    (hU : UnchangedIn M M' rs) (hW : ∀ r ∈ rs, ∃ k o, r.1 = Ptr.obj k o ∧ W k) : HeapGrew b W M M' := by
  refine ⟨hU.1, fun i hi hw => unchangedIn_other hU hi fun r hr => ?_, fun i blk hb => ?_,
    fun i blk hi hb hl => ?_⟩
  · obtain ⟨k, o, h1, h2⟩ := hW r hr
    exact ⟨k, o, h1, fun he => hw (he ▸ h2)⟩
  · obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk, hb, he, -⟩ := hU.2.1 i hi
    exact ⟨blk.data, by rw [hb, ← he]⟩
  · obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [hU.2.2 i h1 hi] at hl
    cases hl

/-- A slot after a callee that may have written it: the same block, with
bytes of which the callee says what they are. -/
theorem unchangedIn_slot {M M' : Mem} {rs : List (Ptr × Nat)} (hU : UnchangedIn M M' rs) {i n al : Nat}
    {Q : Array MByte → Prop} (h : ∃ blk, M.blocks[i]? = some blk ∧ slotS n al Q blk) :
    ∃ blk, M'.blocks[i]? = some blk ∧ rawS n al blk := by
  obtain ⟨blk0, hb0, h1, h2, h3, h4, -⟩ := h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb0
  obtain ⟨blk, hb, he, hsz, -⟩ := hU.2.1 i hi
  refine ⟨blk, hb, ?_, ?_, ?_, hsz.trans h4, trivial⟩
  · exact (congrArg Block.live he).trans h1
  · exact (congrArg Block.readonly he).trans h2
  · exact (congrArg Block.align he).trans h3

section
variable {m M M' : Mem} {n b : Nat} {R : Rim} {E : List (Nat × Slot)} {fr fr' : List Slot}
  {W : Mem → Prop} {k j z al : Nat}

theorem _root_.Equiv.St.heap_many (hS : St (Heap m n b R E) m.blocks.size fr M) {rs : List (Ptr × Nat)}
    (hU : UnchangedIn M M' rs) (js : List Nat) (hjs : ∀ j ∈ js, j < n)
    (hr : ∀ r ∈ rs, ∃ j ∈ js, ∃ o, r.1 = Ptr.obj (m.blocks.size + j) o) (hl : fr'.length = n)
    (hs : ∀ j s', fr'[j]? = some s' → (j ∉ js ∧ fr[j]? = some s') ∨
      ∃ blk, M'.blocks[m.blocks.size + j]? = some blk ∧ s' blk) :
    St (Heap m n b R E) m.blocks.size fr' M' := by
  have hg : HeapGrew b (fun i => ∃ j ∈ js, i = m.blocks.size + j) M M' := HeapGrew.of_in hU fun r h => by
    obtain ⟨j, hj, o, he⟩ := hr r h
    exact ⟨_, o, he, j, hj, rfl⟩
  refine ⟨hS.world.grew hg ?_, fun j t hj => ?_, fun _ _ _ hk hd h => h.modify_local (hl ▸ hk) hd⟩
  · rintro i ⟨j, hj, rfl⟩
    have := hjs j hj
    omega
  · rcases hs j t hj with ⟨h1, h2⟩ | h
    · obtain ⟨blk, hb, ht⟩ := hS.slots j t h2
      refine ⟨blk, (hg.same _ (Array.getElem?_eq_some_iff.mp hb).1 ?_).trans hb, ht⟩
      rintro ⟨j', hj', he⟩
      exact h1 (by obtain rfl : j = j' := by omega
                   exact hj')
    · exact h

/-- A local as a place a callee may write. -/
theorem _root_.Equiv.St.local_ptr {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z 8 Q)) : Host.Writable M (.obj (k + j) 0) z 8 :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by simp) (.inr ⟨rfl, rfl⟩)⟩

/-! ## A local that is a struct -/

theorem _root_.Equiv.St.add_slot {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z al Q)) {o : Int} (h0 : 0 ≤ o) (h1 : o ≤ z) :
    (Ptr.add (.obj (k + j) 0) 1 o).run M = .ok (.obj (k + j) o, M) := by
  obtain ⟨blk, hb, hl, -, -, hsz, -⟩ := hS.slots _ _ hj
  have := run_add (off := 0) (es := 1) (i := o) hb hl (by omega) (by rw [hsz]; omega)
  simpa using this

/-- A member of a local struct read. -/
theorem _root_.Equiv.St.cell_load {α : Type} [CVal α] {cs : List Cell} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z al (CellsS cs))) {j' o : Nat} {x : α} (hc : cs[j']? = some (valC o x))
    (h1 : o + CVal.size α ≤ z)
    (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ al % CVal.align α = 0) :
    (Mem.load α (.obj (k + j) o)).run M = .ok (x, M) :=
  hS.load hj (by omega) (by exact_mod_cast h1) (by simpa using ha) fun _ _ hd => hd.get hc

/-- A local read whole. -/
theorem _root_.Equiv.St.loadAgg_all {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z al Q)) (hz : al ≤ 1 ∨ al % al = 0) :
    ∃ v : Agg, (Mem.loadAgg (.obj (k + j) 0) z al).run M = .ok (v, M) ∧ v.bytes.size = z ∧ Q v.bytes := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, hd⟩ := hS.slots _ _ hj
  refine ⟨⟨blk.data⟩, ?_, hsz, hd⟩
  rw [run_loadAgg_if, if_pos (hS.access hj (le_refl _) (by simp) (hz.imp_right fun h => ⟨Nat.zero_mod _, h⟩))]
  simp only [bytesAt, blockOf_eq hb]
  rw [Int.toNat_zero, Array.extract_eq_self_of_le (by omega)]

/-- The first `k` bytes are 0. -/
def Zeros (k : Nat) (d : Array MByte) : Prop := ∀ i, i < k → d[i]? = some (.byte 0)

theorem Zeros.write {d : Array MByte} (h : Zeros k d) (hk : k + 8 ≤ d.size) :
    Zeros (k + 8) (write d k (Array.replicate 8 (.byte 0))) := by
  intro i hi
  rw [getElem?_write]
  by_cases h1 : k ≤ i
  · rw [ite_eq_left ⟨h1, by simpa using hi, by omega⟩]
    have : i - k < 8 := by omega
    simp [this]
  · rw [ite_eq_right (by omega)]
    exact h i (by omega)

theorem encode_null : CVal.encode Ptr.null = Array.replicate 8 (.byte 0) := by decide

theorem _root_.Equiv.St.store_null {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS z 8 Q)) (hz : 8 ≤ z) :
    ∃ M', (Mem.store (.obj (k + j) 0) Ptr.null).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS z 8 (Zeros 8))) M' := by
  have he : Mem.store (.obj (k + j) 0) Ptr.null =
      Mem.storeBytes (.obj (k + j) 0) (Array.replicate 8 (.byte 0)) 8 := by
    rw [← encode_null]
    rfl
  rw [he]
  refine hS.store hj (le_refl _) (by simp; omega) (.inr ⟨rfl, rfl⟩) fun d hd _ => ?_
  have : Zeros 0 d := fun i hi => absurd hi (Nat.not_lt_zero i)
  exact this.write (by omega)

theorem _root_.Equiv.St.zero_more (hS : St W k fr M) (o : Nat)
    (hj : fr[j]? = some (slotS z 8 (Zeros o))) (hz : o + 8 ≤ z) :
    ∃ M', (Mem.zero (.obj (k + j) o) 8).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS z 8 (Zeros (o + 8)))) M' :=
  hS.store hj (by omega) (by simp; omega) (.inl (le_refl _)) fun d hd h => h.write (by omega)

/-- The `struct mpv_stream_cb_info` with the callbacks `cb`, by its bytes. -/
def infoCells (cb : Host.Callbacks) : List Cell :=
  [valC 0 cb.cookie, valC 8 cb.read, valC 16 cb.seek, valC 24 cb.size, valC 32 cb.close, valC 40 cb.cancel]

/-- An `info` of zeros. -/
theorem _root_.Equiv.St.info_zero (hS : St W k fr M) (hj : fr[j]? = some (slotS 48 8 (Zeros 48))) :
    Host.CbInfoZero M (.obj (k + j) 0) := by
  refine ⟨⟨_, _, rfl, hS.access hj (le_refl _) (by decide) (.inr ⟨rfl, rfl⟩)⟩, ?_⟩
  have key : ∀ o : Nat, o + 8 ≤ 48 → o % 8 = 0 → FieldIs M (.obj (k + j) 0) o Ptr .null := by
    intro o ho h8
    refine ⟨_, hS.add_slot hj (by omega) (by omega), hS.load hj (by omega)
      (by show (o : Int) + (8 : Nat) ≤ _; omega) (.inr ⟨by show (o : Int).toNat % 8 = 0; rw [Int.toNat_natCast]; exact h8, rfl⟩) fun d hd h => ?_⟩
    have : d.extract (o : Int).toNat ((o : Int).toNat + CVal.size Ptr) = CVal.encode Ptr.null := by
      rw [encode_null]
      refine Array.ext_getElem? fun i => ?_
      rw [Array.getElem?_extract, Int.toNat_natCast]
      show (if i < min (o + 8) d.size - o then _ else _) = _
      by_cases hi : i < 8
      · rw [ite_eq_left (by omega), h _ (by omega)]
        simp [hi]
      · rw [ite_eq_right (by omega)]
        simp [hi]
    rw [this]
    rfl
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 0 (by decide) rfl
  · exact key 8 (by decide) rfl
  · exact key 16 (by decide) rfl
  · exact key 24 (by decide) rfl
  · exact key 32 (by decide) rfl
  · exact key 40 (by decide) rfl

/-- The local the client filled. -/
theorem info_slot {cbs : Aeneas.Std.U64 → Host.Callbacks} {i : Nat} {info : client.StreamCbInfo}
    (h : ∃ blk, M.blocks[i]? = some blk ∧ rawS 48 8 blk) (hc : Host.CbInfoAt cbs M (.obj i 0) info) :
    ∃ blk, M.blocks[i]? = some blk ∧ slotS 48 8 (CellsS (infoCells (cbs info.id))) blk := by
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h
  obtain ⟨c0, c1, c2, c3, c4, c5, -⟩ := hc
  refine ⟨blk, hb, h1, h2, h3, h4, ?_⟩
  simp only [CellsS, infoCells, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨valC_of_field (o := 0) hb c0, valC_of_field (o := 8) hb c1, valC_of_field (o := 16) hb c2,
    valC_of_field (o := 24) hb c3, valC_of_field (o := 32) hb c4, valC_of_field (o := 40) hb c5⟩

/-- A local pointer a callee wrote. -/
theorem ptr_slot {i : Nat} {p : Ptr} (h : ∃ blk, M.blocks[i]? = some blk ∧ rawS 8 8 blk)
    (hc : FieldIs M (.obj i 0) 0 Ptr p) :
    ∃ blk, M.blocks[i]? = some blk ∧ slotS 8 8 (CellsS [valC 0 p]) blk := by
  obtain ⟨blk, hb, h1, h2, h3, h4, -⟩ := h
  refine ⟨blk, hb, h1, h2, h3, h4, fun c hc' => ?_⟩
  obtain rfl := List.mem_singleton.mp hc'
  exact valC_of_field (o := 0) hb hc

/-! ## A struct copied over the start of an allocation -/

/-- Bytes of which nothing is known. -/
def anyC (off size : Nat) : Cell := ⟨off, size, fun _ => True⟩

theorem _root_.Equiv.St.obj_fill (hS : St (Heap m n b R E) m.blocks.size fr M) (hn : fr.length = n)
    {i t : Nat} {par : Option Nat} {cs cs' : List Cell} (hj : E[j]? = some (i, objS par t cs)) {v : Agg}
    (hv : v.bytes.size = z) (hz : z ≤ t) (hc : CellsS cs' v.bytes) (hi : ∀ c ∈ cs', c.off + c.size ≤ z) :
    ∃ M', (Mem.storeAgg (.obj i 0) v 8).run M = .ok ((), M') ∧
      St (Heap m n b R (E.set j (i, objS par t (cs' ++ [anyC z (t - z)])))) m.blocks.size fr M' := by
  obtain ⟨blk, hb, hl, hro, hal, hsz, -⟩ := hS.world.ent hj
  refine ⟨_, run_storeBytes (al := 8) hb hl (by decide) (by rw [hv, hsz]; omega) hro
    (.inr ⟨rfl, by rw [hal]⟩), hS.heap_put hn hj fun blk h => ?_⟩
  obtain ⟨h1', h2', h3', h4', h5', h6', h7', -⟩ := h
  refine ⟨h1', h2', h3', (size_write _ _ _).trans h4', h5', h6', h7', fun e he => ?_⟩
  rcases List.mem_append.mp he with he | he
  · have := hi e he
    have hex : (write blk.data (0 : Int).toNat v.bytes).extract e.off (e.off + e.size) =
        v.bytes.extract e.off (e.off + e.size) := by
      refine Array.ext_getElem? fun a => ?_
      rw [Array.getElem?_extract, Array.getElem?_extract, size_write, getElem?_write]
      by_cases ha : a < e.size
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        have : e.off + a < v.bytes.size := by omega
        simp [this]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    show e.is _
    rw [hex]
    exact hc e he
  · obtain rfl := List.mem_singleton.mp he
    trivial

end

/-! ## The protocol of the stream's URL -/

theorem ptrBlock_same {ps : List Ptr} {u a : Agg} (h : PtrBlock ps u) (h' : Equiv.SameBlock [u] a) :
    PtrBlock ps a := by
  obtain ⟨i, o, o', h1, h2⟩ := h
  obtain ⟨x, hx, j, o1, o2, h3, h4⟩ := h'
  obtain rfl := List.mem_singleton.mp hx
  rw [h2] at h3
  cases h3
  exact ⟨_, _, _, h1, h4⟩

/-- A view into a text of the caller's, or `(bstr){0}`, after a write into the
local `j` alone. -/
theorem split_same {m M M' : Mem} {p : Ptr} {s x : Aeneas.Std.Slice Aeneas.Std.U8} {u a : Agg} {j : Nat}
    (h_url : IsCStr m p s) (hp : PtrBlock [p] u) (hb : SameBlockOrNull [u] a) (h : IsBstrOrNull M a x)
    (hsame : ∀ i, i ≠ m.blocks.size + j → M'.blocks[i]? = M.blocks[i]?) : IsBstrOrNull M' a x := by
  refine h.imp (fun h => ?_) id
  have hb := hb.resolve_left fun hn => h.not_null hn
  exact view_same h fun i o hg => hsame i fun he =>
    other_ptr h_url (ptrBlock_same hp hb) j _ _ _ _ rfl hg he.symm

/-! ## What such an open leaves -/

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {n b : Nat} {c c' : CStream}
  {ip gp : Ptr} {v v' : stream_h.Stream} {fr : List Slot} {R : Rim} {E : List (Nat × Slot)}

/-- The stream opened by a backend that keeps its `priv` in one block of its
own and wraps no other stream. -/
theorem Newborn.opened_own (h : Newborn init wd K m b c ip gp v) {p : Nat} {s : Slot}
    (hW : Heap m 0 b R ((b, streamS c' (headCells ip gp)) :: (p, s) :: E) M')
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i) (h1 : c'.buffer = .null)
    (h2 : (numsOf v', v'.requested_buffer_size, v'.allow_partial_read) = (numsOf v, v.requested_buffer_size, v.allow_partial_read)) (h3 : v'.buffer = v.buffer) (h4 : StreamFits wd.names K m b c' v')
    (h5 : Leaf wd K M' c'.priv v'.fill_buffer v'.seek v'.get_size v'.priv_ [p])
    (h6 : c'.priv = .obj p 0) (h7 : Kid M' b p) (h8 : CloseFits v'.close v'.priv_)
    (h9 : WriteFits v'.write_buffer v'.priv_) :
    OpenLeft init wd K G m b c ip gp v 1 M' v' := by
  have hall := hW.ents
  simp only [List.forall_mem_cons] at hall
  obtain ⟨-, ⟨⟨hp, -⟩, blk, hb, -⟩, -⟩ := hall
  have hnd := hW.apart
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [hR] at hp
  replace hp := hp.resolve_left fun h => hnd.1.1 (List.mem_singleton.mp h).symm
  have hl := (Array.getElem?_eq_some_iff.mp hb).1
  have hsame : ∀ i, K i → M'.blocks[i]? = m.blocks[i]? := fun i hi => h.same hW hR hi
  refine ⟨R, c', hR, ?_, ⟨fun i _ hi => absurd hi (hd i), hd b, fun i _ _ hi => absurd hi (hd i)⟩,
    fun _ => hf, fun _ => ⟨h1, h2, h3, K, 0, [p], ?_, fun i hi => hi, fun i hi => .inl hi,
    h4.mono (fun i hi => hi) hsame, h5, by simp, fun i hi => ?_,
    ⟨h8, h9, fun i o he => by rw [h6] at he; cases he; exact .inl h7, fun i hi => absurd hi (hd i)⟩,
    fun i hi => absurd hi (hf i)⟩⟩
  · exact { hW with
      ents := fun e he => hW.ents e (List.mem_singleton.mp he ▸ List.mem_cons_self)
      apart := by simp }
  · obtain ⟨-, m0, h0, h6, h7⟩ := h.kept
    refine ⟨fun i hi => ?_, m0, h0, ?_, h7⟩
    · have := h.kept.1 i hi
      have := hW.size
      omega
    · obtain ⟨m1, h0', h8⟩ := h.statics hW hR
      obtain rfl : m1 = m0 := by
        rw [h0] at h0'
        cases h0'
        rfl
      exact h8
  · obtain rfl := List.mem_singleton.mp hi
    refine ⟨.inl (by omega), hl, fun hk => ?_⟩
    have := h.kept.1 _ hk
    omega

/-- The C struct once `open_cb` has tried the client's seek. -/
def cbP (c : CStream) (p : Ptr) (s : Bool) : CStream :=
  { c with
    priv := p, seek := if s then fn_backend_SeekFn .CbSeek else c.seek
    bits0 := if s then UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1) else c.bits0 }

/-- The C struct as `open_cb` leaves it, with its `priv` at `p`; `s` where the
client can seek. -/
def cbC (c : CStream) (p : Ptr) (s : Bool) : CStream :=
  { c with
    priv := p, fill := fn_backend_FillBufferFn .CbFillBuffer, size := fn_backend_GetSizeFn .CbGetSize
    close := fn_backend_CloseFn .CbClose
    seek := if s then fn_backend_SeekFn .CbSeek else c.seek
    bits0 := UInt8.ofNat (setBitsNat
      (if s then UInt8.ofNat (setBitsNat c.bits0.toNat 1 1 1) else c.bits0).toNat 2 1 1) }

theorem fits_cb {p : Ptr} {s : Bool} {info : client.StreamCbInfo} {k : cancel.Cancel}
    (h : StreamFits wd.names K m b c v) : StreamFits wd.names K m b (cbC c p s) (cbV v s info k) := by
  have h1 : FlagsAre (cbC c p s).bits0 (flags0 (cbV v s info k)) := by
    cases s
    · exact flagsAre_set (f := true) h.bits0 (by decide) (by simp [flags0]) rfl
    · exact flagsAre_set (f := true) (flagsAre_set (f := true) h.bits0 (by decide) (by simp [flags0]) rfl)
        (by decide) (by simp [flags0]) rfl
  have h2 : (cbC c p s).seek = fn_backend_SeekFn (cbV v s info k).seek := by
    cases s
    · exact h.seek
    · rfl
  exact { h with fill := rfl, seek := h2, size := rfl, close := rfl, bits0 := h1 }

/-- The callbacks of a registration, in the `priv` they were copied to. -/
theorem cbInfoAt_of_obj {cbs : Aeneas.Std.U64 → Host.Callbacks} {ip : Ptr} {info : client.StreamCbInfo}
    {i : Nat} {par : Option Nat} {x : Cell} (hi : Host.CbInfoAt cbs m ip info)
    (h : ∃ blk, M.blocks[i]? = some blk ∧ objS par 56 (infoCells (cbs info.id) ++ [x]) blk) :
    Host.CbInfoAt cbs M (.obj i 0) info := by
  obtain ⟨-, -, -, -, -, -, h7⟩ := hi
  obtain ⟨blk, hb, hs⟩ := h
  exact ⟨hs.field hb (j := 0) rfl (by decide) (by decide), hs.field hb (j := 1) rfl (by decide) (by decide),
    hs.field hb (j := 2) rfl (by decide) (by decide), hs.field hb (j := 3) rfl (by decide) (by decide),
    hs.field hb (j := 4) rfl (by decide) (by decide), hs.field hb (j := 5) rfl (by decide) (by decide), h7⟩

/-- `open_cb`'s stream, opened. -/
theorem Newborn.opened_cb (h : Newborn init wd K m b c ip gp v) {q : Nat} {s : Bool} {p : Ptr} {M1 : Mem}
    {info : client.StreamCbInfo} {k : cancel.Cancel} {x : Cell}
    (hi : Host.CbInfoAt wd.cbs M1 p info)
    (hW : Heap m 0 b R ((b, streamS (cbC c (.obj q 0) s) (headCells ip gp)) ::
      (q, objS (some b) 56 (infoCells (wd.cbs info.id) ++ [x])) :: E) M')
    (hR : R.own = [b]) (hf : ∀ i, ¬ R.far i) (hd : ∀ i, ¬ R.dt i) :
    OpenLeft init wd K G m b c ip gp v 1 M' (cbV v s info k) := by
  have he := hW.ents (q, objS (some b) 56 (infoCells (wd.cbs info.id) ++ [x])) (by simp)
  refine h.opened_own hW hR hf hd h.no_ring rfl rfl (fits_cb h.fits) (.inr (.inr (.inr (.inr
    ⟨q, { info, cancel := k }, rfl, rfl, rfl, .inr rfl, ?_, .inr rfl, StructAt.of_objS he.2,
      cbInfoAt_of_obj hi he.2⟩))))
    rfl (kid_of_objS he.2) trivial (show WriteFits v.write_buffer _ by rw [h.plain.2.1]; trivial)
  cases s
  · exact .inl h.plain.2.2.1
  · exact .inr rfl

/-- A text of the caller's is in no local. -/
theorem text_off {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} {k j : Nat} (h : IsCStr m p s) (hk : m.blocks.size ≤ k) :
    ∀ b o b' o', (Ptr.obj (k + j) 0) = .obj b o → p = .obj b' o' → b ≠ b' := by
  rintro b o b' o' h1 rfl
  cases h1
  obtain ⟨b1, o1, blk, h2, h3, -⟩ := h
  cases h2
  have := (Array.getElem?_eq_some_iff.mp h3).1
  omega

/-- `MPV_ERROR_LOADING_FAILED`, as C has it. -/
theorem load_failed (r : I32) :
    (r != SInt.ofInt 32 (-13)) = true ↔ i32 r ≠ client.MPV_ERROR_LOADING_FAILED := by
  have h : client.MPV_ERROR_LOADING_FAILED = i32 (SInt.ofInt 32 (-13)) := by
    first | rfl | decide | (unfold client.MPV_ERROR_LOADING_FAILED; rfl)
  rw [h, bne_iff_ne, ne_eq, ne_eq, i32_eq_iff]

/-- `STREAM_UNSUPPORTED`, as C returns it. -/
theorem open_unsupported : stream_h.STREAM_UNSUPPORTED = i32 (SInt.ofInt 32 (-1)) := by
  first | rfl | decide | (unfold stream_h.STREAM_UNSUPPORTED; rfl)

theorem open_ok : stream_h.STREAM_OK = i32 (1 : I32) := by
  first | rfl | decide | (unfold stream_h.STREAM_OK; rfl)

end

end Equiv.StreamGen
