import Equiv.SimHeld
/-!
# `struct mp_icy`

`network.c` parses the metadata an ICY stream mixes into its bytes. Its
`struct mp_icy` is a talloc allocation with two talloc buffers of its own,
`headers` and `packet`, and an array the metadata is collected in. `Icy` is
the port's struct by the values the C side keeps, `IcyAt` where it keeps
them.

`IcyAt.step` is a step that wrote one region of the struct, or grew one of
the buffers: each member is as it was, or is what the step says.
-/
namespace Equiv
open Achates

/-- The members of a `struct mp_icy`, as the port holds them. `state` is
the C enumeration's number. -/
structure Icy where
  metaint : Aeneas.Std.U64
  dataRead : Aeneas.Std.U64
  state : Nat
  pending : Aeneas.Std.Usize
  pos : Aeneas.Std.Usize
  buf : List Aeneas.Std.U8
  headers : List Aeneas.Std.U8
  packet : List Aeneas.Std.U8
  dirty : Bool

/-- The block `b` of `m` is a `struct mp_icy` that talloc allocated, of
4168 bytes and aligned to 8, that holds `v`: each member at the place clang
gives it. `qh` and `qp` are its buffers, `headers.start` and
`packet.start`, two different talloc allocations or NULL; the first holds
at most 1 MiB or twice the headers' bytes and one more, the second at most
1 MiB (`TaFits`). -/
structure IcyAt (m : Mem) (b : Nat) (qh qp : Ptr) (v : Icy) : Prop where
  blk : ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.readonly = false ∧ blk.align % 8 = 0 ∧ blk.data.size = 4168
  metaint : FieldIs m (.obj b 0) 0 U64 ⟨v.metaint.bv⟩
  dataRead : FieldIs m (.obj b 0) 8 U64 ⟨v.dataRead.bv⟩
  state : FieldIs m (.obj b 0) 16 U32 (UInt.ofNat 32 v.state)
  pending : FieldIs m (.obj b 0) 24 U64 (UInt.ofNat 64 v.pending.val)
  pos : FieldIs m (.obj b 0) 32 U64 (UInt.ofNat 64 v.pos.val)
  buf : Region m (.obj b 40) v.buf ∧ v.buf.length = 4081
  headers : TaBstr m (.obj b 4128) qh v.headers ∧ TaFits m qh v.headers.length
  packet : TaBstr m (.obj b 4144) qp v.packet ∧ TaFits m qp 0
  dirty : FieldIs m (.obj b 0) 4160 Bool v.dirty
  two : OtherBlock qh qp

/-- A member after a store of `k` bytes at byte `o` of the block. -/
theorem apart_member {b : Nat} {o o' : Int} {k n : Nat} (h : o + k ≤ o' ∨ o' + n ≤ o) :
    ∀ r ∈ [((Ptr.obj b o, k) : Ptr × Nat)], ApartAt (.obj b o') n r.1 r.2 := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  simp only [ApartAt]
  omega

theorem other_member {b : Nat} {o : Int} {k : Nat} {q : Ptr} {o' : Int}
    (h : OtherBlock (.obj b o') q) :
    ∀ r ∈ [((Ptr.obj b o, k) : Ptr × Nat)], OtherBlock q r.1 := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  intro b1 o1 b2 o2 h1 h2
  cases h2
  exact (h _ _ _ _ rfl h1).symm

/-- A `struct bstr` of a block and its buffer, past a step that wrote
neither. -/
theorem taBstr_past {M M' : Mem} {rs : List (Ptr × Nat)} {b : Nat} {o : Int} {q : Ptr}
    {s : List Aeneas.Std.U8} (hb : PastIn rs b M M') (hq : ∀ i, parentOf q = some i → PastIn rs i M M')
    (ha : ∀ r ∈ rs, ApartAt (.obj b o) 16 r.1 r.2) (haq : ∀ r ∈ rs, OtherBlock q r.1)
    (h : TaBstr M (.obj b o) q s) : TaBstr M' (.obj b o) q s := by
  obtain ⟨⟨b', o', he, hs⟩, h0, h8, hbuf, hob⟩ := h
  cases he
  refine ⟨⟨b, o, rfl, hb.accessOk hs⟩, hb.fieldIs (fun r hr => ?_) h0,
    hb.fieldIs (fun r hr => ?_) h8, PastIn.taBuf hq haq hbuf, hob⟩
  · exact apartAt_sub (o := 0) (ha r hr) (by omega) (by rw [size_ptr]; decide)
  · exact apartAt_sub (o := 8) (ha r hr) (by omega) (by rw [size_uint]; decide)

theorem IcyAt.step {M M' : Mem} {b : Nat} {qh qp qh' qp' : Ptr} {v v' : Icy} {o : Int} {k : Nat}
    (h : IcyAt M b qh qp v) (hb : PastIn [(.obj b o, k)] b M M')
    (h1 : FieldIs M' (.obj b 0) 0 U64 ⟨v'.metaint.bv⟩ ∨ (8 ≤ o ∧ v'.metaint = v.metaint))
    (h2 : FieldIs M' (.obj b 0) 8 U64 ⟨v'.dataRead.bv⟩ ∨
      ((o + k ≤ 8 ∨ 16 ≤ o) ∧ v'.dataRead = v.dataRead))
    (h3 : FieldIs M' (.obj b 0) 16 U32 (UInt.ofNat 32 v'.state) ∨
      ((o + k ≤ 16 ∨ 20 ≤ o) ∧ v'.state = v.state))
    (h4 : FieldIs M' (.obj b 0) 24 U64 (UInt.ofNat 64 v'.pending.val) ∨
      ((o + k ≤ 24 ∨ 32 ≤ o) ∧ v'.pending = v.pending))
    (h5 : FieldIs M' (.obj b 0) 32 U64 (UInt.ofNat 64 v'.pos.val) ∨
      ((o + k ≤ 32 ∨ 40 ≤ o) ∧ v'.pos = v.pos))
    (h6 : (Region M' (.obj b 40) v'.buf ∧ v'.buf.length = 4081) ∨
      ((o + k ≤ 40 ∨ 4121 ≤ o) ∧ v'.buf = v.buf))
    (h7 : (TaBstr M' (.obj b 4128) qh' v'.headers ∧ TaFits M' qh' v'.headers.length) ∨
      ((o + k ≤ 4128 ∨ 4144 ≤ o) ∧ qh' = qh ∧ v'.headers = v.headers ∧
        ∀ i, parentOf qh = some i → PastIn [(.obj b o, k)] i M M'))
    (h8 : (TaBstr M' (.obj b 4144) qp' v'.packet ∧ TaFits M' qp' 0) ∨
      ((o + k ≤ 4144 ∨ 4160 ≤ o) ∧ qp' = qp ∧ v'.packet = v.packet ∧
        ∀ i, parentOf qp = some i → PastIn [(.obj b o, k)] i M M'))
    (h9 : FieldIs M' (.obj b 0) 4160 Bool v'.dirty ∨
      ((o + k ≤ 4160 ∨ 4161 ≤ o) ∧ v'.dirty = v.dirty))
    (two : OtherBlock qh' qp') : IcyAt M' b qh' qp' v' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, two⟩
  · obtain ⟨blk, hblk, l, kd, ro, al, sz⟩ := h.blk
    obtain ⟨blk', hblk', hin⟩ := hb blk hblk
    exact ⟨blk', hblk', hin.live.trans l, hin.kind.trans kd, hin.readonly.trans ro,
      by rw [hin.align]; exact al, hin.size.trans sz⟩
  · rcases h1 with h1 | ⟨ha, he⟩
    · exact h1
    · rw [he]
      exact hb.fieldIs (apart_member (.inr (by rw [size_uint]; omega))) h.metaint
  · rcases h2 with h2 | ⟨ha, he⟩
    · exact h2
    · rw [he]
      exact hb.fieldIs (apart_member (by rw [size_uint]; omega)) h.dataRead
  · rcases h3 with h3 | ⟨ha, he⟩
    · exact h3
    · rw [he]
      exact hb.fieldIs (apart_member (by rw [size_uint]; omega)) h.state
  · rcases h4 with h4 | ⟨ha, he⟩
    · exact h4
    · rw [he]
      exact hb.fieldIs (apart_member (by rw [size_uint]; omega)) h.pending
  · rcases h5 with h5 | ⟨ha, he⟩
    · exact h5
    · rw [he]
      exact hb.fieldIs (apart_member (by rw [size_uint]; omega)) h.pos
  · rcases h6 with h6 | ⟨ha, he⟩
    · exact h6
    · rw [he]
      exact ⟨hb.region (apart_member (by rw [h.buf.2]; omega)) h.buf.1, h.buf.2⟩
  · rcases h7 with h7 | ⟨ha, rfl, he, hq⟩
    · exact h7
    · rw [he]
      exact ⟨taBstr_past hb hq (apart_member (by omega)) (other_member h.headers.1.2.2.2.2)
        h.headers.1, PastIn.taFits hq (fun i hi => by
          cases qh' with
          | obj qb qo => cases hi; exact (inMem_of_taBstr h.headers.1).2 _ _ rfl
          | _ => cases hi) h.headers.2⟩
  · rcases h8 with h8 | ⟨ha, rfl, he, hq⟩
    · exact h8
    · rw [he]
      exact ⟨taBstr_past hb hq (apart_member (by omega)) (other_member h.packet.1.2.2.2.2)
        h.packet.1, PastIn.taFits hq (fun i hi => by
          cases qp' with
          | obj qb qo => cases hi; exact (inMem_of_taBstr h.packet.1).2 _ _ rfl
          | _ => cases hi) h.packet.2⟩
  · rcases h9 with h9 | ⟨ha, he⟩
    · exact h9
    · rw [he]
      exact hb.fieldIs (apart_member (by
        rw [show CVal.size Bool = 1 from rfl]; omega)) h.dirty

/-- A step that wrote neither the struct nor its buffers. -/
theorem IcyAt.past {M M' : Mem} {b : Nat} {qh qp : Ptr} {v : Icy} {rs : List (Ptr × Nat)}
    (h : IcyAt M b qh qp v) (hu : ∀ i, (i = b ∨ parentOf qh = some i ∨ parentOf qp = some i) →
      PastIn rs i M M') (ha : ∀ r ∈ rs, OtherBlock (.obj b 0) r.1 ∧ OtherBlock qh r.1 ∧ OtherBlock qp r.1) :
    IcyAt M' b qh qp v := by
  have hb := hu b (.inl rfl)
  have ho : ∀ (o : Int) (n : Nat), ∀ r ∈ rs, ApartAt (.obj b o) n r.1 r.2 := by
    intro o n r hr
    have := (ha r hr).1
    revert this
    cases r.1 with
    | obj b' o' =>
      intro h
      exact .inl (h _ _ _ _ rfl rfl)
    | _ => simp [ApartAt]
  refine ⟨?_, hb.fieldIs (ho _ _) h.metaint, hb.fieldIs (ho _ _) h.dataRead,
    hb.fieldIs (ho _ _) h.state, hb.fieldIs (ho _ _) h.pending, hb.fieldIs (ho _ _) h.pos,
    ⟨hb.region (ho _ _) h.buf.1, h.buf.2⟩,
    ⟨taBstr_past hb (fun i hi => hu i (.inr (.inl hi))) (ho _ _) (fun r hr => (ha r hr).2.1)
      h.headers.1, ?_⟩,
    ⟨taBstr_past hb (fun i hi => hu i (.inr (.inr hi))) (ho _ _) (fun r hr => (ha r hr).2.2)
      h.packet.1, ?_⟩, hb.fieldIs (ho _ _) h.dirty, h.two⟩
  · obtain ⟨blk, hblk, l, kd, ro, al, sz⟩ := h.blk
    obtain ⟨blk', hblk', hin⟩ := hb blk hblk
    exact ⟨blk', hblk', hin.live.trans l, hin.kind.trans kd, hin.readonly.trans ro,
      by rw [hin.align]; exact al, hin.size.trans sz⟩
  · refine PastIn.taFits (fun i hi => hu i (.inr (.inl hi))) (fun i hi => ?_) h.headers.2
    cases qh with
    | obj qb qo => cases hi; exact (inMem_of_taBstr h.headers.1).2 _ _ rfl
    | _ => cases hi
  · refine PastIn.taFits (fun i hi => hu i (.inr (.inr hi))) (fun i hi => ?_) h.packet.2
    cases qp with
    | obj qb qo => cases hi; exact (inMem_of_taBstr h.packet.1).2 _ _ rfl
    | _ => cases hi

/-! ## Stores -/

/-- A store of a member of the struct in the block `b`. -/
theorem store_member {α : Type} [CVal α] {M : Mem} {b : Nat} {o : Int} (x : α)
    (hn : CVal.noBytes x = none) (hs : (CVal.encode x).size = CVal.size α) (hd : CVal.decode (CVal.encode x) = .ok x)
    (ha : AccessOk M b o (CVal.size α) (CVal.align α) true)
    (h0 : AddOk M b 0 1 o) :
    ∃ M', (Mem.store (.obj b o) x).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj b o, CVal.size α)] ∧ FieldIs M' (.obj b 0) o α x := by
  have hr := run_storeBytes_if (m := M) (b := b) (off := o) (bs := CVal.encode x) (al := CVal.align α)
  rw [hs, if_pos ha] at hr
  have he : Mem.store (.obj b o) x =
      Mem.storeBytes (.obj b o) (CVal.encode x) (CVal.align α) := by
    unfold Mem.store
    rw [hn]
  refine ⟨wr M b o (CVal.encode x), by rw [he]; exact hr,
    unchangedIn_wr ⟨Nat.le_refl _, fun i hi => ⟨M.blocks[i], Array.getElem?_eq_getElem hi, rfl, rfl,
      fun _ _ => rfl⟩, fun i hi hi' => absurd hi (by omega)⟩ (List.mem_singleton.mpr rfl)
      (Int.le_refl _) (by rw [hs]), ?_⟩
  unfold AccessOk at ha
  split at ha
  · rename_i blk hb
    obtain ⟨hl, h0', hsz, hro, hal⟩ := ha
    have hb' : (wr M b o (CVal.encode x)).blocks[b]? =
        some { blk with data := write blk.data o.toNat (CVal.encode x) } := by
      simp only [wr, h0', ↓reduceIte, Array.getElem?_modify, hb, Option.map_some]
    refine ⟨.obj b o, ?_, ?_⟩
    · have h1 := s_add (m := wr M b o (CVal.encode x)) (b := b) (off := 0) (es := 1) (i := o) (by
        unfold AddOk
        rw [hb']
        refine ⟨hl, by omega, ?_⟩
        simp only [Loop.size_write]
        omega)
      simpa using h1
    · refine run_load hb' hl h0' (by simpa only [Loop.size_write] using hsz) hal ?_
      rw [Equiv.extract_write_same _ _ _ _ hs (by omega)]
      exact hd
  · exact ha.elim

/-- The address of a member of the struct. -/
theorem IcyAt.add {M : Mem} {b : Nat} {qh qp : Ptr} {v : Icy} (h : IcyAt M b qh qp v) (o : Int)
    (h0 : 0 ≤ o) (h1 : o ≤ 4168) : (Ptr.add (.obj b 0) 1 o).run M = .ok (.obj b o, M) := by
  obtain ⟨blk, hb, hl, -, -, -, hs⟩ := h.blk
  have h2 := s_add (m := M) (b := b) (off := 0) (es := 1) (i := o) (by
    unfold AddOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hs]; omega⟩)
  simpa using h2

/-- A store of a member of the struct. -/
theorem IcyAt.put {α : Type} [CVal α] {M : Mem} {b : Nat} {qh qp : Ptr} {v : Icy}
    (h : IcyAt M b qh qp v) (o : Int) (x : α) (h0 : 0 ≤ o) (h1 : o + CVal.size α ≤ 4168)
    (ha : 8 % CVal.align α = 0 ∧ o.toNat % CVal.align α = 0)
    (hn : CVal.noBytes x = none) (hs : (CVal.encode x).size = CVal.size α)
    (hd : CVal.decode (CVal.encode x) = .ok x) :
    ∃ M', (Mem.store (.obj b o) x).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj b o, CVal.size α)] ∧ FieldIs M' (.obj b 0) o α x := by
  obtain ⟨blk, hb, hl, -, hr, hal, hsz⟩ := h.blk
  refine store_member x hn hs hd ?_ ?_
  · unfold AccessOk
    rw [hb]
    exact ⟨hl, h0, by rw [hsz]; exact h1, fun _ => hr, .inr ⟨ha.2,
      Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero ha.1).trans (Nat.dvd_of_mod_eq_zero hal))⟩⟩
  · unfold AddOk
    rw [hb]
    exact ⟨hl, by omega, by rw [hsz]; omega⟩

/-- The struct is what talloc allocates under. -/
theorem IcyAt.parent {M : Mem} {b : Nat} {qh qp : Ptr} {v : Icy} (h : IcyAt M b qh qp v) :
    TallocParent M (.obj b 0) := by
  obtain ⟨blk, hb, hl, hk, -⟩ := h.blk
  exact .inr ⟨b, blk, rfl, hb, hl, hk⟩

end Equiv
