import StreamEquiv.CreateEnd

/-!
# `stream_create_with_args`

`CreateSpec` is what it does, and the contract the backends that open a
stream themselves take it by. The loop over `stream_list` asks one backend
after the other: a call that made no stream leaves only memory of the
world's (`Created.grown`), and one after it leaves what it would leave alone
(`Created.after`).
-/

set_option maxRecDepth 8192

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

/-- What mpv puts into `special_arg`: nothing where it leaves the choice of
the backend to the URL, and else what the backend it names takes. -/
def SpecialOk (a : stream_h.StreamOpenArgs) : Prop :=
  (a.sinfo = none → a.special_arg = .Null) ∧
    ∀ si I, a.sinfo = some si → backend.stream_info si = .ok I → SpecialFits I.open2 a

/-- `f` makes a stream, or none, as the port's `g` does. -/
def CreateSpec {H : Type} (init : M Unit) (wd : World) (f : Nat → Ptr → Ptr → M I32)
    (g : H → stream_h.StreamOpenArgs →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Option stream_h.Stream) × H × stream_h.StreamOpenArgs)) : Prop :=
  ∀ (K : Nat → Prop) (G : List Nat) (m : Mem) (h : H) (rb : Nat) (ro : Int) (ap : Ptr) (a : stream_h.StreamOpenArgs),
    KeptIn init K m → ParentsIn m → AccessOk m rb ro 8 8 true → ¬ K rb → ArgsAt wd K G m rb ap a →
    (∀ si, a.sinfo = some si → FieldIs m ap 32 Ptr (infoPtr si)) → a.url.val.length < allocBound → SpecialOk a →
    Equal (fun r m' y => y.1.1 = i32 r ∧ (r = 1 ↔ y.1.2.isSome) ∧ ArgsBack a y.2.2 ∧
        Created init wd K G m rb ro m' y.1.2)
      (fun fuel => f fuel ap (.obj rb ro)) m (g h a)

section
variable {init : M Unit} {wd : World} {K : Nat → Prop} {G : List Nat} {m M M' : Mem} {rb : Nat} {ro : Int}

theorem _root_.Equiv.Host.WorldGrown.trans (h : Host.WorldGrown m M) (h' : Host.WorldGrown M M') : Host.WorldGrown m M' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have hs : ∀ i (hi : i < M.blocks.size), M'.blocks[i]? = M.blocks[i]? := fun i hi => by
    rw [g2 i hi, Array.getElem?_eq_getElem hi]
  refine ⟨Nat.le_trans h1 g1, fun i hi => by rw [hs i (by omega), h2 i hi], fun i blk hi hb hl => ?_⟩
  by_cases hM : i < M.blocks.size
  · exact h3 i blk hi ((hs i hM).symm.trans hb) hl
  · exact g3 i blk (by omega) hb hl

theorem _root_.Equiv.Host.WorldGrown.same (h : Host.WorldGrown m M) {i : Nat} (hi : i < m.blocks.size) :
    M.blocks[i]? = m.blocks[i]? := by rw [h.2.1 i hi, Array.getElem?_eq_getElem hi]

/-- Memory of the world's is all that is new. -/
theorem moved_grown (h : Host.WorldGrown m M) (A : List Nat) (W : Nat → Nat → Prop) : ∃ A', Moved m M A A' W := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨A ++ (List.range M.blocks.size).filter (m.blocks.size ≤ ·), h1, fun i hi _ => ⟨_, h2 i hi, rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => ?_, fun i hi hn => (hn (List.mem_append_left _ hi)).elim, fun i hi hs hn => ?_, fun i hi hl => ?_⟩
  · refine (List.mem_append.mp hi).imp id fun h => ?_
    simpa using (List.mem_filter.mp h).2
  · exact (hn (List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hs⟩))).elim
  · by_cases hm : i < m.blocks.size
    · have := h2 i hm
      rw [Array.getElem?_eq_getElem hi] at this
      have he := Option.some.inj this
      rw [he] at hl ⊢
      exact .inl ⟨hm, hl, rfl, rfl, rfl⟩
    · obtain ⟨⟨-, -, k1⟩, k2⟩ := h3 i _ (by omega) (Array.getElem?_eq_getElem hi) hl
      exact .inr ⟨by omega, k1, fun q hq => by rw [k2] at hq; cases hq⟩

/-- Writing NULL where NULL is. -/
theorem wr_again {i : Nat} (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (p : Ptr) (hi : i < m.blocks.size) :
    (wr M rb ro (CVal.encode p)).blocks[i]? = (wr m rb ro (CVal.encode p)).blocks[i]? := by
  rw [wr_getElem?, h.same (by rw [wr_size]; exact hi), wr_getElem?, wr_getElem?]
  split
  · cases m.blocks[i]? with
    | none => rfl
    | some x => simp only [Option.map_some]; rw [write_again _ _ _ _ (by rw [CStr.size_encode_ptr, CStr.size_encode_ptr])]
  · rfl

/-- Where no stream was made, only memory of the world's is new. -/
theorem Created.grown (hr : rb < m.blocks.size) (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (h' : Created init wd K G M rb ro M' none) :
    Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M' ∧ ParentsIn M' := by
  obtain ⟨p, h1, h2, h3, rfl, h4⟩ := h'
  have hsz := h.1
  rw [wr_size] at hsz
  refine ⟨h.trans ⟨h2, fun i hi => ?_, fun i blk hi hb hl => (h4 i blk hi hb hl).resolve_right ?_⟩, h3⟩
  · rw [h1 i hi, ← Array.getElem?_eq_getElem hi]
    by_cases hm : i < m.blocks.size
    · rw [wr_again h _ hm, h.same (by rw [wr_size]; exact hm)]
    · rw [wr_getElem?]
      rw [if_neg (fun hc => by omega)]
  · rintro ⟨r, hr, -⟩
    cases hr

/-- What the last call of several leaves. -/
theorem Created.after (h : Host.WorldGrown (wr m rb ro (CVal.encode Ptr.null)) M) (hr : rb < m.blocks.size) {o : Option stream_h.Stream}
    (h' : Created init wd K G M rb ro M' o) : Created init wd K G m rb ro M' o := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h'
  have hsz := h.1
  rw [wr_size] at hsz
  have hothers : ∀ N, OthersAre N M.blocks.size M' → OthersAre N m.blocks.size M' := fun N hN i blk hi hb hl => by
    by_cases hM : i < M.blocks.size
    · rw [h1 i hM, wr_getElem?, if_neg (fun hc => by omega)] at hb
      exact .inl (h.2.2 i blk (by rw [wr_size]; exact hi) hb hl)
    · exact hN i blk (by omega) hb hl
  refine ⟨p, fun i hi => (h1 i (by omega)).trans (wr_again h p hi), by omega, h3, ?_⟩
  cases o with
  | none => exact ⟨h4.1, hothers _ h4.2⟩
  | some v =>
    obtain ⟨d, K', N, k1, k2, k3, k4, k5, k6⟩ := h4
    exact ⟨d, K', N, k1, k2, fun i hi => (k3 i hi).imp_right (by omega), k4, fun i hi => (k5 i hi).imp_left (by omega),
      hothers _ k6⟩

end

end Equiv.StreamGen
