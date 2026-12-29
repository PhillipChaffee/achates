import StreamEquiv.Tree

/-!
# The `AVIOContext` of a stream

The `priv` of `stream_lavf.c`'s backend is an `AVIOContext`: a block that
`avio_open2` made, which belongs to one stream and is one of its own blocks
in `Tree` (`CtxAt`). Each call on the context writes its bytes, and no other
byte of the model's memory but a buffer it is handed. So such a call
changes a block of the stream's own, as `Moved` lets it.
-/

namespace Equiv.StreamGen
open Achates rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m m' : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b i k : Nat} {p q pp : Ptr} {P : List Nat}
  {v : stream_h.Stream} {n : Nums} {pb : avio.AvioContext}

/-- A call that wrote bytes of the block `b` alone. -/
theorem moved_context {o : Int} (h : UnchangedIn m m' [(.obj b o, k)]) : Moved m m' [] [] (Span (.obj b o) k) :=
  moved_unchangedIn h [] (by simp) (by simp)

/-- As changes to a block of the stream's own. -/
theorem moved_own {o : Int} (h : UnchangedIn m m' [(.obj b o, k)]) (hN : b ∈ N) : Moved m m' N N Nowhere :=
  (moved_context h).widen (by simp) (by simp) (fun _ h => .inr h) (fun _ h hn => absurd h hn)
    fun _ _ ⟨h, _⟩ => .inl (h ▸ hN)

theorem _root_.Equiv.CtxAt.wrote {o : Int} (h : CtxAt m i) (hU : UnchangedIn m m' [(.obj b o, k)]) : CtxAt m' i := by
  refine h.keep (moved_context hU) (by simp) ?_
  obtain ⟨⟨blk, h1, h2, h3, h4⟩, -⟩ := h
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp h1
  obtain ⟨blk', g1, g2, -⟩ := hU.2.1 i hi
  obtain ⟨g3, g4, g5, g6⟩ := block_meta g2
  exact ⟨blk', g1, g3 ▸ h2, ⟨g4 ▸ h3.1, (congrArg Block.readonly g2).trans h3.2.1, g6 ▸ h3.2.2⟩, g5 ▸ h4⟩

/-- The record of a stream on `stream_lavf.c`'s backend is the context; the
relation holds of it wherever the context is one. -/
theorem Backing.lavf {f : backend.FillBufferFn} {s : backend.SeekFn} {g : backend.GetSizeFn} {pv : backend.Priv}
    (h : Backing wd K m d pp f s g pv P) (hp : pv = .Lavf pb) :
    ∃ i, pp = .obj i 0 ∧ P = [i] ∧ CtxAt m i ∧ wd.names pp pb.id ∧
      ∀ m', CtxAt m' i → Backing wd K m' d pp f s g pv P := by
  subst hp
  have key : ∀ {m : Mem}, Leaf wd K m pp f s g (.Lavf pb) P → ∃ i, pp = .obj i 0 ∧ P = [i] ∧ CtxAt m i ∧
      wd.names pp pb.id ∧ ∀ m', CtxAt m' i → Leaf wd K m' pp f s g (.Lavf pb) P := by
    rintro m (⟨-, -, -, -, h⟩ | ⟨_, _, _, _, -, -, h, -⟩ | ⟨_, _, _, -, -, h, -⟩ |
      ⟨i, k, rfl, rfl, h, h1, h2, h3, h4, h5⟩ | ⟨_, _, -, -, h, -⟩)
    case inr.inr.inr.inl =>
      cases h
      exact ⟨i, rfl, rfl, h4, h5, fun m' h' => .inr (.inr (.inr (.inl ⟨i, pb, rfl, rfl, rfl, h1, h2, h3, h', h5⟩)))⟩
    all_goals exact nomatch h
  cases d with
  | zero => exact key h
  | succ d =>
    rcases h with h | ⟨_, _, _, _, _, -, -, h, -⟩ | ⟨_, _, _, _, _, _, -, -, h, -⟩ | ⟨_, _, _, _, _, -, -, h, -⟩
    · obtain ⟨i, h1, h2, h3, h4, h5⟩ := key h
      exact ⟨i, h1, h2, h3, h4, fun m' h => .inl (h5 m' h)⟩
    all_goals exact nomatch h

/-- The `priv` of `stream_lavf.c`. -/
theorem Loose.context (h : Loose init wd K d m0 N0 W b q pp P v n m) (hp : v.priv_ = .Lavf pb) :
    ∃ i, pp = .obj i 0 ∧ P = [i] ∧ wd.names pp pb.id := by
  obtain ⟨i, h1, h2, -, h3, -⟩ := h.back.lavf hp
  exact ⟨i, h1, h2, h3⟩

/-- After a call that wrote the context alone. -/
theorem Loose.ctx_wrote (h : Loose init wd K d m0 N0 W b q pp P v n m) (hp : v.priv_ = .Lavf pb)
    (hU : UnchangedIn m m' [(pp, k)]) : Loose init wd K d m0 N0 W b q pp P v n m' := by
  obtain ⟨i, rfl, rfl, h3, -, h5⟩ := h.back.lavf hp
  have hm := moved_context hU
  have hbi : b ≠ i := fun he => by have := h.nodup; simp [he] at this
  have hW : ∀ a j, Span (.obj i 0) k a j → ¬ K a := by
    rintro a j ⟨rfl, -⟩
    exact (h.apart a (by simp)).2
  exact ⟨h.struct.moved hm (h.kept.off (by simp) hW) (by simp) fun j hj => hbi hj.1, h5 _ (h3.wrote hU), h.nodup,
    fun a ha => ⟨hm.lt (h.apart a ha).1, (h.apart a ha).2⟩, h.kept.moved hm (by simp) hW,
    h.moved.trans ((moved_own hU (by simp)).widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h)
      (fun _ h hn => absurd h hn) fun _ _ h => h.elim)⟩

/-- A stream with a function of `stream_lavf.c`'s has its backend. -/
theorem Tree.lavf (h : Tree wd K d m p v N) (hf : v.write_buffer = .LavfWriteBuffer ∨ v.seek = .LavfSeek ∨
    v.get_size = .LavfGetSize) : ∃ pb, v.priv_ = .Lavf pb := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  rcases hf with hf | hf
  · have := h1.clan.pens
    rw [hf] at this
    revert this
    cases v.priv_ <;> intro this <;> first | exact ⟨_, rfl⟩ | exact this.elim
  have key : ∀ {P : List Nat}, Leaf wd K m pp v.fill_buffer v.seek v.get_size v.priv_ P → ∃ pb, v.priv_ = .Lavf pb := by
    rintro P (⟨-, g1, g2, -, -⟩ | ⟨_, _, _, _, -, -, -, -, g1, g2, -⟩ | ⟨_, _, _, -, -, -, -, g1, g2, -⟩ |
      ⟨_, k, -, -, g, -⟩ | ⟨_, _, -, -, -, -, g1, g2, -⟩)
    case inr.inr.inr.inl => exact ⟨k, g⟩
    all_goals (exfalso; rcases hf with hf | hf <;> simp [hf] at g1 g2)
  cases d with
  | zero => exact key h3
  | succ d =>
    rcases h3 with h3 | ⟨_, _, _, _, _, -, -, -, -, g1, g2, -⟩ | ⟨_, _, _, _, _, _, -, -, -, -, g1, g2, -⟩ |
      ⟨_, _, _, _, _, -, -, -, -, g1, g2, -⟩
    · exact key h3
    all_goals (exfalso; rcases hf with hf | hf <;> simp [hf] at g1 g2)

/-- A stream on `stream_lavf.c`'s backend: its members `log` and `priv`, and
that it holds after a call on the context, which changed it alone. -/
theorem Tree.context (h : Tree wd K d m p v N) (hk : KeptIn init K m) (hp : v.priv_ = .Lavf pb) :
    ∃ b i, p = .obj b 0 ∧ b < m.blocks.size ∧ b ∈ N ∧ i ∈ N ∧ b ≠ i ∧ (∃ log, FieldIs m p 152 Ptr log) ∧
      FieldIs m p 80 Ptr (.obj i 0) ∧ wd.names (.obj i 0) pb.id ∧
      ∀ m' k, UnchangedIn m m' [(.obj i 0, k)] → Tree wd K d m' p v N ∧ KeptIn init K m' ∧ Moved m m' N N Nowhere := by
  obtain ⟨⟨b, r, pp, P, rfl, rfl, h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨i, rfl, rfl, g3, g4, g5⟩ := h3.lavf hp
  have h6 := h1.fixed
  unfold FixedAt at h6
  have hbi : b ≠ i := fun he => by simp [he] at h4
  have hri : r ≠ i := fun he => by simp [he] at h4
  refine ⟨b, i, rfl, (h5 b (by simp)).1, by simp, by simp, hbi,
    h6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.priv, g4, fun m' k hU => ?_⟩
  have hm := moved_context hU
  have hW : ∀ a j, Span (.obj i 0) k a j → ¬ K a := by
    rintro a j ⟨rfl, -⟩
    exact (h5 a (by simp)).2
  exact ⟨⟨⟨b, r, _, _, rfl, rfl, h1.moved hm (hk.off (by simp) hW) (by simp) fun j hj => hbi hj.1,
      h2.moved hm (by simp) fun j hj => hri hj.1, g5 _ (g3.wrote hU)⟩, h4,
    fun a ha => ⟨hm.lt (h5 a ha).1, (h5 a ha).2⟩⟩, hk.moved hm (by simp) hW, moved_own hU (by simp)⟩

end Equiv.StreamGen
