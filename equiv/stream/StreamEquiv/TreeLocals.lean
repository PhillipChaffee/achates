import StreamEquiv.TreeCallee
import Equiv.LoopRegion

/-! # Objects of a function's own

A C function's arrays and structs are blocks it makes when it starts and
ends when it returns; the port has values for them. `Locals m0 N0 L M` says
that from `m0` to `M` only the blocks `L` were made, `Locals.push` steps
over one more, and `Locals.pop` ends them: a function's body is then proved
as of a function that is handed them, and may write them.
-/

namespace Equiv
open Achates

/-- The bytes of the blocks `L`. -/
def InBlocks (L : List Nat) : Nat → Nat → Prop := fun i _ => i ∈ L

theorem moved_push_stack {m : Mem} (A : List Nat) {x : Block} (hx : x.parent = none) (hd : x.dtor = none)
    (W : Nat → Nat → Prop) :
    Moved m { m with blocks := m.blocks.push x } A (m.blocks.size :: A) W := by
  refine ⟨by simp, fun i hi _ => ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩, fun i hi => ?_,
    fun i hi hn => absurd (List.mem_cons_of_mem _ hi) hn, fun i hi hs hn => ?_, fun i hi hl => ?_,
    fun i q _ hq _ _ hl _ _ hq' hd => absurd hl (by simpa [Array.getElem_push, hq] using hd)⟩
  · rw [push_get_lt m x hi, Array.getElem?_eq_getElem hi]
  · rcases List.mem_cons.mp hi with rfl | h
    · exact .inr (Nat.le_refl _)
    · exact .inl h
  · simp only [Array.size_push] at hi
    exact absurd (by simp; omega) hn
  · simp only [Array.size_push] at hi ⊢
    by_cases h : i < m.blocks.size
    · simp only [Array.getElem_push, h, dite_true] at hl ⊢
      exact .inl ⟨trivial, hl, trivial, trivial, trivial⟩
    · simp only [Array.getElem_push, h, dite_false] at hl ⊢
      exact .inr ⟨by omega, hd, fun q hq => by rw [hx] at hq; cases hq⟩

theorem moved_killAll {m : Mem} {L A A' : List Nat} (hL : ∀ i ∈ L, i ∈ A)
    (hA' : ∀ i ∈ A', i ∈ A ∧ i ∉ L) (hA : ∀ i ∈ A, i ∉ A' → i ∈ L)
    (hk : ∀ i ∈ L, ∀ h : i < m.blocks.size, m.blocks[i].live = true → m.blocks[i].kind = .stack) (W : Nat → Nat → Prop) :
    Moved m (killAll m L) A A' W := by
  have hs := killAll_size m L
  have hget : ∀ i (h : i < (killAll m L).blocks.size), (killAll m L).blocks[i]? =
      if i ∈ L then (m.blocks[i]?).map kill else m.blocks[i]? := fun i _ => killAll_get m L i
  have hin : ∀ i (h : i < (killAll m L).blocks.size), i ∈ L → (killAll m L).blocks[i].live = false := by
    intro i h hi
    have h1 := hget i h
    rw [Array.getElem?_eq_getElem h, ite_eq_left hi, Array.getElem?_eq_getElem (hs ▸ h)] at h1
    rw [Option.some.inj h1]
    rfl
  have hout : ∀ i (h : i < (killAll m L).blocks.size), i ∉ L → (killAll m L).blocks[i] = m.blocks[i]'(hs ▸ h) := by
    intro i h hi
    have h1 := hget i h
    rw [Array.getElem?_eq_getElem h, ite_eq_right hi, Array.getElem?_eq_getElem (hs ▸ h)] at h1
    exact Option.some.inj h1
  refine ⟨Nat.le_of_eq hs.symm, fun i hi hn => ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => .inl (hA' i hi).1, fun i hi hn h => hin i h (hA i hi hn),
    fun i h h_ge => absurd h (by omega), fun i h hl => ?_, fun i q hi hq _ _ hl hkq _ hq' hd => ?_⟩
  · rw [hget i (by omega), ite_eq_right (fun h => hn (hL i h)), Array.getElem?_eq_getElem hi]
  · by_cases hi : i ∈ L
    · rw [hin i h hi] at hl; cases hl
    · rw [hout i h hi] at hl ⊢
      exact .inl ⟨hs ▸ h, hl, rfl, rfl, rfl⟩
  · by_cases hqL : q ∈ L
    · rw [hk q hqL hq hl] at hkq; cases hkq
    · rw [hout q hq' hqL, hl] at hd; cases hd

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 M m : Mem} {N0 L : List Nat}
  {v : stream_h.Stream} {s : Ptr}

/-- From `m0`, where the stream at `s` has the blocks `N0`, a function has
made the blocks `L` for its own objects and done no more. -/
structure Locals (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (s : Ptr)
    (v : stream_h.Stream) (N0 L : List Nat) (M : Mem) : Prop where
  tree : Tree wd K d M s v N0
  kept : KeptIn init K M
  moved : Moved m0 M N0 (L ++ N0) Nowhere
  apart : ∀ i ∈ L, i ∉ N0 ∧ ¬ K i ∧ i < M.blocks.size
  stack : ∀ i ∈ L, ∀ h : i < M.blocks.size, M.blocks[i].live = true → M.blocks[i].kind = .stack

theorem Locals.none (h : Tree wd K d m0 s v N0) (hk : KeptIn init K m0) :
    Locals init wd K d m0 s v N0 [] m0 := ⟨h, hk, Moved.refl _ _ _, by simp, by simp⟩

/-- `Tree` where a call left the stream's blocks alone. -/
theorem Tree.moved {m' : Mem} {A A' : List Nat} {W : Nat → Nat → Prop} (h : Tree wd K d m s v N0)
    (hm : Moved m m' A A' W) (hK : Off K m A W) (hN : ∀ i ∈ N0, i ∉ A ∧ ∀ j, ¬ W i j) :
    Tree wd K d m' s v N0 :=
  ⟨h.node.moved hm hK (fun hP hb => hb.moved hm hK hP) hN, h.nodup,
    fun i hi => ⟨hm.lt (h.apart i hi).1, (h.apart i hi).2⟩⟩

/-- One more object. -/
theorem Locals.push (h : Locals init wd K d m0 s v N0 L M) {sz al : Nat} (hsz : sz < Mem.allocLimit) :
    ∃ M' nb, (Mem.alloca sz al).run M = .ok (.obj nb 0, M') ∧ Locals init wd K d m0 s v N0 (L ++ [nb]) M' ∧
      Host.Writable M' (.obj nb 0) sz al ∧ Outside K N0 (.obj nb 0) ∧ nb ∉ L ∧
      Moved M M' [] [nb] Nowhere := by
  have hx : Moved M { M with blocks := M.blocks.push { data := Array.replicate sz .undef, align := al, kind := .stack } }
      [] [M.blocks.size] Nowhere := moved_push_stack [] (by simp) (by simp) Nowhere
  have hoff : Off K M [] Nowhere := h.kept.off (by simp) fun _ _ h => h.elim
  have hN : M.blocks.size ∉ N0 := fun hc => absurd (h.tree.apart _ hc).1 (by omega)
  have hK : ¬ K M.blocks.size := fun hc => absurd (h.kept.1 _ hc) (by omega)
  have hL : M.blocks.size ∉ L := fun hc => absurd (h.apart _ hc).2.2 (by omega)
  refine ⟨_, _, s_alloca sz al M hsz, ⟨h.tree.moved hx hoff (fun i _ => ⟨by simp, fun _ h => h⟩),
      h.kept.moved hx (by simp) (fun _ _ h => h.elim), ?_, fun i hi => ?_, fun i hi => ?_⟩, ⟨_, _, rfl, ?_⟩, ?_, hL, hx⟩
  · refine h.moved.trans (hx.widen (by simp) (by simp) (fun i hi => ?_) (fun i hi hn => ?_) (fun _ _ h => h.elim))
    · simp only [List.mem_append, List.mem_singleton] at hi ⊢; tauto
    · simp only [List.mem_append, List.mem_singleton] at hi hn; tauto
  · rcases List.mem_append.mp hi with hi | hi
    · exact ⟨(h.apart i hi).1, (h.apart i hi).2.1, hx.lt (h.apart i hi).2.2⟩
    · simp only [List.mem_singleton] at hi
      subst hi
      exact ⟨hN, hK, by simp⟩
  · rcases List.mem_append.mp hi with hi | hi
    · have hlt := (h.apart i hi).2.2
      exact hx.stack hlt (h.stack i hi hlt)
    · simp only [List.mem_singleton] at hi
      subst hi
      intro _ _
      simp
  · unfold AccessOk
    rw [push_get_new]
    refine ⟨rfl, Int.le_refl _, by simp, fun _ => rfl, ?_⟩
    rcases Nat.lt_or_ge 1 al with h1 | h1
    · exact .inr ⟨by simp, Nat.mod_self _⟩
    · exact .inl h1
  · rintro c o hc
    cases hc
    exact ⟨hN, hK⟩

/-- The objects end where the function returns. What else the body leaves,
`Q`, is to hold of the memory without them. -/
theorem Locals.pop_keeps {α γ : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M α}
    {g : Aeneas.Std.Result γ} {Q : α → Mem → γ → Prop} {f : γ → stream_h.Stream}
    (hQ : ∀ x m' y, Q x m' y → Q x (killAll m' L) y)
    (hb : Sim (Ret fun x m' y => Q x m' y ∧ After wd K d M s N0 (InBlocks L) m' (f y)) body M g) :
    Sim (Ret fun x m' y => Q x m' y ∧ After wd K d m0 s N0 Nowhere m' (f y))
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g := by
  refine Sim.cut hb ?_
  rintro x m' ⟨y, hy, hq, N', hT, hm⟩
  refine Sim.step (run_popFrame_map m' L) ?_
  have hN' : ∀ i ∈ N', i ∉ L := fun i hi hl => by
    rcases hm.own i hi with h1 | h1
    · exact (h.apart i hl).1 h1
    · exact absurd (h.apart i hl).2.2 (by omega)
  have hk : ∀ i ∈ L, ∀ h : i < m'.blocks.size, m'.blocks[i].live = true → m'.blocks[i].kind = .stack := fun i hi =>
    hm.stack (h.apart i hi).2.2 (h.stack i hi (h.apart i hi).2.2)
  have hx : Moved m' (killAll m' L) (L ++ N') N' Nowhere :=
    moved_killAll (by simp +contextual) (fun i hi => ⟨by simp [hi], hN' i hi⟩)
      (fun i hi hn => (List.mem_append.mp hi).resolve_right hn) hk _
  have hx' : Moved m' (killAll m' L) L [] Nowhere :=
    moved_killAll (fun _ h => h) (by simp) (fun i hi _ => hi) hk _
  have hkept : KeptIn init K m' := h.kept.moved hm (fun i hi => (h.tree.apart i hi).2)
    (fun i j hi => (h.apart i hi).2.1)
  refine Sim.leaf ⟨y, hy, hQ _ _ _ hq, N', hT.moved hx' (hkept.off (fun i hi => (h.apart i hi).2.1) fun _ _ h => h.elim)
    (fun i hi => ⟨hN' i hi, fun _ h => h⟩), ?_⟩
  refine h.moved.trans (Moved.trans (hm.widen (by simp +contextual) (by simp +contextual) (fun i hi => ?_)
    (fun i hi hn => ?_) (fun i j hi => .inl (by simp only [List.mem_append]; exact .inl hi))) hx)
  · simp only [List.mem_append] at hi ⊢; tauto
  · simp only [List.mem_append, not_or] at hi hn; tauto

/-- The objects end where the function returns. -/
theorem Locals.pop {α γ : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M α}
    {g : Aeneas.Std.Result γ} {Q : α → γ → Prop} {f : γ → stream_h.Stream}
    (hb : Sim (Ret fun x m' y => Q x y ∧ After wd K d M s N0 (InBlocks L) m' (f y)) body M g) :
    Sim (Ret fun x m' y => Q x y ∧ After wd K d m0 s N0 Nowhere m' (f y))
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g := by
  exact h.pop_keeps (Q := fun x _ y => Q x y) (fun _ _ _ hq => hq) hb

/-- As `Locals.pop`, where the body also says how the world is seen. -/
theorem Locals.pop_seen {α γ H : Type} (h : Locals init wd K d m0 s v N0 L M) {body : Nat → Achates.M α}
    {g : Aeneas.Std.Result γ} {Q : α → γ → Prop} {f : γ → stream_h.Stream} {sees : Nat → H → Prop} {st : γ → H}
    (hb : Sim (Ret fun x m' y => (Q x y ∧ sees m'.world (st y)) ∧ After wd K d M s N0 (InBlocks L) m' (f y)) body M g) :
    Sim (Ret fun x m' y => (Q x y ∧ sees m'.world (st y)) ∧ After wd K d m0 s N0 Nowhere m' (f y))
      (fun fu => body fu >>= fun x => Mem.popFrame (L.map fun b => .obj b 0) >>= fun _ => pure x) M g :=
  h.pop_keeps (Q := fun x m' y => Q x y ∧ sees m'.world (st y)) (fun _ _ _ hq => hq) hb

/-- An object's declaration is reached: its bytes are nobody's else. -/
theorem Locals.undefine (h : Locals init wd K d m0 s v N0 L M) {nb n al : Nat} (hb : nb ∈ L)
    (hw : Host.Writable M (.obj nb 0) n al) :
    ∃ M', (Mem.undefine (.obj nb 0) n).run M = .ok ((), M') ∧ Locals init wd K d m0 s v N0 L M' ∧
      Moved M M' [] [] (Span (.obj nb 0) n) := by
  obtain ⟨_, _, he, hw⟩ := hw
  cases he
  have hok : AccessOk M nb 0 (Array.replicate n MByte.undef).size 1 true := by
    rw [Array.size_replicate]
    unfold AccessOk at hw ⊢
    split at hw
    · exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact hw
  have hx : Moved M (wr M nb 0 (Array.replicate n MByte.undef)) [] [] (Span (.obj nb 0) n) :=
    moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, h1, by simpa using h2⟩
  have hx' : Moved M (wr M nb 0 (Array.replicate n MByte.undef)) (L ++ N0) (L ++ N0) Nowhere :=
    moved_wr (List.mem_append_left _ hb) _ _ _
  refine ⟨_, ?_, ⟨h.tree.moved hx (h.kept.off (by simp) fun i j hs => ?_) fun i hi => ⟨by simp, fun j hs => ?_⟩,
    h.kept.moved hx (by simp) fun i j hs => ?_, h.moved.trans hx', fun i hi => ?_,
    fun i hi => hx.stack (h.apart i hi).2.2 (h.stack i hi (h.apart i hi).2.2)⟩, hx⟩
  · unfold Mem.undefine Mem.fill
    rw [run_storeBytes_if, if_pos hok]
  · exact hs.1 ▸ (h.apart nb hb).2.1
  · exact (h.apart nb hb).1 (hs.1 ▸ hi)
  · exact hs.1 ▸ (h.apart nb hb).2.1
  · exact ⟨(h.apart i hi).1, (h.apart i hi).2.1, hx.lt (h.apart i hi).2.2⟩

variable {N : List Nat} {c b : Nat} {o len x : Int} {t t' : List Aeneas.Std.U8} {v' : stream_h.Stream}

/-- What a callee wrote into an object of the function's own is nothing the
caller sees. -/
theorem Wrote.locals (hw : Wrote K m0 N0 (.obj c o) len t M N x t') (hc : c ∈ L)
    (ha : After wd K d M (.obj b 0) N Nowhere m v') : After wd K d m0 (.obj b 0) N0 (InBlocks L) m v' := by
  obtain ⟨N', h1, h2⟩ := ha
  refine ⟨N', h1, (hw.moved.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
    fun i j h => .inr ?_).own_after h2⟩
  exact h.1 ▸ hc

/-- The first byte a callee read into a buffer. -/
theorem Wrote.first (hw : Wrote K m0 N0 (.obj c o) len t M N x t') (hx : x ≠ 0) (ht : len ≤ t.length) :
    ∃ a, (Mem.load Achates.U8 (.obj c o)).run M = .ok (a, M) ∧ ∃ z, a = imU8 z ∧ t'[0]? = some z := by
  have h1 := hw.filled.length
  have h2 := hw.filled.le
  have h4 := hw.nonneg
  have h3 : 0 < t'.length := by omega
  refine ⟨imU8 t'[0], ?_, _, rfl, by rw [List.getElem?_eq_getElem h3]⟩
  have := Loop.rg_load0 hw.filled.region (m' := M) (fun _ _ => rfl) (by rw [List.length_take]; omega)
  rwa [List.getElem_take] at this

/-- An element of an array the port got back from a callee. -/
theorem port_array_back {n i : Aeneas.Std.Usize} {a : Aeneas.Std.Array Aeneas.Std.U8 n}
    {q : Aeneas.Std.Slice Aeneas.Std.U8} {z : Aeneas.Std.U8} (hq : q.val.length = n.val) (h : q.val[i.val]? = some z) :
    Aeneas.Std.Array.index_usize (Aeneas.Std.Array.from_slice a q) i = .ok z := by
  unfold Aeneas.Std.Array.index_usize Aeneas.Std.Array.from_slice
  simp [hq, h]

end StreamGen
end Equiv
