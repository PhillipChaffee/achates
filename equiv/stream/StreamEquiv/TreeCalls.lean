import StreamEquiv.TreeSteps
import Equiv.Rebuffer
import Equiv.Round
import Equiv.OffsetsCalls

/-! # The calls a read or a seek of a stream makes

* a proved function on the same stream (`Held.call`): what its theorem
  says of the stream after it is the state again;
* `mp_msg` (`Held.msg`) and what else of the outside world leaves the
  model's memory as it is (`Held.unchanged`);
* a new ring: the allocation (`Held.alloc`), and the old ring freed and the
  new one in its place (`Held.free`, `Loose.ring`). Between the two the
  struct has no ring (`Loose`).
-/

namespace Equiv
open Achates

/-! ## A block pushed or freed -/

variable {m m' : Mem}

/-- A talloc allocation under a block of `A`. -/
theorem moved_push {A : List Nat} {x : Block} {q : Nat} (hq : q ∈ A) (hlt : q < m.blocks.size)
    (hp : x.parent = some q) (hd : x.dtor = none) (W : Nat → Nat → Prop) :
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
      exact .inr ⟨by omega, hd, fun q' hq' => by rw [hp] at hq'; cases hq'; exact ⟨by omega, .inl hq⟩⟩

/-- A block of `A` freed. -/
theorem moved_kill {A : List Nat} {r : Nat} {A' : List Nat} (hr : r ∈ A) (hA' : ∀ i ∈ A', i ∈ A)
    (hA : ∀ i ∈ A, i ∉ A' → i = r) (hk : ∀ i (h : i < m.blocks.size), m.blocks[i].kind = .talloc →
      m.blocks[i].parent = some r → m.blocks[i].live = false)
    (W : Nat → Nat → Prop) : Moved m { m with blocks := m.blocks.modify r kill } A A' W := by
  refine ⟨by simp, fun i hi hn => ⟨m.blocks[i], ?_, rfl, rfl, fun _ _ => rfl⟩,
    fun i hi => .inl (hA' i hi), fun i hi hn hlt => ?_, fun i hi hs => ?_, fun i hi hl => ?_,
    fun i q hi hq hp hki hl _ hi' hq' hd => ?_⟩
  · rw [kill_get_ne m (fun h => by subst h; exact hn hr), Array.getElem?_eq_getElem hi]
  · have := hA i hi hn
    subst this
    simp [Array.getElem_modify, kill]
  · simp only [Array.size_modify] at hi; omega
  · simp only [Array.size_modify] at hi
    simp only [Array.getElem_modify] at hl ⊢
    split at hl
    · cases hl
    · rename_i h
      exact .inl ⟨hi, hl, by simp [h], by simp [h], by simp [h]⟩
  · simp only [Array.getElem_modify] at hd ⊢
    split at hd
    · subst_vars
      split
      · rfl
      · exact hk i hi hki hp
    · rw [hl] at hd; cases hd

namespace StreamGen
section
variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 : Mem}
  {N0 N : List Nat} {W : Nat → Nat → Prop} {b r : Nat} {pp : Ptr} {P : List Nat}
  {v : rmpv_stream.stream_h.Stream} {n : Nums} {buf : List Aeneas.Std.U8} {e k : Nat}

/-- The state after a call that left the stream as its theorem says. -/
theorem Held.call (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {v' : rmpv_stream.stream_h.Stream} {W' W1 : Nat → Nat → Prop}
    (ht : Tree wd K d m' (.obj b 0) v' N) (hm : Moved m m' (b :: r :: P) N W')
    (hW : ∀ i j, W' i j → ¬ K i) (h1 : ∀ i j, W i j → W1 i j) (h2 : ∀ i j, W' i j → W1 i j) :
    ∃ r' pp' P', N = b :: r' :: P' ∧
      Held init wd K d m0 N0 W1 b r' pp' P' v' (numsOf v') v'.buffer.val v'.buf_end.val
        v'.buffer_mask.val m' := by
  have hk := h.kept.moved hm (fun i hi => (h.apart i hi).2) hW
  obtain ⟨⟨b', r', pp', P', he, rfl, g1, g2, g3⟩, g4, g5⟩ := ht
  cases he
  refine ⟨r', pp', P', rfl, g1, g2, g3, g4, g5, hk, ?_⟩
  have g : Moved m0 m N0 (b :: r :: P) W1 := h.moved.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h1 i j h))
  exact g.trans (hm.widen (fun _ h => h) (fun _ h => h)
    (fun _ h => .inl h) (fun _ h _ => h) (fun i j h => .inr (h2 i j h)))

/-- The state after a call that wrote no byte of the memory. -/
theorem Held.unchanged (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    (hu : Unchanged m m') : Held init wd K d m0 N0 W b r pp P v n buf e k m' :=
  h.wrote (fun A => moved_unchanged hu A Nowhere) (fun _ _ h => h.elim) W (fun _ _ h => h)
    (fun _ _ h => h.elim)

/-- An `int64_t` cast to `long long` for a `%lld`. -/
theorem arg_long (x : Achates.I64) : (Achates.SInt.toS 64 x).toInt = (i64 x).val := by
  have h : Achates.SInt.toS 64 x = x := by
    cases x; simp [Achates.SInt.toS, Achates.SInt.ofInt, Achates.SInt.toInt]
  rw [h]; rfl

/-- `mp_msg`: the world's call, and the state as it was. -/
theorem Held.msg {α γ H L : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {f : Ptr → Achates.I32 → Ptr → List VArg → Achates.M Unit}
    {g : H → L → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice rmpv_stream.rmpv_misc.cprintf.CArg → Aeneas.Std.Result H}
    (hc : Host.mpMsg f g) {log fmt : Ptr} {lev : Achates.I32} {lev' : Aeneas.Std.I32}
    {args : List VArg} {hh : H} {lg : L} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {cs : Aeneas.Std.Slice rmpv_stream.rmpv_misc.cprintf.CArg} (hl : lev' = i32 lev)
    (ht : ∀ M, StaticsReady init M → IsCStr M fmt s) (ha : Host.ArgsAre m args cs.val)
    {kc : Nat → Unit → Achates.M α} {rk : H → Aeneas.Std.Result γ}
    (hk : ∀ M h1, Held init wd K d m0 N0 W b r pp P v n buf e k M →
      Sim Q (fun fu => kc fu ()) M (rk h1)) :
    Sim Q (fun fu => f log lev fmt args >>= kc fu) m
      (Aeneas.Std.bind (g hh lg lev' s cs) rk) := by
  subst hl
  exact Sim.call (hc m hh log lg lev fmt s args cs (ht m h.kept.ready) ha) (fun _ => FuelLe.refl _)
    fun _ M y _ hu => hk M y (h.unchanged hu)

/-- `mp_cancel_test`: the world's answer, and the state as it was. -/
theorem Held.cancel {α γ H : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {names : Ptr → Aeneas.Std.U64 → Prop}
    {f : Ptr → Achates.M Bool} {g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Bool × H)}
    (hc : Host.cancelTest names f g) {c : Ptr} {hh : H} {cl : rmpv_stream.cancel.Cancel}
    (hn : Host.Named names c cl.ptr) {kc : Nat → Bool → Achates.M α} {rk : Bool × H → Aeneas.Std.Result γ}
    (hk : ∀ M x h1, Held init wd K d m0 N0 W b r pp P v n buf e k M → Sim Q (fun fu => kc fu x) M (rk (x, h1))) :
    Sim Q (fun fu => f c >>= kc fu) m (Aeneas.Std.bind (g hh cl) rk) := by
  refine Sim.call (hc m hh c cl hn) (fun _ => FuelLe.refl _) fun x M y _ hu => ?_
  obtain ⟨x', h1⟩ := y
  obtain ⟨hu, rfl⟩ := hu
  exact hk M x' h1 (h.unchanged hu)

/-- `Held.msg` in a world that goes on. -/
theorem Held.msg_seen {α γ H L : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop} {sees : Nat → H → Prop}
    (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {f : Ptr → Achates.I32 → Ptr → List VArg → Achates.M Unit}
    {g : H → L → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice rmpv_stream.rmpv_misc.cprintf.CArg → Aeneas.Std.Result H}
    (hc : Host.Seen.mpMsg sees f g) {log fmt : Ptr} {lev : Achates.I32} {lev' : Aeneas.Std.I32}
    {args : List VArg} {hh : H} {lg : L} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {cs : Aeneas.Std.Slice rmpv_stream.rmpv_misc.cprintf.CArg} (hw : sees m.world hh) (hl : lev' = i32 lev)
    (ht : ∀ M, StaticsReady init M → IsCStr M fmt s) (ha : Host.ArgsAre m args cs.val)
    {kc : Nat → Unit → Achates.M α} {rk : H → Aeneas.Std.Result γ}
    (hk : ∀ M h1, Held init wd K d m0 N0 W b r pp P v n buf e k M → sees M.world h1 →
      Sim Q (fun fu => kc fu ()) M (rk h1)) :
    Sim Q (fun fu => f log lev fmt args >>= kc fu) m
      (Aeneas.Std.bind (g hh lg lev' s cs) rk) := by
  subst hl
  exact Sim.call (hc m hh log lg lev fmt s args cs hw (ht m h.kept.ready) ha) (fun _ => FuelLe.refl _)
    fun _ M y _ hu => hk M y (h.unchanged hu.1) hu.2

/-- `Held.cancel` in a world that goes on. -/
theorem Held.cancel_seen {α γ H : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop} {sees : Nat → H → Prop}
    (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {names : Ptr → Aeneas.Std.U64 → Prop}
    {f : Ptr → Achates.M Bool} {g : H → rmpv_stream.cancel.Cancel → Aeneas.Std.Result (Bool × H)}
    (hc : Host.Seen.cancelTest sees names f g) {c : Ptr} {hh : H} {cl : rmpv_stream.cancel.Cancel}
    (hw : sees m.world hh) (hn : Host.Named names c cl.ptr) {kc : Nat → Bool → Achates.M α}
    {rk : Bool × H → Aeneas.Std.Result γ}
    (hk : ∀ M x h1, Held init wd K d m0 N0 W b r pp P v n buf e k M → sees M.world h1 →
      Sim Q (fun fu => kc fu x) M (rk (x, h1))) :
    Sim Q (fun fu => f c >>= kc fu) m (Aeneas.Std.bind (g hh cl) rk) := by
  refine Sim.call (hc m hh c cl hw hn) (fun _ => FuelLe.refl _) fun x M y _ hu => ?_
  obtain ⟨x', h1⟩ := y
  obtain ⟨⟨hu, rfl⟩, hs⟩ := hu
  exact hk M x' h1 (h.unchanged hu) hs

/-! ## A new ring -/

/-- A block of `sz` bytes that is no ring yet and has no children. -/
def Fresh (m : Mem) (nb sz : Nat) : Prop :=
  nb < m.blocks.size ∧ TaLeaf m nb ∧ (blockOf m nb).data.size = sz ∧
    (blockOf m nb).readonly = false

theorem Fresh.moved {A A' : List Nat} {nb sz : Nat} (h : Fresh m nb sz) (hm : Moved m m' A A' W)
    (hA : nb ∉ A) : Fresh m' nb sz := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  obtain ⟨blk', h1, h2, h3, -⟩ := hm.old nb g1 hA
  have h0 := blockOf_eq (Array.getElem?_eq_getElem g1)
  refine ⟨hm.lt g1, hm.taLeaf g1 hA g2, ?_, ?_⟩
  · rw [blockOf_eq h1, h3, ← h0, g3]
  · rw [blockOf_eq h1, show blk'.readonly = m.blocks[nb].readonly by rw [← h2], ← h0, g4]

/-- The block a function allocated, filled up to byte `e`, as a ring. -/
theorem Fresh.ring {nb : Nat} {s : List Aeneas.Std.U8} (h : Fresh m nb s.length)
    (hF : Region m (.obj nb 0) (s.take e)) (hk : s.length = k + 1)
    (hp : s.length.isPowerOfTwo ∧ s.length ≤ ringMax) : Ring m nb s e k :=
  ⟨⟨hF, h.2.2.1, hk, hp, h.2.1⟩, h.2.2.2⟩

/-- The new block of `ta_alloc_size` under the struct, and the state in the
memory with it: the function goes on as on a caller's buffer. -/
theorem Held.alloc (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) {sz : Achates.U64}
    (hsz : sz.toNat < Mem.allocLimit) :
    ∃ M nb, (Talloc.ta_alloc_size (.obj b 0) sz).run m = .ok (.obj nb 0, M) ∧
      Held init wd K d M (b :: r :: P) (Span (.obj nb 0) 0) b r pp P v n buf e k M ∧
      Moved m M (b :: r :: P) (nb :: b :: r :: P) Nowhere ∧
      Host.Writable M (.obj nb 0) sz.toNat 1 ∧
      (nb ∉ b :: r :: P ∧ ¬ K nb) ∧ Fresh M nb sz.toNat ∧
      TallocParent M (.obj nb 0) ∧ Kid M b nb := by
  obtain ⟨blk, g1, g2, g3, g4, g5, g6⟩ := id h.struct.struct
  have hb := (h.apart b (by simp)).1
  have hr := (h.apart r (by simp)).1
  have hp : TallocParent m (.obj b 0) := .inr ⟨b, blk, rfl, g1, g2, g6⟩
  have hnew : m.blocks.size ∉ b :: r :: P := fun hc => absurd (h.apart _ hc).1 (by omega)
  have hnK : ¬ K m.blocks.size := fun hc => absurd (h.kept.1 _ hc) (by omega)
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hbK := (h.apart b (by simp)).2
  obtain ⟨M, x, hM, hx1, hx2, hx3, hx4, hx5, hx6⟩ : ∃ M x, M = { m with blocks := m.blocks.push x } ∧
      (Talloc.ta_alloc_size (.obj b 0) sz).run m = .ok (.obj m.blocks.size 0, M) ∧
      x.data.size = sz.toNat ∧ x.live = true ∧ x.kind = .talloc ∧ x.dtor = none ∧
      x.parent = some b ∧ x.readonly = false :=
    ⟨_, _, rfl, run_ta_alloc_size hp sz hsz, by simp, rfl, rfl, rfl, rfl, rfl⟩
  have hget : M.blocks[m.blocks.size]? = some x := hM ▸ push_get_new m x
  have hsize : M.blocks.size = m.blocks.size + 1 := by rw [hM]; simp
  have hbs : M.blocks[b]? = m.blocks[b]? := hM ▸ push_get_lt m x hb
  have hx : Moved m M [b] (m.blocks.size :: [b]) Nowhere :=
    hM ▸ moved_push (by simp) hb hx6.1 hx5 Nowhere
  have hoff : Off K m [b] Nowhere := h.kept.off (by simpa using hbK) fun _ _ h => h.elim
  refine ⟨M, m.blocks.size, hx1, ⟨⟨h.struct.struct.same hbs, h.struct.fixed.moved hx hoff hbs,
      h.struct.nums.same hbs, fieldIs_of_block hbs h.struct.buffer,
      fieldIs_of_block hbs h.struct.priv, h.struct.ask,
      h.struct.clan.moved hx (h.struct.struct.same hbs).live⟩,
      h.ring.moved hx (by simpa using fun h => hnd.1.1 h.symm) (fun _ h => h),
      h.back.moved hx hoff fun i hi => ⟨by
        simp only [List.mem_singleton]; rintro rfl; exact hnd.1.2 hi, fun _ h => h⟩,
      h.nodup, fun i hi => ⟨hx.lt (h.apart i hi).1, (h.apart i hi).2⟩,
      h.kept.moved hx (by simpa using hbK) (fun _ _ h => h.elim), Moved.refl _ _ _⟩,
    hx.widen (by simp) (by simp) (fun i hi => ?_)
      (fun i hi hn => absurd (List.mem_cons_of_mem _ hi) hn) (fun _ _ h => h.elim),
    ⟨_, _, rfl, ?_⟩, ⟨hnew, hnK⟩, ⟨by rw [hsize]; omega, ⟨by rw [blockOf_eq hget]; exact hx4,
      by rw [blockOf_eq hget]; exact hx5, fun i hi hl hk q hq => ?_⟩,
    by rw [blockOf_eq hget]; exact hx2, by rw [blockOf_eq hget]; exact hx6.2⟩, .inr ⟨_, x, rfl, hget, hx3, hx4⟩,
    ⟨x, hget, fun _ => ⟨hx4, hx6.1⟩⟩⟩
  · rcases List.mem_cons.mp hi with rfl | h
    · exact .inl (by simp)
    · exact .inr h
  · unfold AccessOk
    simp only [hget]
    exact ⟨hx3, Int.le_refl _, by omega, fun _ => hx6.2, .inl (Nat.le_refl _)⟩
  · rcases hx.tall i hi hl with ⟨h1, h2, h3, h4, -⟩ | ⟨h1, -, h2⟩
    · have := h.ring.1.2.2.2.2.2.2 i h1 h2 (h3 ▸ hk) q (h4 ▸ hq)
      omega
    · obtain ⟨h3, h4⟩ := h2 q hq
      refine ⟨h3, ?_⟩
      rw [hsize] at hi
      have hi' : i = m.blocks.size := by omega
      subst hi'
      have h5 : M.blocks[m.blocks.size] = x := by
        have := hget; rw [Array.getElem?_eq_getElem (by omega)] at this; exact Option.some.inj this
      rw [h5, hx6.1] at hq
      cases hq
      omega

/-- Nothing that lives is under a ring. -/
theorem Ring.leaf {s : List Aeneas.Std.U8} (h : Ring m r s e k) (i : Nat) (hi : i < m.blocks.size)
    (hk : m.blocks[i].kind = .talloc) (hp : m.blocks[i].parent = some r) : m.blocks[i].live = false := by
  by_contra hc
  exact (h.1.2.2.2.2.2.2 i hi (by simpa using hc) hk r hp).2 rfl

/-- `ta_free` of the ring. -/
theorem Held.free (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) :
    ∃ M, (Talloc.ta_free (.obj r 0)).run m = .ok ((), M) ∧
      Loose init wd K d m0 N0 W b (.obj r 0) pp P v n M ∧ Moved m M [r] [] Nowhere := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hrK := (h.apart r (by simp)).2
  have hx : Moved m { m with blocks := m.blocks.modify r kill } [r] [] Nowhere :=
    moved_kill (by simp) (by simp) (by simp) h.ring.leaf _
  have hoff : Off K m [r] Nowhere := h.kept.off (by simpa using hrK) fun _ _ h => h.elim
  refine ⟨_, run_ta_free_ring h.ring.1, ⟨h.struct.moved hx hoff (by simpa using hnd.1.1)
      (fun _ h => h), h.back.moved hx hoff fun i hi => ⟨?_, fun _ h => h⟩, ?_,
      fun i hi => ?_, h.kept.moved hx (by simpa using hrK) (fun _ _ h => h.elim), ?_⟩, hx⟩
  · simp only [List.mem_singleton]; rintro rfl; exact hnd.2.1 hi
  · exact List.nodup_cons.mpr ⟨hnd.1.2, hnd.2.2⟩
  · have := h.apart i (by simp only [List.mem_cons] at hi ⊢; exact hi.imp id .inr)
    exact ⟨hx.lt this.1, this.2⟩
  · refine h.moved.trans (hx.widen (by simp) (by simp) (fun i hi => .inr ?_) (fun i hi hn => ?_)
      (fun _ _ h => h.elim))
    · simp only [List.mem_cons] at hi ⊢; exact hi.imp id .inr
    · simp only [List.mem_cons, not_or] at hi hn ⊢
      exact .inl ((hi.resolve_left hn.1).resolve_right hn.2)

/-- A block allocated and then filled is, seen from before, a new block. -/
theorem moved_new {m1 m2 M : Mem} {A A' : List Nat} {nb x : Nat} (ha : Moved m1 m2 A (nb :: A) Nowhere)
    (hf : Moved m2 M A A' (Span (.obj nb 0) x)) : Moved m1 M A (nb :: A') Nowhere := by
  refine ha.trans (hf.widen (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h)
    (fun i hi => ?_) (fun i hi hn => ?_) ?_)
  · rcases List.mem_cons.mp hi with rfl | h
    · exact .inr (by simp)
    · exact .inl h
  · simp only [List.mem_cons, not_or] at hi hn
    exact hi.resolve_left hn.1
  · rintro i j ⟨rfl, -⟩; exact .inl (by simp)

/-- `Held.tree` of the stream the port returns, `v'`. -/
theorem Held.tree_of (h : Held init wd K d m0 N0 W b r pp P v n buf e k m)
    {v' : rmpv_stream.stream_h.Stream} (hv : v' = withNums v n v'.buffer) (hb : v'.buffer.val = buf)
    (he : e = n.stop.val) (hk : k = n.mask.val) : Tree wd K d m (.obj b 0) v' (b :: r :: P) := by
  subst hb he hk
  rw [hv]
  exact h.tree

/-- The state seen from its own memory, and what came before. -/
theorem Held.root (h : Held init wd K d m0 N0 W b r pp P v n buf e k m) :
    Held init wd K d m (b :: r :: P) Nowhere b r pp P v n buf e k m :=
  ⟨h.struct, h.ring, h.back, h.nodup, h.apart, h.kept, Moved.refl _ _ _⟩

/-- The new ring in the struct: the state again, as the caller sees it. `m1`
is the memory before its allocation, `m2` the one with it filled. -/
theorem Loose.ring {m1 m2 M : Mem} {nb r0 : Nat} {A Pp : List Nat} {q : Ptr}
    (h : Loose init wd K d m2 (b :: r0 :: Pp) Nowhere b q pp P v n M)
    (hm : Moved m0 m1 N0 A W)
    (ha : Moved m1 m2 A (nb :: b :: r0 :: Pp) Nowhere)
    (hr : Ring M nb buf e k) (hnb : nb ∉ b :: P ∧ ¬ K nb) (hkid : Kid M b nb) :
    ∃ M', (Mem.store (.obj b 216) (Ptr.obj nb 0)).run M = .ok ((), M') ∧
      Held init wd K d m0 N0 W b nb pp P v n buf e k M' := by
  have hb := h.apart b (by simp)
  have hnd := h.nodup
  simp only [List.nodup_cons] at hnd
  simp only [List.mem_cons, not_or] at hnb
  obtain ⟨M', h1, h2, h3⟩ := h.struct.store_buffer hb.2 nb 0 hkid
  have hx := h3 [b] Nowhere (by simp)
  have hoff : Off K M [b] Nowhere := h.kept.off (by simpa using hb.2) fun _ _ h => h.elim
  refine ⟨M', h1, h2, hr.moved hx (by simpa using hnb.1.1) (fun _ h => h),
    h.back.moved hx hoff fun i hi => ⟨?_, fun _ h => h⟩, ?_, fun i hi => ?_,
    h.kept.moved hx (by simpa using hb.2) (fun _ _ h => h.elim), ?_⟩
  · simp only [List.mem_singleton]; rintro rfl; exact hnd.1 hi
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun h => hnb.1.1 h.symm, hnd.1⟩, hnb.1.2, hnd.2⟩
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hx.lt hb.1, hb.2⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨hx.lt (ringAt_lt hr.1), hnb.2⟩
    · have := h.apart i (by simp [hi]); exact ⟨hx.lt this.1, this.2⟩
  · refine hm.trans ((ha.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
      (fun _ _ h => h.elim)).trans ?_)
    refine Moved.trans (A1 := b :: nb :: P) ?_ (h3 _ _ (by simp))
    refine h.moved.widen (fun i hi => List.mem_cons_of_mem _ hi) ?_ ?_ ?_ ?_
    · simp only [List.mem_cons]; exact fun i hi => hi.imp id .inr
    · simp only [List.mem_cons]
      rintro i (h | h | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inl (.inr h)
    · simp only [List.mem_cons, not_or]
      exact fun i hi hn => hi.resolve_left hn.2.1
    · exact fun _ _ h => h.elim

end
end StreamGen

/-! ## The size of a new ring -/

/-- The port's vector for a new ring. -/
theorem new_vec_length (n : Aeneas.Std.Usize) (x : Aeneas.Std.U8) (h) :
    (Aeneas.Std.alloc.vec.Vec.from (List.replicate n.val x) h).slice.val.length = n.val := by
  change (Aeneas.Std.alloc.vec.Vec.from (List.replicate n.val x) h).val.length = _
  rw [Aeneas.Std.alloc.vec.Vec.from_val, List.length_replicate]

/-- The size `mp_round_next_power_of_2` gives for `u`, on both sides. -/
theorem round_ask {u : Aeneas.Std.U32} (h : u.val ≤ 2 ^ 29) :
    ∃ w : Aeneas.Std.U32, rmpv_stream.rmpv_misc.common.mp_round_next_power_of_2 u = .ok w ∧
      (∀ fuel, Misc.Common.Common_c.mp_round_next_power_of_2 fuel (imU32 u) = pure (imU32 w)) ∧
      u.val ≤ w.val ∧ 0 < w.val ∧ w.val.isPowerOfTwo ∧ w.val ≤ 2 ^ 29 ∧ (u.val ≤ 2 ^ 25 → w.val ≤ 2 ^ 25) ∧
      (u.val.isPowerOfTwo → w.val = u.val) := by
  have hp := Round.isPowerOfTwo_round (n := u.val) (by omega)
  have hle : ∀ k, u.val ≤ 2 ^ k → k ≤ 29 → Round.round u.val ≤ 2 ^ k := fun k hk _ =>
    Nat.le_trans (Nat.mod_le _ _) (Nat.nextPowerOfTwo_le hk ⟨k, rfl⟩)
  have h29 := hle 29 h (by omega)
  have h_ge : u.val ≤ Round.round u.val := by
    rw [Round.round_bound]
    split
    · omega
    · split
      · omega
      · omega
  refine ⟨⟨BitVec.ofNat 32 (Round.round u.val)⟩, Round.mp_round_next_power_of_2_port u,
    fun fuel => Round.mp_round_next_power_of_2_c fuel _, ?_⟩
  have hv : (⟨BitVec.ofNat 32 (Round.round u.val)⟩ : Aeneas.Std.U32).val = Round.round u.val := by
    change (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hv]
  refine ⟨h_ge, Nat.pos_of_isPowerOfTwo hp, hp, h29, fun h => hle 25 h (by omega), fun h => ?_⟩
  exact Nat.le_antisymm (Nat.le_trans (Nat.mod_le _ _) (Nat.nextPowerOfTwo_le (Nat.le_refl _) h)) h_ge

end Equiv

namespace Equiv.TreeTactic
open Lean Elab Tactic Meta
open Equiv.SimTactic (newM newS seenHyp withNewSeen)

/-- `mp_msg` on both sides: the format by the statics, the arguments one by
one, and the state as it was. -/
elab "tree_msg" : tactic => do
  TreeTactic.simNorm
  evalTactic (← `(tactic| (tree_port; tree_img)))
  let hS := mkIdent `hS
  let hc := mkIdent `contract_mp_msg
  withNewHeld <| withNewSeen do
    match ← seenHyp with
    | none => evalTactic (← `(tactic|
        refine Equiv.StreamGen.Held.msg $hS $hc ?hl ?ht ?ha (fun $newM _ $newS => ?hk)))
    | some _ =>
      let h := mkIdent `h_sees
      evalTactic (← `(tactic|
        refine Equiv.StreamGen.Held.msg_seen $hS $hc $h ?hl ?ht ?ha (fun $newM _ $newS $h => ?hk)))
    evalTactic (← `(tactic| (
      case hl => with_unfolding_all rfl
      case ht => exact fun _ h => by static_region h
      case ha => repeat' first | exact rfl | exact trivial | exact Equiv.StreamGen.arg_long _ | refine And.intro ?_ ?_)))

/-- `mp_cancel_test` on both sides. -/
elab "tree_cancel" : tactic => do
  let hS := mkIdent `hS
  let newM := mkIdent `M
  let newS := mkIdent `hS
  let hc := mkIdent `contract_mp_cancel_test
  withNewHeld <| withNewSeen do
    match ← seenHyp with
    | none => evalTactic (← `(tactic|
        refine Equiv.StreamGen.Held.cancel $hS $hc (by assumption) (fun $newM _ _ $newS => ?_)))
    | some _ =>
      let h := mkIdent `h_sees
      evalTactic (← `(tactic|
        refine Equiv.StreamGen.Held.cancel_seen $hS $hc $h (by assumption) (fun $newM _ _ $newS $h => ?_)))

end Equiv.TreeTactic
