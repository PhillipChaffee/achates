import Equiv.SimIcy
import Equiv.SimOut
/-!
# The steps of a function on a `struct mp_icy`

The function's memory while it has only read is its caller's (`St.icy`), and
at its first store or append it is what `HeldAt` says (`St.held_at`). Then each
store of a member (`IcyAt.put_*`) and each append to a buffer
(`IcyAt.grow_*`) gives the struct with that member changed, and the end of
the locals (`IcyAt.finish`) what the function leaves.
-/
namespace Equiv
open Achates

section
variable {W : Mem → Prop} {m M M' : Mem} {n k i : Nat} {fr : List Slot} {qh qp q' : Ptr}
  {v : Icy} {rs : List (Ptr × Nat)}

/-- The struct, where neither its block nor a buffer's changed. -/
theorem IcyAt.same (h : IcyAt m i qh qp v)
    (hs : ∀ j, j < m.blocks.size → M.blocks[j]? = m.blocks[j]?) : IcyAt M i qh qp v := by
  refine h.past (rs := []) (fun j hj => PastIn.of_eq (hs j ?_)) (fun _ h => nomatch h)
  rcases hj with rfl | hj | hj
  · obtain ⟨blk, hb, -⟩ := h.blk
    exact (Array.getElem?_eq_some_iff.mp hb).1
  · cases qh with
    | obj qb qo => cases hj; exact (inMem_of_taBstr h.headers.1).2 _ _ rfl
    | _ => cases hj
  · cases qp with
    | obj qb qo => cases hj; exact (inMem_of_taBstr h.packet.1).2 _ _ rfl
    | _ => cases hj

/-- The caller's struct, inside a function that has only read. -/
theorem St.icy [Quiet W m] (hS : St W k fr M) (h : IcyAt m i qh qp v) : IcyAt M i qh qp v :=
  h.same hS.old

theorem TaBuf.kind {q : Ptr} {s : List Aeneas.Std.U8} (h : TaBuf m q s) {j : Nat} {b : Block}
    (hj : parentOf q = some j) (hb : m.blocks[j]? = some b) :
    b.kind = .talloc ∧ j < m.blocks.size := by
  rcases h with ⟨rfl, -⟩ | ⟨⟨j', blk, rfl, hb', -, hk, -⟩, -⟩
  · cases hj
  · cases hj
    rw [hb] at hb'
    cases hb'
    exact ⟨hk, (Array.getElem?_eq_some_iff.mp hb).1⟩

theorem TaBstr.lt {p q : Ptr} {s : List Aeneas.Std.U8} (h : TaBstr m p q s) {j : Nat}
    (hj : parentOf q = some j) : j < m.blocks.size := by
  cases q with
  | obj qb qo => cases hj; exact (inMem_of_taBstr h).2 _ _ rfl
  | _ => cases hj

/-- What a function leaves that wrote nothing. -/
theorem HeldAt.unchanged {qs : List Ptr} (hU : Unchanged m M)
    (hq : ∀ q ∈ qs, ∃ p s, TaBstr m p q s) : HeldAt m 0 rs qs M := by
  refine HeldAt.start hU.1 (fun j hj => ?_) (fun j b hb hj => ?_) (fun q h j b hj hb => ?_)
    (fun q h j hj => ?_)
  · rw [hU.2.1 j hj, Array.getElem?_eq_getElem hj]
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    exact hU.2.2 j hlt hj
  · obtain ⟨p, s, h⟩ := hq q h
    exact (h.2.2.2.1.kind hj hb).1
  · obtain ⟨p, s, h⟩ := hq q h
    exact h.lt hj

/-- The end of a function on the struct that wrote nothing. -/
theorem IcyAt.leave (h : IcyAt m i qh qp v) (hU : Unchanged m M) :
    HeldAt m 0 rs [qh] M ∧ ∃ q', TaFresh m qh q' ∧ IcyAt M i q' qp v :=
  ⟨HeldAt.unchanged hU fun q hq => by cases List.mem_singleton.mp hq; exact ⟨_, _, h.headers.1⟩,
    qh, .inl rfl, h.same fun j hj => by rw [hU.2.1 j hj, Array.getElem?_eq_getElem hj]⟩

/-- A function that has only read, at its first store. -/
theorem St.held_at {qs : List Ptr} (hS : St (Still m n) m.blocks.size fr M)
    (hq : ∀ q ∈ qs, ∃ p s, TaBstr m p q s) : HeldAt m n rs qs M := by
  refine HeldAt.start hS.world.size hS.world.old (fun j b hb hj => hS.world.past j b hj hb)
    (fun q h j b hj hb => ?_) (fun q h j hj => ?_)
  · obtain ⟨p, s, h⟩ := hq q h
    exact (h.2.2.2.1.kind hj hb).1
  · obtain ⟨p, s, h⟩ := hq q h
    exact h.lt hj

/-- The end of the locals of a function on the struct: `qp'` and `q'` are the
buffers it leaves. -/
theorem IcyAt.finish {qs : List Ptr} {qp' : Ptr} (hH : HeldAt m n rs qs M)
    (h : IcyAt M i q' qp' v) (hi : i < m.blocks.size)
    (hq : ∀ j, parentOf q' = some j → j < m.blocks.size ∨ m.blocks.size + n ≤ j)
    (hp : ∀ j, parentOf qp' = some j → j < m.blocks.size ∨ m.blocks.size + n ≤ j) :
    ∃ M', (Mem.popFrame (localsOf m.blocks.size n)).run M = .ok ((), M') ∧ HeldAt m 0 rs qs M' ∧
      IcyAt M' i q' qp' v := by
  obtain ⟨M', hrun, hH', hsame⟩ := hH.pop
  refine ⟨M', hrun, hH', h.past (rs := []) (fun j hj => PastIn.of_eq (hsame j ?_))
    (fun _ h => nomatch h)⟩
  rcases hj with rfl | hj | hj
  · exact .inl hi
  · exact hq j hj
  · exact hp j hj

theorem icy_lt (h : IcyAt m i qh qp v) : i < m.blocks.size := by
  obtain ⟨blk, hb, -⟩ := h.blk
  exact (Array.getElem?_eq_some_iff.mp hb).1

/-! ## Stores of a member -/

/-- A store of a member inside `rs`, in the terms of `HeldAt`. -/
theorem within_member {o o' : Int} {k k' : Nat} (hm : (Ptr.obj i o', k') ∈ rs) (h0 : o' ≤ o)
    (h1 : o + k ≤ o' + k') (j : Nat) : Within j [(.obj i o, k)] rs := by
  intro x hx r hr
  cases List.mem_singleton.mp hr
  have h := hx _ hm
  simp only [ApartAt] at h ⊢
  omega

theorem IcyAt.put_metaint (h : IcyAt M i qh qp v) (x : Aeneas.Std.U64) :
    ∃ M', (Mem.store (.obj i 0) (⟨x.bv⟩ : U64)).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 0, 8)] ∧ IcyAt M' i qh qp { v with metaint := x } := by
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := U64) 0 ⟨x.bv⟩ (by decide) (by decide) (by decide) rfl
    (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) _)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, h.step (hP i) (.inl hf) (.inr ⟨.inl (by decide), rfl⟩)
    (.inr ⟨.inl (by decide), rfl⟩) (.inr ⟨.inl (by decide), rfl⟩) (.inr ⟨.inl (by decide), rfl⟩)
    (.inr ⟨.inl (by decide), rfl⟩) (.inr ⟨.inl (by decide), rfl, rfl, fun j _ => hP j⟩)
    (.inr ⟨.inl (by decide), rfl, rfl, fun j _ => hP j⟩) (.inr ⟨.inl (by decide), rfl⟩) h.two⟩

theorem IcyAt.put_dirty (h : IcyAt M i qh qp v) (x : Bool) :
    ∃ M', (Mem.store (.obj i 4160) x).run M = .ok ((), M') ∧
      UnchangedIn M M' [(.obj i 4160, 1)] ∧ IcyAt M' i qh qp { v with dirty := x } := by
  obtain ⟨M', hrun, hU, hf⟩ := h.put (α := Bool) 4160 x (by decide) (by decide) (by decide) rfl
    (by cases x <;> rfl) (by cases x <;> rfl)
  have hP := fun j => PastIn.of_unchangedIn hU j
  exact ⟨M', hrun, hU, h.step (hP i) (.inr ⟨by decide, rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl, rfl, fun j _ => hP j⟩)
    (.inr ⟨.inr (by decide), rfl, rfl, fun j _ => hP j⟩) (.inl hf) h.two⟩

/-! ## Appends -/

/-- An append to the headers. -/
theorem IcyAt.grow_headers {s : List Aeneas.Std.U8} (h : IcyAt M i qh qp v)
    (hg : TaGrown M M' (.obj i 4128) qh) (hb : TaBstr M' (.obj i 4128) q' s)
    (hf : TaFits M' q' s.length) (hq : TaFresh M qh q') :
    IcyAt M' i q' qp { v with headers := s } := by
  have hne : parentOf qh ≠ some i := by
    intro he
    cases qh with
    | obj qb qo => cases he; exact h.headers.1.2.2.2.2 _ _ _ _ rfl rfl rfl
    | _ => cases he
  have h2 : OtherBlock q' qp := by
    rcases hq with rfl | hq
    · exact h.two
    · rintro b o b' o' h1 rfl rfl
      have := hq _ _ h1
      have := h.packet.1.lt (j := b) rfl
      omega
  refine h.step (PastIn.of_taGrown hg hne) (.inr ⟨by decide, rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩) (.inr ⟨.inr (by decide), rfl⟩)
    (.inr ⟨.inr (by decide), rfl⟩) (.inl ⟨hb, hf⟩)
    (.inr ⟨.inl (by decide), rfl, rfl, fun j hj => PastIn.of_taGrown hg fun he => ?_⟩)
    (.inr ⟨.inl (by decide), rfl⟩) h2
  cases qh with
  | obj qb qo =>
    cases qp with
    | obj pb po => cases he; cases hj; exact h.two _ _ _ _ rfl rfl rfl
    | _ => cases hj
  | _ => cases he

end

/-! ## Arguments of a `printf` -/

/-- A length passed as an `int`, where it is one. -/
theorem toS_len {n : Nat} (h : n < 2 ^ 31) :
    SInt.toInt (UInt.toS 32 (UInt.ofNat 64 n)) = (n : Int) := by
  show ((BitVec.ofNat 64 n).setWidth 32).toInt = _
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Int.bmod_def]
  split <;> omega

theorem OtherView.along {p : Ptr} {a v : Agg} (h : OtherView p a) (hb : SameBlock [a] v) :
    OtherView p v := by
  obtain ⟨a', ha, b, o, o', hag, hvg⟩ := hb
  obtain rfl : a' = a := by simpa using ha
  intro b1 o1 b2 o2 h1 h2
  rw [hvg] at h2
  cases h2
  exact h _ _ _ _ h1 hag

theorem OtherView.at {p r : Ptr} {v : Agg} (h : OtherView p v) (hv : Agg.get Ptr v 0 = .ok r) :
    OtherBlock p r := fun _ _ _ _ h1 h2 => h _ _ _ _ h1 (h2 ▸ hv)

theorem OtherBlock.offset {b : Nat} {o o' : Int} {r : Ptr} (h : OtherBlock (.obj b o) r) :
    OtherBlock (.obj b o') r := by
  intro b1 o1 b2 o2 h1 h2
  cases h1
  exact h _ _ _ _ rfl h2

theorem i32_is_zero (a : I32) : (a == (0 : I32)) = true ↔ i32 a = 0#i32 := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl
    rfl
  · intro h
    have h1 : a.bv = (0#i32 : Aeneas.Std.I32).bv := congrArg Aeneas.Std.IScalar.bv h
    exact congrArg SInt.mk h1

theorem i64_is_pos (a : I64) : decide (a > SInt.toS 64 (0 : I32)) = true ↔ i64 a > 0#i64 := by
  rw [decide_eq_true_iff]
  exact Iff.rfl

/-- `%.*s` of a view of the memory, with its length. -/
theorem spelled_view {m : Mem} {rank ty : String} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    {f : List Aeneas.Std.U8} {a : List VArg} {t : List Aeneas.Std.U8} (h : s.length < 2 ^ 31)
    (hr : Region m p s.val) (ht : Contract.Spelled m f a t) :
    Contract.Spelled m (37#u8 :: 46#u8 :: 42#u8 :: 115#u8 :: f)
      (.sint rank (UInt.toS 32 (UInt.ofNat 64 s.length)) :: .ptr ty p :: a)
      (cut s.val s.length ++ t) := by
  have he := toS_len h
  have h1 := Contract.Spelled.prec (rank := rank) (ty := ty) (m := m)
    (n := UInt.toS 32 (UInt.ofNat 64 s.length)) (p := p) (bs := s.val) (by rw [he]; omega)
    (by rw [he]; exact Nat.le_refl _) hr ht
  rwa [he] at h1

/-- A static string is in another block than an allocation or a local. -/
theorem NotStatic.other_cstr {init : Achates.M Unit} {m : Mem} {q p : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : NotStatic init q) (hs : StaticsReady init m)
    (hc : ∀ m, StaticsReady init m → IsCStr m p s) : OtherBlock q p := by
  obtain ⟨m0, h0, -⟩ := hs
  obtain ⟨b, o, blk, rfl, hb, -⟩ := hc m0 ⟨m0, h0, Nat.le_refl _, fun i hi =>
    Array.getElem?_eq_getElem hi⟩
  rintro b1 o1 b2 o2 rfl h2
  cases h2
  have := h m0 h0 _ _ rfl
  have := (Array.getElem?_eq_some_iff.mp hb).1
  omega

end Equiv
