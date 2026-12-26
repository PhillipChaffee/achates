import Equiv.ReadSub
import Equiv.NumberErrno
import Equiv.CStrMoved
import Equiv.FloatBits

/-!
# The reader of a value: its scalars, its numbers, its calls

`json.c`'s `json_parse` reads one value of a text. It has two locals for
the ends of a number, and returns what the reader of a string or of a
list returns, or writes a node of one scalar, or nothing.

* `Two`: where it stands after its two locals were made.
* `Two.fail`, `Two.scalar`, `Two.bare`, `Two.back`: its returns.
* `At.word`: the text at the cursor against a literal (`strncmp`).
* `Nums`: where it stands while it reads a number.
-/

namespace Equiv.Read
open Achates Equiv.Tree

/-! ## The depth -/

/-- One off the least `int` is undefined in C. -/
theorem depth_min {d : I32} (h : d.toInt = -2 ^ 31) :
    ∃ e, SInt.sub d 1 = .error e ∧ Undefined e := by
  have h1 : SInt.toInt (1 : I32) = 1 := by decide
  unfold SInt.sub SInt.checked
  rw [h1, h, if_neg (by decide)]
  exact ⟨_, rfl, trivial⟩

theorem depth_sub {d : I32} (h : d.toInt ≠ -2 ^ 31) :
    ∃ e : I32, SInt.sub d 1 = .ok e ∧
      Aeneas.Std.core.num.I32.wrapping_sub (i32 d) 1#i32 = i32 e ∧ e.toInt = d.toInt - 1 := by
  have h1 : SInt.toInt (1 : I32) = 1 := by decide
  have hb : -2 ^ 31 ≤ d.toInt ∧ d.toInt < 2 ^ 31 := by
    have h2 := BitVec.le_toInt d.bv
    have h3 := BitVec.toInt_lt (x := d.bv)
    exact ⟨h2, h3⟩
  refine ⟨SInt.ofInt 32 (d.toInt - 1), ?_, ?_, ?_⟩
  · unfold SInt.sub SInt.checked
    rw [h1, if_pos ⟨by omega, by simp only [Nat.reduceSub, Int.reducePow]; omega⟩]
    rfl
  · apply Aeneas.Std.IScalar.eq_of_val_eq
    rw [Aeneas.Std.core.num.I32.wrapping_sub_val_eq]
    show Int.bmod (d.toInt - 1) _ = (BitVec.ofInt 32 (d.toInt - 1)).toInt
    rw [BitVec.toInt_ofInt]
  · show (BitVec.ofInt 32 _).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ## Where it stands -/

section
variable {m M M' : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int} {b : Nat}
  {o : Int} {s : List Aeneas.Std.U8} {pos : Nat} {bd : Nat} {od : Int}

/-- One member of the node written: the tag. -/
theorem At.put_tag (h : At m M rs ks bs os b o s pos) (hd : AccessOk M bd od 16 8 true)
    (hr : ((Ptr.obj bd od, 16) : Ptr × Nat) ∈ rs ∨ m.blocks.size ≤ bd)
    (hs : ApartAt (.obj bd od) 16 (.obj bs os) 8)
    (ht : ApartAt (.obj bd od) 16 (.obj b o) (s.length + 1)) (t : U32) :
    (Ptr.add (.obj bd od) 1 8).run M = .ok (.obj bd (od + 8), M) ∧
    ∃ M1, (Mem.store (.obj bd (od + 8)) t).run M = .ok ((), M1) ∧
        At m M1 rs ks bs os b o s pos ∧ FieldIs M1 (.obj bd od) 8 U32 t ∧
        AccessOk M1 bd od 16 8 true := by
  have h4 : (CVal.encode t).size = 4 := CStr.size_encode_uint _
  have hadd : AddOk M bd od 1 8 := addOk_slot hd (by decide) (by decide)
  have hacc : AccessOk M bd (od + 8) 4 4 true := by
    unfold AccessOk at hd ⊢
    split at hd
    · obtain ⟨h1, h2, h3, h5, h6⟩ := hd
      refine ⟨h1, by omega, by omega, h5, .inr ?_⟩
      rcases h6 with h6 | h6 <;> omega
    · exact hd.elim
  refine ⟨by rw [s_add hadd]; simp, wr M bd (od + 8) (CVal.encode t), ?_, ?_, ?_, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h4]
    exact hacc
  · exact h.wr_slot hr hs ht (by omega) (by rw [h4]; omega)
  · exact fieldIs_wr_encode hd rfl rfl (by decide) (by decide) (by decide)
      (CStr.size_encode_uint _) (Loop.decode_encode_uint (by decide) t)
  · exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr hd

/-- The other: the value `x`, whose bytes are those of `y`, and the tag
stays. -/
theorem At.put_low {α β : Type} [CVal α] [CVal β] (h : At m M rs ks bs os b o s pos)
    (hd : AccessOk M bd od 16 8 true)
    (hr : ((Ptr.obj bd od, 16) : Ptr × Nat) ∈ rs ∨ m.blocks.size ≤ bd)
    (hs : ApartAt (.obj bd od) 16 (.obj bs os) 8)
    (ht : ApartAt (.obj bd od) 16 (.obj b o) (s.length + 1)) {t : U32}
    (h8 : FieldIs M (.obj bd od) 8 U32 t) (x : α) (y : β) (hn : CVal.noBytes x = none)
    (he : CVal.encode x = CVal.encode y) (hsz : (CVal.encode y).size = CVal.size β)
    (hal : CVal.align α = CVal.align β ∧ CVal.align β = CVal.size β ∧
      (CVal.size β = 4 ∨ CVal.size β = 8))
    (hdec : CVal.decode (α := β) (CVal.encode y) = .ok y) :
    ∃ M1, (Mem.store (.obj bd od) x).run M = .ok ((), M1) ∧
        At m M1 rs ks bs os b o s pos ∧ FieldIs M1 (.obj bd od) 8 U32 t ∧
        FieldIs M1 (.obj bd od) 0 β y ∧ AccessOk M1 bd od 16 8 true := by
  obtain ⟨h1, h2, h3⟩ := hal
  have hacc : AccessOk M bd od (CVal.encode x).size (CVal.align α) true := by
    rw [he, hsz, h1, h2]
    unfold AccessOk at hd ⊢
    split at hd
    · obtain ⟨h1, h2, h4, h5, h6⟩ := hd
      refine ⟨h1, by omega, by omega, h5, .inr ?_⟩
      rcases h3 with h3 | h3 <;> rw [h3] <;> rcases h6 with h6 | h6 <;> omega
    · exact hd.elim
  refine ⟨wr M bd od (CVal.encode x), ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_store_if _ _ _ _ hn, ite_eq_left hacc]
  · exact h.wr_slot hr hs ht (Int.le_refl _) (by rw [he, hsz]; omega)
  · exact fieldIs_wr_apart h8 (.inr (.inr (by rw [he, hsz]; omega)))
  · rw [he]
    refine fieldIs_wr_encode hd rfl (by omega) (Int.le_refl _) (by omega) (.inr ⟨by decide, ?_, ?_⟩)
      hsz hdec
    · rw [h2]; rcases h3 with h3 | h3 <;> rw [h3]
    · simp
  · exact (accessOk_wr _ _ _ _ _ _ _ _ _).mpr hd

end

/-- A node of one scalar stays: it is its 16 bytes. -/
theorem stays_low {α β : Type} [CVal β] {R : Mem → Ptr → α → Prop} {v : α} {X : Nat → Prop}
    {b : Nat} {o : Int} {k : Nat} {m : Mem} {p : Ptr} {t : U32} {y : β}
    (hal : CVal.align β = CVal.size β ∧ (CVal.size β = 4 ∨ CVal.size β = 8))
    (hR : ∀ m p, FieldIs m p 8 U32 t → FieldIs m p 0 β y → R m p v)
    (h8 : FieldIs m p 8 U32 t) (h0 : FieldIs m p 0 β y) : Stays R 16 8 X b o k m p v := by
  intro m' p' _ hs _
  refine hR m' p' (Tree.fieldIs_same hs h8 (by decide) (by decide) (by decide))
    (Tree.fieldIs_same hs h0 (Int.le_refl _) (by omega) (.inr ⟨?_, by simp⟩))
  rw [hal.1]
  rcases hal.2 with h | h <;> rw [h]

/-- A node that is its tag alone. -/
theorem stays_bare {α : Type} {R : Mem → Ptr → α → Prop} {v : α} {X : Nat → Prop}
    {b : Nat} {o : Int} {k : Nat} {m : Mem} {p : Ptr} {t : U32}
    (hR : ∀ m p, FieldIs m p 8 U32 t → R m p v)
    (h8 : FieldIs m p 8 U32 t) : Stays R 16 8 X b o k m p v := fun m' p' _ hs _ =>
  hR m' p' (Tree.fieldIs_same hs h8 (by decide) (by decide) (by decide))

/-! ## The returns -/

section
variable {m M M' : Mem} {bs bd : Nat} {os od : Int} {b : Nat} {o : Int}
  {s : Aeneas.Std.Slice Aeneas.Std.U8} {es : List (Ptr × Nat)} {pz pu : Aeneas.Std.Usize}

/-- Where the reader of a value stands, its two locals made and the text
as it was. -/
structure Two (m : Mem) (bs : Nat) (os : Int) (bd : Nat) (od : Int) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (es : List (Ptr × Nat)) (M : Mem) (p0 p : Nat) : Prop where
  at_ : At m M ((.obj bs os, 8) :: (.obj bd od, 16) :: (.obj b o, s.length) :: es)
    [m.blocks.size + 1, m.blocks.size] bs os b o s.val p
  from_ : p0 ≤ p
  node : AccessOk m bd od 16 8 true
  dst_src : ApartAt (.obj bd od) 16 (.obj bs os) 8
  dst_text : ApartAt (.obj bd od) 16 (.obj b o) (s.length + 1)
  bs_lt : bs < m.blocks.size
  b_lt : b < m.blocks.size
  one : AccessOk M m.blocks.size 0 8 8 true
  two : AccessOk M (m.blocks.size + 1) 0 8 8 true

theorem Two.ends (h : Two m bs os bd od b o s es M pz.val pu.val) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0]).run M = .ok ((), M') ∧
      At m M' ((.obj bs os, 8) :: (.obj bd od, 16) :: (.obj b o, s.length) :: es) [] bs os b o s.val
        pu.val ∧
      ∀ i, i ≠ m.blocks.size → i ≠ m.blocks.size + 1 → M'.blocks[i]? = M.blocks[i]? := by
  have h1 := h.bs_lt
  have h2 := h.b_lt
  exact h.at_.ends_two (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- After `eat_ws (src)`. -/
theorem Two.eaten (h : Two m bs os bd od b o s es M pz.val pu.val)
    (hU : UnchangedIn M M' [(.obj bs os, 8)]) {pos' : Nat}
    (hF : FieldIs M' (.obj bs os) 0 Ptr (.obj b (o + (pos' : Int)))) (h1 : pu.val ≤ pos')
    (h2 : pos' ≤ s.length) : Two m bs os bd od b o s es M' pz.val pos' :=
  ⟨h.at_.eaten hU hF h2, Nat.le_trans h.from_ h1, h.node, h.dst_src, h.dst_text, h.bs_lt, h.b_lt,
    (grownBy_of_unchangedIn hU).access h.one, (grownBy_of_unchangedIn hU).access h.two⟩

/-- The return of -1. -/
theorem Two.fail {α : Type} (R : Mem → Ptr → α → Prop) (v : α)
    (h : Two m bs os bd od b o s es M pz.val pu.val) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0]).run M = .ok ((), M') ∧
      Gives R 16 8 m (.obj bd od) (.obj bs os) b o s pz es (SInt.ofInt 32 (-1)) M'
        ((-1)#i32, v, s, pu) := by
  obtain ⟨M', h1, h2, -⟩ := h.ends
  exact ⟨M', h1, h2.gives_none rfl h.from_ rfl⟩

/-- The return of 0, for a node of its tag alone. -/
theorem Two.bare {α : Type} {R : Mem → Ptr → α → Prop} {v : α} (t : U32)
    (h : Two m bs os bd od b o s es M pz.val pu.val)
    (hR : ∀ m p, FieldIs m p 8 U32 t → R m p v) :
    (Ptr.add (.obj bd od) 1 8).run M = .ok (.obj bd (od + 8), M) ∧
    ∃ M1, (Mem.store (.obj bd (od + 8)) t).run M = .ok ((), M1) ∧
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0]).run M1 = .ok ((), M') ∧
      Gives R 16 8 m (.obj bd od) (.obj bs os) b o s pz es 0 M' (0#i32, v, s, pu) := by
  have hlt := accessOk_lt h.node
  obtain ⟨h1, M1, h2, hA, h8, hd⟩ := h.at_.put_tag (h.at_.grown.access h.node)
    (.inl (.tail _ (.head _))) h.dst_src h.dst_text t
  obtain ⟨M', h3, hA', hk⟩ := hA.ends_two (Nat.le_refl _) (by omega)
    ⟨by have := h.bs_lt; omega, by have := h.bs_lt; omega⟩
    ⟨by have := h.b_lt; omega, by have := h.b_lt; omega⟩
  have hkd := hk bd (by omega) (by omega)
  exact ⟨h1, M1, h2, M', h3, hA'.gives ((accessOk_local hkd _ _ _ _).mpr hd) rfl h.from_ rfl
    (stays_bare hR (Tree.fieldIs_local hkd h8))⟩

/-- The return of 0, for a node of one scalar. -/
theorem Two.scalar {α β γ : Type} [CVal β] [CVal γ] {R : Mem → Ptr → α → Prop} {v : α} (t : U32)
    (h : Two m bs os bd od b o s es M pz.val pu.val) (x : β) (y : γ)
    (hn : CVal.noBytes x = none) (he : CVal.encode x = CVal.encode y)
    (hsz : (CVal.encode y).size = CVal.size γ)
    (hal : CVal.align β = CVal.align γ ∧ CVal.align γ = CVal.size γ ∧
      (CVal.size γ = 4 ∨ CVal.size γ = 8))
    (hdec : CVal.decode (α := γ) (CVal.encode y) = .ok y)
    (hR : ∀ m p, FieldIs m p 8 U32 t → FieldIs m p 0 γ y → R m p v) :
    (Ptr.add (.obj bd od) 1 8).run M = .ok (.obj bd (od + 8), M) ∧
    ∃ M1, (Mem.store (.obj bd (od + 8)) t).run M = .ok ((), M1) ∧
    ∃ M2, (Mem.store (.obj bd od) x).run M1 = .ok ((), M2) ∧
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0]).run M2 = .ok ((), M') ∧
      Gives R 16 8 m (.obj bd od) (.obj bs os) b o s pz es 0 M' (0#i32, v, s, pu) := by
  have hlt := accessOk_lt h.node
  obtain ⟨h1, M1, h2, hA, h8, hd⟩ := h.at_.put_tag (h.at_.grown.access h.node)
    (.inl (.tail _ (.head _))) h.dst_src h.dst_text t
  obtain ⟨M2, h3, hA2, h82, h0, hd2⟩ := hA.put_low hd (.inl (.tail _ (.head _))) h.dst_src
    h.dst_text h8 x y hn he hsz hal hdec
  obtain ⟨M', h4, hA', hk⟩ := hA2.ends_two (Nat.le_refl _) (by omega)
    ⟨by have := h.bs_lt; omega, by have := h.bs_lt; omega⟩
    ⟨by have := h.b_lt; omega, by have := h.b_lt; omega⟩
  have hkd := hk bd (by omega) (by omega)
  exact ⟨h1, M1, h2, M2, h3, M', h4, hA'.gives ((accessOk_local hkd _ _ _ _).mpr hd2) rfl h.from_
      rfl
    (stays_low hal.2 hR (Tree.fieldIs_local hkd h82) (Tree.fieldIs_local hkd h0))⟩

/-- The next reader is ready, for the same node. -/
theorem Two.ready {init : Achates.M Unit} {ctx : Ptr} (h : Two m bs os bd od b o s es M pz.val
    pu.val)
    (h0 : Ready init m ctx (.obj bd od) (.obj bs os) b o s pz) (hk : Keeps init)
    (hr : ∀ r ∈ es, NotStatic init r.1) :
    Ready init M ctx (.obj bd od) (.obj bs os) b o s pu :=
  { statics := h.at_.grown.statics h0.statics hk fun r hr' => by
      simp only [List.mem_cons] at hr'
      rcases hr' with rfl | rfl | rfl | hr'
      · exact h0.slot_heap
      · exact h0.dst_heap
      · exact h0.text_heap
      · exact hr r hr'
    parent := h.at_.grown.parent h0.parent
    node := ⟨bd, od, rfl, h.at_.grown.access h.node⟩
    dst_heap := h0.dst_heap
    slot := ⟨bs, os, rfl, h.at_.room.src⟩
    slot_heap := h0.slot_heap
    cursor := h.at_.src
    text := ⟨b, o, rfl, h.at_.room.text⟩
    text_heap := h0.text_heap
    str := h.at_.text
    le := h.at_.le
    small := h0.small
    apart := h0.apart
    dst_src := h0.dst_src
    dst_text := h0.dst_text }

theorem Two.errno {init : Achates.M Unit} {e : Ptr} (h : Two m bs os bd od b o s es M pz.val pu.val)
    (h0 : ErrnoAt init e m (.obj bd od) (.obj bs os) b o s.length) :
    ErrnoAt init e M (.obj bd od) (.obj bs os) b o s.length := by
  obtain ⟨be, oe, rfl, ha⟩ := h0.room
  exact { h0 with room := ⟨be, oe, rfl, h.at_.grown.access ha⟩ }

theorem Gives.weaken {α : Type} {R R' : Mem → Ptr → α → Prop} {n al : Nat} {dst src : Ptr}
    {p : Aeneas.Std.Usize} {r : I32}
    {y : Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize}
    (h : Gives R n al m dst src b o s p es r M y) (hR : ∀ m p v, R m p v → R' m p v) :
    Gives R' n al m dst src b o s p es r M y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hr =>
    ⟨hR _ _ _ (h10 hr).1, fun m' p' a b c => hR _ _ _ ((h10 hr).2 m' p' a b c)⟩⟩

/-- The return of what the next reader returned. -/
theorem Two.back {α : Type} {R : Mem → Ptr → α → Prop} {es' : List (Ptr × Nat)}
    (h : Two m bs os bd od b o s es M pz.val pu.val) (hes : ∀ r ∈ es', r ∈ es) {r : I32}
    {y : Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize}
    (hG : Gives R 16 8 M (.obj bd od) (.obj bs os) b o s pu es' r M' y) :
    ∃ M2, (Mem.popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0]).run M' = .ok ((), M2) ∧
      Gives R 16 8 m (.obj bd od) (.obj bs os) b o s pz es r M2 y := by
  have hlt := accessOk_lt h.node
  have hbs := h.bs_lt
  have hb := h.b_lt
  have hMs := accessOk_lt h.two
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hG
  have hl : y.2.2.1.val.length = s.val.length := h6
  have hle : y.2.2.2.val ≤ y.2.2.1.val.length := by rw [hl]; exact h8
  have hA := h.at_.call h3 (fun i j _ ha r hr => by
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact ha _ (.head _)
    · exact ha _ (.tail _ (.head _))
    · exact ha _ (.tail _ (.tail _ (.head _)))
    · exact ha r (.tail _ (.tail _ (.tail _ (hes r hr))))) h4 h5 h6 hle
  obtain ⟨M2, h11, hA2, hk⟩ := hA.ends_two (Nat.le_refl _) (by omega)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  refine ⟨M2, h11, h1, h2, hA2.grown, hA2.src, hA2.text, h6, Nat.le_trans h.from_ h7, h8, ?_, ?_⟩
  · have h12 := congrArg (List.take pz.val) h9
    rwa [List.take_take, List.take_take, Nat.min_eq_left h.from_] at h12
  · intro hr
    have hS := (h10 hr).2
    have hd : AccessOk M2 bd od 16 8 true := hA2.grown.access h.node
    have hkd := hk bd (by omega) (by omega)
    have hsb : Tree.SameBytes 16 8 M' (.obj bd od) M2 (.obj bd od) := by
      have hd' := (accessOk_local hkd _ _ _ _).mp hd
      unfold AccessOk at hd'
      split at hd'
      · rename_i blk hblk
        obtain ⟨a1, a2, a3, -, a5⟩ := hd'
        have : od.toNat % 8 = 0 ∧ blk.align % 8 = 0 := by rcases a5 with a5 | a5 <;> omega
        exact ⟨bd, od, blk, bd, od, blk, rfl, hblk, a2, a3, rfl, hkd.trans hblk, a1, a2, a3, this.1,
          this.2, fun _ _ => rfl⟩
      · exact hd'.elim
    have ht := text_same hA.text hA2.text rfl hle hle
    have hS2 : Stays R 16 8 (fun j => j < m.blocks.size) b o y.2.2.2.val M2 (.obj bd od) y.2.1 :=
      hS.step (fun i blk hi hb => ⟨blk, by rw [hk i (by omega) (by omega)]; exact hb, rfl⟩) hsb ht
        (Nat.le_refl _) (fun i _ hi => by omega)
    have ht2 : AccessOk M2 b o y.2.2.2.val 1 true := by
      have := hA2.room.text
      unfold AccessOk at this ⊢
      split at this
      · exact ⟨this.1, this.2.1, by omega, this.2.2.2⟩
      · exact this.elim
    exact ⟨hS2.here rfl hd (by decide) ht2, hS2⟩

end

/-! ## The text at the cursor against a literal -/

/-- The first `k` bytes at the cursor are the literal's, or are not. -/
theorem At.word {m M : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int} {b : Nat}
    {o : Int} {s : List Aeneas.Std.U8} {pos : Nat} (h : At m M rs ks bs os b o s pos) {c : Ptr}
    {l : List Aeneas.Std.U8} (hl : Region M c (l ++ [⟨0⟩])) {n : U64} {k : Nat} (hn : n.toNat = k) :
    (Libc.strncmp (.obj b (o + (pos : Int))) c n).run M =
      .ok (Tree.cI32 (Moved.ncmpI (s.drop pos) l k), M) := by
  have h1 := Loop.region_drop h.text pos (by have := h.le; simp; omega)
  rw [List.drop_append_of_le_length h.le] at h1
  rw [← hn]
  exact Moved.run_strncmp h1 hl (fun _ _ => rfl)

theorem word_zero (x : Aeneas.Std.I32) : (Tree.cI32 x == 0) = decide (x = 0#i32) :=
  Moved.cI32_beq_zero x

theorem ncmp_nz (s t : List Aeneas.Std.U8) :
    ∀ k i, Moved.ncmp s t k i = 0 → (∀ j, i ≤ j → j < i + k → Loop.cat t j ≠ 0#u8) →
      ∀ j, i ≤ j → j < i + k → Loop.cat s j ≠ 0#u8 := by
  intro k
  induction k with
  | zero => intro i _ _ j h1 h2; omega
  | succ k ih =>
    intro i h ht j h1 h2
    simp only [Moved.ncmp] at h
    by_cases hd : Loop.cat s i = Loop.cat t i
    · rw [ite_eq_left hd] at h
      have h0 : Loop.cat s i ≠ 0#u8 := by rw [hd]; exact ht i (Nat.le_refl _) (by omega)
      rw [ite_eq_right h0] at h
      by_cases hj : j = i
      · subst hj; exact h0
      · exact ih (i + 1) h (fun j' a b => ht j' (by omega) (by omega)) j (by omega) (by omega)
    · rw [ite_eq_right hd] at h
      exfalso; apply hd
      apply Aeneas.Std.UScalar.eq_of_val_eq
      omega

/-- Where the text at the cursor begins with the literal, it is that long. -/
theorem word_len {s l : List Aeneas.Std.U8} {pos n : Nat} (h : Moved.ncmpI (s.drop pos) l n = 0#i32)
    (hl : ∀ j, 0 ≤ j → j < 0 + n → Loop.cat l j ≠ 0#u8) (hp : pos ≤ s.length) :
    pos + n ≤ s.length := by
  have h0 : Moved.ncmp (s.drop pos) l n 0 = 0 := by
    rw [← Moved.ncmpI_val, h]; rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hp
  have := lt_of_char (ncmp_nz _ _ n 0 h0 hl (n - 1) (Nat.zero_le _) (by omega))
  simp only [List.length_drop] at this
  omega

def wordNull : List Aeneas.Std.U8 := [110#u8, 117#u8, 108#u8, 108#u8]
def wordTrue : List Aeneas.Std.U8 := [116#u8, 114#u8, 117#u8, 101#u8]
def wordFalse : List Aeneas.Std.U8 := [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]

theorem word_nz : (∀ j, 0 ≤ j → j < 0 + 4 → Loop.cat wordNull j ≠ 0#u8) ∧
    (∀ j, 0 ≤ j → j < 0 + 4 → Loop.cat wordTrue j ≠ 0#u8) ∧
    (∀ j, 0 ≤ j → j < 0 + 5 → Loop.cat wordFalse j ≠ 0#u8) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro j _ hj <;> interval_cases j <;> decide

/-- The port's rest of the text from the cursor. -/
theorem port_rest {S : Aeneas.Std.Slice Aeneas.Std.U8} {p : Aeneas.Std.Usize} (h : p.val ≤ S.length)
    :
    ∃ t : Aeneas.Std.Slice Aeneas.Std.U8, t.val = S.val.drop p.val ∧
      Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeFromUsizeSlice Aeneas.Std.U8) S
          { start := Aeneas.Std.core.cmp.impls.OrdUsize.min p (Aeneas.Std.Slice.len S) } = .ok t :=
              by
  have hm : Aeneas.Std.core.cmp.impls.OrdUsize.min p (Aeneas.Std.Slice.len S) = p := by
    unfold Aeneas.Std.core.cmp.impls.OrdUsize.min
    rw [ite_eq_right]
    have : (Aeneas.Std.Slice.len S).val = S.length := Aeneas.Std.Slice.len_val S
    scalar_tac
  rw [hm]
  exact ⟨S.drop p, by simp [Aeneas.Std.Slice.drop], Equiv.index_from_ok S p h⟩

theorem port_strncmp (s t : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) :
    rmpv_misc.clib.strncmp s t n = .ok (Moved.ncmpI s.val t.val n.val) := by
  unfold rmpv_misc.clib.strncmp
  exact Moved.strncmp_loop_val s t n

/-- The port's literals, by the byte at the cursor. -/
theorem port_literal {S : Aeneas.Std.Slice Aeneas.Std.U8} {p : Aeneas.Std.Usize}
    (h : p.val ≤ S.length) (v : rmpv_misc.node.MpvNode) (c : Aeneas.Std.U8) :
    rmpv_misc.json.parse_literal v S p c =
      if c = 110#u8 ∧ Moved.ncmpI (S.val.drop p.val) wordNull 4 = 0#i32 then
        Aeneas.Std.bind (p + 4#usize) fun q => .ok (0#i32, .None, q)
      else if c = 116#u8 ∧ Moved.ncmpI (S.val.drop p.val) wordTrue 4 = 0#i32 then
        Aeneas.Std.bind (p + 4#usize) fun q => .ok (0#i32, .Flag 1#i32, q)
      else if c = 102#u8 ∧ Moved.ncmpI (S.val.drop p.val) wordFalse 5 = 0#i32 then
        Aeneas.Std.bind (p + 5#usize) fun q => .ok (0#i32, .Flag 0#i32, q)
      else .ok ((-1)#i32, v, p) := by
  obtain ⟨t, ht, hi⟩ := port_rest h
  unfold rmpv_misc.json.parse_literal
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok, result_bind_ok, hi, port_strncmp, ht]
  by_cases h1 : c = 110#u8
  · subst h1
    simp only [true_and, if_true, show ¬ (110#u8 : Aeneas.Std.U8) = 116#u8 by decide,
      show ¬ (110#u8 : Aeneas.Std.U8) = 102#u8 by decide, false_and, if_false]
    rfl
  by_cases h2 : c = 116#u8
  · subst h2
    simp only [true_and, if_true, h1, show ¬ (116#u8 : Aeneas.Std.U8) = 102#u8 by decide,
      false_and, if_false]
    rfl
  by_cases h3 : c = 102#u8
  · subst h3
    simp only [true_and, if_true, h1, h2, false_and, if_false]
    rfl
  simp only [h1, h2, h3, false_and, if_false]

/-! ## A number -/

/-- The byte is `-` or a digit's: C's tests and the port's. -/
theorem digit_test (x : Aeneas.Std.U8) :
    (decide (SInt.toS 32 (Loop.cI8 x) ≥ (48 : I32)) && decide (SInt.toS 32 (Loop.cI8 x) ≤
        (57 : I32)))
      = decide (x ≥ 48#u8 ∧ x ≤ 57#u8) := by
  obtain ⟨x⟩ := x
  revert x
  decide

theorem run_live_ge {M : Mem} {b : Nat} {o : Int} {t : List Aeneas.Std.U8} (h : Region M (.obj b o)
    t)
    (x y : Nat) :
    (Ptr.ge (.obj b (o + (x : Int))) (.obj b (o + (y : Int)))).run M = .ok (decide (x ≥ y), M) ∧
    (Ptr.gt (.obj b (o + (x : Int))) (.obj b (o + (y : Int)))).run M = .ok (decide (x > y), M) := by
  obtain ⟨_, _, blk, hp, hb, hl, -⟩ := h
  cases hp
  unfold Ptr.ge Ptr.gt Ptr.cmp
  simp only [StateT.run_bind]
  rw [Equiv.run_live (off := o + x) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [Equiv.run_live (off := o + y) hb hl]
  simp only [Equiv.except_bind_ok, StateT.run_pure, Equiv.except_pure]
  constructor <;> simp <;> rfl

section
variable {m M M' : Mem} {bs bd be : Nat} {os od oe : Int} {b : Nat} {o : Int}
  {s : Aeneas.Std.Slice Aeneas.Std.U8} {p0 p x y : Nat}

/-- The locals of a call are no block of its caller's, and a store to one
of them. -/
theorem Two.store_local (h : Two m bs os bd od b o s [(.obj be oe, 4)] M p0 p) {k : Nat}
    (hk : k = m.blocks.size ∨ k = m.blocks.size + 1) (z : Int) :
    ∃ M', (Mem.store (.obj k 0) (Ptr.obj b z)).run M = .ok ((), M') ∧
      Two m bs os bd od b o s [(.obj be oe, 4)] M' p0 p ∧
      FieldIs M' (.obj k 0) 0 Ptr (.obj b z) ∧ ∀ i, i ≠ k → M'.blocks[i]? = M.blocks[i]? := by
  have hbs := h.bs_lt
  have hb := h.b_lt
  have h8 : (CVal.encode (Ptr.obj b z)).size = 8 := CStr.size_encode_ptr _
  have ha : AccessOk M k 0 8 8 true := by rcases hk with rfl | rfl; exacts [h.one, h.two]
  have hw : ∀ {i : Nat} {j : Int} {n al : Nat}, AccessOk M i j n al true →
      AccessOk (wr M k 0 (CVal.encode (Ptr.obj b z))) i j n al true := fun ha =>
    (accessOk_wr _ _ _ _ _ _ _ _ _).mpr ha
  refine ⟨wr M k 0 (CVal.encode (Ptr.obj b z)), ?_, ⟨?_, h.from_, h.node, h.dst_src, h.dst_text,
    hbs, hb, hw h.one, hw h.two⟩, ?_, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h8]
    exact ha
  · exact h.at_.wr_slot (n := 8) (od := 0) (.inr (by omega)) (.inl (by omega)) (.inl (by omega))
      (Int.le_refl _) (by rw [h8])
  · exact fieldIs_wr_encode ha rfl (Int.add_zero _).symm (Int.le_refl _) (by decide) (by decide)
      (CStr.size_encode_ptr _) (CStr.decode_encode_obj b z)
  · intro i hi
    rw [wr_getElem?, ite_eq_right (fun h => hi h.2.symm)]

/-- Where the reader of a value stands while it reads a number: the ends
of the number read as an integer and as a float are `x` and `y` bytes
past the cursor, and `errno`'s word at `e` may be written. -/
structure Nums (m : Mem) (bs : Nat) (os : Int) (bd : Nat) (od : Int) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (be : Nat) (oe : Int) (M : Mem) (p0 p x y : Nat) :
    Prop where
  two : Two m bs os bd od b o s [(.obj be oe, 4)] M p0 p
  word : AccessOk m be oe 4 4 true
  e_src : ApartAt (.obj be oe) 4 (.obj bs os) 8
  e_text : ApartAt (.obj be oe) 4 (.obj b o) (s.length + 1)
  int : FieldIs M (.obj m.blocks.size 0) 0 Ptr (.obj b (o + ((p + x : Nat) : Int)))
  flt : FieldIs M (.obj (m.blocks.size + 1) 0) 0 Ptr (.obj b (o + ((p + y : Nat) : Int)))

/-- The two ends set to the cursor. -/
theorem Two.nums (h : Two m bs os bd od b o s [(.obj be oe, 4)] M p0 p)
    (hw : AccessOk m be oe 4 4 true) (hs : ApartAt (.obj be oe) 4 (.obj bs os) 8)
    (ht : ApartAt (.obj be oe) 4 (.obj b o) (s.length + 1)) :
    ∃ M1, (Mem.store (.obj m.blocks.size 0) (Ptr.obj b (o + (p : Int)))).run M = .ok ((), M1) ∧
      (Mem.load Ptr (.obj bs os)).run M1 = .ok (.obj b (o + (p : Int)), M1) ∧
      ∃ M2, (Mem.store (.obj (m.blocks.size + 1) 0) (Ptr.obj b (o + (p : Int)))).run M1 =
          .ok ((), M2) ∧ Nums m bs os bd od b o s be oe M2 p0 p 0 0 := by
  obtain ⟨M1, h1, h2, h3, -⟩ := h.store_local (.inl rfl) (o + (p : Int))
  obtain ⟨M2, h4, h5, h6, h7⟩ := h2.store_local (.inr rfl) (o + (p : Int))
  exact ⟨M1, h1, h2.at_.load, M2, h4, h5, hw, hs, ht,
    Tree.fieldIs_local (h7 _ (by omega)) h3, h6⟩

/-- An end set back to the cursor. -/
theorem Nums.back_int (h : Nums m bs os bd od b o s be oe M p0 p x y) :
    ∃ M1, (Mem.store (.obj m.blocks.size 0) (Ptr.obj b (o + (p : Int)))).run M = .ok ((), M1) ∧
      Nums m bs os bd od b o s be oe M1 p0 p (0#usize : Aeneas.Std.Usize).val y := by
  obtain ⟨M1, h1, h2, h3, h4⟩ := h.two.store_local (.inl rfl) (o + (p : Int))
  exact ⟨M1, h1, h2, h.word, h.e_src, h.e_text, h3, Tree.fieldIs_local (h4 _ (by omega)) h.flt⟩

theorem Nums.back_flt (h : Nums m bs os bd od b o s be oe M p0 p x y) :
    ∃ M1, (Mem.store (.obj (m.blocks.size + 1) 0) (Ptr.obj b (o + (p : Int)))).run M =
        .ok ((), M1) ∧ Nums m bs os bd od b o s be oe M1 p0 p x (0#usize : Aeneas.Std.Usize).val :=
            by
  obtain ⟨M1, h1, h2, h3, h4⟩ := h.two.store_local (.inr rfl) (o + (p : Int))
  exact ⟨M1, h1, h2, h.word, h.e_src, h.e_text, Tree.fieldIs_local (h4 _ (by omega)) h.int, h3⟩

/-- After a call that wrote `errno` and at most the two ends. -/
theorem Two.after (h : Two m bs os bd od b o s [(.obj be oe, 4)] M p0 p) {rs : List (Ptr × Nat)}
    (hU : UnchangedIn M M' rs)
    (hs : ApartAt (.obj be oe) 4 (.obj bs os) 8)
    (ht : ApartAt (.obj be oe) 4 (.obj b o) (s.length + 1))
    (hr : ∀ r ∈ rs, r = (.obj be oe, 4) ∨ ∃ k, m.blocks.size ≤ k ∧ r.1 = .obj k 0) :
    Two m bs os bd od b o s [(.obj be oe, 4)] M' p0 p := by
  have hg := grownBy_of_unchangedIn hU
  have hbs := h.bs_lt
  have hb := h.b_lt
  refine ⟨h.at_.call hg (fun i j hi ha r hr' => ?_) (hg.field h.at_.src fun r hr' => ?_)
    (hg.region h.at_.text fun r hr' => ?_) rfl h.at_.le, h.from_, h.node, h.dst_src, h.dst_text,
    hbs, hb, hg.access h.one, hg.access h.two⟩
  · rcases hr r hr' with rfl | ⟨k, hk, he⟩
    · exact ha _ (.tail _ (.tail _ (.tail _ (.head _))))
    · rw [he]; exact .inl (by omega)
  · rcases hr r hr' with rfl | ⟨k, hk, he⟩
    · simp only [ApartAt, Int.add_zero] at hs ⊢
      have : CVal.size Ptr = 8 := rfl
      omega
    · rw [he]; exact .inl (by omega)
  · rcases hr r hr' with rfl | ⟨k, hk, he⟩
    · simp only [ApartAt, List.length_append, List.length_singleton] at ht ⊢
      simp only [Aeneas.Std.Slice.length] at ht
      omega
    · rw [he]; exact .inl (by omega)

theorem Nums.lt (h : Nums m bs os bd od b o s be oe M p0 p x y) : be < m.blocks.size :=
  accessOk_lt h.word

/-- After `__errno_location ()`. -/
theorem Nums.calm (h : Nums m bs os bd od b o s be oe M p0 p x y)
    (hU : UnchangedIn M M' [(.obj be oe, 4)]) : Nums m bs os bd od b o s be oe M' p0 p x y := by
  have hlt := h.lt
  have hg := grownBy_of_unchangedIn hU
  refine ⟨h.two.after hU h.e_src h.e_text fun r hr => .inl (List.mem_singleton.mp hr), h.word,
    h.e_src, h.e_text, hg.field h.int ?_, hg.field h.flt ?_⟩ <;>
  · intro r hr
    rw [List.mem_singleton.mp hr]
    exact .inl (by omega)

/-- `errno = 0`. -/
theorem Nums.zero (h : Nums m bs os bd od b o s be oe M p0 p x y) :
    ∃ M1, (Mem.store (.obj be oe) (0 : I32)).run M = .ok ((), M1) ∧
      Nums m bs os bd od b o s be oe M1 p0 p x y ∧ FieldIs M1 (.obj be oe) 0 I32 0 := by
  have hlt := h.lt
  have ha := h.two.at_.grown.access h.word
  have h4 : (CVal.encode (0 : I32)).size = 4 := CStr.size_encode_sint _
  have hU : UnchangedIn M (wr M be oe (CVal.encode (0 : I32))) [(.obj be oe, 4)] :=
    unchangedIn_wr (unchangedIn_refl _ _) (.head _) (Int.le_refl _) (by rw [h4])
  refine ⟨_, ?_, h.calm hU, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, ite_eq_left]
    rw [h4]
    exact ha
  · exact fieldIs_wr_encode ha rfl (Int.add_zero _).symm (Int.le_refl _) (by decide) (by decide)
      (CStr.size_encode_sint _) (Loop.decode_encode_sint (by decide) _)

/-- After `strtoll (*src, &nsrci, ..)` and `__errno_location ()`. -/
theorem Nums.read_int (h : Nums m bs os bd od b o s be oe M p0 p x y)
    (hU : UnchangedIn M M' [(.obj m.blocks.size 0, 8), (.obj be oe, 4)]) {c : Nat}
    (hF : FieldIs M' (.obj m.blocks.size 0) 0 Ptr (.obj b (o + (p : Int) + (c : Int)))) :
    Nums m bs os bd od b o s be oe M' p0 p c y := by
  have hlt := h.lt
  have hg := grownBy_of_unchangedIn hU
  refine ⟨h.two.after hU h.e_src h.e_text fun r hr => ?_, h.word,
    h.e_src, h.e_text, ?_, hg.field h.flt fun r hr => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr ⟨_, Nat.le_refl _, rfl⟩
    · exact .inl rfl
  · rw [Nat.cast_add, ← Int.add_assoc]; exact hF
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (by omega)
    · exact .inl (by omega)

/-- After `strtod (*src, &nsrcf)` and `__errno_location ()`. -/
theorem Nums.read_flt (h : Nums m bs os bd od b o s be oe M p0 p x y)
    (hU : UnchangedIn M M' [(.obj (m.blocks.size + 1) 0, 8), (.obj be oe, 4)]) {c : Nat}
    (hF : FieldIs M' (.obj (m.blocks.size + 1) 0) 0 Ptr (.obj b (o + (p : Int) + (c : Int)))) :
    Nums m bs os bd od b o s be oe M' p0 p x c := by
  have hlt := h.lt
  have hg := grownBy_of_unchangedIn hU
  refine ⟨h.two.after hU h.e_src h.e_text fun r hr => ?_, h.word,
    h.e_src, h.e_text, hg.field h.int fun r hr => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr ⟨_, Nat.le_succ _, rfl⟩
    · exact .inl rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (by omega)
    · exact .inl (by omega)
  · rw [Nat.cast_add, ← Int.add_assoc]; exact hF

/-- What the contract of a number's call needs of a local for its end. -/
theorem Nums.ready (h : Nums m bs os bd od b o s be oe M p0 p x y)
    {t : Aeneas.Std.Slice Aeneas.Std.U8} (ht : t.val = s.val.drop p) {k : Nat}
    (hk : k = m.blocks.size ∨ k = m.blocks.size + 1) :
    IsCStr M (.obj b (o + (p : Int))) t ∧ Host.Writable M (.obj k 0) 8 8 ∧
      Host.Writable M (.obj be oe) 4 4 ∧ ApartAt (.obj k 0) 8 (.obj be oe) 4 ∧
      ApartAt (.obj k 0) 8 (.obj b (o + (p : Int))) (t.length + 1) ∧
      ApartAt (.obj be oe) 4 (.obj b (o + (p : Int))) (t.length + 1) ∧
      p + t.length = s.length := by
  have hlt := h.lt
  have hb := h.two.b_lt
  have hle := h.two.at_.le
  have hl : p + t.length = s.length := by
    simp only [Aeneas.Std.Slice.length, ht, List.length_drop]
    omega
  refine ⟨?_, ⟨k, 0, rfl, by rcases hk with rfl | rfl; exacts [h.two.one, h.two.two]⟩,
    ⟨be, oe, rfl, h.two.at_.grown.access h.word⟩, .inl (by omega), .inl (by omega), ?_, hl⟩
  · have h1 := Loop.region_drop h.two.at_.text p (by simp; omega)
    rw [List.drop_append_of_le_length hle, ← ht] at h1
    exact h1
  · have := h.e_text
    simp only [ApartAt] at this ⊢
    omega

/-- The cursor moved past the number. -/
theorem Two.move (h : Two m bs os bd od b o s [(.obj be oe, 4)] M p0 p) {c : Nat}
    (hc : p + c ≤ s.length) :
    ∃ M1, (Mem.store (.obj bs os) (Ptr.obj b (o + ((p + c : Nat) : Int)))).run M = .ok ((), M1) ∧
      Two m bs os bd od b o s [(.obj be oe, 4)] M1 p0 (p + c) := by
  obtain ⟨M1, h1, h2, rfl⟩ := h.at_.move (k := p + c) hc
  exact ⟨_, h1, h2, by have := h.from_; omega, h.node, h.dst_src, h.dst_text, h.bs_lt, h.b_lt,
    (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.one, (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.two⟩

end

/-- A run that ends with a call whose theorem is known. -/
theorem _root_.Equiv.Sim.last {α γ : Type} {Q : α → Mem → Aeneas.Std.Result γ → Prop}
    {R : α → Mem → γ → Prop}
    {c : Nat → Achates.M α} {m : Mem} {r : Aeneas.Std.Result γ} (h : Equal R c m r)
        (hc : FuelMono c)
    (hk : ∀ a m' y, R a m' y → Q a m' (.ok y)) : Sim Q c m r := by
  have := Sim.call_end (P := Q) (k := fun _ a => pure a) h hc rfl
    fun a m' y _ hy => Sim.leaf (hk a m' y hy)
  simpa only [bind_pure] using this

/-! ## A `double` stored -/

open Float.Model Float.Model.UnpackedFloat in
theorem nan_of_finite {u : UnpackedFloat} (h : u.isFinite = true) : u.isNaN = false := by
  cases u <;> first | rfl | cases h

open Float.Model Float.Model.UnpackedFloat in
theorem finite_store (x : Aeneas.Std.U64)
    (h : (Float.ofBits (UInt64.ofNat x.val)).isFinite = true) :
    CVal.noBytes (Float.ofBits (UInt64.ofNat x.val)) = none ∧
      CVal.encode (Float.ofBits (UInt64.ofNat x.val)) = CVal.encode (⟨x.bv⟩ : U64) := by
  have hn : (Float.ofBits (UInt64.ofNat x.val)).isNaN = false := nan_of_finite h
  have hb : ¬ FloatBits.IsNaN (UInt64.ofNat x.val).toBitVec := by
    intro hc
    have := FloatBits.isFinite_ofBits (UInt64.ofNat x.val)
    rw [h, decide_eq_true hc.1] at this
    cases this
  constructor
  · show (if (Float.ofBits (UInt64.ofNat x.val)).isNaN = true then _ else none) = none
    rw [hn]
    rfl
  · show leBytes 8 (Float.ofBits (UInt64.ofNat x.val)).toBits.toNat = leBytes 8 x.bv.toNat
    rw [FloatBits.toBits_ofBits hb]
    congr 1
    exact FloatBits.ofNat_bits x

theorem toS_self (x : I64) : SInt.toS 64 x = x := by
  show (⟨BitVec.ofInt 64 x.bv.toInt⟩ : I64) = x
  rw [BitVec.ofInt_toInt]

end Equiv.Read
