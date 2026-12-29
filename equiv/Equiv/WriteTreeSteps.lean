import Equiv.SimWriteTree
import Equiv.FloatBits
import Equiv.SimTactic

/-!
# The steps of a function that writes a tree as JSON

One lemma per kind of thing the C side appends: a number by `printf`, a
string as a literal, an indent. Each moves the buffer (`HeldText`) by the
text the port's side writes (`Json.Writes`).
-/

namespace Equiv
open Achates
open Aeneas.Std (Slice)

/-! ## Reads -/

/-- The bits of a `double` in memory, read as a `double`. -/
theorem load_double {M : Mem} {e : Ptr} {x : Aeneas.Std.U64}
    (h : (Mem.load U64 e).run M = .ok (⟨x.bv⟩, M)) :
    (Mem.load F64 e).run M = .ok (Float.ofBits (UInt64.ofNat x.val), M) := by
  unfold Mem.load at h ⊢
  rw [StateT.run_bind] at h ⊢
  show (Mem.loadBytes e 8 8).run M >>= _ = _
  change (Mem.loadBytes e 8 8).run M >>= _ = _ at h
  cases hb : (Mem.loadBytes e 8 8).run M with
  | error _ => rw [hb] at h; cases h
  | ok bs =>
    rw [hb] at h
    obtain ⟨bs, M1⟩ := bs
    change (liftM (CVal.decode (α := U64) bs) : Achates.M U64).run M1 = _ at h
    show (liftM (CVal.decode (α := F64) bs) : Achates.M F64).run M1 = _
    change (liftM (leNat bs >>= fun n => pure (UInt.ofNat 64 n)) : Achates.M U64).run M1 = _ at h
    show (liftM (leNat bs >>= fun n => pure (Float.ofBits (UInt64.ofNat n))) :
      Achates.M F64).run M1 = _
    cases hn : leNat bs with
    | error _ => rw [hn] at h; cases h
    | ok n =>
      rw [hn] at h
      injection h with h
      injection h with h1 h2
      subst h2
      have h3 : BitVec.ofNat 64 n = x.bv := congrArg UInt.bv h1
      have : UInt64.ofNat n = UInt64.ofNat x.val := by
        apply UInt64.toBitVec_inj.mp
        show BitVec.ofNat 64 n = BitVec.ofNat 64 x.bv.toNat
        rw [h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show Except.ok (Float.ofBits (UInt64.ofNat n), _) = _
      rw [this]

/-! ## Literals -/

theorem Literal.pick {init : Achates.M Unit} {a b : Ptr} {l1 l2 : List Aeneas.Std.U8} {c p : Prop}
    [Decidable c] [Decidable p] (hc : c ↔ p) (h1 : Literal init a l1) (h2 : Literal init b l2) :
    Literal init (if c then a else b) (if p then l1 else l2) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hc.mp h)]; exact h1
  · rw [ite_eq_right h, ite_eq_right (mt hc.mpr h)]; exact h2

theorem Literal.yes {init : Achates.M Unit} {a b : Ptr} {l : List Aeneas.Std.U8} {c : Prop}
    [Decidable c] (hc : c) (h : Literal init a l) : Literal init (if c then a else b) l := by
  rw [ite_eq_left hc]; exact h

theorem Literal.no {init : Achates.M Unit} {a b : Ptr} {l : List Aeneas.Std.U8} {c : Prop}
    [Decidable c] (hc : ¬ c) (h : Literal init b l) : Literal init (if c then a else b) l := by
  rw [ite_eq_right hc]; exact h

/-! ## Conditions -/

theorem i32_eq_zero (x : I32) : (x == (0 : I32)) = true ↔ i32 x = 0#i32 := by
  rw [beq_iff_eq]
  constructor
  · rintro rfl; rfl
  · intro h
    have h1 : x.bv = (0#i32 : Aeneas.Std.I32).bv := congrArg Aeneas.Std.IScalar.bv h
    exact congrArg SInt.mk h1

theorem flag_ne (x : Aeneas.Std.I32) : ((⟨x.bv⟩ : I32) != (0 : I32)) = true ↔ x ≠ 0#i32 := by
  have := i32_eq_zero ⟨x.bv⟩
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, this]
  exact Iff.rfl

/-- When the C side writes no quotes around a number. -/
theorem quote_iff (x : Aeneas.Std.U64) (ind : I32) :
    ((SInt.ofBool 32 (Float.ofBits (UInt64.ofNat x.val)).isFinite != (0 : I32)) ||
      (ind == (0 : I32))) = true ↔ Json.finite x = true ∨ i32 ind = 0#i32 := by
  rw [Bool.or_eq_true, i32_eq_zero, ← FloatBits.finite_iff x]
  refine or_congr ?_ Iff.rfl
  show _ ↔ (x &&& rmpv_misc.clib.INF_BITS != rmpv_misc.clib.INF_BITS) = true
  cases (x &&& rmpv_misc.clib.INF_BITS != rmpv_misc.clib.INF_BITS) <;> decide

/-! ## The callees -/

/-- The theorem of a function that writes a C string as a literal. -/
def WriteStrSpec (init : Achates.M Unit) (f : Nat → Ptr → Ptr → Achates.M Unit) : Prop :=
  ∀ (m : Mem) (_ : StaticsReady init m) (b q : Ptr) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (_ : TaBstr m b q v.val) (c : Ptr) (s : Slice Aeneas.Std.U8) (_ : IsCStr m c s)
    (_ : TaApartPtr b q c) (_ : TaFits m q v.val.length) (_ : TaRoom v.val)
    (_ : s.length < allocBound)
    (_ : ∃ y, rmpv_misc.json.write_json_str v s = .ok y ∧ TaRoom y.val) (_ : NotStatic init b),
    Equal (Grows b q m) (fun fuel => f fuel b c) m (rmpv_misc.json.write_json_str v s)

/-- The theorem of a function that writes an indent. -/
def IndentSpec (init : Achates.M Unit) (f : Nat → Ptr → I32 → Achates.M Unit) : Prop :=
  ∀ (m : Mem) (_ : StaticsReady init m) (b q : Ptr) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (_ : TaBstr m b q v.val) (ind : I32) (_ : TaFits m q v.val.length) (_ : TaRoom v.val)
    (_ : ∃ y, rmpv_misc.json.add_indent v (i32 ind) = .ok y ∧ TaRoom y.val)
    (_ : NotStatic init b),
    Equal (Grows b q m) (fun fuel => f fuel b ind) m (rmpv_misc.json.add_indent v (i32 ind))

section
variable {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot} {t : List Aeneas.Std.U8}
  {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
  {fw : Nat → Ptr → Ptr → Achates.M Unit} {fi : Nat → Ptr → I32 → Achates.M Unit}
  {fp : Nat → Ptr → Ptr → Ptr → List VArg → Achates.M I32}

theorem strText_length (s : List Aeneas.Std.U8) : s.length ≤ (Json.strText s).length := by
  have : ∀ l : List Aeneas.Std.U8, l.length ≤ (l.flatMap Json.charText).length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      have h1 : 1 ≤ (Json.charText x).length := by
        have := (Json.escText_length x).1
        unfold Json.charText
        split <;> first | omega | simp
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  have := this s
  simp only [Json.strText, List.length_append, List.length_cons]
  omega

/-- A string of the tree, as a literal. -/
theorem Sim.append_json_str {k : Nat → Unit → Achates.M α} (hw : WriteStrSpec init fw)
    (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M) {c : Ptr}
    {s : Slice Aeneas.Std.U8} (hc : IsCStr m c s) (ha : TaApartPtr p q c)
    {l : List Aeneas.Std.U8} (hs : s.val = Loop.cnt l)
    (hsm : (Json.strText (Loop.cnt l)).length < allocBound)
    (hroom : (t ++ Json.strText (Loop.cnt l)).length < 2 * allocBound)
    (hfm : FuelMono fun f => fw f p c)
    (hk : ∀ M', HeldText init m p q fr (t ++ Json.strText (Loop.cnt l)) M' →
      Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => fw f p c >>= k f) M r := by
  have hb : (2 : Nat) * allocBound + 1 < 2 ^ 22 := by decide
  have hz : Loop.cnt s.val = Loop.cnt l := by rw [hs, cnt_cnt]
  have hroom' := hroom
  rw [List.length_append] at hroom'
  refine Sim.append_call hF hL h (fun q1 w hw' hS => ?_) hfm (fun M' _ h' => hk M' h')
  subst hw'
  obtain ⟨y, hy, hyv⟩ := Json.write_str_ok w s (by rw [hz]; omega)
  rw [hz] at hyv
  refine ⟨_, y, hw M hS.world.statics p q1 w hS.world.bstr c s (hS.world.region hc ha)
    (hS.world.apart hc ha) hS.world.fits (by show _ < _; omega) ?_
    ⟨y, hy, by show _ < _; rw [hyv]; exact hroom⟩ hF.heap, hy, hyv⟩
  have := strText_length (Loop.cnt l)
  show s.val.length < _
  rw [hs]
  omega

/-- An indent. -/
theorem Sim.append_indent {k : Nat → Unit → Achates.M α} (hi : IndentSpec init fi)
    (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M) {ind : I32}
    (hroom : (t ++ Json.indentText (i32 ind)).length < 2 * allocBound)
    (hfm : FuelMono fun f => fi f p ind)
    (hk : ∀ M', HeldText init m p q fr (t ++ Json.indentText (i32 ind)) M' →
      Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => fi f p ind >>= k f) M r := by
  have hb : (2 : Nat) * allocBound + 1 < 2 ^ 22 := by decide
  have hroom' := hroom
  rw [List.length_append] at hroom'
  refine Sim.append_call hF hL h (fun q1 w hw' hS => ?_) hfm (fun M' _ h' => hk M' h')
  subst hw'
  obtain ⟨y, hy, hyv⟩ := Json.add_indent_ok w (i32 ind) (by omega)
  exact ⟨_, y, hi M hS.world.statics p q1 w hS.world.bstr ind hS.world.fits
    (by show _ < _; omega) ⟨y, hy, by show _ < _; rw [hyv]; exact hroom⟩ hF.heap, hy, hyv⟩

/-- `"%ld"` of a 64-bit integer. -/
theorem Sim.append_long {k : Nat → I32 → Achates.M α} (hp : AsprintfSpec init fp)
    (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M) {c : Ptr} {ty : String}
    (hc : Literal init c [37#u8, 108#u8, 100#u8]) (x : Aeneas.Std.I64)
    (hroom : (t ++ PrintfRun.intText x).length < 2 * allocBound)
    (hfm : FuelMono fun f => fp f .null p c [.sint (w := 64) ty ⟨x.bv⟩])
    (hk : ∀ M' a, HeldText init m p q fr (t ++ PrintfRun.intText x) M' → Sim P (fun f => k f a) M'
        r) :
    Sim P (fun f => fp f .null p c [.sint (w := 64) ty ⟨x.bv⟩] >>= k f) M r := by
  obtain ⟨sf, hsf⟩ := slice_of [37#u8, 108#u8, 100#u8] (by decide)
  have hmax := usize_max_ge
  obtain ⟨sa, h_sa⟩ : ∃ s : Slice rmpv_misc.cprintf.PrintfArg, s.val = [.Long x] :=
    ⟨.from [.Long x] (by simp; omega), Aeneas.Std.Slice.from_val _ _⟩
  refine Sim.append_text hp hF hL h (fun q1 w hS => ⟨hc.cstr hS.world.statics hsf,
    hc.apart hS.world.statics hS.world.bstr, ?_, ?_⟩) (PrintfRun.text_ld hsf h_sa)
    (by rw [hsf]; decide) hroom hfm hk
  · rw [h_sa]
    exact ⟨.inr ⟨rfl, x, rfl, rfl⟩, trivial⟩
  · intro a ha ty' r' e
    simp only [List.mem_singleton] at ha
    rw [ha] at e
    cases e

/-- `"%s%f%s"` of a `double` between two equal literals. -/
theorem Sim.append_double {k : Nat → I32 → Achates.M α} (hp : AsprintfSpec init fp)
    (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M) {c px : Ptr} {ty : String}
    (hc : Literal init c [37#u8, 115#u8, 37#u8, 102#u8, 37#u8, 115#u8])
    {l : List Aeneas.Std.U8} (hq : Literal init px l) {x : Aeneas.Std.U64}
    (hx : ¬ 0xfff0000000000000 < x.val) {f : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hf : rmpv_misc.cfloat.format_f x = .ok f)
    (hroom : (t ++ (l ++ f.val ++ l)).length < 2 * allocBound)
    (hfm : FuelMono fun f => fp f .null p c
      [.ptr ty px, .f64 (Float.ofBits (UInt64.ofNat x.val)), .ptr ty px])
    (hk : ∀ M' a, HeldText init m p q fr (t ++ (l ++ f.val ++ l)) M' → Sim P (fun f => k f a) M' r)
        :
    Sim P (fun f => fp f .null p c
      [.ptr ty px, .f64 (Float.ofBits (UInt64.ofNat x.val)), .ptr ty px] >>= k f) M r := by
  have hb : (2 : Nat) * allocBound + 9 < 2 ^ 22 := by decide
  have hroom' := hroom
  simp only [List.length_append] at hroom'
  obtain ⟨sf, hsf⟩ := slice_of [37#u8, 115#u8, 37#u8, 102#u8, 37#u8, 115#u8] (by decide)
  obtain ⟨sl, rfl⟩ := slice_of l (by have : (2 : Nat) ^ 22 < 2 ^ 32 := by decide
                                     omega)
  obtain ⟨y, hy, hyf⟩ := FloatBits.double_text hx
  have hmax := usize_max_ge
  obtain ⟨sa, h_sa⟩ : ∃ s : Slice rmpv_misc.cprintf.PrintfArg,
      s.val = [.Str (some sl), .Double y, .Str (some sl)] :=
    ⟨.from [.Str (some sl), .Double y, .Str (some sl)] (by simp; omega),
      Aeneas.Std.Slice.from_val _ _⟩
  refine Sim.append_text hp hF hL h (fun q1 w hS => ⟨hc.cstr hS.world.statics hsf,
    hc.apart hS.world.statics hS.world.bstr, ?_, ?_⟩)
    (PrintfRun.text_sfs hsf h_sa (cnt_self fun z hz => hq.nonul z hz) (hyf.trans hf) (by omega))
    (by rw [hsf]; decide) hroom hfm hk
  · rw [h_sa]
    have h1 := hq.cstr hS.world.statics rfl
    exact ⟨.inr ⟨sl, rfl, h1⟩, ⟨y, rfl, hy⟩, .inr ⟨sl, rfl, h1⟩, trivial⟩
  · intro a ha ty' r' e
    have h1 := hq.apart hS.world.statics hS.world.bstr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · cases e; exact h1
    · cases e
    · cases e; exact h1

end

/-- A sequence after the next operation, regrouped. -/
theorem Sim.assoc_next {α β δ ε γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {M : Mem} {x : Nat → Achates.M β} {y : Nat → β → Achates.M δ}
    {g : Nat → β → δ → Achates.M ε} {k : Nat → β → ε → Achates.M α}
    (h : Sim P (fun f => x f >>= fun a => y f a >>= fun b => g f a b >>= k f a) M r) :
    Sim P (fun f => x f >>= fun a => (y f a >>= g f a) >>= k f a) M r := by
  have he : (fun f => x f >>= fun a => (y f a >>= g f a) >>= k f a) =
      fun f => x f >>= fun a => y f a >>= fun b => g f a b >>= k f a :=
    funext fun _ => bind_congr fun _ => bind_assoc _ _ _
  rw [he]
  exact h

open Lean Elab Tactic Meta SimTactic in
/-- Whether a sequence follows the C side's next operation as one step. -/
def nextGrouped : TacticM Bool := do
  let .lam _ _ b _ := (← goalArgs)[3]! | return false
  let b := b.consumeMData
  unless b.isAppOfArity ``Bind.bind 6 do return false
  let .lam _ _ b _ := (b.getArg! 5).consumeMData | return false
  let b := b.consumeMData
  return b.isAppOfArity ``Bind.bind 6 && (b.getArg! 4).consumeMData.isAppOf ``Bind.bind

open Lean Elab Tactic Meta SimTactic in
/-- `sim_norm`, then the operations of the C side regrouped so that the
next one is at its head: a sequence in a sequence is one, and a value is
passed on. -/
partial def simHead : TacticM Unit := do
  simNorm
  match (← nextOp).bind (·.getAppFn.constName?) with
  | some ``Bind.bind =>
    evalTactic (← `(tactic| refine Equiv.Sim.assoc ?_))
    simHead
  | some ``Pure.pure =>
    evalTactic (← `(tactic| refine Equiv.Sim.val ?_))
    simHead
  | _ =>
    if ← nextGrouped then
      evalTactic (← `(tactic| refine Equiv.Sim.assoc_next ?_))
      simHead

@[inherit_doc simHead] elab "sim_head" : tactic => simHead

end Equiv
