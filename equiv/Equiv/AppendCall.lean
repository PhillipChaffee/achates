import Equiv.Append
import Equiv.JsonText
import Equiv.TreeApart
import Equiv.Printf
import Equiv.SimCopy

/-!
# The appends of a function that writes into its caller's talloc buffer

A step for each way the C side appends to the buffer of the `struct bstr`
at `p`: a `bstr` value (`Sim.append`), a C string through `bstr0`
(`Sim.append_str`), a formatted text (`Sim.append_text`). The callees are
known by their theorems, in the form the generator states them
(`XappendSpec`, `Bstr0Spec`, `AsprintfSpec`). The port's side of the goal
stays as it is: a function that has its result from the start follows the
C side alone.

`HeldText init m p q fr t M` is the state between two steps: the locals are
`fr`, and the buffer holds the text `t`.
-/

namespace Equiv
open Achates

/-! ## The callees -/

/-- The printf arguments the port's `cprintf` takes. -/
abbrev jsonArgs : Contract.ArgCtors rmpv_misc.cprintf.PrintfArg :=
  ⟨rmpv_misc.cprintf.PrintfArg.Int, rmpv_misc.cprintf.PrintfArg.UInt,
    rmpv_misc.cprintf.PrintfArg.Long, rmpv_misc.cprintf.PrintfArg.ULong,
    rmpv_misc.cprintf.PrintfArg.Double, rmpv_misc.cprintf.PrintfArg.Str⟩

/-- The theorem of `bstr_xappend`. -/
def XappendSpec (init : M Unit) (f : Nat → Ptr → Ptr → Agg → M Unit) : Prop :=
  ∀ (m : Mem) (_ : StaticsReady init m) (ctx : Ptr) (_ : TallocParent m ctx) (s q : Ptr)
    (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (_ : TaBstr m s q v.val) (a : Agg)
    (sa : Aeneas.Std.Slice Aeneas.Std.U8) (_ : IsBstr m a sa) (_ : TaApart s q a)
    (_ : TaFits m q v.val.length) (_ : TaRoom v.val) (_ : sa.length < allocBound)
    (_ : ∃ y, rmpv_misc.bstr.bstr_xappend v sa = .ok y ∧ TaRoom y.val) (_ : NotStatic init s),
    Equal (fun _ m' y => TaGrown m m' s q ∧ ∃ q', TaBstr m' s q' y.val ∧
      TaFits m' q' y.val.length ∧ TaFresh m q q') (fun fuel => f fuel ctx s a) m
      (rmpv_misc.bstr.bstr_xappend v sa)

/-- The theorem of `bstr0`. -/
def Bstr0Spec (f : Nat → Ptr → M Agg) : Prop :=
  ∀ (m : Mem) (s : Ptr) (ss : Aeneas.Std.Slice Aeneas.Std.U8) (_ : IsCStr m s ss),
    Equal (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ PtrBlock [s] r)
      (fun fuel => f fuel s) m (rmpv_misc.bstr.bstr0 ss)

/-- The theorem of `bstr_xappend_asprintf`, given the contracts of libc's
`vsnprintf`. -/
def AsprintfSpec (init : M Unit) (f : Nat → Ptr → Ptr → Ptr → List VArg → M I32) : Prop :=
  ∀ (m : Mem) (_ : StaticsReady init m) (ctx : Ptr) (_ : TallocParent m ctx) (s q : Ptr)
    (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (_ : TaBstr m s q v.val) (fmt : Ptr)
    (sf : Aeneas.Std.Slice Aeneas.Std.U8) (_ : IsCStr m fmt sf) (args : List VArg)
    (sargs : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg)
    (_ : Contract.ArgsAre jsonArgs m args sargs.val) (_ : TaApartPtr s q fmt)
    (_ : ArgsApart s q args) (_ : TaFits m q v.val.length) (_ : TaRoom v.val)
    (_ : sf.length < allocBound)
    (_ : ∃ y, rmpv_misc.bstr.bstr_xappend_asprintf v sf sargs = .ok y ∧ TaRoom y.2.val)
    (_ : ∀ e, rmpv_misc.cprintf.vsnprintf sf sargs = .ok (.Err e) →
      ∃ c, e = rmpv_misc.cprintf.PrintfError.Failed c) (_ : NotStatic init s),
    Equal (fun r m' y => TaGrown m m' s q ∧ PrintfRes r y.1 ∧ ∃ q', TaBstr m' s q' y.2.val ∧
      TaFits m' q' y.2.val.length ∧ TaFresh m q q') (fun fuel => f fuel ctx s fmt args) m
      (rmpv_misc.bstr.bstr_xappend_asprintf v sf sargs)

open Aeneas Aeneas.Std Result in
/-- The port's `bstr_xappend_asprintf` where its `vsnprintf` gives a
text. -/
theorem asprintf_ok {v u : alloc.vec.Vec Std.U8} {fmt : Slice Std.U8}
    {args : Slice rmpv_misc.cprintf.PrintfArg}
    (hu : rmpv_misc.cprintf.vsnprintf fmt args = .ok (.Ok u))
    (h : v.val.length + u.val.length + 1 < 2 ^ 22) :
    ∃ y, rmpv_misc.bstr.bstr_xappend_asprintf v fmt args = .ok y ∧ y.2.val = v.val ++ u.val := by
  unfold rmpv_misc.bstr.bstr_xappend_asprintf rmpv_misc.bstr.bstr_xappend_vasprintf
  have h1 : (1#usize : Usize).val = 1 := rfl
  have hl : (alloc.vec.Vec.len u).val = u.val.length := by simp
  obtain ⟨i, hi, hiv⟩ := usize_add (a := alloc.vec.Vec.len u) (b := 1#usize) (by omega)
  rw [hu]
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [hi]
  simp only [bind_ok]
  rw [resize_append_ok i (by omega)]
  simp only [bind_ok]
  have hd : (alloc.vec.Vec.deref u).val = u.val := Tree.deref_val u
  rw [extend_from_slice_u8 v _ (by rw [hd]; omega)]
  simp only [lift, bind_ok]
  exact ⟨_, rfl, by simp only [alloc.vec.Vec.from_val, hd]⟩

/-! ## The state -/

/-- The state of a function called at `m` that appends to the buffer of
the `struct bstr` at `p`, which was at `q`: the locals are `fr`, and the
buffer holds `t`. -/
def HeldText (init : M Unit) (m : Mem) (p q : Ptr) (fr : List Slot) (t : List Aeneas.Std.U8)
    (M : Mem) : Prop :=
  ∃ q1, ∃ w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8, w.val = t ∧
    St (Grow init m p q fr.length q1 w.val) m.blocks.size fr M

section
variable {init : Achates.M Unit} {m M M' : Mem} {p q q1 q2 r : Ptr} {fr : List Slot}
  {t v w : List Aeneas.Std.U8}

/-- What makes the callees' theorems apply to the buffer: the static
objects are plain blocks, `p` is none of them. -/
structure Fixed (init : Achates.M Unit) (p : Ptr) : Prop where
  keeps : Keeps init
  heap : NotStatic init p

theorem Grow.kept {n : Nat} (h : Grow init m p q n q1 v M) :
    Tree.KeptBut (fun i => parentOf p = some i ∨ parentOf q = some i) m M := by
  intro i blk hx hb
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
  obtain ⟨blk', hb', l, ro, al, k, d, s, x, -⟩ := h.chain.2.1.2.1 i hi (fun hq => hx (.inr hq))
  rw [popped_get, ite_eq_right (by omega)] at hb'
  refine ⟨blk', hb', ?_⟩
  have hd : blk'.data = m.blocks[i].data := by
    refine Array.ext_getElem? fun j => x j ?_
    cases hp : p with
    | obj b o =>
      refine .inl fun e => hx (.inl ?_)
      rw [hp, e]
      rfl
    | _ => trivial
  exact block_ext l ro al k d hd rfl

/-- Bytes of the caller's outside the buffer and its `struct bstr`. -/
theorem region_keptBut {X : Nat → Prop} (h : Tree.KeptBut X m M) {bs : List Aeneas.Std.U8}
    (hr : Region m r bs) (hx : ∀ b, parentOf r = some b → ¬ X b) : Region M r bs := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := hr
  obtain ⟨blk', hb', he⟩ := h b blk (hx b rfl) hb
  obtain ⟨d, l, -⟩ := Tree.block_but_parent he
  exact ⟨b, o, blk', rfl, hb', l.trans hl, h0, by rw [d]; exact hsz, by rw [d]; exact hd⟩

theorem Grow.region {n : Nat} (h : Grow init m p q n q1 v M) {bs : List Aeneas.Std.U8}
    (hr : Region m r bs) (ha : TaApartPtr p q r) : Region M r bs := by
  refine region_keptBut h.kept hr fun b hb hx => ?_
  obtain ⟨b', o', rfl⟩ := region_obj hr
  cases hb
  rcases hx with hx | hx
  · cases p with
    | obj b1 o1 => cases hx; exact ha.1 _ _ _ _ rfl rfl rfl
    | _ => cases hx
  · cases q with
    | obj b1 o1 => cases hx; exact ha.2 _ _ _ _ rfl rfl rfl
    | _ => cases hx

/-- A block of the caller's that is apart from the buffer stays so. -/
theorem Grow.apart {n : Nat} (h : Grow init m p q n q1 v M) {bs : List Aeneas.Std.U8}
    (hr : Region m r bs) (ha : TaApartPtr p q r) : TaApartPtr p q1 r := by
  refine ⟨ha.1, ?_⟩
  rcases h.chain.2.2.2.2 with rfl | hf
  · exact ha.2
  · obtain ⟨b, o, blk, rfl, hb, -⟩ := hr
    rintro b1 o1 _ _ h1 h2
    cases h2
    have := hf b1 o1 h1
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega

theorem taApart_of_block {a : Agg} (ha : TaApartPtr p q r) (hb : PtrBlock [r] a) :
    TaApart p q a := by
  obtain ⟨b, o, o', hm, hg⟩ := hb
  simp only [List.mem_singleton] at hm
  subst hm
  refine ⟨fun b1 o1 b2 o2 h1 h2 => ?_, fun b1 o1 b2 o2 h1 h2 => ?_⟩
  · rw [hg] at h2; cases h2; exact ha.1 _ _ _ _ h1 rfl
  · rw [hg] at h2; cases h2; exact ha.2 _ _ _ _ h1 rfl

/-- The state after a callee that leaves its caller's memory as it is. -/
theorem St.quiet {n : Nat} (hS : St (Grow init m p q n q1 v) m.blocks.size fr M)
    (hU : Unchanged M M') : St (Grow init m p q n q1 v) m.blocks.size fr M' := by
  refine ⟨hS.world.quiet hU, fun j s hj => ?_, hS.keep⟩
  obtain ⟨blk, hb, hs⟩ := hS.slots j s hj
  exact ⟨blk, Loop.unchanged_get hU hb, hs⟩

/-- The state after a callee that grew the buffer. -/
theorem St.grew (hS : St (Grow init m p q fr.length q1 v) m.blocks.size fr M) (hF : Fixed init p)
    (hL : Loose fr) (hg : TaGrown M M' p q1) (hb : TaBstr M' p q2 w) (hf : TaFits M' q2 w.length)
    (hr : TaFresh M q1 q2) : St (Grow init m p q fr.length q2 w) m.blocks.size fr M' := by
  refine ⟨hS.world.call hF.keeps hF.heap hg hb hf hr, fun j s hj => ?_,
    fun M1 i f hi _ hW => hW.modify hi f⟩
  obtain ⟨blk, hblk, hs⟩ := hS.slots j s hj
  have hjn : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hblk
  have hp : ∀ b, parentOf p = some b → m.blocks.size + j ≠ b := fun b hb' he => by
    have := (hS.world.block_p hb').2; omega
  have hq : parentOf q1 ≠ some (m.blocks.size + j) := fun h => by
    have := (hS.world.block_q h).2; omega
  obtain ⟨blk', hb', l, ro, a, k, d, -, x, -⟩ := hg.2.1 _ hlt hq
  have hd : blk'.data = M.blocks[m.blocks.size + j].data := by
    refine Array.ext_getElem? fun c => x c ?_
    cases p with
    | obj b o => exact .inl (hp b rfl)
    | _ => trivial
  refine ⟨blk', hb', ?_⟩
  have := hL s (List.mem_of_getElem? hj) _ blk'.parent hs
  rwa [← block_ext (b := { M.blocks[m.blocks.size + j] with parent := blk'.parent })
    l ro a k d hd rfl] at this

/-- The state at the start of a function's body. -/
theorem St.held (hS : St (Still m fr.length) m.blocks.size fr M) (hs : StaticsReady init m)
    {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (hb : TaBstr m p q w.val)
    (hf : TaFits m q w.val.length) : HeldText init m p q fr w.val M := by
  refine ⟨q, w, rfl, ⟨⟨hs, hS.world.size, ?_⟩, hS.slots, fun M1 i f hi _ hW => hW.modify hi f⟩⟩
  obtain ⟨M', hrun, hU⟩ := hS.pop
  rw [run_popFrame_popped] at hrun
  cases hrun
  exact taChain_unchanged (taChain_start hs hb hf) hU

/-- The end of the body of a function that returns nothing the port does:
the theorem's relation. -/
theorem HeldText.left {α : Type} {a : α} {ps : List Ptr}
    {y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : HeldText init m p q fr y.val M)
    (hps : ps = localsOf m.blocks.size fr.length) :
    Left ps (fun (_ : α) m' (y : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) => TaGrown m m' p q ∧
      ∃ q', TaBstr m' p q' y.val ∧ TaFits m' q' y.val.length ∧ TaFresh m q q') a M (.ok y) := by
  obtain ⟨q1, w, hw, hS⟩ := h
  subst hps
  refine ⟨y, rfl, _, run_popFrame_popped _ _ _, ?_⟩
  show TaGrown _ _ _ _ ∧ _
  rw [← hw]
  exact taChain_end hS.world.chain

end

/-! ## String literals -/

/-- `c` is a string literal of the C side: the bytes `l`, with no NUL, then
a NUL, in a block that `init` leaves read-only. -/
structure Literal (init : Achates.M Unit) (c : Ptr) (l : List Aeneas.Std.U8) : Prop where
  text : ∀ M, StaticsReady init M → Region M c (l ++ [⟨0⟩])
  own : ∃ k o, c = .obj k o ∧ ∀ m0, init.run {} = .ok ((), m0) →
    ∃ d al kd par dt, m0.blocks[k]? = some ⟨d, al, true, true, kd, par, dt⟩
  nonul : ∀ x ∈ l, x ≠ 0#u8

/-- A literal, from what `init` leaves in its block. -/
theorem Literal.of_run {init : Achates.M Unit} {b al : Nat} {d : Array MByte} {kd : BlockKind}
    {par : Option Nat} {dt : Option Ptr} {l : List Aeneas.Std.U8}
    (h : ∀ m0, init.run {} = .ok ((), m0) → m0.blocks[b]? = some ⟨d, al, true, true, kd, par, dt⟩)
    (hd : d.toList.take (l ++ [(⟨0⟩ : Aeneas.Std.U8)]).length =
      (l ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte)
    (hn : ∀ x ∈ l, x ≠ 0#u8) : Literal init (.obj b 0) l where
  text := fun _ ⟨m0, h0, hx⟩ => Region.of_block (h m0 h0) hx hd
  own := ⟨b, 0, rfl, fun m0 h0 => ⟨_, _, _, _, _, h m0 h0⟩⟩
  nonul := hn

/-- A literal, by running the static initialiser on its block, in a
context of its own: in a caller's whole context the run's hundreds of
steps take too much memory. -/
macro "literal" : tactic => `(tactic| (
  clear * -
  refine Equiv.Literal.of_run (fun m0 h0 => Equiv.Eff.init (by eff_run) h0) ?_ (by decide)
  decide +kernel))

/-- A literal is apart from the talloc buffer and from its
`struct bstr`. -/
theorem Literal.apart {init : Achates.M Unit} {c p q : Ptr} {l v : List Aeneas.Std.U8} {M : Mem}
    (h : Literal init c l) (hs : StaticsReady init M) (hb : TaBstr M p q v) :
    TaApartPtr p q c := by
  obtain ⟨k, o, rfl, hk⟩ := h.own
  have hg : Agg.get Ptr ⟨CVal.encode (Ptr.obj k o)⟩ 0 = .ok (.obj k o) := by
    show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj k o)).extract 0 (0 + 8)) = _
    rw [Array.extract_eq_self_of_le (by rw [CStr.size_encode_ptr]), CStr.decode_encode_obj]
  have ha := taApart_static (t := ⟨CVal.encode (Ptr.obj k o)⟩)
    ⟨k, o, o, List.mem_singleton.mpr rfl, hg⟩ hs hb hk
  refine ⟨fun b1 o1 b2 o2 h1 h2 => ?_, fun b1 o1 b2 o2 h1 h2 => ?_⟩
  · cases h2; exact ha.1 _ _ _ _ h1 hg
  · cases h2; exact ha.2 _ _ _ _ h1 hg

theorem Literal.cstr {init : Achates.M Unit} {c : Ptr} {l : List Aeneas.Std.U8} {M : Mem}
    (h : Literal init c l) (hs : StaticsReady init M) {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hy : s.val = l) : IsCStr M c s := by
  subst hy
  exact h.text M hs

/-- A pointer to a literal reads back as itself. -/
theorem Literal.decode {init : Achates.M Unit} {c : Ptr} {l : List Aeneas.Std.U8}
    (h : Literal init c l) : CVal.decode (CVal.encode c) = .ok c := by
  obtain ⟨k, o, rfl, -⟩ := h.own
  exact CStr.decode_encode_obj k o

/-- The value `(struct bstr){"..", n}` for a literal of `n` bytes. -/
theorem Literal.view {init : Achates.M Unit} {c : Ptr} {l : List Aeneas.Std.U8} {M : Mem}
    (h : Literal init c l) (hs : StaticsReady init M) {v : Agg} {n : U64}
    (hsz : v.bytes.size = 16) (hp : Agg.get Ptr v 0 = .ok c) (hn : Agg.get U64 v 8 = .ok n)
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hy : y.val = l)
    (hl : n = UInt.ofNat 64 l.length := by rfl) : IsBstr M v y := by
  subst hl
  exact isBstr_prefix hsz hp hn (h.text M hs) (by simp) (by rw [hy]; simp)

theorem Literal.view_apart {init : Achates.M Unit} {c p q : Ptr} {l w : List Aeneas.Std.U8}
    {M : Mem} (h : Literal init c l) (hs : StaticsReady init M) (hb : TaBstr M p q w) {v : Agg}
    (hp : Agg.get Ptr v 0 = .ok c) : TaApart p q v := by
  have ha := h.apart hs hb
  obtain ⟨k, o, rfl, -⟩ := h.own
  exact taApart_of_block ha ⟨k, o, o, List.mem_singleton.mpr rfl, hp⟩

/-- The bytes of a short list, as a slice. -/
theorem slice_of (l : List Aeneas.Std.U8) (h : l.length < 2 ^ 32) :
    ∃ s : Aeneas.Std.Slice Aeneas.Std.U8, s.val = l :=
  ⟨.from l (by have := usize_max_ge; omega), Aeneas.Std.Slice.from_val _ _⟩

/-! ## The steps -/

section
variable {init : Achates.M Unit} {m M : Mem} {p q : Ptr} {fr : List Slot} {t : List Aeneas.Std.U8}
  {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {r : Aeneas.Std.Result γ}
  {fx : Nat → Ptr → Ptr → Agg → Achates.M Unit} {f0 : Nat → Ptr → Achates.M Agg}
  {fp : Nat → Ptr → Ptr → Ptr → List VArg → Achates.M I32}

/-- `bstr_xappend (NULL, p, a)` for a view of the memory now. -/
theorem Sim.append_view {k : Nat → Unit → Achates.M α} (hx : XappendSpec init fx)
    (hF : Fixed init p)
    (hL : Loose fr) {q1 : Ptr} {w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (hw : w.val = t)
    (hS : St (Grow init m p q fr.length q1 w.val) m.blocks.size fr M) {a : Agg}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (ha : IsBstr M a s) (hap : TaApart p q1 a)
    (hs : s.val.length < allocBound) (hroom : (t ++ s.val).length < 2 * allocBound)
    (hfm : FuelMono fun f => fx f .null p a)
    (hk : ∀ M', HeldText init m p q fr (t ++ s.val) M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => fx f .null p a >>= k f) M r := by
  subst hw
  have hroom' := hroom
  rw [List.length_append] at hroom'
  have hb : (2 : Nat) * allocBound + 1 < 2 ^ 22 := by decide
  obtain ⟨y, hy, hyv⟩ := xappend_ok w s (by omega)
  refine Sim.call_ok (hx M hS.world.statics .null (.inl rfl) p q1 w hS.world.bstr a s ha hap
    hS.world.fits (by show _ < _; omega) hs ⟨y, hy, by show _ < _; rw [hyv]; exact hroom⟩ hF.heap)
    hfm hy ?_
  rintro ⟨⟩ M' ⟨hg, q', h1, h2, h3⟩
  exact hk M' ⟨q', y, hyv, hS.grew hF hL hg h1 h2 h3⟩

/-- `bstr_xappend (NULL, p, bstr0 (c))` for a C string of the memory now. -/
theorem Sim.append_str {k : Nat → Unit → Achates.M α} (hx : XappendSpec init fx) (h0 : Bstr0Spec f0)
    (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M) {c : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (hc : ∀ q1 w, St (Grow init m p q fr.length q1 w) m.blocks.size fr M →
      IsCStr M c s ∧ TaApartPtr p q1 c)
    (hs : (Loop.cnt s.val).length < allocBound)
    (hroom : (t ++ Loop.cnt s.val).length < 2 * allocBound)
    (hf0 : FuelMono fun f => f0 f c) (hfm : ∀ a, FuelMono fun f => fx f .null p a)
    (hk : ∀ M', HeldText init m p q fr (t ++ Loop.cnt s.val) M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => f0 f c >>= fun a => fx f .null p a >>= k f) M r := by
  obtain ⟨q1, w, hw, hS⟩ := h
  obtain ⟨h1, h2⟩ := hc q1 _ hS
  obtain ⟨y, hy, hyv⟩ := bstr0_ok s
  refine Sim.call_ok (h0 M c s h1) hf0 hy ?_
  rintro a M' ⟨hU, ha, hb⟩
  rw [← hyv] at hk hroom hs
  exact Sim.append_view hx hF hL hw (hS.quiet hU) ha (taApart_of_block h2 hb) hs hroom (hfm a) hk

/-- `bstr_xappend (NULL, p, bstr0 (c))` for a literal. -/
theorem Sim.append_lit {k : Nat → Unit → Achates.M α} (hx : XappendSpec init fx)
    (h0 : Bstr0Spec f0) (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M)
        {c : Ptr}
    {l : List Aeneas.Std.U8} (hc : Literal init c l) (hs : l.length < allocBound)
    (hroom : (t ++ l).length < 2 * allocBound)
    (hf0 : FuelMono fun f => f0 f c) (hfm : ∀ a, FuelMono fun f => fx f .null p a)
    (hk : ∀ M', HeldText init m p q fr (t ++ l) M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => f0 f c >>= fun a => fx f .null p a >>= k f) M r := by
  obtain ⟨s, rfl⟩ := slice_of l (Nat.lt_trans hs (by decide))
  have hz : Loop.cnt s.val = s.val := cnt_self (fun x hx => hc.nonul x hx)
  rw [← hz] at hs hroom hk
  exact Sim.append_str hx h0 hF hL h (fun q1 w hS => ⟨hc.text M hS.world.statics,
    hc.apart hS.world.statics hS.world.bstr⟩) hs hroom hf0 hfm hk

/-- `bstr_xappend (NULL, p, bstr0 (c))` for a C string of the caller's. -/
theorem Sim.append_arg {k : Nat → Unit → Achates.M α} (hx : XappendSpec init fx)
    (h0 : Bstr0Spec f0) (hF : Fixed init p) (hL : Loose fr) (h : HeldText init m p q fr t M)
        {c : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hc : IsCStr m c s) (ha : TaApartPtr p q c)
    (hs : (Loop.cnt s.val).length < allocBound)
    (hroom : (t ++ Loop.cnt s.val).length < 2 * allocBound)
    (hf0 : FuelMono fun f => f0 f c) (hfm : ∀ a, FuelMono fun f => fx f .null p a)
    (hk : ∀ M', HeldText init m p q fr (t ++ Loop.cnt s.val) M' → Sim P (fun f => k f ()) M' r) :
    Sim P (fun f => f0 f c >>= fun a => fx f .null p a >>= k f) M r :=
  Sim.append_str hx h0 hF hL h (fun _ _ hS => ⟨hS.world.region hc ha, hS.world.apart hc ha⟩)
    hs hroom hf0 hfm hk

/-- `bstr_xappend_asprintf (NULL, p, c, ..)` where the port's `vsnprintf`
gives the text `u`. -/
theorem Sim.append_text {k : Nat → I32 → Achates.M α} (hp : AsprintfSpec init fp)
    (hF : Fixed init p)
    (hL : Loose fr) (h : HeldText init m p q fr t M) {c : Ptr}
    {s : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg}
    {sargs : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg}
    (hc : ∀ q1 w, St (Grow init m p q fr.length q1 w) m.blocks.size fr M →
      IsCStr M c s ∧ TaApartPtr p q1 c ∧ Contract.ArgsAre jsonArgs M args sargs.val ∧
        ArgsApart p q1 args) {u : List Aeneas.Std.U8}
    (hu : ∃ z, rmpv_misc.cprintf.vsnprintf s sargs = .ok (.Ok z) ∧ z.val = u)
    (hs : s.val.length < allocBound) (hroom : (t ++ u).length < 2 * allocBound)
    (hfm : FuelMono fun f => fp f .null p c args)
    (hk : ∀ M' a, HeldText init m p q fr (t ++ u) M' → Sim P (fun f => k f a) M' r) :
    Sim P (fun f => fp f .null p c args >>= k f) M r := by
  obtain ⟨q1, w, rfl, hS⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hc q1 _ hS
  obtain ⟨z, hz, rfl⟩ := hu
  have hroom' := hroom
  rw [List.length_append] at hroom'
  have hb : (2 : Nat) * allocBound + 1 < 2 ^ 22 := by decide
  obtain ⟨y, hy, hyv⟩ := asprintf_ok (v := w) hz (by omega)
  refine Sim.call_ok (hp M hS.world.statics .null (.inl rfl) p q1 w hS.world.bstr c s h1 args sargs
    h3 h2 h4 hS.world.fits (by show _ < _; omega) hs
    ⟨y, hy, by show _ < _; rw [hyv]; exact hroom⟩ (fun e he => ?_) hF.heap) hfm hy ?_
  · cases (ok_same hz he)
  · rintro a M' ⟨hg, -, q', e1, e2, e3⟩
    exact hk M' a ⟨q', y.2, hyv, hS.grew hF hL hg e1 e2 e3⟩

end

end Equiv
