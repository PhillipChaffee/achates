import Equiv.TaStr
import Equiv.SimWriteTree
import Equiv.SimGrow

/-!
# A function that appends to the string at a `char **`

The C side takes the caller's pointer to a string, puts the string into a
local `struct bstr`, hands that to a callee that appends to it, and
stores the buffer's start back (`TaStr.append`). The callee is known by its
theorem at the memory of the call, and so is what the function takes
besides: `TaStr.append` says nothing of it but what holds of memory.
-/

namespace Equiv
open Achates

/-! ## A tree in a memory that keeps its live blocks -/

section
variable {B M : Mem}

theorem LiveKept.region (hk : LiveKept B M) {p : Ptr} {bs : List Aeneas.Std.U8}
    (h : Region B p bs) : Region M p bs := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  obtain ⟨blk', hb', e⟩ := hk b blk hb hl
  obtain ⟨e1, e2, -⟩ := Tree.block_but_parent e
  exact ⟨b, o, blk', rfl, hb', e2.trans hl, h0, by rw [e1]; exact hsz, by rw [e1]; exact hd⟩

theorem LiveKept.cstrField (hk : LiveKept B M) {p : Ptr} {o : Int} {s : List Aeneas.Std.U8}
    (h : CStrField B p o s) : CStrField M p o s := by
  obtain ⟨q, hq, hr⟩ := h
  exact ⟨q, hk.field hq, hk.region hr⟩

theorem LiveKept.bstrField (hk : LiveKept B M) {p : Ptr} {o : Int} {s : List Aeneas.Std.U8}
    (h : BstrField B p o s) : BstrField M p o s := by
  obtain ⟨q, hq, hl, ha⟩ := h
  exact ⟨q, hk.field hq, hk.field hl, ha.imp id hk.region⟩

theorem LiveKept.arrayAt (hk : LiveKept B M) {α : Type} {R R' : Mem → Ptr → α → Prop}
    {base : Ptr} {stride n : Nat} {xs : List α} (hR : ∀ e x, R B e x → R' M e x)
    (h : Tree.ArrayAt R B base stride n xs) : Tree.ArrayAt R' M base stride n xs := by
  rcases h with h | ⟨hl, he⟩
  · exact .inl h
  · refine .inr ⟨hl, fun i hi => ?_⟩
    obtain ⟨e, h1, h2⟩ := he i hi
    exact ⟨e, hk.add h1, hR _ _ h2⟩

/-- A tree is the same tree in a memory that keeps the live blocks it was
read in: `Rel_mpv_node.kept`, where dead blocks may be others. -/
theorem LiveKept.tree (hk : LiveKept B M) (P : rmpv_misc.node.MpvNode → Prop) :
    ∀ d p v, Gen.Rel_mpv_node P d B p v → Gen.Rel_mpv_node P d M p v := by
  intro d
  induction d with
  | zero => intro p v h; simp [Gen.Rel_mpv_node] at h
  | succ d ih =>
    have hlist : ∀ q x, Gen.Rel_mpv_node_list (Gen.Rel_mpv_node P d) B q x →
        Gen.Rel_mpv_node_list (Gen.Rel_mpv_node P d) M q x := by
      rintro q x ⟨h4, h5, ⟨q1, h6, h7⟩, ⟨q2, h8, h9⟩⟩
      exact ⟨hk.field h4, h5, ⟨q1, hk.field h6, hk.arrayAt ih h7⟩,
        ⟨q2, hk.field h8, hk.arrayAt (fun _ _ => hk.cstrField) h9⟩⟩
    intro p v h
    cases v <;> simp only [Gen.Rel_mpv_node] at h ⊢ <;> refine ⟨h.1, hk.field h.2.1, ?_⟩ <;>
      replace h := h.2.2
    case None => trivial
    case String => exact hk.cstrField h
    case Flag => exact hk.field h
    case Int64 => exact hk.field h
    case Double => exact hk.field h
    case NodeArray => exact h.imp fun q h => ⟨hk.field h.1, hlist q _ h.2⟩
    case NodeMap => exact h.imp fun q h => ⟨hk.field h.1, hlist q _ h.2⟩
    case ByteArray => exact h.imp fun q h => ⟨hk.field h.1, hk.bstrField h.2⟩

theorem LiveKept.holds (hk : LiveKept B M) {P : rmpv_misc.node.MpvNode → Prop} {p : Ptr}
    {v : rmpv_misc.node.MpvNode} (h : Tree.Holds (Gen.Rel_mpv_node P) B p v) :
    Tree.Holds (Gen.Rel_mpv_node P) M p v :=
  h.imp fun d h => hk.tree P d p v h

end

/-! ## The `struct bstr` of a C string -/

/-- The text the generator emits for a function that makes a `struct bstr`
of a C string, or an empty one of NULL. -/
def viewBody (s : Ptr) : M Agg := do
  let cl1 ← Mem.alloca 16 8
  let result : Agg ← (do
    let mut s_v : Ptr := s
    Mem.undefine cl1 16
    Mem.store cl1 s_v
    let mut t3 : U64 := default
    if (s_v != Ptr.null) then
      let t2 : U64 ← Libc.strlen s_v
      t3 := t2
    else
      t3 := (SInt.toU 64 (0 : I32))
    let t4 : Ptr ← Ptr.add cl1 1 8
    Mem.store t4 t3
    let t5 : Agg ← Mem.loadAgg cl1 16 8
    return t5
    : M Agg)
  Mem.popFrame [cl1]
  pure result

/-- What it returns, of NULL as of a string. -/
theorem run_viewBody {m : Mem} {q : Ptr} {c : List Aeneas.Std.U8}
    (hc : (q = .null ∧ c = []) ∨ NulAt m q c) :
    ∃ a M', (viewBody q).run m = .ok (a, M') ∧ Unchanged m M' ∧ a.bytes.size = 16 ∧
      Agg.get Ptr a 0 = .ok q ∧ Agg.get U64 a 8 = .ok (UInt.ofNat 64 c.length) := by
  have hq : CVal.decode (CVal.encode q) = .ok q := by
    rcases hc with ⟨rfl, -⟩ | ⟨h, -⟩
    · exact decode_encode_null
    · obtain ⟨b, o, rfl⟩ := region_obj h
      exact CStr.decode_encode_obj b o
  obtain ⟨M0, h0, hB⟩ := Begin.alloca (Begin.nil m) (j := 0) rfl
    (show 16 < Mem.allocLimit by decide) (al := 8)
  have hS := hB.st (n := 1) rfl
  obtain ⟨M1, h1, hS⟩ := hS.undefine (j := 0) rfl
  obtain ⟨M2, h2, hS⟩ := (hS.raw_bstr (j := 0) rfl).store_ptr (j := 0) rfl hq
  have h3 : ((if (q != Ptr.null) = true then (Libc.strlen q >>= fun t => pure t)
      else pure (SInt.toU 64 (0 : I32))) : M U64).run M2 = .ok (UInt.ofNat 64 c.length, M2) := by
    rcases hc with ⟨rfl, rfl⟩ | h
    · rfl
    · obtain ⟨b, o, rfl⟩ := region_obj h.1
      have := run_strlen (nulAt_frame h hS.old)
      simpa using this
  have h4 := hS.add8 (j := 0) rfl
  obtain ⟨M3, h5, hS⟩ := hS.store_len (j := 0) (x := UInt.ofNat 64 c.length) rfl
  obtain ⟨a, M4, h6, hS, h7, h8, h9⟩ := hS.loadAgg_bstr (j := 0) rfl
  obtain ⟨M5, h10, hU⟩ := hS.pop
  replace h10 : (Mem.popFrame [.obj (m.blocks.size + 0) 0]).run M4 = .ok ((), M5) := h10
  refine ⟨a, M5, ?_, hU, h7, h8, h9⟩
  have e : viewBody q = (Mem.alloca 16 8 >>= fun cl1 => (Mem.undefine cl1 16 >>= fun _ =>
      Mem.store cl1 q >>= fun _ =>
      (if (q != Ptr.null) = true then (Libc.strlen q >>= fun t => pure t)
        else pure (SInt.toU 64 (0 : I32))) >>= fun t3 =>
      Ptr.add cl1 1 8 >>= fun t4 => Mem.store t4 t3 >>= fun _ => Mem.loadAgg cl1 16 8 >>= fun r =>
      Mem.popFrame [cl1] >>= fun _ => pure r)) := by
    unfold viewBody
    by_cases hq : (q != Ptr.null) = true
    · simp only [hq, if_true, bind_assoc, pure_bind]
    · simp only [Bool.not_eq_true] at hq
      simp only [hq, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
  rw [e, run_bind_of_ok h0, run_bind_of_ok h1, run_bind_of_ok h2, run_bind_of_ok h3,
    run_bind_of_ok h4, run_bind_of_ok h5, run_bind_of_ok h6, run_bind_of_ok h10]
  rfl

/-! ## The function -/

/-- The text the generator emits for a function that appends to the string
at `dst`: `view` makes the `struct bstr`, `append` is the callee with what
it takes besides. -/
def appendBody (view : Ptr → M Agg) (append : Ptr → M I32) (dst : Ptr) : M I32 := do
  let buffer_1 ← Mem.alloca 16 8
  let result : I32 ← (do
    let mut dst_v : Ptr := dst
    let t1 : Ptr ← Mem.load Ptr dst_v
    let t2 : Agg ← view t1
    Mem.storeAgg buffer_1 t2 8
    let t3 : I32 ← append buffer_1
    let mut r_2 : I32 := t3
    let t4 : Ptr ← Mem.load Ptr buffer_1
    Mem.store dst_v t4
    return r_2
    : M I32)
  Mem.popFrame [buffer_1]
  pure result

/-- What the theorem of a function says that appends to the buffer of the
`struct bstr` at `b` and returns an `int`. -/
def Appended (m : Mem) (b q : Ptr) (r : I32) (m' : Mem)
    (y : Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) : Prop :=
  TaGrown m m' b q ∧ y.1 = i32 r ∧
    ∃ q', TaBstr m' b q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q'

section
variable {init : Achates.M Unit} {m : Mem} {p q : Ptr}

theorem TaStr.nul {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (h : TaStr m p q v.val) :
    (q = .null ∧ Loop.cnt v.val = []) ∨ NulAt m q (Loop.cnt v.val) := by
  rcases h.2.2.2 with ⟨rfl, h0⟩ | ⟨-, hr⟩
  · rw [h0]; exact .inl ⟨rfl, rfl⟩
  · have h1 : IsCStr m q (Aeneas.Std.alloc.vec.Vec.deref v) := by
      show Region m q _
      rwa [Tree.deref_val]
    obtain ⟨y, hy, hv⟩ := bstr0_ok (Aeneas.Std.alloc.vec.Vec.deref v)
    obtain ⟨b, o, c, rfl, h_len, h_cut, -, -, -, h_nul⟩ := IsCStr.elim h1
    have hc : rmpv_misc.bstr.bstr0 (Aeneas.Std.alloc.vec.Vec.deref v) = .ok c := by
      simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, h_len,
        Aeneas.Std.bind_ok, h_cut]
    rw [hc, Aeneas.Std.Result.ok.injEq] at hy
    subst hy
    rw [Tree.deref_val] at hv
    rw [← hv]
    exact .inr h_nul

/-- The function against the port, from the callee's theorem at the
memory of its call, where the local holds the string up to its first NUL. -/
theorem TaStr.append {f : Nat → M I32} {view : Nat → Ptr → M Agg} {g : Nat → Ptr → M I32}
    {rr : Aeneas.Std.Result (Aeneas.Std.I32 × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} (hf : ∀ n, f n = appendBody (view n) (g n) p)
    (hview : ∀ n s, view n s = viewBody s) (hs : StaticsReady init m) (h : TaStr m p q v.val)
    (hfit : TaFits m q (Loop.cnt v.val).length)
    (hcall : ∀ M b, StaticsReady init M → NotStatic init b → TaBstr M b q (Loop.cnt v.val) →
      TaFits M q (Loop.cnt v.val).length → LiveKept (memWithout m p q) (memWithout M b q) →
      Equal (Appended M b q) (fun n => g n b) M rr) :
    Equal (fun r m' y => TaStrGrown m m' p q ∧ y.1 = i32 r ∧ ∃ q', TaStrOut m' p q' y.2.val ∧
      TaFits m' q' y.2.val.length ∧ TaFresh m q q') f m rr := by
  obtain ⟨M0, h0, hB⟩ := Begin.alloca (Begin.nil m) (j := 0) rfl
    (show 16 < Mem.allocLimit by decide) (al := 8)
  have hS := hB.st (n := 1) rfl
  have hl0 := fieldIs_start (Tree.kept_fieldIs hS.old h.2.1)
  obtain ⟨a, M1, h1, hU, hsz, hp, hn⟩ := run_viewBody (m := M0) (q := q)
    (c := Loop.cnt v.val) (h.nul.imp id fun h => nulAt_frame h hS.old)
  replace hS := hS.call (m := m) hU
  obtain ⟨M2, h2, hS⟩ := hS.storeAgg (j := 0) rfl hsz
  have hSb := hS.open_agg (j := 0) rfl hp hn
  have hold := hS.old
  have hqs := fun i => h.block (i := i)
  have hbuf : TaBstr M2 (.obj (m.blocks.size + 0) 0) q (Loop.cnt v.val) := by
    obtain ⟨blk, hb, -, -, -, -, hp', hl'⟩ := hSb.slots 0 _ rfl
    refine taBstr_of (hSb.access (j := 0) rfl (le_refl _) (by decide) (Or.inr ⟨rfl, rfl⟩))
      ?_ ?_ (taBuf_at (fun b hb' => hold b (hqs b hb')) h.buf) ?_
    · rw [blockOf_eq hb]; exact hp' q rfl
    · rw [blockOf_eq hb]; exact hl' _ rfl
    · intro b o b' o' h1 h2
      cases h1
      have := hqs b' (by rw [h2]; rfl)
      omega
  have hlive : LiveKept (memWithout m p q) (memWithout M2 (.obj (m.blocks.size + 0) 0) q) := by
    intro i blk hb hl
    obtain ⟨h1, h2⟩ := without_blk hb hl
    have hi := (Array.getElem?_eq_some_iff.mp h1).1
    refine ⟨blk, ?_, rfl⟩
    simp only [memWithout, Array.getElem?_mapIdx, hold i hi, h1, Option.map_some]
    rw [ite_eq_right]
    rintro (h3 | h3)
    · cases h3; omega
    · exact h2 (.inr h3)
  obtain ⟨n, hn⟩ := hcall M2 _ (hs.frame hold) (notStatic_local hs 0) hbuf
    (taFits_at (fun b hb' => hold b (hqs b hb')) hfit) hlive
  have hhead : ∀ k, (f k).run m = ((g k (.obj (m.blocks.size + 0) 0) >>= fun t3 => do
      let t4 : Ptr ← Mem.load Ptr (.obj (m.blocks.size + 0) 0)
      Mem.store p t4
      Mem.popFrame [.obj (m.blocks.size + 0) 0]
      pure t3 : M I32)).run M2 := by
    intro k
    have e : f k = (Mem.alloca 16 8 >>= fun b => Mem.load Ptr p >>= fun t1 =>
        view k t1 >>= fun t2 => Mem.storeAgg b t2 8 >>= fun _ => g k b >>= fun t3 =>
        Mem.load Ptr b >>= fun t4 => Mem.store p t4 >>= fun _ => Mem.popFrame [b] >>= fun _ =>
        pure t3) := by
      rw [hf]
      unfold appendBody
      simp only [bind_assoc, pure_bind]
    rw [← hview k] at h1
    rw [e, run_bind_of_ok h0, run_bind_of_ok hl0, run_bind_of_ok h1, run_bind_of_ok h2]
  refine ⟨n, fun k hk => ?_⟩
  rw [hhead]
  rcases hn k hk with ⟨r, M3, hrun, y, hy, hg, h1, q', hb, hfit', hfr⟩ | ⟨e, he, hu⟩ | ⟨e, he, hu⟩
  · obtain ⟨M4, M5, hst, hpop, hG, hO, hF, hR⟩ := h.back (M1 := M2) (by
        have := hS.world.size
        omega) hold (fun i blk hi hb => hS.world.past i blk hi hb) hg hb hfit' hfr
    replace hpop : (Mem.popFrame [.obj (m.blocks.size + 0) 0]).run M4 = .ok ((), M5) := hpop
    refine .inl ⟨r, M5, ?_, y, hy, hG, h1, q', hO, hF, hR⟩
    rw [run_bind_of_ok hrun, run_bind_of_ok (fieldIs_start hb.2.1), run_bind_of_ok hst,
      run_bind_of_ok hpop]
    rfl
  · exact .inr (.inl ⟨e, run_bind_of_err he, hu⟩)
  · exact .inr (.inr ⟨e, run_bind_of_err he, hu⟩)

/-! ## A function that hands its arguments on -/

/-- A function that returns what one call returns, on both sides: the
callee's theorem. -/
theorem Equal.handed {α β : Type} {R : α → Mem → β → Prop} {f g : Nat → M α}
    {r r' : Aeneas.Std.Result β} (hf : ∀ n, f n = (g n >>= fun t => pure t)) (hr : r = r')
    (h : Equal R g m r') : Equal R f m r := by
  have e : f = g := funext fun n => (hf n).trans (bind_pure _)
  rw [e, hr]
  exact h

/-! ## The port -/

/-- The port cuts its vector at the first NUL. -/
theorem vec_cut (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    ∃ n v1, rmpv_misc.clib.strlen (Aeneas.Std.alloc.vec.Vec.deref v) = .ok n ∧
      Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 v n 0#u8 = .ok v1 ∧
      v1.val = Loop.cnt v.val := by
  have h1 := strlen_cnt (Aeneas.Std.alloc.vec.Vec.deref v)
  obtain ⟨n, hn, hv⟩ : ∃ n, rmpv_misc.clib.strlen (Aeneas.Std.alloc.vec.Vec.deref v) = .ok n ∧
      n.val = (Loop.cnt v.val).length := by
    refine ⟨_, h1, ?_⟩
    rw [Aeneas.Std.UScalar.ofNatCore_val_eq, Tree.deref_val]
  obtain ⟨v1, h2, h3⟩ : ∃ v1, Aeneas.Std.alloc.vec.Vec.resize Aeneas.Std.core.clone.CloneU8 v n
      0#u8 = .ok v1 ∧ v1.val = v.val.resize n.val 0#u8 := by
    unfold Aeneas.Std.alloc.vec.Vec.resize
    split
    · exact ⟨_, rfl, Aeneas.Std.alloc.vec.Vec.from_val _ _⟩
    · simp only [Aeneas.Std.core.clone.CloneU8, Aeneas.Std.liftFun1,
        Aeneas.Std.core.clone.impls.CloneU8.clone, Aeneas.Std.bind_ok, Equiv.result_bind_ok]
      exact ⟨_, rfl, Aeneas.Std.alloc.vec.Vec.from_val _ _⟩
  refine ⟨n, v1, hn, h2, h3.trans ?_⟩
  have hle := Loop.cnt_length_le v.val
  have h4 : Loop.cnt v.val = v.val.take (Loop.cnt v.val).length :=
    List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)
  rw [hv, List.resize, Nat.sub_eq_zero_of_le hle]
  simpa using h4.symm

end

end Equiv

/-! ## The script -/

open Lean in
set_option hygiene false in
/-- A function that appends to the string at its `char **` argument: the
callee of the theorem `ha` appends the tree of the hypothesis `ht` to a
local `struct bstr` that the C function `w` made of the string. `h`,
`hfit`, `hr` and `hsmall` are the string's and the tree's hypotheses, `v`
is the port's vector, `r` the port's function. -/
macro "sim_append_str " &" string " h:ident hfit:ident v:ident &" room " hr:ident &" tree " ht:ident
    &" small " hsmall:ident &" statics " hs:ident &" append " ha:ident &" view " w:ident
    &" port " r:ident : tactic =>
  `(tactic| (
    obtain ⟨n1, v1, hn1, hv1, hcut⟩ := Equiv.vec_cut $v
    simp only [$r:ident, hn1, hv1, Aeneas.Std.bind_ok, ← hcut] at $hr:ident $hsmall:ident ⊢
    refine Equiv.TaStr.append (view := $w) (fun _ => rfl) (fun _ _ => rfl) $hs $h $hfit
      fun M b hsM hbM hB hF hK => ?_
    have hT := hK.holds $ht
    rw [← hcut] at hB hF
    first
      | (apply $ha <;> assumption)
      | (apply $ha <;> first | assumption | (rw [hcut]; assumption))))

open Lean in
/-- A function that hands its arguments to one callee, that of the theorem
`h`, and returns what it returns; the port's does the same. -/
macro "sim_handed_on " h:ident : tactic =>
  `(tactic| (
    refine Equiv.Equal.handed (fun _ => rfl) rfl ?_
    apply $h <;> assumption))
