import StreamEquiv.LavfOpen
import Equiv.SimInto

/-!
# The steps of `stream_lavf.c`'s `open_f` in a world that goes on

Each rule and tactic of `StreamEquiv/LavfOpen.lean` for more than one step of
the C side, with what is known of the world kept past it. The rules for the
stores, the allocations and the frees are used as they are.
-/

set_option maxRecDepth 8192

namespace Equiv.LavfOpen
open Achates Equiv Equiv.StreamGen
open rmpv_stream

section
variable {α γ H : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {sees : Nat → H → Prop} {h : H} {m M : Mem} {n b t : Nat}
  {F : Nat → Prop} {E : List (Nat × Slot)} {fr : List Slot} {j : Nat} {a : Agg} {f : Aeneas.Std.Slice Aeneas.Std.U8}

/-- The two calls of `either_meet` alone, with what they tell the ways. -/
private def eats (q p1 p2 : Ptr) (fu : Nat) : Achates.M Bool :=
  @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu q p1 >>= fun t58 =>
    if (!(SInt.ofBool 32 t58 != 0)) = true then
      @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu q p2 >>= fun t59 =>
        pure (SInt.ofBool 32 t59 != 0)
    else pure true

private theorem eats_ways (J : Nat → Unit → Bool → Achates.M α) (q p1 p2 : Ptr) (fu : Nat) :
    (@Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu q p1 >>= fun t58 =>
        have t60 : Bool := true
        have jp : Unit → Bool → Achates.M α := J fu
        if (!(SInt.ofBool 32 t58 != 0)) = true then
          @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu q p2 >>= fun t59 =>
            have t60 : Bool := SInt.ofBool 32 t59 != 0
            jp () t60
        else jp () t60) = eats q p1 p2 fu >>= J fu () := by
  unfold eats
  rw [bind_assoc]
  congr 1
  funext t58
  dsimp only
  split
  · rw [bind_assoc]
    simp only [pure_bind]
  · rw [pure_bind]

/-- `either_meet`, which keeps what is known of the world. -/
theorem either_meet_w {J : Nat → Unit → Bool → Achates.M α} {p p1 p2 : Ptr} {l1 l2 : Aeneas.Std.Slice Aeneas.Std.U8}
    {rk : Bool × Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) (hj : fr[j]? = some (aggS a))
    (hv : Viewed m j M p f a) (hf : f.length < 2 ^ 31)
    (h1 : ∀ M', St (HeapT m n b t F E) m.blocks.size fr M' → IsCStr M' p1 l1)
    (h2 : ∀ M' a', St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' → IsCStr M' p2 l2)
    (hl1 : l1.length < 2 ^ 31) (hl2 : l2.length < 2 ^ 31)
    (hk : ∀ (found : Bool) (M' : Mem) (a' : Agg) (y : Aeneas.Std.Slice Aeneas.Std.U8),
      St (HeapT m n b t F E) m.blocks.size (fr.set j (aggS a')) M' →
      (found = false → y = f ∧ Viewed m j M' p f a') →
      (found = true → IsBstr M' a' y ∧ y.val.length ≤ f.val.length ∧ (∀ x ∈ y.val, x ∈ f.val) ∧ ∃ q, Agg.get Ptr a' 0 = .ok q ∧ q ≠ .null ∧ IsCStr M' q y) →
      sees M'.world h → Sim P (fun fu => J fu () found) M' (rk (found, y)))
    (hw : sees M.world h := by world) :
    Sim P (fun fu =>
      @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu (.obj (m.blocks.size + j) 0) p1 >>= fun t58 =>
        have t60 : Bool := true
        have jp : Unit → Bool → Achates.M α := J fu
        if (!(SInt.ofBool 32 t58 != 0)) = true then
          @Stream.Misc.Bstr_h.bstr_eatstart0 ⟨Misc.Misc.Bstr_c.bstr_eatstart fu⟩ fu (.obj (m.blocks.size + j) 0) p2 >>= fun t59 =>
            have t60 : Bool := SInt.ofBool 32 t59 != 0
            jp () t60
        else jp () t60) M (Aeneas.Std.bind (stream_lavf.eatstart_either f l1 l2) rk) :=
  Sim.carry_to (h := h) (eats_ways J _ _ _)
    (eats_ways (fun fu u x => test (fun M => sees M.world h) >>= fun _ => J fu u x) _ _ _) hw
    (fun fu => by unfold eats; keeps)
    (either_meet (J := fun fu u x => test (fun M => sees M.world h) >>= fun _ => J fu u x) hS hn hj hv hf h1 h2 hl1 hl2 fun found M' a' y k1 k2 k3 => Sim.tested fun k4 => hk found M' a' y k1 k2 k3 k4)

/-- The steps of `scheme_meet` alone. -/
private def put (g : Ptr → Ptr → List VArg → Achates.M Ptr) (q3 q q5 p nl : Ptr) (fu : Nat) : Achates.M Unit :=
  Mem.load Ptr q3 >>= fun t61 =>
  Ptr.add q 1 8 >>= fun t62 =>
  Mem.load U64 t62 >>= fun t63 =>
  Mem.load Ptr q >>= fun t64 =>
  (if (t64 != Ptr.null) = true then Mem.load Ptr q else pure nl) >>= fun t66 =>
  g t61 p [VArg.sint "int" (UInt.toS 32 t63), VArg.ptr "char" t66] >>= fun t67 =>
  Stream.Ta.Ta_h.ta_oom_s fu t67 >>= fun t68 =>
  Mem.store q5 t68

private theorem put_ways (J : Nat → Unit → Achates.M α) (g : Ptr → Ptr → List VArg → Achates.M Ptr) (q3 q q5 p nl : Ptr) (fu : Nat) :
    (Mem.load Ptr q3 >>= fun t61 =>
      Ptr.add q 1 8 >>= fun t62 =>
      Mem.load U64 t62 >>= fun t63 =>
      Mem.load Ptr q >>= fun t64 =>
      have t66 : Ptr := default
      have jp : Unit → Ptr → Achates.M α := fun _ t66 =>
        g t61 p [VArg.sint "int" (UInt.toS 32 t63), VArg.ptr "char" t66] >>= fun t67 =>
        Stream.Ta.Ta_h.ta_oom_s fu t67 >>= fun t68 =>
        Mem.store q5 t68 >>= fun r => J fu r
      if (t64 != Ptr.null) = true then
        Mem.load Ptr q >>= fun t65 =>
        have t66 : Ptr := t65
        jp () t66
      else
        have t66 := nl
        jp () t66) = put g q3 q q5 p nl fu >>= J fu := by
  unfold put
  simp only [bind_assoc]
  congr 1; funext t61
  congr 1; funext t62
  congr 1; funext t63
  congr 1; funext t64
  split
  · rfl
  · rw [pure_bind]

/-- `scheme_meet`, which keeps what is known of the world. -/
theorem scheme_meet_w {J : Nat → Unit → Achates.M α} {g : Ptr → Ptr → List VArg → Achates.M Ptr}
    (hc : Contract.taAsprintf g) {p nl : Ptr} {fm s y : Aeneas.Std.Slice Aeneas.Std.U8} {q : Ptr} {j3 j5 : Nat}
    {pv : Option Ptr} {rk : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Result γ}
    (hS : St (HeapT m n b t F E) m.blocks.size fr M) (hn : fr.length = n) (hj : fr[j]? = some (aggS a))
    (h3 : fr[j3]? = some (valS Ptr (some (.obj t 0)))) (h5 : fr[j5]? = some (valS Ptr pv))
    (hp : IsCStr M p fm) (hf : fm.val = s.val ++ [37#u8, 46#u8, 42#u8, 115#u8])
    (hs : ∀ x ∈ s.val, x ≠ 0#u8 ∧ x ≠ 37#u8) (hv : IsBstr M a y) (hq : Agg.get Ptr a 0 = .ok q)
    (hqn : q ≠ .null) (hy : IsCStr M q y) (hz : NulFree y.val) (hl : s.val.length + y.val.length < allocBound)
    (hk : ∀ (M' : Mem) (F' : Nat → Prop) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) (i : Nat),
      w.val = s.val ++ y.val → F' i →
      St (HeapT m n b t F' E) m.blocks.size (fr.set j5 (valS Ptr (some (.obj i 0)))) M' →
      IsCStr M' (.obj i 0) (Aeneas.Std.alloc.vec.Vec.deref w) → sees M'.world h → Sim P (fun fu => J fu ()) M' (rk w))
    (hw : sees M.world h := by world) (hg : ∀ x1 x2 x3, LeavesSeen sees (g x1 x2 x3) := by intro _ _ _; keeps) :
    Sim P (fun fu =>
      Mem.load Ptr (.obj (m.blocks.size + j3) 0) >>= fun t61 =>
      Ptr.add (.obj (m.blocks.size + j) 0) 1 8 >>= fun t62 =>
      Mem.load U64 t62 >>= fun t63 =>
      Mem.load Ptr (.obj (m.blocks.size + j) 0) >>= fun t64 =>
      have t66 : Ptr := default
      have jp : Unit → Ptr → Achates.M α := fun _ t66 =>
        g t61 p [VArg.sint "int" (UInt.toS 32 t63), VArg.ptr "char" t66] >>= fun t67 =>
        Stream.Ta.Ta_h.ta_oom_s fu t67 >>= fun t68 =>
        Mem.store (.obj (m.blocks.size + j5) 0) t68 >>= fun r => J fu r
      if (t64 != Ptr.null) = true then
        Mem.load Ptr (.obj (m.blocks.size + j) 0) >>= fun t65 =>
        have t66 : Ptr := t65
        jp () t66
      else
        have t66 := nl
        jp () t66) M (Aeneas.Std.bind (stream_lavf.with_scheme s y) rk) :=
  Sim.carry_to (h := h) (put_ways J _ _ _ _ _ _)
    (put_ways (fun fu u => test (fun M => sees M.world h) >>= fun _ => J fu u) _ _ _ _ _ _) hw
    (fun fu => by unfold put; keeps)
    (scheme_meet (J := fun fu u => test (fun M => sees M.world h) >>= fun _ => J fu u) hc hS hn hj h3 h5 hp hf hs hv hq hqn hy hz hl fun M' F' w i k1 k2 k3 k4 =>
      Sim.tested fun k5 => hk M' F' w i k1 k2 k3 k4 k5)

end

/-! ## The tactics -/

set_option hygiene false in
/-- `put_local`, which keeps what is known of the world. -/
macro "put_local_w " j:num ppSpace α:term:max ppSpace x:term:max : tactic => `(tactic| (
  sim_head
  step_w refine Equiv.Sim.step_ex ((hS.raw_val $α (j := $j) rfl).store_val (x := $x) (j := $j) rfl rfl rfl
    (by first | rfl | exact Equiv.CStr.decode_encode_obj _ _ | exact Equiv.decode_encode_fn _ | exact Equiv.decode_encode_i32 _))
    fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS
  dsimp only [List.set_cons_zero, List.set_cons_succ] at hS))

/-- `go_by`, which keeps what is known of the world. -/
macro "go_by_w " e:term : tactic => `(tactic| (sim_head; sim_by_w $e))

set_option hygiene false in
/-- `stream_put`, which keeps what is known of the world. -/
macro "stream_put_w " j:num ppSpace o:num ppSpace q:term:max ppSpace c':term:max : tactic => `(tactic| (
  stream_at
  sim_head
  step_w refine Equiv.Sim.step_ex ((Equiv.LavfOpen.t_ptr (j' := $j) (q := $q) (c' := $c') hS rfl $o
    (by first | rfl | exact Equiv.CStr.decode_encode_obj _ _ | exact Equiv.decode_encode_fn _)
    rfl rfl rfl (by decide)).imp fun _ h => ⟨h.1, h.2.1⟩) fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS))

set_option hygiene false in
/-- `stream_flag`, which keeps what is known of the world. -/
macro "stream_flag_w " s:num ppSpace v:term:max ppSpace f:term:max ppSpace hy:ident ppSpace y:term:max ppSpace c':term:max : tactic => `(tactic| (
  stream_at
  sim_head
  step_w refine Equiv.Sim.step_ex ((Equiv.LavfOpen.t_bit (j' := 18) (y := $y) (s := $s) (v := $v)
    (c' := $c' (UInt8.ofNat (Equiv.setBitsNat (UInt8.toNat $y) $s 1 $v))) hS rfl 144 rfl (by decide)
    rfl rfl (by decide)).imp fun _ h => ⟨h.1, h.2.1⟩) fun _ hS9 => ?_
  clear hS
  rename' hS9 => hS
  replace $hy := Equiv.StreamGen.flagsAre_set (s := $s) (v := $v) (f := $f) $hy (by decide) (by simp [Equiv.StreamGen.flags0])
    (by first | rfl | assumption)
  beta_reduce at hS
  revert $hy hS
  generalize UInt8.ofNat (Equiv.setBitsNat (UInt8.toNat $y) $s 1 $v) = y9
  intro hS $hy))

end Equiv.LavfOpen
