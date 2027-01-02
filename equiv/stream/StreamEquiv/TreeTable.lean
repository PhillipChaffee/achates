import StreamEquiv.TreeFile
import Equiv.Global
import Equiv.SimCStr
import Equiv.SimFirstView
import Equiv.SlotFacts
import Equiv.CStrBack

/-! # A static table of strings, searched for the start of what was read

`stream_skip_bom` reads the first bytes of a stream into an array of its
own, makes a `bstr` of them, and looks in a table of strings for one that
they start with. This module has the parts of such a proof: the C table
against the port's array of arrays (`textRow`), the `bstr` in a local
(`Host.Writable.bstr_made`), and the state of the search (`Search`).
-/

namespace Equiv
open Achates

/-! ## The table -/

/-- The bytes of `s` before its first NUL. -/
def cutText (s : Aeneas.Std.Slice Aeneas.Std.U8) : Aeneas.Std.Slice Aeneas.Std.U8 :=
  Aeneas.Std.Slice.from (Loop.cnt s.val) (Nat.le_trans (Loop.cnt_length_le s.val) s.property)

theorem cutText_val (s : Aeneas.Std.Slice Aeneas.Std.U8) : (cutText s).val = Loop.cnt s.val :=
  Aeneas.Std.Slice.from_val _ _

/-- The text of the `i`th row of the port's table: C's string is one byte
shorter where the port's row ends in a NUL. -/
def rowSlice {n k : Aeneas.Std.Usize} (t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 k) n) (i : Nat) :
    Aeneas.Std.Slice Aeneas.Std.U8 :=
  match t.val[i]? with
  | some a => cutText (Aeneas.Std.Array.to_slice a)
  | none => Aeneas.Std.Slice.from [] (Nat.zero_le _)

/-- As the function of the count `StrTable` takes. -/
def textRow {n k : Aeneas.Std.Usize} (t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 k) n)
    (i : Aeneas.Std.Usize) : Aeneas.Std.Result (Aeneas.Std.Slice Aeneas.Std.U8) := .ok (rowSlice t i.val)

theorem textRow_ok {n k : Aeneas.Std.Usize} {t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 k) n}
    {i : Aeneas.Std.Usize} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : textRow t i = .ok s) (hi : i.val < n.val) :
    ∃ a, Aeneas.Std.Array.index_usize t i = .ok a ∧ s = cutText (Aeneas.Std.Array.to_slice a) := by
  have hl : i.val < t.val.length := by simpa using hi
  unfold textRow rowSlice at h
  rw [List.getElem?_eq_getElem hl] at h
  refine ⟨t.val[i.val], ?_, by simpa using h.symm⟩
  unfold Aeneas.Std.Array.index_usize
  rw [show t[i]? = t.val[i.val]? from rfl, List.getElem?_eq_getElem hl]

/-- `StrTable.of_block` by the rows' places alone. -/
theorem StrTable.of_rows {m0 m : Mem} {b n : Nat} {d al ro kd par dt} {n' k' : Aeneas.Std.Usize}
    {t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 k') n'}
    (hb : m0.blocks[b]? = some ⟨d, al, true, ro, kd, par, dt⟩) (hx : Extends m0 m)
    (hal : al % 8 = 0) (hsz : d.size = 8 * n)
    (he : ∀ k : Nat, k < n → ∃ q, CVal.decode (α := Ptr) (d.extract (8 * k) (8 * k + 8)) = .ok q ∧
      Region m q ((rowSlice t k).val ++ [⟨0⟩])) : StrTable m (.obj b 0) n (textRow t) :=
  .of_block hb hx hal hsz fun i hi =>
    let ⟨q, h1, h2⟩ := he i.val hi
    ⟨_, q, rfl, h1, h2⟩

open Lean Elab Tactic Meta in
/-- The rows of `StrTable.of_rows`, as `strtable_entries` proves those of a
port function: the pointers are read off `Statics.init`'s writes. -/
elab "row_entries " h0:ident hx:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let some enc := ty.find? (·.isAppOfArity ``Equiv.encList 3)
    | throwError "row_entries: no list of pointers written to the table"
  let some (_, ps) := (enc.getArg! 2).listLit?
    | throwError "row_entries: the pointers are not a list literal"
  evalTactic (← `(tactic| intro k hk))
  for j in [0:ps.length] do
    let some p := ps[j]? | continue
    let ps' ← Term.exprToSyntax p
    let js := Syntax.mkNumLit (toString j)
    evalTactic (← `(tactic| (
      by_cases hj : k = $js
      · subst hj
        refine ⟨$ps', by decide +kernel, ?_⟩
        region_of_init $h0 $hx)))
  evalTactic (← `(tactic| (exfalso; omega)))

/-- Proves `StrTable m p n (textRow t)` for a static table `p` from
`h : StaticsReady init m`. -/
macro "static_rows " h:ident : tactic => `(tactic| (
  obtain ⟨m0, h0, hx⟩ := $h
  show Equiv.StrTable _ (Achates.Ptr.obj _ 0) _ _
  refine Equiv.StrTable.of_rows (Equiv.Eff.init (by eff_run) h0) hx (by decide +kernel)
    (by decide +kernel) ?_
  row_entries h0 hx))

/-- C's read of the row `i`, which both sides count alike. -/
theorem StrTable.row {m : Mem} {p : Ptr} {n k : Aeneas.Std.Usize}
    {t : Aeneas.Std.Array (Aeneas.Std.Array Aeneas.Std.U8 k) n} {N : Nat} (h : StrTable m p N (textRow t))
    (hN : N = n.val)
    {i : Aeneas.Std.I32} (h0 : 0 ≤ i.val) (h1 : i.val < N) :
    ∃ a p' q, Aeneas.Std.Array.index_usize t (Aeneas.Std.IScalar.hcast .Usize i) = .ok a ∧
      (Ptr.add p 8 (SInt.toInt (imI32 i))).run m = .ok (p', m) ∧ (Mem.load Ptr p').run m = .ok (q, m) ∧
      Region m q ((cutText (Aeneas.Std.Array.to_slice a)).val ++ [⟨0⟩]) := by
  have hi := ImageOmega.usize_i32 i h0
  obtain ⟨b, rfl, -⟩ := id h
  obtain ⟨s, q, h2, h3, h4⟩ := h.at (Aeneas.Std.IScalar.hcast .Usize i) (by omega)
  obtain ⟨a, ha, rfl⟩ := textRow_ok h2 (by omega)
  exact ⟨a, _, q, ha, tab_add h (fun _ _ => rfl) i.val h0 (by omega),
    tab_load h h3 (fun _ _ => rfl) (by omega) _ (by omega), h4⟩

/-- The port's `bstr_startswith0` looks at the bytes before the NUL. -/
theorem startswith0_cut (s p : Aeneas.Std.Slice Aeneas.Std.U8) :
    rmpv_stream.rmpv_misc.bstr.bstr_startswith0 s p =
      rmpv_stream.rmpv_misc.bstr.bstr_startswith0 s (cutText p) := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr_startswith0 = @rmpv_misc.bstr.bstr_startswith0 by with_unfolding_all rfl]
  unfold rmpv_misc.bstr.bstr_startswith0
  obtain ⟨y, h1, h2⟩ := bstr0_ok p
  obtain ⟨z, h3, h4⟩ := bstr0_ok (cutText p)
  have : y = z := by
    apply Aeneas.Std.Slice.ext
    rw [h2, h4, cutText_val]
    exact (cnt_cnt _).symm
  rw [h1, h3, this]

/-- Bytes that start with a text are not fewer. -/
theorem startswith0_le {s p : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : rmpv_stream.rmpv_misc.bstr.bstr_startswith0 s p = .ok true) :
    (Loop.cnt p.val).length ≤ s.val.length := by
  rw [show @rmpv_stream.rmpv_misc.bstr.bstr_startswith0 = @rmpv_misc.bstr.bstr_startswith0 by with_unfolding_all rfl] at h
  unfold rmpv_misc.bstr.bstr_startswith0 at h
  obtain ⟨y, h1, h2⟩ := bstr0_ok p
  rw [h1, Aeneas.Std.bind_ok] at h
  unfold rmpv_misc.bstr.bstr_startswith at h
  rw [← h2]
  by_cases hc : (Aeneas.Std.Slice.len s) < (Aeneas.Std.Slice.len y)
  · simp [hc] at h
  · have : ¬ s.val.length < y.val.length := by simpa using hc
    omega

/-- The port's `strlen` of a row. -/
theorem strlen_row (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ z, rmpv_stream.rmpv_misc.clib.strlen s = .ok z ∧ z.val = (Loop.cnt s.val).length := by
  rw [show @rmpv_stream.rmpv_misc.clib.strlen = @rmpv_misc.clib.strlen by with_unfolding_all rfl]
  exact ⟨_, strlen_cnt s, Aeneas.Std.UScalar.ofNatCore_val_eq _⟩

/-! ## The rules -/

/-- `Sim.loop_into` where more of the port comes after its loop: C returns
from within the loop what the port looks at after it. -/
theorem Sim.loop_tail {α β γ δ σ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {rl : σ → Aeneas.Std.Result δ}
    {rk : δ → Aeneas.Std.Result γ} (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {m : Mem} {s : σ}
    (hI : Inv b m s)
    (hbody : ∀ b m s, Inv b m s →
      Sim (Round (fun b m' g => Sim P (fun f => k f b) m' g) (fun s => Aeneas.Std.bind (rl s) rk) Inv μ (μ s))
        (fun f => body f () b) m (Aeneas.Std.bind (rl s) rk)) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) m (Aeneas.Std.bind (rl s) rk) :=
  Sim.loop_into (rf := fun s => Aeneas.Std.bind (rl s) rk) Inv μ hI hbody

/-- A test of the C side alone that holds. -/
theorem Sim.ite_yes {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {p : Prop} [Decidable p]
    {a b : Nat → Achates.M α} {r : Aeneas.Std.Result γ} (h : p) (hs : Sim P a m r) :
    Sim P (fun f => if p then a f else b f) m r := by
  simpa only [if_pos h] using hs

theorem Sim.ite_no {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {m : Mem} {p : Prop} [Decidable p]
    {a b : Nat → Achates.M α} {r : Aeneas.Std.Result γ} (h : ¬ p) (hs : Sim P b m r) :
    Sim P (fun f => if p then a f else b f) m r := by
  simpa only [if_neg h] using hs

/-! ## The `bstr` -/

/-- A pointer and a length stored in a local of 16 bytes: a `bstr` of the
bytes the pointer points to. -/
theorem Host.Writable.bstr_made {m : Mem} {c nb : Nat} {o : Int} (hw : Host.Writable m (.obj c 0) 16 8)
    {s : Aeneas.Std.Slice Aeneas.Std.U8} (hr : Region m (.obj nb o) s.val) (hne : c ≠ nb) {x : U64}
    (hx : x = UInt.ofNat 64 s.val.length) :
    ∃ m1 m2, (Mem.store (.obj c 0) (Ptr.obj nb o)).run m = .ok ((), m1) ∧
      (Ptr.add (.obj c 0) 1 8).run m1 = .ok (.obj c 8, m1) ∧
      (Mem.store (.obj c 8) x).run m1 = .ok ((), m2) ∧
      Moved m m2 [] [] (Span (.obj c 0) 16) ∧ BstrIn m2 (.obj c 0) s := by
  obtain ⟨_, _, he, hok⟩ := hw
  cases he
  obtain ⟨blk, hb⟩ : ∃ blk, m.blocks[c]? = some blk := by
    unfold AccessOk at hok
    split at hok
    · exact ⟨_, by assumption⟩
    · exact hok.elim
  have hp1 : (CVal.encode (Ptr.obj nb o)).size = 8 := CStr.size_encode_ptr _
  have hp2 : (CVal.encode x).size = 8 := CStr.size_encode_uint _
  have hok' := hok
  unfold AccessOk at hok'
  rw [hb] at hok'
  obtain ⟨hl, -, hn, hro, hal⟩ := hok'
  have hal' : blk.align % 8 = 0 := by omega
  have h1 : (wr m c 0 (CVal.encode (Ptr.obj nb o))).blocks[c]? =
      some { blk with data := Equiv.write blk.data 0 (CVal.encode (Ptr.obj nb o)) } := by
    rw [wr_getElem?]; simp [hb]
  have hs1 : (Equiv.write blk.data 0 (CVal.encode (Ptr.obj nb o))).size = blk.data.size := by
    rw [Loop.size_write]
  have h2 : (wr (wr m c 0 (CVal.encode (Ptr.obj nb o))) c 8 (CVal.encode x)).blocks[c]? =
      some { blk with data := Equiv.write (Equiv.write blk.data 0 (CVal.encode (Ptr.obj nb o))) 8 (CVal.encode x) } := by
    rw [wr_getElem?]; simp [h1]
  have hm : Moved m (wr (wr m c 0 (CVal.encode (Ptr.obj nb o))) c 8 (CVal.encode x)) [] [] (Span (.obj c 0) 16) :=
    (moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, by omega, by omega⟩).trans
      (moved_wr_at _ _ _ fun j h1 h2 => ⟨rfl, by omega, by omega⟩)
  refine ⟨wr m c 0 (CVal.encode (Ptr.obj nb o)), _, ?_, ?_, ?_, hm, ?_⟩
  · rw [run_store_if _ _ _ _ rfl, if_pos]
    unfold AccessOk
    rw [hb, hp1]
    exact ⟨hl, by omega, by push_cast; omega, fun _ => hro rfl, .inr ⟨rfl, hal'⟩⟩
  · have := run_add (off := 0) (es := 1) (i := 8) h1 hl (by omega) (by rw [hs1]; push_cast; omega)
    simpa using this
  · rw [run_store_if _ _ _ _ rfl, if_pos]
    unfold AccessOk
    rw [h1, hp2]
    exact ⟨hl, by omega, by rw [hs1]; push_cast; omega, fun _ => hro rfl, .inr ⟨rfl, hal'⟩⟩
  · refine ⟨c, 0, _, rfl, ?_, ?_, CStr.isBstr_mk (b := nb) (o := o)
      (hm.region (by simp) (fun j hj => hne hj.1.symm) hr), ?_⟩
    · unfold AccessOk
      rw [h2]
      exact ⟨hl, by omega, by rw [Loop.size_write, hs1]; exact hn, fun _ => hro rfl, .inr ⟨rfl, hal'⟩⟩
    · show bytesAt _ c 0 16 = CVal.encode (Ptr.obj nb o) ++ CVal.encode (UInt.ofNat 64 s.val.length)
      rw [← hx]
      have e1 := bytesAt_wr_in (wr m c 0 (CVal.encode (Ptr.obj nb o))) c 8 8 (CVal.encode x) 8 h1 (by omega)
        (by omega) (by rw [hp2]) (by rw [hs1]; push_cast; omega)
      have e2 := bytesAt_wr_beside (wr m c 0 (CVal.encode (Ptr.obj nb o))) c 8 (CVal.encode x) c 0 8 (by omega)
        (by simp [ApartAt])
      have e3 := bytesAt_wr_in m c 0 0 (CVal.encode (Ptr.obj nb o)) 8 hb (by omega)
        (by omega) (by rw [hp1]) (by push_cast; omega)
      have e4 : ∀ M : Mem, bytesAt M c 0 16 = bytesAt M c 0 8 ++ bytesAt M c 8 8 := fun M => by
        simp only [bytesAt, Int.toNat_zero, Nat.zero_add]
        rw [show (8 : Int).toNat = 8 from rfl, Array.extract_append_extract]
        rfl
      rw [e4, e1, e2, e3]
      simp only [Int.sub_self, Int.toNat_zero, Nat.zero_add]
      congr 1
      all_goals exact Array.extract_eq_self_of_le (by omega)
    · intro b1 o1 b2 o2 h3 h4
      cases h3
      have h5 := (CStr.isBstr_mk (m := wr (wr m c 0 (CVal.encode (Ptr.obj nb o))) c 8 (CVal.encode x)) (b := nb) (o := o)
        (hm.region (by simp) (fun j hj => hne hj.1.symm) hr))
      have h6 : Agg.get Ptr ⟨CVal.encode (Ptr.obj nb o) ++ CVal.encode (UInt.ofNat 64 s.val.length)⟩ 0 = .ok (.obj nb o) := by
        show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj nb o) ++
          CVal.encode (UInt.ofNat 64 s.val.length)).extract 0 (0 + 8)) = _
        rw [CStr.extract_append_left _ _ _ (CStr.size_encode_ptr _), CStr.decode_encode_obj]
      rw [h6] at h4
      cases h4
      exact hne

/-- A length C keeps as an `int`, as the `bstr` has it. -/
theorem toU_len {x : Aeneas.Std.I32} {k : Nat} (h : (k : Int) = x.val) :
    SInt.toU 64 (imI32 x) = UInt.ofNat 64 k := by
  have e : imI32 x = SInt.ofInt 32 k := by
    rw [h]
    show (⟨x.bv⟩ : Achates.I32) = ⟨BitVec.ofInt 32 x.bv.toInt⟩
    rw [BitVec.ofInt_toInt]
  have hk : k < 2 ^ 31 := by
    have := x.bv.toInt_lt
    change x.val < 2 ^ (32 - 1) at this
    omega
  rw [e]
  show (⟨BitVec.ofInt 64 (SInt.toInt (SInt.ofInt 32 k))⟩ : U64) = ⟨BitVec.ofNat 64 k⟩
  have : SInt.toInt (SInt.ofInt 32 k) = k := by
    show (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega
  rw [this, BitVec.ofInt_natCast]

/-! ## The state of the search -/

namespace StreamGen
open rmpv_stream

variable {init : Achates.M Unit} {wd : World} {K : Nat → Prop} {d : Nat} {m0 m M M1 M' : Mem} {N0 N L : List Nat}
  {v v' : stream_h.Stream} {s : Ptr} {c nb : Nat} {data : Aeneas.Std.Slice Aeneas.Std.U8}

/-- The stream after a step that wrote no byte of its blocks. -/
theorem After.quiet {W W' : Nat → Nat → Prop} (h : After wd K d m0 s N W M v) (hk : KeptIn init K M)
    (hm : Moved M M' [] [] W') (hK : ∀ i j, W' i j → ¬ K i)
    (hN : ∀ N', Moved m0 M N N' W → ∀ i ∈ N', ∀ j, ¬ W' i j) (hW : ∀ i j, W' i j → W i j) :
    After wd K d m0 s N W M' v ∧ KeptIn init K M' := by
  obtain ⟨N', ht, hmv⟩ := h
  refine ⟨⟨N', ht.moved hm (hk.off (by simp) hK) fun i hi => ⟨by simp, hN N' hmv i hi⟩, hmv.trans ?_⟩,
    hk.moved hm (by simp) hK⟩
  exact hm.widen (by simp) (by simp) (fun _ h => .inr h) (fun _ h hn => absurd h hn) (fun i j h => .inr (hW i j h))

/-- One call after another. -/
theorem After.next {W : Nat → Nat → Prop} {N' : List Nat} {v' : stream_h.Stream} (hm : Moved m0 M N N' W)
    (h : After wd K d M s N' Nowhere M' v') : After wd K d m0 s N W M' v' := by
  obtain ⟨N2, h1, h2⟩ := h
  exact ⟨N2, h1, hm.own_after h2⟩

/-- While a table is searched for the start of `data`: the stream is `v`, the
function wrote only its own objects `L`, and the `bstr` in the one at `c`
holds `data`. -/
structure Search (init : Achates.M Unit) (wd : World) (K : Nat → Prop) (d : Nat) (m0 : Mem) (s : Ptr)
    (N0 L : List Nat) (c : Nat) (data : Aeneas.Std.Slice Aeneas.Std.U8) (v : stream_h.Stream) (M : Mem) : Prop where
  after : After wd K d m0 s N0 (InBlocks L) M v
  kept : KeptIn init K M
  view : BstrIn M (.obj c 0) data

/-- A callee that wrote nothing. -/
theorem Search.quiet (h : Search init wd K d m0 s N0 L c data v M) (hu : Unchanged M M') :
    Search init wd K d m0 s N0 L c data v M' := by
  obtain ⟨h1, h2⟩ := h.after.quiet h.kept (moved_unchanged hu [] Nowhere) (fun _ _ h => h.elim)
    (fun _ _ _ _ _ h => h) (fun _ _ h => h.elim)
  exact ⟨h1, h2, h.view.frame fun i hi => by rw [hu.2.1 i hi, Array.getElem?_eq_getElem hi]⟩

/-- A call that fills the function's own object `nb`; the port has an array.
`S` is what else the call leaves, as how the world is seen. -/
theorem Locals.read_seen {α γ δ : Type} (hl : Locals init wd K d m0 s v N0 L m) (hb : nb ∈ L) (hc : c ∈ L)
    {k sz al : Nat} (hw : Host.Writable m (.obj nb 0) k 1) (hw2 : Host.Writable m (.obj c 0) sz al)
    {f : δ → stream_h.Stream} {len : Int} {t : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t' : δ → List Aeneas.Std.U8}
    {S : Mem → δ → Prop} {cc : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => (Got (.obj nb 0) len t x m' (fx y) (t' y) ∧ S m' y) ∧
      After wd K d m s N0 (Span (.obj nb 0) (SInt.toInt x).toNat) m' (f y)) cc m g)
    (hmono : FuelMono cc)
    (hk : ∀ M y, g = .ok y → 0 ≤ (fx y).val → BufFilled M (.obj nb 0) len (fx y).val t (t' y) →
      After wd K d m s N0 (InBlocks L) M (f y) → KeptIn init K M → Host.Writable M (.obj c 0) sz al → S M y →
      Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => cc fu >>= kc fu) m (Aeneas.Std.bind g rk) := by
  refine Sim.call h hmono ?_
  rintro x M y hg ⟨⟨⟨h1, h2, h3⟩, hs⟩, N', hT, hm⟩
  have hx : x = imI32 (fx y) := by rw [h1]; exact (imI32_i32 x).symm
  have hv : SInt.toInt x = (fx y).val := by rw [h1]; rfl
  rw [hv] at h2 h3
  rw [hx]
  refine hk M y hg h2 h3 ⟨N', hT, hm.widen (fun _ h => h) (fun _ h => h) (fun _ h => .inl h) (fun _ h _ => h)
    fun i j h => .inr ?_⟩ (hl.kept.moved hm (fun i hi => (hl.tree.apart i hi).2) fun i j h => ?_)
    (hw2.moved hm fun b o he => ?_) hs
  · exact h.1 ▸ hb
  · exact h.1 ▸ (hl.apart nb hb).2.1
  · cases he
    exact (hl.apart c hc).1

/-- A call that fills the function's own object `nb`; the port has an array. -/
theorem Locals.read {α γ δ : Type} (hl : Locals init wd K d m0 s v N0 L m) (hb : nb ∈ L) (hc : c ∈ L)
    {k sz al : Nat} (hw : Host.Writable m (.obj nb 0) k 1) (hw2 : Host.Writable m (.obj c 0) sz al)
    {f : δ → stream_h.Stream} {len : Int} {t : List Aeneas.Std.U8} {fx : δ → Aeneas.Std.I32}
    {t' : δ → List Aeneas.Std.U8}
    {cc : Nat → Achates.M Achates.I32} {g : Aeneas.Std.Result δ} {kc : Nat → Achates.I32 → Achates.M α}
    {rk : δ → Aeneas.Std.Result γ} {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (h : Equal (fun x m' y => Got (.obj nb 0) len t x m' (fx y) (t' y) ∧
      After wd K d m s N0 (Span (.obj nb 0) (SInt.toInt x).toNat) m' (f y)) cc m g)
    (hmono : FuelMono cc)
    (hk : ∀ M y, g = .ok y → 0 ≤ (fx y).val → BufFilled M (.obj nb 0) len (fx y).val t (t' y) →
      After wd K d m s N0 (InBlocks L) M (f y) → KeptIn init K M → Host.Writable M (.obj c 0) sz al →
      Sim P0 (fun fu => kc fu (imI32 (fx y))) M (rk y)) :
    Sim P0 (fun fu => cc fu >>= kc fu) m (Aeneas.Std.bind g rk) :=
  hl.read_seen hb hc hw hw2 (S := fun _ _ => True)
    (h.weaken fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩) hmono fun M y h1 h2 h3 h4 h5 h6 _ => hk M y h1 h2 h3 h4 h5 h6

/-- The `bstr` of what was read, made in the function's own object `c`. The
stores leave the world outside as it was. -/
theorem Search.start_seen (h : After wd K d m s N0 (InBlocks L) M v) (hk : KeptIn init K M)
    (hl : Locals init wd K d m0 s v' N0 L m) (hc : c ∈ L)
    (hw : Host.Writable M (.obj c 0) 16 8) (hr : Region M (.obj nb 0) data.val) (hne : c ≠ nb) {x : U64}
    (hx : x = UInt.ofNat 64 data.val.length) {α γ : Type} {kc : Nat → Achates.M α} {r : Aeneas.Std.Result γ}
    {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (hs : ∀ M', Search init wd K d m s N0 L c data v M' → M'.world = M.world → Sim P0 kc M' r) :
    Sim P0 (fun fu => Mem.store (.obj c 0) (Ptr.obj nb 0) >>= fun _ => Ptr.add (.obj c 0) 1 8 >>= fun p =>
      Mem.store p x >>= fun _ => kc fu) M r := by
  obtain ⟨m1, m2, h1, h2, h3, h4, h5⟩ := hw.bstr_made hr hne hx
  refine Sim.step h1 (Sim.step h2 (Sim.step h3 (hs m2 ?_
    (((by inward : Inward _) _ _ _ h3).trans (((by inward : Inward _) _ _ _ h2).trans ((by inward : Inward _) _ _ _ h1))))))
  have hcN : ∀ N', Moved m M N0 N' (InBlocks L) → c ∉ N' := fun N' hm hi => by
    rcases hm.own c hi with h | h
    · exact (hl.apart c hc).1 h
    · exact absurd (hl.apart c hc).2.2 (by omega)
  obtain ⟨g1, g2⟩ := h.quiet hk h4 (fun i j h => h.1 ▸ (hl.apart c hc).2.1)
    (fun N2 h2 i hi j h => hcN N2 h2 (h.1 ▸ hi)) (fun i j h => h.1 ▸ hc)
  exact ⟨g1, g2, h5⟩

/-- The `bstr` of what was read, made in the function's own object `c`. -/
theorem Search.start (h : After wd K d m s N0 (InBlocks L) M v) (hk : KeptIn init K M)
    (hl : Locals init wd K d m0 s v' N0 L m) (hc : c ∈ L)
    (hw : Host.Writable M (.obj c 0) 16 8) (hr : Region M (.obj nb 0) data.val) (hne : c ≠ nb) {x : U64}
    (hx : x = UInt.ofNat 64 data.val.length) {α γ : Type} {kc : Nat → Achates.M α} {r : Aeneas.Std.Result γ}
    {P0 : α → Mem → Aeneas.Std.Result γ → Prop}
    (hs : ∀ M', Search init wd K d m s N0 L c data v M' → Sim P0 kc M' r) :
    Sim P0 (fun fu => Mem.store (.obj c 0) (Ptr.obj nb 0) >>= fun _ => Ptr.add (.obj c 0) 1 8 >>= fun p =>
      Mem.store p x >>= fun _ => kc fu) M r :=
  Search.start_seen h hk hl hc hw hr hne hx fun M' h _ => hs M' h

/-! ## The port's side -/

open Aeneas.Std in
/-- A checked signed difference that returns. -/
theorem isub_ok {ty} {x y z : IScalar ty} (h : (x - y : Result (IScalar ty)) = .ok z) :
    z.val = x.val - y.val := by
  have h' := @IScalar.sub_equiv ty x y
  rw [h, Result.match.ok] at h'
  exact h'.2.1

/-- The first `i` bytes of an array the port got back from a callee. -/
theorem port_array_take {n i : Aeneas.Std.Usize} {a : Aeneas.Std.Array Aeneas.Std.U8 n}
    {q : Aeneas.Std.Slice Aeneas.Std.U8} (hq : q.val.length = n.val) (h : i.val ≤ q.val.length) :
    ∃ z, Aeneas.Std.core.array.Array.index
        (Aeneas.Std.core.ops.index.IndexSlice (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8))
        (Aeneas.Std.Array.from_slice a q) { «end» := i } = .ok z ∧ z.val = q.val.take i.val := by
  have h1 : (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.from_slice a q)).val = q.val := by
    unfold Aeneas.Std.Array.from_slice
    simp [hq]
  simp only [Aeneas.Std.core.array.Array.index, Aeneas.Std.core.ops.index.IndexSlice, Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos (by change _ ≤ (Aeneas.Std.Array.to_slice _).val.length; rw [h1]; exact h)]
  refine ⟨_, rfl, ?_⟩
  simp only [Aeneas.Std.Slice.from_val, h1]
  simp [List.slice]

/-- What a copy out of the ring gives is no more than the ring's end. -/
theorem port_copy_le {v : stream_h.Stream} {dst : Aeneas.Std.Slice Aeneas.Std.U8} {len pos : Aeneas.Std.I32}
    {y : Aeneas.Std.I32 × Aeneas.Std.Slice Aeneas.Std.U8} (h : stream.ring_copy v dst len pos = .ok y) :
    y.1.val ≤ v.buf_end.val := by
  unfold stream.ring_copy at h
  obtain ⟨_, h1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨p1, hp1, h⟩ := Equiv.bind_eq_ok h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h; subst h; exact Int.natCast_nonneg _
  obtain ⟨p2, hp2, h⟩ := Equiv.bind_eq_ok h
  split at h
  · simp only [Aeneas.Std.Result.ok.injEq] at h; subst h; exact Int.natCast_nonneg _
  obtain ⟨p3, hp3, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨av, h_avail, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨n3, hn3, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨l1, hl1, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨⟨d1, k1, l2, q1⟩, hc, h⟩ := Equiv.bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  have hlen : 0 ≤ len.val := by
    unfold Aeneas.Std.massert at h1
    split at h1
    · rename_i hc; simpa using hc
    · simp at h1
  have e1 : l1.val ≤ v.buf_end.val := by
    simp only [Aeneas.Std.lift, Aeneas.Std.Result.ok.injEq] at hp3 h_avail hn3 hp2
    subst hp3 h_avail hn3 hp2
    have w := ImageOmega.wsub32 v.buf_end (Aeneas.Std.IScalar.hcast .U32 pos)
    rename_i g
    have g' : (Aeneas.Std.IScalar.hcast .U32 pos : Aeneas.Std.U32).val ≤ v.buf_end.val := by simpa using g
    have hle : (Aeneas.Std.core.num.U32.wrapping_sub v.buf_end (Aeneas.Std.IScalar.hcast .U32 pos)).val ≤ v.buf_end.val := by
      have hb := v.buf_end.bv.isLt
      change v.buf_end.val < 2 ^ 32 at hb
      omega
    split at hl1
    · simp only [Aeneas.Std.Result.ok.injEq] at hl1
      subst hl1
      have w1 := ImageOmega.i32_u32 (Aeneas.Std.core.num.U32.wrapping_sub v.buf_end (Aeneas.Std.IScalar.hcast .U32 pos))
      omega
    · rename_i g2
      simp only [Aeneas.Std.Result.ok.injEq] at hl1
      subst hl1
      have w1 := (ImageOmega.u32_i32 len).1 hlen
      have g3 := g2
      rw [gt_iff_lt, Aeneas.Std.UScalar.lt_equiv] at g3
      omega
  have e2 : k1.val + l2.val = l1.val := by
    split at hc
    · obtain ⟨_, -, hc⟩ := Equiv.bind_eq_ok hc
      split at hc
      · iterate 4 obtain ⟨_, -, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨cp, -, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨_, -, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨⟨_, _⟩, -, hc⟩ := Equiv.bind_eq_ok hc
        simp only [Aeneas.Std.uncurry_apply_pair] at hc
        iterate 6 obtain ⟨_, -, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨x1, g1, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨x2, g2, hc⟩ := Equiv.bind_eq_ok hc
        obtain ⟨x3, g3, hc⟩ := Equiv.bind_eq_ok hc
        simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨-, rfl, rfl, -⟩ := hc
        have w1 := Equiv.iadd_ok g1
        have w2 := isub_ok g2
        have : (0#i32 : Aeneas.Std.I32).val = 0 := rfl
        omega
      · simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hc
        obtain ⟨-, rfl, rfl, -⟩ := hc
        simp
    · simp only [Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨-, rfl, rfl, -⟩ := hc
      simp
  split at h
  · iterate 7 obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨⟨_, _⟩, -, h⟩ := Equiv.bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    iterate 4 obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
    obtain ⟨x1, g1, h⟩ := Equiv.bind_eq_ok h
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have w1 := Equiv.iadd_ok g1
    dsimp only
    omega
  · rename_i g
    simp only [Aeneas.Std.Result.ok.injEq] at h
    subst h
    have : l2.val = 0 := by simpa using g
    dsimp only
    omega

theorem port_peek_le {H : Type} {inst : host.Host H} {h h1 : H} {v v' : stream_h.Stream}
    {t t' : Aeneas.Std.Slice Aeneas.Std.U8} {n x : Aeneas.Std.I32}
    (hp : stream.stream_read_peek inst h v t n = .ok (x, h1, v', t')) : x.val ≤ v'.buf_end.val := by
  unfold stream.stream_read_peek at hp
  obtain ⟨⟨a, h2, v2⟩, -, hp⟩ := Equiv.bind_eq_ok hp
  simp only [Aeneas.Std.uncurry_apply_pair] at hp
  obtain ⟨i, -, hp⟩ := Equiv.bind_eq_ok hp
  obtain ⟨⟨z, t2⟩, h3, hp⟩ := Equiv.bind_eq_ok hp
  simp only [Aeneas.Std.uncurry_apply_pair, Aeneas.Std.Result.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, -, rfl, -⟩ := hp
  exact port_copy_le h3

/-- The position and a little more is a number: C adds where the ring ends first. -/
theorem port_tell_add {v : stream_h.Stream} {t k : Aeneas.Std.I64} (h : stream.stream_tell v = .ok t)
    (h0 : 0 ≤ k.val) (hk : k.val ≤ v.buf_end.val) : ∃ z : Aeneas.Std.I64, (t + k : Aeneas.Std.Result Aeneas.Std.I64) = .ok z ∧ z.val = t.val + k.val := by
  unfold stream.stream_tell at h
  obtain ⟨a, ha, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨b, hb, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨e, he, h⟩ := Equiv.bind_eq_ok h
  simp only [Aeneas.Std.lift, Aeneas.Std.Result.ok.injEq] at ha he
  subst ha he
  have w1 := Equiv.iadd_ok hb
  have w2 := ImageOmega.i64_u32 v.buf_cur
  have w3 := ImageOmega.i64_u32 v.buf_end
  have w4 := isub_ok h
  have w5 := b.bv.toInt_lt
  have w6 := t.bv.le_toInt
  change b.val < _ at w5
  change _ ≤ t.val at w6
  refine spec_exists (Aeneas.Std.IScalar.add_spec ?_ ?_)
  · rw [Aeneas.Std.IScalar.min_def]
    change -2 ^ (64 - 1) ≤ t.val at w6
    change -2 ^ (64 - 1) ≤ _
    omega
  · rw [Aeneas.Std.IScalar.max_def]
    change b.val < 2 ^ (64 - 1) at w5
    change _ ≤ (2 : Int) ^ (64 - 1) - 1
    omega

/-- The place both sides move on to: `z` past the position. -/
theorem port_tell_next {v : stream_h.Stream} {t : Achates.I64} {z : Aeneas.Std.Usize}
    (h : stream.stream_tell v = .ok (Equiv.i64 t)) (hz : z.val ≤ v.buf_end.val) :
    (Equiv.i64 t + Aeneas.Std.UScalar.hcast .I64 z : Aeneas.Std.Result Aeneas.Std.I64) =
      .ok (Equiv.i64 (UInt.toS 64 (SInt.toU 64 t + UInt.ofNat 64 z.val))) := by
  have hb := ImageOmega.u32_lt v.buf_end
  have h1 : (Aeneas.Std.UScalar.hcast .I64 z : Aeneas.Std.I64).val = z.val := by
    rw [Aeneas.Std.UScalar.hcast_val_eq]
    change Int.bmod _ (2 ^ 64) = _
    rw [Int.bmod_def]
    omega
  obtain ⟨w, hw, hv⟩ := port_tell_add h (by rw [h1]; omega) (by rw [h1]; omega)
  rw [hw]
  congr 1
  rw [ImageOmega.eq_i, hv, h1]
  have h2 := ImageOmega.i64_in w
  rw [hv, h1] at h2
  obtain ⟨t⟩ := t
  have h3 : (Equiv.i64 (UInt.toS 64 (SInt.toU 64 ⟨t⟩ + UInt.ofNat 64 z.val))).val = (t + BitVec.ofNat 64 z.val).toInt := by
    show ((BitVec.ofInt 64 t.toInt + BitVec.ofNat 64 z.val).setWidth 64).toInt = _
    rw [BitVec.ofInt_toInt, BitVec.setWidth_eq]
  rw [h3, BitVec.toInt_add, BitVec.toInt_ofNat']
  change _ ≤ t.toInt + _ ∧ t.toInt + _ < _ at h2
  change t.toInt + _ = _
  simp only [Int.bmod_def]
  omega

end StreamGen
end Equiv
