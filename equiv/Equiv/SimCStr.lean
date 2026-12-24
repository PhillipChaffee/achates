import Equiv.SimTactic
import Equiv.CStrViews
import Equiv.Measure

/-!
# The parts of a path in place

`mp_basename (path)` returns a pointer into `path`, and `mp_dirname (path)`
measures it: `ret.len = mp_basename (path) - path`. For the difference to
be the port's length, the pointer must lie inside the string or at its
end. `TailIn` and `CTail` (`Equiv/CStrViews.lean`) say so, and the scripts
here prove them:

* `sim_after_last`: a `bstr` function that finds the last of a byte with
  one callee and returns what is after it with another
  (`mp_basename_bstr`);
* `sim_start_of`: a function that makes a `bstr` of its C string argument,
  hands it to such a function, and returns the start of what it gets
  (`mp_basename`);
* `sim_measured`: a function that measures such a pointer from the start of
  the string and returns the bytes before it, or a literal where there are
  none (`mp_dirname`). The port takes `bstr0 (path)` first, a call the C
  side does not make (`bstr0_ok`), so the callee gets the string's content
  where C passes the string (`IsCStr.content`).
-/

namespace Equiv
open Achates

/-! ## The content of a C string -/

/-- The port's `bstr0` returns, and gives the bytes before the first NUL. -/
theorem bstr0_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ y, rmpv_misc.bstr.bstr0 s = .ok y ∧ y.val = Loop.cnt s.val := by
  have hle : (Loop.cnt s.val).length ≤ s.val.length := Loop.cnt_length_le s.val
  have hx : ∃ y, rmpv_misc.bstr.bstr0 s = .ok y := by
    simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, strlen_cnt,
      Aeneas.Std.bind_ok, Aeneas.Std.core.slice.index.Slice.index,
      Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
    rw [if_pos (by rw [Aeneas.Std.UScalar.ofNatCore_val_eq]; exact hle)]
    exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy, bstr0_cnt hy⟩

/-- A C string argument is a C string of its content too. -/
theorem IsCStr.content {m : Mem} {p : Ptr} {s y : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m p s) (hy : rmpv_misc.bstr.bstr0 s = .ok y) : IsCStr m p y := by
  obtain ⟨b, o, c, rfl, h_len, h_cut, -, -, -, h_nul⟩ := IsCStr.elim h
  have hc : rmpv_misc.bstr.bstr0 s = .ok c := by
    simp only [rmpv_misc.bstr.bstr0, rmpv_misc.clib.cstr, rmpv_misc.clib.strlen, h_len,
      Aeneas.Std.bind_ok, h_cut]
  rw [hc] at hy
  injection hy with hy
  subst hy
  exact h_nul.1

/-- The bytes of a C string argument's content. -/
theorem IsCStr.region {m : Mem} {p : Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsCStr m p s) : Region m p s.val := by
  obtain ⟨b, o, rfl⟩ := region_obj h
  have h1 := Loop.region_take h s.val.length
  simpa using h1

theorem cnt_cnt (l : List Aeneas.Std.U8) : Loop.cnt (Loop.cnt l) = Loop.cnt l := by
  unfold Loop.cnt
  rw [List.takeWhile_takeWhile]
  simp

/-! ## A view inside its argument -/

theorem TailIn.self {m : Mem} {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr m a s) :
    TailIn a s a s := by
  obtain ⟨-, p, hp, -, hr⟩ := h
  obtain ⟨b, o, rfl⟩ := region_obj hr
  exact fun _ => ⟨b, o, 0, hp, by simpa using hp, by simp, Nat.zero_le _⟩

/-- What `Tail` says, which leaves out that the end lies inside. -/
theorem TailIn.tail {a r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} (h : TailIn a s r y) :
    Tail a s r y := by
  intro hs
  obtain ⟨b, o, k, ha, hr, hy, -⟩ := h hs
  exact ⟨b, o, k, ha, hr, hy, fun h0 => absurd h0 (by decide)⟩

/-- The end of a view from a position inside it. -/
theorem TailAt.tailIn {a r : Agg} {s y : Aeneas.Std.Slice Aeneas.Std.U8} {j : Int} {e : I32}
    (h : TailAt a s r y j e) (he : e = UInt.toS 32 (UInt.ofNat 64 s.length)) (h0 : 0 ≤ j)
    (h1 : j ≤ s.length) : TailIn a s r y := by
  intro hs
  obtain ⟨b, o, k, ha, hr, hy, hk⟩ := h he hs
  exact ⟨b, o, k, ha, hr, hy, by have := hk h0 h1; omega⟩

theorem SameBlock.self {m : Mem} {a : Agg} {s : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : IsBstr m a s) : SameBlock [a] a := by
  obtain ⟨-, p, hp, -, hr⟩ := h
  obtain ⟨b, o, rfl⟩ := region_obj hr
  exact ⟨a, List.mem_singleton.mpr rfl, b, o, o, hp, hp⟩

/-! ## A view of a C string argument -/

/-- A view a callee returned that points into the block of a C string of
the caller's, as a view of the caller's memory. -/
theorem St.view_ptr {m M : Mem} {n : Nat} {fr : List Slot}
    (hS : St (Still m n) m.blocks.size fr M) {p : Ptr} {r : Agg} {bs : List Aeneas.Std.U8}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsBstr M r y) (hb : PtrBlock [p] r)
    (hp : Region m p bs) : IsBstr m r y := by
  obtain ⟨hsz, q, hq, hl, hr⟩ := h
  obtain ⟨b, o, o', hpo, hrg⟩ := hb
  obtain rfl : .obj b o = p := by simpa using hpo
  obtain rfl : q = .obj b o' := by rw [hq] at hrg; exact Except.ok.inj hrg
  refine ⟨hsz, _, hq, hl, hS.region_back hr ?_⟩
  obtain ⟨_, _, _, he, hb', -⟩ := hp
  cases he
  exact (Array.getElem?_eq_some_iff.mp hb').1

/-- The value C makes of a pointer to a string and a length, as a view of
the string's first bytes. -/
theorem isBstr_prefix {m : Mem} {v : Agg} {p : Ptr} {k : Nat} {bs : List Aeneas.Std.U8}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} (hsz : v.bytes.size = 16)
    (hp : Agg.get Ptr v 0 = .ok p) (hn : Agg.get U64 v 8 = .ok (UInt.ofNat 64 k))
    (hr : Region m p bs) (hk : k ≤ bs.length) (hy : y.val = bs.take k) : IsBstr m v y := by
  have hl : y.length = k := by
    simp only [Aeneas.Std.Slice.length, hy, List.length_take]
    omega
  obtain ⟨b, o, rfl⟩ := region_obj hr
  exact ⟨hsz, _, hp, by rw [hl]; exact hn, by rw [hy]; exact Loop.region_take hr k⟩

/-- The port's `bstr0` of a slice with no NUL in it. -/
theorem bstr0_whole {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : Loop.cnt s.val = s.val) :
    rmpv_misc.bstr.bstr0 s = .ok s := by
  obtain ⟨y, hy, hv⟩ := bstr0_ok s
  rw [hy, (Aeneas.Std.Slice.eq_iff _ _).mpr (hv.trans h)]

/-! ## The port's arithmetic on lengths -/

/-- `a - b` of the lengths of a slice and of its end from byte `k` on. -/
theorem len_sub_end {s y : Aeneas.Std.Slice Aeneas.Std.U8} {k : Nat} (hy : y.val = s.val.drop k)
    (hk : k ≤ s.val.length) :
    ∃ d : Aeneas.Std.Usize, (Aeneas.Std.Slice.len s - Aeneas.Std.Slice.len y :
      Aeneas.Std.Result Aeneas.Std.Usize) = .ok d ∧ d.val = k := by
  have h1 : (Aeneas.Std.Slice.len s).bv.toNat = s.val.length := by simp
  have h2 : (Aeneas.Std.Slice.len y).bv.toNat = s.val.length - k := by
    have : (Aeneas.Std.Slice.len y).bv.toNat = y.val.length := by simp
    rw [this, hy, List.length_drop]
  refine ⟨_, usub_ok _ _ (by omega), ?_⟩
  show (_ - _ : BitVec _).toNat = k
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

/-- `&s[..d]` with `d` in range. -/
theorem index_to_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (d : Aeneas.Std.Usize)
    (h : d.val ≤ s.val.length) :
    ∃ y, Aeneas.Std.core.slice.index.Slice.index
      (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
      { «end» := d } = .ok y ∧ y.val = s.val.take d.val := by
  simp only [Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
  rw [if_pos h]
  exact ⟨_, rfl, by rw [Aeneas.Std.Slice.from_val]; simp [List.slice]⟩

/-- The C side's test of a length against 0. -/
theorem len_test {k : Nat} (h : k < 2 ^ 64) :
    (UInt.ofNat 64 k == SInt.toU 64 (0 : I32)) = decide (k = 0) := by
  have h0 : SInt.toU 64 (0 : I32) = (⟨0#64⟩ : U64) := by decide
  rw [h0]
  show decide ((⟨BitVec.ofNat 64 k⟩ : U64) = ⟨0#64⟩) = decide (k = 0)
  congr 1
  rw [c_ueq]
  refine propext ⟨fun h1 => ?_, fun h1 => by rw [h1]⟩
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  omega

end Equiv

/-! ## The scripts -/

open Lean in
set_option hygiene false in
/-- A function that finds the last of a byte in its `bstr` argument (the
callee of the theorem `hf`) and returns what comes after it (the callee of
`hc`), or the argument where the byte is not there. `h` is the argument's
hypothesis, `s` the port's slice, `r` the port's function. Its callers
state the theorem with where the view lies, each as it needs it: a leaf
has all of these facts. -/
macro "sim_after_last " h:ident s:ident " find " hf:ident " cut " hc:ident " port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    obtain ⟨h_size, _, h_ptr, h_len, h_reg⟩ := $h
    obtain ⟨_, _, rfl⟩ := Equiv.region_obj h_reg
    sim_unfold
    sim_begin
    sim_steps
    sim_port [$r:ident, Aeneas.Std.lift, Equiv.result_bind_ok]
    sim_call $hf
    rintro sep _ _ hpos ⟨hU, rfl⟩
    replace hS := hS.call hU
    sim_steps
    · refine hS.left rfl (if_pos ((Equiv.i32_neg_iff _).mpr (of_decide_eq_true hc)))
        fun M' hU' => ?_
      have hB := hview.still hU'
      have hb := Equiv.SameBlock.self hview
      have ht := Equiv.TailIn.self hview
      have ht' := ht.tail
      sim_facts
    · have hn : ¬ Equiv.i32 sep < 0#i32 := fun hlt =>
        hc (decide_eq_true ((Equiv.i32_neg_iff _).mp hlt))
      have hadd : (Equiv.i32 sep + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) =
          .ok (Equiv.i32 x) := Equiv.i32_add hx
      sim_port [if_neg hn, hadd, Aeneas.Std.lift, Equiv.result_bind_ok,
        ← Equiv.Loop.i32_toS_len]
      sim_call $hc
      rintro t _ y hy ⟨hU, hB, hb, ht⟩
      replace hS := hS.call hU
      sim_steps
      have hlt := Equiv.bstrrchr_lt hpos
      have hge : ¬ sep.toInt < 0 := fun hlt => hc (decide_eq_true hlt)
      have hval := (Equiv.sadd_int hx).1
      rw [show (1 : Achates.I32).toInt = 1 from rfl] at hval
      refine hS.left rfl rfl fun M' hU' => ?_
      replace hB := (hS.view hB hb hview).still hU'
      replace ht := ht.tailIn rfl (show (0 : Int) ≤ x.toInt by omega)
        (show x.toInt ≤ (($s).val.length : Int) by
          have : (Equiv.i32 sep).val = sep.toInt := rfl
          omega)
      have ht' := ht.tail
      sim_facts))

open Lean in
set_option hygiene false in
/-- A function that makes a `bstr` of its C string argument (the callee of
`hv`), hands it to a callee that returns a view inside it (`he`), and
returns where that starts. `h` is the argument's hypothesis, `r` the
port's function. -/
macro "sim_start_of " h:ident " view " hv:ident " tail " he:ident " port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    sim_begin
    sim_steps
    sim_port [$r:ident]
    sim_call $hv
    rintro t1 _ y1 hy1 ⟨hU, hB, hb, hst⟩
    replace hS := hS.call hU
    replace hB := hS.view_ptr hB hb ($h).region
    sim_call $he
    rintro t2 _ y2 hy2 ⟨hU, hB2, hb2, ht⟩
    replace hS := hS.call hU
    obtain ⟨-, q, hq, -⟩ := hB2
    sim_steps
    exact hS.ret rfl fun hU' => ⟨hU', Equiv.ctail_of_tail hst hq hy1 ht⟩))

open Lean in
set_option hygiene false in
/-- A function that measures the pointer a callee returns into its C string
argument (`ht`) from the start of the string, and returns the bytes before
it, or the literal of the static object `h_static_0` where there are none
(the callee of `hv` makes a `bstr` of it). `h` is the argument's
hypothesis, `hl` that it is shorter than 2^31 bytes, `s` the port's slice,
`r` the port's function and `lit` its literal. -/
macro "sim_measured " h:ident s:ident hl:ident " tail " ht:ident " view " hv:ident " port " r:ident
    " literal " lit:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    obtain ⟨y1, hy1, hc1⟩ := Equiv.bstr0_ok $s
    have hcs := ($h).content hy1
    have hcc : Equiv.Loop.cnt y1.val = y1.val := by rw [hc1, Equiv.cnt_cnt]
    have hlen : y1.val.length < 2 ^ 31 := by
      have h1 := Equiv.Loop.cnt_length_le ($s).val
      have h2 : ($s).val.length < 2 ^ 31 := $hl
      rw [hc1]
      omega
    have hreg := hcs.region
    clear $h
    obtain ⟨_, _, rfl⟩ := Equiv.region_obj hreg
    sim_unfold
    sim_begin
    sim_steps
    sim_port [$r:ident, hy1, Equiv.result_bind_ok]
    sim_call $ht
    rintro _ _ y2 hy2 ⟨hU, hT⟩
    replace hS := hS.call hU
    obtain ⟨_, _, k, hp, rfl, hv2, hk⟩ := hT hlen
    cases hp
    rw [hcc] at hv2 hk
    obtain ⟨d, hd, hdk⟩ := Equiv.len_sub_end hv2 hk
    sim_steps
    · omega
    all_goals rw [Equiv.toU_diff, Equiv.len_test (by omega), decide_eq_true_eq] at hc
    all_goals sim_port [hd, Equiv.result_bind_ok]
    · subst hc
      have hd0 : d = 0#usize := by scalar_tac
      refine Equiv.Sim.call_ok ($hv _ _ _ (hS.cstr h_static_0)) (by fuel_mono)
        (Equiv.bstr0_whole (by unfold $lit; rfl)) ?_
      rintro t _ ⟨hU, hB, hb⟩
      replace hS := hS.call hU
      sim_steps
      exact hS.left rfl (if_pos hd0) fun M' hU' =>
        ⟨hU', (hS.view_ptr hB hb h_static_0.region).still hU'⟩
    · have hd0 : ¬ d = 0#usize := fun hd1 => hc (by rw [hd1] at hdk; exact hdk.symm)
      obtain ⟨y, hy, hyv⟩ := Equiv.index_to_ok y1 d (by omega)
      rw [Equiv.toU_diff] at hS
      sim_steps
      exact hS.left rfl ((if_neg hd0).trans hy) fun M' hU' =>
        ⟨hU', (Equiv.isBstr_prefix hv_size hv_ptr hv_len hreg hk (by rw [hyv, hdk])).still hU'⟩))
