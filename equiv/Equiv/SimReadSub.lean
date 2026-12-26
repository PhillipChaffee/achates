import Equiv.SimTactic
import Equiv.SimPort
import Equiv.ReadSub
import Equiv.TreeOutside
import Equiv.Host

/-!
# The script of a list's reader

`sim_read_list` proves the step of the reader of a list (`json.c`'s
`read_sub`): its theorem at a depth (`Equiv.Read.ValueSpec`), from that of
the reader of a value, which it calls for each value, at the same depth.

The C side's list lies in a local until its end: `Reading`
(`Equiv/ReadSub.lean`) is what the loop knows of it. The `sub_` tactics are
the steps of the loop, in its order.
-/

namespace Equiv.Read

theorem ofBool_ff : (Achates.SInt.ofBool 32 false != 0) = false := rfl
theorem ofBool_tt : (Achates.SInt.ofBool 32 true != 0) = true := rfl

/-- The theorems of the readers of a value and of a list at every depth,
from the step of each: a list's reader reads its values at its own depth,
and a value's reader a list at one less. -/
theorem ValueSpec.all {α : Type} {init : Achates.M Unit} {e : Achates.Ptr} {Esc : Nat → Prop}
    {R : Achates.Mem → Achates.Ptr → α → Prop}
    {cv cl : Nat → Achates.Ptr → Achates.Ptr → Achates.Ptr → Achates.I32 → Achates.M Achates.I32}
    {rv rl : α → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize)}
    (hl : ∀ d, ValueSpec init e Esc R cv rv d → ValueSpec init e Esc R cl rl d)
    (hv : ∀ d : Achates.I32, (∀ d' : Achates.I32, 0 ≤ d'.toInt → d'.toInt = d.toInt - 1 →
      ValueSpec init e Esc R cl rl d') → ValueSpec init e Esc R cv rv d) :
    (∀ d, ValueSpec init e Esc R cv rv d) ∧ ∀ d, ValueSpec init e Esc R cl rl d := by
  have h : ∀ n : Nat, ∀ d : Achates.I32, d.toInt ≤ n → ValueSpec init e Esc R cv rv d := by
    intro n
    induction n with
    | zero => exact fun d hd => hv d fun d' h1 h2 => by omega
    | succ n ih => exact fun d hd => hv d fun d' h1 h2 => hl d' (ih d' (by omega))
  have h' : ∀ d, ValueSpec init e Esc R cv rv d := fun d => h d.toInt.toNat d (by omega)
  exact ⟨h', fun d => hl d (h' d)⟩

/-- `FuelMono.of_rec` for two functions that call each other. -/
theorem fuelMono_pair {ι α : Type} {c c' : Nat → ι → Achates.M α}
    (h0 : ∀ i m, (c 0 i).run m = .error .outOfFuel)
    (h0' : ∀ i m, (c' 0 i).run m = .error .outOfFuel)
    (hs : ∀ n, (∀ i, FuelLe (c n i) (c (n + 1) i)) → (∀ i, FuelLe (c' n i) (c' (n + 1) i)) →
      (∀ i, FuelLe (c (n + 1) i) (c (n + 2) i)) ∧ ∀ i, FuelLe (c' (n + 1) i) (c' (n + 2) i)) :
    (∀ i, FuelMono fun f => c f i) ∧ ∀ i, FuelMono fun f => c' f i := by
  have : ∀ n, (∀ i, FuelLe (c n i) (c (n + 1) i)) ∧ ∀ i, FuelLe (c' n i) (c' (n + 1) i) := by
    intro n
    induction n with
    | zero => exact ⟨fun i m => .inl (h0 i m), fun i m => .inl (h0' i m)⟩
    | succ n ih => exact hs n ih.1 ih.2
  exact ⟨fun i n => (this n).1 i, fun i n => (this n).2 i⟩

end Equiv.Read

open Lean in
set_option hygiene false in
/-- `eat_ws (src)` where the reader of a list stands. -/
macro "sub_ws" : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.call_eq (ws M _ b o S p hS.at_.text hS.at_.le (hfits hS.len) hS.at_.src)
    (by sim_fuel_mono) rfl ?_
  rintro _ M p hy ⟨hU, hF⟩
  obtain ⟨hp1, hp2⟩ := Equiv.Read.port_ws hy hS.at_.le
  replace hS := hS.eaten hU hF hp1 hp2
  clear hU hF hy
  sim_norm))

open Lean in
set_option hygiene false in
/-- `eat_c (src, ..)` there: `t` is what is done where the byte was there,
and the goal is what is done where it was not. -/
macro "sub_eat " t:tacticSeq : tactic => `(tactic| (
  sim_norm
  refine Equiv.Sim.call_eq (eat M _ b o S _ hS.at_.text hS.at_.le (hfits hS.len) hS.at_.src _)
    (by sim_fuel_mono) rfl ?_
  rintro _ M ⟨y1, p⟩ hy ⟨hU, rfl, hF⟩
  rcases Equiv.Read.port_eat hy (by decide) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · dsimp only at h1 h2 h3 h4
    subst h1
    replace hS := hS.eaten hU hF (by dsimp only; omega)
      (by dsimp only [Aeneas.Std.Slice.length]; omega)
    clear hU hF hy
    sub_port
    sim_norm
    ($t)
  dsimp only at h1 h2 h3
  subst h1 h3
  replace hS := hS.eaten hU hF (Nat.le_refl _) hS.at_.le
  clear hU hF hy
  sub_port
  sim_norm
  simp -failIfUnchanged only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
  sim_norm))

open Lean in
set_option hygiene false in
/-- A value read into the list's next slot. -/
macro "sub_value " l:ident node:ident loc:ident : tactic => `(tactic| (
  have hnb := Equiv.Read.addBound_of hS hr.small
  have hnb' : vs.val.length + 1 < 2 ^ 31 := Nat.lt_of_le_of_lt hnb (by decide)
  obtain ⟨M1, c, hS1, hroom, hg⟩ := hS.grow_vals hr.small $loc
  refine Equiv.Sim.grown hg ?_
  clear hg
  replace hS := hS1
  clear hS1
  sim_norm
  refine Equiv.Sim.step (Equiv.Tree.FieldIs.runs hS.list.vptr).1 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.Tree.FieldIs.runs hS.list.vptr).2 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hS.list.num).2 ?_
  sim_norm
  rw [Equiv.Read.toInt_num (by omega)]
  obtain ⟨hr1, hcm, hacc⟩ := hS.slot hroom
  refine Equiv.Sim.step hr1 ?_
  sim_norm
  refine Equiv.Sim.call_eq (hparse _ ctx _ _ _ b o S p
    (hS.at_.ready hr0 hkeep hS.len hrsn (hS.at_.grown.parent hr.parent) hcm ⟨by omega, by omega⟩
        hacc)
    (hS.at_.errno he hS.len hcm) (by rw [hS.len]; exact hesc)) (hmono _ _ _ _) rfl ?_
  rintro r M ⟨i, v', S', p'⟩ hy hG
  have hi : i = Equiv.i32 r := hG.1
  subst hi
  rcases hG.2.1 with rfl | rfl
  rotate_left
  · obtain ⟨h1, h2, h3, h4, -⟩ := hS.call hcm (fun r h => by rw [List.mem_singleton.mp h]; exact
      hin) hG
    exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, S', p', v, rfl, h1, h2,
      Nat.le_trans hS.from_ h3, h4⟩))
  obtain ⟨h1, M2, h2, hS1⟩ := hS.put_val hroom hbe hin (by omega) hG
  have hpp : p.val ≤ p'.val := hG.2.2.2.2.2.2.1
  replace hS := hS1
  clear hS1 hG hy
  dsimp only at hS
  sim_norm
  refine Equiv.Sim.step h1 ?_
  sim_norm
  rw [Equiv.Read.add_num hnb']
  refine Equiv.Sim.lift_ok rfl ?_
  sim_norm
  refine Equiv.Sim.step h2 ?_
  sim_norm
  obtain ⟨vs', hpu, hvs'⟩ := Equiv.fill_push vs v' (by omega)
  rw [← hvs'] at hS
  have hlen := hS.len
  have hle := hS.at_.le
  simp only [Aeneas.Std.Slice.length] at hlen
  refine Equiv.Sim.leaf (Equiv.Round.yield (S', p', vs', ks) ?_ ⟨rfl, by dsimp only; omega, _, _,
      hS,
    fun h => absurd h (by rw [hvs']; simp), hkn, by simpa [hvs'] using hks⟩ ?_)
  · show Aeneas.Std.bind (Aeneas.Std.alloc.vec.Vec.push vs v') _ = _
    rw [hpu, Aeneas.Std.bind_ok]
  · dsimp only
    rw [if_neg (by rw [hvs']; simp)]
    first | omega | (split <;> omega)))

open Lean in
set_option hygiene false in
/-- The key just read put into the keys, and its value read. -/
macro "sub_put " l:ident node:ident lk:ident lv:ident : tactic => `(tactic| (
  sub_ws
  have hnb := Equiv.Read.addBound_of hS hr.small
  have hnb' : vs.val.length + 1 < 2 ^ 31 := Nat.lt_of_le_of_lt hnb (by decide)
  obtain ⟨ks', hpk, hks'⟩ := Equiv.fill_push ks x (by omega)
  sim_port [hpk]
  obtain ⟨M1, c, hS1, hroom, hg⟩ := hS.grow_keys hr.small hks $lk
  refine Equiv.Sim.grown hg ?_
  clear hg
  replace hS := hS1
  clear hS1
  sim_norm
  refine Equiv.Sim.step (Equiv.Tree.FieldIs.runs hS.list.kptr).1 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.Tree.FieldIs.runs hS.list.kptr).2 ?_
  sim_norm
  refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hS.list.num).2 ?_
  sim_norm
  rw [Equiv.Read.toInt_num (by omega)]
  obtain ⟨h1, q, h2, M2, h3, hS1⟩ := hS.put_key hks hroom
  replace hS := hS1
  clear hS1
  rw [← hks'] at hS
  refine Equiv.Sim.step h1 ?_
  sim_norm
  refine Equiv.Sim.step h2 ?_
  sim_norm
  refine Equiv.Sim.step h3 ?_
  sim_norm
  have hks2 : ks'.val.length = vs.val.length + 1 := by rw [hks', List.length_append, hks]; rfl
  clear hks hkn hks' hpk hroom h1 h2 h3
  rename' ks => ks0, ks' => ks, hks2 => hks
  have hkn : ks.val = [] → Achates.Ptr.obj c 0 = .null := fun h => absurd hks (by rw [h]; simp)
  clear hv0
  sub_value $l $node $lv))

open Lean in
set_option hygiene false in
/-- The colon or the equals sign after a key. -/
macro "sub_colon " l:ident node:ident lk:ident lv:ident : tactic => `(tactic| (
  sub_port
  sim_norm
  sub_ws
  sub_eat (sub_put $l $node $lk $lv)
  sub_eat (sub_put $l $node $lk $lv)
  exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, S, _, v, rfl, hS.stopped⟩))))

open Lean in
set_option hygiene false in
/-- An entry of a map. -/
macro "sub_key " l:ident node:ident lk:ident lv:ident : tactic => `(tactic| (
  obtain ⟨M1, h1, hS1⟩ := hS.undefine
  replace hS := hS1
  clear hS1
  refine Equiv.Sim.step h1 ?_
  sim_norm
  refine Equiv.Sim.call_eq (hid _ _ _ _ _ b o S p
    (hS.at_.ready hr0 hkeep hS.len hrsn hS.parent (Nat.le_refl _) ⟨by omega, by omega⟩ hS.local_)
        trivial)
    (hmid _ _ _) rfl ?_
  rintro r M ⟨i, v', S', p'⟩ hy hG
  have hi : i = Equiv.i32 r := hG.1
  subst hi
  obtain ⟨hpp, hSn, hSk⟩ := hS.read_key (K := rmpv_misc.node.MpvNode.String) hRS hG
  dsimp only at hpp hSn hSk
  rcases hG.2.1 with rfl | rfl
  · obtain ⟨x, rfl, hS1⟩ := hSk rfl
    clear hG hy hSn hSk hS
    rename' hS1 => hS, S' => S, p' => p
    sub_colon $l $node $lk $lv
  clear hG hy hSk hS
  rename' hSn => hS, S' => S, p' => p
  sub_port
  sim_norm
  refine Equiv.Sim.call_eq (hstr _ _ _ _ _ b o S p
    (hS.at_.ready hr0 hkeep hS.len hrsn hS.parent (Nat.le_refl _) ⟨by omega, by omega⟩ hS.local_)
    (by rw [hS.len]; exact hesc)) (hmstr _ _ _) rfl ?_
  rintro r M ⟨i, v', S', p'⟩ hy hG
  have hi : i = Equiv.i32 r := hG.1
  subst hi
  obtain ⟨hpp', hSn, hSk⟩ := hS.read_key (K := rmpv_misc.node.MpvNode.String) hRS hG
  dsimp only at hpp' hSn hSk
  rcases hG.2.1 with rfl | rfl
  · obtain ⟨x, rfl, hS1⟩ := hSk rfl
    clear hG hy hSn hSk hS
    rename' hS1 => hS, S' => S, p' => p
    sub_colon $l $node $lk $lv
  sub_port
  sim_norm
  exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, S', p', v, rfl, hSn.stopped⟩))))

open Lean in
set_option hygiene false in
/-- The loop over the entries, and the list put into the node. -/
macro "sub_loop " l:ident node:ident oom:ident io:term:max t:term:max k:tactic : tactic => do
  let eq := mkIdent (l.getId ++ `eq_1)
  let mono := mkIdent (node.getId ++ `mono)
  `(tactic| (
  have hoom : ∀ f c, $oom f (Achates.Ptr.obj c 0) =
    (Pure.pure (Achates.Ptr.obj c 0) : Achates.M Achates.Ptr) := fun _ _ => rfl
  simp only [hoom]
  sim_norm
  refine Equiv.Sim.val ?_
  sim_norm
  revert hS
  generalize Array.size _ = l
  intro hS
  refine Equiv.Sim.loop_end (rf := fun x : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize ×
      Aeneas.Std.alloc.vec.Vec rmpv_misc.node.MpvNode ×
      Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) =>
      $l v x.1 x.2.1 (Equiv.i32 d) $io $t x.2.2.1 x.2.2.2)
    (fun a M x => a = (none, ()) ∧ 1 ≤ x.2.1.val ∧
      Equiv.Read.Reading (Equiv.Tree.Holds ($node (fun _ => True))) $io m rs bs os b o s pos.val
        l M x.1 x.2.1.val x.2.2.1.val x.2.2.2.val)
    (fun x => 2 * (s.val.length - x.2.1.val) + (if x.2.2.1.val = [] then 1 else 0))
    (fun a M r => (a = (none, ()) ∧ ∃ S p vs ks, r = .ok (0#i32, (if $io then
        rmpv_misc.node.MpvNode.NodeMap (.mk vs ks) else .NodeArray (.mk vs ks)), S, p) ∧
        Equiv.Read.Reading (Equiv.Tree.Holds ($node (fun _ => True))) $io m rs bs os b o s
          pos.val l M S (Aeneas.Std.UScalar.val p) vs.val ks.val) ∨
      (a = (some (Achates.SInt.ofInt 32 (-1)), ()) ∧ ∃ S p v', r = .ok ((-1)#i32, v', S, p) ∧
        Equiv.Read.Stopped m rs bs os b o s pos.val M S (Aeneas.Std.UScalar.val p)))
    (s := (s, p, Aeneas.Std.alloc.vec.Vec.new _, Aeneas.Std.alloc.vec.Vec.new _))
    ⟨rfl, by dsimp only; omega, _, _, hS, fun _ => rfl, fun _ => rfl, rfl⟩ ?_ ?_
  · clear hS
    rintro _ M ⟨S, p, vs, ks⟩ ⟨rfl, hone, vp, kp, hS, hvn, hkn, hks⟩
    beta_reduce
    dsimp only at hone hS hvn hkn hks ⊢
    simp only [Bool.false_eq_true, if_false, if_true] at hks
    have hcount := hS.count
    rw [$eq:ident]
    sim_port [rmpv_misc.json.read_entry_head, rmpv_misc.json.read_key,
        rmpv_misc.json.read_separator,
      Equiv.Read.list_values, Equiv.Read.list_keys, Equiv.Read.port_empty]
    sim_norm
    sub_ws
    sub_eat (
      exact Equiv.Sim.leaf (Equiv.Round.done (.inl ⟨rfl, S, p, vs, ks, rfl, vp, kp, hS, hvn, hkn,
          hks⟩)))
    refine Equiv.Sim.step (Equiv.fieldIs_zero.mp hS.list.num).2 ?_
    sim_norm
    rw [Equiv.Read.num_pos (Nat.lt_trans (Equiv.Read.addBound_of hS hr.small) (by decide))]
    by_cases hv0 : vs.val = []
    · simp only [hv0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      sub_ws
      sub_eat (exact Equiv.Sim.leaf (Equiv.Round.done (.inl ⟨rfl, S, p, vs, ks, rfl, vp, kp, hS,
          hvn, hkn, hks⟩)))
      have hpn : vs.val.length + 1 ≤ p.val := by
        rw [hv0, List.length_nil]
        omega
      $k:tactic
    simp only [hv0, decide_false, Bool.not_false, ite_true]
    sub_port
    sim_norm
    sub_eat (
      sub_ws
      sub_eat (exact Equiv.Sim.leaf (Equiv.Round.done (.inl ⟨rfl, S, p, vs, ks, rfl, vp, kp, hS,
          hvn, hkn, hks⟩)))
      have hpn : vs.val.length + 1 ≤ p.val := by
        have := hcount
        omega
      $k:tactic)
    exact Equiv.Sim.leaf (Equiv.Round.done (.inr ⟨rfl, S, _, v, rfl, hS.stopped⟩))
  · clear hS
    subst hrs
    rintro _ M (⟨rfl, S, p, vs, ks, hrf, vp, kp, hS, hvn, hkn, hks⟩ | ⟨rfl, S, p, v', hrf, hS⟩)
    rotate_left
    · rw [hrf]
      sim_norm
      obtain ⟨M', h1, h2⟩ := hS.fail hbs hbt
      exact Equiv.Sim.leaf ⟨M', h1, _, rfl, h2⟩
    rw [hrf]
    sim_norm
    have hone := Equiv.Read.addBound_of hS hr.small
    have hlt : vs.val.length < 2 ^ 31 := Nat.lt_trans hone (by decide)
    obtain ⟨h1, M1, h2, M2, h3, M3, h4, h5⟩ := hS.finish (pz := pos) (pu := p) (fun d d' m p v hd h
        => $mono _ hd h) h_slot hr.dst_src
      hr.dst_text (Achates.SInt.toU 32 (if $io then (8 : Achates.I32) else 7))
          (by simp only [Bool.false_eq_true, if_false, if_true] at hks; first | exact .inl hks |
          exact .inr hks) hvn hkn
      (v := (if $io then rmpv_misc.node.MpvNode.NodeMap (.mk vs ks) else .NodeArray (.mk vs ks)))
      (Rv := Equiv.Tree.Holds ($node (fun _ => True)))
      (fun d m p q V Q h8 h0 hn hV hv hQ hq => ⟨d + 1, trivial, h8, q, h0, hn, hlt, ⟨V, hV, hv⟩,
          ⟨Q, hQ, hq⟩⟩)
    refine Equiv.Sim.step h1 ?_
    sim_norm
    refine Equiv.Sim.step h2 ?_
    sim_norm
    refine Equiv.Sim.step h3 ?_
    sim_norm
    exact Equiv.Sim.leaf ⟨M3, h4, _, rfl, h5⟩))

open Lean in
set_option hygiene false in
/-- What a reader of a value is given, taken apart: the cursor's slot at
`bs`, the text's block `b`, the node at `bd`, `errno`'s word at `be`, and
`hA`, where the reader stands. -/
macro "read_enter " init:ident : tactic => `(tactic| (
  have hkeep : Equiv.Keeps $init := by clear * -; keeps_run
  intro m ctx dst src v b o s pos hr he hesc
  have hr0 := hr
  obtain ⟨bs, os, rfl, h_cur⟩ := hr.slot
  obtain ⟨_, _, h, h_text⟩ := hr.text
  cases h
  obtain ⟨bd, od, rfl, h_slot⟩ := hr.node
  obtain ⟨be, oe, rfl, h_err⟩ := he.room
  have hbs := Equiv.accessOk_lt h_cur
  have hbt := Equiv.accessOk_lt h_text
  have hbd := Equiv.accessOk_lt h_slot
  have hbe := Equiv.accessOk_lt h_err
  have hA : Equiv.Read.At m m [(.obj bs os, 8), (.obj bd od, 16), (.obj b o, s.length),
      (.obj be oe, 4)] [] bs os
      b o s.val pos.val :=
    ⟨Equiv.Read.grown_refl _ _, ⟨h_cur, h_text, hr.apart⟩, hr.cursor, hr.str, hr.le,
      .head _, .tail _ (.tail _ (.head _))⟩
  have hin : ((Achates.Ptr.obj be oe, 4) : Achates.Ptr × Nat) ∈ [(.obj bs os, 8), (.obj bd od, 16),
      ((.obj b o : Achates.Ptr), s.length), (.obj be oe, 4)] := .tail _
          (.tail _ (.tail _ (.head _)))
  have hrsn : ∀ r ∈ [((.obj bs os : Achates.Ptr), 8), (.obj bd od, 16), ((.obj b o : Achates.Ptr),
      s.length),
      (.obj be oe, 4)], Equiv.NotStatic $init r.1 := by
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact hr.slot_heap
    · exact hr.dst_heap
    · exact hr.text_heap
    · exact he.heap
  generalize hrs : [((.obj bs os : Achates.Ptr), 8), (.obj bd od, 16), ((.obj b o : Achates.Ptr),
      s.length),
    (.obj be oe, 4)] = rs at hA hin hrsn
  have hfits : ∀ {S : Aeneas.Std.Slice Aeneas.Std.U8}, S.length = s.length →
      S.length < Aeneas.Std.Usize.max := by
    intro S hS
    have h1 : s.length < 2 ^ 20 := hr.small
    have h2 := Aeneas.Std.Usize.bounds_eq
    scalar_tac))

open Lean in
set_option hygiene false in
/-- `int read_sub(void *ta_parent, struct node *dst, char **src, int
max_depth)`: a list read off the text into a node, its values by the
reader of a value (`hparse`, `hmono`) and its keys by the readers of a name
(`hid`, `hmid`) and of a string (`hstr`, `hmstr`); `eat` and `ws` are the
theorems of the two that move the cursor. The names are the C function
`f`, the port's `r`, the tree's relation, the statics, the function that
stops where there is no memory, and the places the keys' and the values'
arrays are allocated at. -/
macro "sim_read_list " f:ident r:ident node:ident init:ident oom:ident lk:ident lv:ident : tactic => do
  let c2 := mkIdent (f.getId ++ `eq_2)
  let r1 := mkIdent (r.getId ++ `eq_1)
  let l0 := mkIdent (r.getId.appendAfter "_loop0")
  let l1 := mkIdent (r.getId.appendAfter "_loop1")
  `(tactic| (
  have hRS : ∀ m p v, Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x)) m p v → ∃ x,
      v = rmpv_misc.node.MpvNode.String x ∧
      ∀ m p, Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x)) m p v →
        Equiv.CStrField m p 0 x.val := by
    rintro m p v ⟨d, h⟩
    cases d with
    | zero => exact h.elim
    | succ d =>
      obtain ⟨x, rfl⟩ := h.1
      refine ⟨x, rfl, ?_⟩
      rintro m p ⟨d, h⟩
      cases d with
      | zero => exact h.elim
      | succ d => exact h.2.2
  read_enter $init
  refine Equiv.Equal.succ (Equiv.Sim.equal ?_)
  simp (config := { zeta := false }) only [$c2:ident]
  rw [$r1:ident]
  sim_norm
  obtain ⟨M1, hr1, hA, hloc, hz1, hk1⟩ := hA.alloca (n := 16) (al := 8) (by decide)
  refine Equiv.Sim.step hr1 ?_
  sim_norm
  refine Equiv.Sim.cut (Q := fun a M' r => ∃ M'', (Achates.Mem.popFrame [.obj m.blocks.size 0]).run
      M' =
    .ok ((), M'') ∧ Equiv.Ret (Equiv.Read.Gives (Equiv.Tree.Holds ($node (fun _ => True))) 16 8 m
        (.obj bd od)
      (.obj bs os) b o s pos [(.obj be oe, 4)]) a M'' r) ?_ (fun a M' h => ?_)
  rotate_left
  · obtain ⟨M'', h1, h2⟩ := h
    exact Equiv.Sim.step h1 (Equiv.Sim.leaf h2)
  refine Equiv.Sim.call_eq (eat M1 _ b o s pos hA.text hA.le (hfits rfl) hA.src _)
      (by sim_fuel_mono) rfl ?_
  rintro a M2 y hy ⟨hU, rfl, hF⟩
  sim_norm
  rcases Equiv.Read.port_eat hy (by decide) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨y1, p⟩ := y
    dsimp only at h1 h2 h3 h4
    subst h1
    have hA2 := hA.eaten (pos' := p.val) hU hF (by omega)
    have hloc2 := (Equiv.Read.grownBy_of_unchangedIn hU).access hloc
    sim_norm
    sim_port []
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and, Equiv.Read.ofBool_ff,
        ite_true]
    obtain ⟨M3, hr3, hr4, hS⟩ := Equiv.Read.Sub.start hA2 hbs hbt hloc2 (p0 := pos.val) (by omega)
      (hA2.grown.parent hr.parent) (Equiv.Tree.Holds ($node (fun _ => True)))
    refine Equiv.Sim.step hr3 ?_
    sim_norm
    refine Equiv.Sim.step (hr4 _) ?_
    sim_norm
    sub_loop $l0 $node $oom false 93#u8 (sub_value $l0 $node $lv)
  obtain ⟨y1, p⟩ := y
  dsimp only at h1 h2 h3
  replace h3 := h3.symm
  subst h1 h3
  replace hA := hA.eaten hU hF hA.le
  replace hloc := (Equiv.Read.grownBy_of_unchangedIn hU).access hloc
  clear hU hF hy
  dsimp only at hA
  sim_norm
  sub_port
  simp only [Bool.not_false, if_true]
  sim_norm
  refine Equiv.Sim.call_eq (eat M2 _ b o s pos hA.text hA.le (hfits rfl) hA.src _)
      (by sim_fuel_mono) rfl ?_
  rintro a M3 y hy ⟨hU, rfl, hF⟩
  rcases Equiv.Read.port_eat hy (by decide) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  rotate_left
  · obtain ⟨y1, p⟩ := y
    dsimp only at h1 h2 h3
    replace h3 := h3.symm
    subst h1 h3
    replace hA := hA.eaten hU hF hA.le
    sim_norm
    sub_port
    simp only [Bool.not_false, Equiv.Read.ofBool_ff, Bool.and_self, if_true]
    sim_norm
    subst hrs
    obtain ⟨M', h1, h2⟩ := Equiv.Read.Stopped.fail (pz := pos) (pu := pos) (Rv := Equiv.Tree.Holds
        ($node (fun _ => True))) (v := v) (es := [(.obj be oe, 4)])
      (s := s) ⟨hA, rfl, Nat.le_refl _, rfl⟩ hbs hbt
    exact Equiv.Sim.leaf ⟨M', h1, _, rfl, h2⟩
  obtain ⟨y1, p⟩ := y
  dsimp only at h1 h2 h3 h4
  subst h1
  have hA2 := hA.eaten (pos' := p.val) hU hF (by omega)
  have hloc2 := (Equiv.Read.grownBy_of_unchangedIn hU).access hloc
  sim_norm
  sub_port
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_false, Equiv.Read.ofBool_tt,
      ite_true, Bool.not_false]
  obtain ⟨M4, hr3, hr4, hS⟩ := Equiv.Read.Sub.start hA2 hbs hbt hloc2 (p0 := pos.val) (by omega)
    (hA2.grown.parent hr.parent) (Equiv.Tree.Holds ($node (fun _ => True)))
  refine Equiv.Sim.step hr3 ?_
  sim_norm
  refine Equiv.Sim.step (hr4 _) ?_
  sim_norm
  sub_loop $l1 $node $oom true 125#u8 (sub_key $l1 $node $lk $lv)))

set_option hygiene false in
/-- More fuel in the readers `f` of a value and `g` of a list, which call
each other; `hs` say it of functions they call (`Equiv.FuelLe`). -/
macro "read_fuel_mono " f:ident g:ident &" by " hs:ident* : tactic => do
  let f2 := Lean.mkIdent (f.getId ++ `eq_2)
  let g2 := Lean.mkIdent (g.getId ++ `eq_2)
  `(tactic| (
  have h := Equiv.Read.fuelMono_pair
    (c := fun f (i : Achates.Ptr × Achates.Ptr × Achates.Ptr × Achates.I32) =>
      $f f i.1 i.2.1 i.2.2.1 i.2.2.2)
    (c' := fun f (i : Achates.Ptr × Achates.Ptr × Achates.Ptr × Achates.I32) =>
      $g f i.1 i.2.1 i.2.2.1 i.2.2.2) (fun _ _ => rfl) (fun _ _ => rfl) (fun n ih ih' => by
      have ihv : ∀ a b c d, Equiv.FuelLe ($f n a b c d) ($f (n + 1) a b c d) :=
        fun a b c d => ih (a, b, c, d)
      have ihl : ∀ a b c d, Equiv.FuelLe ($g n a b c d) ($g (n + 1) a b c d) :=
        fun a b c d => ih' (a, b, c, d)
      clear ih ih'
      constructor
      · rintro ⟨a, b, c, d⟩
        show Equiv.FuelLe ($f (n + 1) a b c d) ($f (n + 2) a b c d)
        rw [$f2:ident, $f2:ident]
        fuel_le_rec ihv ihl $hs*
      · rintro ⟨a, b, c, d⟩
        show Equiv.FuelLe ($g (n + 1) a b c d) ($g (n + 2) a b c d)
        rw [$g2:ident, $g2:ident]
        fuel_le_rec ihv ihl $hs*)
  exact ⟨fun a b c d => h.1 (a, b, c, d), fun a b c d => h.2 (a, b, c, d)⟩))
