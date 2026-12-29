import Equiv.ReadCalls
import Equiv.SimCStr
import Equiv.SimTaStr
import Equiv.SimUnescape
import Equiv.EscapeTotal

/-!
# The parts of a quoted string's reader

`json.c`'s `read_str` runs over the bytes up to the closing quote, ends
the string there with a NUL, and where it saw a backslash has the escapes
read into a talloc buffer. `Scan` is what its loop knows; `EscapeSpec` is
what it needs of the function that reads the escapes.
-/

namespace Equiv.Read
open Achates Equiv.Tree

variable {m M M' : Mem} {rs rs' : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int}
  {b : Nat} {o : Int} {s : List Aeneas.Std.U8} {pos : Nat}

/-! ## The port's side -/

/-- What the port's `eat_c` returns: the byte was there, and the position
is past it, or it was not. -/
theorem port_eat {S : Aeneas.Std.Slice Aeneas.Std.U8} {p : Aeneas.Std.Usize} {c : Aeneas.Std.U8}
    {y : Bool × Aeneas.Std.Usize} (h : rmpv_misc.json.eat_c S p c = .ok y) (hc : c ≠ 0#u8) :
    (y.1 = true ∧ Loop.cat S.val p.val = c ∧ y.2.val = p.val + 1 ∧ p.val < S.val.length) ∨
      (y.1 = false ∧ Loop.cat S.val p.val ≠ c ∧ y.2 = p) := by
  rw [rmpv_misc.json.eat_c, Loop.cstr_at_eq, Aeneas.Std.bind_ok] at h
  split at h
  · rename_i he
    have hlt : p.val < S.val.length := Loop.cat_lt_of_ne (by rw [he]; exact hc)
    obtain ⟨p1, hp1, hv1⟩ := port_next hlt
    rw [hp1, Aeneas.Std.bind_ok] at h
    cases Aeneas.Std.Result.ok_injective h
    exact .inl ⟨rfl, he, hv1, hlt⟩
  · rename_i he
    cases Aeneas.Std.Result.ok_injective h
    exact .inr ⟨rfl, he, rfl⟩

/-- The port's `bstr0` cuts at the first NUL. -/
theorem port_bstr0 (S : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ t, rmpv_misc.bstr.bstr0 S = .ok t ∧ t.val = Loop.cnt S.val :=
  bstr0_ok S

/-- `src[a..e]`. -/
theorem port_sub {S : Aeneas.Std.Slice Aeneas.Std.U8} {a e : Aeneas.Std.Usize}
    (h1 : a.val ≤ e.val) (h2 : e.val ≤ S.val.length) :
    ∃ t : Aeneas.Std.Slice Aeneas.Std.U8, Aeneas.Std.core.slice.index.Slice.index
        (Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) S
        { start := a, «end» := e } = .ok t ∧ t.val = (S.val.drop a.val).take (e.val - a.val) :=
  ⟨_, index_range_ok S a e h1 h2, subslice_val S a e⟩

/-- `to_vec`. -/
theorem port_vec (S : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8,
      Aeneas.Std.alloc.slice.Slice.to_vec Aeneas.Std.core.clone.CloneU8 S = .ok v ∧ v.val = S.val :=
  ⟨_, to_vec_u8 _, rfl⟩

/-! ## The run over the string -/

/-- The run from `a` has come to `e`: no NUL is behind it, and where no
backslash was seen (`esc`) no quote is; where one was, no quote is before
it. -/
def Scan (s : List Aeneas.Std.U8) (a e : Nat) (esc : Bool) : Prop :=
  a ≤ e ∧ (∀ k, a ≤ k → k < e → Loop.cat s k ≠ 0#u8) ∧
    (esc = false → ∀ k, a ≤ k → k < e → Loop.cat s k ≠ 34#u8) ∧
    (esc = true → ∃ k, a ≤ k ∧ k < e ∧ Loop.cat s k = 92#u8 ∧
      ∀ j, a ≤ j → j < k → Loop.cat s j ≠ 34#u8)

theorem Scan.nil (s : List Aeneas.Std.U8) (a : Nat) : Scan s a a false :=
  ⟨Nat.le_refl _, fun k h1 h2 => absurd h1 (by omega), fun _ k h1 h2 => absurd h1 (by omega),
    nofun⟩

/-- A byte that is neither a quote nor a backslash. -/
theorem Scan.succ {a e : Nat} {esc : Bool} (h : Scan s a e esc) (h0 : Loop.cat s e ≠ 0#u8)
    (h1 : Loop.cat s e ≠ 34#u8) : Scan s a (e + 1) esc := by
  obtain ⟨h2, h3, h4, h5⟩ := h
  refine ⟨by omega, fun k hk hk' => ?_, fun he k hk hk' => ?_, fun he => ?_⟩
  · by_cases hke : k = e
    · rw [hke]; exact h0
    · exact h3 k hk (by omega)
  · by_cases hke : k = e
    · rw [hke]; exact h1
    · exact h4 he k hk (by omega)
  · obtain ⟨k, h6, h7, h8, h9⟩ := h5 he
    exact ⟨k, h6, by omega, h8, h9⟩

/-- A backslash. -/
theorem Scan.slash {a e : Nat} {esc : Bool} (h : Scan s a e esc) (h0 : Loop.cat s e = 92#u8) :
    Scan s a (e + 1) true := by
  have h1 := h.succ (by rw [h0]; decide) (by rw [h0]; decide)
  refine ⟨h1.1, h1.2.1, nofun, fun _ => ?_⟩
  cases esc with
  | true => exact h1.2.2.2 rfl
  | false => exact ⟨e, h.1, by omega, h0, h.2.2.1 rfl⟩

/-- The byte after a backslash, taken with it. -/
theorem Scan.after {a e : Nat} (h : Scan s a e true) (h0 : Loop.cat s e ≠ 0#u8) :
    Scan s a (e + 1) true := by
  obtain ⟨h2, h3, -, h5⟩ := h
  refine ⟨by omega, fun k hk hk' => ?_, nofun, fun he => ?_⟩
  · by_cases hke : k = e
    · rw [hke]; exact h0
    · exact h3 k hk (by omega)
  · obtain ⟨k, h6, h7, h8, h9⟩ := h5 he
    exact ⟨k, h6, by omega, h8, h9⟩

/-! ## The place in the text -/

/-- `cur[0]`, as `cur + 0`. -/
theorem At.add0 (h : At m M rs ks bs os b o s pos) {k : Nat} (hk : k ≤ s.length) :
    (Ptr.add (.obj b (o + (k : Int))) 1 0).run M = .ok (.obj b (o + (k : Int)), M) :=
  h.add (k := k) (d := 0) (by omega)

/-! ## The function that reads the escapes -/

/-- The bytes run over, once a backslash was seen. -/
theorem Scan.first {a e : Nat} (h : Scan s a e true) {s' : List Aeneas.Std.U8}
    {t : List Aeneas.Std.U8}
    (hs : ∀ k, k < e → Loop.cat s' k = Loop.cat s k) (hl : e ≤ s'.length)
    (ht : t = (s'.drop a).take (e - a)) :
    EscapeFirst t := by
  obtain ⟨k, h6, h7, h8, h9⟩ := h.2.2.2 rfl
  have hlen : t.length = e - a := by rw [ht, List.length_take, List.length_drop]; omega
  have hget : ∀ j (hj : j < t.length), t[j] = Loop.cat s (a + j) := fun j hj => by
    subst ht
    rw [← hs (a + j) (by omega), List.getElem_take, List.getElem_drop]
    simp [Loop.cat, List.getD, List.getElem?_eq_getElem (show a + j < s'.length by omega)]
  refine ⟨k - a, by omega, ?_, fun j hj => ?_⟩
  · rw [hget, show a + (k - a) = k by omega]
    exact h8
  · rw [hget]
    exact h9 _ (by omega) (by omega)

/-- None of the bytes run over is a NUL. -/
theorem Scan.no_nul {a e : Nat} {esc : Bool} (h : Scan s a e esc) {s' t : List Aeneas.Std.U8}
    (hs : ∀ k, k < e → Loop.cat s' k = Loop.cat s k) (hl : e ≤ s'.length)
    (ht : t = (s'.drop a).take (e - a)) : ∀ x ∈ t, toU8 x ≠ 0 := by
  intro x hx h0
  subst ht
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take, List.length_drop] at hi
  refine h.2.1 (a + i) (by omega) (by omega) ?_
  rw [← hs (a + i) (by omega), ← toU8_inj (h0.trans Loop.toU8_zero.symm), List.getElem_take,
    List.getElem_drop]
  simp [Loop.cat, List.getD, List.getElem?_eq_getElem (show a + i < s'.length by omega)]

/-- A byte set does not change those before it. -/
theorem cat_set {e k : Nat} (x : Aeneas.Std.U8) (h : k < e) :
    Loop.cat (s.set e x) k = Loop.cat s k := by
  simp [Loop.cat, List.getD, List.getElem?_set_ne (show e ≠ k by omega)]

/-- A string cut at its first NUL is a string there. -/
theorem region_cnt {v : List Aeneas.Std.U8} {p : Ptr} (h : Region M p (v ++ [⟨0⟩])) :
    Region M p (Loop.cnt v ++ [⟨0⟩]) := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  have hle := Loop.cnt_length_le v
  simp only [List.length_append, List.length_singleton] at hsz
  refine ⟨b, o, blk, rfl, hb, hl, h0,
    by simp only [List.length_append, List.length_singleton]; omega,
    fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  rw [hd i (by simp only [List.length_append, List.length_singleton]; omega)]
  congr 2
  by_cases h1 : i < (Loop.cnt v).length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact Loop.cnt_get v i h1
  · have h2 : i = (Loop.cnt v).length := by omega
    subst h2
    rw [List.getElem_append_right (Nat.le_refl _)]
    by_cases h3 : (Loop.cnt v).length < v.length
    · rw [List.getElem_append_left h3, Loop.cnt_end v h3]
      simp only [Nat.sub_self, List.getElem_singleton]
      rfl
    · rw [List.getElem_append_right (by omega)]
      simp

/-- The first bytes of a region. -/
theorem region_front {p : Ptr} {x y : List Aeneas.Std.U8} (h : Region M p (x ++ y)) :
    Region M p x := by
  obtain ⟨b, o, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  rw [List.length_append] at hsz
  refine ⟨b, o, blk, rfl, hb, hl, h0, by omega, fun i hi => ?_⟩
  rw [hd i (by rw [List.length_append]; omega), List.getElem_append_left hi]

/-- An empty `struct bstr` in a local reads the local's block alone. -/
theorem empty_local {k : Nat} (h : TaBstr M (.obj k 0) .null []) (hf : M'.blocks[k]? = M.blocks[k]?)
    :
    TaBstr M' (.obj k 0) .null [] :=
  ⟨⟨k, 0, rfl, (accessOk_local hf _ _ _ _).mpr h.1.access⟩, fieldIs_local hf h.2.1,
    fieldIs_local hf h.2.2.1, .inl ⟨rfl, rfl⟩, h.2.2.2.2⟩

/-- A talloc buffer that is no NULL, with the NUL after its bytes. -/
theorem region_taEnd {q : Ptr} {v : List Aeneas.Std.U8} (h : TaBuf M q v) (hq : q ≠ .null)
    (he : TaEnd M q v.length) : ∃ c, q = .obj c 0 ∧ Region M q (v ++ [⟨0⟩]) := by
  rcases h with ⟨h, -⟩ | ⟨⟨c, blk, rfl, hb, -⟩, hr⟩
  · exact absurd h hq
  refine ⟨c, rfl, ?_⟩
  obtain ⟨b1, o1, blk1, h1, hb1, hl, h0, hsz, hd⟩ := hr
  cases h1
  rw [hb] at hb1
  cases hb1
  have h2 := he c blk rfl hb
  have h3 := (Array.getElem?_eq_some_iff.mp h2).1
  refine ⟨c, 0, blk, rfl, hb, hl, h0,
    by simp only [List.length_append, List.length_singleton]; omega,
    fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h4 : i < v.length
  · rw [List.getElem_append_left h4]
    exact hd i h4
  · have h5 : i = v.length := by omega
    subst h5
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Int.toNat_zero, Nat.zero_add, Nat.sub_self, List.getElem_singleton]
    exact h2

/-- The port's reader of escapes `g` gives fewer than 2 MiB
(`Equiv.TaRoom`) for each string of at most `n` bytes that has one. -/
def EscapeRoom (g : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
    Aeneas.Std.Result (Option (Aeneas.Std.Slice Aeneas.Std.U8) ×
      Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (n : Nat) : Prop :=
  ∀ t : Aeneas.Std.Slice Aeneas.Std.U8, t.length ≤ n → EscapeFirst t.val →
    ∃ y, g (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) t = .ok y ∧ TaRoom y.2.val

/-- It does for each text that a reader takes: the port's reader returns,
and gives at most two bytes for each that it reads
(`Equiv.EscapeTotal.escapes_total`). -/
theorem escapeRoom {n : Nat} (hn : n < Equiv.allocBound) :
    EscapeRoom rmpv_misc.common.mp_append_escaped_string n :=
  fun t ht _ => Equiv.EscapeTotal.room hn t ht

/-- What the theorem of the function that reads the escapes says at an empty
buffer: `dst` is an empty `struct bstr`, `src` one that holds a string with
an escape. Where it returns true, the buffer is no NULL and a NUL follows
its bytes. -/
def EscapeSpec (init : Achates.M Unit) (fx : Nat → Ptr → Ptr → Ptr → Achates.M Bool)
    (g : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.Slice Aeneas.Std.U8) ×
        Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) :
    Prop :=
  ∀ (m : Mem) (ctx dst src : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8), StaticsReady init m →
    TallocParent m ctx → TaBstr m dst .null [] → BstrIn m src s → TaApartRef m dst .null src →
    (∃ y, g (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) s = .ok y ∧ TaRoom y.2.val) →
    NotStatic init dst → NotStatic init src → EscapeFirst s.val →
    Equal (fun r m' y => TaGrownIn m m' dst .null [(src, 16)] ∧ r = y.1.isSome ∧
      ∃ q', (r = true → q' ≠ .null ∧ TaEnd m' q' y.2.val.length) ∧ TaBstr m' dst q' y.2.val ∧
        TaFresh m .null q') (fun fuel => fx fuel ctx dst src) m
      (g (Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8) s)

end Equiv.Read

/-! ## The script of a string's reader -/

open Lean in
set_option hygiene false in
/-- `int f(void *ta_parent, struct node *dst, char **src)`: a quoted
string, read off the text into a string node, its escapes read by the
callee of `esc` (`EscapeSpec`) into a talloc buffer. The port's function is
`f`, its run to the closing quote `l`; `w` makes a `struct bstr` of a C
string. -/
macro "sim_read_quoted " f:ident l:ident &"parent" hp:ident &"slot" hd:ident
    &"cursor" hs:ident hsrc:ident &"text" ht:ident hstr:ident &"at_" hpos:ident &"small" hsm:ident
    &"apart" ha:ident hds:ident hdt:ident &"heap" hdh:ident hsh:ident hth:ident
    &"statics" hst:ident init:ident &"eat" eat:ident &"view" w:ident
    &"escape" esc:ident mono:ident hrm:ident
    &"node" node:ident &"names" cx:ident s0:ident b0:ident o0:ident p0:ident : tactic => do
  let eq := mkIdent (l.getId ++ `eq_1)
  `(tactic| (
  rename' $cx => ctx, $s0 => s, $b0 => b, $o0 => o, $p0 => pos
  have hctx := $hp
  have hroom : s.val.length + 2 < Achates.Mem.allocLimit := by
    have h1 : s.length < Equiv.allocBound := $hsm
    have h2 : Equiv.allocBound + 2 < Achates.Mem.allocLimit := by decide
    simp only [Aeneas.Std.Slice.length] at h1
    omega
  obtain ⟨bs, os, rfl, h_cur⟩ := $hs
  obtain ⟨_, _, he, h_text⟩ := $ht
  cases he
  obtain ⟨bd, od, rfl, h_slot⟩ := $hd
  have hA : Equiv.Read.At m m [(.obj bs os, 8), (.obj bd od, 16), (.obj b o, s.length)] [] bs os
      b o s.val pos.val :=
    ⟨Equiv.Read.grown_refl _ _, ⟨h_cur, h_text, $ha⟩, $hsrc, $hstr, $hpos,
      .head _, .tail _ (.tail _ (.head _))⟩
  have hin : ((Achates.Ptr.obj bd od, 16) : Achates.Ptr × Nat) ∈
      [(.obj bs os, 8), (.obj bd od, 16), ((.obj b o : Achates.Ptr), s.length)] :=
    .tail _ (.head _)
  generalize hrs : [((.obj bs os : Achates.Ptr), 8), (.obj bd od, 16),
    ((.obj b o : Achates.Ptr), s.length)] = rs at hA hin
  refine Equiv.Sim.equal ?_
  sim_unfold
  rw [$f:ident]
  sim_norm
  obtain ⟨M1, hr, hA, hu, hz1, hk1⟩ := hA.alloca (n := 16) (al := 8) (by decide)
  refine Equiv.Sim.step hr ?_
  sim_norm
  obtain ⟨M2, hr, hA, hl, hz2, hk2⟩ := hA.alloca (n := 16) (al := 8) (by decide)
  refine Equiv.Sim.step hr ?_
  sim_norm
  refine Equiv.Sim.cut (Q := fun a M' r => ∃ M'', (Achates.Mem.popFrame [.obj m.blocks.size 0,
    .obj M1.blocks.size 0]).run M' = .ok ((), M'') ∧ Equiv.Ret (Equiv.Read.Gives
      (Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x))) 16 8 m (.obj bd od) (.obj bs os)
      b o s pos []) a M'' r) ?_ (fun a M' h => ?_)
  rotate_left
  · obtain ⟨M'', h1, h2⟩ := h
    exact Equiv.Sim.step h1 (Equiv.Sim.leaf h2)
  have hbs := Equiv.accessOk_lt h_cur
  have hbt := Equiv.accessOk_lt h_text
  have hbd := Equiv.accessOk_lt h_slot
  have hend := fun {M : Achates.Mem} {S : List Aeneas.Std.U8} {p : Nat}
      (h : Equiv.Read.At m M rs [M1.blocks.size, m.blocks.size] bs os b o S p) =>
    h.ends_two (Nat.le_refl _) (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hfits : s.length < Aeneas.Std.Usize.max := by
    have h1 : s.length < 2 ^ 20 := $hsm
    have h2 := Aeneas.Std.Usize.bounds_eq
    scalar_tac
  refine Equiv.Sim.call_eq ($eat M2 _ b o s pos hA.text hA.le hfits hA.src _) (by sim_fuel_mono) rfl
      ?_
  rintro a M3 y hy ⟨hU, rfl, hF⟩
  rcases Equiv.Read.port_eat hy (by decide) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  rotate_left
  · have hA3 := hA.eaten hU hF (by rw [h3]; exact hA.le)
    obtain ⟨M4, hr, hA4, -⟩ := hend hA3
    obtain ⟨y1, p1⟩ := y
    subst h1 h3
    sim_norm
    subst hrs
    exact Equiv.Sim.leaf ⟨M4, hr, _, rfl, hA4.gives_none rfl (Nat.le_refl _) rfl⟩
  have hA3 := hA.eaten hU hF (by omega)
  obtain ⟨y1, p1⟩ := y
  dsimp only at h1 h3 hA3
  subst h1
  sim_norm
  simp only [ite_true]
  refine Equiv.Sim.step hA3.load ?_
  sim_norm
  have h_slotu : Equiv.AccessOk M3 m.blocks.size 0 16 8 true :=
    (Equiv.Read.grownBy_of_unchangedIn hU).access
      ((Equiv.accessOk_local (hk2 _ (by omega)) _ _ _ _).mpr hu)
  have h_slotr : Equiv.AccessOk M3 M1.blocks.size 0 16 8 true :=
    (Equiv.Read.grownBy_of_unchangedIn hU).access hl
  clear hA hU hF hr hy
  refine Equiv.Sim.loop_both (rf := fun x : Aeneas.Std.Usize × Bool =>
      $l s x.1 x.2)
    (fun b' M' x => M' = M3 ∧ b' = (.obj b (o + (x.1.val : Int)), x.2) ∧ x.1.val ≤ s.val.length ∧
      Equiv.Read.Scan s.val p1.val x.1.val x.2)
    (fun x => s.val.length + 1 - x.1.val)
    (fun b' M' x => M' = M3 ∧ b' = (.obj b (o + (x.1.val : Int)), x.2) ∧ x.1.val ≤ s.val.length ∧
      Equiv.Read.Scan s.val p1.val x.1.val x.2 ∧ (Equiv.Loop.cat s.val x.1.val = 0#u8 ∨
          Equiv.Loop.cat s.val x.1.val = 34#u8))
    (s := (p1, false)) ⟨rfl, rfl, by dsimp only; omega, Equiv.Read.Scan.nil _ _⟩ ?_ ?_
  · rintro _ _ ⟨p, esc⟩ ⟨rfl, rfl, hle, hsc⟩
    dsimp only at hle hsc ⊢
    rw [$eq:ident]
    sim_port [Equiv.Loop.cstr_at_eq]
    sim_norm
    refine Equiv.Sim.step (hA3.add0 hle) ?_
    sim_norm
    refine Equiv.Sim.step (hA3.char_at hle) ?_
    sim_norm
    rw [Equiv.Read.char_ne _ 0#u8 _ (by decide) (by decide)]
    by_cases h0 : Equiv.Loop.cat s.val p.val = 0#u8
    · rw [h0]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, rfl, rfl, hle, hsc, .inl h0⟩)
    have hlt : p.val < s.val.length := Equiv.Read.lt_of_char h0
    rw [bne_iff_ne.mpr h0]
    simp only [ite_true]
    refine Equiv.Sim.step (hA3.add0 hle) ?_
    sim_norm
    refine Equiv.Sim.step (hA3.char_at hle) ?_
    sim_norm
    rw [Equiv.Read.char_ne _ 34#u8 _ (by decide) (by decide)]
    by_cases h34 : Equiv.Loop.cat s.val p.val = 34#u8
    · rw [h34]
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.done ⟨_, rfl, rfl, rfl, hle, hsc, .inr h34⟩)
    rw [bne_iff_ne.mpr h34]
    simp only [ite_true]
    refine Equiv.Sim.step (hA3.add0 hle) ?_
    sim_norm
    refine Equiv.Sim.step (hA3.char_at hle) ?_
    sim_norm
    rw [Equiv.Read.char_eq _ 92#u8 _ (by decide) (by decide)]
    obtain ⟨p', hp', hv'⟩ := Equiv.Read.port_next hlt
    simp only [hp', Aeneas.Std.bind_ok]
    by_cases h92 : Equiv.Loop.cat s.val p.val = 92#u8
    · rw [decide_eq_true h92, ite_eq_left h92]
      simp only [ite_true]
      refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
      sim_norm
      refine Equiv.Sim.step (hA3.char_at (k := p.val + 1) (by omega)) ?_
      sim_norm
      rw [Equiv.Read.char_eq _ 34#u8 _ (by decide) (by decide), hv']
      have hsc1 := hsc.slash h92
      by_cases h1 : Equiv.Loop.cat s.val (p.val + 1) = 34#u8
      · rw [decide_eq_true h1, ite_eq_left h1]
        have hlt1 := Equiv.Read.lt_of_char (s := s.val) (e := p.val + 1) (by rw [h1]; decide)
        obtain ⟨p2, hp2, hv2⟩ := Equiv.Read.port_next (S := s) (e := p') (by omega)
        simp only [hp2, Aeneas.Std.bind_ok, Bool.not_true, Bool.false_eq_true, ite_false]
        refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
        sim_norm
        refine Equiv.Sim.step (hA3.add (k := p.val + 1) (d := 1) (by omega)) ?_
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.yield (p2, true) rfl ⟨rfl, by rw [hv2, hv']; rfl,
          by dsimp only; omega, by dsimp only; rw [hv2, hv']; exact hsc1.after (by rw [h1]; decide)⟩
          (by dsimp only; omega))
      rw [decide_eq_false h1, ite_eq_right h1]
      simp only [Bool.not_false, ite_true]
      refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
      sim_norm
      refine Equiv.Sim.step (hA3.char_at (k := p.val + 1) (by omega)) ?_
      sim_norm
      rw [Equiv.Read.char_eq _ 92#u8 _ (by decide) (by decide)]
      by_cases h2 : Equiv.Loop.cat s.val (p.val + 1) = 92#u8
      · rw [decide_eq_true h2, ite_eq_left h2]
        have hlt1 := Equiv.Read.lt_of_char (s := s.val) (e := p.val + 1) (by rw [h2]; decide)
        obtain ⟨p2, hp2, hv2⟩ := Equiv.Read.port_next (S := s) (e := p') (by omega)
        simp only [hp2, Aeneas.Std.bind_ok, ite_true]
        refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
        sim_norm
        refine Equiv.Sim.step (hA3.add (k := p.val + 1) (d := 1) (by omega)) ?_
        sim_norm
        exact Equiv.Sim.leaf (Equiv.Round.yield (p2, true) rfl ⟨rfl, by rw [hv2, hv']; rfl,
          by dsimp only; omega, by dsimp only; rw [hv2, hv']; exact hsc1.after (by rw [h2]; decide)⟩
          (by dsimp only; omega))
      rw [decide_eq_false h2, ite_eq_right h2]
      simp only [Bool.false_eq_true, ite_false]
      refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
      sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.yield (p', true) rfl ⟨rfl, by rw [hv']; rfl,
        by dsimp only; omega, by dsimp only; rw [hv']; exact hsc1⟩ (by dsimp only; omega))
    · rw [decide_eq_false h92, ite_eq_right h92]
      simp only [Bool.false_eq_true, ite_false]
      refine Equiv.Sim.step (hA3.add (k := p.val) (d := 1) (by omega)) ?_
      sim_norm
      exact Equiv.Sim.leaf (Equiv.Round.yield (p', esc) rfl ⟨rfl, by rw [hv'],
        by dsimp only; omega, by dsimp only; rw [hv']; exact hsc.succ h0 h34⟩
            (by dsimp only; omega))
  · rintro _ M3 ⟨e, esc⟩ - ⟨rfl, rfl, hle, hsc, hch⟩
    dsimp only at hle hsc hch ⊢
    have h_ae := hsc.1
    refine Equiv.Sim.step (hA3.add0 hle) ?_
    sim_norm
    refine Equiv.Sim.step (hA3.char_at hle) ?_
    sim_norm
    sim_port [Equiv.Loop.cstr_at_eq]
    rw [Equiv.Read.char_ne _ 34#u8 _ (by decide) (by decide)]
    by_cases h34 : Equiv.Loop.cat s.val e.val = 34#u8
    rotate_left
    · rw [bne_iff_ne.mpr h34]
      simp only [ite_true]
      obtain ⟨M4, hr, hA4, -⟩ := hend hA3
      subst hrs
      exact Equiv.Sim.leaf ⟨M4, hr, _, rfl, hA4.gives_none rfl (by omega) rfl⟩
    rw [h34]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    have hlt : e.val < s.val.length := Equiv.Read.lt_of_char (by rw [h34]; decide)
    obtain ⟨S', hS1, hS2, hS3⟩ := Equiv.Read.port_nul hlt
    obtain ⟨p2, hp2, hv2⟩ := Equiv.Read.port_next hlt
    have hS4 : S'.val.length = s.val.length := hS3
    obtain ⟨t, ht1, ht2⟩ := Equiv.Read.port_sub (S := S') (a := p1) (e := e) h_ae (by omega)
    obtain ⟨v, hv1, hv3⟩ := Equiv.Read.port_vec t
    simp only [hS1, hp2, ht1, hv1, Aeneas.Std.bind_ok]
    refine Equiv.Sim.step (hA3.add0 hle) ?_
    sim_norm
    obtain ⟨M4, hr, hA4, hM4⟩ := hA3.nul hlt
    refine Equiv.Sim.step hr ?_
    sim_norm
    refine Equiv.Sim.step (hA4.add (k := e.val) (d := 1) (by rw [List.length_set]; omega)) ?_
    sim_norm
    obtain ⟨M5, hr, hA5, hM5⟩ := hA4.move (k := e.val + 1) (by rw [List.length_set]; omega)
    refine Equiv.Sim.step hr ?_
    sim_norm
    rw [← hS2, ← hv2] at hA5
    have hreg : ∀ {M : Achates.Mem}, Equiv.Region M (.obj b o) (S'.val ++ [⟨0⟩]) →
        Equiv.Region M (.obj b (o + (p1.val : Int))) (t.val ++ [⟨0⟩]) := fun h => by
      rw [ht2, hS2]
      exact Equiv.Read.region_cut (hS2 ▸ h) h_ae hlt rfl
    have hcat : ∀ k, k < e.val → Equiv.Loop.cat S'.val k = Equiv.Loop.cat s.val k := fun k hk => by
      rw [hS2]
      exact Equiv.Read.cat_set _ hk
    have htake : S'.val.take pos.val = s.val.take pos.val := by
      rw [hS2, List.take_set_of_le (by omega)]
    have ho : 0 ≤ o := by
      obtain ⟨_, _, _, he, -, -, h0, -⟩ := hA3.text
      cases he
      exact h0
    have hR : ∀ (m : Achates.Mem) (q : Achates.Ptr) (v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
        Equiv.FieldIs m q 8 Achates.U32 (Achates.SInt.toU 32 (1 : Achates.I32)) →
        Equiv.CStrField m q 0 v.val →
        Equiv.Tree.Holds ($node (fun v => ∃ x, v = .String x)) m q (.String v) := fun m q v h8 h0 =>
      ⟨1, ⟨v, rfl⟩, h8, h0⟩
    have hacc : ∀ {i : Nat}, Equiv.AccessOk M3 i 0 16 8 true → Equiv.AccessOk M5 i 0 16 8 true :=
      fun h => by
        rw [hM5, hM4]
        exact (Equiv.accessOk_wr _ _ _ _ _ _ _ _ _).mpr ((Equiv.accessOk_wr _ _ _ _ _ _ _ _ _).mpr
            h)
    cases esc with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨hr3, M6, hr4, M7, hr5, hA7, h8, h0, hd7, -⟩ := hA5.put (hA5.grown.access h_slot)
          (.inl hin)
        $hds (by rw [hS4]; exact $hdt) (Achates.SInt.toU 32 (1 : Achates.I32)) b
        (o + (p1.val : Int))
      refine Equiv.Sim.step hr3 ?_
      sim_norm
      refine Equiv.Sim.step hr4 ?_
      sim_norm
      refine Equiv.Sim.step hr5 ?_
      sim_norm
      obtain ⟨M8, hr, hA8, hk8⟩ := hend hA7
      have hkd := hk8 bd (by omega) (by omega)
      subst hrs
      refine Equiv.Sim.leaf ⟨M8, hr, _, rfl, hA8.gives ((Equiv.accessOk_local hkd _ _ _ _).mpr hd7)
        hS3 (by omega) htake (Equiv.Read.stays_string (fun m q => hR m q v)
          (Equiv.Tree.fieldIs_local hkd h0) (Equiv.Tree.fieldIs_local hkd h8)
          (.inl ⟨p1.val, rfl, ho, ?_, ?_⟩))⟩
      · rw [hv3, ht2, List.length_take, List.length_drop]
        omega
      · rw [hv3]
        exact hreg hA8.text
    | true =>
      simp only [ite_true]
      obtain ⟨M6, hr, hr1, M7, hr2, hA7, hTa, hz7, hk7⟩ := hA5.empty (k := m.blocks.size)
        (Nat.le_refl _) (by omega) (by omega) (hacc h_slotu)
      refine Equiv.Sim.step hr ?_
      sim_norm
      refine Equiv.Sim.step hr1 ?_
      sim_norm
      refine Equiv.Sim.step hr2 ?_
      sim_norm
      have hview : ∀ f p, $w f p = Equiv.viewBody p := fun _ _ => rfl
      simp only [hview]
      obtain ⟨a, M8, hr, hU, hasz, hag, hal⟩ := Equiv.run_viewBody (m := M7) (c := t.val)
        (.inr ⟨hreg hA7.text, hsc.no_nul hcat (by omega) ht2⟩)
      refine Equiv.Sim.step hr ?_
      sim_norm
      have hA8 := hA7.same hU
      have hTa8 := Equiv.taBstr_same (Equiv.sameOld_of_unchanged hU) hTa
      have h_slotr8 : Equiv.AccessOk M8 M1.blocks.size 0 16 8 true := by
        have h1 := (Equiv.accessOk_local (hk7 M1.blocks.size (by omega)) _ _ _ _).mpr (hacc h_slotr)
        exact (Equiv.accessOk_local (Equiv.sameOld_of_unchanged hU _ (Equiv.accessOk_lt h1)) _ _ _
            _).mpr h1
      have hview : ∀ k, k ≠ b → Equiv.OtherView (.obj k 0) a := fun k hk => by
        intro b1 o1 b2 o2 h1 h2
        rw [hag] at h2
        cases h1
        cases h2
        exact hk
      obtain ⟨M9, hr, hA9, hIn, hby, hz9, hk9⟩ := hA8.put_bstr (k := M1.blocks.size) (a := a)
          (x := t)
        (by omega) (by omega) (by omega) h_slotr8 ⟨hasz, _, hag, hal, Equiv.Read.region_front
            (hreg hA8.text)⟩
        (hview _ (by omega))
      refine Equiv.Sim.step hr ?_
      sim_norm
      have hstat : Equiv.StaticsReady $init M9 :=
        hA9.grown.statics $hst (by clear * -; keeps_run) (by
          subst hrs
          simp only [List.forall_mem_cons]
          exact ⟨$hsh, $hdh, $hth, by simp⟩)
      refine Equiv.Sim.call_eq ($esc M9 ctx (.obj m.blocks.size 0) (.obj M1.blocks.size 0) t hstat
        (hA9.grown.parent hctx) (Equiv.Read.empty_local hTa8 (hk9 _ (by omega))) hIn
        ⟨.inl (by omega), nofun, fun b1 o1 h => ?_⟩
        ($hrm t ?_ (hsc.first hcat (by omega) ht2))
        (Equiv.notStatic_local $hst 0) (hz1 ▸ Equiv.notStatic_local $hst 1)
            (hsc.first hcat (by omega) ht2)) ($mono _ _ _) rfl ?_
      · cases h
        rw [hby]
        exact ⟨hview _ (by omega), nofun⟩
      · show t.val.length ≤ s.val.length
        rw [ht2, List.length_take, List.length_drop]
        omega
      rintro r M10 ⟨y, w⟩ hy ⟨hg, rfl, q', hq, hTa', hfr⟩
      have hg' := Equiv.Read.grownBy_of_taGrownIn hg
      have hA10 : Equiv.Read.At m M10 rs [M1.blocks.size, m.blocks.size] bs os b o S'.val p2.val :=
          by
        refine hA9.call hg' (fun i j hi _ r hr => ?_) (hg'.field hA9.src fun r hr => ?_)
          (hg'.region hA9.text fun r hr => ?_) rfl hA9.le
        all_goals
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> exact .inl (by omega)
      obtain ⟨M11, hr, hA11, hk11⟩ := hend hA10
      cases y with
      | none =>
        simp only [Option.isSome_none, Bool.not_false, ite_true]
        subst hrs
        refine Equiv.Sim.leaf ⟨M11, hr, _, rfl, hA11.gives_none hS3 (by omega) htake⟩
      | some y =>
        clear hr hA11 hk11
        obtain ⟨hq1, hq2⟩ := hq rfl
        obtain ⟨c, rfl, hreg'⟩ := Equiv.Read.region_taEnd hTa'.2.2.2.1 hq1 hq2
        have hc : m.blocks.size ≤ c ∧ c ≠ m.blocks.size ∧ c ≠ M1.blocks.size := by
          rcases hfr with h | h
          · cases h
          · have h1 := h c 0 rfl
            have h2 := Equiv.accessOk_lt h_slotr8
            omega
        obtain ⟨z, hz, hzv⟩ := Equiv.Read.port_bstr0 (Aeneas.Std.alloc.vec.Vec.deref w)
        obtain ⟨v', hv', hvv⟩ := Equiv.Read.port_vec z
        dsimp only
        have hn : Aeneas.Std.core.option.Option.is_none (some y) = false := rfl
        simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false]
        refine Equiv.Sim.step (Equiv.fieldIs_start hTa'.2.1) ?_
        sim_norm
        obtain ⟨hr3, M12, hr4, M13, hr5, hA13, h8, h0, hd13, hk13⟩ := hA10.put
            (hA10.grown.access h_slot)
          (.inl hin) $hds (by rw [hS4]; exact $hdt) (Achates.SInt.toU 32 (1 : Achates.I32)) c 0
        refine Equiv.Sim.step hr3 ?_
        sim_norm
        refine Equiv.Sim.step hr4 ?_
        sim_norm
        refine Equiv.Sim.step hr5 ?_
        sim_norm
        obtain ⟨M14, hr, hA14, hk14⟩ := hend hA13
        have hkd := hk14 bd (by omega) (by omega)
        subst hrs
        refine Equiv.Sim.leaf ⟨M14, hr, (0#i32, _, S', p2), (by
          refine (ite_eq_right (by rw [hn]; decide)).trans ?_
          rw [hz, Aeneas.Std.bind_ok, hv', Aeneas.Std.bind_ok]), hA14.gives
              ((Equiv.accessOk_local hkd _ _ _ _).mpr hd13)
          hS3 (by omega) htake (Equiv.Read.stays_string (fun m q => hR m q v')
            (Equiv.Tree.fieldIs_local hkd h0) (Equiv.Tree.fieldIs_local hkd h8)
            (.inr ⟨c, rfl, by omega, ?_⟩))⟩
        rw [hvv, hzv, Equiv.Tree.deref_val]
        exact Equiv.region_frame_at (Equiv.Read.region_cnt hreg') fun _ =>
          (hk14 c hc.2.1 hc.2.2).trans (hk13 c (by omega))))
