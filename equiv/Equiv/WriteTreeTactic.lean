import Equiv.WriteTreeLoop

/-!
# The script of a function that writes a tree as JSON

`sim_write_tree` proves the theorem of a function that appends the text of
a node to a talloc buffer and calls itself for the elements of a list, by
an induction over the depth of the tree (`TreeWriter`). The string
literals of the C side are found by its generator, by what they hold.
-/

namespace Equiv

set_option hygiene false in
/-- The tag of the node, read, and the test on it that leads to the
node's kind. -/
macro "write_tree_tag" : tactic => `(tactic| (
  obtain ⟨hprn, htag, hval⟩ := hrel
  dsimp only [Equiv.Gen.Tag_mpv_node] at htag
  obtain ⟨t1, ht1, hl1⟩ := hk.field htag
  sim_head
  refine Equiv.Sim.step ht1 ?_
  sim_head
  refine Equiv.Sim.step hl1 ?_
  sim_head
  refine Equiv.Sim.once ?_))

set_option hygiene false in
/-- The end of a kind: 0, and the buffer. -/
macro "write_tree_end" : tactic => `(tactic| (
  sim_head
  exact Equiv.Sim.leaf ⟨_, rfl, rfl, hH'⟩))

set_option hygiene false in
/-- `null`. -/
macro "write_tree_none" : tactic => `(tactic| (
  write_tree_tag
  obtain rfl : u = _ := hw
  sim_head
  refine Equiv.Sim.append_lit hx h0 hF hL hH hc_null (by decide) hroom (by sim_fuel_mono)
    (fun a => by sim_fuel_mono) (fun M' hH' => ?_)
  write_tree_end))

set_option hygiene false in
/-- `true` or `false`. -/
macro "write_tree_flag" : tactic => `(tactic| (
  write_tree_tag
  obtain rfl : u = _ := hw
  sim_head
  refine Equiv.Sim.step (Equiv.fieldIs_start (hk.field hval)) ?_
  sim_head
  refine Equiv.Sim.append_lit hx h0 hF hL hH
    (hc_true.pick (p := x ≠ 0#i32) (Equiv.flag_ne x) hc_false)
    (by split <;> decide) hroom (by sim_fuel_mono)
    (fun a => by sim_fuel_mono) (fun M' hH' => ?_)
  write_tree_end))

set_option hygiene false in
/-- A number, by `%ld`. -/
macro "write_tree_int" : tactic => `(tactic| (
  write_tree_tag
  obtain rfl : u = _ := hw
  sim_head
  refine Equiv.Sim.step (Equiv.fieldIs_start (hk.field hval)) ?_
  sim_head
  refine Equiv.Sim.append_long hp hF hL hH hc_long x hroom (by sim_fuel_mono) (fun M' a hH' => ?_)
  write_tree_end))

set_option hygiene false in
/-- A number, by `%f`, in quotes where JSON has none for it. -/
macro "write_tree_double" : tactic => `(tactic| (
  write_tree_tag
  obtain ⟨f, hf, rfl⟩ := hw
  have hld := Equiv.load_double (Equiv.fieldIs_start (hk.field hval))
  sim_head
  refine Equiv.Sim.step hld ?_
  sim_head
  refine Equiv.Sim.step hld ?_
  sim_head
  refine Equiv.Sim.append_double hp hF hL hH hc_double
    (hc_plain.pick (p := Equiv.Json.finite x = true ∨ Equiv.i32 ind = 0#i32)
      (Equiv.quote_iff x ind) hc_quote) hprn hf hroom (by sim_fuel_mono) (fun M' a hH' => ?_)
  write_tree_end))

set_option hygiene false in
/-- A string, as it is or as a literal. -/
macro "write_tree_string" : tactic => `(tactic| (
  write_tree_tag
  obtain rfl : u = _ := hw
  obtain ⟨c, z, hfc, hc, hca, hz⟩ := Equiv.without_cstr hval
  have hld := Equiv.fieldIs_start (hk.field hfc)
  sim_head
  refine Equiv.Sim.ite_bind (fun h1 => ?_) (fun h1 => ?_)
  · rw [ite_eq_left ((Equiv.i32_eq_zero ind).mp h1)] at hroom hsm ⊢
    rw [← Equiv.cnt_cnt, ← hz] at hroom hsm ⊢
    sim_head
    refine Equiv.Sim.step hld ?_
    sim_head
    refine Equiv.Sim.append_arg hx h0 hF hL hH hc hca hsm hroom (by sim_fuel_mono)
      (fun a => by sim_fuel_mono) (fun M' hH' => ?_)
    write_tree_end
  · rw [ite_eq_right (mt (Equiv.i32_eq_zero ind).mpr h1)] at hroom hsm ⊢
    sim_head
    refine Equiv.Sim.step hld ?_
    sim_head
    refine Equiv.Sim.append_json_str hs hF hL hH hc hca hz hsm hroom (by sim_fuel_mono)
      (fun M' hH' => ?_)
    write_tree_end))

set_option hygiene false in
/-- A byte array, which the writer refuses. -/
macro "write_tree_bytes" : tactic => `(tactic| (
  write_tree_tag
  obtain rfl : u = _ := hw
  sim_head
  refine Equiv.Sim.leaf ⟨_, rfl, rfl, ?_⟩
  rwa [List.append_nil]))

set_option hygiene false in
/-- The key of the element `n`, and its colon. -/
macro "write_tree_key" : tactic => `(tactic| (
  have hky' := hky rfl
  rw [Equiv.keyText_key hky'] at hz hz1
  simp only [List.length_append, List.length_cons, List.length_nil] at hz1
  have hk4 := hH4.liveKept
  obtain ⟨ak, hak, hlk⟩ := hk4.field hqk
  obtain ⟨ek, hek, hck⟩ := Equiv.idx_elem hka hky' hn'
  obtain ⟨c, z, hfc, hc, hca, hcz⟩ := Equiv.without_cstr hck
  sim_head
  refine Equiv.Sim.step hak ?_
  sim_head
  refine Equiv.Sim.step hlk ?_
  sim_head
  refine Equiv.Sim.step (hk4.add hek) ?_
  sim_head
  refine Equiv.Sim.step (Equiv.fieldIs_start (hk4.field hfc)) ?_
  sim_head
  refine Equiv.Sim.append_json_str hs hF hL hH4 hc hca hcz (by omega)
    (by simp only [List.length_append]; omega) (by sim_fuel_mono) (fun M5 hH5 => ?_)
  sim_head
  refine Equiv.Sim.append_lit hx h0 hF hL hH5 hc_colon (by decide)
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    (by sim_fuel_mono) (fun a => by sim_fuel_mono) (fun Mv hHv => ?_)))

set_option hygiene false in
/-- An element that has no key. -/
macro "write_tree_bare" : tactic => `(tactic| (
  have hHv := hH4
  simp only [Json.keyText, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hz hz1
  simp only [List.length_append, List.length_cons, List.length_nil] at hz1))

set_option hygiene false in
/-- A list between the literals `o` and `c`, whose elements start by the
steps `k`. -/
macro "write_tree_list " o:term:max c:term:max k:tactic : tactic => `(tactic| (
  write_tree_tag
  obtain ⟨ls, hls, hnum, hlen, ⟨qv, hqv, hva⟩, ⟨qk, hqk, hka⟩⟩ := hval
  obtain ⟨nx, w, hnx, hit, rfl⟩ := hw
  have hls' := Equiv.fieldIs_start (hk.field hls)
  sim_head
  refine Equiv.Sim.step hls' ?_
  sim_head
  refine Equiv.Sim.step ht1 ?_
  sim_head
  refine Equiv.Sim.step hl1 ?_
  sim_head
  refine Equiv.Sim.append_lit hx h0 hF hL hH $o (by decide) (Equiv.room_left hroom rfl)
    (by sim_fuel_mono) (fun a => by sim_fuel_mono) (fun M1 hH1 => ?_)
  sim_head
  refine Equiv.Sim.next_indent (fun x hx1 => ?_)
  obtain rfl := Equiv.next_unique hx1 hnx
  have hlen' : l.values.val.length < 2 ^ 31 := hlen
  sim_head
  refine Equiv.Sim.write_items hH1 hit ?_ ?_ ?_
  · intro M2 hH2
    have hk2 := hH2.liveKept
    sim_head
    refine Equiv.Sim.step (Equiv.fieldIs_start (hk2.field hnum)) ?_
    sim_head
    refine Equiv.Sim.pick ((Equiv.idx_more hlen' hlen').mpr (Nat.lt_irrefl _)) ?_
    exact Equiv.Sim.leaf (Equiv.items_stop hH2)
  · intro M2 n t2 w1 u hn hw1 hky hu hH2 ht2 hz
    have hk2 := hH2.liveKept
    have hn' : n < 2 ^ 31 := Nat.lt_trans hn hlen'
    have hz1 := congrArg List.length hz
    simp only [List.length_append, List.length_cons, List.length_nil] at hz1 hroom hsm ht2
    sim_head
    refine Equiv.Sim.step (Equiv.fieldIs_start (hk2.field hnum)) ?_
    sim_head
    refine Equiv.Sim.skip (fun h => (Equiv.idx_more hn' hlen').mp h hn) ?_
    sim_head
    refine Equiv.Sim.once ?_
    refine Equiv.Sim.append_lit_if (l' := if n = 0 then [] else [44#u8]) hx h0 hF hL hH2 hc_comma
      (fun h => ite_eq_right ((Equiv.idx_first hn').mp h))
      (fun h => ite_eq_left (Decidable.not_not.mp (mt (Equiv.idx_first hn').mpr h)))
      (by decide) (by rw [List.length_append]; omega) (by sim_fuel_mono)
      (fun a => by sim_fuel_mono) (fun M3 hH3 => ?_)
    sim_head
    refine Equiv.Sim.append_indent hi hF hL hH3 (by simp only [List.length_append]; omega)
      (by sim_fuel_mono) (fun M4 hH4 => ?_)
    sim_head
    $k
    have hkv := hHv.liveKept
    obtain ⟨av, h_av, hlv⟩ := hkv.field hqv
    obtain ⟨ev, hev, hrv⟩ := Equiv.idx_elem hva hn hn'
    sim_head
    refine Equiv.Sim.step h_av ?_
    sim_head
    refine Equiv.Sim.step hlv ?_
    sim_head
    refine Equiv.Sim.step (hkv.add hev) ?_
    sim_head
    refine Equiv.Sim.call_ok (ih ev _ x w1 _ _ hrv hw1 hHv
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) (by omega))
      (hmono b ev x) rfl ?_
    rintro _ M7 ⟨-, hH7⟩
    sim_head
    refine Equiv.Sim.step (Equiv.idx_next (Nat.lt_of_le_of_lt hn hlen')) ?_
    sim_head
    exact Equiv.Sim.leaf (Equiv.items_next hn hH7 hu (hz.trans (by simp only [List.append_assoc]))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega))
  · intro M2 n2 hH2
    sim_head
    refine Equiv.Sim.append_indent hi hF hL hH2
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hroom ⊢; omega)
      (by sim_fuel_mono) (fun M3 hH3 => ?_)
    sim_head
    refine Equiv.Sim.append_lit hx h0 hF hL hH3 $c (by decide)
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hroom ⊢; omega)
      (by sim_fuel_mono) (fun a => by sim_fuel_mono) (fun M4 hH4 => ?_)
    sim_head
    exact Equiv.Sim.leaf ⟨_, rfl, rfl, hH4.cast (by simp only [List.append_assoc])⟩))

set_option hygiene false in
/-- The theorem of the writer `fn` of a tree. -/
macro "sim_write_tree "
    &"buf" hb:ident hf:ident &"tree" hsrc:ident &"room" hr:ident &"small" hsml:ident
    &"heap" hh:ident &"statics" hst:ident &"append" hxa:ident &"whole" hb0:ident
    &"print" hpr:ident &"by" hc1:ident hc2:ident &"quoted" hws:ident &"indent" hai:ident
    &"in" fn:ident &"none" cnull:ident &"yes" ctrue:ident &"no" cfalse:ident &"long" clong:ident
    &"bare" cplain:ident &"quote" cquote:ident &"double" cdouble:ident &"open" copen:ident
    &"first" cfirst:ident &"comma" ccomma:ident &"colon" ccolon:ident &"close" cclose:ident
    &"last" clast:ident : tactic => do
  let eqn := Lean.mkIdent (fn.getId ++ `eq_2)
  `(tactic| (
  have hmono : ∀ p e ind, Equiv.FuelMono fun f => $fn f p e ind :=
    fun p e ind => Equiv.FuelMono.of_rec
      (c := fun f (i : Achates.Ptr × Achates.Ptr × Achates.I32) =>
        $fn f i.1 i.2.1 i.2.2)
      (fun _ _ => rfl) (fun n ih => by
        have ih' : ∀ p e ind, Equiv.FuelLe ($fn n p e ind)
          ($fn (n + 1) p e ind) := fun p e ind => ih (p, e, ind)
        clear ih
        rintro ⟨p, e, ind⟩
        show Equiv.FuelLe ($fn (n + 1) p e ind)
          ($fn (n + 2) p e ind)
        rw [$eqn:ident, $eqn:ident]
        fuel_le_rec ih') (p, e, ind)
  have hx : Equiv.XappendSpec _ _ := $hxa
  have h0 : Equiv.Bstr0Spec _ := $hb0
  have hp : Equiv.AsprintfSpec _ _ := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    a15 a16 a17 a18 a19 a20 a21 a22 => $hpr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16
      a17 a18 a19 a20 a21 a22 _ $hc1 $hc2
  have hs : Equiv.WriteStrSpec _ _ := fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    $hws a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 _ $hc1 $hc2
  have hi : Equiv.IndentSpec _ _ := $hai
  have hF : Equiv.Fixed _ _ := ⟨by clear * -; keeps_run, $hh⟩
  have hL : Equiv.Loose [] := by loose
  have hc_null : Equiv.Literal _ _ [110#u8, 117#u8, 108#u8, 108#u8] :=
    $cnull
  have hc_true : Equiv.Literal _ _ [116#u8, 114#u8, 117#u8, 101#u8] :=
    $ctrue
  have hc_false : Equiv.Literal _ _ [102#u8, 97#u8, 108#u8, 115#u8, 101#u8] :=
    $cfalse
  have hc_long : Equiv.Literal _ _ [37#u8, 108#u8, 100#u8] :=
    $clong
  have hc_plain : Equiv.Literal _ _ [] :=
    $cplain
  have hc_quote : Equiv.Literal _ _ [34#u8] :=
    $cquote
  have hc_double : Equiv.Literal _ _ [37#u8, 115#u8, 37#u8, 102#u8, 37#u8, 115#u8] :=
    $cdouble
  have hc_open : Equiv.Literal _ _ [123#u8] :=
    $copen
  have hc_first : Equiv.Literal _ _ [91#u8] :=
    $cfirst
  have hc_comma : Equiv.Literal _ _ [44#u8] :=
    $ccomma
  have hc_colon : Equiv.Literal _ _ [58#u8] :=
    $ccolon
  have hc_close : Equiv.Literal _ _ [125#u8] :=
    $cclose
  have hc_last : Equiv.Literal _ _ [93#u8] :=
    $clast
  refine Equiv.TreeWriter.end (fun d => ?_) $hst $hb $hf $hsrc $hr $hsml
  clear $hsrc $hr $hsml $hb $hf $hst
  induction d with
  | zero => intro e v ind u t M _ hw; exact hw.elim
  | succ d ih =>
    intro e v ind u t M hrel hw hH hroom hsm
    refine Equiv.Equal.succ (Equiv.Sim.equal ?_)
    simp (config := { zeta := false }) only [$eqn:ident]
    have hk := hH.liveKept
    cases v with
    | None => write_tree_none
    | Flag x => write_tree_flag
    | Int64 x => write_tree_int
    | Double x => write_tree_double
    | String x => write_tree_string
    | ByteArray x => write_tree_bytes
    | NodeMap l =>
      write_tree_list (.yes (by decide) hc_open) (.yes (by decide) hc_close) write_tree_key
    | NodeArray l =>
      write_tree_list (.no (by decide) hc_first) (.no (by decide) hc_last) write_tree_bare))

end Equiv
