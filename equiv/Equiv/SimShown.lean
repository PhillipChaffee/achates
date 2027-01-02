import Equiv.SimLog
import Equiv.SimTables

/-!
# The template that logs the names of a list

`stream_print_proto_list` logs a line, asks a callee for a new talloc array
of names, logs a line for each name, frees the array, and logs how many
there were. The port does the same through its outside world, with the loop
in a function of its own that counts.

A call of `mp_msg` leaves the memory as it is (`Equiv.Host.mpMsg`), so what
the function holds it holds still (`NamesHeld.still`).
-/

namespace Equiv
open Achates

variable {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop} {M : Mem}

/-- `count++` on both sides. -/
theorem Sim.count {q : I32} {n : Nat} {k : Nat → I32 → Achates.M α}
    {rk : Aeneas.Std.I32 → Aeneas.Std.Result γ} (hq : SInt.toInt q = (n : Int))
    (hn : n + 1 < 2 ^ 31)
    (hk : ∀ q', SInt.toInt q' = ((n + 1 : Nat) : Int) → Sim P (fun f => k f q') M (rk (i32 q'))) :
    Sim P (fun f => (liftM (SInt.add q 1) : Achates.M I32) >>= k f) M (i32 q + 1#i32 >>= rk) := by
  obtain ⟨q', h1, h2⟩ := i32_next hq hn
  rw [show (i32 q + 1#i32 : Aeneas.Std.Result Aeneas.Std.I32) = .ok (i32 q') from i32_add h1,
    result_bind_ok]
  exact Sim.lift_ok h1 (hk q' h2)

/-- A loop that counts, where the port's gives back the count and the world:
`G` holds of the memory after it. -/
theorem Sim.count_loop {β σ W : Type} {rg : σ → Aeneas.Std.Result (Aeneas.Std.I32 × W)}
    {rk : Aeneas.Std.I32 × W → Aeneas.Std.Result γ} (num : β → I32) (G : Mem → Prop)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s →
      Sim (Round (fun b M r => ∃ w, r = rk (i32 (num b), w) ∧ G M) (fun s => rg s >>= rk) Inv μ
        (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M w, G M → Sim P (fun f => k f b) M (rk (i32 (num b), w))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.value_loop (fun b => i32 (num b)) G Inv μ hI hbody hk

/-- `Sim.count_loop` in a world that goes on. -/
theorem Sim.count_loop_seen {β σ W : Type} {rg : σ → Aeneas.Std.Result (Aeneas.Std.I32 × W)}
    {rk : Aeneas.Std.I32 × W → Aeneas.Std.Result γ} {sees : Nat → W → Prop} (num : β → I32) (G : Mem → Prop)
    (Inv : β → Mem → σ → Prop) (μ : σ → Nat) (state : σ → W)
    {body : Nat → Unit → β → Achates.M (ForInStep β)} {k : Nat → β → Achates.M α} {b : β} {s : σ}
    (hw : sees M.world (state s)) (hI : Inv b M s)
    (hbody : ∀ b M s, Inv b M s → sees M.world (state s) →
      Sim (Round (fun b M r => ∃ w, r = rk (i32 (num b), w) ∧ G M ∧ sees M.world w) (fun s => rg s >>= rk)
        (fun b M s => Inv b M s ∧ sees M.world (state s)) μ (μ s)) (fun f => body f () b) M (rg s >>= rk))
    (hk : ∀ b M w, G M → sees M.world w → Sim P (fun f => k f b) M (rk (i32 (num b), w))) :
    Sim P (fun f => forIn (Fuel.mk f) b (body f) >>= k f) M (rg s >>= rk) :=
  Sim.value_loop_seen (fun b => i32 (num b)) G Inv μ state hw hI hbody hk

open Lean in
set_option hygiene false in
/-- `sim_msg` for a function that holds lists (`NamesHeld`). -/
macro "names_msg " con:ident &" text " txt:ident &" args " t:tacticSeq : tactic => `(tactic| (
  names_norm
  if_seen (
    refine Equiv.Sim.call_eq ($con _ _ _ _ _ _ _ _ _ h_sees ?_ ?_) (by sim_fuel_mono)
      (by with_unfolding_all rfl) ?_)
  else (
    refine Equiv.Sim.call_eq ($con _ _ _ _ _ _ _ _ _ ?_ ?_) (by sim_fuel_mono)
      (by with_unfolding_all rfl) ?_)
  · exact hH.cstr $txt
  · ($t)
  if_seen (rintro _ M h' - ⟨hU, h_sees⟩) else (rintro _ M h' - hU)
  replace hH := hH.still hU
  names_norm))

open Lean in
set_option hygiene false in
/-- A function that logs the names of the list that the callee of `calls`
makes: `t1` before them, `t2` for each and `t3` with their number after.
`log` is the contract of `mp_msg`. The port `port` walks the list in
`walk`, whose loop is `loop`. -/
macro "sim_shown_names " &"calls " "[" calls:ident,* "]" &"log " log:ident &"texts " t1:ident
    t2:ident t3:ident &"port " port:ident &"walk " walk:ident &"loop " loop:ident : tactic => do
  let loopEq := mkIdent (loop.getId ++ `eq_1)
  `(tactic| (
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_norm
  have hH := Equiv.NamesHeld.start h_parents
  unfold $port $walk
  sim_flat []
  names_msg $log text $t1 args exact trivial
  names_ask [$calls,*] as b M l h1 h_names
  names_norm
  sim_flat []
  have h_len := h_names.1
  seen_loop (fun x => x.1) Equiv.Sim.count_loop (σ := H × Aeneas.Std.I32 × Aeneas.Std.Usize)
    (rg := fun x => $loop inst x.1 v_log (Aeneas.Std.alloc.vec.Vec.deref l) x.2.1 x.2.2)
    (s := (h1, 0#i32, 0#usize)) (fun b => b.1) (Equiv.NamesHeld m .null [] 0 false [(b, l.val)])
    (fun b' M' x => Equiv.NamesHeld m .null [] 0 false [(b, l.val)] M' ∧ x.2.1 = Equiv.i32 b'.1 ∧
      Achates.SInt.toInt b'.1 = (x.2.2.val : Int) ∧ Achates.SInt.toInt b'.2 = (x.2.2.val : Int) ∧
      x.2.2.val ≤ l.val.length)
    (fun x => l.val.length - x.2.2.val) ⟨hH, rfl, rfl, rfl, Nat.zero_le _⟩ ?_ ?_
  · clear hH
    rintro ⟨q, i⟩ M ⟨h2, n, k⟩ ⟨hH, hn, h_cnt, hi, hk⟩
    seen_intro
    simp only [] at hn h_cnt hi hk ⊢
    subst hn
    rw [$loopEq:ident]
    names_norm
    have h_list := hH.list (b := b) (y := l.val) (by simp)
    names_reads
    sim_flat []
    sim_if (h_list.end_iff hk).trans (not_congr Equiv.usize_lt_slice.symm)
    · seen_done ⟨h2, rfl, hH⟩
    have hlt : k.val < l.val.length := Equiv.usize_lt_slice.mp hq
    obtain ⟨k1, hk1, hk1v⟩ := Equiv.usize_next l hlt
    refine Equiv.Sim.once ?_
    names_norm
    names_reads
    sim_flat [Equiv.row_index l k hlt]
    names_msg $log text $t2 args exact ⟨h_list.name hlt, trivial⟩
    sim_flat []
    refine Equiv.Sim.count h_cnt (by omega) (fun q' hq' => ?_)
    names_norm
    refine Equiv.Sim.next hi (by omega) (fun i' hi' => ?_)
    names_norm
    sim_flat [hk1]
    seen_yield (_, _, k1) ⟨hH, rfl, by rw [hq', hk1v], by rw [hi', hk1v], by names_omega⟩ (by names_omega)
  · clear hH
    intro x M h3 hH
    seen_intro
    refine Equiv.Sim.port_end ?_
    sim_flat []
    names_norm
    carry refine Equiv.Sim.names_free (xs := []) hH (fun M hH => ?_)
    names_norm
    names_msg $log text $t3 args exact ⟨⟨rfl, rfl⟩, trivial⟩
    seen_leaf ⟨_, rfl, hH.unchanged⟩))

end Equiv
