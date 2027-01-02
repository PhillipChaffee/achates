import Equiv.SimStolen
import Equiv.SimWorld

/-!
# The script of a function that moves what a callee allocated

`sim_stolen` proves the theorem of `network.c`'s `header_to_utf8` by the steps
of `Equiv/SimStolen.lean`. The first callee may write a message, so in a world
that goes on between calls its theorem says how the world is seen after it;
what follows asks the world nothing.
-/

namespace Equiv
open Achates

open Lean in
set_option hygiene false in
/-- A function that moves what the callee of `hc` allocated under its own
talloc parent `c`, after the callee of `hg` gave it a string. `h` is the
`struct bstr` argument's hypothesis, `hct` the parent's, `hp` that the
parents of the caller's blocks are blocks (`ParentsIn`), `hl` that the
struct argument's logger can be read, and `r` the port's function. The
second callee's theorem is stated with where an allocation lies
(`FreshBstr`). -/
macro "sim_stolen " h:ident x:ident &" parent " c:ident hct:ident &" parents " hp:ident &" log " hl:ident
    &" names " hg:ident &" converts " hc:ident &" port " r:ident : tactic => `(tactic| (
  seen_equal
  have hview := $h
  obtain ⟨h_size, -⟩ := $h
  obtain ⟨c_log, h_log⟩ := $hl
  sim_unfold
  if_seen (sim_begin_as_w Equiv.Begin.pristine) else (sim_begin_as Equiv.Begin.pristine)
  seen_lines
  have hpar := Equiv.St.parents hS $hp
  have hbare := hS.world.size
  replace hS := Equiv.St.making hS rfl none
  replace hbare := hS.bare hbare
  sim_port [$r:ident]
  obtain ⟨q1, h_add, h_load⟩ := hS.member h_log
  seen_by_rule (refine Equiv.Sim.step h_add ?_)
  sim_norm
  seen_by_rule (refine Equiv.Sim.step h_load ?_)
  seen_lines
  if_seen (
    refine' Equiv.Sim.call_eq_w ($hg ..) ?mono ?same ?rest
    case same => sim_same
    case mono => sim_fuel_mono
    any_goals first
      | assumption
      | world
      | exact Equiv.St.bstr hS (by assumption)
      | exact Equiv.St.cstr hS (by assumption)
      | exact Equiv.St.statics hS (by assumption))
  else (sim_call $hg)
  rintro cp' M1 ⟨charset, h1⟩ - ⟨hU, h_name⟩
  seen_after
  replace hbare := (Equiv.KinStep.unchanged (par := none) hU).plain (fun i _ ⟨blk, hb, hl⟩ =>
    ⟨blk, (Equiv.Loop.unchanged_get hU hb), hl⟩) hbare
  replace hS := hS.call hU
  replace hpar := hpar.unchanged hU
  clear h_add h_load
  sim_port []
  if_seen (refine Equiv.Sim.rest_in ?_) else (skip)
  obtain ⟨q2, h_add, h_load⟩ := hS.member h_log
  sim_norm
  refine Equiv.Sim.step h_add ?_
  sim_norm
  refine Equiv.Sim.step h_load ?_
  sim_lines
  have hsz := hS.world.size
  have hlog := fun k => Equiv.KeepsKin.avLog2 (par := none) (k := k) ‹Equiv.Contract.avLog2 _ _›
  refine' Equiv.Sim.call_kin none _ ($hc ..) ?hc ?he ?hkin (fun b hb => by cases hb) hsz ?hk
  case he => sim_same
  case hc => sim_fuel_mono
  case hkin => exact fun f => by kin_run
  any_goals first
    | assumption
    | exact Equiv.St.bstr hS (by assumption)
    | exact Equiv.St.cstr hS (by assumption)
    | exact Equiv.St.statics hS (by assumption)
  rintro r M2 y - ⟨⟨hG, hO⟩, hK⟩
  replace hS := (Equiv.St.grown hS rfl hG).loosely rfl (hbare.grown hG hK) (Equiv.parentOf $c)
  cases y with
  | none =>
    -- The argument as it came: C moves nothing.
    subst hO
    have hsize := h_size
    obtain ⟨p, -, -, hp, -⟩ := Equiv.views_ne (hS.bstr hview) (hS.bstr hview)
    sim_lines
    obtain ⟨p', q', b, hp', hq', hne, hsame⟩ := Equiv.views_ne (hS.bstr hview) (hS.bstr hview)
    cases Except.ok.inj (hp.symm.trans hp')
    cases Except.ok.inj (hp.symm.trans hq')
    obtain rfl := hsame rfl
    refine Equiv.Sim.step hne ?_
    sim_lines
    exact Equiv.St.left_loosely hS rfl rfl rfl (fun M' hG _ => ⟨hG, rfl⟩)
  | some v =>
    replace hS := hS.handed rfl hO.1 hO.2 hsz
    have hsize := hO.1.1
    obtain ⟨p, q, -, hp, hq, -⟩ := Equiv.views_ne hO.1 (hS.bstr hview)
    sim_lines
    obtain ⟨p', q', b, hp', hq', hne, -⟩ := Equiv.views_ne hS.world.view (hS.bstr hview)
    cases Except.ok.inj (hp.symm.trans hp')
    cases Except.ok.inj (hq.symm.trans hq')
    refine Equiv.Sim.step hne ?_
    cases b
    · -- C takes the allocation for the argument, and moves nothing.
      sim_lines
      exact hS.left_handed rfl rfl rfl (fun M' hG h => ⟨hG, h⟩)
    · sim_lines
      refine Equiv.Sim.step_ex (hS.handed_steal rfl $hct rfl hp) (fun M hS => ?_)
      sim_lines
      exact hS.left_handed rfl rfl rfl (fun M' hG h => ⟨hG, h⟩)))

end Equiv
