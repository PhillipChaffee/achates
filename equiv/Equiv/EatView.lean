import Equiv.Tactic
import Equiv.Lemmas
import Equiv.LoopTactic
import Equiv.OffsetsCalls
import Equiv.Contracts
import Equiv.SimScratch
import Equiv.SimTags
import Equiv.SimLog
import Equiv.NullRest
import Equiv.SlotView
import Equiv.SimSplit
import Misc
import MiscRec

/-!
# Where a string points after `bstr_eatstart`

The theorem of `bstr_eatstart (s, prefix)` (`misc/bstr.c`) says that `*s`
holds the port's slice after the call. It does not say into which block `*s`
points, and a caller whose `*s` is a local has to know that it is no other
local. `eatstart_view` says it: the block is the one `*s` pointed into before.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
namespace Equiv.EatView
open Achates

theorem startswith (m : Mem) (str : Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s_str)
    (v_prefix : Agg) (s_v_prefix : Aeneas.Std.Slice Aeneas.Std.U8) (h_v_prefix : IsBstr m v_prefix s_v_prefix) :
    Equal (fun r m' y => Unchanged m m' ∧ y = r) (fun fuel => Misc.Misc.Bstr_h.bstr_startswith fuel str v_prefix) m
      (rmpv_misc.bstr.bstr_startswith s_str s_v_prefix) := by
  equiv_tier2 [Misc.Misc.Bstr_h.bstr_startswith, rmpv_misc.bstr.bstr_startswith, rmpv_misc.clib.memcmp]

/-- The port's test has a result. -/
theorem startswith_ok (s t : Aeneas.Std.Slice Aeneas.Std.U8) :
    ∃ y, rmpv_misc.bstr.bstr_startswith s t = .ok y := by
  unfold rmpv_misc.bstr.bstr_startswith
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rename_i h
    have h' : t.length ≤ s.length := by
      have h1 : ¬ (Aeneas.Std.Slice.len s).val < (Aeneas.Std.Slice.len t).val := h
      rw [Loop.slice_len_val, Loop.slice_len_val] at h1
      exact Nat.not_lt.mp h1
    unfold rmpv_misc.clib.memcmp
    rw [memcmp_ok s t _ ((Loop.slice_len_val t).le.trans h') (Loop.slice_len_val t).le]
    exact ⟨_, Aeneas.Std.bind_ok _ _⟩


set_option maxHeartbeats 3000000 in
theorem cut (m : Mem) (str : Agg) (s_str : Aeneas.Std.Slice Aeneas.Std.U8) (h_str : IsBstr m str s_str) (n : I32) :
    Equal (fun r m' y => Unchanged m m' ∧ IsBstr m' r y ∧ SameBlock [str] r)
      (fun fuel => Misc.Misc.Bstr_h.bstr_cut fuel str n) m (rmpv_misc.bstr.bstr_cut s_str (i32 n)) := by
  equiv_tier2 [Misc.Misc.Bstr_h.bstr_cut, rmpv_misc.bstr.bstr_cut]

theorem mk {mb M : Mem} {b : Nat} {o : Int} {v r : Agg} (hb : b < mb.blocks.size) (hU : Unchanged mb M)
    (hby : bytesAt mb b o 16 = r.bytes) (hs : SameBlock [v] r) : SlotView M (.obj b o) [v] := by
  refine ⟨b, o, rfl, Nat.lt_of_lt_of_le hb hU.1, ?_⟩
  rw [bytesAt_local (unchanged_frame hU b hb), hby]
  exact hs

theorem eatstart_view (m : Mem) (b : Nat) (o : Int) (v : Agg) (s_v : Aeneas.Std.Slice Aeneas.Std.U8)
    (p : Agg) (s_p : Aeneas.Std.Slice Aeneas.Std.U8) (h_acc : AccessOk m b o 16 8 true)
    (h_by : bytesAt m b o 16 = v.bytes) (h_vz : v.bytes.size = 16) (h_v : IsBstr m v s_v)
    (h_p : IsBstr m p s_p) :
    Equal (fun _ m' _ => SlotView m' (.obj b o) [v]) (fun fuel => Misc.Misc.Bstr_c.bstr_eatstart fuel (.obj b o) p) m
      (Aeneas.Std.Result.ok ()) := by
  have h_pz := And.left h_p
  refine Sim.equal ?_
  sim_unfold
  sim_begin
  sim_head
  obtain ⟨M1, hrun, hS⟩ := hS.storeAgg (j := 0) rfl h_pz
  sim_by hrun
  simp only [List.set] at hS
  sim_by hS.load_view h_acc h_by
  sim_by hS.loadAgg (j := 0) rfl
  obtain ⟨y, hy⟩ := startswith_ok s_v s_p
  refine Sim.known (startswith _ _ _ (hS.bstr h_v) _ _ (hS.bstr h_p)) (by sim_fuel_mono) (fun e he => by
    rw [hy] at he
    simp at he) ?_
  rintro t M2 _ - ⟨hU, -⟩
  replace hS := hS.call hU
  sim_head
  refine Sim.ite (fun _ => ?_) (fun _ => ?_)
  · refine Sim.leaf (hS.left rfl rfl fun M' hU => mk (accessOk_lt h_acc) hU h_by ?_)
    obtain ⟨-, q, hq, -, qb, qo, -, rfl, -⟩ := id h_v
    exact ⟨v, List.mem_singleton_self _, qb, qo, qo, hq, hq⟩
  obtain ⟨_, _, _, hpl, -⟩ := id h_p
  sim_by hS.load_view h_acc h_by
  sim_step
  sim_by hS.load_len_agg (j := 0) rfl hpl
  obtain ⟨y, hy⟩ : ∃ y, rmpv_misc.bstr.bstr_cut s_v (i32 (UInt.toS 32 (UInt.ofNat 64 s_p.length))) = .ok y := by
    unfold rmpv_misc.bstr.bstr_cut
    exact cut_total _ _
  refine Sim.known (cut _ _ _ (hS.bstr h_v) _) (by sim_fuel_mono) (fun e he => by
    rw [hy] at he
    simp at he) ?_
  rintro r M3 _ - ⟨hU, hr, hs⟩
  replace hS := hS.call hU
  sim_head
  obtain ⟨M4, hrun, hS, h1, h2, -⟩ := hS.wrote_store rfl ⟨b, o, rfl, h_acc⟩ hr.1
  sim_by hrun
  exact Sim.leaf (hS.left_wrote rfl rfl fun M' _ hU => mk (accessOk_lt h1) hU h2 hs)

end Equiv.EatView
