import Equiv.Tactic
import Equiv.Lemmas
import Equiv.Struct
import Equiv.StructFrame
import Equiv.Structs
import Equiv.InRange
import Equiv.SimSeed
import Equiv.Assert
import Equiv.Strings
import Equiv.Proved.mp_round_next_power_of_2
import CommonEquiv.Strings
import CommonEquiv.PlaylistTransfer

/-!
# The random order of a playlist

`playlist_shuffle` takes its random numbers from `misc/random.c`.

* `RandAt`: the state of the generator in memory.
* `seed_zero`: the state for the seed 0, from the system's random bytes.
* `in_range`: a number of a range, from as many draws as it needs, and that
  it is in the range.
* `Table.swapped`: two entries of a list that change places.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace Equiv.Playlist
open Achates Equiv Equiv.Tags
open rmpv_common.playlist (Playlists)
open Aeneas.Std (Usize)

/-- The state `v` of the generator in the 32 bytes at `p`. -/
def RandAt (m : Mem) (p : Ptr) (v : rmpv_common.rmpv_misc.random.MpRandState) : Prop :=
  Equiv.FieldIs m p 0 Achates.U64 ⟨(Equiv.elt v.v 0).bv⟩ ∧ Equiv.FieldIs m p 8 Achates.U64 ⟨(Equiv.elt v.v 1).bv⟩ ∧
    Equiv.FieldIs m p 16 Achates.U64 ⟨(Equiv.elt v.v 2).bv⟩ ∧ Equiv.FieldIs m p 24 Achates.U64 ⟨(Equiv.elt v.v 3).bv⟩

def RandApart (m : Mem) (p : Ptr) (v : rmpv_common.rmpv_misc.random.MpRandState) (q : Ptr) (k : Nat) : Prop := Equiv.ApartAt p 32 q k

/-- The state `v` in the 32 bytes of a struct given back by value. -/
def RandVal (a : Agg) (v : rmpv_common.rmpv_misc.random.MpRandState) : Prop :=
  Equiv.ValueIs a 0 Achates.U64 ⟨(Equiv.elt v.v 0).bv⟩ ∧ Equiv.ValueIs a 8 Achates.U64 ⟨(Equiv.elt v.v 1).bv⟩ ∧
    Equiv.ValueIs a 16 Achates.U64 ⟨(Equiv.elt v.v 2).bv⟩ ∧ Equiv.ValueIs a 24 Achates.U64 ⟨(Equiv.elt v.v 3).bv⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem rand_next (m : Mem) (s : Ptr) (v_s : rmpv_common.rmpv_misc.random.MpRandState) (h_s : RandAt m s v_s) :
    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 32)] ∧ y.1 = (Equiv.u64 r) ∧ RandAt m' s y.2)
      (fun fuel => Common.Misc.Random_c.mp_rand_next fuel s) m (rmpv_common.rmpv_misc.random.mp_rand_next v_s) := by
  equiv_struct [Common.Misc.Random_c.mp_rand_next, Common.Misc.Random_c.rotl_u64, rmpv_common.rmpv_misc.random.mp_rand_next, rmpv_common.rmpv_misc.random.rotl_u64, Equiv.Playlist.RandAt, Equiv.Playlist.RandApart]

theorem round_up (m : Mem) (v : Achates.U32) : Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.u32 r))
    (fun fuel => Common.Common.Common_c.mp_round_next_power_of_2 fuel v) m (rmpv_common.rmpv_misc.common.mp_round_next_power_of_2 (Equiv.u32 v)) := by
  rw [show @Common.Common.Common_c.mp_round_next_power_of_2 = @Misc.Common.Common_c.mp_round_next_power_of_2 by with_unfolding_all rfl,
    show @rmpv_common.rmpv_misc.common.mp_round_next_power_of_2 = @rmpv_misc.common.mp_round_next_power_of_2 by with_unfolding_all rfl]
  exact Equiv.Gen.mp_round_next_power_of_2 m v

set_option maxRecDepth 8192 in
theorem in_range (m : Mem) (h_statics : Equiv.StaticsReady Common.Statics.init m) (s : Ptr) (v_s : rmpv_common.rmpv_misc.random.MpRandState)
    (h_s : RandAt m s v_s) (min max : Achates.U32) (h_ends : (rmpv_common.rmpv_misc.random.mp_rand_in_range32 v_s (Equiv.u32 min) (Equiv.u32 max)) ≠ .div) :
    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 32)] ∧ y.1 = (Equiv.u32 r) ∧ RandAt m' s y.2)
      (fun fuel => Common.Misc.Random_c.mp_rand_in_range32 fuel s min max) m (rmpv_common.rmpv_misc.random.mp_rand_in_range32 v_s (Equiv.u32 min) (Equiv.u32 max)) := by
  refine Equiv.Reject.equal_in_range (p := s) (k := 32)
      (stop := Achates.Libc.«__assert_fail» Common.Statics.str_401 Common.Statics.str_402 (Achates.SInt.toU 32 (94 : Achates.I32)) Common.Statics.str_403)
      (cround := Common.Common.Common_c.mp_round_next_power_of_2) (rround := rmpv_common.rmpv_misc.common.mp_round_next_power_of_2)
      (cnext := fun fuel => Common.Misc.Random_c.mp_rand_next fuel s) (rnext := rmpv_common.rmpv_misc.random.mp_rand_next)
      (rloop := rmpv_common.rmpv_misc.random.mp_rand_in_range32_loop) (Rel := fun M w => RandAt M s w)
      (v := v_s) (min := min) (max := max)
      ?stop ?round ?next ?rel ?old ?loop ?div h_s h_ends
  case stop => intro R f; assert_step
  case round =>
    intro M x fuel
    exact Equiv.equal_any_fuel (fun _ _ => rfl) (round_up M x) fuel
  case next =>
    intro M w fuel h
    exact Equiv.equal_any_fuel (fun _ _ => rfl) (rand_next M s w h) fuel
  case rel => rel_same [Equiv.Playlist.RandAt]
  case old => rel_old [Equiv.Playlist.RandAt] h_s
  case loop => in_range_eq rmpv_common.rmpv_misc.random.mp_rand_in_range32_loop.eq_def
  case div => in_range_div rmpv_common.rmpv_misc.random.mp_rand_in_range32_loop.fixpoint_induct

theorem seed_zero (H : Type) (inst : rmpv_common.rmpv_misc.host.Host H) (h : H) (m : Mem) {v : Aeneas.Std.Array Aeneas.Std.U64 4#usize} {h' : H}
    (hv : inst.av_random_bytes h = .ok (some v, h')) [Misc.Ext.av_random_bytes]
    (hb : Equiv.Host.randomBytes Misc.Ext.av_random_bytes.call inst.av_random_bytes) [Misc.Ext.mp_raw_time_ns] :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ r.bytes.size = 32 ∧ RandVal r y.1)
      (fun fuel => Misc.Misc.Random_c.mp_rand_seed fuel (SInt.toU 64 (0 : I32))) m (rmpv_common.rmpv_misc.random.mp_rand_seed inst h 0#u64) := by
  refine Equiv.Sim.equal ?_
  sim_unfold
  sim_begin
  sim_lines
  sim_norm
  unfold rmpv_common.rmpv_misc.random.mp_rand_seed
  refine Equiv.Sim.port (ite_eq_left rfl) ?_
  rw [hv, Aeneas.Std.bind_ok]
  refine Equiv.Sim.call_ok (hb _ _ _ (hS.writable8 rfl rfl)) (Equiv.FuelMono.of_const fun _ _ => rfl) hv ?_
  rintro r M ⟨hU, rfl, h0, h1, h2, h3⟩
  replace hS := hS.words_in (n := 4) (l := Equiv.wordsOf v 4) rfl hU
    (Nat.le_of_eq (Equiv.wordsOf_length (by decide))) (Equiv.seed_words h0 h1 h2 h3)
  sim_norm
  obtain ⟨r, hrun, hval⟩ := hS.load_words (n := 4) (j := 1) rfl rfl
  have hr : r.bytes.size = 32 := by
    rw [run_loadAgg_if] at hrun
    split at hrun
    · rename_i ha
      cases hrun
      exact size_bytesAt_of ha
    · cases hrun
  refine Sim.tail (Sim.step hrun (Sim.leaf (hS.left rfl rfl fun M' hU => ⟨hU, hr, ?_, ?_, ?_, ?_⟩)))
  · exact hval 0 _ (wordsOf_get (by decide) (by decide))
  · exact hval 1 _ (wordsOf_get (by decide) (by decide))
  · exact hval 2 _ (wordsOf_get (by decide) (by decide))
  · exact hval 3 _ (wordsOf_get (by decide) (by decide))

/-! ## What the port's number is -/

open rmpv_common.rmpv_misc in
theorem loop_div : ∀ (range mask : Aeneas.Std.U32) (s : random.MpRandState) (ret : Aeneas.Std.U32),
    (∀ n, ¬ Equiv.Reject.EndsIn (fun x => x ≥ range) (Equiv.Reject.drawMasked random.mp_rand_next mask) n s ret) →
      random.mp_rand_in_range32_loop s range mask ret = .div := by
  in_range_div rmpv_common.rmpv_misc.random.mp_rand_in_range32_loop.fixpoint_induct

open rmpv_common.rmpv_misc in
theorem loop_lt {range mask : Aeneas.Std.U32} {s : random.MpRandState} {ret : Aeneas.Std.U32} {n : Nat}
    (h : Equiv.Reject.EndsIn (fun x => x ≥ range) (Equiv.Reject.drawMasked random.mp_rand_next mask) n s ret) :
    ∀ {y}, random.mp_rand_in_range32_loop s range mask ret = .ok y → y.2 < range := by
  induction h with
  | stop h =>
    intro y hy
    rw [random.mp_rand_in_range32_loop, ite_eq_right h] at hy
    cases Aeneas.Std.Result.ok_injective hy
    exact Nat.lt_of_not_le h
  | @fail n s x hd hn =>
    intro y hy
    rw [random.mp_rand_in_range32_loop] at hy
    split at hy
    · obtain ⟨q, hq, -⟩ := Equiv.bind_eq_ok hy
      refine absurd ?_ (hd (Aeneas.Std.UScalar.cast .U32 q.1 &&& mask, q.2))
      unfold Equiv.Reject.drawMasked
      rw [hq, Aeneas.Std.bind_tc_ok]
    · rename_i h
      cases Aeneas.Std.Result.ok_injective hy
      exact Nat.lt_of_not_le h
  | @next n s s' x x' hd h ih =>
    intro y hy
    rw [random.mp_rand_in_range32_loop] at hy
    split at hy
    · obtain ⟨q, hq, hy⟩ := Equiv.bind_eq_ok hy
      unfold Equiv.Reject.drawMasked at hd
      rw [hq, Aeneas.Std.bind_tc_ok] at hd
      cases Aeneas.Std.Result.ok_injective hd
      simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok] at hy
      exact ih hy
    · rename_i h
      cases Aeneas.Std.Result.ok_injective hy
      exact Nat.lt_of_not_le h

open rmpv_common.rmpv_misc in
theorem loop_port {range mask : Aeneas.Std.U32} {s : random.MpRandState} {ret : Aeneas.Std.U32} {y}
    (h : random.mp_rand_in_range32_loop s range mask ret = .ok y) : y.2 < range := by
  by_cases he : ∃ n, Equiv.Reject.EndsIn (fun x => x ≥ range) (Equiv.Reject.drawMasked random.mp_rand_next mask) n s ret
  · obtain ⟨n, he⟩ := he
    exact loop_lt he h
  · rw [loop_div _ _ _ _ fun n hn => he ⟨n, hn⟩] at h
    simp at h

open rmpv_common.rmpv_misc in
/-- The port's number is in the range it is asked for. -/
theorem in_range_port {s s' : random.MpRandState} {min max x : Aeneas.Std.U32} (h : random.mp_rand_in_range32 s min max = .ok (x, s')) :
    min.val ≤ x.val ∧ x.val < max.val := by
  unfold random.mp_rand_in_range32 at h
  obtain ⟨_, h1, h⟩ := Equiv.bind_eq_ok h
  have hlt : min < max := by
    by_contra hn
    rw [Aeneas.Std.massert, ite_eq_right hn] at h1
    simp at h1
  obtain ⟨range, h2, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨_, -, h⟩ := Equiv.bind_eq_ok h
  obtain ⟨q, h3, h⟩ := Equiv.bind_eq_ok h
  have hq : q.2.val < range.val := loop_port h3
  have hle : min.val < max.val := hlt
  obtain ⟨z, hz, hr⟩ := Equiv.spec_exists (Aeneas.Std.UScalar.sub_spec (x := max) (y := min) (Nat.le_of_lt hle))
  rw [hz] at h2
  cases Aeneas.Std.Result.ok_injective h2
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_ok] at h
  cases Aeneas.Std.Result.ok_injective h
  have hmax : max.val < 2 ^ 32 := max.hBounds
  have hw : (Aeneas.Std.core.num.U32.wrapping_add min q.2).val = min.val + q.2.val := by
    rw [Aeneas.Std.core.num.U32.wrapping_add_val_eq]
    exact Nat.mod_eq_of_lt (by have : Aeneas.Std.UScalar.size .U32 = 2 ^ 32 := by simp [Aeneas.Std.UScalar.size_def]
                               omega)
  rw [hw]
  omega

/-! ## Two entries that change places -/

/-- The blocks that the function writes: the array and the entries. -/
def Shuffled (w : Playlists) (j : Nat) (r : Role) : Prop := r = .arr j ∨ Entries w j r

/-- List `j` of `w` has the entries of `l` in some order. -/
def Mixed (l : Lst) (w : Playlists) (j : Nat) : Prop :=
  ∃ l', w.lists.val[j]? = some (some l') ∧ l'.entries.val.length = l.entries.val.length ∧ ∀ p ∈ l'.entries.val, p ∈ l.entries.val

theorem hcast_eq {n : I32} {i : Usize} (h : n.toInt = i.val) : Aeneas.Std.UScalar.hcast .I32 i = i32 n := by
  have h1 : n.bv = BitVec.ofInt 32 n.bv.toInt := (BitVec.ofInt_toInt).symm
  have h2 : n.bv.toInt = i.val := h
  unfold Aeneas.Std.UScalar.hcast i32
  congr 1
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.ofInt_natCast]
  congr 1

theorem toU32_val {n : I32} (h : 0 ≤ n.toInt) : (u32 (SInt.toU 32 n)).val = n.toInt.toNat := by
  have h2 : n.toInt < 2 ^ 31 := BitVec.toInt_lt (x := n.bv)
  show (BitVec.ofInt 32 n.toInt).toNat = _
  rw [BitVec.toNat_ofInt]
  omega

theorem usize_of_int {n : I32} (h : 0 ≤ n.toInt) : (Aeneas.Std.IScalar.hcast .Usize (i32 n)).val = n.toInt.toNat :=
  (Equiv.hcast_usize_val (i32 n) (by decide)).1 h

theorem usize_of_u32 (x : Aeneas.Std.U32) : (Aeneas.Std.UScalar.cast .Usize x).val = x.val := by
  have h : x.val < 2 ^ 32 := x.hBounds
  have h2 := System.Platform.numBits_eq
  rw [Aeneas.Std.UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) ?_))
  show 32 ≤ System.Platform.numBits
  omega

theorem toInt_of_u32 (r : U32) : UInt.toInt (UInt.toU 64 r) = ((u32 r).val : Int) := by
  have h : r.bv.toNat < 2 ^ 32 := r.bv.isLt
  show (((BitVec.setWidth 64 r.bv).toNat : Nat) : Int) = (r.bv.toNat : Int)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

section
variable {N : Names} {P : Nat → Option Nat} {M : Mem} {w : Playlists}

theorem swap_ok {v : Aeneas.Std.alloc.vec.Vec EntryPtr} {i k : Aeneas.Std.Usize} (hi : i.val < v.val.length) (hk : k.val < v.val.length) :
    ∃ s u, Aeneas.Std.core.slice.Slice.swap (Aeneas.Std.alloc.vec.Vec.deref_mut v).1 i k = .ok s ∧
      (Aeneas.Std.alloc.vec.Vec.deref_mut v).2 s = u ∧ u.val = (v.val.set i.val v.val[k.val]).set k.val v.val[i.val] := by
  generalize hd : (Aeneas.Std.alloc.vec.Vec.deref_mut v).1 = d
  have h1 : d.val = v.val := by rw [← hd]; rfl
  obtain ⟨a, e1, e2⟩ := Equiv.spec_exists (Aeneas.Std.Slice.index_usize_spec d i (by show i.val < d.val.length; rw [h1]; exact hi))
  obtain ⟨b, e3, e4⟩ := Equiv.spec_exists (Aeneas.Std.Slice.index_usize_spec d k (by show k.val < d.val.length; rw [h1]; exact hk))
  obtain ⟨d1, e5, e6⟩ := Equiv.spec_exists (Aeneas.Std.Slice.update_spec d i b (by show i.val < d.val.length; rw [h1]; exact hi))
  obtain ⟨d2, e7, e8⟩ := Equiv.spec_exists (Aeneas.Std.Slice.update_spec d1 k a (by
    show k.val < d1.val.length
    rw [e6, Aeneas.Std.Slice.set_val_eq, List.length_set, h1]
    exact hk))
  refine ⟨d2, _, ?_, rfl, ?_⟩
  · unfold Aeneas.Std.core.slice.Slice.swap
    rw [e1, Aeneas.Std.bind_tc_ok, e3, Aeneas.Std.bind_tc_ok, e5, Aeneas.Std.bind_tc_ok, e7]
  · show d2.val = _
    rw [e8, Aeneas.Std.Slice.set_val_eq, e6, Aeneas.Std.Slice.set_val_eq, h1]
    have g1 : a = v.val[i.val] := by rw [e2]; simp [h1]
    have g2 : b = v.val[k.val] := by rw [e4]; simp [h1]
    rw [g1, g2]

/-- The loads and the stores of `MPSWAP`, in order. -/
theorem Table.swapped (T : Table N P noHole M w) {j : Usize} {l : Lst} (hj : w.lists.val[j.val]? = some (some l)) {i k : Nat}
    (hi : i < l.entries.val.length) (hk : k < l.entries.val.length) {u : Aeneas.Std.alloc.vec.Vec EntryPtr}
    (hu : u.val = (l.entries.val.set i l.entries.val[k]).set k l.entries.val[i]) :
    ∃ a M1 M2, FieldIs M (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0) ∧ FieldIs M1 (.obj (N.lst j.val) 0) (0 : Nat) Ptr (.obj a 0) ∧
      (∀ x : Int, x = i → (Ptr.add (.obj a 0) 8 x).run M = .ok (.obj a ((8 * i : Nat) : Int), M)) ∧
      (∀ x : Int, x = k → (Ptr.add (.obj a 0) 8 x).run M = .ok (.obj a ((8 * k : Nat) : Int), M)) ∧
      (∀ x : Int, x = i → (Ptr.add (.obj a 0) 8 x).run M1 = .ok (.obj a ((8 * i : Nat) : Int), M1)) ∧
      (Mem.load Ptr (.obj a ((8 * i : Nat) : Int))).run M = .ok (.obj (N.ent l.entries.val[i].id.val) 0, M) ∧
      (Mem.load Ptr (.obj a ((8 * k : Nat) : Int))).run M = .ok (.obj (N.ent l.entries.val[k].id.val) 0, M) ∧
      (Mem.store (.obj a ((8 * k : Nat) : Int)) (Ptr.obj (N.ent l.entries.val[i].id.val) 0)).run M = .ok ((), M1) ∧
      (Mem.store (.obj a ((8 * i : Nat) : Int)) (Ptr.obj (N.ent l.entries.val[k].id.val) 0)).run M1 = .ok ((), M2) ∧
      Mid [] (fun r => r = .arr j.val) N M N M2 ∧ Table N P noHole M2 (setL w j (some { l with entries := u })) := by
  have hL := T.list hj
  obtain ⟨a, f1, -, f2, f3⟩ := hL.cell hi
  obtain ⟨a', f1', -, f2', f3'⟩ := hL.cell hk
  obtain rfl : a' = a := by
    have h := (FieldIs.rd f1').2.symm.trans (FieldIs.rd f1).2
    injection h with h
    injection h with h
    injection h
  have hlen : u.val.length = l.entries.val.length := by rw [hu]; simp
  have hjl : j.val < w.lists.val.length := (List.getElem?_eq_some_iff.mp hj).1
  -- the port's list, with the two places open
  have T1 : Table N P (Holes noHole j.val fun q => q = i ∨ q = k) M (setL w j (some { l with entries := u })) := by
    refine (T.holes fun _ _ h => h.elim).set_hole hj hlen (fun q hq => ?_) fun p hp => ?_
    · rw [holes_self] at hq
      rw [hu, List.getElem?_set_ne fun e => hq (.inr e.symm), List.getElem?_set_ne fun e => hq (.inl e.symm)]
    · rw [hu] at hp
      have h1 : p ∈ l.entries.val := by
        rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · rcases List.mem_or_eq_of_mem_set h with h | rfl
          · exact h
          · exact List.getElem_mem _
        · exact List.getElem_mem _
      exact T.held hj h1
  have hj1 := setL_get hjl (some { l with entries := u })
  have uk : u.val[k]'(by omega) = l.entries.val[i] := by simp [hu]
  obtain ⟨g1, M1, g2, g3, g4, g5⟩ := T1.fill hj1 (by exact f1) (i := k) (by show k < u.val.length; omega)
  obtain ⟨g6, M2, g7, g8, g9, -⟩ := g4.fill hj1 (by exact g5) (i := i) (by show i < u.val.length; omega)
  have ui : u.val[i]'(by omega) = l.entries.val[k] := by
    by_cases e : i = k
    · subst e; simp [hu]
    · simp [hu, List.getElem_set, Ne.symm e]
  refine ⟨a', M1, M2, f1', g5, f2, f2', fun x hx => hx ▸ g6, f3 id, f3' id, ?_, ?_, g3.trans g8 (fun _ _ => T.heap.lt) fun _ _ _ _ h => h, ?_⟩
  · rw [← uk]; exact g2
  · rw [← ui]; exact g7
  · refine g9.holes fun q q' h => ?_
    unfold Holes at h
    by_cases e : q = j.val
    · simp only [e, ite_true] at h
      obtain ⟨⟨h1 | h1, h2⟩, h3⟩ := h
      · exact h3 h1
      · exact h2 h1
    · simpa only [e, ite_false] using h
/-! ## The local that holds the state -/

variable {E : List Nat} {X : Role → Prop} {N' : Names} {H : Nat → Nat → Prop} {m M' : Mem}

/-- A call that leaves nothing but dead blocks. -/
theorem Run.quiet (R : Run E X N m P H N' M w) (h : Unchanged M M') : Run E X N m P H N' M' w := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ i, i < M.blocks.size → M'.blocks[i]? = M.blocks[i]? := fun i hi => by rw [h2 i hi, Array.getElem?_eq_getElem hi]
  refine R.other h1 (fun i hi _ => hs i hi) (fun i blk g1 g2 g3 => ?_) fun i h => .inl h
  by_cases hi : i < M.blocks.size
  · have he := g3.resolve_right (by omega)
    exact ⟨he, (R.loc i he).2.2 blk ((hs i hi).symm.trans g1) g2⟩
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp g1
    rw [h3 i hlt (by omega)] at g2
    cases g2

/-- A call that writes one local. -/
theorem Run.drawn (R : Run E X N m P H N' M w) {b n : Nat} (hb : b ∈ E) (h : UnchangedIn M M' [(.obj b 0, n)]) :
    Run E X N m P H N' M' w := by
  obtain ⟨h1, h2, h3⟩ := h
  refine R.other h1 (fun i hi hn => ?_) (fun i blk g1 g2 g3 => ?_) fun i h => .inl h
  · obtain ⟨blk, g1, g2, g3, g4⟩ := h2 i hi
    rw [g1, Array.getElem?_eq_getElem hi, ← g2]
    have : blk.data = M.blocks[i].data := Array.ext_getElem? fun j => g4 j fun r hr => by
      rw [List.mem_singleton] at hr
      subst hr
      exact .inl fun e => hn (e ▸ hb)
    rw [← this]
  · by_cases hi : i < M.blocks.size
    · have he := g3.resolve_right (by omega)
      obtain ⟨blk', k1, k2, -⟩ := h2 i hi
      rw [k1] at g1
      cases g1
      have k4 := congrArg Block.live k2
      have k5 := congrArg Block.parent k2
      exact ⟨he, k5.trans ((R.loc i he).2.2 _ (Array.getElem?_eq_getElem hi) (k4.symm.trans g2))⟩
    · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp g1
      rw [h3 i hlt (by omega)] at g2
      cases g2

theorem Loc.quiet {b n : Nat} (h : Loc M b n) (hU : Unchanged M M') : Loc M' b n :=
  h.same (by rw [hU.2.1 b h.lt, Array.getElem?_eq_getElem h.lt])

theorem RandAt.same {b : Nat} {v} (h : RandAt M (.obj b 0) v) (hb : M'.blocks[b]? = M.blocks[b]?) : RandAt M' (.obj b 0) v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs : SameB M M' b := .of_eq hb
  exact ⟨hs.field h1, hs.field h2, hs.field h3, hs.field h4⟩

/-- The state given back by value, stored in the local. -/
theorem Run.stored (R : Run E X N m P H N' M w) {b : Nat} (hb : b ∈ E) (h : Loc M b 32) {ag : Agg} (hs : ag.bytes.size = 32) {v}
    (hv : RandVal ag v) : ∃ M', (Mem.storeAgg (.obj b 0) ag 8).run M = .ok ((), M') ∧ Run E X N m P H N' M' w ∧ RandAt M' (.obj b 0) v := by
  obtain ⟨M', h1, h2, -, -, -, h3, -⟩ := R.put hb h (o := 0) hs (by decide) rfl
  obtain ⟨v1, v2, v3, v4⟩ := hv
  refine ⟨M', h1, h2, ?_, ?_, ?_, ?_⟩
  · exact h3 U64 0 _ v1 (by decide) (.inr (by decide))
  · exact h3 U64 8 _ v2 (by decide) (.inr (by decide))
  · exact h3 U64 16 _ v3 (by decide) (.inr (by decide))
  · exact h3 U64 24 _ v4 (by decide) (.inr (by decide))
end

end Equiv.Playlist
