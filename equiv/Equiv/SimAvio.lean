import Equiv.Avio
import Equiv.Chain
import Equiv.SimGrown

/-!
# A stream's bytes written to its `AVIOContext`

The template for a function that hands a buffer to `avio_write`, flushes
the context, and reads whether it failed out of the context itself. The
context is a block apart from the stream (`Apart_stream`), so the stream's
relation holds past the two calls, which may change the context
(`rel_past`).
-/

namespace Equiv
open Achates

/-- Two calls in turn that may write the regions `rs`. -/
theorem unchangedIn_trans {m m1 m2 : Mem} {rs : List (Ptr × Nat)} (h1 : UnchangedIn m m1 rs)
    (h2 : UnchangedIn m1 m2 rs) : UnchangedIn m m2 rs := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2
  refine ⟨a1.trans b1, fun i hi => ?_, fun i hi hle => ?_⟩
  · obtain ⟨x, hx, hxe, hxs, hxd⟩ := a2 i hi
    have hi1 : i < m1.blocks.size := by omega
    have hx' : m1.blocks[i] = x := by
      rw [Array.getElem?_eq_getElem hi1] at hx
      exact Option.some.inj hx
    obtain ⟨y, hy, hye, hys, hyd⟩ := b2 i hi1
    rw [hx'] at hye hys hyd
    refine ⟨y, hy, ?_, hys.trans hxs, fun j hj => (hyd j hj).trans (hxd j hj)⟩
    rw [← hxe, ← hye]
  · by_cases hi1 : i < m1.blocks.size
    · obtain ⟨y, hy, hye, -⟩ := b2 i hi1
      rw [Array.getElem?_eq_getElem hi] at hy
      rw [Option.some.inj hy]
      exact (congrArg Block.live hye).trans (a3 i hi1 hle)
    · exact b3 i hi (by omega)

/-- A buffer written to the context `c` that a stream's `priv` points to,
the context flushed, and its `error` read: the port asks its world for
the error where C reads the member. The names are those of the struct's
relation and apartness, of the memory, of the struct in C and of the port's, of the hypotheses about the stream (its relation,
its backend, the context, the member `priv`, the context apart from it), the buffer
(its bytes, its length at least 0 and at most the bytes), and the two
contracts, and of the two functions. -/
macro "sim_avio_write" rel:ident apart:ident m:ident s:ident v:ident hs:ident hb:ident c:ident hc:ident ha:ident
    hbuf:ident h0:ident hn:ident hw:ident hf:ident cd:ident "port" r:ident : tactic => `(tactic| (
  obtain ⟨c', k, h_priv, h_at, -, h_named⟩ := $hb
  obtain ⟨q, h_add, h_load⟩ := $hc
  obtain ⟨q', h_add', h_load'⟩ := h_at
  cases Except.ok.inj (h_add.symm.trans h_add')
  cases Except.ok.inj (h_load.symm.trans h_load')
  clear h_add' h_load'
  unfold $cd $r
  rw [h_priv]
  refine Equiv.Sim.equal ?_
  refine Equiv.Sim.step h_add (Equiv.Sim.step h_load ?_)
  refine Equiv.Sim.call ($hw _ _ _ k _ _ _ h_named $hbuf $h0 $hn)
    (Equiv.FuelMono.of_const fun _ _ => rfl) fun _ m1 h1 _ hu1 => ?_
  refine Equiv.Sim.call ($hf m1 h1 _ k h_named)
    (Equiv.FuelMono.of_const fun _ _ => rfl) fun _ m2 h2 _ h_flushed => ?_
  obtain ⟨hu2, e, h3, h_error, q2, h_add2, h_load2⟩ := h_flushed
  refine Equiv.Sim.step h_add2 (Equiv.Sim.step h_load2 ?_)
  rw [h_error, Aeneas.Std.bind_ok, ← h_priv]
  have hu := Equiv.unchangedIn_trans hu1 hu2
  have h_rel := $hs
  replace h_rel : $rel m2 $s $v := by
    have h_apart : ∀ r ∈ [($c, Equiv.Host.avioSizeof)], $apart $m $s $v r.1 r.2 := by
      intro r hr
      rw [List.mem_singleton.mp hr]
      exact $ha
    rel_past $rel $apart hu h_apart h_rel
  exact Equiv.Sim.ite_same (Equiv.i32_ne_zero_test e)
    (fun _ _ => Equiv.Sim.leaf ⟨_, rfl, hu, rfl, h_rel⟩)
    fun _ _ => Equiv.Sim.leaf ⟨_, rfl, hu, rfl, h_rel⟩))

end Equiv
