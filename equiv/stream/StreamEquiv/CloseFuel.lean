import StreamEquiv.CallArgs

/-!
# More fuel changes no run of a stream's `close`

The three backends that keep other streams close them, so their `close`
functions and `free_stream` call one another. The generated module of
`free_stream` closes that cycle by the depth of the calls (`free_stream.cyc`):
`cyc_le` is about any closure that satisfies its two equations.
-/

set_option maxRecDepth 8192
set_option linter.concreteInstances false

namespace Equiv.StreamGen
open Achates Equiv rmpv_stream

section
variable [Stream.Ext.av_free] [Stream.Ext.«void(*)(void*)»] [Stream.Ext.close] [Stream.Ext.avio_close] [Stream.Ext.«void(*)(struct_stream*)»]

/-- What stands for the `close` functions of `stream_concat.c`, `stream_slice.c` and `stream_aes_ctr.c`. -/
abbrev Cyc := (Ptr → M Unit) × (Ptr → M Unit) × (Ptr → M Unit)

/-- The three, with each other given by `c` and `n` more fuel. -/
abbrev closesOver (n : Nat) (c : Cyc) : Cyc :=
  (fun a1 => @Stream.Stream.Stream_concat_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨c.2.2⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨c.1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨c.2.1⟩ _ n a1,
   fun a1 => @Stream.Stream.Stream_slice_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨c.2.2⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨c.1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨c.2.1⟩ _ n a1,
   fun a1 => @Stream.Stream.Stream_aes_ctr_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨c.2.2⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨c.1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨c.2.1⟩ _ n a1)

def CycLe (c c' : Cyc) : Prop := (∀ s, FuelLe (c.1 s) (c'.1 s)) ∧ (∀ s, FuelLe (c.2.1 s) (c'.2.1 s)) ∧ ∀ s, FuelLe (c.2.2 s) (c'.2.2 s)

section
variable (n : Nat) {g1 g2 g3 g1' g2' g3' : Ptr → M Unit} (h1 : ∀ s, FuelLe (g1 s) (g1' s)) (h2 : ∀ s, FuelLe (g2 s) (g2' s))
  (h3 : ∀ s, FuelLe (g3 s) (g3' s)) (s : Ptr)
include h1 h2 h3

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem concat_close_le : FuelLe (@Stream.Stream.Stream_concat_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨g3⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨g1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨g2⟩ _ n s)
    (@Stream.Stream.Stream_concat_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨g3'⟩ ⟨Stream.Stream.Stream_cb_c.s_close (n + 1)⟩ ⟨g1'⟩ ⟨Stream.Stream.Stream_file_c.s_close (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.close_f (n + 1)⟩ ⟨g2'⟩ _ (n + 1) s) := by
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem slice_close_le : FuelLe (@Stream.Stream.Stream_slice_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨g3⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨g1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨g2⟩ _ n s)
    (@Stream.Stream.Stream_slice_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨g3'⟩ ⟨Stream.Stream.Stream_cb_c.s_close (n + 1)⟩ ⟨g1'⟩ ⟨Stream.Stream.Stream_file_c.s_close (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.close_f (n + 1)⟩ ⟨g2'⟩ _ (n + 1) s) := by
  tree_fuel

set_option Elab.async false in
set_option maxHeartbeats 4000000 in
theorem aes_close_le : FuelLe (@Stream.Stream.Stream_aes_ctr_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor n⟩ ⟨g3⟩ ⟨Stream.Stream.Stream_cb_c.s_close n⟩ ⟨g1⟩ ⟨Stream.Stream.Stream_file_c.s_close n⟩ ⟨Stream.Stream.Stream_lavf_c.close_f n⟩ ⟨g2⟩ _ n s)
    (@Stream.Stream.Stream_aes_ctr_c.s_close ⟨Stream.Stream.Stream_aes_ctr_c.priv_destructor (n + 1)⟩ ⟨g3'⟩ ⟨Stream.Stream.Stream_cb_c.s_close (n + 1)⟩ ⟨g1'⟩ ⟨Stream.Stream.Stream_file_c.s_close (n + 1)⟩ ⟨Stream.Stream.Stream_lavf_c.close_f (n + 1)⟩ ⟨g2'⟩ _ (n + 1) s) := by
  tree_fuel

end

theorem closes_le (n : Nat) {c c' : Cyc} (h : CycLe c c') : CycLe (closesOver n c) (closesOver (n + 1) c') :=
  ⟨concat_close_le n h.1 h.2.1 h.2.2, slice_close_le n h.1 h.2.1 h.2.2, aes_close_le n h.1 h.2.1 h.2.2⟩

theorem cyc_le {cyc : Nat → Cyc} (h0 : cyc 0 = (fun _ => throw .outOfFuel, fun _ => throw .outOfFuel, fun _ => throw .outOfFuel))
    (hs : ∀ n, cyc (n + 1) = closesOver n (cyc n)) : ∀ n, CycLe (cyc n) (cyc (n + 1))
  | 0 => by
    rw [h0]
    exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩
  | n + 1 => by
    rw [hs n, hs (n + 1)]
    exact closes_le n (cyc_le h0 hs n)

/-- The C function each `close` is. -/
def closeFns (cyc : Nat → Cyc) : CloseFns
  | .Null => fun _ _ => pure ()
  | .ConcatClose => fun n s => (cyc n).1 s
  | .SliceClose => fun n s => (cyc n).2.1 s
  | .AesCtrClose => fun n s => (cyc n).2.2 s
  | .CbClose => fun n s => Stream.Stream.Stream_cb_c.s_close n s
  | .FileClose => fun n s => Stream.Stream.Stream_file_c.s_close n s
  | .LavfCloseF => fun n s => Stream.Stream.Stream_lavf_c.close_f n s

omit [Stream.Ext.«void(*)(struct_stream*)»] in
theorem closeFns_mono {cyc : Nat → Cyc} (h : ∀ n, CycLe (cyc n) (cyc (n + 1))) : ∀ f s, FuelMono fun n => closeFns cyc f n s
  | .Null, _ => fun _ => FuelLe.refl _
  | .ConcatClose, s => fun n => (h n).1 s
  | .SliceClose, s => fun n => (h n).2.1 s
  | .AesCtrClose, s => fun n => (h n).2.2 s
  | .CbClose, _ => by dsimp only [closeFns]; tree_mono
  | .FileClose, _ => by dsimp only [closeFns]; tree_mono
  | .LavfCloseF, _ => by dsimp only [closeFns]; tree_mono

end

end Equiv.StreamGen
