import Equiv.HostSeenMore
import Equiv.HostSeenWorld

/-!
# The file, whoever reads it

More of the world of `Equiv/HostSeenWorld.lean`. The same bytes, in the same
pieces, come through `avio_read_partial` and through a client's `read_fn`, and
each of the three seeks (`lseek`, `avio_seek`, `seek_fn`) moves the place in
the file, so what a read gives depends on the seeks before it too. The sizes
are the file's. The file cannot be written and has no options. All contracts
that the reads, seeks and sizes of a stream take hold here at once, so none
of them is empty.
-/

namespace Equiv.Host.Seen.Example
open Achates
open Aeneas.Std (Result)

/-! ## The seeks -/

/-- The C side's seek: to a place that is not negative, which it returns. -/
def seekC (off : I64) : M I64 := do
  if SInt.toInt off < 0 then pure (SInt.ofInt 64 (-1))
  else
    modify fun m => { m with world := (SInt.toInt off).toNat }
    pure off

/-- The port's. -/
def seekR (h : Nat) (off : Aeneas.Std.I64) : Result (Aeneas.Std.I64 × Nat) :=
  if off.val < 0 then .ok (i64 (SInt.ofInt 64 (-1)), h) else .ok (off, off.val.toNat)

theorem file_seeks {m : Mem} {h : Nat} {S : Mem → Prop} (off : I64) (hw : sees m.world h)
    (hS : ∀ w, S { m with world := w }) :
    Equal (fun r m' y => (S m' ∧ y.1 = i64 r) ∧ sees m'.world y.2) (fun _ => seekC off) m (seekR h (i64 off)) := by
  refine ⟨0, fun _ _ => .inl ?_⟩
  have hv : (i64 off).val = SInt.toInt off := rfl
  unfold seekC seekR
  rw [hv]
  by_cases h0 : SInt.toInt off < 0
  · rw [if_pos h0, if_pos h0]
    exact ⟨_, m, rfl, _, rfl, ⟨hS m.world, rfl⟩, hw⟩
  · rw [if_neg h0, if_neg h0]
    exact ⟨_, { m with world := (SInt.toInt off).toNat }, rfl, _, rfl, ⟨hS _, rfl⟩, rfl⟩

theorem file_lseek : Seen.lseekSet sees (fun _ off _ => seekC off) (fun h _ off => seekR h off) :=
  fun m _ _ off hw => file_seeks off hw fun _ => unchanged_refl m

theorem file_avio_seek (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avioSeek sees names (fun _ off _ => seekC off) (fun h _ off _ => seekR h off) :=
  fun m _ _ _ off hw _ => file_seeks off hw fun _ => unchangedIn_refl m _

theorem file_seek_fn (cbs : Aeneas.Std.U64 → Callbacks) :
    Seen.seekFn sees cbs (fun _ _ off => seekC off) (fun h _ off => seekR h off) :=
  fun m _ _ off hw => file_seeks off hw fun _ => unchanged_refl m

/-! ## The other two reads -/

/-- The C side's `avio_read_partial` of the file. -/
def avioReadC (data : List Aeneas.Std.U8) (piece : Nat) (_ p : Ptr) (len : I32) : M I32 := do
  let m ← get
  let got := next data piece m.world (SInt.toInt len).toNat
  Mem.storeBytes p (got.map byte).toArray 1
  modify fun m => { m with world := m.world + got.length }
  pure (SInt.ofInt 32 got.length)

theorem count_toInt32 {n : Nat} (h : n < 2 ^ 31) : SInt.toInt (SInt.ofInt 32 (n : Int)) = n := by
  simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

theorem file_avio_read (names : Ptr → Aeneas.Std.U64 → Prop) (data : List Aeneas.Std.U8) (piece : Nat) :
    Seen.avioReadPartial sees names (avioReadC data piece) (fun h _ s len => readR data piece h 0#i32 s len) := by
  rintro m h c k buf s len rfl _ hok h0 hlen _
  have hl31 : SInt.toInt len < 2 ^ 31 := by
    have := BitVec.toInt_lt (x := len.bv)
    simpa [SInt.toInt] using this
  have hv : (i32 len).val = SInt.toInt len := rfl
  have hg := next_length data piece m.world (SInt.toInt len).toNat
  generalize hgot : next data piece m.world (SInt.toInt len).toNat = got at hg
  obtain ⟨m', hst, hwd, hin⟩ := stored (s := s) hok hg (by omega)
  refine ⟨0, fun _ _ => .inl ⟨SInt.ofInt 32 got.length, { m' with world := m'.world + got.length }, ?_, _, rfl, ?_⟩⟩
  · unfold avioReadC
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [hgot, StateT.run_bind, hst]
    rfl
  · simp only [hv, hgot, count_toInt32 (show got.length < 2 ^ 31 by omega)]
    have h1 := hin (m'.world + got.length)
    rw [Int.toNat_of_nonneg h0] at h1
    exact ⟨⟨trivial, m, unchangedIn_refl m _, h1⟩, congrArg (· + got.length) hwd⟩

/-- A client's `read_fn` on the C side. Where the count is no `int64_t`, which
no file reaches, it gives the error. -/
def readFnC (data : List Aeneas.Std.U8) (piece : Nat) (_ _ p : Ptr) (len : U64) : M I64 := do
  let m ← get
  let got := next data (min piece (2 ^ 31 - 1)) m.world len.toNat
  Mem.storeBytes p (got.map byte).toArray 1
  modify fun m => { m with world := m.world + got.length }
  pure (SInt.ofInt 64 got.length)

/-- And on the port's. -/
def readFnR (data : List Aeneas.Std.U8) (piece : Nat) (h : Nat) (_ : rmpv_stream.client.StreamCbInfo)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) : Result (Aeneas.Std.I64 × Nat × Aeneas.Std.Slice Aeneas.Std.U8) :=
  let got := next data (min piece (2 ^ 31 - 1)) h s.length
  .ok (i64 (SInt.ofInt 64 got.length), h + got.length, over s got)

theorem file_read_fn (cbs : Aeneas.Std.U64 → Callbacks) (data : List Aeneas.Std.U8) (piece : Nat) :
    Seen.readFn sees cbs (readFnC data piece) (readFnR data piece) := by
  rintro m h info buf s n rfl hok hn
  have hg := next_length data (min piece (2 ^ 31 - 1)) m.world n.toNat
  have hp : (next data (min piece (2 ^ 31 - 1)) m.world n.toNat).length < 2 ^ 31 := by
    simp only [next, List.length_take]
    omega
  generalize hgot : next data (min piece (2 ^ 31 - 1)) m.world n.toNat = got at hg hp
  obtain ⟨m', hst, hwd, hin⟩ := stored (s := s) hok hg (by omega)
  refine ⟨0, fun _ _ => .inl ⟨SInt.ofInt 64 got.length, { m' with world := m'.world + got.length }, ?_, _, rfl, ?_⟩⟩
  · unfold readFnC
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [hgot, StateT.run_bind, hst]
    rfl
  · simp only [← hn, hgot, count_toInt hp]
    exact ⟨⟨trivial, by omega, hin _⟩, congrArg (· + got.length) hwd⟩

/-! ## The sizes -/

theorem file_avio_size (names : Ptr → Aeneas.Std.U64 → Prop) (size : I64) :
    Seen.avioSize sees names (fun _ => pure size) (fun h _ => .ok (i64 size, h)) :=
  fun m _ _ _ hw _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, hw⟩⟩

theorem file_size_fn (cbs : Aeneas.Std.U64 → Callbacks) (size : I64) :
    Seen.sizeFn sees cbs (fun _ _ => pure size) (fun h _ => .ok (i64 size, h)) :=
  fun m _ _ hw => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, hw⟩⟩

/-! ## The cancel and the other calls of a read -/

theorem file_cancel_test (names : Ptr → Aeneas.Std.U64 → Prop) (stop : Nat) :
    Seen.cancelTest sees names (fun _ => do let m ← get; pure (decide (stop ≤ m.world)))
      (fun h _ => .ok (decide (stop ≤ h), h)) := by
  intro m h _ _ hw _
  cases hw
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, rfl⟩⟩

theorem file_write : Seen.write sees (fun _ _ _ => pure (SInt.ofInt 64 (-1))) (fun h _ _ _ => .ok (i32 (SInt.ofInt 32 (-1)), h)) := by
  intro m h _ _ _ len hw _ h0 _
  have h1 : SInt.toInt (SInt.ofInt 64 (-1)) = -1 := by decide
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, by show i32 _ = i32 _; decide, by rw [h1]; omega⟩, hw⟩⟩

theorem file_avio_write (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avioWrite sees names (fun _ _ _ => pure ()) (fun h _ _ _ => .ok h) :=
  fun m h _ _ _ _ _ hw _ _ _ _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, h, rfl, unchangedIn_refl m _, hw⟩⟩

open Classical in
/-- `avio_flush` of a context whose member `error` says that there is none. -/
noncomputable def flushC (c : Ptr) : M Unit := fun m =>
  if FieldIs m c 84 I32 0 then .ok ((), m) else .error (.ub "no context")

theorem file_avio_flush (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avioFlush sees (fun h _ => .ok (i32 0, h)) names flushC (fun h _ => .ok h) := by
  intro m h c k hw _
  refine ⟨0, fun _ _ => ?_⟩
  change Agree _ (flushC c m) _
  unfold flushC
  split
  · rename_i hf
    exact .inl ⟨_, _, rfl, _, rfl, unchangedIn_refl m _, 0, h, ⟨rfl, hf⟩, hw⟩
  · exact .inr (.inl ⟨_, rfl, trivial⟩)

/-- A cipher that changes nothing. -/
theorem file_aes : Seen.aesCrypt sees (fun (_ : Ptr) (_ : Unit) => True) (fun _ _ _ _ _ _ => pure ()) (fun _ s _ => .ok s) :=
  ⟨fun m _ _ _ _ _ _ _ _ hr _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, unchangedIn_refl m _, rfl, hr⟩⟩,
    fun _ _ _ _ _ _ _ => by keeps_seen⟩

/-! ## The calls of the other functions of a stream -/

theorem file_close : Seen.close sees (fun _ => pure 0) (fun h _ => .ok h) :=
  fun m h _ hw => ⟨0, fun _ _ => .inl ⟨_, m, rfl, h, rfl, unchanged_refl m, hw⟩⟩

theorem file_close_fn (cbs : Aeneas.Std.U64 → Callbacks) : Seen.closeFn sees cbs (fun _ _ => pure ()) (fun h _ => .ok h) :=
  fun m h _ hw => ⟨0, fun _ _ => .inl ⟨_, m, rfl, h, rfl, unchanged_refl m, hw⟩⟩

theorem file_stat_fs : Seen.fstatfs sees (fun _ _ => pure (SInt.ofInt 32 (-1))) (fun h _ => .ok ((false, 0#i64), h)) :=
  fun m _ _ _ hw _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchangedIn_refl m _, by simp; decide, nofun⟩, hw⟩⟩

theorem file_seek_time (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avioSeekTime sees names (fun _ _ _ _ => pure (SInt.ofInt 64 (-1))) (fun h _ _ _ _ => .ok (i64 (SInt.ofInt 64 (-1)), h)) :=
  fun m _ _ _ _ _ _ hw _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchangedIn_refl m _, rfl⟩, hw⟩⟩

theorem file_opt_get (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avOptGet sees names (fun _ _ _ _ => pure (SInt.ofInt 32 (-1))) (fun h _ _ => .ok (none, h)) :=
  fun m _ _ _ _ _ _ hw _ _ _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨by decide, unchangedIn_refl m _⟩, hw⟩⟩

theorem file_opt_set (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.avOptSet sees names (fun _ _ _ _ => pure (SInt.ofInt 32 (-1))) (fun h _ _ _ => .ok (i32 (SInt.ofInt 32 (-1)), h)) :=
  fun m _ _ _ _ _ _ _ hw _ _ _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, hw⟩⟩

theorem file_getenv : Seen.getenvWorld sees (fun _ => pure .null) (fun h _ => .ok (none, h)) :=
  fun m _ _ _ hw _ _ => ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨⟨Nat.le_refl _, fun i hi => by simp [hi], fun i blk h hb => by rw [Array.getElem?_eq_none h] at hb; cases hb⟩, rfl⟩, hw⟩⟩

end Equiv.Host.Seen.Example
