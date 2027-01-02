import Equiv.HostSeen
import Equiv.ReadBuf

/-!
# A world whose answer changes from call to call

The contracts of `Equiv/HostSeen.lean` are not empty. `file data piece` is a
file that holds the bytes `data` and gives at most `piece` of them at a call,
as a pipe or a slow disk does. The state of both sides is the place in the
file: the port's world holds it as `h`, the C side as `Achates.Mem.world`,
and `sees` says that the two are the same number. Each `read` goes on where
the last one ended, and at the end gives nothing.

`file_read` says that the contract of `read` holds for every such file, and
`two_reads_differ` that two calls with the same arguments, one after the
other, give different bytes, and a third another count. `still_never_returns`
says why `Host.read` cannot do this. The theorems after it have the other
contracts that `fill_buffer` of `stream_file.c` takes, with the same
relation, so all that its theorem asks can hold at once.
-/

namespace Equiv.Host.Seen.Example
open Achates
open Aeneas.Std (Result)

/-- The C side's number is the port's place in the file. -/
def sees (n : Nat) (h : Nat) : Prop := n = h

/-- What the next call reads for a buffer of `len` bytes. -/
def next (data : List Aeneas.Std.U8) (piece pos len : Nat) : List Aeneas.Std.U8 :=
  (data.drop pos).take (min piece len)

theorem next_length (data : List Aeneas.Std.U8) (piece pos len : Nat) : (next data piece pos len).length ≤ len := by
  simp only [next, List.length_take]
  omega

/-- The C side's `read` of the file. -/
def readC (data : List Aeneas.Std.U8) (piece : Nat) (_ : I32) (p : Ptr) (len : U64) : M I64 := do
  let m ← get
  let got := next data piece m.world len.toNat
  Mem.storeBytes p (got.map byte).toArray 1
  modify fun m => { m with world := m.world + got.length }
  pure (SInt.ofInt 64 got.length)

/-- `s` with its first bytes those of `got`. -/
def over (s : Aeneas.Std.Slice Aeneas.Std.U8) (got : List Aeneas.Std.U8) : Aeneas.Std.Slice Aeneas.Std.U8 :=
  .from ((got ++ s.val.drop got.length).take s.val.length) (by
    have := s.property
    simp only [List.length_take]
    omega)

/-- The port's `read` of the file. -/
def readR (data : List Aeneas.Std.U8) (piece : Nat) (h : Nat) (_ : Aeneas.Std.I32)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (len : Aeneas.Std.I32) :
    Result (Aeneas.Std.I32 × Nat × Aeneas.Std.Slice Aeneas.Std.U8) :=
  let got := next data piece h len.val.toNat
  .ok (i32 (SInt.ofInt 32 got.length), h + got.length, over s got)

theorem count_toInt {n : Nat} (h : n < 2 ^ 31) : SInt.toInt (SInt.ofInt 64 (n : Int)) = n := by
  simp only [SInt.ofInt, SInt.toInt, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

theorem count_kept {n : Nat} (h : n < 2 ^ 31) : SInt.toS 32 (SInt.ofInt 64 (n : Int)) = SInt.ofInt 32 n := by
  unfold SInt.toS
  rw [count_toInt h]

/-- Bytes stored in a caller's buffer of `n`, no more than it holds, as the port writes them: the C side's store of
them gives what `ReadInto` asks, and the place in the file is as it was. -/
theorem stored {m : Mem} {buf : Ptr} {n : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8} {got : List Aeneas.Std.U8}
    (h_buf : Writable m buf n 1) (h_got : got.length ≤ n) (h_room : n ≤ s.length) :
    ∃ m', (Mem.storeBytes buf (got.map byte).toArray 1).run m = .ok ((), m') ∧ m'.world = m.world ∧
      ∀ w, ReadInto m { m' with world := w } buf n got.length s.val (over s got).val := by
  obtain ⟨b, o, rfl, hok⟩ := h_buf
  have hacc : AccessOk m b o got.length 1 true := by
    unfold AccessOk at hok ⊢
    split at hok
    · exact ⟨hok.1, hok.2.1, by have := hok.2.2.1; omega, hok.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact hok
  have hreg0 : Region m (.obj b o) [] := by
    unfold AccessOk at hacc
    split at hacc
    · rename_i blk hb
      exact ⟨b, o, blk, rfl, hb, hacc.1, hacc.2.1, by have := hacc.2.2.1; simp; omega, fun i hi => absurd hi (by simp)⟩
    · exact hacc.elim
  have hreg := region_wr_after hreg0 (o' := o) (by simp) hacc
  have hsl : got.length ≤ s.val.length := by
    have : s.length = s.val.length := rfl
    omega
  have hover : (over s got).val = got ++ s.val.drop got.length := by
    unfold over
    have hl : (got ++ s.val.drop got.length).length ≤ s.val.length := by
      rw [List.length_append, List.length_drop]
      omega
    simpa using List.take_of_length_le hl
  refine ⟨wr m b o (got.map byte).toArray, by rw [run_storeBytes_if, if_pos (by simpa using hacc)], ?_, fun _ =>
    ⟨by omega, ?_, ?_, ?_, ?_⟩⟩
  · unfold wr
    split <;> rfl
  · rw [hover]; simp only [List.length_append, List.length_drop]; omega
  · exact unchangedIn_wr (unchangedIn_refl m _) (List.mem_singleton.mpr rfl) (Int.le_refl _) (by simp)
  · rw [hover]
    rw [show (got.length : Int).toNat = got.length from rfl, List.take_left']
    · exact hreg
    · rfl
  · rw [hover]
    simp

/-- The contract holds for every file, however its pieces fall. -/
theorem file_read (data : List Aeneas.Std.U8) (piece : Nat) :
    Seen.read sees (readC data piece) (readR data piece) := by
  rintro m h fd buf s len rfl hok h0 hlen
  have hl31 : SInt.toInt len < 2 ^ 31 := by
    have := BitVec.toInt_lt (x := len.bv)
    simpa [SInt.toInt] using this
  have hv : (i32 len).val = SInt.toInt len := rfl
  have hn : (SInt.toU 64 len).toNat = (SInt.toInt len).toNat := by
    have h1 : (SInt.toU 64 len).toNat = (len.bv.signExtend 64).toNat := rfl
    have h2 : (len.bv.signExtend 64).toInt = len.bv.toInt := BitVec.toInt_signExtend_of_le (by decide)
    have h3 : len.bv.toInt = SInt.toInt len := rfl
    have h4 := BitVec.toInt_eq_toNat_cond (len.bv.signExtend 64)
    have h5 := (len.bv.signExtend 64).isLt
    rw [h1]
    split at h4 <;> omega
  have hg := next_length data piece m.world (SInt.toInt len).toNat
  generalize hgot : next data piece m.world (SInt.toInt len).toNat = got at hg
  obtain ⟨m', hst, hwd, hin⟩ := stored (s := s) hok hg (by omega)
  refine ⟨0, fun _ _ => .inl ⟨SInt.ofInt 64 got.length, { m' with world := m'.world + got.length }, ?_, _, rfl, ?_⟩⟩
  · unfold readC
    rw [hn, StateT.run_bind, StateT.run_get, pure_bind]
    dsimp only
    rw [hgot, StateT.run_bind, hst]
    rfl
  · simp only [hv, hgot, count_kept (show got.length < 2 ^ 31 by omega), count_toInt (show got.length < 2 ^ 31 by omega)]
    have h1 := hin (m'.world + got.length)
    rw [Int.toNat_of_nonneg h0] at h1
    exact ⟨⟨trivial, by omega, h1⟩, congrArg (· + got.length) hwd⟩

/-- A file of five bytes that comes two at a time: two pieces, a shorter one
and the end. -/
def five : List Aeneas.Std.U8 := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8]

/-- A memory with a buffer of four bytes, at the start of the file. -/
def start : Mem := { blocks := #[{ data := .replicate 4 (.byte 0), align := 1, kind := .stack }] }

/-- `read (3, buf, 4)`. -/
def call : M I64 := readC five 2 3 (.obj 0 0) 4

/-- What a run of `call`s, one after the other, returns, each with the first
byte of the buffer after it. -/
def calls : Nat → M (List (Int × UInt8))
  | 0 => pure []
  | n + 1 => do
    let r ← call
    let b ← Mem.load U8 (.obj 0 0)
    let rest ← calls n
    pure ((SInt.toInt r, UInt8.ofNat b.toNat) :: rest)

/-- The same call, four times: two bytes, two others, the last one, the end. -/
theorem four_reads : ((calls 4).run start).map (·.1) = .ok [(2, 1), (2, 3), (1, 5), (0, 5)] := by
  with_unfolding_all rfl

/-- Two equal calls, one after the other, that differ: in the bytes they
leave, and where the file ends in the count. -/
theorem two_reads_differ : ∃ r1 m1 r2 m2 r3 m3, call.run start = .ok (r1, m1) ∧ call.run m1 = .ok (r2, m2) ∧
    call.run m2 = .ok (r3, m3) ∧ m1.blocks ≠ m2.blocks ∧ r2 ≠ r3 := by
  refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun bs : Array Block => bs[0]?.map fun blk => blk.data[0]?) h
    revert h'
    with_unfolding_all decide
  · with_unfolding_all decide

/-- A C function that has the contract of `Equiv/Host.lean` with the world of
this file returns from no call like this one: it would have to answer the
same at the start of the file and at its end. So a theorem with that
contract says nothing of this file. -/
theorem still_never_returns {f : I32 → Ptr → U64 → M I64} (hc : Host.read f (readR five 2)) (r : I64) (m' : Mem) :
    (f 3 (.obj 0 0) (SInt.toU 64 (4 : I32))).run start ≠ .ok (r, m') := by
  intro hr
  have hw : Writable start (.obj 0 0) 4 1 :=
    ⟨0, 0, rfl, by with_unfolding_all exact ⟨rfl, by decide, by decide, fun _ => rfl, .inl (Nat.le_refl _)⟩⟩
  obtain ⟨s, hs⟩ : ∃ s : Aeneas.Std.Slice Aeneas.Std.U8, s.length = 4 :=
    ⟨.from [0#u8, 0#u8, 0#u8, 0#u8] (by scalar_tac), rfl⟩
  have count : ∀ pos, i32 (SInt.toS 32 r) = i32 (SInt.ofInt 32 (next five 2 pos 4).length) := by
    intro pos
    obtain ⟨n, h⟩ := hc start pos 3 (.obj 0 0) s 4 hw (by decide) (by rw [hs]; decide)
    rcases h n (Nat.le_refl n) with ⟨a, m1, h1, y, h2, h3, -⟩ | ⟨e, h1, -⟩ | ⟨e, h1, -⟩
    · rw [hr] at h1
      cases h1
      cases Aeneas.Std.Result.ok_injective h2
      exact h3.symm
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
  have h := (count 0).symm.trans (count 5)
  revert h
  with_unfolding_all decide

/-! ## The other functions outside that a read of a file calls

The cancel comes when the file has been read to its end: until then `poll`
and the cancel say no, after it `mp_cancel_wait` says yes. So their answers
too change from call to call. -/

/-- `mp_msg` prints nothing that either side can see. -/
theorem file_msg {L A : Type} [LogArg A] :
    Seen.mpMsg (L := L) (A := A) sees (fun _ _ _ _ => pure ()) (fun h _ _ _ _ => .ok h) := by
  intro m h _ _ _ _ _ _ _ hw _ _
  exact ⟨0, fun _ _ => .inl ⟨(), m, rfl, h, rfl, unchanged_refl m, hw⟩⟩

/-- `mp_cancel_wait`, which ends with the cancel where the file has ended. -/
theorem file_wait (names : Ptr → Aeneas.Std.U64 → Prop) (stop : Nat) :
    Seen.cancelWait sees names (fun _ _ => do let m ← get; pure (decide (stop ≤ m.world)))
      (fun h _ _ => .ok (decide (stop ≤ h), h)) := by
  intro m h _ _ hw _
  cases hw
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, rfl⟩⟩

theorem file_cancel_fd (names : Ptr → Aeneas.Std.U64 → Prop) :
    Seen.cancelGetFd sees names (fun _ => pure (SInt.ofInt 32 (-1))) (fun h _ => .ok (i32 (SInt.ofInt 32 (-1)), h)) := by
  intro m h _ _ hw _
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl, ⟨unchanged_refl m, rfl⟩, hw⟩⟩

theorem file_stat : Seen.fstat sees (fun _ _ => pure (SInt.ofInt 32 (-1))) (fun h _ => .ok ((false, 0#u32, 0#i64), h)) := by
  intro m h _ _ hw _
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl,
    ⟨unchangedIn_refl m _, by simp; decide, fun h => absurd h (by simp)⟩, hw⟩⟩

theorem file_poll : Seen.poll sees (fun _ _ _ => pure 0) (fun h _ _ => .ok (false, h)) := by
  intro m h _ _ _ hw _ _ _ _ _ _ h6
  exact ⟨0, fun _ _ => .inl ⟨_, m, rfl, _, rfl,
    ⟨unchangedIn_refl m _, 0, h6, by simp; decide⟩, hw⟩⟩

end Equiv.Host.Seen.Example
