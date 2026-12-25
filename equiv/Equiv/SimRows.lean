import Equiv.SimOut
import Equiv.SimPort
import Equiv.Tables

/-!
# A binary search in a static table of records

`canonicalize (lang)` looks its argument up in `langmap`, a static array of
`struct lang`, with glibc's `bsearch`, which is C code too and calls
`lang_compare` through a pointer. The port has the same loop written out
(`canonicalize_loop`) over an array of records (`LANGMAP`).

* `IsRows m p size n row l`: the `n` records of `size` bytes at `p` are the
  port's records `l`, each laid out as `row` says. `static_rows` proves it
  from `StaticsReady`: it follows the initialiser on the table's block and
  keeps the list of writes made to it (`Tr`, `tr_run`), and the kernel then
  goes over that list once (`traceOk`).
* `Entry base size n p i`: `p` points to record `i`. What the function
  `bsearch` calls gets for its second argument, where the port passes the
  index.
* `RowStr bs o l a n`: a record's bytes `bs` hold a string as an array and
  a length.
* `Found ..`: what `bsearch` returns, null or a pointer to a record, next
  to the string the port returns then.

The scripts take a step of both sides at a time (`Equiv/SimTactic.lean`):
`sim_row_compare` for the function that compares a key with a record,
`sim_bsearch` for the search, `sim_find_row` for its caller.
-/

namespace Equiv
open Achates

/-! ## Records laid out one after another -/

theorem flatMap_len {α β : Type} (row : α → List β) (size : Nat) :
    ∀ l : List α, (∀ a ∈ l, (row a).length = size) → (l.flatMap row).length = l.length * size
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      flatMap_len row size l fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem flatMap_row {α β : Type} (row : α → List β) (size : Nat) :
    ∀ l : List α, (∀ a ∈ l, (row a).length = size) → ∀ (i : Nat) (hi : i < l.length),
      ((l.flatMap row).drop (i * size)).take size = row l[i]
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: l, h, 0, _ => by
    show List.take size (List.drop (0 * size) (row a ++ l.flatMap row)) = row a
    rw [Nat.zero_mul, List.drop_zero]
    exact List.take_left' (h a List.mem_cons_self)
  | a :: l, h, i + 1, hi => by
    rw [List.flatMap_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (i * size) size,
      ← List.drop_drop, List.drop_left' (h a List.mem_cons_self)]
    exact flatMap_row row size l (fun b hb => h b (List.mem_cons_of_mem _ hb)) i
      (Nat.lt_of_succ_lt_succ hi)

/-- The `n` records of `size` bytes at `p` hold the port's records `l`, one
after another, each as `row` lays it out. -/
def IsRows {α : Type} (m : Mem) (p : Ptr) (size n : Nat) (row : α → List Aeneas.Std.U8)
    (l : List α) : Prop :=
  l.length = n ∧ (∀ a ∈ l, (row a).length = size) ∧ Region m p (l.flatMap row)

/-- `p` points to record `i` of the `n` records of `size` bytes at
`base`. -/
def Entry (base : Ptr) (size n : Nat) (p : Ptr) (i : Aeneas.Std.Usize) : Prop :=
  i.val < n ∧ ∃ b o, base = .obj b o ∧ p = .obj b (o + (size : Int) * i.val)

/-- The record a pointer into the table points to, by its bytes. -/
theorem IsRows.at {α : Type} {m : Mem} {base p : Ptr} {size n : Nat}
    {row : α → List Aeneas.Std.U8} {l : List α} {i : Aeneas.Std.Usize} {x : α}
    (h : IsRows m base size n row l) (hi : Entry base size n p i) (hx : l[i.val]? = some x) :
    ∃ b k, p = .obj b k ∧ x ∈ l ∧ (row x).length = size ∧ Region m (.obj b k) (row x) := by
  obtain ⟨hl, hlen, hr⟩ := h
  obtain ⟨hlt, b, o, rfl, rfl⟩ := hi
  have hlt' : i.val < l.length := by rw [hl]; exact hlt
  have hmem : x ∈ l := List.mem_of_getElem? hx
  obtain rfl : l[i.val] = x := by
    rw [List.getElem?_eq_getElem hlt'] at hx
    exact Option.some.inj hx
  refine ⟨b, _, rfl, hmem, hlen _ hmem, ?_⟩
  have hle : i.val * size + size ≤ (l.flatMap row).length := by
    rw [flatMap_len row size l hlen]
    have h1 := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hlt')
    rwa [Nat.succ_mul] at h1
  have hsub := region_sub (o' := o + (size : Int) * i.val) hr (i.val * size) size
    (by rw [Int.natCast_mul, Int.mul_comm]) hle
  rwa [flatMap_row row size l hlen i.val hlt'] at hsub

/-- `IsRows.at` for the record the port has there. -/
theorem IsRows.entry {α : Type} {m : Mem} {base p : Ptr} {size n : Nat}
    {row : α → List Aeneas.Std.U8} {l : List α} {i : Aeneas.Std.Usize}
    (h : IsRows m base size n row l) (hi : Entry base size n p i) :
    ∃ b k x, p = .obj b k ∧ l[i.val]? = some x ∧ x ∈ l ∧ (row x).length = size ∧
      Region m (.obj b k) (row x) := by
  have hlt : i.val < l.length := by rw [h.1]; exact hi.1
  have hx : l[i.val]? = some l[i.val] := List.getElem?_eq_getElem hlt
  obtain ⟨b, k, h1, h2, h3, h4⟩ := h.at hi hx
  exact ⟨b, k, _, h1, hx, h2, h3, h4⟩

/-- The bytes `bs` of a record hold a string as an array and a length: the
array `a` from byte `o` on, and at byte `l` the length `n`, at most the
array's. -/
def RowStr (bs : List Aeneas.Std.U8) (o l : Nat) (a : List Aeneas.Std.U8) (n : Aeneas.Std.U8) :
    Prop :=
  (bs.drop o).take a.length = a ∧ bs[l]? = some n ∧ n.val ≤ a.length

instance (bs : List Aeneas.Std.U8) (o l : Nat) (a : List Aeneas.Std.U8) (n : Aeneas.Std.U8) :
    Decidable (RowStr bs o l a n) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

section
variable {bs a : List Aeneas.Std.U8} {o l : Nat} {n : Aeneas.Std.U8}

theorem RowStr.take (h : RowStr bs o l a n) : (bs.drop o).take n.val = a.take n.val := by
  obtain ⟨h1, -, h3⟩ := h
  have h2 : a.take n.val = ((bs.drop o).take a.length).take n.val := by rw [h1]
  rw [h2, List.take_take, Nat.min_eq_left h3]

theorem RowStr.le (h : RowStr bs o l a n) : n.val ≤ (bs.drop o).length := by
  obtain ⟨h1, -, h3⟩ := h
  have h2 := congrArg List.length h1
  rw [List.length_take] at h2
  omega

/-- A byte of a record as C's length. -/
theorem toU64_byte {i : Nat} {hi : i < bs.length} (h : bs[l]? = some n) (hl : i = l) :
    UInt.toU 64 (Loop.cU8 bs[i]) = UInt.ofNat 64 n.val := by
  subst hl
  rw [List.getElem?_eq_getElem hi] at h
  obtain rfl := Option.some.inj h
  exact congrArg UInt.mk (BitVec.ofNat_toNat 64 _).symm

/-- The `struct bstr` that C makes of a record's array and length, as the
port's slice of its array. -/
theorem RowStr.isBstr {m : Mem} {v : Agg} {b : Nat} {k k' : Int}
    {y : Aeneas.Std.Slice Aeneas.Std.U8} {i : Nat} {hi : i < bs.length} (h : RowStr bs o l a n)
    (hr : Region m (.obj b k) bs) (hsz : v.bytes.size = 16)
    (hp : Agg.get Ptr v 0 = .ok (.obj b k')) (hk : k' = k + o)
    (hn : Agg.get U64 v 8 = .ok (UInt.toU 64 (Loop.cU8 bs[i]))) (hl : i = l) (ho : o ≤ bs.length)
    (hy : y.val = a.take n.val) : IsBstr m v y :=
  isBstr_prefix hsz hp (by rw [hn, toU64_byte h.2.1 hl]) (region_at' hr o hk ho) h.le
    (by rw [hy, h.take])

end

/-- What a search for `s` in the `n` records of `size` bytes at `base`
returns: null, and the port `s` itself, or a pointer to a record, and the
port the string (`a`, of `len` bytes) that its record there holds. -/
def Found {α : Type} (base : Ptr) (size n : Nat) (l : List α) (a : α → List Aeneas.Std.U8)
    (len : α → Aeneas.Std.U8) (s : Aeneas.Std.Slice Aeneas.Std.U8) (p : Ptr)
    (y : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  p = .null ∧ y = s ∨
    ∃ i x, Entry base size n p i ∧ l[i.val]? = some x ∧ y.val = (a x).take (len x).val

/-- C's offset of record `i`. -/
theorem entry_offset {i s : Nat} (h : i * s < 2 ^ 64) :
    UInt.toInt (UInt.ofNat 64 i * UInt.ofNat 64 s) = (s : Int) * i := by
  show (((BitVec.ofNat 64 i * BitVec.ofNat 64 s).toNat : Nat) : Int) = _
  rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Int.natCast_mul, Int.mul_comm]

/-- The pointer to record `i`. -/
theorem St.add_entry {α : Type} {m M : Mem} {n : Nat} {fr : List Slot} {base : Ptr}
    {size cnt : Nat} {row : α → List Aeneas.Std.U8} {l : List α} {i : Aeneas.Std.Usize} {e : Int}
    (hS : St (Still m n) m.blocks.size fr M) (h : IsRows m base size cnt row l) (hi : i.val < cnt)
    (he : e = (size : Int) * i.val) :
    ∃ b o, (Ptr.add base 1 e).run M = .ok (.obj b o, M) ∧
      Entry base size cnt (.obj b o) i := by
  obtain ⟨hl, hlen, hr⟩ := h
  obtain ⟨b, o, rfl⟩ := region_obj hr
  subst he
  refine ⟨b, _, hS.add_view hr ?_ ?_, hi, b, o, rfl, rfl⟩
  · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  · rw [flatMap_len row size l hlen, hl, Nat.mul_comm cnt size]
    have h1 : ((size * i.val : Nat) : Int) ≤ ((size * cnt : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.mul_le_mul_left size (Nat.le_of_lt hi))
    rwa [Int.natCast_mul size i.val] at h1

/-! ## The writes an initialiser makes to one block -/

/-- What happens to a static object's block: it is made, bytes are written
to it, it becomes read-only. -/
inductive Ev where
  | new (size align : Nat)
  | wr (off : Nat) (bytes : List Nat)
  | ro

/-- A block after one of them. -/
def Ev.run (o : Option Block) : Ev → Option Block
  | .new size align =>
    some ⟨Array.replicate size (.byte 0), align, true, false, .static, none, none⟩
  | .wr off bs => o.map fun blk => { blk with data := write blk.data off (rawBytes bs) }
  | .ro => o.map fun blk => { blk with readonly := true }

/-- If `f` succeeds, its result satisfies `Q`, and what it did to block `b`
is `evs`. `Eff` (`Equiv/Tables.lean`) says the same with the block written
out before and after; a goal here stays small however many writes there
are. -/
structure Tr {α : Type} (b : Nat) (f : M α) (Q : α → Prop) (evs : List Ev) : Prop where
  out : ∀ m a m', f.run m = .ok (a, m') → Q a ∧ m'.blocks[b]? = evs.foldl Ev.run m.blocks[b]?

theorem Tr.bind {α β : Type} {b : Nat} {f : M α} {k : α → M β} {Q : α → Prop} {Q' : β → Prop}
    {e1 e2 : List Ev} (hf : Tr b f Q e1) (hk : ∀ a, Q a → Tr b (k a) Q' e2) :
    Tr b (f >>= k) Q' (e1 ++ e2) := by
  refine ⟨fun m r m' h => ?_⟩
  simp only [StateT.run_bind] at h
  cases hfm : f.run m with
  | error e => rw [hfm] at h; cases h
  | ok p =>
    obtain ⟨a, m1⟩ := p
    rw [hfm] at h
    obtain ⟨qa, h1⟩ := hf.out m a m1 hfm
    obtain ⟨q, h2⟩ := (hk a qa).out m1 r m' h
    exact ⟨q, by rw [h2, h1, List.foldl_append]⟩

/-- An operation that leaves the block as it was. -/
theorem Tr.of_eff {α : Type} {b : Nat} {f : M α} {Q : α → Prop} (h : ∀ pre, Eff b f Q pre pre) :
    Tr b f Q [] := ⟨fun m a m' hr => (h _).out m a m' hr rfl⟩

theorem Tr.new (b size align : Nat) :
    Tr b (Mem.allocStatic b size align) (fun _ => True) [.new size align] :=
  ⟨fun m a m' h => (Eff.allocStatic_same b size align m.blocks[b]?).out m a m' h rfl⟩

theorem Tr.ro (b : Nat) : Tr b (Mem.setReadonly b) (fun _ => True) [.ro] := by
  refine ⟨fun m r m' h => ⟨trivial, ?_⟩⟩
  rw [setReadonly_ok h, Array.getElem?_modify, ite_eq_left rfl]
  rfl

theorem Tr.write (b : Nat) (off : Int) {bs : Array MByte} {al : Nat} {bytes : List Nat}
    (hb : rawBytes bytes = bs) :
    Tr b (Mem.storeBytes (.obj b off) bs al) (fun _ => True) [.wr off.toNat bytes] := by
  refine ⟨fun m r m' h => ⟨trivial, ?_⟩⟩
  subst hb
  rw [storeBytes_ok h, Array.getElem?_modify, ite_eq_left rfl]
  rfl

theorem rawBytes_zero (n : Nat) : rawBytes (List.replicate n 0) = Array.replicate n (.byte 0) := by
  simp [rawBytes]

theorem Tr.zero (b : Nat) (off : Int) (n : Nat) :
    Tr b (Mem.zero (.obj b off) n) (fun _ => True) [.wr off.toNat (List.replicate n 0)] :=
  Tr.write b off (rawBytes_zero n)

theorem Tr.raw (b : Nat) (off : Int) (bytes : List Nat) :
    Tr b (Mem.storeRaw (.obj b off) bytes) (fun _ => True) [.wr off.toNat bytes] :=
  Tr.write b off rfl

theorem leBytes_one (v : Nat) : leBytes 1 v = rawBytes [v] := by
  rw [leBytes_succ]
  simp [rawBytes, leBytes]

theorem Tr.byte (b : Nat) (off : Int) (v : U8) :
    Tr b (Mem.store (.obj b off) v) (fun _ => True) [.wr off.toNat [v.toNat]] :=
  ⟨fun m r m' h => (Tr.write b off (leBytes_one v.toNat).symm).out m r m' (store_ok h)⟩

theorem Tr.byte_s (b : Nat) (off : Int) (v : I8) :
    Tr b (Mem.store (.obj b off) v) (fun _ => True) [.wr off.toNat [v.bv.toNat]] :=
  ⟨fun m r m' h => (Tr.write b off (leBytes_one v.bv.toNat).symm).out m r m' (store_ok h)⟩

/-! ## The writes against the bytes they are to leave -/

/-- A byte an initialiser writes. -/
def raw (b : Nat) : MByte := .byte (UInt8.ofNat b)

theorem raw_val (x : Aeneas.Std.U8) : raw x.val = byte x :=
  congrArg (fun y => MByte.byte (UInt8.ofBitVec y))
    ((BitVec.ofNat_toNat 8 x.bv).trans (BitVec.setWidth_eq (x.bv : BitVec 8)))

theorem rawBytes_toList (bs : List Nat) : (rawBytes bs).toList = bs.map raw := by
  simp [rawBytes, raw]

theorem rawBytes_size (bs : List Nat) : (rawBytes bs).size = bs.length := by
  simp [rawBytes]

/-- What is left of `exp` after the bytes `bs`, if it begins with them. -/
def strip : List Nat → List Aeneas.Std.U8 → Option (List Aeneas.Std.U8)
  | [], e => some e
  | _ :: _, [] => none
  | b :: bs, x :: e => if b = x.val then strip bs e else none

theorem strip_sound : ∀ {bs : List Nat} {exp e : List Aeneas.Std.U8}, strip bs exp = some e →
    ∃ pre : List Aeneas.Std.U8, exp = pre ++ e ∧ pre.map byte = bs.map raw
  | [], _, _, h => by
    obtain rfl := Option.some.inj h
    exact ⟨[], rfl, rfl⟩
  | _ :: _, [], _, h => by cases h
  | b :: bs, x :: exp, e, h => by
    simp only [strip] at h
    split at h
    · rename_i hb
      obtain ⟨pre, rfl, hp⟩ := strip_sound h
      exact ⟨x :: pre, rfl, by rw [List.map_cons, List.map_cons, hp, hb, raw_val]⟩
    · cases h

/-- How far the writes are checked: the first `k` bytes of the block are,
the last write left `last` after them, and `exp` is what the block has to
hold from byte `k` on. The bytes after `last` are still 0. -/
structure Chk where
  k : Nat
  last : List Nat
  exp : List Aeneas.Std.U8

/-- One more write into a block of `N` bytes: right after the last one,
which is then checked, or over its first bytes (a string literal over the
zeros of its array). -/
def Chk.step (N : Nat) (s : Chk) : Ev → Option Chk
  | .new _ _ => none
  | .ro => some s
  | .wr off bs =>
    if off = s.k + s.last.length ∧ off + bs.length ≤ N then
      (strip s.last s.exp).map fun e => ⟨off, bs, e⟩
    else if off = s.k ∧ bs.length ≤ s.last.length then
      some ⟨s.k, bs ++ s.last.drop bs.length, s.exp⟩
    else none

def Chk.run (N : Nat) (s : Chk) : List Ev → Bool
  | [] => decide (s.k + s.last.length = N ∧ strip s.last s.exp = some [])
  | e :: evs =>
    match s.step N e with
    | some s' => s'.run N evs
    | none => false

/-- Whether the writes `evs` leave exactly the bytes `exp`. -/
def traceOk (exp : List Aeneas.Std.U8) : List Ev → Bool
  | .new size _ :: evs => Chk.run size ⟨0, [], exp⟩ evs
  | _ => false

/-- What holds of the block `blk` while its writes are checked against
`all`. -/
def Chk.Holds (all : List Aeneas.Std.U8) (N : Nat) (s : Chk) (blk : Block) : Prop :=
  blk.live = true ∧ s.k + s.last.length ≤ N ∧
    ∃ pre : List Aeneas.Std.U8, pre.length = s.k ∧ all = pre ++ s.exp ∧
      blk.data.toList = pre.map byte ++
        (s.last.map raw ++ List.replicate (N - (s.k + s.last.length)) (.byte 0))

theorem Chk.step_sound {all : List Aeneas.Std.U8} {N : Nat} {s s' : Chk} {e : Ev} {blk : Block}
    (h : s.Holds all N blk) (hs : s.step N e = some s') :
    ∃ blk', Ev.run (some blk) e = some blk' ∧ s'.Holds all N blk' := by
  obtain ⟨hl, hN, pre, hpre, hexp, hd⟩ := h
  cases e with
  | new _ _ => cases hs
  | ro =>
    obtain rfl := Option.some.inj hs
    exact ⟨_, rfl, hl, hN, pre, hpre, hexp, hd⟩
  | wr off bs =>
    have hsize : blk.data.size = N := by
      have h1 := congrArg List.length hd
      simp only [Array.length_toList, List.length_append, List.length_map,
        List.length_replicate] at h1
      omega
    refine ⟨{ blk with data := write blk.data off (rawBytes bs) }, rfl, ?_⟩
    simp only [Chk.step] at hs
    split at hs
    · rename_i hc
      obtain ⟨hoff, hle⟩ := hc
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨p2, hp2, hmap⟩ := strip_sound he
      have hp2l : p2.length = s.last.length := by
        have h1 := congrArg List.length hmap
        simpa only [List.length_map] using h1
      refine ⟨hl, hle, pre ++ p2, ?_, ?_, ?_⟩
      · show (pre ++ p2).length = off
        rw [List.length_append, hpre, hp2l, hoff]
      · show all = pre ++ p2 ++ e
        rw [hexp, hp2, List.append_assoc]
      · show (write blk.data off (rawBytes bs)).toList = (pre ++ p2).map byte ++
          (bs.map raw ++ List.replicate (N - (off + bs.length)) (.byte 0))
        have hfront : (pre.map byte ++ s.last.map raw).length = off := by
          rw [List.length_append, List.length_map, List.length_map, hpre, hoff]
        have hrest : N - (s.k + s.last.length) - bs.length = N - (off + bs.length) := by omega
        rw [← List.append_assoc] at hd
        rw [write_toList _ _ _ (by rw [rawBytes_size, hsize]; exact hle), rawBytes_size,
          rawBytes_toList, hd, List.take_left' hfront, ← List.drop_drop, List.drop_left' hfront,
          List.drop_replicate, hrest, List.map_append, hmap,
          List.append_assoc (pre.map byte ++ s.last.map raw)]
    · split at hs
      · rename_i hc
        obtain ⟨hoff, hle⟩ := hc
        obtain rfl := Option.some.inj hs
        have hlen : (bs ++ s.last.drop bs.length).length = s.last.length := by
          rw [List.length_append, List.length_drop]
          omega
        refine ⟨hl, ?_, pre, hpre, hexp, ?_⟩
        · show s.k + (bs ++ s.last.drop bs.length).length ≤ N
          rw [hlen]
          exact hN
        · show (write blk.data off (rawBytes bs)).toList = pre.map byte ++
            ((bs ++ s.last.drop bs.length).map raw ++
              List.replicate (N - (s.k + (bs ++ s.last.drop bs.length).length)) (.byte 0))
          have hfront : (pre.map byte).length = off := by rw [List.length_map, hpre, hoff]
          rw [write_toList _ _ _ (by rw [rawBytes_size, hsize]; omega), rawBytes_size,
            rawBytes_toList, hd, List.take_left' hfront, ← List.drop_drop, List.drop_left' hfront,
            List.drop_append_of_le_length (by rw [List.length_map]; exact hle), hlen,
            List.map_append, List.map_drop]
          simp only [List.append_assoc]
      · cases hs

theorem Chk.run_sound {all : List Aeneas.Std.U8} {N : Nat} : ∀ {evs : List Ev} {s : Chk}
    {blk : Block}, s.Holds all N blk → s.run N evs = true →
      ∃ blk', evs.foldl Ev.run (some blk) = some blk' ∧ blk'.live = true ∧
        blk'.data.toList = all.map byte
  | [], s, blk, h, hr => by
    obtain ⟨hl, -, pre, -, hexp, hd⟩ := h
    simp only [Chk.run, decide_eq_true_eq] at hr
    obtain ⟨hk, hs⟩ := hr
    obtain ⟨p2, hp2, hmap⟩ := strip_sound hs
    refine ⟨blk, rfl, hl, ?_⟩
    rw [hd, hexp, hp2, List.append_nil, List.map_append, hmap, hk, Nat.sub_self,
      List.replicate_zero, List.append_nil]
  | e :: evs, s, blk, h, hr => by
    simp only [Chk.run] at hr
    split at hr
    · rename_i s' hs
      obtain ⟨blk1, h1, h2⟩ := Chk.step_sound h hs
      obtain ⟨blk', h3, h4⟩ := Chk.run_sound h2 hr
      exact ⟨blk', by rw [List.foldl_cons, h1, h3], h4⟩
    · cases hr

/-- The bytes a static object holds, by the writes its initialiser makes to
its block. -/
theorem Region.of_trace {init : M Unit} {m : Mem} {b : Nat} {evs : List Ev} {Q : Unit → Prop}
    {bs : List Aeneas.Std.U8} (hs : StaticsReady init m) (ht : Tr b init Q evs)
    (hc : traceOk bs evs = true) : Region m (.obj b 0) bs := by
  obtain ⟨m0, h0, hx⟩ := hs
  have hb := (ht.out {} () m0 h0).2
  cases evs with
  | nil => simp [traceOk] at hc
  | cons e evs =>
    cases e with
    | wr _ _ => simp [traceOk] at hc
    | ro => simp [traceOk] at hc
    | new size al =>
      have hH : Chk.Holds bs size ⟨0, [], bs⟩
          ⟨Array.replicate size (.byte 0), al, true, false, .static, none, none⟩ :=
        ⟨rfl, Nat.zero_le _, [], rfl, rfl, by simp⟩
      obtain ⟨⟨d, al', lv, ro, kd, par, dt⟩, h1, h2, h3⟩ := Chk.run_sound hH hc
      simp only at h2 h3
      subst h2
      refine Region.of_block (hb.trans h1) hx ?_
      rw [h3, List.take_of_length_le (by rw [List.length_map])]

end Equiv

open Lean Elab Tactic Meta in
/-- One rule of `Tr`, chosen as `eff_rule` chooses one of `Eff`: by the head
of the computation, and for an operation of the runtime by whether its
block is the one followed. -/
elab "tr_rule" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  if t.isForall then
    evalTactic (← `(tactic| (intro _ h; first | (beta_reduce at h; subst h) | clear h)))
    return
  unless t.isAppOfArity ``Equiv.Tr 5 do throwError "tr_rule: not a `Tr` goal"
  let f := t.getArg! 2
  let lit (e : Expr) : MetaM Nat := do
    if let some x := e.nat? then return x
    let e' ← whnfD e
    if let some x := e'.nat? then return x
    if let some x := e'.rawNatLit? then return x
    if e'.isConstOf ``Nat.zero then return 0
    throwError "tr_rule: {e} is not a block number, in{indentExpr f}"
  let same (e : Expr) : MetaM Bool := do return (← lit e) == (← lit (t.getArg! 1))
  let block (p : Expr) : MetaM Expr := do
    let p ← whnfD p
    unless p.isAppOfArity ``Achates.Ptr.obj 2 do throwError "tr_rule: {p} is not an object pointer"
    return p.getArg! 0
  -- The rule for the block followed, and the one for any other.
  let pick (e : Expr) (own other : TSyntax `tactic) : TacticM Unit := do
    evalTactic (if (← same e) then own else other)
  -- Whether `f` is the operation `op` on another block than the one followed.
  let other (op : Name) (arity : Nat) (b : MetaM Expr) : MetaM Bool := do
    unless f.isAppOfArity op arity do return false
    return !(← same (← b))
  if f.isConst then
    let some f' ← delta? f | throwError "tr_rule: cannot unfold {f}"
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (t.getAppArgs.set! 2 f'))]
  else if f.isAppOfArity ``Bind.bind 6 then
    let e ← mkConstWithFreshMVarLevels ``Equiv.Tr.bind
    let (args, _, concl) ← forallMetaTelescope (← inferType e)
    unless ← isDefEq concl t do throwError "tr_rule: the bind rule does not apply"
    g.assign (mkAppN e args)
    replaceMainGoal [args[args.size - 2]!.mvarId!, args[args.size - 1]!.mvarId!]
  else if f.isAppOfArity ``Pure.pure 4 then
    evalTactic (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.pure _ _ pre))
  else if f.isAppOfArity ``Achates.Mem.allocStatic 3 then
    pick (f.getArg! 0) (← `(tactic| exact Equiv.Tr.new _ _ _))
      (← `(tactic| exact Equiv.Tr.of_eff fun pre =>
        Equiv.Eff.allocStatic_other _ _ pre (by decide)))
  else if ← other ``Achates.Mem.allocString 3 (pure (f.getArg! 0)) then
    evalTactic (← `(tactic|
      exact Equiv.Tr.of_eff fun pre => Equiv.Eff.allocString_other _ _ pre (by decide)))
  else if ← other ``Achates.Mem.allocOpaque 3 (pure (f.getArg! 0)) then
    evalTactic (← `(tactic|
      exact Equiv.Tr.of_eff fun pre => Equiv.Eff.allocOpaque_other _ _ pre (by decide)))
  else if f.isAppOfArity ``Achates.Mem.setReadonly 1 then
    pick (f.getArg! 0) (← `(tactic| exact Equiv.Tr.ro _))
      (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.setReadonly_other pre (by decide)))
  else if f.isAppOfArity ``Achates.Mem.store 4 then
    pick (← block (f.getArg! 2))
      (← `(tactic| first | exact Equiv.Tr.byte _ _ _ | exact Equiv.Tr.byte_s _ _ _))
      (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.store_other _ _ pre (by decide)))
  else if f.isAppOfArity ``Achates.Mem.storeRaw 2 then
    pick (← block (f.getArg! 0)) (← `(tactic| exact Equiv.Tr.raw _ _ _))
      (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.storeRaw_other _ _ pre (by decide)))
  else if f.isAppOfArity ``Achates.Mem.zero 2 then
    pick (← block (f.getArg! 0)) (← `(tactic| exact Equiv.Tr.zero _ _ _))
      (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.zero_other _ _ pre (by decide)))
  else if ← other ``Achates.Mem.storeList 4 (block (f.getArg! 2)) then
    evalTactic (← `(tactic|
      exact Equiv.Tr.of_eff fun pre => Equiv.Eff.storeList_other _ _ pre (by decide)))
  else if f.isAppOfArity ``Achates.Ptr.add 3 then
    evalTactic (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.add _ _ _ _ _ pre))
  else if f.isAppOfArity ``liftM 5 then
    evalTactic (← `(tactic| exact Equiv.Tr.of_eff fun pre => Equiv.Eff.lift _ _ pre))
  else throwError "tr_rule: no rule for {f.getAppFn}"

open Lean Elab Tactic in
/-- Follows a static initialiser on one block: `tr_rule` until done. -/
elab "tr_run" : tactic => do Equiv.runRules (← `(tactic| tr_rule))

/-- Proves `Equiv.IsRows m p size n row l` for a static array `p` of records
from `h : StaticsReady init m`. -/
macro "static_rows " h:ident : tactic => `(tactic| (
  refine ⟨by decide +kernel, by decide +kernel, Equiv.Region.of_trace $h (by tr_run) ?_⟩
  decide +kernel))

/-! ## The scripts -/

open Lean in
set_option hygiene false in
/-- A function `bsearch` calls: it compares the `struct bstr` behind its
first argument (`hk`) with the string that the record behind its second
holds (`hl`), by the callee of `hc`. `hr` relates the table to the port's,
`ht` says where in a record the string is, and `r` is the port's
function. -/
macro "sim_row_compare " hk:ident hl:ident &" rows " hr:ident &" text " ht:ident
    &" compare " hc:ident &" port " r:ident : tactic =>
  `(tactic| (
    refine Equiv.Sim.equal ?_
    obtain ⟨_, _, x, rfl, hx, hxm, hx_len, hx_reg⟩ := ($hr).entry $hl
    have hstr := $ht x hxm
    obtain ⟨y, hy, hyv⟩ := Equiv.array_prefix _ _ hstr.2.2
    sim_unfold
    sim_begin
    sim_norm
    refine Equiv.Sim.step_read (Equiv.St.load_in hS $hk) (fun k hkey => ?_)
    sim_port [$r:ident, Equiv.array_index_ok hx, hy]
    sim_lines
    have hv := hstr.isBstr hx_reg hv_size hv_ptr (by omega) hv_len rfl (by omega) hyv
    sim_call $hc
    rintro c _ _ - ⟨hU, rfl⟩
    replace hS := hS.call hU
    sim_lines
    exact hS.left rfl rfl fun M' hU' => ⟨hU', rfl⟩))

open Lean in
set_option hygiene false in
/-- glibc's `bsearch` over a static table of `n` records of `size` bytes,
with the comparison of `hc` for its last argument, against the port's loop
`r`. `s` is the port's key and `hk` its hypothesis, `hr` relates the table
to the port's, `ht` says where in a record the string is that the port
returns, and `found` is the relation (`Equiv.Found`) up to its last two
arguments. -/
macro "sim_bsearch " hk:ident s:ident &" rows " hr:ident size:num n:num &" text " ht:ident
    &" compare " hc:ident &" found " "(" found:term ")" &" port " r:ident : tactic => do
  let r1 := mkIdent (r.getId ++ `eq_1)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    sim_unfold
    sim_begin
    sim_lines
    refine Equiv.Sim.loop_same
      (rf := fun t : Aeneas.Std.Usize × Aeneas.Std.Usize => $r $s t.1 t.2)
      (s := (0#usize, Aeneas.Std.Usize.ofNat $n (by decide)))
      (fun M t => t.2.val ≤ $n ∧ Equiv.St (Equiv.Still m 5) m.blocks.size
        [Equiv.valS Achates.U64 (some (Achates.UInt.ofNat 64 t.1.val)),
          Equiv.valS Achates.U64 (some (Achates.UInt.ofNat 64 t.2.val)),
          Equiv.rawS 8 8, Equiv.rawS 8 8, Equiv.rawS 4 4] M)
      (fun t => t.2.val - t.1.val)
      (fun b M p => ∃ o u fr y, b = (o, u) ∧ Equiv.St (Equiv.Still m 5) m.blocks.size fr M ∧
        p = .ok y ∧ $found (o.getD Achates.Ptr.null) y)
      ⟨Nat.le_refl _, hS⟩ ?_ ?_
    · rintro M ⟨lo, up⟩ ⟨hup, hS⟩
      replace hup : up.val ≤ $n := hup
      dsimp only at hS
      refine Equiv.Sim.port ($r1 $s lo up) ?_
      sim_lines
      sim_if (Equiv.usize_not_lt_test lo up)
      · -- Nothing is left of the table.
        sim_lines
        exact Equiv.Round.done ⟨_, _, _, _, rfl, hS, rfl, Or.inl ⟨rfl, rfl⟩⟩
      have hlt : lo.val < up.val := hq
      obtain ⟨i, idx, hadd, hhalf, hlo, hhi, hdiv⟩ := Equiv.mid_ok hlt hup (by decide)
      sim_port [hadd, hhalf]
      sim_lines
      obtain ⟨_, _, hp, hE⟩ := hS.add_entry $hr (i := idx) (by omega)
        (Equiv.entry_offset (i := idx.val) (s := $size) (by omega))
      refine Equiv.Sim.step hp ?_
      sim_lines
      sim_call $hc
      rintro c _ _ - ⟨hU, rfl⟩
      replace hS := hS.call hU
      sim_port []
      sim_lines
      sim_if (Equiv.i32_neg_test _)
      · -- On with the entries below.
        sim_lines
        exact Equiv.Round.yield (lo, idx) rfl ⟨rfl, (show idx.val ≤ $n by omega),
          ((hS.forget (j := 2) rfl).forget (j := 3) rfl).forget (j := 4) rfl⟩
          (show idx.val - lo.val < up.val - lo.val by omega)
      sim_lines
      sim_if (Equiv.i32_gt_test _ _)
      · -- On with the entries above.
        obtain ⟨j, hj, hjv⟩ := Equiv.usize_add (a := idx) (b := 1#usize)
          (show idx.val + 1 < 2 ^ 32 by omega)
        replace hjv : j.val = idx.val + 1 := hjv
        sim_port [hj]
        sim_lines
        rw [Equiv.count_succ, ← hjv] at hS
        exact Equiv.Round.yield (j, up) rfl ⟨rfl, hup,
          ((hS.forget (j := 2) rfl).forget (j := 3) rfl).forget (j := 4) rfl⟩
          (show up.val - j.val < up.val - lo.val by omega)
      -- Found.
      obtain ⟨_, _, x, -, hx, hxm, -, -⟩ := ($hr).entry hE
      obtain ⟨y, hy, hyv⟩ := Equiv.array_prefix _ _ ($ht x hxm).2.2
      sim_port [Equiv.array_index_ok hx, hy]
      sim_lines
      exact Equiv.Round.done ⟨_, _, _, _, rfl, hS, rfl, Or.inr ⟨idx, x, hE, hx, hyv⟩⟩
    · rintro _ M ⟨_ | q, _, _, y, rfl, hS, hr, hF⟩
      all_goals
        sim_lines
        exact hS.left rfl hr fun M' hU => ⟨hU, hF⟩))

open Lean in
set_option hygiene false in
/-- A function that looks its `bstr` argument (`h`) up in a table of `n`
records (`hr`) by `hb`, the theorem of `bsearch`, and returns the string
the record found holds, at the place `ht` says, or its argument. `r` is
the port's function. -/
macro "sim_find_row " h:ident &" rows " hr:ident size:num n:num &" text " ht:ident
    &" search " hb:ident &" port " r:ident : tactic => do
  -- `MP_ARRAY_SIZE (table)`.
  let total := Syntax.mkNatLit (size.getNat * n.getNat)
  `(tactic| (
    refine Equiv.Sim.equal ?_
    have hview := $h
    have hv_size := ($h).1
    have hcount : Achates.UInt.div ($total : Achates.U64) ($size : Achates.U64) =
      .ok ($n : Achates.U64) := rfl
    sim_unfold
    sim_begin
    sim_lines
    sim_port [$r:ident, Equiv.len_to_slice]
    sim_call $hb
    rintro p _ y - ⟨hU, ⟨rfl, rfl⟩ | ⟨i, x, hE, hx, hyv⟩⟩
    · -- Not in the table.
      replace hS := hS.call hU
      sim_lines
      exact hS.left rfl rfl fun M' hU' => ⟨hU', hview.still hU'⟩
    · replace hS := hS.call hU
      obtain ⟨_, _, rfl, hxm, hx_len, hx_reg⟩ := ($hr).at hE hx
      sim_lines
      exact hS.left rfl rfl fun M' hU' => ⟨hU', (($ht x hxm).isBstr hx_reg hv_size hv_ptr
        (by omega) hv_len rfl (Nat.le_trans (by decide) (Nat.le_of_eq hx_len.symm)) hyv).still
        hU'⟩))
