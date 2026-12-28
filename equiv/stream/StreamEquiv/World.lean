import Equiv.Host
import Equiv.OpenHost
import Equiv.FileHost
import Equiv.MadeHost
import Equiv.NetHost
import Equiv.AvioClose
import Equiv.AvioOpen
import Equiv.Avio
import Equiv.AvioSeek
import Equiv.AvOpt
import Equiv.Aes
import Equiv.Env
import Equiv.StrList
import Equiv.Asprintf
import Equiv.AsprintfAppend
import Equiv.LavfOpenPort
import Equiv.CookiePort
import Equiv.CStrMoved
import StreamEquiv.Tree
import Misc
import Stream
import StreamRec

/-!
# One world

A world in which every contract that the closed theorems take holds: the state of the port's `Host` (`host1`, with one state) and a C
function for each call. `WorldHolds.lean` proves the contracts of it, `WorldRun.lean` runs mpv's C in it.

No file is there, a network stream opens and gives the byte `x` for ever, no option is set, and nobody cancels. An `AVIOContext` is a
block of 208 bytes, freed by `avio_close`; a dictionary is a pointer outside the memory, another for each content.
-/

set_option maxRecDepth 8192

namespace Equiv.OneWorld
open Achates Equiv rmpv_stream Equiv.StreamGen
open Aeneas.Std (Result)
open Equiv.Host (KeptBlocks NewTree)

/-! ## What a call returns -/

theorem gives {α β : Type} {R : α → Mem → β → Prop} {c : M α} {m m' : Mem} {r : Result β} {a : α} {b : β}
    (hc : c.run m = .ok (a, m')) (hr : r = .ok b) (h : R a m' b) : Equal R (fun _ => c) m r :=
  ⟨0, fun _ _ => .inl ⟨a, m', hc, b, hr, h⟩⟩

theorem undefined {α β : Type} {R : α → Mem → β → Prop} (s : String) (m : Mem) (r : Result β) :
    Equal R (fun _ => (ub s : M α)) m r := ⟨0, fun _ _ => .inr (.inl ⟨_, rfl, trivial⟩)⟩

theorem grew_refl (m : Mem) : WorldGrew m m :=
  ⟨Nat.le_refl _, fun i h => by simp [h], fun i blk h hb => by
    rw [Array.getElem?_eq_none h] at hb; cases hb⟩

/-! ## The world's calls that write nothing -/

/-- No text. -/
def none8 : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 := .new _

/-- A cancel object that is never triggered, and one of its pointers. -/
def cancelAt : Ptr := .fn "a cancel object"
def aCancel : cancel.Cancel := ⟨some 1#u64⟩

/-- What the port's `double > 0` answers. -/
def gtZero (b : Aeneas.Std.U64) : Bool :=
  match F64.ofS (0 : I32) with
  | .ok z => decide (Float.ofBits ⟨b.bv⟩ > z)
  | .error _ => false

def micros (b : Aeneas.Std.U64) : Aeneas.Std.I64 :=
  match F64.toS 64 (Float.ofBits ⟨b.bv⟩ * Float.ofBits 0x412e848000000000) with
  | .ok v => ⟨v.bv⟩
  | .error _ => 0#i64


/-! ## Blocks the world adds -/

/-- `m` with the blocks `bs` after its own. -/
def more (m : Mem) (bs : List Block) : Mem := { m with blocks := m.blocks ++ bs.toArray }

section
variable {m : Mem} {bs : List Block}

theorem more_size : (more m bs).blocks.size = m.blocks.size + bs.length := by simp [more]

theorem more_old {i : Nat} (h : i < m.blocks.size) : (more m bs).blocks[i]? = some m.blocks[i] := by
  simp [more, Array.getElem?_append, h]

theorem more_new (j : Nat) : (more m bs).blocks[m.blocks.size + j]? = bs[j]? := by
  simp [more, Array.getElem?_append]

theorem more_at {i : Nat} {blk : Block} (h : m.blocks.size ≤ i) (hb : (more m bs).blocks[i]? = some blk) : blk ∈ bs := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [more_new] at hb
  exact List.mem_of_getElem? hb

theorem more_grew (h : ∀ blk ∈ bs, WorldBlock blk ∧ blk.parent = none) : WorldGrew m (more m bs) :=
  ⟨by rw [more_size]; omega, fun _ => more_old, fun _ _ hi hb _ => h _ (more_at hi hb)⟩

theorem more_kept : KeptBlocks m (more m bs) := ⟨by rw [more_size]; omega, fun _ => more_old⟩

/-- A member of a new block, by its bytes. -/
theorem more_field {α : Type} [CVal α] {j o : Nat} {blk : Block} {x : α} (hb : bs[j]? = some blk) (hl : blk.live = true)
    (hn : o + CVal.size α ≤ blk.data.size) (ha : CVal.align α ≤ 1 ∨ o % CVal.align α = 0 ∧ blk.align % CVal.align α = 0)
    (hv : CVal.decode (blk.data.extract o (o + CVal.size α)) = .ok x) :
    FieldIs (more m bs) (.obj (m.blocks.size + j) 0) o α x := by
  have hb' := (more_new (m := m) j).trans hb
  have h1 := run_add (off := 0) (es := 1) (i := o) hb' hl (by omega) (by omega)
  exact ⟨_, by simpa using h1, run_load hb' hl (by omega) (by omega) (by simpa using ha) (by simpa using hv)⟩

theorem more_text {j : Nat} {blk : Block} {l : List Aeneas.Std.U8} (hb : bs[j]? = some blk) (hl : blk.live = true)
    (hd : blk.data = (l.map byte).toArray) : Region (more m bs) (.obj (m.blocks.size + j) 0) l :=
  ⟨_, 0, blk, rfl, (more_new j).trans hb, hl, Int.le_refl _, by simp [hd], fun i hi => by simp [hd, hi]⟩

/-- One new block, the parent of the others. -/
theorem more_tree {ctx : Ptr} {b : Block} (hb : b.live = true ∧ b.kind = .talloc ∧ b.dtor = none ∧ b.parent = parentOf ctx)
    (h : ∀ blk ∈ bs, blk.kind = .talloc ∧ blk.dtor = none ∧ blk.parent = some m.blocks.size) :
    NewTree m (more m (b :: bs)) ctx (.obj m.blocks.size 0) := by
  refine ⟨_, b, rfl, Nat.le_refl _, more_new 0, hb.1, hb.2.2.2, fun i blk hi hx _ => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [more_new] at hx
  cases j with
  | zero => cases hx; exact ⟨hb.2.1, hb.2.2.1, .inl rfl⟩
  | succ j => have := h _ (List.mem_of_getElem? (by simpa using hx)); exact ⟨this.1, this.2.1, .inr this.2.2⟩

theorem more_one {ctx : Ptr} {b : Block} {k n : Nat} {cs : List Cell} (hn : k ≤ n) (h : objS (parentOf ctx) n cs b) :
    OneUnder k cs ctx m (more m [b]) (.obj m.blocks.size 0) :=
  ⟨_, n, rfl, hn, { size := by rw [more_size]; omega
                    same := fun i hi _ => by rw [more_old hi, Array.getElem?_eq_getElem hi]
                    kept := fun i blk hb => by
                      obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
                      exact ⟨_, more_old hi⟩
                    at_new := Nat.le_refl _
                    holds := ⟨b, more_new 0, h⟩
                    dead := fun i blk hi hne hb => by
                      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
                      rw [more_new] at hb
                      cases j with
                      | zero => exact absurd rfl hne
                      | succ j => simp at hb }⟩
end

/-- `n` zero bytes. -/
def zeros (n : Nat) : Array MByte := Array.replicate n (.byte 0)

/-- An allocation of talloc's. -/
def heap (par : Option Nat) (d : Array MByte) : Block := { data := d, align := 16, kind := .talloc, parent := par }
/-- Memory of the world's. -/
def fixed (d : Array MByte) : Block := { data := d, align := 16, kind := .static, readonly := true }

/-- The call that adds them and gives back the first. -/
def adds (bs : Nat → List Block) : M Ptr := fun m => .ok (.obj m.blocks.size 0, more m (bs m.blocks.size))

/-- The number of the entry after `t`. -/
def after : Ptr → Nat
  | .obj _ o => o.toNat / 16 + 1
  | _ => 0

/-! ## The same calls, to run

The calls that the theorems define by what their contracts say are run by these. Nothing is proved of these: they are for the
run in `StreamEquiv/WorldRun.lean` alone. -/
namespace Run

def u8 (b : UInt8) : Aeneas.Std.U8 := ⟨BitVec.ofNat 8 b.toNat⟩

/-- The bytes at `p` up to the first NUL, or to the end of the block. -/
def textAt (m : Mem) (p : Ptr) : List UInt8 :=
  match p with
  | .obj b o =>
    match m.blocks[b]? with
    | some blk => ((blk.data.toList.drop o.toNat).map fun x => match x with | .byte y => y | _ => 0).takeWhile (· != 0)
    | none => []
  | _ => []

/-- The `n` bytes at `p`. -/
def bytesAt (m : Mem) (p : Ptr) (n : Nat) : List UInt8 :=
  match p with
  | .obj b o =>
    match m.blocks[b]? with
    | some blk => ((blk.data.toList.drop o.toNat).take n).map fun x => match x with | .byte y => y | _ => 0
    | none => []
  | _ => []

def dictText (d : List (List UInt8 × List UInt8)) : String :=
  String.ofList (d.flatMap fun e => (e.1.map fun b => Char.ofNat (256 + b.toNat)) ++ ['='] ++ (e.2.map fun b => Char.ofNat (256 + b.toNat)) ++ [';'])

def dictPtr (d : Dict) : Ptr :=
  .fn (dictText (d.elems.val.map fun e => (e.key.val.map toU8, e.value.val.map toU8)))

def dictOf (q : Ptr) : List (List UInt8 × List UInt8) :=
  match q with
  | .fn s =>
    let step := fun (x : List (List UInt8 × List UInt8) × List UInt8 × List UInt8) (c : Char) =>
      if c = '=' then (x.1, x.2.2.reverse, []) else if c = ';' then (x.1 ++ [(x.2.1, x.2.2.reverse)], [], [])
      else (x.1, x.2.1, (c.toNat - 256).toUInt8 :: x.2.2)
    (s.toList.foldl step ([], [], [])).1
  | _ => []

def dictSet (p k v : Ptr) (_ : I32) : M I32 := do
  let q ← Mem.load Ptr p
  let m ← get
  let key := textAt m k
  let i := (dictOf q).findIdx fun e => e.1.map toLower == key.map toLower
  Mem.store p (.fn (dictText ((dictOf q).eraseIdx i ++ [(key, textAt m v)])) : Ptr)
  pure 0
where toLower (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

def dictGet (q _ t : Ptr) (_ : I32) : M Ptr := fun m =>
  match (dictOf q)[after t]? with
  | some e => .ok (.obj m.blocks.size ((16 * after t : Nat) : Int),
      more m [fixed (zeros (16 * after t) ++ (CVal.encode (Ptr.obj (m.blocks.size + 1) 0) ++ CVal.encode (Ptr.obj (m.blocks.size + 2) 0))),
        fixed ((e.1 ++ [0]).map MByte.byte).toArray, fixed ((e.2 ++ [0]).map MByte.byte).toArray])
  | none => .ok (.null, m)

def strstr (p q : Ptr) : M Ptr := fun m =>
  let s := textAt m p
  let t := textAt m q
  match p, (List.range (s.length + 1)).find? fun i => (s.drop i).take t.length == t with
  | .obj b o, some i => .ok (.obj b (o + i), m)
  | _, _ => .ok (.null, m)

def ncasecmp (p q : Ptr) (n : U64) : M I32 := fun m =>
  let low (b : UInt8) : Int := (dictSet.toLower b).toNat
  let rec go : Nat → List UInt8 → List UInt8 → Int
    | 0, _, _ => 0
    | k + 1, s, t =>
      let a := low (s.headD 0)
      let b := low (t.headD 0)
      if a ≠ b then a - b else if a = 0 then 0 else go k s.tail t.tail
  .ok (SInt.ofInt 32 (go n.toNat (textAt m p) (textAt m q)), m)

/-- `%s` and `%.*s` are all the formats mpv hands to these. -/
def print (m : Mem) : Nat → List UInt8 → List VArg → Option (List UInt8)
  | 0, _, _ => none
  | _ + 1, [], [] => some []
  | n + 1, 37 :: 115 :: f, .ptr _ p :: a => (print m n f a).map (textAt m p ++ ·)
  | n + 1, 37 :: 46 :: 42 :: 115 :: f, .sint _ k :: .ptr _ p :: a =>
    (print m n f a).map ((bytesAt m p (SInt.toInt k).toNat).takeWhile (· != 0) ++ ·)
  | _ + 1, 37 :: _, _ => none
  | n + 1, c :: f, a => (print m n f a).map (c :: ·)
  | _ + 1, [], _ :: _ => none

def asprintf (ctx fmt : Ptr) (args : List VArg) : M Ptr := fun m =>
  match print m ((textAt m fmt).length + 1) (textAt m fmt) args with
  | some t => .ok (.obj m.blocks.size 0, more m [heap (parentOf ctx) ((t ++ [0]).map MByte.byte).toArray])
  | none => .error (.ub "a format of the world's that is not covered")

def append (p fmt : Ptr) (args : List VArg) : M Ptr := fun m =>
  match p with
  | .obj b _ =>
    match print m ((textAt m fmt).length + 1) (textAt m fmt) args, m.blocks[b]? with
    | some t, some blk => .ok (.obj m.blocks.size 0, { dropped m b with blocks := (dropped m b).blocks.push { blk with data := ((textAt m p ++ t ++ [0]).map MByte.byte).toArray } })
    | _, _ => .error (.ub "a format of the world's that is not covered")
  | _ => .error (.ub "no text")

def flush (c : Ptr) : M Unit := do
  let e ← Mem.load I32 (← Ptr.add c 1 84)
  if e = 0 then pure () else ub "an error in the context"

end Run

/-! ## The options of mpv -/

/-- 128 KiB of buffer, no unsafe playlists. -/
def optsD : Array MByte := CVal.encode (131072 : I64) ++ zeros 8

/-- A fact of a block's bytes, whoever its parent is. -/
macro "sized" : tactic => `(tactic| (dsimp only [heap]; first | decide | exact rfl | (show CVal.decode _ = _; rfl)))

theorem opts_made (ctx : Ptr) :
    objS (parentOf ctx) 16 [valC 0 (⟨(131072#i64).bv⟩ : I64), valC 8 false] (heap (parentOf ctx) optsD) := by
  refine ⟨rfl, rfl, rfl, by sized, rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> sized

theorem refs_made (ctx : Ptr) : objS (parentOf ctx) 73 [valC 72 false] (heap (parentOf ctx) (zeros 73)) := by
  refine ⟨rfl, rfl, rfl, by simp [heap, zeros], rfl, rfl, rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; sized

/-- Cookies off, nothing else set. -/
def netOpts : network.MpNetworkOpts :=
  { cookies_enabled := false, cookies_file := none, useragent := none, referrer := none, http_header_fields := .new _,
    tls_verify := false, tls_ca_file := none, tls_cert_file := none, tls_key_file := none, timeout := 0#u64, http_proxy := none }

theorem net_made (m : Mem) (ctx : Ptr) (P : Nat → Prop) :
    NetOptsAt P (more m [heap (parentOf ctx) (zeros 88)]) (.obj m.blocks.size 0) netOpts := by
  have nul : ∀ o : Nat, o ∈ [8, 16, 24, 32, 48, 56, 64, 80] →
      FieldIs (more m [heap (parentOf ctx) (zeros 88)]) (.obj m.blocks.size 0) o Ptr .null := fun o ho =>
    more_field (j := 0) rfl rfl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> sized)
      (.inr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> sized))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  exact {
    cookies := more_field (j := 0) rfl rfl (by sized) (by sized) rfl
    cookies_file := ⟨_, nul 8 (by simp), rfl⟩
    useragent := ⟨_, nul 16 (by simp), rfl⟩
    referrer := ⟨_, nul 24 (by simp), rfl⟩
    headers := ⟨_, nul 32 (by simp), .inl ⟨rfl, rfl⟩⟩
    verify := more_field (j := 0) rfl rfl (by sized) (by sized) rfl
    ca_file := ⟨_, nul 48 (by simp), rfl⟩
    cert_file := ⟨_, nul 56 (by simp), rfl⟩
    key_file := ⟨_, nul 64 (by simp), rfl⟩
    timeout := more_field (j := 0) rfl rfl (by sized) (by sized) rfl
    proxy := ⟨_, nul 80 (by simp), rfl⟩ }

/-! ## A list of names -/

/-- `http`, the one protocol and the one demuxer. -/
def http : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 := ⟨.from [104#u8, 116#u8, 116#u8, 112#u8] (by scalar_tac)⟩

def nameList (n : Nat) : List Block :=
  [heap none (CVal.encode (Ptr.obj (n + 1) 0) ++ zeros 8), heap (some n) (([104#u8, 116#u8, 116#u8, 112#u8, 0#u8].map byte).toArray)]

theorem names_made (m : Mem) (hp : ParentsIn m) :
    NewNames 12 m (more m (nameList m.blocks.size)) (.obj m.blocks.size 0) [http] := by
  have h0 : FieldIs (more m (nameList m.blocks.size)) (.obj m.blocks.size 0) (0 : Nat) Ptr (.obj (m.blocks.size + 1) 0) :=
    more_field (j := 0) rfl rfl (by simp [heap, zeros, Loop.size_encode_ptr]; decide) (.inr ⟨by decide, by dsimp only [heap]; decide⟩) (by
      have h8 := Loop.size_encode_ptr (.obj (m.blocks.size + 1) 0)
      have : (heap none (CVal.encode (Ptr.obj (m.blocks.size + 1) 0) ++ zeros 8)).data.extract 0 (0 + CVal.size Ptr) = CVal.encode (Ptr.obj (m.blocks.size + 1) 0) := by
        show (CVal.encode (Ptr.obj (m.blocks.size + 1) 0) ++ zeros 8).extract 0 8 = _
        rw [Array.extract_append, h8]; simp [h8]
      rw [this]; exact Loop.decode_encode_obj _ _)
  have h1 : FieldIs (more m (nameList m.blocks.size)) (.obj m.blocks.size 0) (8 : Nat) Ptr .null :=
    more_field (j := 0) rfl rfl (by simp [heap, zeros, Loop.size_encode_ptr]; decide) (.inr ⟨by decide, by dsimp only [heap]; decide⟩) (by
      have h8 := Loop.size_encode_ptr (.obj (m.blocks.size + 1) 0)
      have : (heap none (CVal.encode (Ptr.obj (m.blocks.size + 1) 0) ++ zeros 8)).data.extract 8 (8 + CVal.size Ptr) = zeros 8 := by
        show (CVal.encode (Ptr.obj (m.blocks.size + 1) 0) ++ zeros 8).extract 8 16 = _
        rw [Array.extract_append, h8]; simp [h8, zeros]
      rw [this]; rfl)
  have ht : IsCStr (more m (nameList m.blocks.size)) (.obj (m.blocks.size + 1) 0) http.slice :=
    more_text (j := 1) rfl rfl rfl
  have hlen : (more m (nameList m.blocks.size)).blocks.size = m.blocks.size + 2 := more_size
  have hget : ∀ (i : Nat) (h : i < (more m (nameList m.blocks.size)).blocks.size), m.blocks.size ≤ i →
      (i = m.blocks.size ∧ (more m (nameList m.blocks.size)).blocks[i].parent = none ∨
        i = m.blocks.size + 1 ∧ (more m (nameList m.blocks.size)).blocks[i].parent = some m.blocks.size) ∧
      (more m (nameList m.blocks.size)).blocks[i].kind = .talloc ∧ (more m (nameList m.blocks.size)).blocks[i].dtor = none := by
    intro i h hi
    have e := more_new (m := m) (bs := nameList m.blocks.size) (i - m.blocks.size)
    rw [show m.blocks.size + (i - m.blocks.size) = i by omega, Array.getElem?_eq_getElem h] at e
    rcases (by omega : i - m.blocks.size = 0 ∨ i - m.blocks.size = 1) with h' | h' <;> rw [h'] at e <;>
      replace e := Option.some.inj e <;> rw [e]
    · exact ⟨.inl ⟨by omega, rfl⟩, rfl, rfl⟩
    · exact ⟨.inr ⟨by omega, rfl⟩, rfl, rfl⟩
  refine ⟨⟨⟨by omega, fun _ => more_old, fun i h hi _ => ?_⟩, fun i h hi _ => ?_, fun i h hl q hq => ?_⟩,
    ⟨_, rfl, Nat.le_refl _, ⟨fun i hi => ?_, h1⟩, fun i hi => ?_⟩, by simp, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨h1 | h1, h2, h3⟩ := hget i h hi
    · exact ⟨h2, h3, .inl h1.2⟩
    · exact ⟨h2, h3, .inr ⟨_, h1.2, Nat.le_refl _⟩⟩
  · obtain ⟨h1 | h1, -⟩ := hget i h hi
    · exact .inl ⟨by rw [h1.1], h1.2⟩
    · exact .inr ⟨_, rfl, by omega, h1.2⟩
  · rcases Nat.lt_or_ge i m.blocks.size with hi | hi
    · have e := more_old (m := m) (bs := nameList m.blocks.size) hi
      rw [Array.getElem?_eq_getElem h] at e
      simp only [Option.some.injEq] at e
      rw [e] at hl hq
      have := hp i hi hl q hq
      omega
    · obtain ⟨h1 | h1, -⟩ := hget i h hi <;> rw [h1.2] at hq <;> cases hq
      omega
  · obtain rfl : i = 0 := by simpa using hi
    exact ⟨_, h0, ht⟩
  · obtain rfl : i = 0 := by simpa using hi
    exact ⟨_, _, h0, more_new 1, rfl⟩
  · obtain rfl := List.mem_singleton.mp hs; decide
  · obtain rfl := List.mem_singleton.mp hs; decide


/-! ## Stores -/

theorem byte_inj {x y : Aeneas.Std.U8} (h : byte x = byte y) : x = y := by
  simp only [byte, toU8, MByte.byte.injEq] at h
  apply Aeneas.Std.UScalar.eq_of_val_eq
  have h1 := congrArg UInt8.toNat h
  simpa using h1

theorem field_unique {m : Mem} {p : Ptr} {o : Int} {α : Type} [CVal α] {x y : α} (h : FieldIs m p o α x) (h' : FieldIs m p o α y) :
    x = y := by
  obtain ⟨q, h1, h2⟩ := h
  obtain ⟨q', h3, h4⟩ := h'
  rw [h1] at h3
  cases h3
  rw [h2] at h4
  cases h4
  rfl

/-- The value just stored. -/
theorem put_field {α : Type} [CVal α] {m : Mem} {b : Nat} {o : Int} {v : α} {n al : Nat} (hac : AccessOk m b o n al true)
    (ha : al = CVal.align α) (hn : (CVal.encode v).size = n) (hs : n = CVal.size α) (hd : CVal.decode (α := α) (CVal.encode v) = .ok v) :
    FieldIs (wr m b o (CVal.encode v)) (.obj b o) 0 α v := by
  subst ha hn
  refine fieldIs_zero.mpr ⟨?_, run_load_wr_encode m b o v hac hs hd⟩
  have h1 := (accessOk_wr m b o (CVal.encode v) b o _ _ true).mpr hac
  unfold AccessOk at h1
  split at h1
  · rename_i blk hb
    have := run_add (off := o) (es := 1) (i := 0) hb h1.1 (by simpa using h1.2.1) (by have := h1.2.2.1; omega)
    simpa using this
  · exact h1.elim


/-! ## Strings: what the memory says of them -/

/-- The bytes up to the first NUL. -/
abbrev content (s : List Aeneas.Std.U8) : List Aeneas.Std.U8 := s.takeWhile fun x => x != 0#u8

/-- Two reads of the bytes at `p` agree up to a NUL. -/
def Same (n : Nat) (s t : List Aeneas.Std.U8) : Prop :=
  ∀ j, j < n → (∀ k, k < j → Loop.cat s k ≠ 0#u8) → (∀ k, k < j → Loop.cat t k ≠ 0#u8) → Loop.cat s j = Loop.cat t j

theorem Same.tail {x : Aeneas.Std.U8} {s t : List Aeneas.Std.U8} (hx : x ≠ 0#u8) (h : ∀ n, Same n (x :: s) (x :: t)) :
    ∀ n, Same n s t := fun n j hj h1 h2 => by
  have := h (n + 1) (j + 1) (by omega) (fun k hk => by cases k with | zero => simpa [Loop.cat] using hx | succ k => simpa [Loop.cat] using h1 k (by omega))
    (fun k hk => by cases k with | zero => simpa [Loop.cat] using hx | succ k => simpa [Loop.cat] using h2 k (by omega))
  simpa [Loop.cat] using this

theorem Same.content {s t : List Aeneas.Std.U8} (h : ∀ n, Same n s t) : content s = content t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y t =>
      have := h 1 0 (by omega) (by omega) (by omega)
      have hy : y = 0#u8 := by simpa [Loop.cat] using this.symm
      simp [OneWorld.content, hy]
  | cons x s ih =>
    have h0 := h 1 0 (by omega) (by omega) (by omega)
    cases t with
    | nil =>
      have hx : x = 0#u8 := by simpa [Loop.cat] using h0
      simp [OneWorld.content, hx]
    | cons y t =>
      obtain rfl : x = y := by simpa [Loop.cat] using h0
      by_cases hx : x = 0#u8
      · simp [OneWorld.content, hx]
      · simp only [OneWorld.content, List.takeWhile_cons]
        rw [show List.takeWhile (fun x => x != 0#u8) s = _ from ih (Same.tail hx h)]

theorem content_of_nulFree {s : List Aeneas.Std.U8} (h : NulFree s) : content s = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx := h x List.mem_cons_self
    simp only [content, List.takeWhile_cons, bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte]
    rw [show List.takeWhile (fun x => x != 0#u8) s = _ from ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The byte `cat` gives, where the memory holds it. -/
theorem upto_byte {m : Mem} {b : Nat} {o : Int} {blk : Block} {s : Aeneas.Std.Slice Aeneas.Std.U8} {n j : Nat}
    (h : Contract.Upto m (.obj b o) s n) (hb : m.blocks[b]? = some blk) (hj : j < n) (h0 : ∀ k, k < j → Loop.cat s.val k ≠ 0#u8) :
    blk.data[o.toNat + j]? = some (byte (Loop.cat s.val j)) := by
  rcases h with h | ⟨hn, h⟩
  · obtain ⟨b', o', blk', he, hb', -, -, -, hd⟩ := h
    cases he
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    have hle : j ≤ s.val.length := by
      by_contra hc
      exact h0 s.val.length (by omega) (Loop.cat_ge (Nat.le_refl _))
    rw [hd j (by simp; omega)]
    congr 2
    rcases Nat.lt_or_ge j s.val.length with hl | hl
    · rw [List.getElem_append_left hl]; simp [Loop.cat, List.getD, hl]
    · rw [Loop.cat_ge hl]
      have : j = s.val.length := by omega
      subst this
      simp
      rfl
  · obtain ⟨b', o', blk', he, hb', -, -, -, hd⟩ := h
    cases he
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    have hl : j < s.val.length := by have : s.length = s.val.length := rfl; omega
    rw [hd j hl]
    simp [Loop.cat, List.getD, hl]

theorem upto_same {m : Mem} {p : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8} {n : Nat} (hs : Contract.Upto m p s n) (ht : Contract.Upto m p t n) :
    Same n s.val t.val := by
  intro j hj h1 h2
  have hp : ∃ b o blk, p = .obj b o ∧ m.blocks[b]? = some blk := by
    rcases hs with hs | ⟨-, hs⟩ <;> obtain ⟨b, o, blk, he, hb, -⟩ := hs <;> exact ⟨b, o, blk, he, hb⟩
  obtain ⟨b, o, blk, rfl, hb⟩ := hp
  have e1 := upto_byte hs hb hj h1
  rw [upto_byte ht hb hj h2] at e1
  exact (byte_inj (Option.some.inj e1)).symm

theorem cstr_content {m : Mem} {p : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8} (hs : IsCStr m p s) (ht : IsCStr m p t) :
    content s.val = content t.val :=
  Same.content fun _ => upto_same (.inl hs) (.inl ht)

theorem text_unique {m : Mem} {p : Ptr} {s t : Aeneas.Std.Slice Aeneas.Std.U8} (hs : IsCStr m p s) (ht : IsCStr m p t)
    (h0 : NulFree s.val) (h1 : NulFree t.val) : s = t := by
  have := cstr_content hs ht
  rw [content_of_nulFree h0, content_of_nulFree h1] at this
  exact Aeneas.Std.Slice.ext _ _ this

/-! ## `strstr` -/

theorem strstr_is (s t : List Aeneas.Std.U8) (b : Nat) (o : Int) : ∃ r, StrstrIs s t (.obj b o) r := by
  classical
  by_cases h : ∃ i, FoundAt s t i
  · obtain ⟨i, h1, hmin⟩ : ∃ i, FoundAt s t i ∧ ∀ j < i, ¬ FoundAt s t j := ⟨Nat.find h, Nat.find_spec h, fun j hj => Nat.find_min h hj⟩
    refine ⟨_, .inr ⟨b, o, i, rfl, rfl, h1, ?_, hmin⟩⟩
    by_contra hc
    unfold FoundAt at h1
    rw [List.drop_eq_nil_of_le (by omega)] at h1
    have : t = [] := List.prefix_nil.mp h1
    exact hmin 0 (by omega) (by rw [FoundAt, this]; exact List.nil_prefix)
  · exact ⟨.null, .inl ⟨rfl, fun i hi => h ⟨i, hi⟩⟩⟩

open Classical in
@[implemented_by Run.strstr] def strstr (p q : Ptr) : M Ptr := fun m =>
  if h : ∃ r s t, IsCStr m p s ∧ IsCStr m q t ∧ StrstrIs (content s.val) (content t.val) p r then .ok (h.choose, m)
  else .error (.ub "no strings")

theorem strstr_ok : Contract.strstr strstr := by
  intro m p q s t hs ht
  have h : ∃ r s t, IsCStr m p s ∧ IsCStr m q t ∧ StrstrIs (content s.val) (content t.val) p r := by
    obtain ⟨b, o, blk, rfl, -⟩ := id hs
    obtain ⟨r, hr⟩ := strstr_is (content s.val) (content t.val) b o
    exact ⟨r, s, t, hs, ht, hr⟩
  refine ⟨h.choose, by show strstr p q m = _; unfold strstr; rw [dif_pos h], ?_⟩
  obtain ⟨s', t', h1, h2, h3⟩ := h.choose_spec
  rw [cstr_content h1 hs, cstr_content h2 ht] at h3
  exact h3

/-! ## `strncasecmp` -/

theorem tolower_same (c : Aeneas.Std.U8) : ∃ r, rmpv_stream.rmpv_misc.clib.tolower c = .ok r ∧ (r = 0#u8 → c = 0#u8) := by
  rw [show @rmpv_stream.rmpv_misc.clib.tolower = @_root_.rmpv_misc.clib.tolower by with_unfolding_all rfl]
  exact Moved.tolower_ok c

theorem ncasecmp_same (a b a' b' : Aeneas.Std.Slice Aeneas.Std.U8) (n : Aeneas.Std.Usize) (ha : Same n.val a.val a'.val)
    (hb : Same n.val b.val b'.val) : ∀ k (i : Aeneas.Std.Usize), n.val - i.val ≤ k →
      (∀ j, j < i.val → Loop.cat a.val j ≠ 0#u8 ∧ Loop.cat a'.val j ≠ 0#u8 ∧ Loop.cat b.val j ≠ 0#u8 ∧ Loop.cat b'.val j ≠ 0#u8) →
      rmpv_stream.rmpv_misc.clib.strncasecmp_loop a b n i = rmpv_stream.rmpv_misc.clib.strncasecmp_loop a' b' n i := by
  intro k
  induction k with
  | zero =>
    intro i hk _
    rw [rmpv_stream.rmpv_misc.clib.strncasecmp_loop, rmpv_stream.rmpv_misc.clib.strncasecmp_loop]
    have : ¬ i < n := by scalar_tac
    simp [this]
  | succ k ih =>
    intro i hk hp
    rw [rmpv_stream.rmpv_misc.clib.strncasecmp_loop, rmpv_stream.rmpv_misc.clib.strncasecmp_loop]
    by_cases hlt : i < n
    · have hv : i.val < n.val := by scalar_tac
      have e1 := ha i.val hv (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2.1)
      have e2 := hb i.val hv (fun k hk => (hp k hk).2.2.1) (fun k hk => (hp k hk).2.2.2)
      simp only [hlt, ↓reduceIte, Cookies.cstr_at_eq, Aeneas.Std.bind_ok, result_bind_ok, e1, e2]
      obtain ⟨ra, hra, hra0⟩ := tolower_same (Loop.cat a'.val i.val)
      obtain ⟨rb, hrb, hrb0⟩ := tolower_same (Loop.cat b'.val i.val)
      rw [hra, hrb]
      simp only [Aeneas.Std.bind_ok, result_bind_ok]
      by_cases hd : ra = rb
      · subst hd
        by_cases hz : ra = 0#u8
        · simp [hz]
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hz]
          have hs : ∃ i', (i + 1#usize : Result Aeneas.Std.Usize) = .ok i' ∧ i'.val = i.val + 1 := by
            have := spec_exists (Aeneas.Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            obtain ⟨z, hz1, hz2⟩ := this
            exact ⟨z, hz1, by simpa using hz2⟩
          obtain ⟨i', hi, hiv⟩ := hs
          rw [hi]
          simp only [Aeneas.Std.bind_ok, result_bind_ok]
          refine ih i' (by omega) fun j hj => ?_
          by_cases hj' : j = i.val
          · subst hj'
            have t0 : rmpv_stream.rmpv_misc.clib.tolower 0#u8 = .ok 0#u8 := by with_unfolding_all rfl
            have h1 : Loop.cat a'.val i.val ≠ 0#u8 := fun e => hz (by rw [e, t0] at hra; simpa using hra.symm)
            have h2 : Loop.cat b'.val i.val ≠ 0#u8 := fun e => hz (by rw [e, t0] at hrb; simpa using hrb.symm)
            exact ⟨by rw [e1]; exact h1, h1, by rw [e2]; exact h2, h2⟩
          · exact hp j (by omega)
      · have : (ra != rb) = true := by simpa using hd
        simp [this]
    · simp [hlt]

open Classical in
@[implemented_by Run.ncasecmp] def ncasecmp (p q : Ptr) (n : U64) : M I32 := fun m =>
  if h : ∃ (y : I32) (k : Aeneas.Std.Usize) (s t : Aeneas.Std.Slice Aeneas.Std.U8), k.val = n.toNat ∧ Contract.Upto m p s k.val ∧ Contract.Upto m q t k.val ∧
      rmpv_stream.rmpv_misc.clib.strncasecmp s t k = .ok (i32 y) then .ok (h.choose, m)
  else .error (.ub "strncasecmp")

theorem ncasecmp_ok : Contract.strncasecmp ncasecmp rmpv_stream.rmpv_misc.clib.strncasecmp := by
  intro m p q n k s t hk hs ht
  refine ⟨0, fun _ _ => ?_⟩
  show Agree _ (ncasecmp p q n m) _
  unfold ncasecmp
  split
  · rename_i h
    obtain ⟨k', s', t', h1, h2, h3, h4⟩ := h.choose_spec
    obtain rfl : k' = k := Aeneas.Std.UScalar.eq_of_val_eq (h1.trans hk.symm)
    refine .inl ⟨_, m, rfl, _, ?_, unchanged_refl m, rfl⟩
    rw [← h4]
    exact ncasecmp_same _ _ _ _ _ (upto_same hs h2) (upto_same ht h3) _ 0#usize (Nat.le_refl _) (fun j hj => absurd hj (by simp))
  · exact .inr (.inl ⟨_, rfl, trivial⟩)

/-! ## `asprintf` -/

theorem Spelled.unique {m : Mem} {f : List Aeneas.Std.U8} {a : List VArg} {t t' : List Aeneas.Std.U8} (h : Contract.Spelled m f a t)
    (h' : Contract.Spelled m f a t') : t = t' := by
  induction h generalizing t' with
  | nil => cases h'; rfl
  | plain h0 hc hr ih =>
    cases h' with
    | plain _ _ hr' => rw [ih hr']
    | str => exact absurd rfl hc
    | prec => exact absurd rfl hc
  | str hp hr ih =>
    cases h' with
    | plain _ hc => exact absurd rfl hc
    | str hp' hr' =>
      rw [ih hr']
      congr 1
      unfold cut
      rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
      exact cstr_content hp hp'
  | @prec _ _ n _ _ _ _ _ h0 hn hp hr ih =>
    cases h' with
    | plain _ hc => exact absurd rfl hc
    | prec h0' hn' hp' hr' =>
      rw [ih hr']
      congr 1
      unfold cut
      congr 1
      obtain ⟨b, o, blk, he, hb, -, -, -, hd⟩ := hp
      obtain ⟨b', o', blk', he', hb', -, -, -, hd'⟩ := hp'
      subst he
      cases he'
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      apply List.ext_getElem?
      intro i
      by_cases hi : i < (SInt.toInt n).toNat
      · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        have e1 := hd i (by omega)
        rw [hd' i (by omega)] at e1
        rw [byte_inj (Option.some.inj e1)]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

theorem Spelled.nulFree {m : Mem} {f : List Aeneas.Std.U8} {a : List VArg} {t : List Aeneas.Std.U8} (h : Contract.Spelled m f a t) : NulFree f := by
  induction h with
  | nil => intro x hx; cases hx
  | plain h0 _ _ ih => intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact h0; exact ih x hx
  | str _ _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · decide
    · decide
    · exact ih x hx
  | prec _ _ _ _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · decide
    · decide
    · decide
    · decide
    · exact ih x hx

/-- `t` is what the format at `fmt` spells. -/
def Prints (m : Mem) (fmt : Ptr) (args : List VArg) (t : List Aeneas.Std.U8) : Prop := ∃ s, IsCStr m fmt s ∧ Contract.Spelled m s.val args t

theorem Prints.unique {m : Mem} {fmt : Ptr} {args : List VArg} {t t' : List Aeneas.Std.U8} (h : Prints m fmt args t)
    (h' : Prints m fmt args t') : t = t' := by
  obtain ⟨s, h1, h2⟩ := h
  obtain ⟨s', h3, h4⟩ := h'
  obtain rfl := text_unique h1 h3 (Spelled.nulFree h2) (Spelled.nulFree h4)
  exact Spelled.unique h2 h4

open Classical in
@[implemented_by Run.asprintf] def asprintf (ctx fmt : Ptr) (args : List VArg) : M Ptr := fun m =>
  if h : ∃ t, Prints m fmt args t then
    .ok (.obj m.blocks.size 0, { m with blocks := m.blocks.push (heap (parentOf ctx) (List.map byte (h.choose ++ [⟨0⟩])).toArray) })
  else .error (.ub "asprintf")

theorem asprintf_ok : Contract.taAsprintf asprintf := by
  intro m ctx fmt s args t _ hs ht _
  have h : ∃ t, Prints m fmt args t := ⟨t, s, hs, ht⟩
  show asprintf ctx fmt args m = _
  unfold asprintf
  rw [dif_pos h, h.choose_spec.unique ⟨s, hs, ht⟩]
  rfl

theorem bytes_inj {l l' : List Aeneas.Std.U8} (h : (List.map byte (l ++ [⟨0⟩])).toArray = (List.map byte (l' ++ [⟨0⟩])).toArray) : l = l' := by
  have h1 : List.map byte (l ++ [⟨0⟩]) = List.map byte (l' ++ [⟨0⟩]) := by simpa using congrArg Array.toList h
  exact List.append_cancel_right (List.map_injective_iff.mpr (fun _ _ => byte_inj) h1)

open Classical in
@[implemented_by Run.append] def append (p fmt : Ptr) (args : List VArg) : M Ptr := fun m =>
  match p with
  | .obj b _ =>
    match m.blocks[b]? with
    | some blk =>
      if h : ∃ old t, blk.data = (List.map byte (old ++ [⟨0⟩])).toArray ∧ Prints (dropped m b) fmt args t then
        .ok (.obj m.blocks.size 0, { dropped m b with blocks := (dropped m b).blocks.push (
          { data := (List.map byte (h.choose ++ h.choose_spec.choose ++ [⟨0⟩])).toArray, align := 16, kind := .talloc,
            parent := blk.parent, dtor := blk.dtor } : Block) })
      else .error (.ub "asprintf")
    | none => .error (.ub "asprintf")
  | _ => .error (.ub "asprintf")

theorem append_ok : Contract.taAppend append := by
  intro m b blk old fmt s args t hb _ _ _ hd _ _ hs ht _ _
  have h : ∃ old t, blk.data = (List.map byte (old ++ [⟨0⟩])).toArray ∧ Prints (dropped m b) fmt args t := ⟨old, t, hd, s, hs, ht⟩
  show append (.obj b 0) fmt args m = _
  unfold append
  simp only [hb]
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec.choose_spec
  have e1 : h.choose = old := bytes_inj (h1.symm.trans hd)
  have e2 : h.choose_spec.choose = t := h2.unique ⟨s, hs, ht⟩
  rw [e2, e1]

/-! ## Dictionaries

A dictionary is one pointer that lies outside the memory, for good: a change gives another. -/

open Classical in
/-- The number of a dictionary. -/
noncomputable def code (d : Dict) : Nat :=
  Encodable.encode (d.elems.val.map fun e => (e.key.val.map (·.val), e.value.val.map (·.val)))

theorem vec_inj {α : Type} {a b : Aeneas.Std.alloc.vec.Vec α} (h : a.val = b.val) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact congrArg _ (Aeneas.Std.Slice.ext _ _ h)

theorem code_inj {d d' : Dict} (h : code d = code d') : d = d' := by
  have h1 := Encodable.encode_injective h
  have hf : Function.Injective fun e : av_common.AvDictionaryEntry => (e.key.val.map (·.val), e.value.val.map (·.val)) := by
    intro a b hab
    have hu : Function.Injective fun x : Aeneas.Std.U8 => x.val := fun x y hxy => Aeneas.Std.UScalar.eq_of_val_eq hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := b
    obtain rfl := vec_inj (List.map_injective_iff.mpr hu h1)
    obtain rfl := vec_inj (List.map_injective_iff.mpr hu h2)
    rfl
  obtain ⟨e⟩ := d
  obtain ⟨e'⟩ := d'
  obtain rfl := vec_inj (List.map_injective_iff.mpr hf h1)
  rfl

@[implemented_by Run.dictPtr] def dictPtr (d : Dict) : Ptr := .fn (String.ofList (List.replicate (code d) 'd'))

theorem dictPtr_inj {d d' : Dict} (h : dictPtr d = dictPtr d') : d = d' := by
  refine code_inj ?_
  have := congrArg List.length (String.ofList_injective (Ptr.fn.inj h))
  simpa using this

/-- What a pointer to a dictionary names. NULL is the empty one. -/
def IsDict (q : Ptr) (d : Dict) : Prop := q = .null ∧ d = LavfOpen.noOpts ∨ q = dictPtr d

theorem IsDict.unique {q : Ptr} {d d' : Dict} (h : IsDict q d) (h' : IsDict q d') : d = d' := by
  rcases h with ⟨rfl, rfl⟩ | rfl <;> rcases h' with ⟨h1, rfl⟩ | h1
  · rfl
  · exact absurd h1 nofun
  · exact absurd h1 nofun
  · exact dictPtr_inj h1

/-- The dictionary at `p` after a store of one there. -/
theorem dict_put {m : Mem} {p : Ptr} {d d' : Dict} (h : DictAt IsDict m p d) :
    ∃ b o, p = .obj b o ∧ DictPut IsDict m (wr m b o (CVal.encode (dictPtr d'))) p d' := by
  obtain ⟨b, o, q, rfl, hac, -, -⟩ := h
  have h8 : (CVal.encode (dictPtr d')).size = 8 := Loop.size_encode_ptr _
  refine ⟨b, o, rfl, unchangedIn_wr_of (unchangedIn_refl _ _) (.inl ⟨rfl, Int.le_refl _, by rw [h8]⟩),
    b, o, dictPtr d', rfl, (accessOk_wr _ _ _ _ _ _ _ _ _).mpr hac, ?_, .inr rfl⟩
  exact put_field hac rfl h8 rfl (decode_encode_fn _)

open Classical in
@[implemented_by Run.dictSet] def dictSet (p k v : Ptr) (_ : I32) : M I32 := fun m =>
  if h : ∃ d sk sv d', DictAt IsDict m p d ∧ IsCStr m k sk ∧ NulFree sk.val ∧ IsCStr m v sv ∧ NulFree sv.val ∧
      av_common.av_dict_set d sk sv = .ok d' then
    match p with
    | .obj b o => .ok (0, wr m b o (CVal.encode (dictPtr h.choose_spec.choose_spec.choose_spec.choose)))
    | _ => .error (.ub "no dictionary")
  else .error (.ub "no dictionary")

theorem dict_set : Contract.avDictSet IsDict dictSet := by
  intro m p d k v sk sv hd hk hk0 hv hv0
  refine ⟨0, fun _ _ => ?_⟩
  show Agree _ (dictSet p k v 0 m) _
  unfold dictSet
  split
  · rename_i h
    have hs := h.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
    obtain ⟨b, o, rfl, hput⟩ := dict_put (d' := h.choose_spec.choose_spec.choose_spec.choose) hd
    refine .inl ⟨0, _, rfl, _, ?_, hput⟩
    obtain ⟨_, _, q, he, _, hq, hq'⟩ := hd
    obtain ⟨_, _, q2, he2, _, hq2, hq2'⟩ := h1
    cases he; cases he2
    rw [field_unique hq hq2] at hq'
    rw [hq'.unique hq2', text_unique hk h2 hk0 h3, text_unique hv h4 hv0 h5]
    exact h6
  · exact .inr (.inl ⟨_, rfl, trivial⟩)

def dictFree (p : Ptr) : M Unit := fun m =>
  match p with
  | .obj b o => .ok ((), wr m b o (CVal.encode Ptr.null))
  | _ => .error (.ub "no dictionary")

theorem dict_free : Contract.avDictFree IsDict dictFree := by
  intro m p d hd
  obtain ⟨b, o, q, rfl, hac, -, -⟩ := hd
  exact ⟨_, rfl, unchangedIn_wr_of (unchangedIn_refl _ _) (.inl ⟨rfl, Int.le_refl _, Int.le_refl _⟩),
    put_field hac rfl rfl rfl rfl⟩

/-- An entry of a dictionary: its place tells its number. -/
def IsEntry (_ : Ptr) (_ : Dict) (i : Nat) (t : Ptr) : Prop := ∃ b, t = .obj b ((16 * i : Nat) : Int)

/-- The blocks that hold the entry `i`, `e`: its two pointers, its key and its value. -/
def entry (n i : Nat) (e : av_common.AvDictionaryEntry) : List Block :=
  [fixed (zeros (16 * i) ++ (CVal.encode (Ptr.obj (n + 1) 0) ++ CVal.encode (Ptr.obj (n + 2) 0))),
   fixed ((e.key.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray, fixed ((e.value.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray]

open Classical in
@[implemented_by Run.dictGet] def dictGet (q _ t : Ptr) (_ : I32) : M Ptr := fun m =>
  if h : ∃ d, IsDict q d then
    match h.choose.elems.val[after t]? with
    | some e => .ok (.obj m.blocks.size ((16 * after t : Nat) : Int), more m (entry m.blocks.size (after t) e))
    | none => .ok (.null, m)
  else .ok (.null, m)

theorem entry_ptr {m : Mem} {n i : Nat} {e : av_common.AvDictionaryEntry} {o : Nat} {x : Ptr}
    (hx : (o = 0 ∧ x = .obj (n + 1) 0) ∨ (o = 8 ∧ x = .obj (n + 2) 0)) :
    FieldIs (more m (entry n i e)) (.obj m.blocks.size ((16 * i : Nat) : Int)) o Ptr x := by
  have hb : (more m (entry n i e)).blocks[m.blocks.size]? = _ := more_new 0
  simp only [entry, List.getElem?_cons_zero] at hb
  have h1 := Loop.size_encode_ptr (.obj (n + 1) 0)
  have h2 := Loop.size_encode_ptr (.obj (n + 2) 0)
  have hs : (zeros (16 * i) ++ (CVal.encode (Ptr.obj (n + 1) 0) ++ CVal.encode (Ptr.obj (n + 2) 0))).size = 16 * i + 16 := by
    simp [zeros, h1, h2]
  have ho : o + 8 ≤ 16 ∧ o % 8 = 0 := by rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have ha := run_add (off := ((16 * i : Nat) : Int)) (es := 1) (i := o) hb rfl (by omega) (by simp only [fixed, hs]; push_cast; omega)
  refine ⟨_, ha, run_load hb rfl (by omega) (by simp only [fixed, hs]; show _ + ((8 : Nat) : Int) ≤ _; push_cast; omega)
    (.inr ⟨by show (_ : Int).toNat % 8 = 0; omega, by dsimp only [fixed]; decide⟩) ?_⟩
  have hn : ((((16 * i : Nat) : Int)) + (o : Int) * (1 : Nat)).toNat = 16 * i + o := by omega
  show CVal.decode ((zeros (16 * i) ++ (CVal.encode (Ptr.obj (n + 1) 0) ++ CVal.encode (Ptr.obj (n + 2) 0))).extract _ (_ + 8)) = _
  rw [hn, Array.extract_append, Array.extract_append]
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : (zeros (16 * i)).extract (16 * i + 0) (16 * i + 0 + 8) = #[] := by simp [zeros]
    rw [this]
    have e1 : 16 * i + 0 - (zeros (16 * i)).size = 0 := by simp [zeros]
    have e2 : 16 * i + 0 + 8 - (zeros (16 * i)).size = (CVal.encode (Ptr.obj (n + 1) 0)).size := by simp [zeros, h1]
    rw [e1, e2]
    simpa using Loop.decode_encode_obj (n + 1) 0
  · have : (zeros (16 * i)).extract (16 * i + 8) (16 * i + 8 + 8) = #[] := by simp [zeros]
    rw [this]
    have e1 : 16 * i + 8 - (zeros (16 * i)).size = 8 := by simp [zeros]
    have e2 : 16 * i + 8 + 8 - (zeros (16 * i)).size = 16 := by simp [zeros]; omega
    rw [e1, e2, h1]
    have e3 : (CVal.encode (Ptr.obj (n + 1) 0)).extract 8 16 = #[] := by simp [h1]
    have e4 : (CVal.encode (Ptr.obj (n + 2) 0)).extract (8 - 8) (16 - 8) = CVal.encode (Ptr.obj (n + 2) 0) := by
      have : 16 - 8 = (CVal.encode (Ptr.obj (n + 2) 0)).size := by rw [h2]
      rw [this]; simp
    rw [e3, e4]
    simpa using Loop.decode_encode_obj (n + 2) 0

theorem dict_get : Contract.avDictGet IsDict IsEntry dictGet := by
  intro m q d k sk t i hd _ _ ht
  have hi : after t = i := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨j, rfl, b, rfl⟩
    · rfl
    · simp only [after]; omega
  have h : ∃ d, IsDict q d := ⟨d, hd⟩
  have hc : h.choose = d := h.choose_spec.unique hd
  show ∃ r m', dictGet q k t 2 m = _ ∧ _
  unfold dictGet
  rw [dif_pos h, hc, hi]
  rcases Nat.lt_or_ge i d.elems.val.length with hl | hl
  · rw [List.getElem?_eq_getElem hl]
    refine ⟨_, _, rfl, more_grew ?_, fun h => absurd h (by omega), fun _ => ⟨nofun, ⟨_, rfl⟩, _, _,
      entry_ptr (.inl ⟨rfl, rfl⟩), entry_ptr (.inr ⟨rfl, rfl⟩), more_text (j := 1) rfl rfl (by simp [fixed, Tree.deref_val]), more_text (j := 2) rfl rfl (by simp [fixed, Tree.deref_val])⟩⟩
    intro blk hb
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · rw [List.getElem?_eq_none hl]
    exact ⟨_, _, rfl, grew_refl m, fun _ => rfl, fun h => absurd h (by omega)⟩

/-! ## The world -/

/-- The world's names: any pointer that reads back as itself. -/
def named (p : Ptr) (_ : Aeneas.Std.U64) : Prop := p ≠ .null ∧ KeptPtr p

def noCalls : Host.Callbacks := ⟨.null, .null, .null, .null, .null, .null⟩

/-- An open context: no class, not seekable. -/
def live (_ : Unit) (_ : avio.AvioContext) (c : Bool) (s : I32) : Prop := c = false ∧ s = 0

def text (l : List Aeneas.Std.U8) (h : l.length < 2 ^ 12) : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 := ⟨.from l (by scalar_tac)⟩

/-- The byte the network gives, again and again. -/
def oneByte (s : Aeneas.Std.Slice Aeneas.Std.U8) : Aeneas.Std.Slice Aeneas.Std.U8 := .from (s.val.setSlice! 0 [120#u8]) (by
  have := s.property; simpa using this)

/-- What the port asks of the world. Files are not there, a network stream opens and gives the byte `x` for ever. -/
def host1 : host.Host Unit where
  mp_msg _ _ _ _ _ := .ok ()
  mp_log_new _ l _ := .ok (l, ())
  mp_msg_set_max_level _ l _ := .ok ((), l)
  mp_null_log _ := .ok (⟨true, .new _, .new _, 0#i32⟩, ())
  mp_cancel_test _ _ := .ok (false, ())
  mp_cancel_new _ := .ok (aCancel, ())
  mp_cancel_new_child _ _ _ := .ok (aCancel, ())
  mp_cancel_set_parent _ _ _ := .ok ()
  mp_cancel_get_fd _ _ := .ok ((-1)#i32, ())
  mp_cancel_wait _ _ _ := .ok (false, ())
  global_log _ _ := .ok (⟨false, .new _, .new _, 0#i32⟩, ())
  get_stream_opts _ _ := .ok (⟨131072#i64, false⟩, ())
  get_access_references _ _ := .ok (false, ())
  get_meta_cp _ _ := .ok (.new _, ())
  get_network_opts _ _ := .ok (netOpts, ())
  get_stream_lavf_avopts _ _ := .ok (.new _, ())
  mp_get_user_path _ _ _ := .ok (http, ())
  mp_streamcb_lookup _ _ _ := .ok (none, ())
  open_ro_fn _ _ _ := .ok (((-1)#i32, ⟨0#u64, false, false, false, false, false⟩), ())
  read_fn _ _ s := .ok ((-1)#i64, (), s)
  seek_fn _ _ _ := .ok ((-1)#i64, ())
  size_fn _ _ := .ok ((-1)#i64, ())
  close_fn _ _ := .ok ()
  «open» _ _ _ _ := .ok (((-1)#i32, 2#i32), ())
  read _ _ s _ := .ok ((-1)#i32, (), s)
  write _ _ _ _ := .ok ((-1)#i32, ())
  lseek_set _ _ _ := .ok ((-1)#i64, ())
  lseek_end _ _ := .ok ((-1)#i64, ())
  close _ _ := .ok ()
  fstat _ _ := .ok ((false, 0#u32, 0#i64), ())
  fcntl_getfd _ _ := .ok ((-1)#i32, ())
  fcntl_getfl _ _ := .ok ((-1)#i32, ())
  fcntl_setfl _ _ _ := .ok ()
  poll_in _ _ _ := .ok (false, ())
  fstatfs_type _ _ := .ok ((false, 0#i64), ())
  getenv _ _ := .ok (none, ())
  mp_strerror _ _ := .ok (http, ())
  mp_get_lavf_protocols _ := .ok (⟨.from [http] (by scalar_tac)⟩, ())
  mp_get_lavf_demuxers _ := .ok (⟨.from [http] (by scalar_tac)⟩, ())
  avio_open2 _ _ _ _ d := .ok ((0#i32, some ⟨2#u64⟩), (), d)
  avio_read_partial _ _ s n := if 0 < n.val then .ok (1#i32, (), oneByte s) else .ok (0#i32, (), s)
  avio_write _ _ _ _ := .ok ()
  avio_flush _ _ := .ok ()
  avio_error _ _ := .ok (0#i32, ())
  avio_seek _ _ _ _ := .ok ((-1)#i64, ())
  avio_size _ _ := .ok ((-1)#i64, ())
  avio_close _ _ := .ok (0#i32, ())
  avio_seek_time _ _ _ _ _ := .ok ((-1)#i64, ())
  avio_has_av_class _ _ := .ok (false, ())
  av_opt_get _ _ _ := .ok (none, ())
  av_opt_set _ _ _ _ := .ok ((-1)#i32, ())
  avio_seekable _ _ := .ok (0#i32, ())
  avio_has_read_seek _ _ := .ok (false, ())
  avio_protocol_name _ _ := .ok (none, ())
  double_gt_zero _ b := .ok (gtZero b, ())
  double_micros _ b := .ok (micros b, ())
  talloc_free _ _ := .ok ()

/-! ### The same functions in C -/

def neg1 {w : Nat} : SInt w := SInt.ofInt w (-1)

/-- A block that is none of talloc's, for a string or a context of the world's. -/
def ctx0 : Block := { data := zeros 208, align := 16, kind := .static, readonly := true }

open Classical in
@[implemented_by Run.flush] def cFlush (c : Ptr) : M Unit := fun m => if FieldIs m c 84 I32 0 then .ok ((), m) else .error (.ub "no context")

def cFree : Ptr → M Unit
  | .fn _ => pure ()
  | .addr _ => pure ()
  | p => Libc.free p

def cAvioClose : Ptr → M I32
  | .obj b _ => fun m => .ok (0, dropped m b)
  | _ => ub "no context"

def cAvioOpen (pp _ : Ptr) (_ : I32) (_ _ : Ptr) : M I32 := fun m =>
  match pp with
  | .obj b o => .ok (0, wr (more m [ctx0]) b o (CVal.encode (Ptr.obj m.blocks.size 0)))
  | _ => .error (.ub "no place")

def cReadPartial (_ buf : Ptr) (n : I32) : M I32 := fun m =>
  if 0 < SInt.toInt n then
    match buf with
    | .obj b o => .ok (1, wr m b o ([120#u8].map byte).toArray)
    | _ => .error (.ub "no buffer")
  else .ok (0, m)

def cStrerror (buf : Ptr) (_ : U64) (_ : I32) : M Ptr := fun m =>
  match buf with
  | .obj b o => .ok (buf, wr m b o ((http.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray)
  | _ => .error (.ub "no buffer")

/-- `open` fails with ENOENT, and `errno` lies in the last block there is. -/
def cOpen (_ : Ptr) (_ : I32) (_ : List VArg) : M I32 := fun m => .ok (neg1, more m [fixed (CVal.encode (2 : I32))])
def cErrno : M Ptr := fun m => .ok (.obj (m.blocks.size - 1) 0, m)

def cConfig (ctx _ conf : Ptr) : M Ptr :=
  if conf = Stream.Statics.g_stream_conf then adds fun _ => [heap (parentOf ctx) optsD]
  else if conf = Stream.Statics.x_demux_conf then adds fun _ => [heap (parentOf ctx) (zeros 73)]
  else if conf = Stream.Statics.g_mp_network_conf then adds fun _ => [heap (parentOf ctx) (zeros 88)]
  else if conf = Stream.Statics.g_stream_lavf_conf then adds fun _ => [heap (parentOf ctx) (zeros 8)]
  else ub "no such options"

def cLogNew (ctx _ _ : Ptr) : M Ptr := adds fun _ => [heap (parentOf ctx) #[]]
def cUserPath (ctx _ _ : Ptr) : M Ptr := adds fun _ => [heap (parentOf ctx) ((http.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray]

section
instance : Misc.Ext.strncasecmp := ⟨ncasecmp⟩
instance : Stream.Ext.«long(*)(void*,char*,unsigned_long)» := ⟨fun _ _ _ _ => pure neg1⟩
instance : Stream.Ext.«long(*)(void*,long)» := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.«long(*)(void*)» := ⟨fun _ _ => pure neg1⟩
instance : Stream.Ext.«void(*)(void*)» := ⟨fun _ _ => pure ()⟩
instance : Stream.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)» := ⟨fun _ _ _ _ => pure neg1⟩
instance : Stream.Ext.fstat := ⟨fun _ _ => pure neg1⟩
instance : Stream.Ext.mp_cancel_get_fd := ⟨fun _ => pure neg1⟩
instance : Stream.Ext.mp_cancel_wait := ⟨fun _ _ => pure false⟩
instance : Stream.Ext.mp_cancel_test := ⟨fun _ => pure false⟩
instance : Stream.Ext.mp_msg := ⟨fun _ _ _ _ => pure ()⟩
instance : Stream.Ext.poll := ⟨fun _ _ _ => pure 0⟩
instance : Stream.Ext.read := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.lseek := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.write := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.avio_read_partial := ⟨cReadPartial⟩
instance : Stream.Ext.avio_seek := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.avio_size := ⟨fun _ => pure neg1⟩
instance : Stream.Ext.avio_write := ⟨fun _ _ _ => pure ()⟩
instance : Stream.Ext.avio_flush := ⟨cFlush⟩
instance : Stream.Ext.av_aes_crypt := ⟨fun _ _ _ _ _ _ => ub "not covered"⟩
instance : Stream.Ext.av_aes_alloc := ⟨pure (.fn "a cipher")⟩
instance : Stream.Ext.av_aes_init := ⟨fun _ _ _ _ => ub "not covered"⟩
instance : Stream.Ext.av_dict_free := ⟨dictFree⟩
instance : Stream.Ext.av_dict_get := ⟨dictGet⟩
instance : Stream.Ext.av_dict_set := ⟨dictSet⟩
instance : Stream.Ext.av_free := ⟨cFree⟩
instance : Stream.Ext.av_opt_get := ⟨fun _ _ _ _ => pure neg1⟩
instance : Stream.Ext.avio_open2 := ⟨cAvioOpen⟩
instance : Stream.Ext.avio_close := ⟨cAvioClose⟩
instance : Stream.Ext.close := ⟨fun _ => pure 0⟩
set_option linter.internalConstructors false in
instance : Stream.Ext.«__errno_location» := ⟨cErrno⟩
instance : Stream.Ext.fcntl := ⟨fun _ _ _ => pure neg1⟩
instance : Stream.Ext.fstatfs := ⟨fun _ _ => pure neg1⟩
instance : Stream.Ext.getenv := ⟨fun _ => pure .null⟩
instance : Stream.Ext.m_option_parse := ⟨fun _ _ _ _ _ => ub "not covered"⟩
instance : Stream.Ext.mp_cancel_new := ⟨fun _ => pure cancelAt⟩
instance : Stream.Ext.mp_cancel_set_cb := ⟨fun _ _ _ => pure ()⟩
instance : Stream.Ext.mp_cancel_set_parent := ⟨fun _ _ => pure ()⟩
instance : Stream.Ext.mp_get_config_group := ⟨cConfig⟩
instance : Stream.Ext.mp_get_user_path := ⟨cUserPath⟩
instance : Stream.Ext.mp_get_lavf_demuxers := ⟨adds nameList⟩
instance : Stream.Ext.mp_get_lavf_protocols := ⟨adds nameList⟩
instance : Stream.Ext.mp_log_new := ⟨cLogNew⟩
instance : Stream.Ext.mp_msg_set_max_level := ⟨fun _ _ => pure ()⟩
instance : Stream.Ext.mp_strerror_buf := ⟨cStrerror⟩
instance : Stream.Ext.mp_streamcb_lookup := ⟨fun _ _ _ _ => pure false⟩
instance : Stream.Ext.«open» := ⟨cOpen⟩
instance : Stream.Ext.snprintf := ⟨fun _ _ _ _ => ub "not covered"⟩
instance : Stream.Ext.strncasecmp := ⟨ncasecmp⟩
instance : Stream.Ext.strstr := ⟨strstr⟩
instance : Stream.Ext.strtol := ⟨fun _ _ _ => ub "not covered"⟩
instance : Stream.Ext.ta_asprintf := ⟨asprintf⟩
instance : Stream.Ext.ta_talloc_asprintf_append := ⟨append⟩
instance : Stream.Ext.ta_talloc_asprintf_append_buffer := ⟨append⟩
end

/-! ### The contracts of the calls that need more than a line -/

theorem i32_val (a : Achates.I32) : (Equiv.i32 a).val = SInt.toInt a := rfl

theorem region_nil {m : Mem} {p : Ptr} {n al : Nat} (h : Host.Writable m p n al) : Region m p [] := by
  obtain ⟨b, o, rfl, h⟩ := h
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    exact ⟨b, o, blk, rfl, hb, h.1, h.2.1, by simp; omega, fun i hi => absurd hi (by simp)⟩
  · exact h.elim

theorem region_put {m : Mem} {b : Nat} {o : Int} {n : Nat} {l : List Aeneas.Std.U8} (h : AccessOk m b o n 1 true) (hl : l.length ≤ n) :
    Region (wr m b o (l.map byte).toArray) (.obj b o) l := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    refine ⟨b, o, { blk with data := write blk.data o.toNat (l.map byte).toArray }, rfl, ?_, h.1, h.2.1, ?_, fun i hi => ?_⟩
    · rw [wr_getElem?]; simp [h.2.1, hb]
    · simp only [Loop.size_write]; have := h.2.2.1; omega
    · simp only [Loop.write_get]
      have := h.2.2.1
      rw [if_pos (by simp; omega)]
      simp [hi]
  · exact h.elim

theorem dropped_freed {m : Mem} {c : Nat} (h : CtxAt m c) : Freed m (dropped m c) [c] := by
  refine ⟨by simp [dropped], fun i hi hn => ?_, fun i blk hb hi => ?_⟩
  · have : c ≠ i := fun e => hn c (by simp) (e ▸ InTree.root)
    simp [dropped, Array.getElem?_modify, this]
  · rcases hi with hi | ⟨r, hr, hi⟩
    · have := (Array.getElem?_eq_some_iff.mp hb).1
      simp [dropped] at this
      omega
    · obtain rfl := List.mem_singleton.mp hr
      obtain rfl := h.alone hi
      obtain ⟨⟨b0, h0, -⟩, -⟩ := h
      simp only [dropped, Array.getElem?_modify, if_true, h0, Option.map_some, Option.some.injEq] at hb
      rw [← hb]

/-- Memory that only grew by blocks of the world's, and one store. -/
theorem grewIn_wr {m : Mem} {bs : List Block} {b : Nat} {o : Int} {v : Array MByte} {rs : List (Ptr × Nat)} (hb : b < m.blocks.size)
    (hw : ∀ blk ∈ bs, WorldBlock blk ∧ blk.parent = none) (hc : Covers rs b o v.size) : WorldGrewIn m (wr (more m bs) b o v) rs := by
  have hu : UnchangedIn m (wr m b o v) rs := unchangedIn_wr_of (unchangedIn_refl _ _) hc
  have key : ∀ i : Nat, (wr (more m bs) b o v).blocks[i]? = if i < m.blocks.size then (wr m b o v).blocks[i]? else (more m bs).blocks[i]? := by
    intro i
    by_cases hi : i < m.blocks.size
    · rw [if_pos hi, wr_getElem?, wr_getElem?, more_old hi, Array.getElem?_eq_getElem hi]
    · rw [if_neg hi, wr_getElem?, if_neg (by omega)]
  refine ⟨by rw [wr_size, more_size]; omega, fun i hi => ?_, fun i blk hi hx _ => ?_⟩
  · rw [key, if_pos hi]
    exact hu.2.1 i hi
  · rw [key, if_neg (by omega)] at hx
    exact hw _ (more_at hi hx)

theorem open_ok : Host.avioOpen2 IsDict (Ptr.fn "Stream.Stream_lavf_c.interrupt_cb") live named cAvioOpen host1.avio_open2 := by
  intro m h pp url s flags cb st c vc dp d hw _ _ _ _ _ hd ho
  obtain ⟨b, o, rfl, hac⟩ := hw
  obtain ⟨b', o', q, rfl, hac', hq, hdq⟩ := hd
  have hne : b ≠ b' := ho b o b' o' rfl rfl
  have hlt : b < m.blocks.size := accessOk_lt hac
  have hlt' : b' < m.blocks.size := accessOk_lt hac'
  have h8 := Loop.size_encode_ptr (Ptr.obj m.blocks.size 0)
  have hold : (wr (more m [ctx0]) b o (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[b']? = m.blocks[b']? := by
    rw [wr_getElem?, if_neg (by omega), more_old hlt', Array.getElem?_eq_getElem hlt']
  have hnew : (wr (more m [ctx0]) b o (CVal.encode (Ptr.obj m.blocks.size 0))).blocks[m.blocks.size]? = (more m [ctx0]).blocks[m.blocks.size]? := by
    rw [wr_getElem?, if_neg (by omega)]
  have hz : ∀ {α : Type} [CVal α] {x : α} {k : Nat}, k + CVal.size α ≤ 208 → (CVal.align α ≤ 1 ∨ k % CVal.align α = 0 ∧ 16 % CVal.align α = 0) →
      CVal.decode ((zeros 208).extract k (k + CVal.size α)) = .ok x → FieldIs (wr (more m [ctx0]) b o (CVal.encode (Ptr.obj m.blocks.size 0))) (.obj m.blocks.size 0) k α x :=
    fun h1 h2 h3 => fieldIs_on hnew (more_field (j := 0) rfl rfl (by simpa [ctx0, zeros] using h1) h2 h3)
  refine gives (a := 0) (m' := wr (more m [ctx0]) b o (CVal.encode (Ptr.obj m.blocks.size 0))) rfl rfl
    ⟨rfl, grewIn_wr hlt (fun blk hb => ?_) (show Covers ((.obj b o, 8) :: _) b o _ from .inl ⟨rfl, Int.le_refl _, by rw [h8]⟩),
      ⟨b', o', q, rfl, accessOk_on hold hac', fieldIs_on hold hq, hdq⟩, by decide, m.blocks.size, .null, 0, Nat.le_refl _,
      put_field (accessOk_on (more_old hlt |>.trans (Array.getElem?_eq_getElem hlt).symm) hac) rfl h8 rfl (Loop.decode_encode_obj _ _),
      ⟨nofun, Loop.decode_encode_obj _ _⟩, hz (k := 0) (by decide) (by decide) rfl, hz (k := 144) (by decide) (by decide) rfl, rfl, rfl⟩
  obtain rfl := List.mem_singleton.mp hb
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

theorem close_ok : Host.avioClose named cAvioClose host1.avio_close := by
  intro m h c k _ hc
  exact gives (a := 0) (m' := dropped m c) rfl rfl ⟨dropped_freed hc, rfl⟩

theorem partial_ok : Host.avioReadPartial named cReadPartial host1.avio_read_partial := by
  intro m h c k buf s len _ hw h0 h1 _
  obtain ⟨b, o, rfl, hac⟩ := hw
  by_cases hl : 0 < SInt.toInt len
  · have hp : 0 < (i32 len).val := by rw [i32_val]; exact hl
    have hne : s.val ≠ [] := by
      intro e
      have : s.length = 0 := by simp [Aeneas.Std.Slice.length, e]
      omega
    refine gives (a := 1) (m' := wr m b o ([120#u8].map byte).toArray) (b := (1#i32, (), oneByte s))
      (by show cReadPartial c (.obj b o) len m = _; simp only [cReadPartial, if_pos hl]) (by simp only [host1, if_pos hp])
      ⟨rfl, m, unchangedIn_refl _ _, by show (1 : Int) ≤ _; omega, by simp [oneByte], ?_, ?_, ?_⟩
    · exact unchangedIn_wr_of (unchangedIn_refl _ _) (.inl ⟨rfl, Int.le_refl _, Int.le_refl _⟩)
    · have : (oneByte s).val.take (SInt.toInt (1 : I32)).toNat = [120#u8] := by
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
        show (oneByte s).val.take 1 = _
        rw [show (oneByte s).val = s.val.setSlice! 0 [120#u8] from Aeneas.Std.Slice.from_val _ _, hx]; simp [List.setSlice!]
      rw [this]
      exact region_put (n := (SInt.toInt len).toNat) hac (by simp; omega)
    · obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
      show (oneByte s).val.drop 1 = s.val.drop 1
      rw [show (oneByte s).val = s.val.setSlice! 0 [120#u8] from Aeneas.Std.Slice.from_val _ _, hx]; simp [List.setSlice!]
  · have hp : ¬ 0 < (i32 len).val := by rw [i32_val]; exact hl
    exact gives (a := 0) (m' := m) (b := (0#i32, (), s)) (by show cReadPartial c (.obj b o) len m = _; simp only [cReadPartial, if_neg hl])
      (by simp only [host1, if_neg hp])
      ⟨rfl, m, unchangedIn_refl _ _, h0, rfl, unchangedIn_refl _ _, region_nil ⟨b, o, rfl, hac⟩, rfl⟩

theorem strerror_ok : Host.strerrorBuf cStrerror host1.mp_strerror := by
  intro m h buf e hw
  obtain ⟨b, o, rfl, hac⟩ := hw
  exact gives (a := .obj b o) (m' := wr m b o ((http.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray) rfl rfl
    ⟨unchangedIn_wr_of (unchangedIn_refl _ _) (.inl ⟨rfl, Int.le_refl _, by show o + (5 : Int) ≤ o + 80; omega⟩), rfl,
      region_put hac (by decide)⟩

theorem openPath_ok : Host.openPath cErrno cOpen host1.open := by
  intro m h p s flags mode _
  refine gives (a := neg1) (m' := more m [fixed (CVal.encode (2 : I32))]) rfl rfl ⟨more_grew fun blk hb => ?_, rfl, fun _ => ⟨2, rfl, m.blocks.size, fixed (CVal.encode (2 : I32)), more_new 0, rfl, ⟨rfl, rfl, rfl⟩, fun M hs hM => ⟨?_, ?_⟩⟩⟩
  · obtain rfl := List.mem_singleton.mp hb
    exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  · show cErrno M = _
    simp only [cErrno]
    rw [hs, more_size]
    rfl
  · exact run_load hM rfl (by omega) (by decide) (by decide) rfl

theorem flush_ok : Host.avioFlush host1.avio_error named cFlush host1.avio_flush := by
  intro m h c k _
  refine ⟨0, fun _ _ => ?_⟩
  show Agree _ (cFlush c m) _
  unfold cFlush
  split
  · rename_i hf
    exact .inl ⟨_, _, rfl, _, rfl, unchangedIn_refl _ _, 0, (), rfl, hf⟩
  · exact .inr (.inl ⟨_, rfl, trivial⟩)

theorem free_ok : Host.avFreeEither cFree := by
  constructor
  · intro m p hp
    cases p with
    | null => exact .inl ⟨m, rfl, unchanged_refl m⟩
    | obj b o => exact absurd rfl (hp b o)
    | fn _ => exact .inl ⟨m, rfl, unchanged_refl m⟩
    | addr _ => exact .inl ⟨m, rfl, unchanged_refl m⟩
  · intro m p hp
    rcases hp with rfl | ⟨b, blk, rfl, -⟩ <;> rfl

theorem http_free : NulFree http.val := by
  intro x hx
  rw [show http.val = [104#u8, 116#u8, 116#u8, 112#u8] from Aeneas.Std.Slice.from_val _ _] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

theorem list_ok : Host.strList (adds nameList) host1.mp_get_lavf_protocols := by
  intro m h hp
  exact gives (a := .obj m.blocks.size 0) (m' := more m (nameList m.blocks.size)) rfl rfl (names_made m hp)

theorem config_ok : Host.configMade Stream.Statics.g_stream_conf named cConfig host1.get_stream_opts := by
  intro m h tp gp gl _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) optsD]) rfl rfl (more_one (by decide) (opts_made tp))

theorem refs_ok : Host.referencesMade Stream.Statics.x_demux_conf named cConfig host1.get_access_references := by
  intro m h tp gp gl _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) (zeros 73)]) rfl rfl (more_one (by decide) (refs_made tp))

theorem network_ok : Host.configNetwork Stream.Statics.g_mp_network_conf named cConfig host1.get_network_opts := by
  intro m h tp gp gl _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) (zeros 88)]) rfl rfl
    ⟨more_kept, more_tree ⟨rfl, rfl, rfl, rfl⟩ (by simp), net_made m tp _⟩

theorem avopts_ok : Host.configAvopts Stream.Statics.g_stream_lavf_conf named cConfig host1.get_stream_lavf_avopts := by
  intro m h tp gp gl _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) (zeros 8)]) rfl rfl
    ⟨more_kept, more_tree ⟨rfl, rfl, rfl, rfl⟩ (by simp), rfl, .null, more_field (j := 0) rfl rfl (by sized) (by sized) rfl, .inl ⟨rfl, rfl⟩⟩

theorem log_ok : Host.logMade cLogNew host1.mp_log_new := by
  intro m h tp pl np lg s _ _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) #[]]) rfl rfl
    (more_one (n := 0) (Nat.le_refl _) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c hc => absurd hc (by simp)⟩)

theorem path_ok : Host.userPath named cUserPath host1.mp_get_user_path := by
  intro m h tp gp p gl s _ _ _ _
  exact gives (a := .obj m.blocks.size 0) (m' := more m [heap (parentOf tp) ((http.val ++ [(⟨0⟩ : Aeneas.Std.U8)]).map byte).toArray]) rfl rfl
    ⟨more_kept, more_tree ⟨rfl, rfl, rfl, rfl⟩ (by simp), m.blocks.size, 0, rfl, Nat.le_refl _, more_text (j := 0) rfl rfl rfl, http_free⟩

end Equiv.OneWorld
