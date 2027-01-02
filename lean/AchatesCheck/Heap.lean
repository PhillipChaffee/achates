import AchatesCheck.Stream
/-!
What a check driver needs to build a graph of records from one test input
and to print what a call left of it. The generated driver gives the records
as a table of members; the C harness works from the same table, written in C.

A record is a zeroed talloc object, a talloc child of the record that owns
it, as mpv makes its own. Records are numbered in the order the input makes
them, and a pointer to one is printed by that number, so a graph with
cycles (`entry->pl->entries[0] == entry`) is printed once per record.
Records the call made are numbered when the printing first meets them.
-/
namespace AchatesCheck

open Achates

/-- The elements of an array a member points to. -/
inductive Elem where
  /-- Pointers to record `r`. -/
  | obj (r : Nat)
  /-- Strings. -/
  | str
  /-- Records `r`, one after the other. -/
  | value (r : Nat)
  | byte

/-- What the check does with a member. -/
inductive Role where
  | bool
  | int (signed : Bool) (bits : Nat)
  /-- The length of a list, which reading the list stores. -/
  | count (signed : Bool) (bits : Nat)
  | f32
  | f64
  | bits (shift width : Nat)
  /-- A fixed array of bytes. -/
  | bytes (n : Nat)
  | bstr
  | str
  /-- An array of strings that a null pointer ends. -/
  | words
  | obj (r : Nat)
  /-- An array whose length is the integer of `bits` bits at `count`. With
  `ring`, the offsets of the index of its first element in use and of how
  many are, only those are looked at after the call. -/
  | list (e : Elem) (count bits : Nat) (ring : Option (Nat × Nat))
  /-- A `pthread_mutex_t`: unlocked before the call. -/
  | lock
  /-- A pointer the check has no value for: null before the call. -/
  | null

structure Member where
  off : Nat
  role : Role

structure Rec where
  size : Nat
  members : Array Member

abbrev Heap := Array Rec

/-- A zeroed talloc object of record `r`, numbered. -/
def heapObject (r size : Nat) (parent : Ptr) : H Ptr := do
  let p ← object size parent
  modify fun s => { s with objs := s.objs.push p, recs := s.recs.push r }
  pure p

/-- A talloc child of `owner` holding the bytes of the next token, with a
terminating zero when `nul`, and how many there are; `N` is null. It is no
input: what still points to it reports its bytes. -/
def heapBytes (owner : Ptr) (nul : Bool) : H (Ptr × Nat) := do
  let t ← tok
  if t == "N" then return (.null, 0)
  let some bs := (match t.toList with
    | 'H' :: hex => hexBytes hex []
    | _ => none) | bad s!"`{t}` is not a buffer"
  let all := if nul then bs ++ [0] else bs
  let p ← (Talloc.ta_alloc_size owner (UInt.ofNat 64 all.length) : M Ptr)
  (Mem.storeBytes p (all.toArray.map .byte) : M Unit)
  pure (p, bs.length)

/-- The number after the letter `c` in the next token, or none for `N`. -/
def countTok (c : Char) : H (Option Nat) := do
  let t ← tok
  if t == "N" then return none
  match t.toList with
  | c' :: k =>
    let some n := (String.ofList k).toNat? | bad s!"`{t}` has no number"
    if c' != c then bad s!"`{t}` does not start with {c}"
    pure (some n)
  | [] => bad "empty token"

def elemSize (h : Heap) : Elem → Nat
  | .obj _ | .str => 8
  | .value r => (h[r]?.map (·.size)).getD 0
  | .byte => 1

mutual

/-- A pointer to record `r`: `N` for null, `@<k>` for the record of that
number, `P` and the members for a new one under `parent`, and `V<k>` for a
record `k` that is made first, followed by the pointer. -/
partial def readObj (h : Heap) (r : Nat) (parent : Ptr) : H Ptr := do
  let t ← tok
  match t.toList with
  | ['N'] => pure .null
  | ['P'] =>
    let some rc := h[r]? | bad s!"no record {r}"
    let p ← heapObject r rc.size parent
    readRec h rc p p
    pure p
  | 'V' :: k =>
    let some host := (String.ofList k).toNat? | bad s!"`{t}` names no record"
    discard <| readObj h host .null
    readObj h r parent
  | '@' :: k =>
    let some p := (String.ofList k).toNat?.bind ((← get).objs[·]?) | bad s!"`{t}` is no object"
    pure p
  | _ => bad s!"`{t}` is not a pointer to a record"

/-- The members of the record at `p`, which lies in the object `owner`. -/
partial def readRec (h : Heap) (rc : Rec) (p owner : Ptr) : H Unit := do
  for m in rc.members do
    readMember h m.role p m.off owner

partial def readMember (h : Heap) (role : Role) (p : Ptr) (off : Nat) (owner : Ptr) :
    H Unit := do
  match role with
  | .bool => setVal p off (← bool)
  | .int true w => setVal p off (← sint w)
  | .int false w => setVal p off (← uint w)
  | .f32 => setVal p off (← f32)
  | .f64 => setVal p off (← f64)
  | .bits shift width => setBits p off shift width
  | .bytes n =>
    let t ← tok
    let some bs := (match t.toList with
      | 'H' :: hex => hexBytes hex []
      | _ => none) | bad s!"`{t}` is not a byte array"
    if bs.length != n then bad s!"{bs.length} bytes for an array of {n}"
    (Mem.storeBytes (← fieldAt p off) (bs.toArray.map .byte) : M Unit)
  | .bstr =>
    let (b, n) ← heapBytes owner false
    setVal p off b
    setVal p (off + 8) (UInt.ofNat 64 n)
  | .str => setVal p off (← heapBytes owner true).1
  | .words =>
    let some n ← countTok 'L' | return
    let a ← (Talloc.ta_zalloc_size owner (UInt.ofNat 64 ((n + 1) * 8)) : M Ptr)
    setVal p off a
    for i in List.range n do
      setVal a (i * 8) (← heapBytes owner true).1
  | .obj r => setVal p off (← readObj h r owner)
  | .list e count bits _ =>
    let some n ← countTok 'L' | return
    let size := elemSize h e
    let a ← (Talloc.ta_zalloc_size owner (UInt.ofNat 64 (n * size)) : M Ptr)
    setVal p off a
    setVal p count (UInt.ofNat bits n)
    for i in List.range n do
      readElem h e a (i * size) owner
  | .count _ _ | .lock | .null => pure ()

partial def readElem (h : Heap) (e : Elem) (a : Ptr) (off : Nat) (owner : Ptr) : H Unit := do
  match e with
  | .obj r => setVal a off (← readObj h r owner)
  | .str => setVal a off (← heapBytes owner true).1
  | .value r =>
    let some rc := h[r]? | bad s!"no record {r}"
    readRec h rc (← fieldAt a off) owner
  | .byte => setVal a off (← uint 8)

end

/-- An array an argument points to: `N`, or `L<n>` and its elements. It is
an object of its own, and owns what its elements point to. -/
def readItems (h : Heap) (e : Elem) : H Ptr := do
  let some n ← countTok 'L' | return .null
  let size := elemSize h e
  let a ← object (n * size) .null
  for i in List.range n do
    readElem h e a (i * size) a
  pure a

def loadAt (α : Type) [CVal α] (p : Ptr) (off : Nat) : H α := do
  (Mem.load α (← fieldAt p off) : M α)

/-- The integer of `bits` bits at `off`, as a length. -/
def countAt (p : Ptr) (off bits : Nat) : H Nat := do
  pure (← loadAt (UInt bits) p off).toNat

/-- `view`, or `freed` when `p` points into an object whose lifetime ended. -/
def unlessFreed (p : Ptr) (view : H String) : H String := do
  match p with
  | .obj b _ =>
    if ((← getThe Mem).blocks[b]?.map (·.live)).getD true then view else pure "freed"
  | _ => view

def obsText (p : Ptr) : H String := unlessFreed p (obsCStr p)

mutual

/-- A pointer to record `r`: by number, with the contents where the printing
meets a record the call made for the first time. -/
partial def obsObj (h : Heap) (r : Nat) (p : Ptr) : H String := observe <| unlessFreed p do
  if p == .null then return "null"
  if let some k := (← get).objs.idxOf? p then return s!"o{k}"
  if let some k := (← get).seen.idxOf? p then return s!"n{k}"
  let k := (← get).seen.size
  modify fun s => { s with seen := s.seen.push p }
  let some rc := h[r]? | bad s!"no record {r}"
  pure s!"n{k}{← obsRec h rc p}"

partial def obsRec (h : Heap) (rc : Rec) (p : Ptr) : H String := do
  let mut out := "{"
  for m in rc.members do
    out := out ++ (← observe (obsMember h m.role p m.off)) ++ ","
  pure (out ++ "}")

partial def obsMember (h : Heap) (role : Role) (p : Ptr) (off : Nat) : H String := do
  match role with
  | .bool =>
    -- A byte that is no truth value, as after a `memset`, is shown as it is.
    let b := (← loadAt (UInt 8) p off).toNat
    pure (if b > 1 then s!"bool:{b}" else toString b)
  | .int true w | .count true w => pure (toString (← loadAt (SInt w) p off))
  | .int false w | .count false w => pure (toString (← loadAt (UInt w) p off))
  | .f32 => pure (obsFloat32 (← loadAt Float32 p off))
  | .f64 => pure (obsFloat (← loadAt Float p off))
  | .bits shift width => obsBits p off shift width
  | .bytes n =>
    let bs ← (Mem.loadBytes (← fieldAt p off) n : M (Array MByte))
    (liftExcept (hexOf bs) : M String)
  | .bstr =>
    let b ← (Mem.loadAgg (← fieldAt p off) 16 8 : M Agg)
    unlessFreed (← loadAt Ptr p off) (obsBstr b)
  | .str => obsText (← loadAt Ptr p off)
  | .words =>
    let a ← loadAt Ptr p off
    if a == .null then return "null"
    unlessFreed a (obsWords a 0 "[")
  | .obj r => obsObj h r (← loadAt Ptr p off)
  | .list e count bits ring =>
    let a ← loadAt Ptr p off
    if a == .null then return "null"
    unlessFreed a do
    let n ← countAt p count bits
    let (first, used, bits) ← match ring with
      | some (f, u) => do pure (← countAt p f 32, ← countAt p u 32, 32)
      | none => pure (0, n, bits)
    -- A length below zero shows no elements; the number is a member itself.
    let used := if used < 2 ^ (bits - 1) then used else 0
    let mut out := "["
    for i in [0:used] do
      let i := if ring.isSome then (first + i) % n else i
      out := out ++ (← observe (obsElem h e a i)) ++ ","
    pure (out ++ "]")
  | .lock => pure (if (← loadAt I32 p off).toInt == 0 then "unlocked" else "locked")
  | .null =>
    let v ← loadAt Ptr p off
    unlessFreed v (obsPtr v)

partial def obsElem (h : Heap) (e : Elem) (a : Ptr) (i : Nat) : H String := do
  match e with
  | .obj r => obsObj h r (← loadAt Ptr a (i * 8))
  | .str => obsText (← loadAt Ptr a (i * 8))
  | .value r =>
    let some rc := h[r]? | bad s!"no record {r}"
    obsRec h rc (← fieldAt a (i * rc.size))
  | .byte => pure (toString (← loadAt U8 a i))

partial def obsWords (a : Ptr) (i : Nat) (out : String) : H String := do
  let s ← loadAt Ptr a (i * 8)
  if s == .null then pure (out ++ "]")
  else obsWords a (i + 1) (out ++ (← obsText s) ++ ",")

end

/-- The talloc parent of an object, by its number: `-` for none, `+` for an
object the input did not make. -/
def obsParent (p : Ptr) : H String := do
  let .obj b _ := p | bad "an object that is none"
  match (← getThe Mem).blocks[b]?.bind (·.parent) with
  | none => pure "-"
  | some par =>
    match (← get).objs.idxOf? (Ptr.obj par 0) with
    | some k => pure s!"o{k}"
    | none => pure "+"

/-- Every record the input made: freed, or its talloc parent and members.
`recs` gives the record each object is of, which the reading knew. -/
def obsHeap (h : Heap) : H String := do
  let mut out := ""
  let s ← get
  for p in s.objs, r in s.recs, k in List.range s.objs.size do
    let some rc := h[r]? | bad s!"no record {r}"
    let v ← if ← alive p then
        pure s!"{← obsParent p}{← obsRec h rc p}"
      else pure "freed"
    out := out ++ s!" o{k}={v}"
  pure out

end AchatesCheck
