import AchatesCheck.Harness
import AchatesCheck.Models
/-!
What a check driver needs to build a live mpv `struct stream` from one test
input and to print what a call left of it. The generated driver knows the
record's layout and names the members by offset; the C harness does the same
steps by member name.

A stream is a zeroed talloc object, as `stream_create_instance` makes one.
Its ring buffer is a talloc child, as `stream_resize_buffer` makes it, and
its `log` is mpv's log that prints nothing.
-/
namespace AchatesCheck

open Achates

def fieldAt (s : Ptr) (off : Nat) : H Ptr := (Ptr.add s 1 off : M Ptr)

/-- A zeroed talloc object of `size` bytes, as `talloc_zero` makes one, and
an input: pointers into it are printed relative to it. -/
def object (size : Nat) (parent : Ptr := .null) : H Ptr := do
  let s ← (Talloc.ta_zalloc_size parent (UInt.ofNat 64 size) : M Ptr)
  let .obj b _ := s | bad "allocation did not return an object"
  modify fun st => { st with inputs := st.inputs.push b }
  pure s

/-- Remembers how the stream `s` was opened and the `priv` it then had. -/
def opened (s : Ptr) (privOff : Nat) (kind : String) : H Unit := do
  let p ← (Mem.load Ptr (← fieldAt s privOff) : M Ptr)
  modify fun st => { st with streams := st.streams.push (s, kind, p) }

def setVal {α : Type} [CVal α] (s : Ptr) (off : Nat) (v : α) : H Unit := do
  (Mem.store (← fieldAt s off) v : M Unit)

def setBits (s : Ptr) (off shift width : Nat) : H Unit := do
  let v ← natTok
  discard (Mem.storeBits (← fieldAt s off) shift width v : M Nat)

/-- A byte buffer the object `s` owns: `N` for none, `H<hex>` for a talloc
child of `s` holding those bytes. -/
def setOwned (s : Ptr) (off : Nat) : H Unit := do
  let (p, _) ← buffer true false
  (Talloc.ta_set_parent p s : M Unit)
  setVal s off p

/-- Whether the object at `p` still exists. -/
def alive (p : Ptr) : H Bool := do
  match p with
  | .obj b _ => pure (((← getThe Mem).blocks[b]?.map (·.live)).getD false)
  | _ => pure false

def obsVal (α : Type) [CVal α] [ToString α] (s : Ptr) (off : Nat) : H String := observe do
  pure (toString (← (Mem.load α (← fieldAt s off) : M α)))

def obsBits (s : Ptr) (off shift width : Nat) : H String := observe do
  pure (toString (← (Mem.loadBits (← fieldAt s off) shift width : M Nat)))

def obsStr (s : Ptr) (off : Nat) : H String := observe do
  obsCStr (← (Mem.load Ptr (← fieldAt s off) : M Ptr))

/-- A pointer to a function: whether it is null. The C side cannot name a
function of another file. -/
def obsFn (s : Ptr) (off : Nat) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  pure (if p == .null then "null" else "fn")

/-- A callback the harness set to the file's function `was`: `wired` while it
still holds it. The C side compares with the function it names. -/
def obsWired (s : Ptr) (off : Nat) (was : Ptr) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  pure (if p == was then "wired" else if p == .null then "null" else "fn")

/-- A pointer member the harness set to `was`: whether it still holds that. -/
def obsFixed (s : Ptr) (off : Nat) (was : Ptr) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  if p == was then pure "same" else obsPtr p

/-- A buffer the object owns: every byte of the talloc allocation it is. -/
def obsOwned (s : Ptr) (off : Nat) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  match p with
  | .null => pure "null"
  | .obj b 0 =>
    match (← getThe Mem).blocks[b]? with
    | some blk =>
      if blk.live ∧ blk.kind == .talloc then pure s!"buf:{← (liftExcept (hexOf blk.data) : M String)}"
      else pure "other"
    | none => pure "other"
  | _ => pure "other"

/-- The `priv` of a stream: for one `stream_bstr_open2` opened and whose
`priv` is still the one it made, the `bstr` there; else where it points. -/
def obsPriv (s : Ptr) (off : Nat) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  match (← get).streams.find? (·.1 == s) with
  | some (_, "B", was) =>
    if p == was then obsBstr (← (Mem.loadAgg p 16 8 : M Agg)) else obsPtr p
  | _ => obsPtr p

/-- The `priv` of a stream of a file with its own record of `size` bytes:
while it is the generated one, the record, as `f` prints it; a talloc object
of that size that the call put there, `new` and the record; else where it
points. -/
def obsPrivAs (s : Ptr) (off size align : Nat) (f : Agg → H String) : H String := observe do
  let p ← (Mem.load Ptr (← fieldAt s off) : M Ptr)
  let given := match (← get).streams.find? (·.1 == s) with
    | some (_, "P", was) => p == was
    | _ => false
  if given then return (← f (← (Mem.loadAgg p size align : M Agg)))
  match p with
  | .obj b 0 =>
    match (← getThe Mem).blocks[b]? with
    | some blk =>
      if blk.live ∧ blk.kind == .talloc ∧ blk.data.size == size then
        pure s!"new{← f (← (Mem.loadAgg p size align : M Agg))}"
      else obsPtr p
    | none => obsPtr p
  | _ => obsPtr p

/-- An array of pointers without a terminator: `N` for a null pointer,
`L<k>` followed by `k` elements. The elements are made first, then the
array, an input whose bytes are not reported. -/
def ptrList (elem : H Ptr) : H Ptr := do
  let t ← tok
  if t == "N" then return .null
  match t.toList with
  | 'L' :: k =>
    let some n := (String.ofList k).toNat? | bad s!"`{t}` is not a list"
    let mut ps : Array Ptr := #[]
    for _ in List.range n do
      ps := ps.push (← elem)
    let p ← newInput .malloc (ps.foldl (init := #[]) fun acc p => acc ++ CVal.encode p) 16 false
    modify fun s => { s with lists := s.lists.push (p, n) }
    pure p
  | _ => bad s!"`{t}` is not a list"

/-- The elements of an array `ptrList` made, as `elem` prints each. -/
def obsList (v : Ptr) (elem : Ptr → H String) : H String := observe do
  match (← get).lists.find? (·.1 == v) with
  | none => obsPtr v
  | some (_, n) =>
    let mut out := "["
    for i in List.range n do
      out := out ++ (← elem (← (Mem.load Ptr (← (Ptr.add v 8 i : M Ptr)) : M Ptr))) ++ ","
    pure (out ++ "]")

end AchatesCheck
