import AchatesCheck.Harness
import AchatesCheck.Printf
/-!
What a checked function writes to `stderr` and `stdout`, and the functions
mpv writes with (`src/check/terminal.rs` is the C side).

The two are objects of the C library, whose value the emitted code does not
know. The driver gives them one: pointers into one object that keeps every
byte written, each write after the number of its stream, 1 for `stdout` and 2
for `stderr`, and a flush as 16 more than that.
-/
namespace AchatesCheck.Terminal

open Achates

/-- The bytes the object begins with. `stdout` points to the first of them
and `stderr` to the second. -/
def start : Array MByte := #[.byte 0xe1, .byte 0xe2]

/-- Gives the objects `names`, each with its number, a stream to name. -/
def «open» (names : List (Ptr × Nat)) : M Unit := do
  if names.isEmpty then return
  let t ← Mem.alloc .static start.size 1 .undef
  Mem.storeBytes t start
  for (x, n) in names do
    Mem.store x (← t.add 1 (n - 1))

/-- The object `f` points into and its number, when it is one of the two. -/
def stream (what : String) (f : Ptr) : M (Nat × Nat) := do
  let some (b, off, _) ← f.live | ub s!"{what} to no stream"
  let known := match (← get).blocks[b]? with
    | some k => k.kind == .static && k.data.extract 0 start.size == start
    | none => false
  if !known then unsupported s!"{what} to a stream other than stderr and stdout"
  pure (b, off.toNat + 1)

def keep (b n : Nat) (bytes : List UInt8) : M Unit :=
  modify fun m => { m with blocks := m.blocks.modify b fun k =>
    { k with data := k.data ++ ((UInt8.ofNat n :: bytes).toArray.map .byte) } }

/-- C11 7.21.8.2, where every write succeeds. -/
def fwrite (p : Ptr) (size n : U64) (f : Ptr) : M U64 := do
  let (b, k) ← stream "fwrite" f
  keep b k (← Libc.bytesAt p (size.toNat * n.toNat))
  pure (if size.toNat = 0 then 0 else n)

/-- `vfprintf` prints what `vsnprintf` would write. -/
def vfprintf (f fmt ap : Ptr) : M I32 := do
  let (b, k) ← stream "vfprintf" f
  if fmt == .null then ub "vfprintf with a null format"
  let out := (← Printf.render (← Libc.cstr fmt) ap).1
  keep b k out
  pure (SInt.ofInt 32 out.length)

def fprintf (f fmt : Ptr) (args : List VArg) : M I32 :=
  Printf.withArgs args (vfprintf f fmt)

/-- C11 7.21.5.2, where it succeeds. -/
def fflush (f : Ptr) : M I32 := do
  let (b, k) ← stream "fflush" f
  keep b (16 + k) []
  pure 0

/-- What was written, when anything was. -/
def written (names : List (Ptr × Nat)) : H String := do
  let some (x, n) := names.head? | pure ""
  let .obj b _ ← (do (← (Mem.load Ptr x : M Ptr)).add 1 (1 - (n : Int)) : M Ptr) | pure ""
  let data := ((← getThe Mem).blocks[b]?.map (·.data)).getD #[]
  if data.size ≤ start.size then return ""
  pure s!" term={← (liftExcept (hexOf (data.extract start.size data.size)) : M String)}"

end AchatesCheck.Terminal
