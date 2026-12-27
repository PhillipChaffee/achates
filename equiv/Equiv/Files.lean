import Equiv.Errno
/-!
# Files the outside world keeps

The contracts of the calls that write a file under a name and put it in
another's place: C's streams (`fdopen`, `fwrite`, `fclose`), `close`,
`rename` and `unlink`, each against the method of the same name of the
port's world. As in `Equiv/Errno.lean`, each may write `errno`'s word and
no other byte of the model's memory: a stream's buffer is C's own, and so
is the `FILE`, which the port's world names by a number (`names`).

None says what `errno` is after a call that fails: the callers here do not
ask. `docs/research/contract-check/files_check.rs` checks all of these on
glibc and the port's own world, and `realpath_check.rs` beside it
`realpath` and the bounds on what it and the working directory give.
-/
namespace Equiv.Host.Files
open Achates

/-- The pointer `p` is the same once it is stored in memory and read back:
NULL, a pointer into an object, and every address of 64 bits but 0 are. -/
def Storable (p : Ptr) : Prop := CVal.decode (α := Ptr) (CVal.encode p) = .ok p

/-- `fdopen (fd, mode)` against the world's: given the C string `s` at
`mode`, the C callee returns NULL exactly where the world's gives no
stream, and otherwise a pointer that is not NULL and that `names` relates
to the world's number; what it returns can be stored (`Storable`), and it
writes no byte of the model's memory but `errno`. -/
def fdopen {H : Type} (e : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop) (f : I32 → Ptr → M Ptr)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option Aeneas.Std.U64 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ Storable r ∧
        (r = .null ↔ y.1 = none) ∧ ∀ v, y.1 = some v → names r v)
      (fun _ => f fd p) m (g h (i32 fd) s)

/-- `fwrite (p, n, 1, stream)` against the world's, for the stream both
name and the `n` bytes `s` at `p`, at least one: the same count, 0 or 1;
no byte of the model's memory is written but `errno`. -/
def fwrite {H : Type} (e : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Ptr → U64 → U64 → Ptr → M U64)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.U64 →
      Aeneas.Std.Result (Aeneas.Std.Usize × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (n : U64) (s : Aeneas.Std.Slice Aeneas.Std.U8) (c : Ptr)
    (v : Aeneas.Std.U64), Writable m e 4 4 → Region m p s.val → n.toNat = s.length →
    0 < s.length → names c v →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1.val = r.toNat)
      (fun _ => f p n 1 c) m (g h s v)

/-- `fclose (stream)` against the world's, for the stream both name: the
same result, and no byte of the model's memory written but `errno`. -/
def fclose {H : Type} (e : Ptr) (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → M I32)
    (g : H → Aeneas.Std.U64 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (c : Ptr) (v : Aeneas.Std.U64), Writable m e 4 4 → names c v →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1 = i32 r) (fun _ => f c) m (g h v)

/-- `close (fd)` against the world's: the same result, and no byte of the
model's memory written but `errno`. -/
def close {H : Type} (e : Ptr) (f : I32 → M I32)
    (g : H → Aeneas.Std.I32 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (fd : I32), Writable m e 4 4 →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1 = i32 r) (fun _ => f fd) m (g h (i32 fd))

/-- `unlink (path)` against the world's, given the C string `s` at `path`:
the same result, and no byte of the model's memory written but `errno`. -/
def unlink {H : Type} (e : Ptr) (f : Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1 = i32 r) (fun _ => f p) m (g h s)

/-- `rename (old, new)` against the world's, given the C strings `s` and
`t` there: the same result, and no byte of the model's memory written but
`errno`. -/
def rename {H : Type} (e : Ptr) (f : Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Aeneas.Std.I32 × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p q : Ptr) (s t : Aeneas.Std.Slice Aeneas.Std.U8),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    IsCStr m q t → (∀ b ∈ t.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => UnchangedIn m m' [(e, 4)] ∧ y.1 = i32 r) (fun _ => f p q) m (g h s t)

/-- `realpath (path, NULL)` against the world's, given the C string `s` at
`path`: the C callee returns NULL exactly where the world's gives no path,
and otherwise the start of a new block of `malloc`'s that holds just the
world's path, which has no NUL in it, and a NUL; it writes no byte of the
model's memory but `errno`. -/
def realpath {H : Type} (e : Ptr) (f : Ptr → Ptr → M Ptr)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) : Prop :=
  ∀ (m : Mem) (h : H) (p : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8),
    Writable m e 4 4 → IsCStr m p s → (∀ b ∈ s.val, b ≠ ⟨0⟩) →
    Equal (fun r m' y => match y.1 with
        | none => r = .null ∧ UnchangedIn m m' [(e, 4)]
        | some v => (∀ b ∈ v.val, b ≠ ⟨0⟩) ∧ r = .obj m.blocks.size 0 ∧
          ∃ m1 : Mem, UnchangedIn m m1 [(e, 4)] ∧ m1.blocks.size = m.blocks.size ∧
            m' = { m1 with blocks := m1.blocks.push (
              { data := (List.map byte (v.val ++ [⟨0⟩])).toArray, align := 16,
                kind := .malloc } : Block) })
      (fun _ => f p .null) m (g h s)

/-- Every path the world resolves is shorter than `n` bytes. -/
def PathsFit {H : Type} (g : H → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) (n : Nat) : Prop :=
  ∀ h s v h1, g h s = .ok (some v, h1) → v.val.length < n

/-- The path of the working directory, as the port's function `g` finds it, is
shorter than `n` bytes. -/
def CwdSmall {H : Type}
    (g : H → Aeneas.Std.Result (Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) × H)) (n : Nat) :
    Prop :=
  ∀ h v h1, g h = .ok (some v, h1) → v.val.length < n

end Equiv.Host.Files
