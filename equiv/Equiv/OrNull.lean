import Equiv.Basic
/-!
# A C result that is NULL, or something related, against an `Option`

Some C functions return NULL, or a pointer to something, where the port
returns `None` or `Some` of a value. `OrNull onNone onSome r y` relates the
C result `r` to the port's `y`: `onNone r` for `None`, and `onSome r v` for
`Some v`. The generator picks the two parts by the shape of the pair:

* a pointer into the C string argument `p` against an offset
  (`stream.c`'s `match_proto`): NULL for `None`, and `p` moved `k` bytes
  on, in its block, for `Some k` (`IsNull`, `MovedBy p`);
* a pointer to an element of a tree argument against a copy of the
  element (`node.c`'s `node_map_get`): NULL, or a node the tree's relation
  holds of in the memory after the call;
* a `struct bstr` against an optional vector: `(bstr){NULL, 0}`
  (`IsNullBstr`, `stream_read_complete`) or the `bstr` argument itself
  (`bstr_sanitize_utf8_latin1`) for `None`, and a view of the vector's
  bytes for `Some`.
-/
open Achates
namespace Equiv

/-- The C result `r` against the port's `y`: `onNone r` where `y` is
`none`, and `onSome r v` where it is `some v`. -/
def OrNull {γ α : Type} (onNone : γ → Prop) (onSome : γ → α → Prop) (r : γ) : Option α → Prop
  | none => onNone r
  | some v => onSome r v

@[simp] theorem orNull_none {γ α : Type} {onNone : γ → Prop} {onSome : γ → α → Prop} {r : γ} :
    OrNull onNone onSome r none = onNone r := rfl

@[simp] theorem orNull_some {γ α : Type} {onNone : γ → Prop} {onSome : γ → α → Prop} {r : γ}
    {v : α} : OrNull onNone onSome r (some v) = onSome r v := rfl

/-- The null pointer. -/
def IsNull (p : Ptr) : Prop := p = .null

/-- `r` is `p` moved `k` bytes on, in `p`'s block. -/
def MovedBy (p r : Ptr) (k : Aeneas.Std.Usize) : Prop :=
  ∃ (b : Nat) (o : Int), p = .obj b o ∧ r = .obj b (o + k.val)

/-- The `bstr` value `(bstr){NULL, 0}`: 16 bytes, a NULL `start` and a
`len` of 0. -/
def IsNullBstr (v : Agg) : Prop :=
  v.bytes.size = 16 ∧ Agg.get Ptr v 0 = .ok .null ∧ Agg.get U64 v 8 = .ok (UInt.ofNat 64 0)

end Equiv
