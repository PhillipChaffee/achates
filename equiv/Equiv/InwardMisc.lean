import Equiv.Inward
import Equiv.Basic
import Equiv.Budget
import Misc

/-!
# Functions that call nothing outside, and the world outside

`Equal.goes_on`: a theorem about a C function that leaves the world outside
as it was (`Inward`) gives the same theorem for a world that goes on between
calls. So the theorems of `misc/` keep their statements and proofs, and a
caller that follows the world takes them as they are.

Ten functions of `misc/` show that `inward` finds this by itself, from one
without a loop to the parser of JSON, which calls itself through another
function. What a function takes of the outside that answers from its arguments
alone (`strtod`, `vsnprintf`) is `Inward` by a hypothesis. A function that
others call has its theorem by its own name (`bstr_xappend.inward`), where
`inward` finds it, so that no caller opens its definition again.
-/

namespace Equiv
open Achates

/-- What the theorem of a function that calls nothing outside says in a world
that goes on between calls. -/
theorem Equal.goes_on {α β H : Type} {R : α → Mem → β → Prop} {c : Nat → M α} {m : Mem}
    {r : Aeneas.Std.Result β} {sees : Nat → H → Prop} {h : H} (he : Equal R c m r)
    (hc : ∀ fuel, Inward (c fuel)) (hw : sees m.world h) :
    Equal (fun x m' y => R x m' y ∧ sees m'.world h) c m r := by
  obtain ⟨n, hn⟩ := he
  refine ⟨n, fun fuel hf => ?_⟩
  rcases hn fuel hf with ⟨x, m', e, y, hy, hr⟩ | h1 | h1
  · exact .inl ⟨x, m', e, y, hy, hr, seen_carry hw (hc fuel m x m' e)⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)

namespace InwardMisc
open Misc.Misc

theorem mp_rand_next (fuel : Nat) (s : Ptr) : Inward (Random_c.mp_rand_next fuel s) := by inward

theorem bstrcmp (fuel : Nat) (a b : Agg) : Inward (Bstr_c.bstrcmp fuel a b) := by inward

theorem bstrcspn (fuel : Nat) (s : Agg) (reject : Ptr) : Inward (Bstr_c.bstrcspn fuel s reject) := by inward

theorem _root_.Misc.Misc.Bstr_c.bstr_xappend.inward (fuel : Nat) (ctx s : Ptr) (a : Agg) :
    Inward (Bstr_c.bstr_xappend fuel ctx s a) := by inward

theorem mp_split_proto (fuel : Nat) (path : Agg) (out : Ptr) :
    Inward (Path_utils_c.mp_split_proto fuel path out) := by inward

theorem mp_natural_sort_cmp (fuel : Nat) (a b : Ptr) :
    Inward (Natural_sort_c.mp_natural_sort_cmp fuel a b) := by inward

theorem node_map_badd (fuel : Nat) (dst : Ptr) (key : Agg) (format : I32) :
    Inward (Node_c.node_map_badd fuel dst key format) := by inward

theorem equal_mpv (fuel : Nat) :
    (∀ a b format, Inward (Node_c.equal_mpv_value fuel a b format)) ∧
      ∀ a b, Inward (Node_c.equal_mpv_node fuel a b) := by
  induction fuel with
  | zero => constructor <;> inward
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor <;> inward

theorem _root_.Misc.Misc.Json_c.eat_c.inward (fuel : Nat) (s : Ptr) (c : I8) : Inward (Json_c.eat_c fuel s c) := by
  inward

theorem _root_.Misc.Misc.Json_c.eat_ws.inward (fuel : Nat) (src : Ptr) : Inward (Json_c.eat_ws fuel src) := by
  inward

theorem _root_.Misc.Misc.Json_c.read_id.inward (fuel : Nat) (ctx dst src : Ptr) :
    Inward (Json_c.read_id fuel ctx dst src) := by inward

set_option maxHeartbeats 1000000 in
theorem _root_.Misc.Misc.Json_c.read_str.inward [Adjacency] [Misc.Ext.av_log2] [Misc.Ext.strtoll]
    (h_log2 : ∀ v, Inward (Misc.Ext.av_log2.call v)) (h_strtoll : ∀ p q b, Inward (Misc.Ext.strtoll.call p q b))
    (fuel : Nat) (ctx dst src : Ptr) : Inward (Json_c.read_str fuel ctx dst src) := by inward

set_option maxHeartbeats 1000000 in
theorem json_parse [Adjacency] [Misc.Ext.«__errno_location»] [Misc.Ext.av_log2] [Misc.Ext.strtod]
    [Misc.Ext.strtoll] (h_errno : Inward Misc.Ext.«__errno_location».call)
    (h_log2 : ∀ v, Inward (Misc.Ext.av_log2.call v)) (h_strtod : ∀ p q, Inward (Misc.Ext.strtod.call p q))
    (h_strtoll : ∀ p q b, Inward (Misc.Ext.strtoll.call p q b)) (fuel : Nat) :
    (∀ ctx dst src depth, Inward (Json_c.read_sub fuel ctx dst src depth)) ∧
      ∀ ctx dst src depth, Inward (Json_c.json_parse fuel ctx dst src depth) := by
  induction fuel with
  | zero => constructor <;> inward
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor <;> inward

theorem _root_.Misc.Misc.Bstr_c.bstr_xappend_asprintf.inward [Misc.Ext.vsnprintf]
    (h_printf : ∀ b n f a, Inward (Misc.Ext.vsnprintf.call b n f a)) (fuel : Nat) (ctx s fmt : Ptr)
    (args : List VArg) : Inward (Bstr_c.bstr_xappend_asprintf fuel ctx s fmt args) := by inward

set_option maxHeartbeats 1000000 in
theorem _root_.Misc.Misc.Json_c.write_json_str.inward [Misc.Ext.vsnprintf]
    (h_printf : ∀ b n f a, Inward (Misc.Ext.vsnprintf.call b n f a)) (fuel : Nat) (b str : Ptr) :
    Inward (Json_c.write_json_str fuel b str) := by inward

set_option maxHeartbeats 1000000 in
theorem json_append [Misc.Ext.vsnprintf] (h_printf : ∀ b n f a, Inward (Misc.Ext.vsnprintf.call b n f a))
    (fuel : Nat) : ∀ b src indent, Inward (Json_c.json_append fuel b src indent) := by
  induction fuel with
  | zero => inward
  | succ n ih => inward

end InwardMisc
end Equiv
