import Equiv.TreeCall

/-!
# The node a maker makes, owned

A function that adds to a node's list needs the node to own the list
(`OwnArr`, `OwnMap`: the list is a talloc allocation, in another block
than the node, and so is each of its arrays). The maker of a node gives
that: the list it allocates is a talloc block the call made, with no
element and no key, so the node owns it whatever blocks the caller asks
the elements not to depend on.

* `taBlk_kill`, `taBlk_wr`, `taBlk_push`, `taBlk_pushed`: a talloc
  allocation through the steps of a call, from the last step back.
* `ownArr_new`, `ownMap_new`: a node whose list has no array owns it.
* `tree_made_own`: the ownership of the node a builder made
  (`Own_<tag>`, generated), from the steps of the call.
-/
open Achates
set_option linter.unusedVariables false
namespace Equiv.Tree

/-! ## A talloc allocation through the steps of a call -/

/-- Through a block ended that is not the allocation. -/
theorem taBlk_kill {M : Mem} {b j : Nat} (h : TaBlk M b) (hne : j ≠ b) :
    TaBlk { M with blocks := M.blocks.modify j kill } b := by
  refine h.congr fun blk hb => ⟨blk, ?_, rfl, rfl, rfl, rfl⟩
  rw [kill_get_ne M hne]
  exact hb

/-- Through a write, to the allocation or to another block. -/
theorem taBlk_wr {M : Mem} {b b' : Nat} {o : Int} {bs : Array MByte} (h : TaBlk M b) :
    TaBlk (wr M b' o bs) b := by
  refine h.congr fun blk hb => ?_
  rw [wr_getElem?]
  split
  · exact ⟨{ blk with data := write blk.data o.toNat bs }, by rw [hb]; rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨blk, hb, rfl, rfl, rfl, rfl⟩

/-- Through a block pushed. -/
theorem taBlk_push {M : Mem} {b : Nat} (x : Block) (h : TaBlk M b) :
    TaBlk { M with blocks := M.blocks.push x } b := by
  refine h.congr fun blk hb => ⟨blk, ?_, rfl, rfl, rfl, rfl⟩
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  show (M.blocks.push x)[b]? = some blk
  rw [Array.getElem?_push, if_neg (by omega)]
  exact hb

/-- The block just pushed, whose index is the size of the memory it was
pushed on. -/
theorem taBlk_pushed {M : Mem} {b : Nat} (x : Block) (hb : b = M.blocks.size)
    (hl : x.live = true) (hk : x.kind = .talloc) (hr : x.readonly = false) (ha : x.align % 8 = 0) :
    TaBlk { M with blocks := M.blocks.push x } b := by
  subst hb
  refine ⟨x, ?_, hl, hk, hr, ha⟩
  show (M.blocks.push x)[M.blocks.size]? = some x
  rw [Array.getElem?_push, if_pos rfl]

/-! ## A list with no array -/

/-- A node whose list has no array owns it. -/
theorem ownArr_new {α : Type} {R : Mem → Ptr → α → Prop} {tag : U32} {m : Mem} {bp bl : Nat}
    {op : Int} (hne : bp ≠ bl) (htag : FieldIs m (.obj bp op) 8 U32 tag)
    (hlist : FieldIs m (.obj bp op) 0 Ptr (.obj bl 0)) (hbl : TaBlk m bl)
    (hn : FieldIs m (.obj bl 0) 0 I32 0) (hv : FieldIs m (.obj bl 0) 8 Ptr .null)
    (hk : FieldIs m (.obj bl 0) 16 Ptr .null) : OwnArr R tag m (.obj bp op) [] :=
  ⟨bp, op, bl, .null, rfl, hne, htag, hlist, hbl, hn, by simp, hv, hk, .inl ⟨rfl, rfl⟩⟩

/-- A node whose list has no array of elements and none of keys owns
both, and no element or key depends on a block of any set. -/
theorem ownMap_new {α κ : Type} {Z : Nat → Prop} {R : Mem → Ptr → α → Prop}
    {K : Mem → Ptr → κ → Prop} {tag : U32} {m : Mem} {bp bl : Nat}
    {op : Int} (hne : bp ≠ bl) (htag : FieldIs m (.obj bp op) 8 U32 tag)
    (hlist : FieldIs m (.obj bp op) 0 Ptr (.obj bl 0)) (hbl : TaBlk m bl)
    (hn : FieldIs m (.obj bl 0) 0 I32 0) (hv : FieldIs m (.obj bl 0) 8 Ptr .null)
    (hk : FieldIs m (.obj bl 0) 16 Ptr .null) : OwnMap Z R K tag m (.obj bp op) [] [] :=
  ⟨bp, op, bl, .null, .null, rfl, hne, htag, hlist, hbl, hn, by simp, rfl, hv, hk,
    by simp [parentOf], .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

/-- The two of them, as the generated ownership of a node asks for them. -/
theorem own_new {α κ : Type} {R : Mem → Ptr → α → Prop} {K : Mem → Ptr → κ → Prop} {tag : U32}
    {m : Mem} {bp bl : Nat} {op : Int} {A B : Prop} (htag : FieldIs m (.obj bp op) 8 U32 tag)
    (hlist : FieldIs m (.obj bp op) 0 Ptr (.obj bl 0)) (hne : bp ≠ bl) (hbl : TaBlk m bl)
    (hn : FieldIs m (.obj bl 0) 0 I32 0) (hv : FieldIs m (.obj bl 0) 8 Ptr .null)
    (hk : FieldIs m (.obj bl 0) 16 Ptr .null) (Z : Nat → Prop) :
    (A → OwnArr R tag m (.obj bp op) []) ∧ (B → OwnMap Z R K tag m (.obj bp op) [] []) :=
  ⟨fun _ => ownArr_new hne htag hlist hbl hn hv hk,
    fun _ => ownMap_new hne htag hlist hbl hn hv hk⟩

end Equiv.Tree

/-- A block the call allocated is a talloc allocation at the memory the
call ended in, from the last step back to the one that pushed it. -/
macro "ta_made" : tactic => `(tactic| (
  goal_is [Equiv.Tree.TaBlk]
  repeat (first
    | (mem_form kill; refine Equiv.Tree.taBlk_kill ?_ (by size_arith))
    | (mem_form wr; refine Equiv.Tree.taBlk_wr ?_)
    | (mem_form push
       refine Equiv.Tree.taBlk_pushed _ (by size_arith) rfl rfl rfl (by simp))
    | (mem_form push; refine Equiv.Tree.taBlk_push _ ?_))
  done))

/-- The ownership of the node a builder made, whatever blocks the
elements must not depend on, with the relation's definitions `xs` and the
node's size and alignment: the node is related (`tree_made`), and owns
the list the call allocated (`own_new`) or, with no list, has a union
that reads as a pointer. -/
syntax "tree_made_own " "[" Lean.Parser.Tactic.simpLemma,* "]" num num : tactic
macro_rules
  | `(tactic| tree_made_own [$xs,*] $n $al) => `(tactic| (
      intro Z
      refine And.intro (by tree_made [$xs,*] $n $al) ?_
      first
        | (refine Equiv.Tree.own_new (bl := ?bl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ _
           rotate_left
           · field_made $n $al
           · field_made $n $al
           · size_arith
           · ta_made
           · field_made $n $al
           · field_made $n $al
           · field_made $n $al)
        | (refine Exists.intro .null ?_; field_made $n $al)
        | (refine Exists.intro ?q ?_; rotate_left; field_made $n $al)))
