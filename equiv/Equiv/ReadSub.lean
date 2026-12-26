import Equiv.ReadList
import Equiv.Host
import Equiv.Fill
import Equiv.AllocStruct

/-!
# The readers of a list and of a value, one by the other

`json.c`'s `read_sub` reads an array or a map, each of its values with
`json_parse`, which reads such a list with `read_sub`. Neither proof needs
the other's text: each takes what the other's theorem says at the depths
it calls it with (`ValueSpec`), and `max_depth`, which `json_parse` counts
down, ends the round.

* `Ready`, `ErrnoAt`: what the theorem of a reader assumes of the memory,
  the text and the cursor, as one fact for a call.
* `KeySpec`, `ValueSpec`: what the theorem of a reader of a string, and
  of a value, says.
* `At.ready`: they hold where a list's reader calls the next one.
-/

namespace Equiv.Read
open Achates Equiv.Tree

/-- What a reader of a text is handed: the talloc parent, room for the
node, and the cursor `pos` bytes into the text `s`, all apart from each
other and none of them static. -/
structure Ready (init : Achates.M Unit) (m : Mem) (ctx dst src : Ptr) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (pos : Aeneas.Std.Usize) : Prop where
  statics : StaticsReady init m
  parent : TallocParent m ctx
  node : Host.Writable m dst 16 8
  dst_heap : NotStatic init dst
  slot : Host.Writable m src 8 8
  slot_heap : NotStatic init src
  cursor : FieldIs m src 0 Ptr (.obj b (o + (pos.val : Int)))
  text : Host.Writable m (.obj b o) s.length 1
  text_heap : NotStatic init (.obj b o)
  str : IsCStr m (.obj b o) s
  le : pos.val ≤ s.length
  small : s.length < allocBound
  apart : ApartAt src 8 (.obj b o) (s.length + 1)
  dst_src : ApartAt dst 16 src 8
  dst_text : ApartAt dst 16 (.obj b o) (s.length + 1)

/-- `errno`'s word at `e`: it may be written, and is apart from what a
reader is handed. -/
structure ErrnoAt (init : Achates.M Unit) (e : Ptr) (m : Mem) (dst src : Ptr) (b : Nat) (o : Int)
    (n : Nat) : Prop where
  room : Host.Writable m e 4 4
  heap : NotStatic init e
  e_dst : ApartAt e 4 dst 16
  e_src : ApartAt e 4 src 8
  e_text : ApartAt e 4 (.obj b o) (n + 1)

/-- What the theorem of a reader of a string says, of a text whose length
`Esc` holds of. -/
def KeySpec {α : Type} (init : Achates.M Unit) (Esc : Nat → Prop) (R : Mem → Ptr → α → Prop)
    (c : Nat → Ptr → Ptr → Ptr → Achates.M I32)
    (r : α → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize →
      Aeneas.Std.Result (Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize)) :
    Prop :=
  ∀ (m : Mem) (ctx dst src : Ptr) (v : α) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (pos : Aeneas.Std.Usize),
    Ready init m ctx dst src b o s pos → Esc s.length →
    Equal (Gives R 16 8 m dst src b o s pos []) (fun fuel => c fuel ctx dst src) m (r v s pos)

/-- What the theorem of a reader of a value says at the depth `d`. -/
def ValueSpec {α : Type} (init : Achates.M Unit) (e : Ptr) (Esc : Nat → Prop)
    (R : Mem → Ptr → α → Prop) (c : Nat → Ptr → Ptr → Ptr → I32 → Achates.M I32)
    (r : α → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Usize → Aeneas.Std.I32 →
      Aeneas.Std.Result (Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize))
    (d : I32) : Prop :=
  ∀ (m : Mem) (ctx dst src : Ptr) (v : α) (b : Nat) (o : Int)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (pos : Aeneas.Std.Usize),
    Ready init m ctx dst src b o s pos → ErrnoAt init e m dst src b o s.length → Esc s.length →
    Equal (Gives R 16 8 m dst src b o s pos [(e, 4)]) (fun fuel => c fuel ctx dst src d) m
      (r v s pos (i32 d))

section
variable {init : Achates.M Unit} {m M M' : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat}
  {os : Int} {b : Nat} {o : Int}

theorem notStatic_block (h : StaticsReady init m) {c : Nat} (hc : m.blocks.size ≤ c) (x : Int) :
    NotStatic init (.obj c x) := by
  intro m0 h0 b o hp
  cases hp
  have := notStatic_local h (c - m.blocks.size) m0 h0 _ _ rfl
  omega

/-- Where a list's reader stands, the next one is ready: for a node in a
block made since. -/
theorem At.ready {ctx ctx' dst : Ptr} {s S : Aeneas.Std.Slice Aeneas.Std.U8}
    {pos p : Aeneas.Std.Usize} (h : At m M rs ks bs os b o S.val p.val)
    (h0 : Ready init m ctx dst (.obj bs os) b o s pos) (hk : Keeps init) (hS : S.length = s.length)
    (hr : ∀ r ∈ rs, NotStatic init r.1) (hp : TallocParent M ctx') {c : Nat} {x : Int}
    (hc : m.blocks.size ≤ c) (hcb : c ≠ bs ∧ c ≠ b) (ha : AccessOk M c x 16 8 true) :
    Ready init M ctx' (.obj c x) (.obj bs os) b o S p :=
  { statics := h.grown.statics h0.statics hk hr
    parent := hp
    node := ⟨c, x, rfl, ha⟩
    dst_heap := notStatic_block h0.statics hc x
    slot := ⟨bs, os, rfl, h.room.src⟩
    slot_heap := h0.slot_heap
    cursor := h.src
    text := ⟨b, o, rfl, h.room.text⟩
    text_heap := h0.text_heap
    str := h.text
    le := h.le
    small := by rw [hS]; exact h0.small
    apart := h.room.apart
    dst_src := .inl hcb.1
    dst_text := .inl hcb.2 }

theorem At.errno {dst e : Ptr} {s S : Aeneas.Std.Slice Aeneas.Std.U8}
    {p : Nat} (h : At m M rs ks bs os b o S.val p)
    (h0 : ErrnoAt init e m dst (.obj bs os) b o s.length) (hS : S.length = s.length)
    {c : Nat} {x : Int} (hc : m.blocks.size ≤ c) :
    ErrnoAt init e M (.obj c x) (.obj bs os) b o S.length := by
  obtain ⟨be, oe, rfl, ha⟩ := h0.room
  have := accessOk_lt ha
  exact
    { room := ⟨be, oe, rfl, h.grown.access ha⟩
      heap := h0.heap
      e_dst := .inl (by omega)
      e_src := h0.e_src
      e_text := by rw [hS]; exact h0.e_text }

end

/-! ## The port's `eat_ws` -/

theorem port_ws {S : Aeneas.Std.Slice Aeneas.Std.U8} {p y : Aeneas.Std.Usize}
    (h : rmpv_misc.json.eat_ws S p = .ok y) (hp : p.val ≤ S.length) :
    p.val ≤ y.val ∧ y.val ≤ S.length := by
  have hloop : ∀ n (p : Aeneas.Std.Usize), S.length - p.val ≤ n → p.val ≤ S.length →
      rmpv_misc.json.eat_ws_loop S p = .ok y → p.val ≤ y.val ∧ y.val ≤ S.length := by
    intro n
    induction n with
    | zero =>
      intro p hn hp h
      have he : Loop.cat S.val p.val = 0#u8 := by
        by_contra hc
        have := lt_of_char hc
        simp only [Aeneas.Std.Slice.length] at hn
        omega
      rw [rmpv_misc.json.eat_ws_loop.eq_1, Loop.cstr_at_eq, Aeneas.Std.bind_ok, he] at h
      simp at h
      subst h
      exact ⟨Nat.le_refl _, hp⟩
    | succ n ih =>
      intro p hn hp h
      have step : Loop.cat S.val p.val ≠ 0#u8 →
          Aeneas.Std.bind (p + 1#usize) (fun p1 => rmpv_misc.json.eat_ws_loop S p1) = .ok y →
          p.val ≤ y.val ∧ y.val ≤ S.length := by
        intro hc h
        have hlt := lt_of_char hc
        obtain ⟨p1, hp1, hv1⟩ := port_next hlt
        rw [hp1, Aeneas.Std.bind_ok] at h
        have hl : S.length = S.val.length := rfl
        obtain ⟨h1, h2⟩ := ih p1 (by omega) (by omega) h
        exact ⟨by omega, h2⟩
      rw [rmpv_misc.json.eat_ws_loop.eq_1, Loop.cstr_at_eq, Aeneas.Std.bind_ok] at h
      by_cases h1 : Loop.cat S.val p.val = 32#u8
      · rw [h1] at h
        exact step (by rw [h1]; decide) (by simpa using h)
      by_cases h2 : Loop.cat S.val p.val = 9#u8
      · rw [h2] at h
        exact step (by rw [h2]; decide) (by simpa using h)
      by_cases h3 : Loop.cat S.val p.val = 10#u8
      · rw [h3] at h
        exact step (by rw [h3]; decide) (by simpa using h)
      by_cases h4 : Loop.cat S.val p.val = 13#u8
      · rw [h4] at h
        exact step (by rw [h4]; decide) (by simpa using h)
      simp only [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, bne_iff_ne.mpr h3, bne_iff_ne.mpr h4,
        ite_true] at h
      cases Aeneas.Std.Result.ok_injective h
      exact ⟨Nat.le_refl _, hp⟩
  exact hloop _ p (Nat.le_refl _) hp h

/-! ## The count, and the port's list -/

theorem num_pos {α : Type} {vs : List α} (h : vs.length < 2 ^ 31) :
    decide ((SInt.ofInt 32 (vs.length : Int) : I32) > (0 : I32)) = !decide (vs = []) := by
  have h1 : SInt.toInt (SInt.ofInt 32 (vs.length : Int) : I32) = vs.length := by
    show (BitVec.ofInt 32 _).toInt = _
    rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have h2 : ((SInt.ofInt 32 (vs.length : Int) : I32) > (0 : I32)) ↔ (0 : Int) < vs.length := by
    show (0 : Int) < SInt.toInt (SInt.ofInt 32 (vs.length : Int) : I32) ↔ _
    rw [h1]
  rw [← decide_not]
  refine decide_eq_decide.mpr (h2.trans ?_)
  cases vs <;> simp

theorem toInt_num {n : Nat} (h : n < 2 ^ 31) :
    SInt.toInt (SInt.ofInt 32 (n : Int) : I32) = n := by
  show (BitVec.ofInt 32 _).toInt = _
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem add_num {n : Nat} (h : n + 1 < 2 ^ 31) :
    SInt.add (SInt.ofInt 32 (n : Int) : I32) 1 = .ok (SInt.ofInt 32 ((n + 1 : Nat) : Int)) := by
  have h1 : SInt.toInt (1 : I32) = 1 := by decide
  unfold SInt.add
  rw [toInt_num (by omega), h1]
  unfold SInt.checked
  rw [if_pos ⟨by omega, by simp only [Nat.reduceSub, Int.reducePow]; omega⟩]
  rfl

theorem port_empty {α : Type} (v : Aeneas.Std.alloc.vec.Vec α) :
    Aeneas.Std.alloc.vec.Vec.is_empty v = .ok (decide (v.val = [])) := by
  cases h : v.val <;> simp [Aeneas.Std.alloc.vec.Vec.is_empty, h]

section
open rmpv_misc.node

theorem list_values (vs : Aeneas.Std.alloc.vec.Vec MpvNode)
    (ks : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) :
    (MpvNodeList.mk vs ks).values = vs := rfl

theorem list_keys (vs : Aeneas.Std.alloc.vec.Vec MpvNode)
    (ks : Aeneas.Std.alloc.vec.Vec (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) :
    (MpvNodeList.mk vs ks).keys = ks := rfl

end

theorem port_ne : (1#i32 != 0#i32) = true ∧ (0#i32 != 0#i32) = false ∧
    ((-1)#i32 != 0#i32) = true := by decide

theorem port_gt : (1#i32 > 0#i32) = True ∧ (0#i32 > 0#i32) = False ∧
    ((-1)#i32 > 0#i32) = False := by simp

theorem port_lt : ((-1)#i32 < 0#i32) = True ∧ (0#i32 < 0#i32) = False := by simp

/-! ## Where a list's reader stands -/

/-- Through the growth of an array of a list made since the call. -/
theorem At.grew {m M M' : Mem} {rs : List (Ptr × Nat)} {ks : List Nat} {bs : Nat} {os : Int}
    {b : Nat} {o : Int} {s : List Aeneas.Std.U8} {pos : Nat} {l b1 E n : Nat} {off : Int} {q : Ptr}
    (h : At m M rs ks bs os b o s pos) (hg : Grew M M' l off E n q b1) (hl : m.blocks.size ≤ l)
    (hq : ∀ c, parentOf q = some c → q = .obj c 0 ∧ m.blocks.size ≤ c) (hbs : bs < m.blocks.size)
    (hb : b < m.blocks.size) : At m M' rs ks bs os b o s pos := by
  have hx : ∀ i, i < m.blocks.size → ¬ (i = l ∨ parentOf q = some i) := fun i hi h => by
    rcases h with h | h
    · omega
    · have := (hq i h).2
      omega
  have hk := hg.kept.keptBut
  have hacc : ∀ {i : Nat} {x : Int} {n al : Nat} {w : Bool}, i < m.blocks.size →
      AccessOk M i x n al w → AccessOk M' i x n al w := by
    intro i x n al w hi ha
    unfold AccessOk at ha ⊢
    split at ha
    · rename_i blk hb
      obtain ⟨blk', hb', e⟩ := hk i blk (hx i hi) hb
      obtain ⟨e1, e2, e3, e4, -⟩ := block_but_parent e
      rw [hb']
      simp only [e1, e2, e3, e4]
      exact ha
    · exact ha.elim
  refine ⟨⟨Nat.le_trans h.grown.1 hg.size_le, fun i blk hb => ?_, fun i blk hi hni hb hl' => ?_⟩,
    ⟨hacc hbs h.room.src, hacc hb h.room.text, h.room.apart⟩, fieldIs_keptBut hk (hx bs hbs) h.src,
    Tree.region_keptBut hk (hx b hb) h.text, h.le, h.srcIn, h.textIn⟩
  · have hi := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨blk1, h1, h2, h3, h4, h5⟩ := h.grown.2.1 i blk hb
    obtain ⟨blk2, h1', h2', h3'⟩ := hg.kept i blk1 (hx i hi) h1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := block_but_parent h2'
    obtain ⟨c1, c2, c3, c4, c5⟩ := block_but h2
    refine ⟨blk2, h1', ?_, by rw [a1]; exact h3, fun j hj => by rw [a1]; exact h4 j hj, ?_⟩
    · have ha6 : blk2.dtor = blk1.dtor := by rw [← h2']
      cases blk
      cases blk1
      cases blk2
      simp only at a1 a2 a3 a4 a5 a6 ha6 c1 c2 c3 c4 c5
      simp only [a1, a2, a3, a4, a5, ha6, c1, c2, c3, c4, c5]
    · by_cases hp : ∀ j, blk1.parent = some j → ¬ parentOf q = some j
      · rw [h3' hp]
        exact h5
      · simp only [not_forall, not_not] at hp
        obtain ⟨j, hj, hj'⟩ := hp
        rcases h5 with h5 | h5
        · exact .inr ⟨j, h5 ▸ hj, (hq j hj').2⟩
        · exact .inr h5
  · by_cases hlt : i < M.blocks.size
    · by_cases hil : i = l
      · subst hil
        obtain ⟨blk', h1, -, h2, -⟩ := hg.list
        rw [hb] at h1
        cases h1
        exact h2
      by_cases hiq : parentOf q = some i
      · exact hg.was i blk (hq i hiq).1 hb hl'
      · obtain ⟨blk', h1, h2⟩ := hk i _ (by simp only [hil, hiq, or_self, not_false_eq_true])
          (Array.getElem?_eq_getElem hlt)
        rw [hb] at h1
        cases h1
        obtain ⟨-, a2, -, -, a5, -⟩ := block_but_parent h2
        rw [a5]
        exact h.grown.2.2 i _ hi hni (Array.getElem?_eq_getElem hlt) (a2 ▸ hl')
    · exact hg.fresh i blk (by omega) hb hl'

/-- Where the reader of a list stands in its loop: the place in the text,
as `At` has it; the local for a key's node, in the block after the
caller's; the list in block `l`, with the values `vs` and the keys `ks`
read so far; and, where a key was read whose value is not yet, that key,
at the pointer the local holds. -/
structure Sub {α : Type} (R : Mem → Ptr → α → Prop) (m : Mem) (rs : List (Ptr × Nat)) (bs : Nat)
    (os : Int) (b : Nat) (o : Int) (s0 : Aeneas.Std.Slice Aeneas.Std.U8) (p0 : Nat) (l : Nat)
    (M : Mem) (s : Aeneas.Std.Slice Aeneas.Std.U8) (p : Nat) (vp kp : Ptr) (vs : List α)
    (ks : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8))
    (key : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop where
  at_ : At m M rs [m.blocks.size] bs os b o s.val p
  bs_lt : bs < m.blocks.size
  b_lt : b < m.blocks.size
  len : s.length = s0.length
  from_ : p0 ≤ p
  take : s.val.take p0 = s0.val.take p0
  local_ : AccessOk M m.blocks.size 0 16 8 true
  list : ListAt R KeyAt M m.blocks.size m.blocks.size b o p l vp kp vs ks
  count : vs.length ≤ p
  key : ∀ x, key = some x → ∃ c oc, FieldIs M (.obj m.blocks.size 0) 0 Ptr (.obj c oc) ∧
    Held (Own m.blocks.size m.blocks.size l vp kp) b o p M (.obj c oc) x.val

section
variable {α : Type} {R : Mem → Ptr → α → Prop} {m : Mem} {rs : List (Ptr × Nat)} {bs : Nat}
  {os : Int} {b : Nat} {o : Int} {s0 s s' : Aeneas.Std.Slice Aeneas.Std.U8} {p0 p p' l : Nat}
  {M M' : Mem} {vp kp : Ptr} {vs : List α} {ks : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
  {key : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}

theorem accessOk_keptBut {X : Nat → Prop} (hk : KeptBut X M M') {i : Nat} (hi : ¬ X i) {x : Int}
    {n al : Nat} {w : Bool} (ha : AccessOk M i x n al w) : AccessOk M' i x n al w := by
  unfold AccessOk at ha ⊢
  split at ha
  · rename_i blk hb
    obtain ⟨blk', hb', e⟩ := hk i blk hi hb
    obtain ⟨e1, e2, e3, e4, -⟩ := block_but_parent e
    rw [hb']
    simp only [e1, e2, e3, e4]
    exact ha
  · exact ha.elim

theorem Sub.text (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key) :
    Tree.SameBytes p 1 M (.obj b o) M (.obj b o) := text_here h.at_.text h.at_.le

/-- On to a memory that keeps every block made since the call. -/
theorem Sub.later (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key)
    (hA : At m M' rs [m.blocks.size] bs os b o s.val p')
    (hk : KeptBut (fun j => j < m.blocks.size) M M') (hs : M.blocks.size ≤ M'.blocks.size)
    (hp : p ≤ p') : Sub R m rs bs os b o s0 p0 l M' s p' vp kp vs ks key := by
  have ht : Tree.SameBytes p 1 M (.obj b o) M' (.obj b o) :=
    text_same h.at_.text hA.text rfl h.at_.le h.at_.le
  exact
    { at_ := hA, bs_lt := h.bs_lt, b_lt := h.b_lt, len := h.len
      from_ := Nat.le_trans h.from_ hp, take := h.take
      local_ := accessOk_keptBut hk (Nat.lt_irrefl _) h.local_
      list := h.list.move (keptBut_mono hk fun _ _ hi => .inl hi) hs ht hp
      count := Nat.le_trans h.count hp
      key := fun x hx => by
        obtain ⟨c, oc, h1, h2⟩ := h.key x hx
        exact ⟨c, oc, fieldIs_keptBut hk (Nat.lt_irrefl _) h1,
          h2.step (keptBut_mono hk fun _ _ hi => .inl hi) ht hp fun _ _ hi => hi⟩ }

theorem keptBut_of_unchangedIn (hU : UnchangedIn M M' [(.obj bs os, 8)]) {n : Nat} (hbs : bs < n) :
    KeptBut (fun j => j < n) M M' := fun i blk hi hb => by
  obtain ⟨blk', h1, h2, h3, h4, -⟩ := (grownBy_of_unchangedIn hU).2.1 i blk hb
  have hd : blk'.data = blk.data := Array.ext_getElem? fun j => h4 j fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact .inl (by omega)
  refine ⟨blk', h1, ?_⟩
  rw [← h2]
  simp only [hd]

/-- Through a callee that moves the cursor alone. -/
theorem Sub.eaten (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key)
    (hU : UnchangedIn M M' [(.obj bs os, 8)])
    (hF : FieldIs M' (.obj bs os) 0 Ptr (.obj b (o + (p' : Int)))) (hp : p ≤ p')
    (hle : p' ≤ s.length) : Sub R m rs bs os b o s0 p0 l M' s p' vp kp vs ks key :=
  h.later (h.at_.eaten hU hF hle) (keptBut_of_unchangedIn hU h.bs_lt) hU.1 hp

/-- The local for a key's node made undefined. -/
theorem Sub.undefine (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks none) :
    ∃ M', (Mem.undefine (.obj m.blocks.size 0) 16).run M = .ok ((), M') ∧
      Sub R m rs bs os b o s0 p0 l M' s p vp kp vs ks none := by
  have h16 : (Array.replicate 16 MByte.undef).size = 16 := Array.size_replicate
  have hA := h.at_.wr_slot (x := Array.replicate 16 MByte.undef) (o' := 0) (n := 16) (od := 0)
    (.inr (Nat.le_refl _)) (.inl (Nat.ne_of_gt h.bs_lt)) (.inl (Nat.ne_of_gt h.b_lt))
    (Int.le_refl _) (by rw [h16])
  have hk : KeptBut (fun i => i < m.blocks.size ∨ i = m.blocks.size) M
      (wr M m.blocks.size 0 (Array.replicate 16 MByte.undef)) :=
    keptBut_mono (keptOut_wr (Y := fun _ => False) _ _ _ _).keptBut fun i _ hi => .inr hi
  refine ⟨wr M m.blocks.size 0 (Array.replicate 16 MByte.undef), ?_, ?_⟩
  · show (Mem.storeBytes (.obj m.blocks.size 0) (Array.replicate 16 MByte.undef) 1).run M = _
    rw [run_storeBytes_if, ite_eq_left]
    rw [h16]
    have := h.local_
    unfold AccessOk at this ⊢
    split at this
    · exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, .inl (Nat.le_refl _)⟩
    · exact this.elim
  · exact
      { at_ := hA, bs_lt := h.bs_lt, b_lt := h.b_lt, len := h.len, from_ := h.from_
        take := h.take
        local_ := (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.local_
        list := h.list.move hk (by simp)
          (text_same h.at_.text hA.text rfl h.at_.le h.at_.le) (Nat.le_refl _)
        count := h.count
        key := nofun }

theorem keptBut_of_grownBy {X : Nat → Prop} {rs' : List (Ptr × Nat)} (h : GrownBy M M' rs')
    (hr : ∀ r ∈ rs', ∀ i j : Nat, ¬ X i → ApartAt (.obj i j) 1 r.1 r.2) : KeptBut X M M' :=
  fun i blk hi hb => by
    obtain ⟨blk', h1, h2, h3, h4, -⟩ := h.2.1 i blk hb
    have hd : blk'.data = blk.data := Array.ext_getElem? fun j => h4 j fun r hr' => hr r hr' i j hi
    refine ⟨blk', h1, ?_⟩
    rw [← h2]
    simp only [hd]

/-- What a callee of a list's reader leaves, handed the cursor and a node
in a block made since: the place in the text. -/
theorem Sub.call {β : Type} {R' : Mem → Ptr → β → Prop} {es : List (Ptr × Nat)} {c : Nat} {x : Int}
    {pu : Aeneas.Std.Usize} {r : I32}
    {y : Aeneas.Std.I32 × β × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize}
    (h : Sub R m rs bs os b o s0 p0 l M s pu.val vp kp vs ks key) (hc : m.blocks.size ≤ c)
    (hes : ∀ r ∈ es, r ∈ rs)
    (hG : Gives R' 16 8 M (.obj c x) (.obj bs os) b o s pu es r M' y) :
    At m M' rs [m.blocks.size] bs os b o y.2.2.1.val y.2.2.2.val ∧ y.2.2.1.length = s0.length ∧
      pu.val ≤ y.2.2.2.val ∧ y.2.2.1.val.take p0 = s0.val.take p0 ∧
      Tree.SameBytes pu.val 1 M (.obj b o) M' (.obj b o) := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, h9, -⟩ := hG
  have hle : y.2.2.2.val ≤ y.2.2.1.val.length := by
    have : y.2.2.1.val.length = s.length := h6
    omega
  refine ⟨h.at_.call h3 (fun i j hi ha r hr => ?_) h4 h5 h6 hle, h6.trans h.len, h7, ?_,
    text_same h.at_.text h5 h9 h.at_.le (Nat.le_trans h7 hle)⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact ha _ h.at_.srcIn
    · exact .inl (by omega)
    · exact ha _ h.at_.textIn
    · exact ha r (hes r hr)
  · have h1 := congrArg (List.take p0) h9
    rw [List.take_take, List.take_take, Nat.min_eq_left h.from_] at h1
    exact h1.trans h.take

/-- After a key was read, or was not. `K` is a string's node. -/
theorem Sub.read_key {RS : Mem → Ptr → α → Prop} {K : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → α}
    {pu : Aeneas.Std.Usize} {r : I32}
    {y : Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize}
    (h : Sub R m rs bs os b o s0 p0 l M s pu.val vp kp vs ks none)
    (hRS : ∀ m p v, RS m p v → ∃ x, v = K x ∧ ∀ m p, RS m p v → CStrField m p 0 x.val)
    (hG : Gives RS 16 8 M (.obj m.blocks.size 0) (.obj bs os) b o s pu [] r M' y) :
    pu.val ≤ y.2.2.2.val ∧
    Sub R m rs bs os b o s0 p0 l M' y.2.2.1 y.2.2.2.val vp kp vs ks none ∧
      (r = 0 → ∃ x, y.2.1 = K x ∧
        Sub R m rs bs os b o s0 p0 l M' y.2.2.1 y.2.2.2.val vp kp vs ks (some x)) := by
  obtain ⟨hA, h1, h2, h3, h4⟩ := h.call (Nat.le_refl _) (fun r hr => absurd hr List.not_mem_nil) hG
  obtain ⟨-, -, h5, -, -, -, -, -, -, h6⟩ := hG
  have hk : KeptBut (fun j => j < m.blocks.size ∨ j = m.blocks.size) M M' :=
    keptBut_of_grownBy h5 fun r hr i j hi => by
      have h7 := h.bs_lt
      have h8 := h.b_lt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact .inl (by omega)
      · exact .inl (by omega)
      · exact .inl (by omega)
  have hL := h.list.move hk h5.1 h4 h2
  have hloc : AccessOk M' m.blocks.size 0 16 8 true := h5.access h.local_
  have h0 : Sub R m rs bs os b o s0 p0 l M' y.2.2.1 y.2.2.2.val vp kp vs ks none :=
    { at_ := hA, bs_lt := h.bs_lt, b_lt := h.b_lt, len := h1, from_ := Nat.le_trans h.from_ h2
      take := h3, local_ := hloc, list := hL, count := Nat.le_trans h.count h2, key := nofun }
  refine ⟨h2, h0, fun hr => ?_⟩
  obtain ⟨h7, h8⟩ := h6 hr
  obtain ⟨x, hx, hx'⟩ := hRS _ _ _ h7
  obtain ⟨q, hq, hreg⟩ := hx' _ _ h7
  obtain ⟨c, oc, -, rfl, -⟩ := id hreg
  refine ⟨x, hx, { h0 with key := fun x' he => ?_ }⟩
  cases he
  have hH := h8.string hx' hq hloc h0.text
  exact ⟨c, oc, hq, hH.step (keptBut_refl _ _) h0.text (Nat.le_refl _) fun i _ hi => h.list.own_lt
      hi⟩

theorem addBound_of (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key)
    (hs : s0.length < allocBound) : vs.length < addBound := by
  have h1 := h.count
  have h2 : p ≤ s.length := h.at_.le
  have h3 := h.len
  have : allocBound < addBound := by decide
  omega

/-- The array of the keys grows. -/
theorem Sub.grow_keys (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key)
    (hs : s0.length < allocBound) (hn : ks.length = vs.length) (loc : Ptr) :
    ∃ M' c, Sub R m rs bs os b o s0 p0 l M' s p vp (.obj c 0) vs ks key ∧
      8 * (ks.length + 1) ≤ (blockOf M' c).data.size ∧
      ∀ k, (growAtC 16 8 loc (k + 1) (.obj l 0)).run M = .ok (PUnit.unit, M') := by
  have hL := h.list
  obtain ⟨M', c, hg, hrun⟩ := growAt_run (es := 8) loc (.inr rfl) (rfl : (8 : U64).toNat = 8)
    (.inl rfl) hL.list hL.size (hn ▸ hL.num) hL.kptr hL.growable.2 (hn ▸ addBound_of h hs)
  have hq : ∀ c, parentOf kp = some c → kp = .obj c 0 ∧ m.blocks.size ≤ c := fun c hc => by
    rcases hL.keys.ptr with rfl | ⟨c', rfl, h1, -⟩
    · cases hc
    · cases hc
      exact ⟨rfl, h1⟩
  have hA := h.at_.grew hg hL.lo_l hq h.bs_lt h.b_lt
  have ht := text_same h.at_.text hA.text rfl h.at_.le h.at_.le
  have hx : ¬ (m.blocks.size = l ∨ parentOf kp = some m.blocks.size) := by
    rintro (h1 | h1)
    · exact hL.l_kb h1.symm
    · exact (hL.kne _ h1).2 rfl
  have hk := hg.kept.keptBut
  refine ⟨M', c, { h with
    at_ := hA, local_ := accessOk_keptBut hk hx h.local_, list := hL.grow_keys hg ht
    key := fun x hx' => ?_ }, hg.room, hrun⟩
  obtain ⟨c', oc, h1, h2⟩ := h.key x hx'
  refine ⟨c', oc, fieldIs_keptBut hk hx h1, h2.step (keptBut_mono hk fun i _ hi => ?_) ht
    (Nat.le_refl _) fun i hi => own_keys (hg.how.imp id And.left) hi⟩
  rcases hi with rfl | hi
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inr hi)))

/-- The array of the values grows. -/
theorem Sub.grow_vals (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key)
    (hs : s0.length < allocBound) (loc : Ptr) :
    ∃ M' c, Sub R m rs bs os b o s0 p0 l M' s p (.obj c 0) kp vs ks key ∧
      16 * (vs.length + 1) ≤ (blockOf M' c).data.size ∧
      ∀ k, (growAtC 8 16 loc (k + 1) (.obj l 0)).run M = .ok (PUnit.unit, M') := by
  have hL := h.list
  obtain ⟨M', c, hg, hrun⟩ := growAt_run (es := 16) loc (.inl rfl) (rfl : (16 : U64).toNat = 16)
    (.inr rfl) hL.list hL.size hL.num hL.vptr hL.growable.1 (addBound_of h hs)
  have hq : ∀ c, parentOf vp = some c → vp = .obj c 0 ∧ m.blocks.size ≤ c := fun c hc => by
    rcases hL.vals.ptr with rfl | ⟨c', rfl, h1, -⟩
    · cases hc
    · cases hc
      exact ⟨rfl, h1⟩
  have hA := h.at_.grew hg hL.lo_l hq h.bs_lt h.b_lt
  have ht := text_same h.at_.text hA.text rfl h.at_.le h.at_.le
  have hx : ¬ (m.blocks.size = l ∨ parentOf vp = some m.blocks.size) := by
    rintro (h1 | h1)
    · exact hL.l_kb h1.symm
    · exact (hL.vne _ h1).2.1 rfl
  have hk := hg.kept.keptBut
  refine ⟨M', c, { h with
    at_ := hA, local_ := accessOk_keptBut hk hx h.local_, list := hL.grow_vals hg ht
    key := fun x hx' => ?_ }, hg.room, hrun⟩
  obtain ⟨c', oc, h1, h2⟩ := h.key x hx'
  refine ⟨c', oc, fieldIs_keptBut hk hx h1, h2.step (keptBut_mono hk fun i _ hi => ?_) ht
    (Nat.le_refl _) fun i hi => own_vals (hg.how.imp id And.left) hi⟩
  rcases hi with rfl | hi
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl hi)))

/-- The list as the talloc parent of what a key's reader makes. -/
theorem Sub.parent (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key) :
    TallocParent M (.obj l 0) := by
  obtain ⟨blk, h1, h2, h3, -⟩ := h.list.list
  exact .inr ⟨l, blk, rfl, h1, h2, h3⟩

/-- The key's pointer goes from the local into the keys' array. -/
theorem Sub.put_key {c : Nat} {x : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (h : Sub R m rs bs os b o s0 p0 l M s p vp (.obj c 0) vs ks (some x))
    (hn : ks.length = vs.length) (hr : 8 * (ks.length + 1) ≤ (blockOf M c).data.size) :
    (Ptr.add (.obj c 0) 8 (vs.length : Int)).run M = .ok (.obj c ((8 * ks.length : Nat) : Int), M) ∧
    ∃ q, (Mem.load Ptr (.obj m.blocks.size 0)).run M = .ok (q, M) ∧
      ∃ M', (Mem.store (.obj c ((8 * ks.length : Nat) : Int)) q).run M = .ok ((), M') ∧
        Sub R m rs bs os b o s0 p0 l M' s p vp (.obj c 0) vs (ks ++ [x]) none := by
  have hL := h.list
  obtain ⟨c1, oc, h1, h2⟩ := h.key x rfl
  obtain ⟨hs, hL'⟩ := hL.put_key hr h.b_lt h.text h2
  rcases hL.keys.ptr with h3 | ⟨c', h3, hlo, hck⟩
  · cases h3
  cases h3
  have h8 : (CVal.encode (Ptr.obj c1 oc)).size = 8 := CStr.size_encode_ptr _
  have hb1 := h.bs_lt
  have hb2 := h.b_lt
  refine ⟨?_, _, (fieldIs_zero.mp h1).2, _, hs, { h with
    at_ := h.at_.wr_slot (n := 8) (.inr hlo) (.inl (by omega)) (.inl (by omega)) (Int.le_refl _)
      (by rw [h8]), local_ := (accessOk_wr _ _ _ _ _ _ _ _ _).mpr h.local_, list := hL',
          key := nofun }⟩
  obtain ⟨blk, h4, h5, -⟩ := hck
  rw [blockOf_eq h4] at hr
  rw [← hn]
  exact run_slot h4 h5 (by omega)

/-- The slot after the last value, for the value's reader. -/
theorem Sub.slot {c : Nat} (h : Sub R m rs bs os b o s0 p0 l M s p (.obj c 0) kp vs ks key)
    (hr : 16 * (vs.length + 1) ≤ (blockOf M c).data.size) :
    (Ptr.add (.obj c 0) 16 (vs.length : Int)).run M = .ok (.obj c ((16 * vs.length : Nat) : Int), M)
        ∧
      m.blocks.size ≤ c ∧ AccessOk M c ((16 * vs.length : Nat) : Int) 16 8 true := by
  rcases h.list.vals.ptr with h3 | ⟨c', h3, hlo, blk, h4, h5, h6, h7, h8⟩
  · cases h3
  cases h3
  rw [blockOf_eq h4] at hr
  refine ⟨run_slot h4 h5 (by omega), hlo, ?_⟩
  unfold AccessOk
  rw [h4]
  exact ⟨h5, Int.natCast_nonneg _, by omega, fun _ => h7, .inr ⟨by rw [Int.toNat_natCast]; omega,
      h8⟩⟩

/-- After a value was read into that slot: it is the next of the list's,
once the count is stored. -/
theorem Sub.put_val {c : Nat} {pu : Aeneas.Std.Usize} {be : Nat} {oe : Int}
    {y : Aeneas.Std.I32 × α × Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.Usize}
    (h : Sub R m rs bs os b o s0 p0 l M s pu.val (.obj c 0) kp vs ks none)
    (hr : 16 * (vs.length + 1) ≤ (blockOf M c).data.size) (hbe : be < m.blocks.size)
    (hin : ((Ptr.obj be oe, 4) : Ptr × Nat) ∈ rs) (hn : vs.length + 1 ≤ pu.val)
    (hG : Gives R 16 8 M (.obj c ((16 * vs.length : Nat) : Int)) (.obj bs os) b o s pu
      [(.obj be oe, 4)] 0 M' y) :
    (Mem.load I32 (.obj l 0)).run M' = .ok (SInt.ofInt 32 (vs.length : Int), M') ∧
    ∃ M2, (Mem.store (.obj l 0) (SInt.ofInt 32 ((vs.length + 1 : Nat) : Int) : I32)).run M' =
        .ok ((), M2) ∧
      Sub R m rs bs os b o s0 p0 l M2 y.2.2.1 y.2.2.2.val (.obj c 0) kp (vs ++ [y.2.1]) ks none :=
          by
  obtain ⟨-, hlo, -⟩ := h.slot hr
  obtain ⟨hA, h1, h2, h3, h4⟩ := h.call hlo (fun r hr => by rw [List.mem_singleton.mp hr]; exact
      hin) hG
  obtain ⟨-, -, h5, -, -, -, -, -, -, h6⟩ := hG
  have hb1 := h.bs_lt
  have hb2 := h.b_lt
  obtain ⟨hL, hV⟩ := h.list.put_val hr h5 (fun i j hi hj r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact .inl (by omega)
    · rcases hj with hj | hj
      · exact .inl hj
      · exact .inr (.inl (by push_cast; omega))
    · exact .inl (by omega)
    · exact .inl (by omega)) h4 h2 (h6 rfl).2
  have hloc : AccessOk M' m.blocks.size 0 16 8 true := h5.access h.local_
  obtain ⟨hs, hL2⟩ := hL.count hV h.b_lt (text_here hA.text hA.le)
  rw [List.length_append, List.length_singleton] at hs hL2
  have hll := hL.lo_l
  have h4' : (CVal.encode (SInt.ofInt 32 ((vs.length + 1 : Nat) : Int) : I32)).size = 4 :=
    CStr.size_encode_sint _
  refine ⟨(fieldIs_zero.mp hL.num).2, _, hs,
    { at_ := hA.wr_slot (n := 4) (.inr hll) (.inl (by omega)) (.inl (by omega)) (Int.le_refl _)
        (by rw [h4']), bs_lt := hb1, b_lt := hb2, len := h1, from_ := Nat.le_trans h.from_ h2
      take := h3, local_ := (accessOk_wr _ _ _ _ _ _ _ _ _).mpr hloc, list := hL2
      count := by simp only [List.length_append, List.length_singleton]; omega, key := nofun }⟩

/-- The list made, after its first bracket. -/
theorem Sub.start (hA : At m M rs [m.blocks.size] bs os b o s0.val p) (hbs : bs < m.blocks.size)
    (hb : b < m.blocks.size) (hloc : AccessOk M m.blocks.size 0 16 8 true) (hp : p0 ≤ p)
    {ctx : Ptr} (hc : TallocParent M ctx) (R : Mem → Ptr → α → Prop) :
    ∃ M', (Talloc.ta_zalloc_size ctx (24 : U64)).run M = .ok (.obj M.blocks.size 0, M') ∧
      (∀ loc, (Talloc.ta_dbg_set_loc (.obj M.blocks.size 0) loc).run M' =
        .ok (.obj M.blocks.size 0, M')) ∧
      Sub R m rs bs os b o s0 p0 M.blocks.size M' s0 p .null .null [] [] none := by
  have hlt := accessOk_lt hloc
  refine ⟨_, run_ta_zalloc_size hc _ (by decide), fun loc => s_ta_dbg_set_loc ?_ loc,
    { at_ := hA.push _ fun _ => rfl, bs_lt := hbs, b_lt := hb, len := rfl, from_ := hp, take := rfl
      local_ := (accessOk_push M _ hlt _ _ _ _).mpr hloc
      list := listAt_new rfl rfl rfl rfl rfl (Nat.le_refl _) hlt
      count := Nat.zero_le _, key := nofun }⟩
  unfold TallocOk
  simp only [Array.getElem?_push_size, and_self]

/-- The local ended, on the way out. -/
theorem At.end_one (hA : At m M rs [m.blocks.size] bs os b o s.val p) (hbs : bs < m.blocks.size)
    (hb : b < m.blocks.size) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0]).run M = .ok ((), M') ∧
      At m M' rs [] bs os b o s.val p ∧ M'.blocks.size = M.blocks.size ∧
      ∀ i, i ≠ m.blocks.size → M'.blocks[i]? = M.blocks[i]? :=
  ⟨_, rfl, hA.ends (Nat.le_refl _) (Nat.ne_of_gt hbs) (Nat.ne_of_gt hb), by simp,
    fun _ hi => kill_get_ne M (Ne.symm hi)⟩

/-- The return of 0 after the closing bracket: the node points to the
list, and stays. -/
theorem Sub.finish {β : Type} {S : Nat → Mem → Ptr → α → Prop} {Rv : Mem → Ptr → β → Prop} {v : β}
    {bd : Nat} {od : Int} {es : List (Ptr × Nat)} {pz pu : Aeneas.Std.Usize}
    (h : Sub (Tree.Holds S) m ((.obj bs os, 8) :: (.obj bd od, 16) :: (.obj b o, s0.length) :: es)
      bs os b o s0 pz.val l M s pu.val vp kp vs ks none)
    (mono : ∀ d d' m p v, d ≤ d' → S d m p v → S d' m p v) (hd : AccessOk m bd od 16 8 true)
    (hds : ApartAt (.obj bd od) 16 (.obj bs os) 8)
    (hdt : ApartAt (.obj bd od) 16 (.obj b o) (s0.length + 1)) (t : U32)
    (hn : ks = [] ∨ ks.length = vs.length) (hvn : vs = [] → vp = .null) (hkn : ks = [] → kp = .null)
    (hR : ∀ d m p q V Q, FieldIs m p 8 U32 t → FieldIs m p 0 Ptr q →
      FieldIs m q 0 I32 (SInt.ofInt 32 vs.length) → FieldIs m q 8 Ptr V →
      ArrayAt (S d) m V 16 vs.length vs → FieldIs m q 16 Ptr Q → ArrayAt KeyAt m Q 8 vs.length ks →
      Rv m p v) :
    (Ptr.add (.obj bd od) 1 8).run M = .ok (.obj bd (od + 8), M) ∧
    ∃ M1, (Mem.store (.obj bd (od + 8)) t).run M = .ok ((), M1) ∧
      ∃ M2, (Mem.store (.obj bd od) (Ptr.obj l 0)).run M1 = .ok ((), M2) ∧
        ∃ M3, (Mem.popFrame [.obj m.blocks.size 0]).run M2 = .ok ((), M3) ∧
          Gives Rv 16 8 m (.obj bd od) (.obj bs os) b o s0 pz es 0 M3 (0#i32, v, s, pu) := by
  have hlt := accessOk_lt hd
  have hl : s.val.length = s0.length := h.len
  obtain ⟨h1, M1, h2, M2, h3, hA2, h8, h0, hd2, hk2⟩ := h.at_.put (h.at_.grown.access hd)
    (.inl (.tail _ (.head _))) hds (by rw [hl]; exact hdt) t l 0
  obtain ⟨M3, h4, hA3, hs3, hk3⟩ := hA2.end_one h.bs_lt h.b_lt
  refine ⟨h1, M1, h2, M2, h3, M3, h4, ?_⟩
  have hk : ∀ i, m.blocks.size ≤ i → i ≠ m.blocks.size → i < M.blocks.size →
      M3.blocks[i]? = M.blocks[i]? := fun i hi hi' _ =>
    (hk3 i hi').trans (hk2 i (by omega))
  have hs2 : M.blocks.size ≤ M3.blocks.size := by
    rw [hs3]
    by_contra hc
    -- every block but the node's is where it was
    have h5 : M2.blocks[M.blocks.size - 1]? = M.blocks[M.blocks.size - 1]? := hk2 _ (by
      have := accessOk_lt h.local_
      omega)
    have := accessOk_lt h.local_
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_getElem (by omega)] at h5
    cases h5
  have ht := text_same h.at_.text hA3.text rfl h.at_.le h.at_.le
  have hL := h.list.text hs2 hk ht (Nat.le_refl _)
  have hkd := hk3 bd (by omega)
  exact hA3.gives ((accessOk_local hkd _ _ _ _).mpr hd2) h.len h.from_ h.take
    (hL.node mono (Tree.fieldIs_local hkd h8) (Tree.fieldIs_local hkd h0) hn hvn hkn hR)

end

/-- Where the reader of a list stands at the head of its loop: `io` says
that the list is a map, whose keys are as many as its values. A list with
no value has no array. -/
def Reading {α : Type} (R : Mem → Ptr → α → Prop) (io : Bool) (m : Mem) (rs : List (Ptr × Nat))
    (bs : Nat) (os : Int) (b : Nat) (o : Int) (s0 : Aeneas.Std.Slice Aeneas.Std.U8) (p0 l : Nat)
    (M : Mem) (s : Aeneas.Std.Slice Aeneas.Std.U8) (p : Nat) (vs : List α)
    (ks : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) : Prop :=
  ∃ vp kp, Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks none ∧ (vs = [] → vp = .null) ∧
    (ks = [] → kp = .null) ∧ (if io then ks.length = vs.length else ks = [])

/-- Where the reader of a list has given up. -/
def Stopped (m : Mem) (rs : List (Ptr × Nat)) (bs : Nat) (os : Int) (b : Nat) (o : Int)
    (s0 : Aeneas.Std.Slice Aeneas.Std.U8) (p0 : Nat) (M : Mem) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (p : Nat) : Prop :=
  At m M rs [m.blocks.size] bs os b o s.val p ∧ s.length = s0.length ∧ p0 ≤ p ∧
    s.val.take p0 = s0.val.take p0

theorem Sub.stopped {α : Type} {R : Mem → Ptr → α → Prop} {m : Mem} {rs : List (Ptr × Nat)}
    {bs : Nat} {os : Int} {b : Nat} {o : Int} {s0 s : Aeneas.Std.Slice Aeneas.Std.U8} {p0 p l : Nat}
    {M : Mem} {vp kp : Ptr} {vs : List α} {ks : List (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    {key : Option (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (h : Sub R m rs bs os b o s0 p0 l M s p vp kp vs ks key) :
    Stopped m rs bs os b o s0 p0 M s p := ⟨h.at_, h.len, h.from_, h.take⟩

/-- The return of -1. -/
theorem Stopped.fail {β : Type} {Rv : Mem → Ptr → β → Prop} {v : β} {m : Mem} {bs bd : Nat}
    {os od : Int} {b : Nat} {o : Int} {s0 s : Aeneas.Std.Slice Aeneas.Std.U8} {M : Mem}
    {es : List (Ptr × Nat)} {pz pu : Aeneas.Std.Usize}
    (h : Stopped m ((.obj bs os, 8) :: (.obj bd od, 16) :: (.obj b o, s0.length) :: es) bs os b o s0
      pz.val M s pu.val) (hbs : bs < m.blocks.size) (hb : b < m.blocks.size) :
    ∃ M', (Mem.popFrame [.obj m.blocks.size 0]).run M = .ok ((), M') ∧
      Gives Rv 16 8 m (.obj bd od) (.obj bs os) b o s0 pz es (SInt.ofInt 32 (-1)) M'
        ((-1)#i32, v, s, pu) := by
  obtain ⟨hA, h1, h2, h3⟩ := h
  obtain ⟨M', h4, hA', -⟩ := hA.end_one hbs hb
  exact ⟨M', h4, hA'.gives_none h1 h2 h3⟩

/-- The growth of an array, under `Sim`. -/
theorem _root_.Equiv.Sim.grown {α γ : Type} {P : α → Mem → Aeneas.Std.Result γ → Prop}
    {r : Aeneas.Std.Result γ} {m m1 : Mem} {off : Int} {es : U64} {loc l : Ptr}
    {k : Nat → PUnit → Achates.M α}
    (h : ∀ f, (growAtC off es loc (f + 1) l).run m = .ok (PUnit.unit, m1))
    (hk : Sim P (fun f => k f PUnit.unit) m1 r) :
    Sim P (fun f => growAtC off es loc f l >>= k f) m r := by
  refine Sim.cut (c := fun f => growAtC off es loc f l) (Q := fun _ m2 _ => m2 = m1)
    (Or.inl ⟨1, PUnit.unit, m1, fun f hf => ?_, rfl⟩) ?_
  · obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact h g
  · rintro _ _ rfl
    exact hk

end Equiv.Read

/-! ## The steps of the script -/

/-- The port's side, its tests on known numbers decided. -/
macro "sub_port" : tactic => `(tactic| sim_port [Equiv.Read.port_ne.1, Equiv.Read.port_ne.2.1,
  Equiv.Read.port_ne.2.2, Equiv.Read.port_gt.1, Equiv.Read.port_gt.2.1, Equiv.Read.port_gt.2.2,
  Equiv.Read.port_lt.1, Equiv.Read.port_lt.2, if_true, if_false, Bool.false_eq_true, Bool.not_true,
  Bool.not_false, Equiv.Read.list_values, Equiv.Read.list_keys, not_true_eq_false,
  not_false_eq_true])
