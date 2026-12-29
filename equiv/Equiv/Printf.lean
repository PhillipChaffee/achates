import Equiv.FrameSteps
import Equiv.TaGrow
import Equiv.Contracts
import Equiv.Alloc
import Equiv.AllocLoop
import Equiv.Tactic
import Equiv.LoopTactic
import Equiv.OffsetsCalls
/-!
The template of a function that formats `printf`-style into a talloc
`bstr` (`bstr_xappend_vasprintf`, `bstr_xappend_asprintf`,
`src/equiv/sides/printf.rs`). C formats into the buffer's spare room
through a copy of the `va_list` (`va_copy`, `vsnprintf`, `va_end`); when
the text did not fit, it grows the buffer (`resize_append`) and formats
again through the `va_list` it was handed. The port formats once
(`cprintf::vsnprintf`) and appends. The variadic wrapper starts a
`va_list` and hands it to the first.

The template's theorems are about the two bodies as Achates and Aeneas
emit them, with their callees taken as parameters (`resizeC`,
`vasprintfC`, `asprintfC`, `resizeR`, `vasprintfR`): a generated
theorem shows the emitted functions are these (`rfl`, and a case split
of the port's `?`), then applies the template.

* `PrintfRes`: the C `int` against the port's `Result<i32, PrintfError>`.
* `ArgsApart`: the C strings among the arguments are in other blocks
  than the `struct bstr` and its buffer.
* `resizeC_spec`: `resize_append`, run by the allocation tier's steps.
* `Contract.vaKept`: the clause of `vsnprintf`'s contract on the
  `va_list`s.
* `vasprintf_template`, `asprintf_template`: the two theorems, from the
  contract of `vsnprintf` and its clause on the `va_list`s, and the
  hypothesis that the port's `vsnprintf` gives the text or glibc's error
  (`h_mod`).
* `vasprintf_equal`, `asprintf_equal`: the same, as the generator states
  them.

Only the theorems of this template, and those that name `PrintfRes`,
`ArgsApart` or `Contract.vaKept`, import this module.
-/
namespace Equiv
open Achates

/-! ## `TaGrown` from a frame

The memory of a function with locals, from the caller's `m` with the
frame `fr` pushed (`framed m fr`): a callee or the function itself grew
the buffer (`TaGrown`), and the function's own stores and `va_list`
operations change its locals (`taGrown_modify_same`). -/

theorem parentOf_ne_of_inMem {m : Mem} {q : Ptr} (hq : InMem m q) {i : Nat}
    (hi : m.blocks.size ≤ i) : parentOf q ≠ some i := by
  intro h
  cases q with
  | obj b o =>
    cases h
    have := hq _ _ rfl
    omega
  | _ => cases h

/-- A block of the frame as it was pushed, where the function grew the
buffer since: the buffer and the `struct bstr` are the caller's. -/
theorem taGrown_frame_get {m mc : Mem} {fr : List Block} {p q : Ptr}
    (hg : TaGrown (framed m fr) mc p q) (hp : InMem m p) (hq : InMem m q)
    {j : Nat} {blk : Block} (hj : fr[j]? = some blk) (hpar : blk.parent = none) :
    mc.blocks[m.blocks.size + j]? = some blk := by
  have hjl : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have hi : m.blocks.size + j < (framed m fr).blocks.size := by rw [framed_size]; omega
  obtain ⟨blk', hb', l, r, a, k, d, -, x, par⟩ :=
    hg.2.1 _ hi (parentOf_ne_of_inMem hq (by omega))
  have e : (framed m fr).blocks[m.blocks.size + j] = blk := by
    have := framed_new (m := m) (fr := fr) j
    rw [Array.getElem?_eq_getElem hi, hj] at this
    exact Option.some.inj this
  rw [e] at l r a k d x par
  rw [hb']
  congr 1
  have hdata : blk'.data = blk.data := by
    apply Array.ext_getElem?
    intro i
    apply x i
    cases p with
    | obj pb po =>
      have := hp _ _ rfl
      simp only [ApartAt]
      omega
    | _ => simp [ApartAt]
  have hparent : blk'.parent = blk.parent := by
    rcases par with h | ⟨hs, h, -⟩ | ⟨i, h, -⟩
    · exact h
    · rw [hpar] at h; rw [← h] at hs; cases hs
    · rw [hpar] at h; cases h
  cases blk'
  cases blk
  simp only at l r a k d hdata hparent
  subst l r a k d hdata hparent
  rfl

/-- The same change to a block on both sides of `TaGrown`, where the
block is the same on both and is neither the buffer's nor the `struct
bstr`'s concern. -/
theorem taGrown_modify_same {B mc : Mem} {p q : Ptr} (hg : TaGrown B mc p q) {i : Nat}
    (hi : i < B.blocks.size) (he : mc.blocks[i]? = B.blocks[i]?) (hq : parentOf q ≠ some i)
    (f : Block → Block) :
    TaGrown { B with blocks := B.blocks.modify i f } { mc with blocks := mc.blocks.modify i f } p q := by
  obtain ⟨hsz, hold, hnew⟩ := hg
  have himc : i < mc.blocks.size := by omega
  refine ⟨by simp only [Array.size_modify]; omega, fun k hk hqk => ?_, fun k hk hc hl => ?_⟩
  · simp only [Array.size_modify] at hk
    by_cases hik : i = k
    · subst hik
      refine ⟨f B.blocks[i], ?_, ?_⟩
      · rw [Array.getElem?_modify, if_pos rfl, he, Array.getElem?_eq_getElem hi]
        rfl
      · simp [Array.getElem_modify]
    · obtain ⟨blk', hb', rest⟩ := hold k hk hqk
      refine ⟨blk', ?_, ?_⟩
      · rw [Array.getElem?_modify, if_neg hik, hb']
      · simp only [Array.getElem_modify, if_neg hik]
        simpa only [Array.size_modify] using rest
  · simp only [Array.size_modify] at hk hc
    have hik : i ≠ k := by
      rintro rfl
      rcases hc with hc | hc
      · omega
      · exact hq hc
    simp only [Array.getElem_modify, if_neg hik] at hl ⊢
    exact hnew k hk hc hl

/-- A store into a local of the frame, or a `va_list` operation on one. -/
theorem taGrown_frame_modify {m mc : Mem} {fr : List Block} {p q : Ptr}
    (hg : TaGrown (framed m fr) mc p q) (hp : InMem m p) (hq : InMem m q)
    {j : Nat} {blk : Block} (hj : fr[j]? = some blk) (hpar : blk.parent = none)
    (f : Block → Block) :
    TaGrown (framed m (fr.modify j f))
      { mc with blocks := mc.blocks.modify (m.blocks.size + j) f } p q := by
  have hjl : j < fr.length := (List.getElem?_eq_some_iff.mp hj).1
  have := taGrown_modify_same hg (i := m.blocks.size + j) (by rw [framed_size]; omega)
    (by rw [taGrown_frame_get hg hp hq hj hpar, framed_new, hj])
    (parentOf_ne_of_inMem hq (by omega)) f
  rwa [framed_modify] at this

/-! ## A callee that writes only into the buffer's spare room -/

/-- The region `r` lies in the buffer at `q` past its first `n` bytes, or
is empty. -/
def InSpare (q : Ptr) (n : Nat) (r : Ptr × Nat) : Prop :=
  r.2 = 0 ∨ ∃ b o, r.1 = .obj b o ∧ q = .obj b 0 ∧ (n : Int) ≤ o

theorem apart_of_inSpare_other {q : Ptr} {n : Nat} {r : Ptr × Nat} (h : InSpare q n r) {i : Nat}
    (hi : parentOf q ≠ some i) (j : Nat) : ApartAt (.obj i j) 1 r.1 r.2 := by
  rcases r with ⟨r, k⟩
  rcases h with h | ⟨b, o, hr, hq, -⟩
  · simp only at h
    subst h
    cases r with
    | obj b o => simp only [ApartAt]; omega
    | _ => simp [ApartAt]
  · simp only at hr
    subst hr hq
    simp only [ApartAt]
    left
    intro he
    exact hi (by simp [parentOf, he])

theorem apart_of_inSpare_low {b : Nat} {n : Nat} {r : Ptr × Nat} (h : InSpare (.obj b 0) n r)
    {j : Nat} (hj : j < n) : ApartAt (.obj b j) 1 r.1 r.2 := by
  rcases r with ⟨r, k⟩
  rcases h with h | ⟨b', o, hr, hq, hn⟩
  · simp only at h
    subst h
    cases r with
    | obj b o => simp only [ApartAt]; omega
    | _ => simp [ApartAt]
  · simp only at hr
    subst hr
    simp only [ApartAt]
    omega

/-- The block `i`, apart from every region, is the same after. -/
theorem unchangedIn_get {mc mc' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn mc mc' rs)
    {i : Nat} {blk : Block} (hb : mc.blocks[i]? = some blk)
    (ha : ∀ r ∈ rs, ∀ j : Nat, ApartAt (.obj i j) 1 r.1 r.2) : mc'.blocks[i]? = some blk := by
  have hi : i < mc.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have e : mc.blocks[i] = blk := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb)
  obtain ⟨blk', hb', hw, -, hd⟩ := hu.2.1 i hi
  rw [hb', ← e]
  congr 1
  have hdata : blk'.data = mc.blocks[i].data :=
    Array.ext_getElem? fun j => hd j fun r hr => ha r hr j
  rw [← hw, ← hdata]

theorem taGrown_unchangedIn {B mc mc' : Mem} {p q : Ptr} {rs : List (Ptr × Nat)}
    (hg : TaGrown B mc p q) (hu : UnchangedIn mc mc' rs) {n : Nat}
    (hrs : ∀ r ∈ rs, InSpare q n r) : TaGrown B mc' p q := by
  obtain ⟨hsz, hold, hnew⟩ := hg
  refine ⟨Nat.le_trans hsz hu.1, fun i hi hq => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', rest⟩ := hold i hi hq
    exact ⟨blk', unchangedIn_get hu hb' fun r hr j => apart_of_inSpare_other (hrs r hr) hq j, rest⟩
  · by_cases h1 : i < mc.blocks.size
    · obtain ⟨blk', hb', hw, -, -⟩ := hu.2.1 i h1
      have e : mc'.blocks[i] = blk' :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb')
      rw [e] at hl ⊢
      have hl' : mc.blocks[i].live = true := by rw [← hw]; exact hl
      have := hnew i h1 hc hl'
      rw [← hw] at this
      exact this
    · rw [hu.2.2 i hi (by omega)] at hl
      cases hl

theorem region_unchangedIn {mc mc' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn mc mc' rs)
    {r : Ptr} {bs : List Aeneas.Std.U8} (hr : Region mc r bs)
    (ha : ∀ b o, r = .obj b o → ∀ x ∈ rs, ∀ j : Nat, ApartAt (.obj b j) 1 x.1 x.2) :
    Region mc' r bs := by
  obtain ⟨b, off, blk, rfl, hb, rest⟩ := hr
  exact ⟨b, off, blk, rfl, unchangedIn_get hu hb (ha b off rfl), rest⟩

/-- The buffer's bytes in its spare room, written by a callee, after
its first bytes: the buffer holds both. -/
theorem region_append {m : Mem} {b : Nat} {v w : List Aeneas.Std.U8}
    (hv : Region m (.obj b 0) v) (hw : Region m (.obj b v.length) w) : Region m (.obj b 0) (v ++ w) := by
  obtain ⟨b1, o1, blk1, he1, hb1, hl1, h01, hn1, hx1⟩ := hv
  obtain ⟨b2, o2, blk2, he2, hb2, hl2, h02, hn2, hx2⟩ := hw
  simp only [Ptr.obj.injEq] at he1 he2
  obtain ⟨rfl, rfl⟩ := he1
  obtain ⟨rfl, rfl⟩ := he2
  rw [hb1] at hb2
  cases hb2
  refine ⟨_, 0, blk1, rfl, hb1, hl1, le_refl _, ?_, fun i hi => ?_⟩
  · simp only [List.length_append, Nat.cast_add, Int.zero_add] at hn2 ⊢
    omega
  · rw [List.length_append] at hi
    by_cases h : i < v.length
    · rw [List.getElem_append_left h]
      exact hx1 i h
    · have := hx2 (i - v.length) (by omega)
      rw [List.getElem_append_right (by omega)]
      simp only [Int.toNat_zero, Nat.zero_add] at this ⊢
      rw [show (v.length : Int).toNat + (i - v.length) = i by omega] at this
      exact this

/-! ## The `va_list` operations -/

namespace Printf

/-- The bytes of a `va_list` object that holds the list `n`. -/
def vaBytes (n : Nat) : Array MByte := Array.ofFn (n := VaList.size) fun i => .va n i.val

theorem run_va_call (m : Mem) :
    VaList.call.run m = .ok (m.vaCalls, { m with vaCalls := m.vaCalls + 1 }) := rfl

theorem peek_congr {m m' : Mem} {b : Nat} {o : Int} (h : m'.blocks[b]? = m.blocks[b]?) :
    VaList.peek m' (.obj b o) = VaList.peek m (.obj b o) := by
  simp only [VaList.peek, h]

theorem peek_vaBytes {m : Mem} {b n : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hl : blk.live = true) (hd : blk.data = vaBytes n) : VaList.peek m (.obj b 0) = some n := by
  have hall : (List.range VaList.size).all (fun i => (vaBytes n)[i]? == some (MByte.va n i)) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    simp [vaBytes, hi]
  have h0 : (vaBytes n)[0]? = some (MByte.va n 0) := by simp [vaBytes, VaList.size]
  have hx : (vaBytes n).extract 0 (0 + VaList.size) = vaBytes n := by
    simp [vaBytes, VaList.size]
  simp only [VaList.peek, hb, hl, hd, Bool.not_true, Bool.false_or, Int.toNat_zero]
  rw [if_neg (by decide), hx, h0]
  simp only
  rw [if_pos ⟨by simp [vaBytes], hall⟩]

theorem peek_undef {m : Mem} {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk)
    (hd : blk.data = Array.replicate VaList.size .undef) : VaList.peek m (.obj b 0) = none := by
  simp only [VaList.peek, hb, hd]
  split
  · rfl
  · simp [VaList.size]

/-- A run of `x` that returns or is undefined. -/
def OkOrUb {α : Type} (x : Except Err (α × Mem)) (a : α) (m' : Mem) : Prop :=
  x = .ok (a, m') ∨ ∃ s, x = .error (.ub s)

theorem agree_okOrUb {α α' β : Type} {R : α' → Mem → β → Prop} {x : Except Err (α × Mem)}
    {a : α} {m' : Mem} {f : α × Mem → Except Err (α' × Mem)} {r : Aeneas.Std.Result β}
    (h : OkOrUb x a m') (hk : Agree R (f (a, m')) r) : Agree R (x >>= f) r := by
  rcases h with rfl | ⟨s, rfl⟩
  · exact hk
  · exact Or.inr (Or.inl ⟨_, rfl, trivial⟩)

theorem run_mapConst {α β : Type} (x : M α) (b : β) (m : Mem) :
    (Functor.mapConst b x).run m = (x.run m) >>= fun p => .ok (b, p.2) := by
  show (do let p ← x.run m; pure (Function.const α b p.1, p.2)) = _
  rfl

theorem run_held {mc : Mem} {p : Ptr} {what : String} {n : Nat} {l : VaState}
    (hpeek : VaList.peek mc p = some n) (hl : mc.vaLists[n]? = some l) (hend : l.ended = false) :
    OkOrUb ((VaList.held what p).run mc) (n, l) mc := by
  cases p with
  | obj b o =>
    unfold VaList.held
    by_cases ha : AccessOk mc b o VaList.size VaList.align false
    · left
      simp only [StateT.run_bind, discard, Functor.discard, run_mapConst]
      rw [s_loadBytes ha]
      simp only [Equiv.except_bind_ok, StateT.run_get, Equiv.except_pure]
      simp only [hpeek, hl, hend, Bool.false_eq_true, ↓reduceIte]
      rfl
    · right
      obtain ⟨s, hs⟩ := access_ub ha
      simp only [StateT.run_bind, discard, Functor.discard, run_mapConst, Mem.loadBytes, hs,
        Equiv.except_bind_error]
      exact ⟨s, rfl⟩
  | _ => simp [VaList.peek] at hpeek

theorem accessOk_va {mc : Mem} {db : Nat} {dblk : Block} (hd : mc.blocks[db]? = some dblk)
    (hdl : dblk.live = true) (hds : dblk.data.size = VaList.size) (hdro : dblk.readonly = false)
    (hdal : dblk.align % 8 = 0) (w : Bool) (al : Nat) (hal : al = 1 ∨ al = 8) :
    AccessOk mc db 0 VaList.size al w := by
  unfold AccessOk
  rw [hd]
  refine ⟨hdl, le_refl _, by simp [hds], fun _ => hdro, ?_⟩
  rcases hal with rfl | rfl
  · exact .inl (le_refl _)
  · exact .inr ⟨by simp, hdal⟩

theorem run_fresh_none {m : Mem} {p : Ptr} (what : String) (l : VaState)
    (hp : VaList.peek m p = none) :
    (VaList.fresh what p l).run m =
      (Mem.storeBytes p (vaBytes m.vaLists.size) VaList.align).run { m with vaLists := m.vaLists.push l } := by
  simp only [VaList.fresh, StateT.run_bind, StateT.run_get, pure_bind, hp, StateT.run_modify]
  rfl

theorem run_va_copy {mc : Mem} {db : Nat} {dblk : Block} {src : Ptr} {c n : Nat} {l : VaState}
    (hd : mc.blocks[db]? = some dblk) (hdl : dblk.live = true)
    (hdd : dblk.data = Array.replicate VaList.size .undef) (hdro : dblk.readonly = false)
    (hdal : dblk.align % 8 = 0)
    (hpeek : VaList.peek mc src = some n) (hl : mc.vaLists[n]? = some l) (hend : l.ended = false)
    (hsp : l.spent = false) :
    OkOrUb ((VaList.copy (.obj db 0) src c).run mc) ()
      { mc with vaLists := mc.vaLists.push { args := l.args, pos := l.pos, owner := c },
                blocks := mc.blocks.modify db fun blk =>
                  { blk with data := write blk.data 0 (vaBytes mc.vaLists.size) } } := by
  unfold VaList.copy
  simp only [StateT.run_bind]
  rcases run_held (what := "va_copy") hpeek hl hend with h | ⟨s, h⟩
  · rw [h]
    left
    simp only [Equiv.except_bind_ok, hsp, Bool.false_eq_true, ↓reduceIte]
    rw [run_fresh_none _ _ (peek_undef hd hdd)]
    have ha : AccessOk { mc with vaLists := mc.vaLists.push { args := l.args, pos := l.pos, owner := c } }
        db 0 (vaBytes mc.vaLists.size).size VaList.align true := by
      rw [show (vaBytes mc.vaLists.size).size = VaList.size from Array.size_ofFn]
      exact accessOk_va (mc := { mc with vaLists := mc.vaLists.push _ }) hd hdl
        (by rw [hdd, Array.size_replicate]) hdro hdal true VaList.align (.inr rfl)
    rw [s_storeBytes ha]
    rfl
  · right
    rw [h]
    exact ⟨s, rfl⟩

theorem run_held_any {mc : Mem} {p : Ptr} {what : String} {n : Nat}
    (hpeek : VaList.peek mc p = some n) :
    (∃ s, (VaList.held what p).run mc = .error (.ub s)) ∨
      ∃ l, mc.vaLists[n]? = some l ∧ l.ended = false ∧
        (VaList.held what p).run mc = .ok ((n, l), mc) := by
  cases hl : mc.vaLists[n]? with
  | some l =>
    cases he : l.ended with
    | false =>
      rcases run_held (what := what) hpeek hl he with h | h
      · exact .inr ⟨l, rfl, he, h⟩
      · exact .inl h
    | true =>
      left
      cases p with
      | obj b o =>
        unfold VaList.held
        by_cases ha : AccessOk mc b o VaList.size VaList.align false
        · simp only [StateT.run_bind, discard, Functor.discard, run_mapConst]
          rw [s_loadBytes ha]
          simp only [Equiv.except_bind_ok, StateT.run_get, pure_bind]
          simp only [hpeek, hl, he, ↓reduceIte]
          exact ⟨_, rfl⟩
        · obtain ⟨s, hs⟩ := access_ub ha
          simp only [StateT.run_bind, discard, Functor.discard, run_mapConst, Mem.loadBytes, hs,
            Equiv.except_bind_error]
          exact ⟨s, rfl⟩
      | _ => simp [VaList.peek] at hpeek
  | none =>
    left
    cases p with
    | obj b o =>
      unfold VaList.held
      by_cases ha : AccessOk mc b o VaList.size VaList.align false
      · simp only [StateT.run_bind, discard, Functor.discard, run_mapConst]
        rw [s_loadBytes ha]
        simp only [Equiv.except_bind_ok, StateT.run_get, pure_bind]
        simp only [hpeek, hl]
        exact ⟨_, rfl⟩
      · obtain ⟨s, hs⟩ := access_ub ha
        simp only [StateT.run_bind, discard, Functor.discard, run_mapConst, Mem.loadBytes, hs,
          Equiv.except_bind_error]
        exact ⟨s, rfl⟩
    | _ => simp [VaList.peek] at hpeek

/-- `va_end` on a local `va_list` object that holds the list `n`: the
list ended and the object undefined, or undefined behaviour (the list
is gone or ended, or another call made it). -/
theorem run_va_end {mc : Mem} {db : Nat} {dblk : Block} {c n : Nat}
    (hd : mc.blocks[db]? = some dblk) (hdl : dblk.live = true) (hdd : dblk.data = vaBytes n)
    (hdro : dblk.readonly = false) (hdal : dblk.align % 8 = 0) :
    OkOrUb ((VaList.end (.obj db 0) c).run mc) ()
      { mc with vaLists := mc.vaLists.modify n fun l => { l with ended := true },
                blocks := mc.blocks.modify db fun blk =>
                  { blk with data := write blk.data 0 (Array.replicate VaList.size .undef) } } := by
  unfold VaList.end
  simp only [StateT.run_bind]
  rcases run_held_any (what := "va_end") (peek_vaBytes hd hdl hdd) with ⟨s, h⟩ | ⟨l, hl, he, h⟩
  · right
    rw [h]
    exact ⟨s, rfl⟩
  · rw [h]
    simp only [Equiv.except_bind_ok]
    by_cases ho : (l.owner != c) = true
    · right
      simp only [ho, ↓reduceIte, StateT.run_bind]
      exact ⟨_, rfl⟩
    · left
      simp only [ho, Bool.false_eq_true, ↓reduceIte]
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, Mem.undefine, Mem.fill]
      have ha : AccessOk { mc with vaLists := mc.vaLists.modify n fun l => { l with ended := true } }
          db 0 (Array.replicate VaList.size MByte.undef).size 1 true := by
        rw [Array.size_replicate]
        exact accessOk_va (mc := { mc with vaLists := mc.vaLists.modify n _ }) hd hdl
          (by rw [hdd]; exact Array.size_ofFn) hdro hdal true 1 (.inl rfl)
      rw [s_storeBytes ha]
      rfl

/-- What `VaList.passing` does after its call: marks the list `p` held
before the call spent, if the call read from it. -/
def spentIf (b : Option (Nat × Nat)) (m1 : Mem) : Mem :=
  match b with
  | some (n, pos) =>
    if (m1.vaLists[n]?.map (·.pos != pos)).getD false = true then
      { m1 with vaLists := m1.vaLists.modify n fun l => { l with spent := true } }
    else m1
  | none => m1

theorem run_passing {α : Type} (p : Ptr) (x : M α) (mc : Mem) :
    (VaList.passing p x).run mc = (x.run mc) >>= fun q =>
      .ok (q.1, spentIf ((VaList.peek mc p).bind fun n => mc.vaLists[n]?.map fun l => (n, l.pos)) q.2) := by
  unfold VaList.passing
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hx : x.run mc with
  | error e => rfl
  | ok q =>
    obtain ⟨r, m1⟩ := q
    simp only [Equiv.except_bind_ok]
    cases hb : (VaList.peek mc p).bind fun n => mc.vaLists[n]?.map fun l => (n, l.pos) with
    | none => rfl
    | some np =>
      obtain ⟨n, pos⟩ := np
      simp only [StateT.run_bind, StateT.run_get, pure_bind, spentIf]
      split
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
        rfl
      · rfl

theorem spentIf_blocks (b : Option (Nat × Nat)) (m1 : Mem) : (spentIf b m1).blocks = m1.blocks := by
  unfold spentIf; split <;> (try split) <;> rfl

theorem spentIf_vaArgs (b : Option (Nat × Nat)) (m1 : Mem) : (spentIf b m1).vaArgs = m1.vaArgs := by
  unfold spentIf; split <;> (try split) <;> rfl

theorem spentIf_vaLists_other {b : Option (Nat × Nat)} {m1 : Mem} {i : Nat}
    (hi : ∀ n pos, b = some (n, pos) → n ≠ i) : (spentIf b m1).vaLists[i]? = m1.vaLists[i]? := by
  unfold spentIf
  split
  · rename_i n pos
    split
    · simp only
      rw [Array.getElem?_modify, if_neg (hi n pos rfl)]
    · rfl
  · rfl

theorem run_checkEnded (c : Nat) (m : Mem) : OkOrUb ((VaList.checkEnded c).run m) () m := by
  unfold VaList.checkEnded
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · right
    exact ⟨_, rfl⟩
  · left
    rfl

end Printf

end Equiv

/-! ## The two bodies, their callees taken as parameters -/

namespace Equiv.Printf
open Achates

/-- `resize_append`'s body, the four string literals it names abstracted. -/
def resizeC (a1 a2 a3 a4 : Ptr) (talloc_ctx : Ptr) (s : Ptr) (append_min : U64) : M Unit := do
  let mut talloc_ctx_v : Ptr := talloc_ctx
  let mut s_v : Ptr := s
  let mut append_min_v : U64 := append_min
  let t1 : Ptr ← Mem.load Ptr s_v
  let t2 : U64 ← Talloc.ta_get_size t1
  let mut size_1 : U64 := t2
  let t3 : Ptr ← Ptr.add s_v 1 8
  let t4 : U64 ← Mem.load U64 t3
  let mut t5 : Unit := default
  if (decide (t4 ≤ size_1)) then
    t5 := ()
  else
    Libc.«__assert_fail» a1 a2 (SInt.toU 32 (364 : I32)) a3
    t5 := ()
  let t6 : Ptr ← Ptr.add s_v 1 8
  let t7 : U64 ← Mem.load U64 t6
  if (decide (append_min_v > (size_1 - t7))) then
    if (decide (append_min_v < size_1)) then
      append_min_v := size_1
    let t8 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
    let mut t10 : Bool := true
    if !(decide (size_1 ≥ t8)) then
      let t9 : U64 ← UInt.div (18446744073709551615 : U64) (SInt.toU 64 (2 : I32))
      t10 := (decide (append_min_v ≥ t9))
    if t10 then
      Libc.abort
    let t11 : Ptr ← Mem.load Ptr s_v
    let t12 : Ptr ← Talloc.ta_xrealloc_size talloc_ctx_v t11 (size_1 + append_min_v)
    let t13 : Ptr ← Talloc.ta_dbg_set_loc t12 a4
    Mem.store s_v t13
  pure ()

/-- `bstr_xappend_vasprintf`'s body: `resize` is `resize_append`, `vsn`
libc's `vsnprintf`. -/
def vasprintfC (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr) (ap : Ptr) : M I32 := do
  let «va call» ← VaList.call
  let size_1 ← Mem.alloca 4 4
  let copy_2 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    let mut fmt_v : Ptr := fmt
    let mut ap_v : Ptr := ap
    Mem.undefine size_1 4
    Mem.undefine copy_2 24
    VaList.copy copy_2 ap_v «va call»
    let t1 : Ptr ← Mem.load Ptr s_v
    let t2 : U64 ← Talloc.ta_get_size t1
    let t3 : Ptr ← Ptr.add s_v 1 8
    let t4 : U64 ← Mem.load U64 t3
    let mut avail_3 : U64 := (t2 - t4)
    let t5 : Ptr ← Mem.load Ptr s_v
    let mut t10 : Ptr := default
    if (t5 != Ptr.null) then
      let t6 : Ptr ← Mem.load Ptr s_v
      let t7 : Ptr ← Ptr.add s_v 1 8
      let t8 : U64 ← Mem.load U64 t7
      let t9 : Ptr ← Ptr.add t6 1 (UInt.toInt t8)
      t10 := t9
    else
      t10 := Ptr.null
    let mut dest_4 : Ptr := t10
    let t11 : I32 ← VaList.passing copy_2 (vsn dest_4 avail_3 fmt_v copy_2)
    Mem.store size_1 t11
    VaList.end copy_2 «va call»
    let t12 : I32 ← Mem.load I32 size_1
    if (decide (t12 < (0 : I32))) then
      let t13 : I32 ← Mem.load I32 size_1
      return t13
    let mut t16 : Bool := true
    if !(decide (avail_3 < (SInt.toU 64 (1 : I32)))) then
      let t14 : I32 ← Mem.load I32 size_1
      let t15 : I32 ← SInt.add t14 (1 : I32)
      t16 := (decide ((SInt.toU 64 t15) > avail_3))
    if t16 then
      let t17 : I32 ← Mem.load I32 size_1
      let t18 : I32 ← SInt.add t17 (1 : I32)
      resize talloc_ctx_v s_v (SInt.toU 64 t18)
      let t19 : Ptr ← Mem.load Ptr s_v
      let t20 : Ptr ← Ptr.add s_v 1 8
      let t21 : U64 ← Mem.load U64 t20
      let t22 : Ptr ← Ptr.add t19 1 (UInt.toInt t21)
      let t23 : I32 ← Mem.load I32 size_1
      let t24 : I32 ← SInt.add t23 (1 : I32)
      let t25 : I32 ← VaList.passing ap_v (vsn t22 (SInt.toU 64 t24) fmt_v ap_v)
      pure ()
    let t26 : Ptr ← Ptr.add s_v 1 8
    let t27 : U64 ← Mem.load U64 t26
    let t28 : I32 ← Mem.load I32 size_1
    let t29 : U64 := (t27 + (SInt.toU 64 t28))
    Mem.store t26 t29
    let t30 : I32 ← Mem.load I32 size_1
    return t30
    : M I32)
  Mem.popFrame [size_1, copy_2]
  VaList.checkEnded «va call»
  pure result

/-- `bstr_xappend_asprintf`'s body: `inner` is `bstr_xappend_vasprintf`. -/
def asprintfC (inner : Ptr → Ptr → Ptr → Ptr → M I32) (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr)
    («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I32 ← (do
    let mut talloc_ctx_v : Ptr := talloc_ctx
    let mut s_v : Ptr := s
    let mut fmt_v : Ptr := fmt
    Mem.undefine ap_1 24
    VaList.start ap_1 «va args» «va call»
    let t1 : I32 ← VaList.passing ap_1 (inner talloc_ctx_v s_v fmt_v ap_1)
    let mut ret_2 : I32 := t1
    VaList.end ap_1 «va call»
    return ret_2
    : M I32)
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result


/-! ## `resize_append` -/

/-- The buffer `q` is a talloc allocation the C side may write, of `n`
bytes or more. -/
def Room (m : Mem) (q : Ptr) (n : Nat) : Prop :=
  ∃ b blk, q = .obj b 0 ∧ m.blocks[b]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧
    blk.readonly = false ∧ n ≤ blk.data.size

theorem room_block {M : Mem} {b n : Nat} (hb : b < M.blocks.size)
    (hl : (blockOf M b).live = true) (hk : (blockOf M b).kind = .talloc)
    (hr : (blockOf M b).readonly = false) (h : n ≤ (blockOf M b).data.size) : Room M (.obj b 0) n := by
  refine ⟨b, blockOf M b, rfl, ?_, hl, hk, hr, h⟩
  simp [blockOf, Array.getElem?_eq_getElem hb]

/-- The `struct bstr` after `resize_append`: `taBstr_next` with the room
the buffer has and the lists beside the memory. -/
theorem resize_next {M m : Mem} {sb : Nat} {o : Int} {w : List Aeneas.Std.U8} {q0 : Ptr} (q : Ptr)
    {k k2 : Nat}
    (hd0 : CVal.decode (α := Ptr) ((blockOf M sb).data.extract o.toNat (o.toNat + 8)) = .ok q)
    (hslot : AccessOk M sb o 16 8 true)
    (hd8 : CVal.decode (α := U64) ((blockOf M sb).data.extract (o + 8).toNat ((o + 8).toNat + 8)) =
      .ok (UInt.ofNat 64 w.length))
    (hbuf : TaBuf M q w) (hob : OtherBlock (.obj sb o) q) (hfits : TaFits M q k)
    (hfresh : TaFresh m q0 q) (hroom : Room M q k2) :
    ∃ q', TaBstr M (.obj sb o) q' w ∧ TaFits M q' k ∧ TaFresh m q0 q' ∧ Room M q' k2 :=
  ⟨q, taBstr_of hslot hd0 hd8 hbuf hob, hfits, hfresh, hroom⟩

set_option maxHeartbeats 4000000 in
/-- `resize_append (ctx, s, n)` on a `struct bstr` of the bytes `v`: the
buffer is the one before or a new one, of `v.length + n` bytes or more,
that still fits (`TaFits`), and nothing beside the memory changed. -/
theorem resizeC_spec (a1 a2 a3 a4 : Ptr) {m : Mem} {ctx s q : Ptr} {v : List Aeneas.Std.U8} {n : U64}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v) (h_s_fits : TaFits m q v.length)
    (hn : v.length + n.toNat < 2 ^ 22) (hn1 : 1 ≤ n.toNat) :
    Agree (fun _ m' _ => TaGrown m m' s q ∧ (∃ q', TaBstr m' s q' v ∧
        TaFits m' q' (v.length + n.toNat - 1) ∧ TaFresh m q q' ∧ Room m' q' (v.length + n.toNat)) ∧
        m'.vaArgs = m.vaArgs ∧ m'.vaLists = m.vaLists)
      ((resizeC a1 a2 a3 a4 ctx s n).run m) (.ok ()) := by
  unfold resizeC
  simp only [StateT.run_bind]
  simp only [Achates.UInt.toNat] at hn hn1 ⊢
  tabuf_open
  all_goals (repeat' (sym_running; alloc_step))
  all_goals (
    simp only [Equiv.agree_ok_ok, and_true]
    refine ⟨?_, ?_⟩
    · tabuf_grown
    · apply Equiv.Printf.resize_next
      case hd0 => (tabuf_mem; try rfl)
      case hslot => tabuf_side
      case hd8 => (tabuf_mem
                   all_goals (try simp only [Except.ok.injEq])
                   all_goals (try simp only [equiv_nat, Achates.UInt.mk.injEq, List.length_append] at *)
                   all_goals omega)
      case hbuf => first
        | exact .inl ⟨rfl, rfl⟩
        | exact .inl ⟨rfl, by assumption⟩
        | (apply Equiv.taBuf_block
           all_goals (tabuf_mem; try tabuf_arith)
           all_goals (first | rfl | simp))
      case hob => first
        | exact Equiv.otherBlock_null _
        | (apply Equiv.otherBlock_obj; omega)
      case hfits => first
        | exact Equiv.taFits_null _ _
        | (apply Equiv.taFits_block
           all_goals (tabuf_mem; try tabuf_arith))
      case hfresh => first
        | exact Equiv.taFresh_self _ _
        | exact Equiv.taFresh_null _ _
        | (apply Equiv.taFresh_new; tabuf_side)
      case hroom => (apply Equiv.Printf.room_block
                     all_goals (tabuf_mem; try tabuf_arith)))


end Equiv.Printf

namespace Equiv.Printf
open Aeneas Aeneas.Std Result ControlFlow Error

/-- The port's `resize_append`: the length asked for is below
`usize::MAX / 2`. -/
def resizeR (append_min : Usize) : Result Unit := do
  let i ← core.num.Usize.MAX / 2#usize
  massert (append_min < i)

/-- The port's `bstr_xappend_vasprintf`: `g` is `cprintf::vsnprintf`,
`rr` is `resize_append`. -/
def vasprintfR {A E : Type} (g : Slice Std.U8 → Slice A → Result (core.result.Result (alloc.vec.Vec Std.U8) E))
  (rr : Std.Usize → Result Unit)
  (s : alloc.vec.Vec Std.U8) (fmt : Slice Std.U8)
  (args : Slice A) :
  Result ((core.result.Result Std.I32 E) × (alloc.vec.Vec
    Std.U8))
  := do
  let r ← g fmt args
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let size := alloc.vec.Vec.len val
    let i ← size + 1#usize
    rr i
    let s1 := alloc.vec.Vec.deref val
    let s2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 s s1
    let i1 ← lift (UScalar.hcast .I32 size)
    ok (core.result.Result.Ok i1, s2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Std.I32 (core.convert.FromSame E) residual
    ok (r1, s)

end Equiv.Printf

namespace Equiv.Printf
open Aeneas Aeneas.Std

section
variable {A E : Type} {g : Slice U8 → Slice A → Result (core.result.Result (alloc.vec.Vec U8) E)}
  {rr : Usize → Result Unit} {v : alloc.vec.Vec U8} {sf : Slice U8} {cs : Slice A}

theorem vasprintfR_fail {e : Error} (h : g sf cs = .fail e) : vasprintfR g rr v sf cs = .fail e := by
  unfold vasprintfR
  rw [h]
  exact Aeneas.Std.bind_tc_fail _ _

theorem vasprintfR_div (h : g sf cs = .div) : vasprintfR g rr v sf cs = .div := by
  unfold vasprintfR
  rw [h]
  exact Aeneas.Std.bind_tc_div _

theorem vasprintfR_err {e : E} (h : g sf cs = .ok (.Err e)) :
    vasprintfR g rr v sf cs = .ok (.Err e, v) := by
  unfold vasprintfR
  simp [h, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- Where the port formats the text `t` and returns: its count is the
length of `t`, cast to `i32`, and the bytes are those before and `t`. -/
theorem vasprintfR_ok_inv {t : alloc.vec.Vec U8} {y : core.result.Result I32 E × alloc.vec.Vec U8}
    (h : g sf cs = .ok (.Ok t)) (hy : vasprintfR g rr v sf cs = .ok y) :
    y.1 = .Ok (UScalar.hcast .I32 (alloc.vec.Vec.len t)) ∧ y.2.val = v.val ++ t.val := by
  unfold vasprintfR at hy
  obtain ⟨r, hr, hy⟩ := Equiv.r_bind_ok hy
  rw [h] at hr
  cases Aeneas.Std.Result.ok_injective hr
  obtain ⟨cf, hcf, hy⟩ := Equiv.r_bind_ok hy
  change Result.ok (core.ops.control_flow.ControlFlow.Continue t) = _ at hcf
  cases Aeneas.Std.Result.ok_injective hcf
  obtain ⟨i, -, hy⟩ := Equiv.r_bind_ok hy
  obtain ⟨u, -, hy⟩ := Equiv.r_bind_ok hy
  obtain ⟨s2, hs2, hy⟩ := Equiv.r_bind_ok hy
  obtain ⟨i1, hi1, hy⟩ := Equiv.r_bind_ok hy
  cases Aeneas.Std.Result.ok_injective hy
  refine ⟨by rw [Equiv.r_lift_ok hi1], ?_⟩
  unfold alloc.vec.Vec.extend_from_slice at hs2
  split at hs2
  · obtain ⟨s', hs', hs2⟩ := Equiv.r_bind_ok hs2
    cases Aeneas.Std.Result.ok_injective hs2
    rw [Equiv.list_clone_u8] at hs'
    cases Aeneas.Std.Result.ok_injective hs'
    simp [alloc.vec.Vec.deref]
  · exact absurd hs2 Aeneas.Std.fail_not_ok

/-- The port's `resize_append` returns for every length below `2^22`. -/
theorem resizeR_ok (i : Usize) (hi : i.val < 2 ^ 22) : resizeR i = .ok () := by
  unfold resizeR
  have hmax := Equiv.usize_max_ge
  rw [Equiv.r_udiv _ _ (by decide)]
  simp only [Aeneas.Std.bind_ok]
  rw [Aeneas.Std.massert, if_pos]
  simp only [equiv_nat] at *
  omega

end

end Equiv.Printf

/-! ## The relations and the contract's clause -/

namespace Equiv
open Achates

/-- The `int` a printf-style function returns, against the port's
`Result<i32, E>`: the port's count where it returns one, and -1 where it
returns an error. -/
def PrintfRes {E : Type} (r : I32) : Aeneas.Std.core.result.Result Aeneas.Std.I32 E → Prop
  | .Ok n => n = i32 r
  | .Err _ => SInt.toInt r = -1

/-- Each C string among the variadic arguments `args` is in another block
than the `struct bstr` at `p` and its buffer at `q` (`TaApartPtr`), as
Rust's borrow rules make the `&mut Vec<u8>` and the `&[u8]` an argument
holds. -/
def ArgsApart (p q : Ptr) (args : List VArg) : Prop :=
  ∀ x ∈ args, ∀ t r, x = .ptr t r → TaApartPtr p q r

namespace Contract

/-- The clause of `vsnprintf`'s contract (`Contract.vsnprintf`) on the
`va_list`s, about libc's `f`: where `f buf size fmt ap` returns, the
arguments of every variadic call are still there, every `va_list` but
the one it is handed is as it was, and that one, though its position may
move, keeps its owner and is not ended. glibc's `vsnprintf` reads its
arguments through the list it is handed and touches no other. Checked
against glibc on x86-64 by
`docs/research/contract-check/vsnprintf_va_check.c`. It is here, not in
`Equiv/Contracts.lean`, which every theorem's cache key reads: a
statement that names it imports this module. -/
def vaKept (f : Ptr → U64 → Ptr → Ptr → M I32) : Prop :=
  ∀ (m : Mem) (buf : Ptr) (size : U64) (fmt ap : Ptr) (x : I32) (m' : Mem),
    (f buf size fmt ap).run m = .ok (x, m') →
    (∀ i, i < m.vaArgs.size → m'.vaArgs[i]? = m.vaArgs[i]?) ∧
    ∀ i l, m.vaLists[i]? = some l → ∃ l', m'.vaLists[i]? = some l' ∧
      l'.owner = l.owner ∧ l'.ended = l.ended ∧ (VaList.peek m ap ≠ some i → l' = l)

end Contract

end Equiv

/-! ## The C body in named pieces

Lean's `do` gives `vasprintfC` each of its branches' continuations
twice; these are its pieces, each named once (`vasprintfC_eq`). -/

namespace Equiv.Printf
open Achates

/-- The end of `bstr_xappend_vasprintf` once the text is in the buffer. -/
def finishC (s size_1 : Ptr) : M I32 := do
  let t26 : Ptr ← Ptr.add s 1 8
  let t27 : U64 ← Mem.load U64 t26
  let t28 : I32 ← Mem.load I32 size_1
  let t29 : U64 := (t27 + (SInt.toU 64 t28))
  Mem.store t26 t29
  let t30 : I32 ← Mem.load I32 size_1
  return t30

/-- The second `vsnprintf`, into the grown buffer, and `finishC`. -/
def grow2C (vsn : Ptr → U64 → Ptr → Ptr → M I32) (s fmt ap size_1 : Ptr) : M I32 := do
  let t19 : Ptr ← Mem.load Ptr s
  let t20 : Ptr ← Ptr.add s 1 8
  let t21 : U64 ← Mem.load U64 t20
  let t22 : Ptr ← Ptr.add t19 1 (UInt.toInt t21)
  let t23 : I32 ← Mem.load I32 size_1
  let t24 : I32 ← SInt.add t23 (1 : I32)
  let _ ← VaList.passing ap (vsn t22 (SInt.toU 64 t24) fmt ap)
  finishC s size_1

/-- The buffer grown, then `grow2C`. -/
def growC (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 : Ptr) : M I32 := do
  let t17 : I32 ← Mem.load I32 size_1
  let t18 : I32 ← SInt.add t17 (1 : I32)
  resize talloc_ctx s (SInt.toU 64 t18)
  grow2C vsn s fmt ap size_1

/-- What follows the first `vsnprintf`'s count `t12`: an error returned,
or the text in the buffer, grown first where it does not fit. -/
def branchC (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 : Ptr) (avail_3 : U64) (t12 : I32) : M I32 :=
  if decide (t12 < (0 : I32)) = true then Mem.load I32 size_1
  else if (!decide (avail_3 < SInt.toU 64 (1 : I32))) = true then do
      let t14 : I32 ← Mem.load I32 size_1
      let t15 : I32 ← liftM (SInt.add t14 (1 : I32))
      if decide (SInt.toU 64 t15 > avail_3) = true then growC resize vsn talloc_ctx s fmt ap size_1
      else finishC s size_1
    else if True then growC resize vsn talloc_ctx s fmt ap size_1 else finishC s size_1

/-- The first `vsnprintf`'s count `t11` kept, the copy ended, `branchC`. -/
def after1C (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 copy_2 : Ptr) (c : Nat) (avail_3 : U64) (t11 : I32) : M I32 := do
  Mem.store size_1 t11
  VaList.end copy_2 c
  let t12 : I32 ← Mem.load I32 size_1
  branchC resize vsn talloc_ctx s fmt ap size_1 avail_3 t12

/-- From the first `vsnprintf` on, into `dest` with `avail` bytes. -/
def tailC (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 copy_2 : Ptr) (c : Nat) (avail_3 : U64) (dest_4 : Ptr) : M I32 := do
  let t11 : I32 ← VaList.passing copy_2 (vsn dest_4 avail_3 fmt copy_2)
  after1C resize vsn talloc_ctx s fmt ap size_1 copy_2 c avail_3 t11

/-- The body between the frame's push and its pop. -/
def bodyC (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 copy_2 : Ptr) (c : Nat) : M I32 := do
  Mem.undefine size_1 4
  Mem.undefine copy_2 24
  VaList.copy copy_2 ap c
  let t1 : Ptr ← Mem.load Ptr s
  let t2 : U64 ← Talloc.ta_get_size t1
  let t3 : Ptr ← Ptr.add s 1 8
  let t4 : U64 ← Mem.load U64 t3
  let t5 : Ptr ← Mem.load Ptr s
  if (t5 != Ptr.null) = true then do
    let t6 : Ptr ← Mem.load Ptr s
    let t7 : Ptr ← Ptr.add s 1 8
    let t8 : U64 ← Mem.load U64 t7
    let t9 : Ptr ← Ptr.add t6 1 (UInt.toInt t8)
    tailC resize vsn talloc_ctx s fmt ap size_1 copy_2 c (t2 - t4) t9
  else tailC resize vsn talloc_ctx s fmt ap size_1 copy_2 c (t2 - t4) Ptr.null

/-- `vasprintfC` with its pieces named once. -/
def vasprintfC' (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr) (ap : Ptr) : M I32 := do
  let «va call» ← VaList.call
  let size_1 ← Mem.alloca 4 4
  let copy_2 ← Mem.alloca 24 8
  let result : I32 ← bodyC resize vsn talloc_ctx s fmt ap size_1 copy_2 «va call»
  Mem.popFrame [size_1, copy_2]
  VaList.checkEnded «va call»
  pure result

theorem vasprintfC_eq (resize vsn) : vasprintfC resize vsn = vasprintfC' resize vsn := rfl


/-! ## Facts across a call that writes only given regions

Copies of the lemmas of `Equiv/Chain.lean` this template needs: that
module imports the outside world of `stream/`, which the theorems of
`misc/` do not. -/

theorem extract_same {a a' : Array MByte} (hs : a'.size = a.size) {lo hi : Nat}
    (h : ∀ j, lo ≤ j → j < hi → a'[j]? = a[j]?) : a'.extract lo hi = a.extract lo hi := by
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_extract, hs]
  split
  · exact h _ (by omega) (by omega)
  · rfl

theorem unchangedIn_some {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} {blk : Block} (hb : m.blocks[b]? = some blk) :
    ∃ blk', m'.blocks[b]? = some blk' ∧ { blk' with data := blk.data } = blk ∧
      blk'.data.size = blk.data.size ∧
      ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj b j) 1 r.1 r.2) → blk'.data[j]? = blk.data[j]? := by
  have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hmb : m.blocks[b] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hb; exact Option.some.inj hb
  obtain ⟨blk', h1, h2, h3, h4⟩ := hu.2.1 b hlt
  rw [hmb] at h2 h3 h4
  exact ⟨blk', h1, h2, h3, h4⟩

theorem block_with_data {blk blk' : Block} {d : Array MByte} (he : { blk' with data := d } = blk) :
    blk'.live = blk.live ∧ blk'.readonly = blk.readonly ∧ blk'.align = blk.align ∧
      blk'.kind = blk.kind := by
  subst he; exact ⟨rfl, rfl, rfl, rfl⟩

theorem apartAt_byte {b : Nat} {off : Int} {n : Nat} {q : Ptr} {k : Nat}
    (h : ApartAt (.obj b off) n q k) {j : Nat} (h0 : 0 ≤ off) (h1 : off.toNat ≤ j)
    (h2 : j < off.toNat + n) : ApartAt (.obj b j) 1 q k := by
  have he : (off.toNat : Int) = off := Int.toNat_of_nonneg h0
  cases q <;> simp only [ApartAt] at h ⊢
  omega

theorem apartAt_sub {b : Nat} {off o : Int} {n k : Nat} {q : Ptr} {kq : Nat}
    (h : ApartAt (.obj b off) n q kq) (h0 : 0 ≤ o) (hn : o + k ≤ n) :
    ApartAt (.obj b (off + o)) k q kq := by
  cases q <;> simp only [ApartAt] at h ⊢
  omega

theorem accessOk_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b : Nat}
    {off : Int} {n al : Nat} {w : Bool} (h : AccessOk m b off n al w) :
    AccessOk m' b off n al w := by
  unfold AccessOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', he, hs, -⟩ := unchangedIn_some hu hb
    obtain ⟨hl, hr, ha, -⟩ := block_with_data he
    simp only [hb', hl, hr, ha, hs]; exact h
  · exact h.elim

theorem addOk_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {b : Nat}
    {off : Int} {es : Nat} {i : Int} (h : AddOk m b off es i) : AddOk m' b off es i := by
  unfold AddOk at h ⊢
  split at h
  · rename_i blk hb
    obtain ⟨blk', hb', he, hs, -⟩ := unchangedIn_some hu hb
    obtain ⟨hl, -, -⟩ := block_with_data he
    simp only [hb', hl, hs]; exact h
  · exact h.elim

theorem add_past {m m' m0 : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p q : Ptr}
    {es : Nat} {i : Int} (h : (Ptr.add p es i).run m = .ok (q, m0)) :
    (Ptr.add p es i).run m' = .ok (q, m') := by
  obtain ⟨b, off, rfl, rfl, hok⟩ := run_add_ok_obj h
  exact s_add (addOk_past hu hok)

theorem loadBytes_past {m m' m0 : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {b : Nat} {off : Int} {n al : Nat} (ha : ∀ r ∈ rs, ApartAt (.obj b off) n r.1 r.2)
    {bs : Array MByte} (h : (Mem.loadBytes (.obj b off) n al).run m = .ok (bs, m0)) :
    (Mem.loadBytes (.obj b off) n al).run m' = .ok (bs, m') := by
  rw [run_loadBytes_if] at h
  split at h
  · rename_i hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [run_loadBytes_if, accessOk_past hu hok, ↓reduceIte]
    unfold bytesAt
    unfold AccessOk at hok
    split at hok
    · rename_i blk hb
      obtain ⟨-, h0, -⟩ := hok
      obtain ⟨blk', hb', -, hs, hd⟩ := unchangedIn_some hu hb
      rw [blockOf_eq hb, blockOf_eq hb', extract_same hs fun j h1 h2 =>
        hd j fun r hr => apartAt_byte (ha r hr) h0 h1 h2]
    · exact hok.elim
  · cases h

theorem load_past {α : Type} [CVal α] {m m' m0 : Mem} {rs : List (Ptr × Nat)}
    (hu : UnchangedIn m m' rs) {b : Nat} {off : Int} {x : α}
    (ha : ∀ r ∈ rs, ApartAt (.obj b off) (CVal.size α) r.1 r.2)
    (h : (Mem.load α (.obj b off)).run m = .ok (x, m0)) :
    (Mem.load α (.obj b off)).run m' = .ok (x, m') := by
  unfold Mem.load at h ⊢
  simp only [StateT.run, bind, StateT.bind] at h ⊢
  cases hb : (Mem.loadBytes (.obj b off) (CVal.size α) (CVal.align α)) m with
  | error e => rw [hb] at h; cases h
  | ok r =>
    obtain ⟨bs, m1⟩ := r
    have hc := loadBytes_past hu ha (show (Mem.loadBytes _ _ _).run m = _ from hb)
    simp only [StateT.run] at hc
    rw [hb] at h
    rw [hc]
    simp only [Except.bind, MonadLift.monadLift, liftM, monadLift] at h ⊢
    revert h
    cases CVal.decode (α := α) bs <;>
      simp (config := { contextual := true }) [StateT.lift, bind, Except.bind, pure, Except.pure]

theorem region_past {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs) {p : Ptr}
    {bs : List Aeneas.Std.U8} (ha : ∀ r ∈ rs, ApartAt p bs.length r.1 r.2) (h : Region m p bs) :
    Region m' p bs := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  obtain ⟨blk', hb', he, hs, hdd⟩ := unchangedIn_some hu hb
  have he' : (off.toNat : Int) = off := Int.toNat_of_nonneg h0
  refine ⟨b, off, blk', rfl, hb', (block_with_data he).1.trans hl, h0, by omega, fun i hi => ?_⟩
  rw [hdd _ (fun r hr => apartAt_byte (ha r hr) h0 (by omega) (by omega))]
  exact hd i hi

theorem fieldIs_past {α : Type} [CVal α] {m m' : Mem} {rs : List (Ptr × Nat)}
    (hu : UnchangedIn m m' rs) {p : Ptr} {n : Nat} (ha : ∀ r ∈ rs, ApartAt p n r.1 r.2) {o : Int}
    (h0 : 0 ≤ o) (hn : o + CVal.size α ≤ n) {x : α} (h : FieldIs m p o α x) : FieldIs m' p o α x := by
  obtain ⟨q, hq, hl⟩ := h
  obtain ⟨b, off, rfl, rfl, -⟩ := run_add_ok_obj hq
  refine ⟨_, add_past hu hq, load_past hu (fun r hr => ?_) hl⟩
  simpa only [Nat.cast_one, Int.mul_one] using apartAt_sub (ha r hr) h0 hn

/-! ## Blocks that keep their liveness, kind and bytes -/

/-- Block `i` of `m'` is live, of the kind and with the bytes block `i` of
`m` has, if `m` has one. -/
def LiveData (m m' : Mem) (i : Nat) : Prop :=
  ∀ blk, m.blocks[i]? = some blk → ∃ blk', m'.blocks[i]? = some blk' ∧ blk'.live = blk.live ∧
    blk'.kind = blk.kind ∧ blk'.data = blk.data

theorem liveData_trans {m1 m2 m3 : Mem} {i : Nat} (h1 : LiveData m1 m2 i) (h2 : LiveData m2 m3 i) :
    LiveData m1 m3 i := by
  intro blk hb
  obtain ⟨blk2, hb2, l2, k2, d2⟩ := h1 blk hb
  obtain ⟨blk3, hb3, l3, k3, d3⟩ := h2 blk2 hb2
  exact ⟨blk3, hb3, l3.trans l2, k3.trans k2, d3.trans d2⟩

theorem liveData_of_eq {m m' : Mem} {i : Nat} (h : m'.blocks[i]? = m.blocks[i]?) : LiveData m m' i :=
  fun blk hb => ⟨blk, h.trans hb, rfl, rfl, rfl⟩

theorem liveData_of_taGrown {B mc : Mem} {s q : Ptr} {i : Nat} (hg : TaGrown B mc s q)
    (hi : i < B.blocks.size) (hq : parentOf q ≠ some i) (hs : ∀ o, s ≠ .obj i o) :
    LiveData B mc i := by
  intro blk hb
  have e : B.blocks[i] = blk := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb)
  obtain ⟨blk', hb', l, -, -, k, -, -, x, -⟩ := hg.2.1 i hi hq
  rw [e] at l k x
  refine ⟨blk', hb', l, k, Array.ext_getElem? fun j => x j ?_⟩
  cases s with
  | obj sb so =>
    simp only [ApartAt]
    left
    intro h
    exact hs so (by rw [h])
  | _ => simp [ApartAt]

theorem liveData_of_unchangedIn {m m' : Mem} {rs : List (Ptr × Nat)} (hu : UnchangedIn m m' rs)
    {i : Nat} (ha : ∀ r ∈ rs, ∀ j : Nat, ApartAt (.obj i j) 1 r.1 r.2) : LiveData m m' i :=
  fun blk hb => ⟨blk, unchangedIn_get hu hb ha, rfl, rfl, rfl⟩

theorem region_ld {m m' : Mem} {p : Ptr} {bs : List Aeneas.Std.U8} (h : Region m p bs)
    (hl : ∀ b o, p = .obj b o → LiveData m m' b) : Region m' p bs := by
  obtain ⟨b, off, blk, rfl, hb, hlive, h0, hsz, hd⟩ := h
  obtain ⟨blk', hb', l, -, d⟩ := hl b off rfl blk hb
  exact ⟨b, off, blk', rfl, hb', l.trans hlive, h0, by rw [d]; exact hsz, fun i hi => by rw [d]; exact hd i hi⟩

theorem peek_ld {m m' : Mem} {p : Ptr} {n : Nat} (h : VaList.peek m p = some n)
    (hl : ∀ b o, p = .obj b o → LiveData m m' b) : VaList.peek m' p = some n := by
  cases p with
  | obj b o =>
    simp only [VaList.peek] at h ⊢
    split at h
    · rename_i blk hb
      obtain ⟨blk', hb', l, -, d⟩ := hl b o rfl blk hb
      simp only [hb']
      rw [l, d]
      exact h
    · cases h
  | _ => simp [VaList.peek] at h

theorem argsAre_ld {A : Type} {k : Contract.ArgCtors A} {m m' : Mem} {args : List VArg} {cs : List A}
    (h : Contract.ArgsAre k m args cs)
    (hl : ∀ x ∈ args, ∀ t p, x = .ptr t p → ∀ b o, p = .obj b o → LiveData m m' b) :
    Contract.ArgsAre k m' args cs := by
  induction args generalizing cs with
  | nil => cases cs <;> simp_all [Contract.ArgsAre]
  | cons a xs ih =>
    cases cs with
    | nil => simp [Contract.ArgsAre] at h
    | cons c cs =>
      obtain ⟨ha, hr⟩ := h
      refine ⟨?_, ih hr fun x hx => hl x (List.mem_cons_of_mem _ hx)⟩
      cases a with
      | ptr t p =>
        rcases ha with h1 | ⟨s, hc, hs⟩
        · exact .inl h1
        · exact .inr ⟨s, hc, region_ld hs (hl _ List.mem_cons_self t p rfl)⟩
      | _ => exact ha

theorem tallocParent_taGrown {B mc : Mem} {ctx s q : Ptr} {v : List Aeneas.Std.U8}
    (h : TallocParent B ctx) (hg : TaGrown B mc s q) (hb : TaBuf mc q v) : TallocParent mc ctx := by
  rcases h with h | ⟨b, blk, rfl, hb0, hl, hk⟩
  · exact .inl h
  · have hi : b < B.blocks.size := (Array.getElem?_eq_some_iff.mp hb0).1
    by_cases hq : parentOf q = some b
    · rcases hb with ⟨rfl, -⟩ | ⟨⟨b', blk', rfl, hb', hl', hk', -⟩, -⟩
      · cases hq
      · simp only [parentOf, Option.some.injEq] at hq
        subst hq
        exact .inr ⟨b', blk', rfl, hb', hl', hk'⟩
    · have e : B.blocks[b] = blk := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb0)
      obtain ⟨blk', hb', l, -, -, k, -⟩ := hg.2.1 b hi hq
      rw [e] at l k
      exact .inr ⟨b, blk', rfl, hb', l.trans hl, k.trans hk⟩

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-! ## A callee that writes only into the buffer or into new blocks -/

theorem taGrown_unchangedIn' {B mc mc' : Mem} {p q : Ptr} {rs : List (Ptr × Nat)}
    (hg : TaGrown B mc p q) (hu : UnchangedIn mc mc' rs)
    (hrs : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → parentOf q = some b ∨ B.blocks.size ≤ b) :
    TaGrown B mc' p q := by
  obtain ⟨hsz, hold, hnew⟩ := hg
  refine ⟨Nat.le_trans hsz hu.1, fun i hi hq => ?_, fun i hi hc hl => ?_⟩
  · obtain ⟨blk', hb', rest⟩ := hold i hi hq
    refine ⟨blk', unchangedIn_get hu hb' fun r hr j => ?_, rest⟩
    rcases r with ⟨r, k⟩
    cases r with
    | obj b o =>
      simp only [ApartAt]
      left
      rintro rfl
      rcases hrs _ hr i o rfl with h | h
      · exact hq h
      · omega
    | _ => simp [ApartAt]
  · by_cases h1 : i < mc.blocks.size
    · obtain ⟨blk', hb', hw, -, -⟩ := hu.2.1 i h1
      have e : mc'.blocks[i] = blk' :=
        Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb')
      rw [e] at hl ⊢
      have hl' : mc.blocks[i].live = true := by rw [← hw]; exact hl
      have := hnew i h1 hc hl'
      rw [← hw] at this
      exact this
    · rw [hu.2.2 i hi (by omega)] at hl
      cases hl

/-- A block with no parent, neither the buffer's nor the `struct bstr`'s,
is the same after the buffer grew. -/
theorem taGrown_get_same {B mc : Mem} {p q : Ptr} (hg : TaGrown B mc p q) {i : Nat} {blk : Block}
    (hb : B.blocks[i]? = some blk) (hq : parentOf q ≠ some i) (hp : ∀ o, p ≠ .obj i o)
    (hpar : blk.parent = none) : mc.blocks[i]? = some blk := by
  have hi : i < B.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have e : B.blocks[i] = blk := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi]; exact hb)
  obtain ⟨blk', hb', l, r, a, k, d, -, x, par⟩ := hg.2.1 i hi hq
  rw [e] at l r a k d x par
  rw [hb']
  congr 1
  have hdata : blk'.data = blk.data := by
    apply Array.ext_getElem?
    intro j
    apply x j
    cases p with
    | obj pb po =>
      simp only [ApartAt]
      left
      intro h
      exact hp po (by rw [h])
    | _ => simp [ApartAt]
  have hparent : blk'.parent = blk.parent := by
    rcases par with h | ⟨hs, h, -⟩ | ⟨j, h, -⟩
    · exact h
    · rw [hpar] at h; rw [← h] at hs; cases hs
    · rw [hpar] at h; cases h
  cases blk'
  cases blk
  simp only at l r a k d hdata hparent
  subst l r a k d hdata hparent
  rfl

theorem taBstr_unchangedIn {mc mc' : Mem} {p q : Ptr} {v : List Aeneas.Std.U8}
    {rs : List (Ptr × Nat)} (h : TaBstr mc p q v) (hu : UnchangedIn mc mc' rs)
    (hrs : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → q = .obj b 0 ∧ (v.length : Int) ≤ o) :
    TaBstr mc' p q v := by
  obtain ⟨⟨sb, so, rfl, ha⟩, h0, h8, hbuf, hob⟩ := h
  have hap : ∀ r ∈ rs, ApartAt (.obj sb so) 16 r.1 r.2 := by
    intro r hr
    rcases r with ⟨r, k⟩
    cases r with
    | obj b o =>
      obtain ⟨h2, -⟩ := hrs _ hr b o rfl
      simp only [ApartAt]
      left
      exact hob _ _ _ _ rfl h2
    | _ => simp [ApartAt]
  refine ⟨⟨sb, so, rfl, accessOk_past hu ha⟩, fieldIs_past hu hap (le_refl _) (by decide) h0,
    fieldIs_past hu hap (by decide) (by decide) h8, ?_, hob⟩
  rcases hbuf with hn | ⟨⟨b, blk, rfl, hb, hl, hk, hro⟩, hr⟩
  · exact .inl hn
  · obtain ⟨blk', hb', he, -, -⟩ := unchangedIn_some hu hb
    obtain ⟨l', r', -, k'⟩ := block_with_data he
    refine .inr ⟨⟨b, blk', rfl, hb', l'.trans hl, k'.trans hk, r'.trans hro⟩,
      region_past hu (fun r hr' => ?_) hr⟩
    rcases r with ⟨r, k⟩
    cases r with
    | obj b2 o =>
      obtain ⟨h2, h3⟩ := hrs _ hr' b2 o rfl
      cases h2
      simp only [ApartAt]
      right; left
      omega
    | _ => simp [ApartAt]

theorem taFits_unchangedIn {mc mc' : Mem} {q : Ptr} {n : Nat} {rs : List (Ptr × Nat)}
    (h : TaFits mc q n) (hq : InMem mc q) (hu : UnchangedIn mc mc' rs) : TaFits mc' q n := by
  intro b blk he hb
  have hlt := hq b 0 he
  obtain ⟨blk', hb', -, hs, -⟩ := hu.2.1 b hlt
  rw [hb'] at hb
  cases hb
  rw [hs]
  exact h b _ he (Array.getElem?_eq_getElem hlt)

theorem taGrown_blocks {B mc mc' : Mem} {p q : Ptr} (h : mc'.blocks = mc.blocks)
    (hg : TaGrown B mc p q) : TaGrown B mc' p q := by
  unfold TaGrown at *
  rw [h]
  exact hg

/-! ## The frame of `bstr_xappend_vasprintf` -/

/-- The memory `mc` of a body with `k` locals: the caller's `m` with
the locals pushed, then changed, and the buffer of the `struct bstr` at
`s` grown since. -/
def FrameOkN (k : Nat) (m mc : Mem) (s q : Ptr) : Prop :=
  ∃ fr : List Block, fr.length = k ∧ (∀ (j : Nat) (blk : Block), fr[j]? = some blk → blk.parent = none) ∧
    TaGrown (framed m fr) mc s q

/-- `FrameOkN` for `bstr_xappend_vasprintf`'s two locals. -/
abbrev FrameOk : Mem → Mem → Ptr → Ptr → Prop := FrameOkN 2

theorem frameOk_start (m : Mem) {s q : Ptr} {v : List Aeneas.Std.U8} (hq : TaBuf m q v) :
    FrameOk m (framed m [localBlk 4 4, localBlk 24 8]) s q := by
  refine ⟨_, rfl, fun j blk hj => ?_, taGrown_refl (v := v) ?_⟩
  · match j, hj with
    | 0, hj => cases hj; rfl
    | 1, hj => cases hj; rfl
  · exact taBuf_same sameOld_framed hq

theorem frameOk_blocks {k : Nat} {m mc mc' : Mem} {s q : Ptr} (h : mc'.blocks = mc.blocks)
    (hf : FrameOkN k m mc s q) : FrameOkN k m mc' s q := by
  obtain ⟨fr, hl, hp, hg⟩ := hf
  exact ⟨fr, hl, hp, taGrown_blocks h hg⟩

theorem frameOk_modify {k : Nat} {m mc : Mem} {s q : Ptr} (h : FrameOkN k m mc s q) (hs : InMem m s)
    (hq : InMem m q) {j : Nat} (hj : j < k) (f : Block → Block)
    (hf : ∀ blk, (f blk).parent = blk.parent) :
    FrameOkN k m { mc with blocks := mc.blocks.modify (m.blocks.size + j) f } s q := by
  obtain ⟨fr, hl, hp, hg⟩ := h
  obtain ⟨blk, hblk⟩ : ∃ blk, fr[j]? = some blk := ⟨fr[j], List.getElem?_eq_getElem (by omega)⟩
  refine ⟨fr.modify j f, by simp [hl], fun i b hb => ?_,
    taGrown_frame_modify hg hs hq hblk (hp j blk hblk) f⟩
  rw [List.getElem?_modify] at hb
  split at hb
  · rename_i hij
    subst hij
    rw [hblk] at hb
    cases hb
    rw [hf]
    exact hp _ blk hblk
  · exact hp i b (by simpa using hb)

theorem frameOk_unchangedIn {m mc mc' : Mem} {s q : Ptr} {rs : List (Ptr × Nat)}
    (h : FrameOk m mc s q) (hu : UnchangedIn mc mc' rs)
    (hrs : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → parentOf q = some b ∨ m.blocks.size + 2 ≤ b) :
    FrameOk m mc' s q := by
  obtain ⟨fr, hl, hp, hg⟩ := h
  refine ⟨fr, hl, hp, taGrown_unchangedIn' hg hu fun r hr b o he => ?_⟩
  rcases hrs r hr b o he with h | h
  · exact .inl h
  · right
    rw [framed_size, hl]
    exact h

theorem frameOk_grown {k : Nat} {m mc mc' : Mem} {s q : Ptr} (h : FrameOkN k m mc s q)
    (hg : TaGrown mc mc' s q) : FrameOkN k m mc' s q := by
  obtain ⟨fr, hl, hp, h1⟩ := h
  exact ⟨fr, hl, hp, taGrown_trans h1 hg (taFresh_self _ q)⟩

theorem frameOk_end {k : Nat} {m mc m3 : Mem} {s q q' : Ptr} {w : List Aeneas.Std.U8}
    (h : FrameOkN k m mc s q) (hs : InMem m s) (hq : InMem m q)
    (hb : TaBstr mc s q' w) (hf : TaFits mc q' w.length)
    (hfr : q' = q ∨ ∀ b o, q' = .obj b o → m.blocks.size + k ≤ b)
    (h3 : (Mem.popFrame (frameOf m.blocks.size k)).run mc = .ok ((), m3)) :
    TaGrown m m3 s q ∧ ∃ q'', TaBstr m3 s q'' w ∧ TaFits m3 q'' w.length ∧ TaFresh m q q'' := by
  obtain ⟨fr, hl, hp, hg⟩ := h
  have h3' : (Mem.popFrame (frameOf m.blocks.size fr.length)).run mc = .ok ((), m3) := by
    rw [hl]
    exact h3
  refine frame_end (unchanged_refl _) hs hq hg hb hf ?_ h3'
  rcases hfr with rfl | h
  · exact taFresh_self _ _
  · exact .inr fun b o he => by rw [framed_size, hl]; exact h b o he

/-! ## The caller's objects through the body -/

theorem keeps_of_frameOk {m M : Mem} {s q : Ptr} (h : FrameOk m M s q) {b : Nat}
    (hs : ∀ o, s ≠ .obj b o) (hq : parentOf q ≠ some b) : LiveData m M b := by
  intro blk hb
  have hb' : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨fr, -, -, hg⟩ := h
  exact liveData_of_taGrown hg (by rw [framed_size]; omega) hq hs blk (by rw [framed_old hb']; exact hb)

theorem liveData_of_apart {m M : Mem} {s q : Ptr} (h : FrameOk m M s q) {r : Ptr}
    (ha : TaApartPtr s q r) : ∀ b o, r = .obj b o → LiveData m M b := by
  rintro b o rfl
  apply keeps_of_frameOk h
  · intro o' he
    exact ha.1 _ _ _ _ he rfl rfl
  · intro he
    cases q with
    | obj qb qo =>
      simp only [parentOf, Option.some.injEq] at he
      subst he
      exact ha.2 _ _ _ _ rfl rfl rfl
    | _ => simp [parentOf] at he

/-- How a printf call's variadic arguments stand to the port's, for a
format: a relation that depends on nothing of the memory but the blocks the
pointers among them point into. -/
structure Contract.ArgRel (A : Type) where
  rel : Mem → Aeneas.Std.Slice Aeneas.Std.U8 → List VArg → List A → Prop
  keep : ∀ {m m' : Mem} {s : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : List A},
    rel m s args cs →
    (∀ x ∈ args, ∀ t p, x = .ptr t p → ∀ b o, p = .obj b o → LiveData m m' b) → rel m' s args cs

/-- The arguments one by one (`ArgsAre`), whatever the format. -/
def Contract.ArgRel.each {A : Type} (k : Contract.ArgCtors A) : Contract.ArgRel A :=
  ⟨fun m _ args cs => Contract.ArgsAre k m args cs, argsAre_ld⟩

/-- `Contract.vsnprintf` with any relation of the arguments
(`ArgRel.each` gives that one). -/
def Contract.vsnprintfOn {A E : Type} (k : Contract.ArgRel A) (failed : Aeneas.Std.I32 → E)
    (f : Ptr → U64 → Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)) :
    Prop :=
  ∀ (m : Mem) (buf : Ptr) (size : U64) (fmt ap : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8)
    (args : List VArg) (cs : Aeneas.Std.Slice A),
    IsCStr m fmt s → Contract.VaHolds m ap args → k.rel m s args cs.val →
    (size.toNat = 0 ∨ ∃ b off, buf = .obj b off ∧ AccessOk m b off size.toNat 1 true) →
    Equal (fun r m' y => Contract.Printed failed m m' buf size.toNat r y)
      (fun _ => f buf size fmt ap) m (g s cs)

theorem isCStr_frameOk {m M : Mem} {s q fmt : Ptr} {sf : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : FrameOk m M s q) (ha : TaApartPtr s q fmt) (hf : IsCStr m fmt sf) : IsCStr M fmt sf :=
  region_ld hf (liveData_of_apart h ha)

/-- An append to the `struct bstr` at `s` with the buffer `q` leaves the
arguments what they were: they point to bytes apart from both. -/
def ArgsStay {A : Type} (k : Contract.ArgRel A) (s q : Ptr) (sf : Aeneas.Std.Slice Aeneas.Std.U8)
    (args : List VArg) (cs : List A) : Prop :=
  ∀ m M, FrameOk m M s q → k.rel m sf args cs → k.rel M sf args cs

/-- Pointers into other blocks. -/
theorem ArgsApart.stay {A : Type} {k : Contract.ArgRel A} {s q : Ptr}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : List A}
    (ha : ArgsApart s q args) : ArgsStay k s q sf args cs := fun _ _ h hA =>
  k.keep hA fun x hx t p he => liveData_of_apart h (ha x hx t p he)

theorem vaHolds_frameOk {m M : Mem} {s q ap : Ptr} {args : List VArg} (h : FrameOk m M s q)
    (ha : TaApartPtr s q ap) (hv : Contract.VaHolds m ap args)
    (hl : ∀ n, VaList.peek m ap = some n → M.vaLists[n]? = m.vaLists[n]?)
    (hA : ∀ i, i < m.vaArgs.size → M.vaArgs[i]? = m.vaArgs[i]?) : Contract.VaHolds M ap args := by
  obtain ⟨n, l, a, hp, hl', he, hs, ha', hlive, hd⟩ := hv
  refine ⟨n, l, a, peek_ld hp (liveData_of_apart h ha), by rw [hl n hp]; exact hl', he, hs, ?_, hlive, hd⟩
  rw [hA _ (Array.getElem?_eq_some_iff.mp ha').1]
  exact ha'

/-- The copy `va_copy` makes holds what the list it copies holds. -/
theorem vaHolds_copy {m M : Mem} {ap cp : Ptr} {args : List VArg} {n : Nat} {l : VaState} {c : Nat}
    (hv : Contract.VaHolds m ap args) (hp : VaList.peek m ap = some n) (hl : m.vaLists[n]? = some l)
    (hpc : VaList.peek M cp = some m.vaLists.size)
    (hL : M.vaLists = m.vaLists.push { args := l.args, pos := l.pos, owner := c })
    (hA : M.vaArgs = m.vaArgs) : Contract.VaHolds M cp args := by
  obtain ⟨n', l', a, hp', hl', he, hs, ha', hlive, hd⟩ := hv
  rw [hp] at hp'
  cases hp'
  rw [hl] at hl'
  cases hl'
  refine ⟨_, { args := l.args, pos := l.pos, owner := c }, a, hpc, by rw [hL]; simp, rfl, rfl,
    by rw [hA]; exact ha', hlive, hd⟩

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-! ## Steps of the body -/

/-- A run that agrees with a port's run that did not return: the C side
is undefined, or stops where the port fails. -/
theorem agree_bind_notok {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)} {r : Aeneas.Std.Result β}
    {r' : Aeneas.Std.Result β'} (h : Agree Q x r) (hr : ∀ b, r ≠ .ok b)
    (hf : ∀ e, r = .fail e → ∃ e', r' = .fail e') : Agree R (x >>= f) r' := by
  rcases h with ⟨a, m', rfl, y, hy, -⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', hf'⟩
  · exact absurd hy (hr y)
  · exact .inr (.inl ⟨e, rfl, hu⟩)
  · obtain ⟨e', he'⟩ := hf f' hf'
    exact .inr (.inr ⟨e, rfl, he, e', he'⟩)

theorem ofNat_add_toU {a n : Nat} {r : I32} (hr : SInt.toInt r = n) :
    UInt.ofNat 64 a + SInt.toU 64 r = UInt.ofNat 64 (a + n) := by
  show (⟨BitVec.ofNat 64 a + BitVec.ofInt 64 (SInt.toInt r)⟩ : UInt 64) = ⟨BitVec.ofNat 64 (a + n)⟩
  rw [hr, BitVec.ofInt_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- The local `int` at `p` holds `r`. -/
def Holds32 (M : Mem) (p : Ptr) (r : I32) : Prop :=
  ∃ b blk, p = .obj b 0 ∧ M.blocks[b]? = some blk ∧ blk.live = true ∧ blk.data = CVal.encode r ∧
    blk.align = 4

theorem run_load32 {M : Mem} {p : Ptr} {r : I32} (h : Holds32 M p r) :
    (Mem.load I32 p).run M = .ok (r, M) := by
  obtain ⟨b, blk, rfl, hb, hl, hd, ha⟩ := h
  have hacc : AccessOk M b 0 (CVal.size I32) (CVal.align I32) false := by
    unfold AccessOk
    rw [hb]
    refine ⟨hl, le_refl _, ?_, (fun h => by cases h), .inr ⟨by decide, by rw [ha]; decide⟩⟩
    rw [hd, Loop.size_encode_sint]
    try decide
  rw [s_load hacc, blockOf_eq hb, hd]
  have : CVal.decode (α := I32) ((CVal.encode r).extract (Int.toNat 0) (Int.toNat 0 + CVal.size I32)) =
      .ok r := Loop.load_encode_i32 r
  rw [this]

theorem holds32_other {M M' : Mem} {p : Ptr} {r : I32} (h : Holds32 M p r)
    (he : ∀ b o, p = .obj b o → M'.blocks[b]? = M.blocks[b]?) : Holds32 M' p r := by
  obtain ⟨b, blk, rfl, hb, rest⟩ := h
  exact ⟨b, blk, rfl, by rw [he b 0 rfl]; exact hb, rest⟩

/-- The store of `r` into a local `int` of 4 bytes. -/
theorem run_store32 {M : Mem} {b : Nat} {blk : Block} (hb : M.blocks[b]? = some blk)
    (hl : blk.live = true) (hs : blk.data.size = 4) (hro : blk.readonly = false) (ha : blk.align = 4)
    (r : I32) :
    (Mem.store (.obj b 0) r).run M = .ok ((), { M with blocks := M.blocks.modify b fun blk =>
      { blk with data := write blk.data 0 (CVal.encode r) } }) := by
  rw [Loop.store_sint]
  apply s_storeBytes
  unfold AccessOk
  rw [hb]
  refine ⟨hl, le_refl _, ?_, fun _ => hro, .inr ⟨by decide, by rw [ha]; try decide⟩⟩
  rw [Loop.size_encode_sint, hs]
  try decide

theorem holds32_store {M : Mem} {b : Nat} {blk : Block} (hb : M.blocks[b]? = some blk)
    (hl : blk.live = true) (hs : blk.data.size = 4) (ha : blk.align = 4) (r : I32) :
    Holds32 { M with blocks := M.blocks.modify b fun blk =>
      { blk with data := write blk.data 0 (CVal.encode r) } } (.obj b 0) r := by
  refine ⟨b, { blk with data := write blk.data 0 (CVal.encode r) }, rfl, ?_, hl,
    Loop.write_all _ _ (by rw [Loop.size_encode_sint, hs]), ha⟩
  rw [Array.getElem?_modify, if_pos rfl, hb]
  rfl

/-! ## `finishC`: the new length stored -/

theorem finish_spec {M : Mem} {s size_1 : Ptr} {qb : Nat} {v t : List Aeneas.Std.U8} {r : I32}
    (hb : TaBstr M s (.obj qb 0) v) (ht : Region M (.obj qb v.length) t)
    (hz : Holds32 M size_1 r) (hzs : ∀ b o, size_1 = .obj b o → ∀ o', s ≠ .obj b o')
    (hr : SInt.toInt r = t.length) {q0 : Ptr}
    (hq0 : ∀ i, parentOf q0 = some i → i < M.blocks.size ∧ TaOwned M.blocks i) :
    ∃ M', (finishC s size_1).run M = .ok (r, M') ∧ TaBstr M' s (.obj qb 0) (v ++ t) ∧
      TaGrown M M' s q0 ∧ (∀ i, (∀ o, s ≠ .obj i o) → M'.blocks[i]? = M.blocks[i]?) := by
  have hb0 := hb
  obtain ⟨sb, so, blk, rfl, hsb, hlt, hl, h0, h16, hro, hal, hbal, hd0, hd8, hbuf, hob⟩ := TaBstr.elim hb
  obtain ⟨-, -, ⟨q8, hadd, hld⟩, -, -⟩ := hb0
  obtain ⟨b8, o8, he8, rfl, hok⟩ := run_add_ok_obj hadd
  cases he8
  have hne : sb ≠ qb := hob _ _ _ _ rfl rfl
  have hoff : so + 8 * ((1 : Nat) : Int) = so + 8 := by simp
  rw [hoff] at hadd hld
  -- the memory after the store
  let w : UInt 64 := UInt.ofNat 64 (v.length + t.length)
  let M' : Mem := { M with blocks := M.blocks.modify sb fun blk =>
    { blk with data := write blk.data (so + 8).toNat (CVal.encode w) } }
  have hget : ∀ i, i ≠ sb → M'.blocks[i]? = M.blocks[i]? := by
    intro i hi
    show (M.blocks.modify sb _)[i]? = _
    rw [Array.getElem?_modify, if_neg (Ne.symm hi)]
  have hgets : M'.blocks[sb]? = some { blk with data := write blk.data (so + 8).toNat (CVal.encode w) } := by
    show (M.blocks.modify sb _)[sb]? = _
    rw [Array.getElem?_modify, if_pos rfl, hsb]
    rfl
  have hacc : AccessOk M sb (so + 8) (CVal.encode w).size (64 / 8) true := by
    unfold AccessOk
    rw [hsb]
    refine ⟨hl, by omega, ?_, fun _ => hro, .inr ⟨?_, ?_⟩⟩
    · rw [Loop.size_encode_uint]; simp only [Nat.reduceDiv]; push_cast; omega
    · simp only [Nat.reduceDiv]; omega
    · simp only [Nat.reduceDiv]; omega
  obtain ⟨zb, zblk, rfl, hzb, hzl, hzd, hza⟩ := hz
  have hzne : zb ≠ sb := fun h => hzs zb 0 rfl so (by rw [h])
  have hz' : Holds32 M' (.obj zb 0) r := ⟨zb, zblk, rfl, by rw [hget zb hzne]; exact hzb, hzl, hzd, hza⟩
  refine ⟨M', ?_, ?_, ?_, ?_⟩
  · unfold finishC
    simp only [StateT.run_bind]
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    rw [hld]
    simp only [Equiv.except_bind_ok]
    rw [run_load32 ⟨zb, zblk, rfl, hzb, hzl, hzd, hza⟩]
    simp only [Equiv.except_bind_ok]
    rw [ofNat_add_toU hr, Loop.store_uint, s_storeBytes hacc]
    simp only [Equiv.except_bind_ok]
    rw [run_load32 hz']
    try rfl
  · apply taBstr_of
    · unfold AccessOk
      rw [hgets]
      refine ⟨hl, h0, ?_, fun _ => hro, .inr ⟨hal, hbal⟩⟩
      simp only [Loop.size_write]
      exact h16
    · rw [blockOf_eq hgets]
      simp only
      rw [Loop.extract_write_other _ _ _ _ _ (.inl (by omega))]
      exact hd0
    · rw [blockOf_eq hgets]
      simp only
      rw [Loop.extract_write_same _ _ _ _ (by rw [Loop.size_encode_uint]) (by omega),
        Loop.decode_encode_uint (by decide), List.length_append]
    · rcases hbuf with ⟨he, -⟩ | ⟨⟨b, blkq, he, hqb, hql, hqk, hqro⟩, hreg⟩
      · cases he
      · cases he
        refine .inr ⟨⟨qb, blkq, rfl, by rw [hget qb (Ne.symm hne)]; exact hqb, hql, hqk, hqro⟩, ?_⟩
        exact region_ld (region_append hreg ht) fun b o he => by
          cases he
          exact liveData_of_eq (hget qb (Ne.symm hne))
    · exact hob
  · exact taGrown_of_tafr (tafr_slot (tafr_refl (.obj sb so) q0 M.blocks hq0)
      (so + 8).toNat (CVal.encode w) hlt (by omega)
      (by rw [Loop.size_encode_uint]; omega)) rfl
  · intro i hi
    exact hget i fun h => hi so (by rw [h])

end Equiv.Printf

namespace Equiv.Printf
open Achates

theorem owned_of_frameOk {m M : Mem} {s q : Ptr} (hF : FrameOk m M s q) (hq : InMem m q) :
    ∀ i, parentOf q = some i → i < M.blocks.size ∧ TaOwned M.blocks i := by
  intro i hi
  obtain ⟨fr, hl, -, hg⟩ := hF
  have hlt : i < m.blocks.size := by
    cases q with
    | obj b o =>
      simp only [parentOf, Option.some.injEq] at hi
      subst hi
      exact hq _ _ rfl
    | _ => simp [parentOf] at hi
  have hsz := hg.1
  rw [framed_size] at hsz
  have hi' : i < M.blocks.size := by omega
  refine ⟨hi', fun blk hb hl' => ?_⟩
  have e : M.blocks[i] = blk := Option.some.inj (by rw [← Array.getElem?_eq_getElem hi']; exact hb)
  have := hg.2.2 i hi' (.inr hi) (by rw [e]; exact hl')
  rw [e] at this
  exact this

theorem tallocParent_frameOk {m M : Mem} {ctx s q : Ptr} {v : List Aeneas.Std.U8}
    (h : TallocParent m ctx) (hF : FrameOk m M s q) (hb : TaBuf M q v) : TallocParent M ctx := by
  obtain ⟨fr, -, -, hg⟩ := hF
  refine tallocParent_taGrown ?_ hg hb
  rcases h with h | ⟨b, blk, rfl, hb0, hl, hk⟩
  · exact .inl h
  · exact .inr ⟨b, blk, rfl, by rw [framed_old (Array.getElem?_eq_some_iff.mp hb0).1]; exact hb0, hl, hk⟩

theorem region_prefix {m : Mem} {p : Ptr} {a b : List Aeneas.Std.U8} (h : Region m p (a ++ b)) :
    Region m p a := by
  obtain ⟨bk, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  refine ⟨bk, off, blk, rfl, hb, hl, h0, ?_, fun i hi => ?_⟩
  · simp only [List.length_append] at hsz
    push_cast at hsz
    omega
  · have := hd i (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this

theorem printfRes_ok {E : Type} {r : I32} {tv : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hr : SInt.toInt r = tv.val.length) (hn : tv.val.length < 2 ^ 31) :
    PrintfRes (E := E) r (.Ok (Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.alloc.vec.Vec.len tv))) := by
  show Aeneas.Std.UScalar.hcast .I32 (Aeneas.Std.alloc.vec.Vec.len tv) = i32 r
  have hlen : (Aeneas.Std.alloc.vec.Vec.len tv).bv.toNat = tv.val.length := by simp
  show (⟨(Aeneas.Std.alloc.vec.Vec.len tv).bv.setWidth 32⟩ : Aeneas.Std.I32) = ⟨r.bv⟩
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, hlen, Nat.mod_eq_of_lt (by omega)]
  have hc := BitVec.toInt_eq_toNat_cond r.bv
  have hlt := r.bv.isLt
  change r.bv.toInt = _ at hr
  split at hc <;> omega

theorem toInt_one32 : SInt.toInt (1 : I32) = 1 := by decide

theorem add_one_ok {r : I32} {n : Nat} (hr : SInt.toInt r = n) (hn : n + 1 < 2 ^ 31) :
    SInt.add r (1 : I32) = .ok (SInt.ofInt 32 ((n + 1 : Nat) : Int)) := by
  unfold SInt.add SInt.checked
  rw [hr, toInt_one32, if_pos]
  · push_cast
    rfl
  · constructor
    · simp only [Nat.reduceSub]
      omega
    · simp only [Nat.reduceSub]
      push_cast
      omega

theorem toU64_ofInt32 {n : Nat} (hn : n < 2 ^ 31) :
    SInt.toU 64 (SInt.ofInt 32 (n : Int)) = UInt.ofNat 64 n := by
  show UInt.ofInt 64 (SInt.ofInt 32 (n : Int)).toInt = _
  rw [i32_toInt_ofInt (by omega) (by exact_mod_cast hn)]
  show (⟨BitVec.ofInt 64 (n : Int)⟩ : UInt 64) = ⟨BitVec.ofNat 64 n⟩
  rw [BitVec.ofInt_natCast]

theorem toInt_ofInt32 {n : Nat} (hn : n < 2 ^ 31) : SInt.toInt (SInt.ofInt 32 (n : Int)) = n :=
  i32_toInt_ofInt (by omega) (by exact_mod_cast hn)

/-- What the body of `bstr_xappend_vasprintf` leaves, from the caller's
`m` (before the frame): the count `r` against the port's, the frame
over the grown buffer (`FrameOk`), and the `struct bstr` holding the
port's vector in a buffer that fits it and is the one before or a block
the call made. -/
def BodyPost {E : Type} (m : Mem) (s q : Ptr) (r : I32) (mc : Mem)
    (y : Aeneas.Std.core.result.Result Aeneas.Std.I32 E × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) :
    Prop :=
  PrintfRes r y.1 ∧ FrameOk m mc s q ∧ ∃ q', TaBstr mc s q' y.2.val ∧ TaFits mc q' y.2.val.length ∧
    (q' = q ∨ ∀ b o, q' = .obj b o → m.blocks.size + 2 ≤ b)

/-! ## The second `vsnprintf`, into the grown buffer -/

set_option maxHeartbeats 1000000 in
theorem grow2_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    (contract : Contract.vsnprintfOn k failed vsn g)
    {m Mb : Mem} {s q q' fmt ap : Ptr} {v : List Aeneas.Std.U8}
    {tv : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A} {r : I32}
    {y : Aeneas.Std.core.result.Result Aeneas.Std.I32 E × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hF : FrameOk m Mb s q) (hs : InMem m s) (hq : InMem m q)
    (hb : TaBstr Mb s q' v) (hf : TaFits Mb q' (v.length + tv.val.length))
    (hroom : Room Mb q' (v.length + tv.val.length + 1))
    (hfr : q' = q ∨ ∀ b o, q' = .obj b o → m.blocks.size + 2 ≤ b)
    (hz : Holds32 Mb (.obj m.blocks.size 0) r) (hr : SInt.toInt r = tv.val.length)
    (hlen : v.length + tv.val.length < 2 ^ 21)
    (hg : g sf cs = .ok (.Ok tv))
    (hy : PrintfRes r y.1 ∧ y.2.val = v ++ tv.val)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val)
    (hva : ∀ n, VaList.peek m ap = some n → Mb.vaLists[n]? = m.vaLists[n]?)
    (hA : ∀ i, i < m.vaArgs.size → Mb.vaArgs[i]? = m.vaArgs[i]?) :
    Agree (BodyPost m s q) ((grow2C vsn s fmt ap (.obj m.blocks.size 0)).run Mb) (.ok y) := by
  obtain ⟨qb', blkq, rfl, hqb, hql, hqk, hqro, hqsz⟩ := hroom
  have hb0 := hb
  obtain ⟨sb, so, blk, rfl, hsb, hlt, hl, h0, h16, hro, hal, hbal, hd0, hd8, hbuf, hob⟩ := TaBstr.elim hb
  obtain ⟨-, hf0, ⟨q8, hadd, hld⟩, -, -⟩ := hb0
  obtain ⟨-, hld0⟩ := fieldIs_zero.mp hf0
  obtain ⟨b8, o8, he8, rfl, hok⟩ := run_add_ok_obj hadd
  cases he8
  have hsbN : sb < m.blocks.size := hs _ _ rfl
  have hne : sb ≠ qb' := hob _ _ _ _ rfl rfl
  have hqb'N : qb' ≠ m.blocks.size := by
    rcases hfr with he | he
    · subst he; have := hq _ _ rfl; omega
    · have := he _ _ rfl; omega
  -- the text's destination
  have haddq : AddOk Mb qb' 0 1 (UInt.toInt (UInt.ofNat 64 v.length)) := by
    unfold AddOk
    rw [hqb]
    have hv : UInt.toInt (UInt.ofNat 64 v.length) = (v.length : Int) := by
      simp only [UInt.toInt, UInt.ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    rw [hv]
    refine ⟨hql, by omega, by omega⟩
  have hdest : (0 : Int) + UInt.toInt (UInt.ofNat 64 v.length) * ((1 : Nat) : Int) = v.length := by
    simp only [UInt.toInt, UInt.ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp
  have hsize : (SInt.toU 64 (SInt.ofInt 32 ((tv.val.length + 1 : Nat) : Int))).toNat = tv.val.length + 1 := by
    rw [toU64_ofInt32 (by omega)]
    exact uofNat_toNat_lt (by omega)
  -- the contract's call
  have hIs : IsCStr Mb fmt sf := isCStr_frameOk hF h_s_fmt h_fmt
  have hVa : Contract.VaHolds Mb ap args := vaHolds_frameOk hF h_s_ap h_ap hva hA
  have hAr : k.rel Mb sf args cs.val := h_s_args _ _ hF h_args
  have hacc : (SInt.toU 64 (SInt.ofInt 32 ((tv.val.length + 1 : Nat) : Int))).toNat = 0 ∨
      ∃ b off, Ptr.obj qb' (v.length : Int) = .obj b off ∧
        AccessOk Mb b off (SInt.toU 64 (SInt.ofInt 32 ((tv.val.length + 1 : Nat) : Int))).toNat 1 true := by
    right
    refine ⟨qb', _, rfl, ?_⟩
    unfold AccessOk
    rw [hqb, hsize]
    exact ⟨hql, by omega, by omega, fun _ => hqro, .inl (le_refl _)⟩
  obtain ⟨n2, hn2⟩ := contract Mb (.obj qb' v.length) (SInt.toU 64 (SInt.ofInt 32 ((tv.val.length + 1 : Nat) : Int)))
    fmt ap sf args cs hIs hVa hAr hacc
  have hag := hn2 n2 (le_refl _)
  -- the run
  unfold grow2C
  simp only [StateT.run_bind]
  rw [hld0]
  simp only [Equiv.except_bind_ok]
  rw [hadd]
  simp only [Equiv.except_bind_ok]
  rw [hld]
  simp only [Equiv.except_bind_ok]
  rw [s_add haddq]
  simp only [Equiv.except_bind_ok]
  rw [run_load32 hz]
  simp only [Equiv.except_bind_ok]
  rw [s_lift, add_one_ok hr (by omega)]
  simp only [Equiv.except_bind_ok]
  rw [hdest, run_passing, bind_assoc]
  refine agree_call hag hg fun r2 Mc hP => ?_
  simp only [Equiv.except_bind_ok]
  -- what the call wrote
  obtain ⟨hr2, -, hpos⟩ := hP
  obtain ⟨hu, hreg⟩ := hpos (by rw [hsize]; omega)
  rw [hsize] at hu hreg
  simp only [Nat.add_sub_cancel, Nat.min_self, List.take_length] at hu hreg
  -- the memory after the call
  generalize hB : ((VaList.peek Mb ap).bind fun n => Mb.vaLists[n]?.map fun l => (n, l.pos)) = B
  have hbl : (spentIf B Mc).blocks = Mc.blocks := spentIf_blocks B Mc
  have hrs : ∀ x ∈ [(Ptr.obj qb' (v.length : Int), tv.val.length + 1)], ∀ b o, x.1 = .obj b o →
      qb' = b ∧ (v.length : Int) ≤ o := by
    intro x hx b o he
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Ptr.obj.injEq] at he
    exact ⟨he.1, by omega⟩
  have hbC : TaBstr (spentIf B Mc) (.obj sb so) (.obj qb' 0) v := by
    refine taBstr_on (taBstr_unchangedIn hb hu fun x hx b o he => ?_) (fun _ _ _ => by rw [hbl])
      (fun _ _ _ => by rw [hbl])
    obtain ⟨h1, h2⟩ := hrs x hx b o he
    exact ⟨by rw [h1], h2⟩
  have hregC : Region (spentIf B Mc) (.obj qb' v.length) tv.val :=
    region_ld (region_prefix hreg) fun _ _ _ => liveData_of_eq (by rw [hbl])
  have hzC : Holds32 (spentIf B Mc) (.obj m.blocks.size 0) r := by
    obtain ⟨zb, zblk, he, hzb, rest⟩ := hz
    cases he
    refine ⟨_, zblk, rfl, ?_, rest⟩
    rw [hbl]
    refine unchangedIn_get hu hzb fun x hx j => ?_
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [ApartAt]
    left
    exact Ne.symm hqb'N
  have hFC : FrameOk m (spentIf B Mc) (.obj sb so) q := by
    refine frameOk_blocks hbl (frameOk_unchangedIn hF hu fun x hx b o he => ?_)
    obtain ⟨h1, -⟩ := hrs x hx b o he
    subst h1
    rcases hfr with he' | he'
    · subst he'; exact .inl rfl
    · exact .inr (he' _ _ rfl)
  have hfC : TaFits (spentIf B Mc) (.obj qb' 0) (v.length + tv.val.length) :=
    taFits_on (taFits_unchangedIn hf (fun _ _ he => by cases he; exact (Array.getElem?_eq_some_iff.mp hqb).1) hu)
      fun _ _ _ => by rw [hbl]
  obtain ⟨M', hrun, hbM, hgM, hoth⟩ := finish_spec (q0 := q) hbC hregC hzC
    (fun b o he o' hs' => by cases he; cases hs'; omega) hr (owned_of_frameOk hFC hq)
  rw [hrun]
  refine Or.inl ⟨r, M', rfl, y, rfl, hy.1, frameOk_grown hFC hgM, .obj qb' 0, by rw [hy.2]; exact hbM, ?_, hfr⟩
  rw [hy.2, List.length_append]
  exact taFits_on hfC fun b o he => by cases he; exact hoth qb' fun o' h => hne (by cases h; rfl)

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-- `agree_call`, with the C run's equation in the continuation. -/
theorem agree_call_eq {α α' β β' : Type} {Q : α → Mem → β → Prop} {R : α' → Mem → β' → Prop}
    {x : Except Err (α × Mem)} {f : α × Mem → Except Err (α' × Mem)}
    {rc : Aeneas.Std.Result β} {y : β} {r : Aeneas.Std.Result β'}
    (h : Agree Q x rc) (hy : rc = .ok y)
    (hk : ∀ a m', x = .ok (a, m') → Q a m' y → Agree R (f (a, m')) r) : Agree R (x >>= f) r := by
  subst hy
  rcases h with ⟨a, m', rfl, y', hy', hq⟩ | ⟨e, rfl, hu⟩ | ⟨e, rfl, he, f', hf⟩
  · cases Aeneas.Std.Result.ok_injective hy'
    exact hk a m' rfl hq
  · exact .inr (.inl ⟨e, rfl, hu⟩)
  · exact absurd hf Aeneas.Std.ok_not_fail

theorem frameOk_get {m M : Mem} {s q : Ptr} (hF : FrameOk m M s q) (hs : InMem m s) (hq : InMem m q)
    {j : Nat} (hj : j < 2) {blk : Block} (hb : M.blocks[m.blocks.size + j]? = some blk) :
    blk.parent = none := by
  obtain ⟨fr, hl, hp, hg⟩ := hF
  obtain ⟨b0, hb0⟩ : ∃ b0, fr[j]? = some b0 := ⟨fr[j], List.getElem?_eq_getElem (by omega)⟩
  have := taGrown_frame_get hg hs hq hb0 (hp j b0 hb0)
  rw [this] at hb
  cases hb
  exact hp j _ hb0

theorem frameOk_size {m M : Mem} {s q : Ptr} (hF : FrameOk m M s q) :
    m.blocks.size + 2 ≤ M.blocks.size := by
  obtain ⟨fr, hl, -, hg⟩ := hF
  have := hg.1
  rw [framed_size, hl] at this
  exact this

theorem holds32_grown {m M M' : Mem} {s q : Ptr} {r : I32} (hF : FrameOk m M s q) (hs : InMem m s)
    (hq : InMem m q) (hz : Holds32 M (.obj m.blocks.size 0) r) (hg : TaGrown M M' s q) :
    Holds32 M' (.obj m.blocks.size 0) r := by
  obtain ⟨zb, zblk, he, hzb, rest⟩ := hz
  cases he
  have hpar : zblk.parent = none := frameOk_get hF hs hq (j := 0) (by decide) hzb
  refine ⟨_, zblk, rfl, taGrown_get_same hg hzb (parentOf_ne_of_inMem hq (le_refl _)) ?_ hpar, rest⟩
  intro o he
  have := hs _ _ he
  omega

theorem not_lt_zero32 {r : I32} {n : Nat} (hr : SInt.toInt r = n) :
    (decide (r < (0 : I32)) = true) = False := by
  have h0 : SInt.toInt (0 : I32) = 0 := by decide
  simp only [decide_eq_true_eq, eq_iff_iff, iff_false]
  show ¬ (SInt.toInt r < SInt.toInt (0 : I32))
  rw [hr, h0]
  omega

theorem lt_zero32 {r : I32} (hr : SInt.toInt r = -1) : (decide (r < (0 : I32)) = true) = True := by
  have h0 : SInt.toInt (0 : I32) = 0 := by decide
  simp only [decide_eq_true_eq, eq_iff_iff, iff_true]
  show SInt.toInt r < SInt.toInt (0 : I32)
  rw [hr, h0]
  omega

theorem toU64_one : (SInt.toU 64 (1 : I32)).toNat = 1 := by decide

theorem avail_ge (avail : U64) :
    ((!decide (avail < SInt.toU 64 (1 : I32))) = true) = (1 ≤ avail.toNat) := by
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, eq_iff_iff]
  show ¬ (avail.toNat < (SInt.toU 64 (1 : I32)).toNat) ↔ _
  rw [toU64_one]
  omega

theorem gt_avail (avail : U64) {n : Nat} (hn : n < 2 ^ 31) :
    (decide (SInt.toU 64 (SInt.ofInt 32 (n : Int)) > avail) = true) = (avail.toNat < n) := by
  rw [toU64_ofInt32 hn]
  simp only [decide_eq_true_eq, gt_iff_lt, eq_iff_iff]
  show avail.toNat < (UInt.ofNat 64 n).toNat ↔ _
  rw [uofNat_toNat_lt (by omega)]

/-! ## The buffer grown, then the second `vsnprintf` -/

set_option maxHeartbeats 1000000 in
theorem grow_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    (a1 a2 a3 a4 : Ptr) {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    (contract : Contract.vsnprintfOn k failed vsn g)
    {m M : Mem} {ctx s q fmt ap : Ptr} {v : List Aeneas.Std.U8}
    {tv : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A} {r : I32}
    {y : Aeneas.Std.core.result.Result Aeneas.Std.I32 E × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    (hF : FrameOk m M s q) (hs : InMem m s) (hq : InMem m q) (h_ctx : TallocParent m ctx)
    (hb : TaBstr M s q v) (hf : TaFits M q v.length)
    (hz : Holds32 M (.obj m.blocks.size 0) r) (hr : SInt.toInt r = tv.val.length)
    (hlen : v.length + tv.val.length < 2 ^ 21)
    (hg : g sf cs = .ok (.Ok tv))
    (hy : PrintfRes r y.1 ∧ y.2.val = v ++ tv.val)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val)
    (hva : ∀ n, VaList.peek m ap = some n → M.vaLists[n]? = m.vaLists[n]?)
    (hA : ∀ i, i < m.vaArgs.size → M.vaArgs[i]? = m.vaArgs[i]?) :
    Agree (BodyPost m s q)
      ((growC (resizeC a1 a2 a3 a4) vsn ctx s fmt ap (.obj m.blocks.size 0)).run M) (.ok y) := by
  have hctx : TallocParent M ctx := tallocParent_frameOk h_ctx hF hb.2.2.2.1
  have hn : (UInt.ofNat 64 (tv.val.length + 1)).toNat = tv.val.length + 1 := uofNat_toNat_lt (by omega)
  unfold growC
  simp only [StateT.run_bind]
  rw [run_load32 hz]
  simp only [Equiv.except_bind_ok]
  rw [s_lift, add_one_ok hr (by omega)]
  simp only [Equiv.except_bind_ok]
  rw [toU64_ofInt32 (by omega)]
  refine agree_call (resizeC_spec a1 a2 a3 a4 hctx hb hf (by rw [hn]; omega) (by rw [hn]; omega)) rfl
    fun u Mb hpost => ?_
  obtain ⟨hgr, ⟨q', hb', hf', hfr', hroom⟩, hvA, hvL⟩ := hpost
  rw [hn] at hf' hroom
  have hf'' : TaFits Mb q' (v.length + tv.val.length) := by
    have e : v.length + (tv.val.length + 1) - 1 = v.length + tv.val.length := by omega
    rwa [e] at hf'
  have hroom' : Room Mb q' (v.length + tv.val.length + 1) := by
    have e : v.length + (tv.val.length + 1) = v.length + tv.val.length + 1 := by omega
    rwa [e] at hroom
  have hsz := frameOk_size hF
  refine grow2_spec contract (frameOk_grown hF hgr) hs hq hb' hf'' hroom' ?_
    (holds32_grown hF hs hq hz hgr) hr hlen hg hy h_fmt h_s_fmt h_ap h_s_ap h_args h_s_args
    (fun n hn' => by rw [hvL]; exact hva n hn') (fun i hi => by rw [hvA]; exact hA i hi)
  rcases hfr' with he | he
  · exact .inl he
  · exact .inr fun b o h => by have := he b o h; omega

/-! ## After the first `vsnprintf`: its count kept, the copy ended -/

theorem after1_spec {β : Type} {R : I32 → Mem → β → Prop} (resize : Ptr → Ptr → U64 → M Unit)
    (vsn : Ptr → U64 → Ptr → Ptr → M I32) (ctx s fmt ap : Ptr) {M1 : Mem} {N L c : Nat}
    {avail : U64} {r1 : I32} {blkz blkc : Block}
    (hz : M1.blocks[N]? = some blkz) (hzl : blkz.live = true) (hzs : blkz.data.size = 4)
    (hzr : blkz.readonly = false) (hza : blkz.align = 4)
    (hc : M1.blocks[N + 1]? = some blkc) (hcl : blkc.live = true) (hcd : blkc.data = vaBytes L)
    (hcr : blkc.readonly = false) (hca : blkc.align % 8 = 0) {r' : Aeneas.Std.Result β}
    (hk : Agree R ((branchC resize vsn ctx s fmt ap (.obj N 0) avail r1).run
      { M1 with vaLists := M1.vaLists.modify L fun l => { l with ended := true },
                blocks := (M1.blocks.modify N fun blk =>
                    { blk with data := write blk.data 0 (CVal.encode r1) }).modify (N + 1) fun blk =>
                  { blk with data := write blk.data 0 (Array.replicate VaList.size .undef) } }) r') :
    Agree R ((after1C resize vsn ctx s fmt ap (.obj N 0) (.obj (N + 1) 0) c avail r1).run M1) r' := by
  unfold after1C
  simp only [StateT.run_bind]
  rw [run_store32 hz hzl hzs hzr hza]
  simp only [Equiv.except_bind_ok]
  have hc2 : ({ M1 with blocks := M1.blocks.modify N fun blk =>
      { blk with data := write blk.data 0 (CVal.encode r1) } } : Mem).blocks[N + 1]? = some blkc := by
    show (M1.blocks.modify N _)[N + 1]? = _
    rw [Array.getElem?_modify, if_neg (by omega)]
    exact hc
  refine agree_okOrUb (run_va_end hc2 hcl hcd hcr hca) ?_
  have hz3 := holds32_store hz hzl hzs hza r1
  dsimp only
  rw [run_load32 (holds32_other hz3 fun b o he => by
    cases he
    simp [Array.getElem?_modify])]
  simp only [Equiv.except_bind_ok]
  exact hk

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-- The memory after `after1C`'s store of the count and `va_end`. -/
def endMem (M1 : Mem) (N L : Nat) (r1 : I32) : Mem :=
  { M1 with vaLists := M1.vaLists.modify L fun l => { l with ended := true },
            blocks := (M1.blocks.modify N fun blk =>
                { blk with data := write blk.data 0 (CVal.encode r1) }).modify (N + 1) fun blk =>
              { blk with data := write blk.data 0 (Array.replicate VaList.size .undef) } }

theorem endMem_get {M1 : Mem} {N L : Nat} {r1 : I32} {i : Nat} (h0 : i ≠ N) (h1 : i ≠ N + 1) :
    (endMem M1 N L r1).blocks[i]? = M1.blocks[i]? := by
  simp only [endMem, Array.getElem?_modify]
  rw [if_neg (Ne.symm h1), if_neg (Ne.symm h0)]

theorem endMem_holds {M1 : Mem} {N L : Nat} {r1 : I32} {blkz : Block} (hz : M1.blocks[N]? = some blkz)
    (hzl : blkz.live = true) (hzs : blkz.data.size = 4) (hza : blkz.align = 4) :
    Holds32 (endMem M1 N L r1) (.obj N 0) r1 :=
  holds32_other (holds32_store hz hzl hzs hza r1) fun b o he => by
    cases he
    simp [endMem, Array.getElem?_modify]

theorem endMem_lists {M1 : Mem} {N L : Nat} {r1 : I32} {n : Nat} (hn : n ≠ L) :
    (endMem M1 N L r1).vaLists[n]? = M1.vaLists[n]? := by
  simp only [endMem, Array.getElem?_modify]
  rw [if_neg (Ne.symm hn)]

theorem endMem_frameOk {m M1 : Mem} {s q : Ptr} {L : Nat} {r1 : I32} (hF : FrameOk m M1 s q)
    (hs : InMem m s) (hq : InMem m q) : FrameOk m (endMem M1 m.blocks.size L r1) s q := by
  have h1 := frameOk_modify hF hs hq (j := 0) (by decide)
    (fun blk => { blk with data := write blk.data 0 (CVal.encode r1) }) (fun _ => rfl)
  have h2 := frameOk_modify h1 hs hq (j := 1) (by decide)
    (fun blk => { blk with data := write blk.data 0 (Array.replicate VaList.size .undef) }) (fun _ => rfl)
  exact frameOk_blocks rfl h2

/-! ## The first `vsnprintf` returned the text -/

set_option maxHeartbeats 1000000 in
theorem after1_ok_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    (a1 a2 a3 a4 : Ptr) {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    (contract : Contract.vsnprintfOn k failed vsn g)
    {m M1 : Mem} {ctx s q fmt ap : Ptr} {v : List Aeneas.Std.U8}
    {tv : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    {c : Nat} {avail : U64} {r1 : I32}
    {y : Aeneas.Std.core.result.Result Aeneas.Std.I32 E × Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {blkz blkc : Block}
    (hF : FrameOk m M1 s q) (hs : InMem m s) (hq : InMem m q) (h_ctx : TallocParent m ctx)
    (hb : TaBstr M1 s q v) (hf : TaFits M1 q v.length)
    (hz : M1.blocks[m.blocks.size]? = some blkz) (hzl : blkz.live = true) (hzs : blkz.data.size = 4)
    (hzr : blkz.readonly = false) (hza : blkz.align = 4)
    (hc : M1.blocks[m.blocks.size + 1]? = some blkc) (hcl : blkc.live = true)
    (hcd : blkc.data = vaBytes m.vaLists.size) (hcr : blkc.readonly = false) (hca : blkc.align % 8 = 0)
    (hva : ∀ n, VaList.peek m ap = some n → M1.vaLists[n]? = m.vaLists[n]?)
    (hvn : ∀ n, VaList.peek m ap = some n → n ≠ m.vaLists.size)
    (hA : ∀ i, i < m.vaArgs.size → M1.vaArgs[i]? = m.vaArgs[i]?)
    (hr1 : SInt.toInt r1 = tv.val.length) (hlen : v.length + tv.val.length < 2 ^ 21)
    (hfit : 1 ≤ avail.toNat → tv.val.length + 1 ≤ avail.toNat →
      ∃ qb, q = .obj qb 0 ∧ Region M1 (.obj qb v.length) tv.val)
    (hg : g sf cs = .ok (.Ok tv)) (hy : PrintfRes r1 y.1 ∧ y.2.val = v ++ tv.val)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val) :
    Agree (BodyPost m s q)
      ((after1C (resizeC a1 a2 a3 a4) vsn ctx s fmt ap (.obj m.blocks.size 0)
        (.obj (m.blocks.size + 1) 0) c avail r1).run M1) (.ok y) := by
  apply after1_spec _ _ _ _ _ _ hz hzl hzs hzr hza hc hcl hcd hcr hca
  change Agree _ ((branchC _ _ _ _ _ _ _ _ _).run (endMem M1 m.blocks.size m.vaLists.size r1)) _
  have hF3 := endMem_frameOk (L := m.vaLists.size) (r1 := r1) hF hs hq
  have hz3 : Holds32 (endMem M1 m.blocks.size m.vaLists.size r1) (.obj m.blocks.size 0) r1 :=
    endMem_holds hz hzl hzs hza
  have hget3 : ∀ i, i < m.blocks.size →
      (endMem M1 m.blocks.size m.vaLists.size r1).blocks[i]? = M1.blocks[i]? :=
    fun i hi => endMem_get (by omega) (by omega)
  have hb3 : TaBstr (endMem M1 m.blocks.size m.vaLists.size r1) s q v :=
    taBstr_on hb (fun b o he => hget3 b (hs b o he)) (fun b o he => hget3 b (hq b o he))
  have hf3 : TaFits (endMem M1 m.blocks.size m.vaLists.size r1) q v.length :=
    taFits_on hf fun b o he => hget3 b (hq b o he)
  have hva3 : ∀ n, VaList.peek m ap = some n →
      (endMem M1 m.blocks.size m.vaLists.size r1).vaLists[n]? = m.vaLists[n]? := fun n hn => by
    rw [endMem_lists (hvn n hn)]
    exact hva n hn
  have hA3 : ∀ i, i < m.vaArgs.size → (endMem M1 m.blocks.size m.vaLists.size r1).vaArgs[i]? =
      m.vaArgs[i]? := hA
  have hgrow := grow_spec a1 a2 a3 a4 contract hF3 hs hq h_ctx hb3 hf3 hz3 hr1 hlen hg hy h_fmt h_s_fmt
    h_ap h_s_ap h_args h_s_args hva3 hA3 (ctx := ctx)
  unfold branchC
  rw [if_neg (by rw [not_lt_zero32 hr1]; exact not_false)]
  by_cases ha : 1 ≤ avail.toNat
  · rw [if_pos (by rw [avail_ge]; exact ha)]
    simp only [StateT.run_bind]
    rw [run_load32 hz3]
    simp only [Equiv.except_bind_ok]
    rw [s_lift, add_one_ok hr1 (by omega)]
    simp only [Equiv.except_bind_ok]
    by_cases hfits : avail.toNat < tv.val.length + 1
    · rw [if_pos (by rw [gt_avail avail (by omega)]; exact hfits)]
      exact hgrow
    · rw [if_neg (by rw [gt_avail avail (by omega)]; exact hfits)]
      obtain ⟨qb, rfl, hreg⟩ := hfit ha (by omega)
      have hreg3 : Region (endMem M1 m.blocks.size m.vaLists.size r1) (.obj qb v.length) tv.val :=
        region_ld hreg fun b o he => by
          cases he
          exact liveData_of_eq (hget3 qb (hq qb 0 rfl))
      obtain ⟨M', hrun, hbM, hgM, hoth⟩ := finish_spec (q0 := .obj qb 0) hb3 hreg3 hz3
        (fun b o he o' hs' => by cases he; have := hs _ _ hs'; omega) hr1 (owned_of_frameOk hF3 hq)
      rw [hrun]
      refine Or.inl ⟨r1, M', rfl, y, rfl, hy.1, frameOk_grown hF3 hgM, .obj qb 0,
        by rw [hy.2]; exact hbM, ?_, .inl rfl⟩
      rw [hy.2, List.length_append]
      refine taFits_on (taFits_mono hf3 (by omega)) fun b o he => ?_
      cases he
      obtain ⟨⟨sb, so, hse, -⟩, -, -, -, hob⟩ := hb3
      exact hoth qb fun o' h => hob sb so qb 0 hse rfl (by rw [hse] at h; cases h; rfl)
  · rw [if_neg (by rw [avail_ge]; exact ha), if_pos trivial]
    exact hgrow

/-! ## The first `vsnprintf` failed -/

theorem after1_err_spec {E : Type} (resize : Ptr → Ptr → U64 → M Unit)
    (vsn : Ptr → U64 → Ptr → Ptr → M I32) {m M1 : Mem} {ctx s q fmt ap : Ptr}
    {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8} {c : Nat} {avail : U64} {r1 : I32} {e : E}
    {blkz blkc : Block}
    (hF : FrameOk m M1 s q) (hs : InMem m s) (hq : InMem m q)
    (hb : TaBstr M1 s q v.val) (hf : TaFits M1 q v.val.length)
    (hz : M1.blocks[m.blocks.size]? = some blkz) (hzl : blkz.live = true) (hzs : blkz.data.size = 4)
    (hzr : blkz.readonly = false) (hza : blkz.align = 4)
    (hc : M1.blocks[m.blocks.size + 1]? = some blkc) (hcl : blkc.live = true)
    (hcd : blkc.data = vaBytes m.vaLists.size) (hcr : blkc.readonly = false) (hca : blkc.align % 8 = 0)
    (hr1 : SInt.toInt r1 = -1) :
    Agree (BodyPost m s q)
      ((after1C resize vsn ctx s fmt ap (.obj m.blocks.size 0) (.obj (m.blocks.size + 1) 0) c avail r1).run M1)
      (.ok (.Err e, v)) := by
  apply after1_spec _ _ _ _ _ _ hz hzl hzs hzr hza hc hcl hcd hcr hca
  change Agree _ ((branchC _ _ _ _ _ _ _ _ _).run (endMem M1 m.blocks.size m.vaLists.size r1)) _
  have hget3 : ∀ i, i < m.blocks.size →
      (endMem M1 m.blocks.size m.vaLists.size r1).blocks[i]? = M1.blocks[i]? :=
    fun i hi => endMem_get (by omega) (by omega)
  unfold branchC
  rw [if_pos (by rw [lt_zero32 hr1]; trivial), run_load32 (endMem_holds hz hzl hzs hza)]
  exact Or.inl ⟨r1, _, rfl, _, rfl, hr1, endMem_frameOk hF hs hq, q,
    taBstr_on hb (fun b o he => hget3 b (hs b o he)) (fun b o he => hget3 b (hq b o he)),
    taFits_on hf (fun b o he => hget3 b (hq b o he)), .inl rfl⟩

end Equiv.Printf

namespace Equiv.Printf
open Achates


theorem apartAt_other {i j : Nat} {p : Ptr} {k : Nat} (h : ∀ b o, p = .obj b o → b ≠ i) :
    ApartAt (.obj i j) 1 p k := by
  cases p with
  | obj b o => exact .inl (Ne.symm (h b o rfl))
  | _ => trivial

/-- What the frame keeps across the first `vsnprintf`, which writes only
regions `rs` past the text in the buffer, and the mark of its list as
spent. -/
theorem tail_after {m Ma Mc : Mem} {s q : Ptr} {v : List Aeneas.Std.U8} {rs : List (Ptr × Nat)}
    {B : Option (Nat × Nat)} {blkz blkc : Block}
    (hF : FrameOk m Ma s q) (hs : InMem m s) (hq : InMem m q)
    (hb : TaBstr Ma s q v) (hf : TaFits Ma q v.length)
    (hz : Ma.blocks[m.blocks.size]? = some blkz) (hc : Ma.blocks[m.blocks.size + 1]? = some blkc)
    (hu : UnchangedIn Ma Mc rs)
    (hrs : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → q = .obj b 0 ∧ (v.length : Int) ≤ o) :
    FrameOk m (spentIf B Mc) s q ∧ TaBstr (spentIf B Mc) s q v ∧ TaFits (spentIf B Mc) q v.length ∧
      (spentIf B Mc).blocks[m.blocks.size]? = some blkz ∧
      (spentIf B Mc).blocks[m.blocks.size + 1]? = some blkc := by
  have hbl := spentIf_blocks B Mc
  have hsz := frameOk_size hF
  have hrsb : ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → b < m.blocks.size := by
    intro r hr b o he
    obtain ⟨h1, -⟩ := hrs r hr b o he
    exact hq b 0 h1
  refine ⟨frameOk_blocks hbl (frameOk_unchangedIn hF hu fun r hr b o he => .inl ?_),
    taBstr_on (taBstr_unchangedIn hb hu hrs) (fun _ _ _ => by rw [hbl]) (fun _ _ _ => by rw [hbl]),
    taFits_on (taFits_unchangedIn hf (fun b o he => by have := hq b o he; omega) hu)
      (fun _ _ _ => by rw [hbl]), ?_, ?_⟩
  · obtain ⟨h1, -⟩ := hrs r hr b o he
    rw [h1]
    rfl
  · rw [hbl]
    exact unchangedIn_get hu hz fun r hr j => apartAt_other fun b o he => by
      have := hrsb r hr b o he
      omega
  · rw [hbl]
    exact unchangedIn_get hu hc fun r hr j => apartAt_other fun b o he => by
      have := hrsb r hr b o he
      omega

/-! ## From the first `vsnprintf` on -/

set_option maxHeartbeats 2000000 in
theorem tail_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    (a1 a2 a3 a4 : Ptr) {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    {rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit}
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m Ma : Mem} {ctx s q fmt ap dest : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    {c n0 : Nat} {l0 : VaState} {avail : U64} {blkz blkc : Block}
    (hF : FrameOk m Ma s q) (hs : InMem m s) (hq : InMem m q) (h_ctx : TallocParent m ctx)
    (hb : TaBstr Ma s q v.val) (hf : TaFits Ma q v.val.length)
    (hspare : (q = .null ∧ avail.toNat = 0 ∧ dest = .null) ∨ ∃ qb blk, q = .obj qb 0 ∧
      Ma.blocks[qb]? = some blk ∧ blk.live = true ∧ blk.readonly = false ∧
      v.val.length + avail.toNat = blk.data.size ∧ dest = .obj qb v.val.length)
    (hz : Ma.blocks[m.blocks.size]? = some blkz) (hzl : blkz.live = true) (hzs : blkz.data.size = 4)
    (hzr : blkz.readonly = false) (hza : blkz.align = 4)
    (hc : Ma.blocks[m.blocks.size + 1]? = some blkc) (hcl : blkc.live = true)
    (hcd : blkc.data = vaBytes m.vaLists.size) (hcr : blkc.readonly = false) (hca : blkc.align % 8 = 0)
    (hp0 : VaList.peek m ap = some n0) (hl0 : m.vaLists[n0]? = some l0)
    (hL : Ma.vaLists = m.vaLists.push { args := l0.args, pos := l0.pos, owner := c })
    (hA : Ma.vaArgs = m.vaArgs)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (BodyPost m s q)
      ((tailC (resizeC a1 a2 a3 a4) vsn ctx s fmt ap (.obj m.blocks.size 0)
        (.obj (m.blocks.size + 1) 0) c avail dest).run Ma) (vasprintfR g rr v sf cs) := by
  have hn0 : n0 < m.vaLists.size := (Array.getElem?_eq_some_iff.mp hl0).1
  -- the contract's call, through the copy
  have hpc : VaList.peek Ma (.obj (m.blocks.size + 1) 0) = some m.vaLists.size := peek_vaBytes hc hcl hcd
  have hIs : IsCStr Ma fmt sf := isCStr_frameOk hF h_s_fmt h_fmt
  have hVa : Contract.VaHolds Ma (.obj (m.blocks.size + 1) 0) args := vaHolds_copy h_ap hp0 hl0 hpc hL hA
  have hAr : k.rel Ma sf args cs.val := h_s_args _ _ hF h_args
  have hacc : avail.toNat = 0 ∨ ∃ b off, dest = .obj b off ∧ AccessOk Ma b off avail.toNat 1 true := by
    rcases hspare with ⟨-, h0, -⟩ | ⟨qb, blk, -, hqb, hl, hro, hsz, rfl⟩
    · exact .inl h0
    · refine .inr ⟨qb, _, rfl, ?_⟩
      unfold AccessOk
      rw [hqb]
      exact ⟨hl, by omega, by omega, fun _ => hro, .inl (le_refl _)⟩
  obtain ⟨n1, hn1⟩ := contract Ma dest avail fmt (.obj (m.blocks.size + 1) 0) sf args cs hIs hVa hAr hacc
  have hag := hn1 n1 (le_refl _)
  -- where the call writes
  have hrs : ∀ n : Nat, ∀ r ∈ ([(dest, n)] : List (Ptr × Nat)), ∀ b o, r.1 = .obj b o →
      q = .obj b 0 ∧ (v.val.length : Int) ≤ o := by
    intro n r hr b o he
    simp only [List.mem_singleton] at hr
    subst hr
    rcases hspare with ⟨-, -, hd⟩ | ⟨qb, blk, hq0, -, -, -, -, hd⟩
    · rw [hd] at he
      cases he
    · rw [hd] at he
      cases he
      exact ⟨hq0, le_refl _⟩
  -- the copy's list, and the caller's
  generalize hB : ((VaList.peek Ma (.obj (m.blocks.size + 1) 0)).bind
    fun n => Ma.vaLists[n]?.map fun l => (n, l.pos)) = B
  have hBn : ∀ n pos, B = some (n, pos) → n ≠ n0 := by
    intro n pos h
    rw [← hB, hpc] at h
    have h' : Option.map (fun l => (m.vaLists.size, l.pos)) Ma.vaLists[m.vaLists.size]? =
        some (n, pos) := h
    cases hx : Ma.vaLists[m.vaLists.size]? with
    | none =>
      rw [hx] at h'
      cases h'
    | some l =>
      rw [hx] at h'
      cases h'
      omega
  have hlists : ∀ r1 Mc, (vsn dest avail fmt (.obj (m.blocks.size + 1) 0)).run Ma = .ok (r1, Mc) →
      (∀ n, VaList.peek m ap = some n → (spentIf B Mc).vaLists[n]? = m.vaLists[n]?) ∧
      (∀ i, i < m.vaArgs.size → (spentIf B Mc).vaArgs[i]? = m.vaArgs[i]?) := by
    intro r1 Mc hrun
    obtain ⟨hvA, hvL⟩ := contract_va _ _ _ _ _ _ _ hrun
    refine ⟨fun n hn => ?_, fun i hi => ?_⟩
    · rw [hp0] at hn
      cases hn
      rw [spentIf_vaLists_other hBn]
      obtain ⟨l', hl', -, -, hk⟩ := hvL n0 l0
        (by rw [hL, Array.getElem?_push, if_neg (by omega)]; exact hl0)
      rw [hl', hk (by rw [hpc]; intro h; cases h; omega), hl0]
    · rw [spentIf_vaArgs, hvA i (by rw [hA]; exact hi), hA]
  -- the port's result
  obtain ⟨y, hy, hroom⟩ := h_room
  have hy0 := hy
  unfold vasprintfR at hy0
  obtain ⟨z, hg, -⟩ := Equiv.r_bind_ok hy0
  rw [hy]
  unfold tailC
  simp only [StateT.run_bind]
  rw [run_passing, bind_assoc, hB]
  cases z with
  | Ok tv =>
    obtain ⟨hy1, hy2⟩ := vasprintfR_ok_inv hg hy
    have hlen : v.val.length + tv.val.length < 2 ^ 21 := by
      have h := hroom
      unfold TaRoom allocBound at h
      rw [hy2, List.length_append] at h
      omega
    refine agree_call_eq hag hg fun r1 Mc hrun hP => ?_
    simp only [Equiv.except_bind_ok]
    obtain ⟨hr1, h0, hpos⟩ := hP
    obtain ⟨hl1, hA1⟩ := hlists r1 Mc hrun
    obtain ⟨rs, hu, hrs'⟩ : ∃ rs, UnchangedIn Ma Mc rs ∧
        ∀ r ∈ rs, ∀ b o, r.1 = .obj b o → q = .obj b 0 ∧ (v.val.length : Int) ≤ o := by
      by_cases ha0 : avail.toNat = 0
      · exact ⟨[], h0 ha0, by simp⟩
      · exact ⟨_, (hpos (by omega)).1, hrs _⟩
    obtain ⟨hF1, hb1, hf1, hz1, hc1⟩ := tail_after (B := B) hF hs hq hb hf hz hc hu hrs'
    refine after1_ok_spec a1 a2 a3 a4 contract hF1 hs hq h_ctx hb1 hf1 hz1 hzl hzs hzr hza hc1 hcl hcd
      hcr hca hl1 (fun n hn => ?_) hA1 hr1 hlen (fun ha1 ha2 => ?_) hg ⟨?_, hy2⟩ h_fmt h_s_fmt h_ap
      h_s_ap h_args h_s_args
    · rw [hp0] at hn
      cases hn
      omega
    · rcases hspare with ⟨-, h0', -⟩ | ⟨qb, blk, hq0, -, -, -, -, hd⟩
      · omega
      · refine ⟨qb, hq0, ?_⟩
        have hreg := (hpos (by omega)).2
        rw [List.take_of_length_le (by omega), hd] at hreg
        exact region_ld (region_prefix hreg) fun _ _ _ => liveData_of_eq (by rw [spentIf_blocks])
    · rw [hy1]
      exact printfRes_ok hr1 (by omega)
  | Err e =>
    have hy' := vasprintfR_err (rr := rr) (v := v) hg
    rw [hy'] at hy
    cases Aeneas.Std.Result.ok_injective hy
    refine agree_call_eq hag hg fun r1 Mc hrun hP => ?_
    simp only [Equiv.except_bind_ok]
    obtain ⟨hr1, hu⟩ := hP (h_mod e hg)
    obtain ⟨hF1, hb1, hf1, hz1, hc1⟩ := tail_after (B := B) hF hs hq hb hf hz hc hu (hrs _)
    exact after1_err_spec _ _ hF1 hs hq hb1 hf1 hz1 hzl hzs hzr hza hc1 hcl hcd hcr hca hr1



/-- `undefine` of a fresh local: its bytes are undefined already. -/
theorem run_undefine_fresh {M : Mem} {b n : Nat} {blk : Block} (hb : M.blocks[b]? = some blk)
    (hl : blk.live = true) (hro : blk.readonly = false) (hd : blk.data = Array.replicate n .undef) :
    (Mem.undefine (.obj b 0) n).run M = .ok ((), M) := by
  unfold Mem.undefine Mem.fill
  have ha : AccessOk M b 0 (Array.replicate n MByte.undef).size 1 true := by
    unfold AccessOk
    rw [hb]
    exact ⟨hl, le_refl _, by simp [hd], fun _ => hro, .inl (le_refl _)⟩
  rw [s_storeBytes ha]
  have he : M.blocks.modify b (fun blk =>
      { blk with data := write blk.data (Int.toNat 0) (Array.replicate n MByte.undef) }) = M.blocks := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_modify]
    split
    · rename_i hbi
      subst hbi
      rw [hb]
      show some { blk with data := write blk.data (Int.toNat 0) (Array.replicate n .undef) } = some blk
      congr 1
      cases blk
      simp only at hd
      subst hd
      simp only [Int.toNat_zero, write_replicate_undef]
    · rfl
  rw [he]

theorem sub_ofNat_toNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    (UInt.ofNat 64 a - UInt.ofNat 64 b).toNat = a - b := by
  show (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  have e : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- The body after its locals are cleared and the copy made. -/
def body2C (resize : Ptr → Ptr → U64 → M Unit) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (talloc_ctx s fmt ap size_1 copy_2 : Ptr) (c : Nat) : M I32 := do
  let t1 : Ptr ← Mem.load Ptr s
  let t2 : U64 ← Talloc.ta_get_size t1
  let t3 : Ptr ← Ptr.add s 1 8
  let t4 : U64 ← Mem.load U64 t3
  let t5 : Ptr ← Mem.load Ptr s
  if (t5 != Ptr.null) = true then do
    let t6 : Ptr ← Mem.load Ptr s
    let t7 : Ptr ← Ptr.add s 1 8
    let t8 : U64 ← Mem.load U64 t7
    let t9 : Ptr ← Ptr.add t6 1 (UInt.toInt t8)
    tailC resize vsn talloc_ctx s fmt ap size_1 copy_2 c (t2 - t4) t9
  else tailC resize vsn talloc_ctx s fmt ap size_1 copy_2 c (t2 - t4) Ptr.null

theorem bodyC_eq (resize vsn) (talloc_ctx s fmt ap size_1 copy_2 : Ptr) (c : Nat) :
    bodyC resize vsn talloc_ctx s fmt ap size_1 copy_2 c = (do
      Mem.undefine size_1 4
      Mem.undefine copy_2 24
      VaList.copy copy_2 ap c
      body2C resize vsn talloc_ctx s fmt ap size_1 copy_2 c) := rfl

/-! ## The body from its first load -/

set_option maxHeartbeats 2000000 in
theorem body2_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    (a1 a2 a3 a4 : Ptr) {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    {rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit}
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m Mb : Mem} {ctx s q fmt ap : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    {c n0 : Nat} {l0 : VaState} {blkz blkc : Block}
    (hF : FrameOk m Mb s q) (hs : InMem m s) (hq : InMem m q) (h_ctx : TallocParent m ctx)
    (hb : TaBstr Mb s q v.val) (hf : TaFits Mb q v.val.length) (h_short : TaRoom v.val)
    (hz : Mb.blocks[m.blocks.size]? = some blkz) (hzl : blkz.live = true) (hzs : blkz.data.size = 4)
    (hzr : blkz.readonly = false) (hza : blkz.align = 4)
    (hc : Mb.blocks[m.blocks.size + 1]? = some blkc) (hcl : blkc.live = true)
    (hcd : blkc.data = vaBytes m.vaLists.size) (hcr : blkc.readonly = false) (hca : blkc.align % 8 = 0)
    (hp0 : VaList.peek m ap = some n0) (hl0 : m.vaLists[n0]? = some l0)
    (hL : Mb.vaLists = m.vaLists.push { args := l0.args, pos := l0.pos, owner := c })
    (hA : Mb.vaArgs = m.vaArgs)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (BodyPost m s q)
      ((body2C (resizeC a1 a2 a3 a4) vsn ctx s fmt ap (.obj m.blocks.size 0)
        (.obj (m.blocks.size + 1) 0) c).run Mb) (vasprintfR g rr v sf cs) := by
  have hb0 := hb
  obtain ⟨-, hf0, ⟨q8, hadd, hld⟩, hbuf, -⟩ := hb0
  obtain ⟨-, hld0⟩ := fieldIs_zero.mp hf0
  have hlen : v.val.length < 2 ^ 21 := by
    unfold TaRoom allocBound at h_short
    omega
  unfold body2C
  simp only [StateT.run_bind]
  rw [hld0]
  simp only [Equiv.except_bind_ok]
  rcases hbuf with ⟨rfl, hv⟩ | ⟨⟨qb, blk, rfl, hqb, hql, hqk, hqro⟩, hreg⟩
  · rw [run_ta_get_size_null]
    simp only [Equiv.except_bind_ok]
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    rw [hld]
    simp only [Equiv.except_bind_ok]
    rw [hld0]
    simp only [Equiv.except_bind_ok, Equiv.Loop.ptr_null_bne_null, Bool.false_eq_true, ↓reduceIte]
    refine tail_spec a1 a2 a3 a4 contract contract_va hF hs hq h_ctx hb hf (.inl ⟨rfl, ?_, rfl⟩) hz hzl
      hzs hzr hza hc hcl hcd hcr hca hp0 hl0 hL hA h_fmt h_s_fmt h_ap h_s_ap h_args h_s_args h_room h_mod
    rw [hv]
    decide
  · obtain ⟨b2, off2, blk2, he2, hb2, -, h02, hsz2, -⟩ := hreg
    cases he2
    rw [hqb] at hb2
    cases hb2
    have hsize : blk.data.size < 2 ^ 64 := by
      have := hf qb blk rfl hqb
      unfold allocBound at this
      omega
    rw [run_ta_get_size_obj hqb hql hqk]
    simp only [Equiv.except_bind_ok]
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    rw [hld]
    simp only [Equiv.except_bind_ok]
    rw [hld0]
    simp only [Equiv.except_bind_ok, Equiv.Loop.ptr_obj_bne_null, ↓reduceIte, StateT.run_bind]
    rw [hld0]
    simp only [Equiv.except_bind_ok]
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    rw [hld]
    simp only [Equiv.except_bind_ok]
    have hv64 : UInt.toInt (UInt.ofNat 64 v.val.length) = (v.val.length : Int) := by
      simp only [UInt.toInt, UInt.ofNat, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have haddq : AddOk Mb qb 0 1 (UInt.toInt (UInt.ofNat 64 v.val.length)) := by
      unfold AddOk
      rw [hqb, hv64]
      refine ⟨hql, by omega, ?_⟩
      push_cast at hsz2
      omega
    rw [s_add haddq]
    simp only [Equiv.except_bind_ok]
    have hdest : (0 : Int) + UInt.toInt (UInt.ofNat 64 v.val.length) * ((1 : Nat) : Int) = v.val.length := by
      rw [hv64]
      simp
    rw [hdest]
    have hle : v.val.length ≤ blk.data.size := by
      push_cast at hsz2
      omega
    refine tail_spec a1 a2 a3 a4 contract contract_va hF hs hq h_ctx hb hf
      (.inr ⟨qb, blk, rfl, hqb, hql, hqro, ?_, rfl⟩) hz hzl hzs hzr hza hc hcl hcd hcr hca hp0 hl0 hL hA
      h_fmt h_s_fmt h_ap h_s_ap h_args h_s_args h_room h_mod
    rw [sub_ofNat_toNat hle hsize]
    omega

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-! ## The body, from the frame's push -/

set_option maxHeartbeats 2000000 in
theorem body_spec {A E : Type} {k : Contract.ArgRel A} {failed : Aeneas.Std.I32 → E}
    (a1 a2 a3 a4 : Ptr) {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    {rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit}
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m M0 : Mem} {ctx s q fmt ap : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A} (c : Nat)
    (hF0 : FrameOk m M0 s q) (hs : InMem m s) (hq : InMem m q)
    (hold : ∀ i, i < m.blocks.size → M0.blocks[i]? = m.blocks[i]?)
    (hN0 : M0.blocks[m.blocks.size]? = some (localBlk 4 4))
    (hN1 : M0.blocks[m.blocks.size + 1]? = some (localBlk 24 8))
    (hM0L : M0.vaLists = m.vaLists) (hM0A : M0.vaArgs = m.vaArgs)
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fits : TaFits m q v.val.length)
    (h_short : TaRoom v.val)
    (h_fmt : IsCStr m fmt sf) (h_s_fmt : TaApartPtr s q fmt)
    (h_ap : Contract.VaHolds m ap args) (h_s_ap : TaApartPtr s q ap)
    (h_args : k.rel m sf args cs.val) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (BodyPost m s q)
      ((bodyC (resizeC a1 a2 a3 a4) vsn ctx s fmt ap (.obj m.blocks.size 0)
        (.obj (m.blocks.size + 1) 0) c).run M0) (vasprintfR g rr v sf cs) := by
  have hap := h_ap
  obtain ⟨n0, l0, a0, hp0, hl0, he0, hsp0, -, -, -⟩ := hap
  have hpeek : VaList.peek M0 ap = some n0 := peek_ld hp0 (liveData_of_apart hF0 h_s_ap)
  have hl0' : M0.vaLists[n0]? = some l0 := by rw [hM0L]; exact hl0
  rw [bodyC_eq]
  simp only [StateT.run_bind]
  rw [run_undefine_fresh hN0 rfl rfl rfl]
  simp only [Equiv.except_bind_ok]
  rw [run_undefine_fresh hN1 rfl rfl rfl]
  simp only [Equiv.except_bind_ok]
  refine agree_okOrUb (run_va_copy hN1 rfl rfl rfl (by decide) hpeek hl0' he0 hsp0) ?_
  have hget : ∀ i, i < m.blocks.size →
      (M0.blocks.modify (m.blocks.size + 1) fun blk =>
        { blk with data := write blk.data 0 (vaBytes M0.vaLists.size) })[i]? = m.blocks[i]? := by
    intro i hi
    rw [Array.getElem?_modify, if_neg (by omega), hold i hi]
  have hcblk : (M0.blocks.modify (m.blocks.size + 1) fun blk =>
        { blk with data := write blk.data 0 (vaBytes M0.vaLists.size) })[m.blocks.size + 1]? =
      some { localBlk 24 8 with data := vaBytes m.vaLists.size } := by
    rw [Array.getElem?_modify, if_pos rfl, hN1, hM0L]
    show some { localBlk 24 8 with data := write (localBlk 24 8).data 0 (vaBytes m.vaLists.size) } = _
    rw [Loop.write_all _ _ (by simp [vaBytes, localBlk, VaList.size])]
  have hzblk : (M0.blocks.modify (m.blocks.size + 1) fun blk =>
        { blk with data := write blk.data 0 (vaBytes M0.vaLists.size) })[m.blocks.size]? =
      some (localBlk 4 4) := by
    rw [Array.getElem?_modify, if_neg (by omega), hN0]
  dsimp only
  exact body2_spec a1 a2 a3 a4 contract contract_va
    (frameOk_blocks rfl (frameOk_modify hF0 hs hq (j := 1) (by decide) _ fun _ => rfl))
    hs hq h_ctx (taBstr_on h_s (fun b o he => hget b (hs b o he)) (fun b o he => hget b (hq b o he)))
    (taFits_on h_fits fun b o he => hget b (hq b o he)) h_short hzblk rfl rfl rfl rfl hcblk rfl rfl rfl
    (by simp [localBlk]) hp0 hl0 (by rw [hM0L]) hM0A h_fmt h_s_fmt h_ap h_s_ap h_args h_s_args h_room h_mod

/-! ## `bstr_xappend_vasprintf` -/

set_option maxHeartbeats 2000000 in
/-- The template: the emitted `bstr_xappend_vasprintf`, its callees taken
as parameters (`resize_append`'s body at the four strings of its
assertion, and libc's `vsnprintf` with its contract), against the port's
body with its callees as parameters (`cprintf::vsnprintf` and
`resize_append`). -/
theorem vasprintf_template {A E : Type} (k : Contract.ArgRel A) (failed : Aeneas.Std.I32 → E)
    (a1 a2 a3 a4 : Ptr) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E))
    (rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit)
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m : Mem} {ctx s q fmt ap : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fmt : IsCStr m fmt sf)
    (h_ap : Contract.VaHolds m ap args) (h_args : k.rel m sf args cs.val)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_ap : TaApartPtr s q ap) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_fits : TaFits m q v.val.length) (h_short : TaRoom v.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (fun r m' y => PrintfRes r y.1 ∧ TaGrown m m' s q ∧
        ∃ q', TaBstr m' s q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q')
      ((vasprintfC (resizeC a1 a2 a3 a4) vsn ctx s fmt ap).run m) (vasprintfR g rr v sf cs) := by
  obtain ⟨hs, hq⟩ := inMem_of_taBstr h_s
  have hbuf : TaBuf m q v.val := h_s.2.2.2.1
  rw [vasprintfC_eq]
  unfold vasprintfC'
  simp only [StateT.run_bind]
  rw [run_va_call]
  simp only [Equiv.except_bind_ok]
  rw [Equiv.s_alloca_first _ _ (by decide)]
  simp only [Equiv.except_bind_ok]
  rw [Equiv.s_alloca_framed _ _ (by decide)]
  simp only [Equiv.except_bind_ok, List.length_cons, List.length_nil, List.cons_append,
    List.nil_append]
  have hN0 := framed_new (m := { m with vaCalls := m.vaCalls + 1 }) (fr := [localBlk 4 4, localBlk 24 8]) 0
  have hN1 := framed_new (m := { m with vaCalls := m.vaCalls + 1 }) (fr := [localBlk 4 4, localBlk 24 8]) 1
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hN0 hN1
  refine agree_bind_left (body_spec (m := { m with vaCalls := m.vaCalls + 1 }) a1 a2 a3 a4 contract
    contract_va m.vaCalls (frameOk_start _ hbuf) hs hq (fun i hi => framed_old hi) hN0 hN1 rfl rfl
    h_ctx (taBstr_on h_s (fun _ _ _ => rfl) (fun _ _ _ => rfl)) h_fits h_short h_fmt h_s_fmt h_ap h_s_ap
    (k.keep h_args fun _ _ _ _ _ _ _ _ => liveData_of_eq rfl) h_s_args h_room h_mod) ?_
  intro r M' y hpost
  obtain ⟨hres, hF, q', hb', hf', hfr⟩ := hpost
  have h3 := s_popFrame [.obj m.blocks.size 0, .obj (m.blocks.size + 1) 0] M'
  obtain ⟨hg, q'', hb3, hf3, hfr3⟩ := frameOk_end (m := { m with vaCalls := m.vaCalls + 1 }) hF hs hq
    hb' hf' hfr h3
  dsimp only
  rw [h3]
  simp only [Equiv.except_bind_ok]
  refine agree_okOrUb (run_checkEnded _ _) ?_
  exact Or.inl ⟨r, _, rfl, y, rfl, hres, hg, q'', hb3, hf3, hfr3⟩

end Equiv.Printf

namespace Equiv.Printf
open Achates

/-! ## `bstr_xappend_asprintf` -/

theorem run_va_enter (args : List VArg) (m : Mem) :
    (VaList.enter args).run m = .ok (m.vaArgs.size,
      { m with vaArgs := m.vaArgs.push { args := (args.map fun a => (a.ty, a.bytes)).toArray } }) := rfl

theorem run_va_leave (n : Nat) (m : Mem) :
    (VaList.leave n).run m =
      .ok ((), { m with vaArgs := m.vaArgs.modify n fun a => { a with live := false } }) := rfl

/-- The memory after `va_start` into the fresh local `db`. -/
def startMem (mc : Mem) (db a c : Nat) : Mem :=
  { mc with vaLists := mc.vaLists.push { args := a, owner := c },
            blocks := mc.blocks.modify db fun blk =>
              { blk with data := write blk.data 0 (vaBytes mc.vaLists.size) } }

theorem run_va_start {mc : Mem} {db : Nat} {dblk : Block} (hd : mc.blocks[db]? = some dblk)
    (hdl : dblk.live = true) (hdd : dblk.data = Array.replicate VaList.size .undef)
    (hdro : dblk.readonly = false) (hdal : dblk.align % 8 = 0) (a c : Nat) :
    (VaList.start (.obj db 0) a c).run mc = .ok ((), startMem mc db a c) := by
  unfold VaList.start
  rw [run_fresh_none _ _ (peek_undef hd hdd)]
  have ha : AccessOk { mc with vaLists := mc.vaLists.push { args := a, owner := c } }
      db 0 (vaBytes mc.vaLists.size).size VaList.align true := by
    rw [show (vaBytes mc.vaLists.size).size = VaList.size from Array.size_ofFn]
    exact accessOk_va (mc := { mc with vaLists := mc.vaLists.push _ }) hd hdl
      (by rw [hdd, Array.size_replicate]) hdro hdal true VaList.align (.inr rfl)
  rw [s_storeBytes ha]
  rfl

theorem frameOk1_start (m : Mem) {s q : Ptr} {v : List Aeneas.Std.U8} (hq : TaBuf m q v) :
    FrameOkN 1 m (framed m [localBlk 24 8]) s q := by
  refine ⟨_, rfl, fun j blk hj => ?_, taGrown_refl (v := v) ?_⟩
  · match j, hj with
    | 0, hj => cases hj; rfl
  · exact taBuf_same sameOld_framed hq

theorem frameOkN_size {k : Nat} {m M : Mem} {s q : Ptr} (hF : FrameOkN k m M s q) :
    m.blocks.size + k ≤ M.blocks.size := by
  obtain ⟨fr, hl, -, hg⟩ := hF
  have := hg.1
  rw [framed_size, hl] at this
  exact this

theorem frameOkN_get {k : Nat} {m M : Mem} {s q : Ptr} (hF : FrameOkN k m M s q) (hs : InMem m s)
    (hq : InMem m q) {j : Nat} (hj : j < k) {blk : Block} (hb : M.blocks[m.blocks.size + j]? = some blk) :
    blk.parent = none := by
  obtain ⟨fr, hl, hp, hg⟩ := hF
  obtain ⟨b0, hb0⟩ : ∃ b0, fr[j]? = some b0 := ⟨fr[j], List.getElem?_eq_getElem (by omega)⟩
  have := taGrown_frame_get hg hs hq hb0 (hp j b0 hb0)
  rw [this] at hb
  cases hb
  exact hp j _ hb0

theorem liveData_of_old {m M : Mem} (h : ∀ i, i < m.blocks.size → M.blocks[i]? = m.blocks[i]?)
    (b : Nat) : LiveData m M b := fun blk hb =>
  liveData_of_eq (h b (Array.getElem?_eq_some_iff.mp hb).1) blk hb

/-- The body of `bstr_xappend_asprintf` between the frame's push and its
pop. -/
def asBodyC (inner : Ptr → Ptr → Ptr → Ptr → M I32) (talloc_ctx s fmt ap_1 : Ptr) (va_args c : Nat) :
    M I32 := do
  Mem.undefine ap_1 24
  VaList.start ap_1 va_args c
  let t1 : I32 ← VaList.passing ap_1 (inner talloc_ctx s fmt ap_1)
  VaList.end ap_1 c
  pure t1

/-- `asprintfC` with its body named. -/
def asprintfC' (inner : Ptr → Ptr → Ptr → Ptr → M I32) (talloc_ctx : Ptr) (s : Ptr) (fmt : Ptr)
    («variadic args» : List VArg) : M I32 := do
  let «va args» ← VaList.enter «variadic args»
  let «va call» ← VaList.call
  let ap_1 ← Mem.alloca 24 8
  let result : I32 ← asBodyC inner talloc_ctx s fmt ap_1 «va args» «va call»
  Mem.popFrame [ap_1]
  VaList.checkEnded «va call»
  VaList.leave «va args»
  pure result

theorem asprintfC_eq (inner) (talloc_ctx s fmt : Ptr) (args : List VArg) :
    asprintfC inner talloc_ctx s fmt args = asprintfC' inner talloc_ctx s fmt args := rfl

set_option maxHeartbeats 4000000 in
theorem asBody_spec {A E : Type} (k : Contract.ArgRel A) (failed : Aeneas.Std.I32 → E)
    (a1 a2 a3 a4 : Ptr) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E))
    (rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit)
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m M0 : Mem} {ctx s q fmt : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A} (nA c : Nat)
    (hF0 : FrameOkN 1 m M0 s q) (hs : InMem m s) (hq : InMem m q)
    (hold : ∀ i, i < m.blocks.size → M0.blocks[i]? = m.blocks[i]?)
    (hN : M0.blocks[m.blocks.size]? = some (localBlk 24 8))
    (hM0L : M0.vaLists = m.vaLists) (hM0A : M0.vaArgs = m.vaArgs)
    (hA : m.vaArgs[nA]? = some { args := (args.map fun a => (a.ty, a.bytes)).toArray })
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fmt : IsCStr m fmt sf)
    (h_args : k.rel m sf args cs.val)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_fits : TaFits m q v.val.length) (h_short : TaRoom v.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (fun r M y => PrintfRes r y.1 ∧ FrameOkN 1 m M s q ∧
        ∃ q', TaBstr M s q' y.2.val ∧ TaFits M q' y.2.val.length ∧
          (q' = q ∨ ∀ b o, q' = .obj b o → m.blocks.size + 1 ≤ b))
      ((asBodyC (vasprintfC (resizeC a1 a2 a3 a4) vsn) ctx s fmt (.obj m.blocks.size 0) nA c).run M0)
      (vasprintfR g rr v sf cs) := by
  have hsz0 := frameOkN_size hF0
  unfold asBodyC
  simp only [StateT.run_bind]
  rw [run_undefine_fresh hN rfl rfl rfl]
  simp only [Equiv.except_bind_ok]
  rw [run_va_start hN rfl rfl rfl (by decide)]
  simp only [Equiv.except_bind_ok]
  rw [run_passing, bind_assoc]
  have hget : ∀ i, i < m.blocks.size → (startMem M0 m.blocks.size nA c).blocks[i]? = m.blocks[i]? := by
    intro i hi
    show (M0.blocks.modify _ _)[i]? = _
    rw [Array.getElem?_modify, if_neg (by omega), hold i hi]
  have hNs : (startMem M0 m.blocks.size nA c).blocks[m.blocks.size]? =
      some { localBlk 24 8 with data := vaBytes m.vaLists.size } := by
    show (M0.blocks.modify _ _)[m.blocks.size]? = _
    rw [Array.getElem?_modify, if_pos rfl, hN, hM0L]
    show some { localBlk 24 8 with data := write (localBlk 24 8).data 0 (vaBytes m.vaLists.size) } = _
    rw [Loop.write_all _ _ (by simp [vaBytes, localBlk, VaList.size])]
  have hFs : FrameOkN 1 m (startMem M0 m.blocks.size nA c) s q :=
    frameOk_blocks rfl (frameOk_modify hF0 hs hq (j := 0) (by decide)
      (fun blk => { blk with data := write blk.data 0 (vaBytes M0.vaLists.size) }) fun _ => rfl)
  have hqN : parentOf q ≠ some m.blocks.size := parentOf_ne_of_inMem hq (le_refl _)
  have hsN : ∀ o, s ≠ .obj m.blocks.size o := fun o he => by
    have := hs _ _ he
    omega
  refine agree_bind_left (vasprintf_template k failed a1 a2 a3 a4 vsn g rr contract contract_va
    ?h_ctx ?h_s ?h_fmt ?h_ap ?h_args h_s_fmt ?h_s_ap h_s_args ?h_fits h_short h_room h_mod) ?_
  case h_ctx =>
    rcases h_ctx with h | ⟨b, blk, rfl, hb, hl, hk⟩
    · exact .inl h
    · exact .inr ⟨b, blk, rfl, by rw [hget b (Array.getElem?_eq_some_iff.mp hb).1]; exact hb, hl, hk⟩
  case h_s =>
    exact taBstr_on h_s (fun b o he => hget b (hs b o he)) (fun b o he => hget b (hq b o he))
  case h_fmt =>
    exact region_ld h_fmt fun b _ _ => liveData_of_old hget b
  case h_ap =>
    refine ⟨M0.vaLists.size, { args := nA, owner := c },
      { args := (args.map fun a => (a.ty, a.bytes)).toArray }, ?_, ?_, rfl, rfl, ?_, rfl, ?_⟩
    · rw [hM0L]
      exact peek_vaBytes hNs rfl rfl
    · show (M0.vaLists.push _)[M0.vaLists.size]? = _
      simp
    · show M0.vaArgs[nA]? = _
      rw [hM0A]
      exact hA
    · simp
  case h_args =>
    exact k.keep h_args fun _ _ _ _ _ b _ _ => liveData_of_old hget b
  case h_s_ap =>
    constructor
    · intro b o b' o' h1 h2
      cases h2
      have := hs _ _ h1
      omega
    · intro b o b' o' h1 h2
      cases h2
      have := hq _ _ h1
      omega
  case h_fits =>
    exact taFits_on h_fits fun b o he => hget b (hq b o he)
  intro r M' y hpost
  obtain ⟨hres, hg, q', hb', hf', hfr⟩ := hpost
  dsimp only
  simp only [Equiv.except_bind_ok]
  generalize ((VaList.peek _ _).bind fun n => _) = B
  have hNM : (spentIf B M').blocks[m.blocks.size]? = some { localBlk 24 8 with data := vaBytes m.vaLists.size } := by
    rw [spentIf_blocks]
    exact taGrown_get_same hg hNs hqN hsN rfl
  refine agree_okOrUb (run_va_end hNM rfl rfl rfl (by simp [localBlk])) ?_
  have hF' := frameOk_blocks rfl (frameOk_modify (frameOk_blocks (spentIf_blocks B M') (frameOk_grown hFs hg))
    hs hq (j := 0) (by decide)
    (fun blk => { blk with data := write blk.data 0 (Array.replicate VaList.size MByte.undef) }) fun _ => rfl)
  have hsS : (startMem M0 m.blocks.size nA c).blocks.size = M0.blocks.size := by simp [startMem]
  have hne : ∀ b o, (s = .obj b o ∨ q' = .obj b o) → m.blocks.size ≠ b := by
    rintro b o (he | he)
    · have := hs b o he
      omega
    · rcases hfr with rfl | hfr
      · have := hq b o he
        omega
      · have := hfr b o he
        omega
  refine Or.inl ⟨r, _, rfl, y, rfl, hres, hF', q', taBstr_on hb' (fun b o he => ?_) (fun b o he => ?_),
    taFits_on hf' (fun b o he => ?_), ?_⟩
  · simp only [Array.getElem?_modify, spentIf_blocks]
    rw [if_neg (hne b o (.inl he))]
  · simp only [Array.getElem?_modify, spentIf_blocks]
    rw [if_neg (hne b o (.inr he))]
  · simp only [Array.getElem?_modify, spentIf_blocks]
    rw [if_neg (hne b o (.inr he))]
  · rcases hfr with rfl | hfr
    · exact .inl rfl
    · exact .inr fun b o he => by
        have := hfr b o he
        omega

/-- The memory after the entry of a variadic call with `args` that uses
`va_start`: its arguments pushed and its call counted. -/
def callMem (m : Mem) (args : List VArg) : Mem :=
  { m with vaArgs := m.vaArgs.push { args := (args.map fun a => (a.ty, a.bytes)).toArray },
           vaCalls := m.vaCalls + 1 }

set_option maxHeartbeats 4000000 in
/-- The template of `bstr_xappend_asprintf`: its body, `va_start` into a
local and the call of the emitted `bstr_xappend_vasprintf`, against the
port's `bstr_xappend_vasprintf` on the same arguments. -/
theorem asprintf_template {A E : Type} (k : Contract.ArgRel A) (failed : Aeneas.Std.I32 → E)
    (a1 a2 a3 a4 : Ptr) (vsn : Ptr → U64 → Ptr → Ptr → M I32)
    (g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E))
    (rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit)
    (contract : Contract.vsnprintfOn k failed vsn g) (contract_va : Contract.vaKept vsn)
    {m : Mem} {ctx s q fmt : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fmt : IsCStr m fmt sf)
    (h_args : k.rel m sf args cs.val)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_args : ArgsStay k s q sf args cs.val)
    (h_fits : TaFits m q v.val.length) (h_short : TaRoom v.val)
    (h_room : ∃ y, vasprintfR g rr v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Agree (fun r m' y => PrintfRes r y.1 ∧ TaGrown m m' s q ∧
        ∃ q', TaBstr m' s q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q')
      ((asprintfC (vasprintfC (resizeC a1 a2 a3 a4) vsn) ctx s fmt args).run m)
      (vasprintfR g rr v sf cs) := by
  obtain ⟨hs, hq⟩ := inMem_of_taBstr h_s
  have hbuf : TaBuf m q v.val := h_s.2.2.2.1
  rw [asprintfC_eq]
  unfold asprintfC'
  simp only [StateT.run_bind]
  rw [run_va_enter]
  simp only [Equiv.except_bind_ok]
  rw [run_va_call]
  simp only [Equiv.except_bind_ok]
  rw [Equiv.s_alloca_first _ _ (by decide)]
  simp only [Equiv.except_bind_ok]
  have hN := framed_new (m := callMem m args) (fr := [localBlk 24 8]) 0
  simp only [Nat.add_zero, List.getElem?_cons_zero] at hN
  refine agree_bind_left (asBody_spec (m := callMem m args) k failed a1 a2 a3 a4 vsn g rr contract contract_va m.vaArgs.size m.vaCalls
    (frameOk1_start _ hbuf) hs hq (fun i hi => framed_old hi) hN rfl rfl (by simp [callMem]) h_ctx
    (taBstr_on h_s (fun _ _ _ => rfl) (fun _ _ _ => rfl)) h_fmt
    (k.keep h_args fun _ _ _ _ _ _ _ _ => liveData_of_eq rfl) h_s_fmt h_s_args h_fits h_short
    h_room h_mod) ?_
  intro r M' y hpost
  obtain ⟨hres, hF, q', hb', hf', hfr⟩ := hpost
  have h3 := s_popFrame [.obj m.blocks.size 0] M'
  obtain ⟨hg, q'', hb3, hf3, hfr3⟩ := frameOk_end (m := callMem m args) hF hs hq hb' hf' hfr h3
  dsimp only
  rw [h3]
  simp only [Equiv.except_bind_ok]
  refine agree_okOrUb (run_checkEnded _ _) ?_
  simp only [Equiv.except_bind_ok, run_va_leave]
  exact Or.inl ⟨r, _, rfl, y, rfl, hres, hg, q'', taBstr_on hb3 (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    taFits_on hf3 (fun _ _ _ => rfl), hfr3⟩


/-! ## The theorems as the generator states them

A generated theorem names the emitted C function and the port's
function; after the contract, which fixes `vsnprintf` on both sides,
`hc` says the first is the template's C body at every fuel (`rfl`), and
`hp` that the second is its Rust body (a case split of the port's `?`). The relation lists the frame first, as the generator writes
it (`src/equiv/sides/printf.rs`). -/

/-- `vasprintf_template` as a generated theorem states it. -/
theorem vasprintf_equal {A E : Type} (k : Contract.ArgCtors A) (failed : Aeneas.Std.I32 → E)
    {a1 a2 a3 a4 : Ptr} {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    {rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit}
    {c : Nat → Ptr → Ptr → Ptr → Ptr → M I32}
    {p : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice A → Aeneas.Std.Result (Aeneas.Std.core.result.Result Aeneas.Std.I32 E ×
        Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (contract : Contract.vsnprintf k failed vsn g) (contract_va : Contract.vaKept vsn)
    (hc : ∀ fuel, c fuel = vasprintfC (resizeC a1 a2 a3 a4) vsn)
    (hp : ∀ v sf cs, p v sf cs = vasprintfR g rr v sf cs)
    {m : Mem} {ctx s q fmt ap : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fmt : IsCStr m fmt sf)
    (h_ap : Contract.VaHolds m ap args) (h_args : Contract.ArgsAre k m args cs.val)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_ap : TaApartPtr s q ap ∧ ArgsApart s q args)
    (h_fits : TaFits m q v.val.length) (h_short : TaRoom v.val)
    (h_room : ∃ y, p v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Equal (fun r m' y => TaGrown m m' s q ∧ PrintfRes r y.1 ∧
        ∃ q', TaBstr m' s q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q')
      (fun fuel => c fuel ctx s fmt ap) m (p v sf cs) := by
  rw [hp] at h_room ⊢
  refine ⟨0, fun fuel _ => ?_⟩
  dsimp only
  rw [hc fuel]
  exact agree_mono (vasprintf_template (.each k) failed a1 a2 a3 a4 vsn g rr contract contract_va h_ctx h_s
    h_fmt h_ap h_args h_s_fmt h_s_ap.1 (ArgsApart.stay h_s_ap.2) h_fits h_short h_room h_mod)
    fun _ _ _ h => ⟨h.2.1, h.1, h.2.2⟩

/-- `asprintf_template` as a generated theorem states it: `hc` says the
emitted function is the template's body around the emitted
`bstr_xappend_vasprintf`, itself the template's. -/
theorem asprintf_equal {A E : Type} (k : Contract.ArgCtors A) (failed : Aeneas.Std.I32 → E)
    {a1 a2 a3 a4 : Ptr} {vsn : Ptr → U64 → Ptr → Ptr → M I32}
    {g : Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Slice A →
      Aeneas.Std.Result (Aeneas.Std.core.result.Result (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) E)}
    {rr : Aeneas.Std.Usize → Aeneas.Std.Result Unit}
    {c : Nat → Ptr → Ptr → Ptr → List VArg → M I32}
    {p : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8 → Aeneas.Std.Slice Aeneas.Std.U8 →
      Aeneas.Std.Slice A → Aeneas.Std.Result (Aeneas.Std.core.result.Result Aeneas.Std.I32 E ×
        Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)}
    (contract : Contract.vsnprintf k failed vsn g) (contract_va : Contract.vaKept vsn)
    (hc : ∀ fuel, c fuel = asprintfC (vasprintfC (resizeC a1 a2 a3 a4) vsn))
    (hp : ∀ v sf cs, p v sf cs = vasprintfR g rr v sf cs)
    {m : Mem} {ctx s q fmt : Ptr} {v : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8}
    {sf : Aeneas.Std.Slice Aeneas.Std.U8} {args : List VArg} {cs : Aeneas.Std.Slice A}
    (h_ctx : TallocParent m ctx) (h_s : TaBstr m s q v.val) (h_fmt : IsCStr m fmt sf)
    (h_args : Contract.ArgsAre k m args cs.val)
    (h_s_fmt : TaApartPtr s q fmt) (h_s_args : ArgsApart s q args)
    (h_fits : TaFits m q v.val.length) (h_short : TaRoom v.val)
    (h_room : ∃ y, p v sf cs = .ok y ∧ TaRoom y.2.val)
    (h_mod : ∀ e, g sf cs = .ok (.Err e) → ∃ c, e = failed c) :
    Equal (fun r m' y => TaGrown m m' s q ∧ PrintfRes r y.1 ∧
        ∃ q', TaBstr m' s q' y.2.val ∧ TaFits m' q' y.2.val.length ∧ TaFresh m q q')
      (fun fuel => c fuel ctx s fmt args) m (p v sf cs) := by
  rw [hp] at h_room ⊢
  refine ⟨0, fun fuel _ => ?_⟩
  dsimp only
  rw [hc fuel]
  exact agree_mono (asprintf_template (.each k) failed a1 a2 a3 a4 vsn g rr contract contract_va h_ctx h_s
    h_fmt h_args h_s_fmt (ArgsApart.stay h_s_args) h_fits h_short h_room h_mod)
    fun _ _ _ h => ⟨h.2.1, h.1, h.2.2⟩

end Equiv.Printf
