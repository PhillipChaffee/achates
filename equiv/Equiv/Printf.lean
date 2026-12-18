import Equiv.FrameSteps
import Equiv.TaGrow
import Equiv.Contracts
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

* `VaKept`, `Contract.vaKept`: the clause of `vsnprintf`'s contract that
  says it changes no `va_list` but the one it is handed.
* `Contract.Modelled`: the port's `vsnprintf` returns the text, or the
  error glibc returns; not one of its own errors for what it does not
  model.
* `Contract.ArgsApart`: the C strings among the arguments are in other
  blocks than the `struct bstr` and its buffer.
* `PrintfRes`: the C `int` against the port's `Result<i32, PrintfError>`.
* `resizeC_spec`: `resize_append`, run by the allocation tier's steps.
* `vasprintf_template`, `asprintf_template`: the two theorems.

Only the theorems of this template import this module.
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
    rcases par with h | ⟨hs, h⟩ | ⟨i, h, -⟩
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
