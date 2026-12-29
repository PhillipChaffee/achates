import Equiv.EscapePort
import Equiv.Outs
import Equiv.SimEnds
import Equiv.SimCallIn
import Equiv.SimRegrow
import Equiv.SplitPort

/-!
# A string appended to no buffer, as a view

`mp_append_escaped_string(ctx, &dst, &src)` (`common/common.c`) appends the
string at `src` up to its closing quote to the talloc buffer of `dst`. Its
comment promises a copy. But where `dst` holds no allocation, and no escape
comes before the quote, it stores in `dst` a view of the string itself, and
copies it only where `dst->start == src->start`: `src` has moved past the
string by then, so that is a string of no byte.

`FirstView` is what `dst` is then. `Equal.by_copied` tells the two cases
apart in the proof of the function that does the work, and
`Equal.copied_or` in the proof of the one around it, whose caller may know
that its call is of the first kind (`Equal.of_copied`). The case of a buffer
the C side copies to is in `Equiv/SimUnescape.lean`; here is the other. The
function writes the two `struct bstr`s and nothing else of its caller's, so
the state is that of `Equiv/SimOuts.lean` (`Wrote`). `St.regrow_wrote` goes
on from it to the buffer's (`Regrow`), for the copy of no byte.
-/

namespace Equiv
open Achates

/-- The string `t` has an escape (a backslash) before its first quote. -/
def EscapeFirst (t : List Aeneas.Std.U8) : Prop :=
  ∃ k, ∃ h : k < t.length, t[k] = 92#u8 ∧ ∀ j (hj : j < k), t[j] ≠ 34#u8

/-- After the call the `struct bstr` at `p` is a view of the bytes `v`,
which lie in the block that the `struct bstr` at `r` pointed into before
the call: no copy of them. -/
def FirstView (m m' : Mem) (p r : Ptr) (v : Aeneas.Std.Slice Aeneas.Std.U8) : Prop :=
  BstrIn m' p v ∧ ∀ b o b' o', p = .obj b o → r = .obj b' o' →
    SameBlock [⟨bytesAt m b' o' 16⟩] ⟨bytesAt m' b o 16⟩

/-! ## The two cases -/

section
variable {α γ : Type} {A B C H V : α → Mem → γ → Prop} {c : Nat → M α} {m : Mem}
  {r : Aeneas.Std.Result γ}

theorem Equal.weaken {R R' : α → Mem → γ → Prop} (h : Equal R c m r)
    (hR : ∀ a m' y, R a m' y → R' a m' y) : Equal R' c m r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun f hf => ?_⟩
  rcases hn f hf with ⟨a, m', h1, y, h2, h3⟩ | h | h
  · exact .inl ⟨a, m', h1, y, h2, hR _ _ _ h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- What holds in each of two cases, of a call that is of one of them. -/
theorem Equal.by_copied {e : Prop}
    (h1 : e → Equal (fun a m' y => A a m' y ∧ B a m' y ∧ C a m' y ∧ H a m' y) c m r)
    (h2 : ¬ e → Equal (fun a m' y => A a m' y ∧ B a m' y ∧ C a m' y ∧ V a m' y) c m r) :
    Equal (fun a m' y => A a m' y ∧ B a m' y ∧ C a m' y ∧ (e → H a m' y) ∧ (¬ e → V a m' y))
      c m r := by
  by_cases he : e
  · exact (h1 he).weaken fun _ _ _ ⟨a, b, c, h⟩ => ⟨a, b, c, fun _ => h, fun h => absurd he h⟩
  · exact (h2 he).weaken fun _ _ _ ⟨a, b, c, h⟩ => ⟨a, b, c, fun h => absurd h he, fun _ => h⟩

/-- A call whose buffer the C side copies to, or that may leave a view. -/
theorem Equal.copied_or {q : Ptr} {e : Prop}
    (h1 : q ≠ .null ∨ e → Equal (fun a m' y => A a m' y ∧ B a m' y ∧ H a m' y) c m r)
    (h2 : ¬ (q ≠ .null ∨ e) →
      Equal (fun a m' y => A a m' y ∧ B a m' y ∧ (H a m' y ∨ V a m' y)) c m r) :
    Equal (fun a m' y => A a m' y ∧ B a m' y ∧ (H a m' y ∨ q = .null ∧ ¬ e ∧ V a m' y)) c m r := by
  by_cases he : q ≠ .null ∨ e
  · exact (h1 he).weaken fun _ _ _ ⟨a, b, h⟩ => ⟨a, b, .inl h⟩
  · have hq : q = .null := Classical.not_not.mp fun h => he (.inl h)
    exact (h2 he).weaken fun _ _ _ ⟨a, b, h⟩ =>
      ⟨a, b, h.imp_right fun h => ⟨hq, fun h => he (.inr h), h⟩⟩

/-- The first of the two, for a caller that knows it is that one. -/
theorem Equal.of_copied {q : Ptr} {e : Prop} (hq : q ≠ .null ∨ e)
    (h : Equal (fun a m' y => A a m' y ∧ B a m' y ∧ (H a m' y ∨ q = .null ∧ ¬ e ∧ V a m' y))
      c m r) :
    Equal (fun a m' y => A a m' y ∧ B a m' y ∧ H a m' y) c m r :=
  h.weaken fun _ _ _ ⟨a, b, h⟩ => ⟨a, b, h.resolve_right fun h => hq.elim (· h.1) h.2.1⟩

end

/-! ## The strings -/

theorem taBuf_null {m : Mem} {v : List Aeneas.Std.U8} (h : TaBuf m .null v) : v = [] := by
  rcases h with ⟨-, h⟩ | ⟨⟨_, _, h, -⟩, -⟩
  · exact h
  · cases h

/-- No backslash at the cursor, where there was no quote before it. -/
theorem EscapeFirst.none_at {t : List Aeneas.Std.U8} (h : ¬ EscapeFirst t) {n : Nat}
    (hn : n < t.length) (hq : ∀ j (hj : j < t.length), j < n → t[j] ≠ 34#u8) : t[n] ≠ 92#u8 :=
  fun hb => h ⟨n, hn, hb, fun j hj => hq j (by omega) hj⟩

/-- The cursor moves past a byte that is no quote. -/
theorem no_quote_next {t : List Aeneas.Std.U8} {n n' : Nat} (hn : n < t.length)
    (hq : ∀ j (hj : j < t.length), j < n → t[j] ≠ 34#u8) (hb : t[n] ≠ 34#u8) (hn' : n' = n + 1) :
    ∀ j (hj : j < t.length), j < n' → t[j] ≠ 34#u8 := by
  intro j hj hlt
  by_cases he : j = n
  · subst he
    exact hb
  · exact hq j hj (by omega)

/-! ## The two `struct bstr`s -/

section
variable {m mb M M' : Mem} {n k0 : Nat} {fr : List Slot} {pb rb : Nat} {po ro : Int} {a : Agg}
  {rs : List (Ptr × Nat)} {s y : Aeneas.Std.Slice Aeneas.Std.U8}

theorem sameBlock_view {m1 : Mem} {w : Agg} {t : Aeneas.Std.Slice Aeneas.Std.U8}
    (hs : SameBlock [a] w) (hv : IsBstr m1 w y) (ha : IsBstr m a t) :
    ∃ vb vo, Agg.get Ptr w 0 = .ok (.obj vb vo) ∧ Region m1 (.obj vb vo) y.val ∧
      vb < m.blocks.size := by
  obtain ⟨x, hx, b, o, o', h1, h2⟩ := hs
  obtain rfl := List.mem_singleton.mp hx
  obtain ⟨-, p, hp, -, hr⟩ := hv
  obtain ⟨-, p', hp', -, hr'⟩ := ha
  rw [h2] at hp
  rw [h1] at hp'
  cases hp
  cases hp'
  exact ⟨b, o', h2, hr, region_lt hr'⟩

/-- A `struct bstr` of the function's caller that a callee left a view into
the block of `a`, in the caller's memory. -/
theorem BstrIn.back {p : Ptr} (h : BstrIn M p y)
    (hs : ∀ b o, p = .obj b o → b < m.blocks.size ∧ SameBlock [a] ⟨bytesAt M b o 16⟩)
    (ha : IsBstr m a s) (hold : ∀ i, i < m.blocks.size → M.blocks[i]? = mb.blocks[i]?) :
    BstrIn mb p y := by
  obtain ⟨b, o, w, rfl, hacc, hby, hv, ho⟩ := h
  obtain ⟨hb, hs⟩ := hs b o rfl
  rw [hby] at hs
  obtain ⟨vb, vo, hp, hr, hlt⟩ := sameBlock_view (m1 := M) (w := w) hs hv ha
  refine ⟨b, o, w, rfl, ?_, ?_, ⟨hv.1, _, hp, ?_, region_frame_at hr fun _ => (hold vb hlt).symm⟩,
    ho⟩
  · unfold AccessOk at hacc ⊢
    rw [← hold b hb]
    exact hacc
  · rw [← hby]
    simp only [bytesAt, blockOf, hold b hb]
  · obtain ⟨-, _, -, h, -⟩ := hv
    exact h

/-- What such a function did to its caller's memory, as a growth of a buffer
that was none. -/
theorem taGrownIn_of_unchangedIn {p r : Ptr} (h : UnchangedIn m M' [(p, 16), (r, 16)]) :
    TaGrownIn m M' p .null [(r, 16)] := by
  refine ⟨h.1, fun i hi _ => ?_, fun i hi hk hl => ?_⟩
  · obtain ⟨blk, hb, he, hd, hj⟩ := h.2.1 i hi
    have e : ∀ {β : Type} (f : Block → β), (∀ (x : Block) d, f { x with data := d } = f x) →
        f blk = f m.blocks[i] := fun f hf => by rw [← hf blk m.blocks[i].data, he]
    refine ⟨blk, hb, e _ fun _ _ => rfl, e _ fun _ _ => rfl, e _ fun _ _ => rfl,
      e _ fun _ _ => rfl, e _ fun _ _ => rfl, hd, fun j h1 h2 => hj j fun r hr => ?_,
      .inl (e _ fun _ _ => rfl)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · exact h2 r hr
  · rcases hk with hk | hk
    · rw [h.2.2 i hi hk] at hl
      cases hl
    · cases hk

/-- The state of the function around the work, once it has stored
`(bstr){0}` at `p`: that of a function that grows a buffer, which is none
yet. -/
theorem St.regrow_wrote {p : Ptr} {z : Agg}
    (hS : St (Wrote m n [(p, 16), (.obj rb ro, 16)] mb) m.blocks.size fr M)
    (hn : fr.length = n) (hp : p = .obj pb po) (hacc : AccessOk mb pb po 16 8 true)
    (hby : bytesAt mb pb po 16 = z.bytes) (hz0 : Agg.get Ptr z 0 = .ok .null)
    (hz8 : Agg.get U64 z 8 = .ok 0) (hap : ApartAt p 16 (.obj rb ro) 16)
    (hra : AccessOk mb rb ro 16 8 true) (hrb : bytesAt mb rb ro 16 = a.bytes)
    (hv : IsBstr mb a s) (hc : Clear m p .null rb ro a) :
    St (Regrow m k0 n p .null rb ro mb .null [] s) m.blocks.size fr M := by
  subst hp
  have hW := hS.world
  have hG := taGrownIn_of_unchangedIn hW.frame
  have hbs := hW.bsize
  refine ⟨⟨hbs, hW.old, ⟨hW.size, (fun _ h => nomatch h), fun i hi hq => ?_, fun i hi hk hl => ?_⟩,
    ?_, .inl ⟨rfl, rfl⟩, (fun _ _ _ _ _ h => nomatch h), (fun _ _ h => nomatch h), .inl rfl,
    (fun _ => taEnd_null _ _), (fun _ h => nomatch h), ⟨hap, fun _ _ _ _ h => nomatch h⟩,
    a, hra, hrb, hv, hc⟩, hS.slots, fun M1 i f hi _ hW1 => hW1.modify (by omega) f⟩
  · obtain ⟨blk', h1, h2⟩ := hG.2.1 i hi hq
    exact ⟨blk', (hW.old i hi).trans h1, h2⟩
  · rcases hk with hk | hk
    · rw [hW.past i _ hk (Array.getElem?_eq_getElem hi)] at hl
      cases hl
    · cases hk
  · have hlt := accessOk_lt hacc
    have hg : mb.blocks[pb]? = some mb.blocks[pb] := Array.getElem?_eq_getElem hlt
    unfold AccessOk at hacc
    rw [hg] at hacc
    obtain ⟨hl, h0, hsz, hro, hal⟩ := hacc
    simp only [bytesAt, blockOf_eq hg] at hby
    replace hal := hal.resolve_left (by decide)
    refine ⟨pb, po, _, rfl, hg, hl, h0, hsz, hro rfl, hal.1, hal.2, ?_, ?_⟩
    · have e : mb.blocks[pb].data.extract po.toNat (po.toNat + 8) = z.bytes.extract 0 8 := by
        rw [← hby, Array.extract_extract]
        congr 1; omega
      exact (congrArg (CVal.decode (α := Ptr)) e).trans hz0
    · have e : mb.blocks[pb].data.extract (po + 8).toNat ((po + 8).toNat + 8) =
          z.bytes.extract 8 16 := by
        rw [← hby, Array.extract_extract]
        congr 1 <;> omega
      exact (congrArg (CVal.decode (α := U64)) e).trans hz8

/-- What a function that wrote regions of its caller's that are no static
objects leaves of these. -/
theorem staticsReady_in {init : Achates.M Unit} (hU : UnchangedIn m mb rs)
    (hr : ∀ r ∈ rs, NotStatic init r.1 ∧ ∃ b o, r.1 = .obj b o) (h : StaticsReady init m) :
    StaticsReady init mb := by
  obtain ⟨m0, h0, hx⟩ := h
  refine ⟨m0, h0, Nat.le_trans hx.1 hU.1, fun i hi => ?_⟩
  rw [unchangedIn_other hU (Nat.lt_of_lt_of_le hi hx.1) fun r hrs => ?_]
  · exact hx.2 i hi
  · obtain ⟨hn, b, o, e⟩ := hr r hrs
    have := hn m0 h0 b o e
    exact ⟨b, o, e, by omega⟩

/-- And of a talloc parent. -/
theorem tallocParent_in {ctx : Ptr} (hU : UnchangedIn m mb rs) (h : TallocParent m ctx) :
    TallocParent mb ctx := by
  rcases h with h | ⟨b, blk, rfl, hb, hl, hk⟩
  · exact .inl h
  · obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    obtain ⟨blk', hb', he, -⟩ := hU.2.1 b hlt
    exact .inr ⟨b, blk', rfl, hb', (congrArg Block.live he).trans hl,
      (congrArg Block.kind he).trans hk⟩

/-- `p->start`, of a `struct bstr` of the caller's. -/
theorem St.load_start_at {W : Mem → Prop} {k b : Nat} {o : Int} {w : Agg} {x : Ptr} [Quiet W mb]
    (hS : St W k fr M) (ha : AccessOk mb b o 16 8 true) (hby : bytesAt mb b o 16 = w.bytes)
    (hx : Agg.get Ptr w 0 = .ok x) : (Mem.load Ptr (.obj b o)).run M = .ok (x, M) := by
  have hlt : b < mb.blocks.size := accessOk_lt ha
  have hg : mb.blocks[b]? = some mb.blocks[b] := Array.getElem?_eq_getElem hlt
  unfold AccessOk at ha
  rw [hg] at ha
  obtain ⟨hl, h0, hsz, -, hal⟩ := ha
  refine run_load ((hS.old b hlt).trans hg) hl h0 (by change o + (8 : Nat) ≤ _; omega) hal ?_
  simp only [bytesAt, blockOf_eq hg] at hby
  have e : mb.blocks[b].data.extract o.toNat (o.toNat + 8) = w.bytes.extract 0 8 := by
    rw [← hby, Array.extract_extract]
    congr 1; omega
  exact (congrArg (CVal.decode (α := Ptr)) e).trans hx

/-- The `start` of a talloc buffer's `struct bstr`. -/
theorem TaBstr.start {b : Nat} {o : Int} {q : Ptr} {v : List Aeneas.Std.U8}
    (h : TaBstr m (.obj b o) q v) : Agg.get Ptr ⟨bytesAt m b o 16⟩ 0 = .ok q := by
  obtain ⟨_, _, blk, he, hb, -, h0, hn, -, -, -, hd0, -⟩ := h.head
  cases he
  have e : (bytesAt m b o 16).extract 0 8 = blk.data.extract o.toNat (o.toNat + 8) := by
    simp only [bytesAt, blockOf_eq hb, Array.extract_extract]
    congr 1; omega
  exact (congrArg (CVal.decode (α := Ptr)) e).trans hd0

/-- The caller's bytes, in the function's memory. -/
theorem St.bytes_old {W : Mem → Prop} {k b l : Nat} {o : Int} [Quiet W mb] (hS : St W k fr M)
    (hb : b < mb.blocks.size) : bytesAt M b o l = bytesAt mb b o l := by
  simp only [bytesAt, blockOf, hS.old b hb]

/-- Where a `struct bstr` of the caller's points is where it points once the
function's locals have ended. -/
theorem BstrIn.same_frame {p : Ptr} {l : List Agg} (h : BstrIn mb p y) (hU : Unchanged mb M')
    (hs : ∀ b o, p = .obj b o → SameBlock l ⟨bytesAt mb b o 16⟩) :
    ∀ b o, p = .obj b o → SameBlock l ⟨bytesAt M' b o 16⟩ := by
  rintro b o rfl
  obtain ⟨_, _, _, he, hacc, -⟩ := h
  cases he
  have e : bytesAt M' b o 16 = bytesAt mb b o 16 := by
    simp only [bytesAt, blockOf, unchanged_frame hU b (accessOk_lt hacc)]
  rw [e]
  exact hs b o rfl

/-- The comparison of two pointers to bytes. -/
theorem run_eq_regions [Adjacency] {x x' : Ptr} {v v' : List Aeneas.Std.U8} (h : Region M x v)
    (h' : Region M x' v') : ∃ b, (Ptr.eq x x').run M = .ok (b, M) := by
  obtain ⟨_, _, _, rfl, hb, hl, -⟩ := h
  obtain ⟨_, _, _, rfl, hb', hl', -⟩ := h'
  exact ⟨_, run_eq hb hl hb' hl'⟩

end

/-! ## The scripts -/

/-- `h`, a callee's theorem applied to all but the contracts of the
functions of libc it reaches, applied to the caller's. -/
macro "sim_contracts " h:ident : tactic => `(tactic|
  repeat replace $h := $h (by first | infer_instance | assumption))

set_option hygiene false in
/-- The end of the string, from the state `hS` at the C side's test: the C
side moves the caller's `struct bstr` to it, and stores a view of the bytes
before it in the buffer's, whose `start` was NULL. -/
macro "sim_view_stop" : tactic => `(tactic| (
  have hci := Equiv.cursor_i32 h0 hcv
  sim_port_at hy0 [if_true, hci]
  obtain ⟨rest, hrest, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨u, hu, hy0⟩ := Equiv.r_bind_ok hy0
  obtain ⟨w, hw, hy0⟩ := Equiv.r_bind_ok hy0
  cases Equiv.ok_inj hy0
  have hwu : w.slice = u := Aeneas.Std.Slice.ext _ _ (by
    show w.val = u.val
    rw [Equiv.append_val hw, hv0, List.nil_append])
  sim_line
  sim_line
  refine Equiv.Sim.call_ok (hcut _ a _ (hS.bstr hview) c) (by sim_fuel_mono) hrest ?_
  rintro r1 M1 ⟨hU, hvw, hsb⟩
  replace hS := Equiv.St.call hS hU
  have hv1 := hS.view hvw hsb hview
  have hov1 := hov.same_one hsb
  have hop1 := hop.same_one hsb
  clear hU
  obtain ⟨M2, m1, hst, hS, hacc1, hby1, hP1⟩ := hS.wrote_again rfl rfl hacc hvw.1
    (.tail _ (.head _))
  refine Equiv.Sim.step hst ?_
  replace hview := hview.past_store hP1 hov ⟨_, _, rfl⟩
  replace hv1 := hv1.past_store hP1 hov1 ⟨_, _, rfl⟩
  have hpacc1 := hP1.access hpacc
  clear hst
  sim_line
  sim_line
  refine Equiv.Sim.call_ok (hspl _ a _ (hS.bstr hview) _ _) (by sim_fuel_mono) hu ?_
  rintro r2 M3 ⟨hU, hvw2, hsb2⟩
  replace hS := Equiv.St.call hS hU
  have hv2 := hS.view hvw2 hsb2 hview
  have hop2 := hop.same_one hsb2
  have hsz2 := hvw2.1
  clear hU hvw2
  sim_line
  refine Equiv.Sim.step (hS.load_start_at hpacc1 (w := ⟨_⟩) (hP1.bytes hpacc hap) hstart) ?_
  refine Equiv.Sim.step (show (Achates.Ptr.isNull .null).run _ = .ok (true, _) from rfl) ?_
  sim_norm
  sim_line
  obtain ⟨M4, m2, hst, hS, hacc2, hby2, hP2⟩ := hS.wrote_again rfl rfl hpacc1 hsz2 (.head _)
  refine Equiv.Sim.step hst ?_
  sim_lines
  refine Equiv.Round.done ⟨rfl, m2, rest, _, hS, rfl, ⟨rb, ro, r1, rfl, hP2.access hacc1,
    (hP2.bytes hacc1 hap').trans hby1, hv1.past_store hP2 hop1 ⟨_, _, rfl⟩, hov1⟩,
    ⟨pb, po, r2, rfl, hacc2, hby2, ?_, hop2⟩, fun b o he => ?_, fun b o he => ?_⟩
  · dsimp only
    rw [hwu]
    exact hv2.past_store hP2 hop2 ⟨_, _, rfl⟩
  · cases he
    rw [hby, (hP2.bytes hacc1 hap').trans hby1]
    exact hsb
  · cases he
    rw [hby, hby2]
    exact hsb2))

set_option hygiene false in
/-- The work, for a buffer that is NULL and a string with no escape before
its quote. `hd` says that `p` is the `struct bstr` of the buffer `q` of the
bytes of `v`, `hr` that the port returns few bytes, and `hn` that the case
is this one. `hc` says that the other `struct bstr`, at `r`, is a view of
`s`, and `ha` that the two are apart. The callees are the cut and the
splice; `rf` is the port's function and `rl` its loop. -/
macro "sim_unescape_view " hd:ident &" buffer " p:ident q:ident v:ident &" room " hr:ident
    &" copied " hn:ident &" code " hc:ident r:ident s:ident &" apart " ha:ident &" mem " m:ident
    &" cut " h1:ident &" splice " h2:ident &" port " rf:ident &" loop " rl:ident : tactic =>
  `(tactic| (
  obtain ⟨rb, ro, a, rfl, hacc, hby, hview, hov⟩ := id $hc
  obtain ⟨pb, po, rfl, hpacc⟩ := ($hd).1
  obtain ⟨y0, hy0, hroom⟩ := $hr
  have hq0 : $q = .null := Classical.not_not.mp fun h => $hn (.inl h)
  subst hq0
  have hne : ¬ Equiv.EscapeFirst ($s).val := fun h => $hn (.inr h)
  have hv0 : ($v).val = [] := Equiv.taBuf_null ($hd).2.2.2.1
  have hop : Equiv.OtherView (.obj pb po) a := by
    have h := (($ha).2.2 rb ro rfl).1
    rwa [hby] at h
  have hvsz := hview.1
  have hap := ($ha).1
  have hap' : Equiv.ApartAt (.obj rb ro) 16 (.obj pb po) 16 := by
    simp only [Equiv.ApartAt] at hap ⊢
    omega
  have hstart := ($hd).start
  refine Equiv.Sim.equal ?_
  rw [hy0]
  unfold $rf at hy0
  obtain ⟨⟨v1, t1, cur1, ok1⟩, hl0, hy0⟩ := Equiv.bind_eq_ok hy0
  have hcut := $h1
  have hspl := $h2
  sim_unfold
  sim_begin
  replace hS := hS.may_write rfl rfl [(.obj pb po, 16), (.obj rb ro, 16)]
  sim_lines
  refine Equiv.Sim.step (hS.load_at hacc hby) ?_
  sim_lines
  refine Equiv.Sim.loop_alone
    (σ := Aeneas.Std.Usize)
    (fun b M x => b = (none, false) ∧ ∃ c,
      Equiv.St (Equiv.Wrote $m 2 [(.obj pb po, 16), (.obj rb ro, 16)] $m) ($m).blocks.size
        [Equiv.aggS a, Equiv.valS Achates.I32 (some c)] M ∧
      0 ≤ Achates.SInt.toInt c ∧ x.val = (Achates.SInt.toInt c).toNat ∧
      $rl $v $s x true false = .ok (v1, t1, cur1, ok1) ∧
      ∀ j (hj : j < ($s).val.length), j < x.val → ($s).val[j] ≠ 34#u8)
    (fun x => ($s).val.length - x.val)
    (fun b M _ => b = (some true, false) ∧ ∃ mb rest fr,
      Equiv.St (Equiv.Wrote $m 2 [(.obj pb po, 16), (.obj rb ro, 16)] mb) ($m).blocks.size fr M ∧
      y0.1 = some rest ∧ Equiv.BstrIn mb (.obj rb ro) rest ∧
      Equiv.BstrIn mb (.obj pb po) y0.2.slice ∧
      (∀ b o, Achates.Ptr.obj rb ro = .obj b o →
        Equiv.SameBlock [⟨Equiv.bytesAt $m rb ro 16⟩] ⟨Equiv.bytesAt mb b o 16⟩) ∧
      ∀ b o, Achates.Ptr.obj pb po = .obj b o →
        Equiv.SameBlock [⟨Equiv.bytesAt $m rb ro 16⟩] ⟨Equiv.bytesAt mb b o 16⟩)
    (s := 0#usize)
    ⟨rfl, 0, hS, by decide, rfl, hl0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · clear hS
    rintro _ M cur ⟨rfl, c, hS, h0, hcv, hl, hnq⟩
    obtain ⟨-, pv, hvp, hvl, hvr⟩ := id hview
    obtain ⟨vb, vo, rfl⟩ := Equiv.region_obj hvr
    clear hl0
    sim_line
    sim_line
    sim_line
    sim_norm
    refine Equiv.Sim.ite (fun hq => ?_) (fun hq => ?_)
    on_goal 2 =>
      have hstop : ($s).val.length ≤ cur.val := by
        rw [hcv]
        exact (Equiv.cursor_ge h0 $s).mp (by simpa using hq)
      cases Equiv.escapes_stop hl (.inl hstop)
      sim_view_stop
    have hlt : (Achates.SInt.toInt c).toNat < ($s).val.length := by
      refine Nat.lt_of_not_le fun h => ?_
      rw [(Equiv.cursor_ge h0 $s).mpr h] at hq
      exact absurd hq (by decide)
    have hlt' : cur.val < ($s).val.length := by omega
    have hbyte : ($s).val[(Achates.SInt.toInt c).toNat] = ($s).val[cur.val] := by simp only [hcv]
    sim_line
    sim_line
    sim_line
    sim_line
    rw [hbyte]
    sim_norm
    rw [Equiv.byte_test _ 34#u8 34 (by decide)]
    refine Equiv.Sim.ite (fun hq34 => ?_) (fun hq34 => ?_)
    · replace hq34 := of_decide_eq_true hq34
      cases Equiv.escapes_stop hl (.inr ⟨hlt', hq34⟩)
      sim_view_stop
    replace hq34 : ¬ ($s).val[cur.val] = 34#u8 := fun h => hq34 (decide_eq_true h)
    sim_line
    sim_line
    sim_line
    sim_line
    rw [hbyte]
    sim_norm
    rw [Equiv.byte_test _ 92#u8 92 (by decide)]
    have hq92 := Equiv.EscapeFirst.none_at hne hlt' hnq
    refine Equiv.Sim.ite (fun h => absurd (of_decide_eq_true h) hq92) (fun _ => ?_)
    obtain ⟨cur', hcur, hl'⟩ := Equiv.escapes_next hl hlt' hq34 hq92
    sim_lines
    have hval : Achates.SInt.toInt x = Achates.SInt.toInt c + 1 := (Equiv.sadd_int hx).1
    exact Equiv.Round.yield cur' rfl ⟨rfl, x, hS, by omega, by omega, hl',
      Equiv.no_quote_next hlt' hnq hq34 hcur⟩ (by omega)
  · clear hS
    rintro _ M ⟨rfl, mb, rest, fr, hS, hrest, hcode, hbuf, hs1, hs2⟩
    sim_lines
    refine hS.left_wrote rfl rfl fun M' hF hU => ?_
    have hF' := Equiv.unchangedIn_unchanged hF hU
    refine ⟨Equiv.taGrownIn_of_unchangedIn hF', fun b o he => ?_, ?_, rfl, hF',
      hbuf.frame (Equiv.unchanged_frame hU), fun b o b' o' h1 h2 => ?_⟩
    · cases he
      exact hcode.same_frame hU hs1 _ _ rfl
    · rw [hrest]
      exact ⟨rfl, hcode.frame (Equiv.unchanged_frame hU)⟩
    · cases h2
      exact hbuf.same_frame hU hs2 _ _ h1))


set_option hygiene false in
/-- The function around the work, in the same case: it compares the two
`struct bstr`s' `start`s, and where they are the same, stores `(bstr){0}` in
the buffer's and appends the view's bytes to that. The names are
`sim_unescaped`'s (`Equiv/SimUnescape.lean`). -/
macro "sim_unescaped_view " hd:ident &" buffer " p:ident q:ident v:ident &" fits " hf:ident
    &" short " hsh:ident &" room " hr:ident &" heap " hh:ident &" beside " ho:ident
    &" copied " hn:ident &" code " hc:ident r:ident s:ident &" apart " ha:ident &" moved " hch:ident
    &" parent " hpar:ident &" statics " hst:ident init:ident &" mem " m:ident &" work " h1:ident
    &" xappend " h2:ident : tactic =>
  `(tactic| (
  obtain ⟨rb, ro, a, rfl, hacc, hby, hview, hov⟩ := id $hc
  obtain ⟨pb, po, rfl, hpacc⟩ := ($hd).1
  obtain ⟨y0, hy0, hroom⟩ := id $hr
  have hq0 : $q = .null := Classical.not_not.mp fun h => $hn (.inl h)
  subst hq0
  have hop : Equiv.OtherView (.obj pb po) a := by
    have h := (($ha).2.2 rb ro rfl).1
    rwa [hby] at h
  refine Equiv.Sim.equal ?_
  rw [hy0]
  have hxa := $h2
  have hna := $h1
  sim_unfold
  sim_begin
  have hR := Equiv.St.regrow hS rfl $hd $hf $hc $ha
  replace hna := hna _ (hR.statics $hst) _ (hR.tallocParent $hpar) _ _ _
    hR.world.taBstr _ _ hR.world.code_in.1 hR.world.code_in.2 hR.world.fits $hsh $hr $hh $hch $ho
  clear hR
  sim_contracts hna
  have hbyM := (hS.bytes_old (o := ro) (l := 16) (Equiv.accessOk_lt hacc)).trans hby
  replace hS := hS.may_write rfl rfl [(.obj pb po, 16), (.obj rb ro, 16)]
  sim_norm
  refine Equiv.Sim.call_ok hna (by sim_fuel_mono) hy0 ?_
  rintro r M1 ⟨-, hV, hr, -, hC⟩
  obtain ⟨rfl, hU, hF, hs2⟩ := hC $hn
  replace hs2 := hs2 _ _ _ _ rfl rfl
  have hs1 := hV _ _ rfl
  rw [hbyM] at hs1 hs2
  obtain ⟨mb, hS, -, -⟩ := hS.call_caller rfl rfl hU fun r hr => ⟨hr, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, _, rfl, Equiv.accessOk_lt hpacc⟩
    · exact ⟨_, _, rfl, Equiv.accessOk_lt hacc⟩⟩
  obtain ⟨y1, y2⟩ := y0
  cases y1 with
  | none => exact absurd hr.1 (by decide)
  | some t =>
    obtain ⟨-, hI⟩ := hr
    have hold := hS.world.old
    have hp1 := hF.back (fun b o h => by cases h; exact ⟨Equiv.accessOk_lt hpacc, hs2⟩) hview hold
    have hr1 := hI.back (fun b o h => by cases h; exact ⟨Equiv.accessOk_lt hacc, hs1⟩) hview hold
    obtain ⟨_, _, d, hd0, hdacc, hdby, hdv, hdo⟩ := id hp1
    cases hd0
    obtain ⟨_, _, a1, ha0, hacc1, hby1, hv1, ho1⟩ := id hr1
    cases ha0
    rw [hS.bytes_old (Equiv.accessOk_lt hdacc), hdby] at hs2
    rw [hS.bytes_old (Equiv.accessOk_lt hacc1), hby1] at hs1
    obtain ⟨hdsz, dp, hdp, -, hdr⟩ := id hdv
    obtain ⟨-, ap, hap1, -, har⟩ := id hv1
    obtain ⟨db, dq, rfl⟩ := Equiv.region_obj hdr
    sim_norm
    refine Equiv.Sim.step (hS.load_start_at hdacc hdby hdp) ?_
    sim_norm
    refine Equiv.Sim.step (hS.load_start_at hdacc hdby hdp) ?_
    sim_norm
    refine Equiv.Sim.step (hS.load_start_at hacc1 hby1 hap1) ?_
    sim_norm
    obtain ⟨same, he⟩ := Equiv.run_eq_regions (hS.region hdr) (hS.region har)
    refine Equiv.Sim.step he ?_
    sim_norm
    cases same with
    | false =>
      sim_norm
      sim_lines
      refine hS.left_wrote rfl rfl fun M' hF hU => ?_
      refine ⟨Equiv.taGrownIn_of_unchangedIn (Equiv.unchangedIn_unchanged hF hU),
        ⟨rfl, hr1.frame (Equiv.unchanged_frame hU)⟩,
        .inr ⟨hp1.frame (Equiv.unchanged_frame hU), fun b o b' o' h1 h2 => ?_⟩⟩
      cases h2
      refine hp1.same_frame hU (fun b o h => ?_) _ _ h1
      cases h
      rw [hby, hdby]
      exact hs2
    | true =>
      sim_norm
      refine Equiv.Sim.step (hS.load_at hdacc hdby) ?_
      sim_lines
      obtain ⟨M3, mb3, hst, hS, hacc3, hby3, hP3⟩ := hS.wrote_again rfl rfl hdacc hv_size (.head _)
      refine Equiv.Sim.step hst ?_
      have hop1 := hop.same_one hs1
      have hstat := Equiv.staticsReady_in hS.world.frame (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨$hh, _, _, rfl⟩
        · exact ⟨$hch, _, _, rfl⟩) $hst
      have hctx := Equiv.tallocParent_in hS.world.frame $hpar
      have hd3 := hdv.past_store hP3 hdo ⟨_, _, rfl⟩
      replace hS := hS.regrow_wrote (k0 := ($v).val.length) rfl rfl hacc3 hby3 hv_ptr hv_len ($ha).1
        (hP3.access hacc1) ((hP3.bytes hacc1 (by
          have h := ($ha).1
          simp only [Equiv.ApartAt] at h ⊢
          omega)).trans hby1) (hv1.past_store hP3 hop1 ⟨_, _, rfl⟩)
        ⟨hop1, (fun _ _ _ _ h => nomatch h), ho1, by rw [hby]; exact hs1⟩
      sim_line
      have hy := Equiv.xappend_new hroom
      refine Equiv.Sim.call_ok (hxa _ (hS.statics hstat) _ (hS.tallocParent hctx) _ _
        (Aeneas.Std.alloc.vec.Vec.new _) hS.world.taBstr _ _ (hS.bstr hd3)
        ⟨hdo, fun _ _ _ _ h => nomatch h⟩ hS.world.fits
        (show (0 : Nat) < 2 * Equiv.allocBound by decide) hroom ⟨_, hy, hroom⟩ $hh)
        (by sim_fuel_mono) hy ?_
      rintro _ M4 ⟨hG, q1, hB, hF, hQ⟩
      replace hS := Equiv.St.regrow_grow hS rfl (by loose) hG hB hF hQ
      sim_lines
      exact Equiv.St.left_regrow (n := 2) hS rfl rfl fun M' hG hB hV hT hF hQ =>
        ⟨hG, ⟨rfl, hB⟩, .inl ⟨_, hT, hF, by first | exact hQ | exact hQ.1⟩⟩))

end Equiv
