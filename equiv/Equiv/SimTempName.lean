import Equiv.Chain
import Equiv.CStrMoved
import Equiv.Errno
import Equiv.FrameSteps
import Equiv.HexName
import Equiv.SimCallIn
import Equiv.SimCStr
import Equiv.SimSeed

/-!
# A file made under a name that is not taken

`sim_mkostemps` is the script for `misc/io_utils.c`'s `mp_mkostemps`: six
characters of the caller's string, printed from a random number, until
`open` makes a file of that name or fails for another reason than that the
name is taken.

* `ReadOnlyAt`: the format string is in a block no store may reach, so it
  is as it was after every write.
* `TempInv`: what is known of the caller's memory before each try.
* `St.put_name`: the six characters copied into the caller's string, or
  undefined behaviour where that may not be written.
* `St.seed_zero`: the state of the generator for the seed 0, from the
  system's random bytes, which may set `errno`.
-/

namespace Equiv
open Achates

/-! ## Bytes no store may reach -/

/-- The bytes `bs` at `p`, in a block that is read-only. -/
def ReadOnlyAt (m : Mem) (p : Ptr) (bs : List Aeneas.Std.U8) : Prop :=
  Region m p bs ∧ ∃ b o blk, p = .obj b o ∧ m.blocks[b]? = some blk ∧ blk.readonly = true

/-- Each region is in a block that may be written. -/
def InWritable (m : Mem) (qs : List (Ptr × Nat)) : Prop :=
  ∀ r ∈ qs, ∃ b o blk, r.1 = .obj b o ∧ m.blocks[b]? = some blk ∧ blk.readonly = false

theorem ReadOnlyAt.past {M M' : Mem} {p : Ptr} {bs : List Aeneas.Std.U8} {qs : List (Ptr × Nat)}
    (h : ReadOnlyAt M p bs) (hU : UnchangedIn M M' qs) (hw : InWritable M qs) :
    ReadOnlyAt M' p bs := by
  obtain ⟨hr, b, o, blk, rfl, hb, hro⟩ := h
  have he : M'.blocks[b]? = M.blocks[b]? :=
    unchangedIn_other hU (Array.getElem?_eq_some_iff.mp hb).1 fun r hr => by
      obtain ⟨b', o', blk', e, hb', hro'⟩ := hw r hr
      refine ⟨b', o', e, fun hh => ?_⟩
      subst hh
      rw [hb] at hb'
      cases hb'
      rw [hro] at hro'
      cases hro'
  exact ⟨region_frame_at hr fun _ => he, b, o, blk, rfl, he.trans hb, hro⟩

theorem ReadOnlyAt.of_block {m0 m : Mem} {b : Nat} {d : Array MByte} {al kd par dt}
    {bs : List Aeneas.Std.U8}
    (hb : m0.blocks[b]? = some ⟨d, al, true, true, kd, par, dt⟩) (hx : Extends m0 m)
    (hd : d.toList.take bs.length = bs.map byte) : ReadOnlyAt m (.obj b 0) bs := by
  have hlt : b < m0.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  exact ⟨Region.of_block hb hx hd, b, 0, ⟨d, al, true, true, kd, par, dt⟩, rfl,
    by rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt], rfl⟩

theorem accessOk_writable {m : Mem} {b : Nat} {o : Int} {n al : Nat}
    (h : AccessOk m b o n al true) :
    ∃ blk, m.blocks[b]? = some blk ∧ blk.readonly = false := by
  unfold AccessOk at h
  split at h
  · rename_i blk hb
    exact ⟨blk, hb, h.2.2.2.1 rfl⟩
  · exact h.elim

/-! ## The caller's memory before each try -/

/-- `errno`'s word at `e` may be written, the caller's string at `t` is the
port's `s`, of `l` bytes, and the format is at `fmt`. -/
structure TempInv (mb : Mem) (e t fmt : Ptr) (l : Nat)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) : Prop where
  err : Host.Writable mb e 4 4
  text : IsCStr mb t s
  len : s.length = l
  fmt : ReadOnlyAt mb fmt (Contract.nameFormat ++ [⟨0⟩])

section
variable {m mb mb' M M' : Mem} {n k : Nat} {rs : List (Ptr × Nat)} {fr : List Slot}
variable {e t fmt : Ptr} {l : Nat} {s : Aeneas.Std.Slice Aeneas.Std.U8}

/-- After a callee that wrote `errno` at most. -/
theorem TempInv.errno (h : TempInv mb e t fmt l s) (hU : UnchangedIn mb mb' [(e, 4)])
    (hA : ApartAt t (l + 1) e 4) : TempInv mb' e t fmt l s := by
  obtain ⟨b, o, rfl, hacc⟩ := h.err
  refine ⟨⟨b, o, rfl, accessOk_in hU hacc⟩, region_past hU ?_ h.text, h.len,
    h.fmt.past hU ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have := h.len
    simpa [this] using hA
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨blk, hb, hro⟩ := accessOk_writable hacc
    exact ⟨b, o, blk, rfl, hb, hro⟩

theorem setSlice_nul {l y : List Aeneas.Std.U8} {z : Aeneas.Std.U8} {i : Nat}
    (h : i + y.length ≤ l.length) : (l ++ [z]).setSlice! i y = l.setSlice! i y ++ [z] := by
  have h1 : min y.length ((l ++ [z]).length - i) = y.length := by simp; omega
  have h2 : min y.length (l.length - i) = y.length := by omega
  simp only [List.setSlice!, h1, h2]
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]

/-- The six characters copied over those of the string from the `i`-th on. -/
theorem St.put_name (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size) (hn : fr.length = n)
    {b : Nat} {o : Int} (h : TempInv mb e (.obj b o) fmt l s) {i : Nat} (hi : i + 6 ≤ l)
    {y : List Aeneas.Std.U8} (hy : y.length = 6) {c : Nat} (hc : k ≤ c)
    (hR : Region M (.obj c 0) (y ++ [⟨0⟩])) (hr : (.obj b o, l + 1) ∈ rs)
    (hA : ApartAt (.obj b o) (l + 1) e 4) :
    (∃ a M', (Libc.memcpy (.obj b (o + i)) (.obj c 0) (SInt.toU 64 (6 : I32))).run M = .ok (a, M') ∧
      ∃ mb', St (Wrote m n rs mb') k fr M' ∧ TempInv mb' e (.obj b o) fmt l (s.setSlice! i y)) ∨
    ∃ err, (Libc.memcpy (.obj b (o + i)) (.obj c 0) (SInt.toU 64 (6 : I32))).run M = .error err ∧
      Undefined err := by
  have h6 : (SInt.toU 64 (6 : I32) : U64).toNat = 6 := by decide
  rw [run_memcpy_if, h6]
  split
  · split
    · split
      · exact Or.inr ⟨_, rfl, trivial⟩
      · split
        · rename_i hacc
          have hW := hS.world
          have hbs : b < k := by
            have h1 := region_lt h.text
            rw [hW.bsize] at h1
            omega
          have hl := h.len
          have hT : Region M (.obj b o) (s.val ++ [⟨0⟩]) :=
            region_frame_at h.text fun hlt => hW.old b (by omega)
          have hsz : (bytesAt M c 0 6).size = 6 := size_bytesAt (by assumption)
          have hU : UnchangedIn M (wr M b (o + i) (bytesAt M c 0 6)) [(.obj b o, l + 1)] :=
            unchangedIn_wr (unchangedIn_refl _ _) (List.mem_singleton_self _) (by omega)
              (by rw [hsz]; push_cast; omega)
          obtain ⟨mb', hS', hU', hsz'⟩ := hS.call_caller hk hn hU fun r hr' => by
            obtain rfl := List.mem_singleton.mp hr'
            exact ⟨hr, b, o, rfl, hbs⟩
          refine Or.inl ⟨_, _, rfl, mb', hS', ?_⟩
          have hW' := hS'.world
          obtain ⟨blk, hblk, hro⟩ := accessOk_writable hacc
          obtain ⟨be, oe, rfl, hae⟩ := h.err
          refine ⟨⟨be, oe, rfl, accessOk_in hU' hae⟩, ?_, ?_, h.fmt.past hU' fun r hr' => ?_⟩
          · have h1 := region_wr_copy (n := 6) (k := i) (i := 0) (j := 6) (os := 0) hT hR rfl rfl
              (by omega) (by simp [hy]) rfl
              (by simp only [List.length_append, List.length_singleton]
                  have : s.val.length = l := hl
                  omega)
            have h2 : (y ++ [(⟨0⟩ : Aeneas.Std.U8)]).slice 0 6 = y := by
              simp [List.slice, ← hy]
            rw [h2, setSlice_nul (by have : s.val.length = l := hl; omega)] at h1
            unfold IsCStr
            rw [Aeneas.Std.Slice.setSlice!_val]
            exact region_frame_at h1 fun _ => (hW'.old b (by omega)).symm
          · rw [Aeneas.Std.Slice.setSlice!_length]
            exact hl
          · obtain rfl := List.mem_singleton.mp hr'
            exact ⟨b, o, blk, rfl, (hW.old b (by omega)).symm.trans hblk, hro⟩
        · exact Or.inr ⟨_, rfl, trivial⟩
    · exact Or.inr ⟨_, rfl, trivial⟩
  · exact Or.inr ⟨_, rfl, trivial⟩

/-- `errno` read in another memory whose block is the same. -/
theorem ErrnoIs.same {H : Type} {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {b : Nat}
    {o : Int} {w : H} (h : Host.ErrnoIs errno (.obj b o) M w) (ha : AccessOk M b o 4 4 true)
    (hb : M'.blocks[b]? = M.blocks[b]?) : Host.ErrnoIs errno (.obj b o) M' w := by
  obtain ⟨v, w', hv, hm⟩ := h
  have h1 : AccessOk M b o (CVal.size I32) (CVal.align I32) false := accessOk_read ha
  have h2 : AccessOk M' b o (CVal.size I32) (CVal.align I32) false := by
    unfold AccessOk at h1 ⊢
    rw [hb]
    exact h1
  refine ⟨v, w', hv, ?_⟩
  rw [s_load h1] at hm
  rw [s_load h2, show blockOf M' b = blockOf M b by simp only [blockOf, hb]]
  split at hm
  · rename_i x hx
    cases hm
    rfl
  · cases hm

/-- What the function's memory says of `errno`'s word is so in the caller's. -/
theorem St.errno_mb {H : Type} {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {w : H}
    (hS : St (Wrote m n rs mb) k fr M) (hw : Host.Writable mb e 4 4)
    (h : Host.ErrnoIs errno e M w) : Host.ErrnoIs errno e mb w := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  have hlt := accessOk_lt hacc
  have hW := hS.world
  have hb := hW.old b (by rw [← hW.bsize]; exact hlt)
  refine ErrnoIs.same h ?_ hb.symm
  unfold AccessOk at hacc ⊢
  rw [hb]
  exact hacc

theorem ErrnoIs.still {H : Type} {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)} {w : H}
    (h : Host.ErrnoIs errno e mb w) (hw : Host.Writable mb e 4 4) (hU : Unchanged mb M') :
    Host.ErrnoIs errno e M' w := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  exact ErrnoIs.same h hacc (sameOld_of_unchanged hU b (accessOk_lt hacc))

/-- C stores a number in `errno`, and the port sets its world's. -/
theorem St.set_errno {α γ H : Type} {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)}
    {set : H → Aeneas.Std.I32 → Aeneas.Std.Result H} {loc : Achates.M Ptr}
    {P : α → Mem → Aeneas.Std.Result γ → Prop} {kc : Nat → Achates.M α} {rk : H → Aeneas.Std.Result γ}
    (hl : Host.errnoSet e errno loc set) (hS : St (Wrote m n rs mb) k fr M) (hk : k = m.blocks.size)
    (hn : fr.length = n) (hw : Host.Writable mb e 4 4) (hr : (e, 4) ∈ rs) (w : H) (x : I32)
    (h : ∀ w' M' mb', St (Wrote m n rs mb') k fr M' → UnchangedIn mb mb' [(e, 4)] →
      Host.ErrnoIs errno e mb' w' → Sim P kc M' (rk w')) :
    Sim P (fun fuel => loc >>= fun p => Mem.store p x >>= fun _ => kc fuel) M
      (Aeneas.Std.bind (set w (i32 x)) rk) := by
  obtain ⟨w', w'', h1, h2⟩ := hl.2 w (i32 x)
  obtain ⟨b, o, rfl, hacc⟩ := hw
  obtain ⟨M', mb', hrun, hS', ⟨b', o', he, hacc', hby⟩, hP⟩ := hS.store_out x hk hn
    (Or.inr ⟨b, o, rfl, hacc⟩) rfl (by simp) rfl (CStr.size_encode_sint x) hr
  cases he
  rw [h1, Aeneas.Std.bind_ok]
  refine Sim.step (hl.1 M) (Sim.step hrun (h w' M' mb' hS' hP.frame ⟨i32 x, w'', h2, ?_⟩))
  have hb := Array.getElem?_eq_getElem (accessOk_lt hacc')
  unfold AccessOk at hacc'
  rw [hb] at hacc'
  obtain ⟨hl', h0, hsz, -, hal⟩ := hacc'
  refine run_load hb hl' h0 hsz hal ?_
  simp only [bytesAt, blockOf_eq hb] at hby
  exact (congrArg CVal.decode hby).trans (decode_encode_i32 x)

/-- The end of the function, by what is known of the caller's memory. -/
theorem TempInv.left {H : Type} {errno : H → Aeneas.Std.Result (Aeneas.Std.I32 × H)}
    {ps : List Ptr} {r : I32} {w : H} (h : TempInv mb e t fmt l s)
    (hS : St (Wrote m n rs mb) m.blocks.size fr M) (hps : ps = localsOf m.blocks.size n)
    (hE : SInt.toInt r < 0 → Host.ErrnoIs errno e mb w) :
    Left ps (fun r M' (y : Aeneas.Std.I32 × H × Aeneas.Std.Slice Aeneas.Std.U8) =>
      UnchangedIn m M' rs ∧ y.1 = i32 r ∧ IsCStr M' t y.2.2 ∧
        (SInt.toInt r < 0 → Host.ErrnoIs errno e M' y.2.1)) r M (.ok (i32 r, w, s)) :=
  hS.left_wrote hps rfl fun M' h1 h2 => ⟨unchangedIn_unchanged h1 h2, rfl,
    region_frame h.text (sameOld_of_unchanged h2), fun hr => ErrnoIs.still (hE hr) h.err h2⟩

/-! ## A struct a local holds -/

/-- A local read whole. -/
theorem St.load_slot {W : Mem → Prop} {j sz : Nat} {Q : Array MByte → Prop} (hS : St W k fr M)
    (hj : fr[j]? = some (slotS sz 8 Q)) :
    ∃ v, (Mem.loadAgg (.obj (k + j) 0) sz 8).run M = .ok (v, M) ∧ v.bytes.size = sz ∧
      Q v.bytes := by
  obtain ⟨blk, hb, -, -, -, hsz, h⟩ := hS.slots _ _ hj
  refine ⟨⟨blk.data⟩, ?_, hsz, h⟩
  rw [s_loadAgg (hS.access hj (le_refl _) (by simp) (Or.inr ⟨rfl, rfl⟩)), blockOf_eq hb]
  rw [Int.toNat_zero, Nat.zero_add, extract_all _ _ hsz]

/-- A local written whole. -/
theorem St.store_slot {W : Mem → Prop} {j sz : Nat} {Q Q' : Array MByte → Prop} {v : Agg}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS sz 8 Q)) (hv : v.bytes.size = sz)
    (hQ : Q' v.bytes) :
    ∃ M', (Mem.storeAgg (.obj (k + j) 0) v 8).run M = .ok ((), M') ∧
      St W k (fr.set j (slotS sz 8 Q')) M' :=
  hS.store hj (le_refl _) (by rw [hv]; simp) (Or.inr ⟨rfl, rfl⟩) fun d hd _ => by
    have h : write d (0 : Int).toNat v.bytes = v.bytes :=
      Loop.write_all d v.bytes (by rw [hv, hd])
    rw [h]
    exact hQ

/-- The bytes of a local may be written, whatever they are aligned to. -/
theorem St.writable_bytes {W : Mem → Prop} {j sz al : Nat} {Q : Array MByte → Prop}
    (hS : St W k fr M) (hj : fr[j]? = some (slotS sz al Q)) :
    Host.Writable M (.obj (k + j) 0) sz 1 :=
  ⟨_, _, rfl, hS.access hj (le_refl _) (by simp) (Or.inl (Nat.le_refl _))⟩

/-- `errno`'s word, inside the function. -/
theorem St.writable_mb (hS : St (Wrote m n rs mb) k fr M) (hw : Host.Writable mb e 4 4) :
    Host.Writable M e 4 4 := by
  obtain ⟨b, o, rfl, hacc⟩ := hw
  have hlt := accessOk_lt hacc
  have hW := hS.world
  refine ⟨b, o, rfl, ?_⟩
  unfold AccessOk at hacc ⊢
  rw [hW.old b (by rw [← hW.bsize]; exact hlt)]
  exact hacc

end

/-! ## The port -/

section
open Aeneas.Std rmpv_misc
open Achates (SInt UInt)
variable {H : Type} {γ : Type}

/-- `s[i..i + 6]` written with the six characters `y`. -/
theorem put_name_port (s : Slice Aeneas.Std.U8) (i : Usize) (y : Array Aeneas.Std.U8 6#usize)
    (h : i.val + 6 ≤ s.length) (k : Slice Aeneas.Std.U8 → Result γ) :
    (Aeneas.Std.bind (i + 6#usize) fun i2 =>
      Aeneas.Std.bind (core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Aeneas.Std.U8) s { start := i, «end» := i2 })
        fun p => Aeneas.Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1
          (Array.to_slice y)) fun s4 => k (p.2 s4)) = k (s.setSlice! i.val y.val) := by
  have hmax := s.property
  have h6 : (6#usize : Usize).val = 6 := rfl
  have hl : s.length = s.val.length := rfl
  obtain ⟨i2, hi2, hv⟩ := spec_exists (Aeneas.Std.UScalar.add_spec (x := i) (y := 6#usize)
    (by rw [h6]; rw [Aeneas.Std.UScalar.max_def]; have h2 : s.val.length < 2 ^ UScalarTy.Usize.numBits := length_lt_usize s; omega))
  have hv' : i2.val = i.val + 6 := hv
  rw [hi2, Aeneas.Std.bind_ok]
  simp only [core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  have hd : (List.slice i.val i2.val s.val).length = 6 := by
    rw [List.slice_length]
    omega
  rw [ite_eq_left ⟨by show i.val ≤ i2.val; omega, by omega⟩, Aeneas.Std.bind_ok,
    core.slice.Slice.copy_from_slice]
  have hy : (Array.to_slice y).val = y.val := Array.val_to_slice y
  have hy6 : (Array.to_slice y).length = 6 := by
    show (Array.to_slice y).val.length = 6
    rw [hy]
    exact y.property
  rw [ite_eq_left (Aeneas.Std.UScalar.eq_of_val_eq (by
    rw [Slice.len_val, Slice.len_val, hy6]
    show (Slice.from _ _).val.length = 6
    rw [Slice.from_val]
    exact hd)), Aeneas.Std.bind_ok]
  congr 1
  simp only [Slice.setSlice!, hy]

theorem u64_succ (a : Aeneas.Std.U64) (h : a.val < 4294967295) :
    ∃ a' : Aeneas.Std.U64, (a + 1#u64 : Result Aeneas.Std.U64) = .ok a' ∧
      a'.val = a.val + 1 :=
  spec_exists (Aeneas.Std.UScalar.add_spec (x := a) (y := 1#u64) (by
    rw [Aeneas.Std.UScalar.max_def]
    have : (1#u64 : Aeneas.Std.U64).val = 1 := rfl
    have : (2 : Nat) ^ Aeneas.Std.UScalarTy.U64.numBits = 18446744073709551616 := rfl
    omega))

/-- One try of the port. -/
theorem temp_round (inst : host.Host H) (h : H) (t : Slice Aeneas.Std.U8) (flags : Aeneas.Std.I32) (i : Usize)
    (s : random.MpRandState) (r : Aeneas.Std.I32) (a : Aeneas.Std.U64) (ha : a.val < 4294967295)
    (hi : i.val + 6 ≤ t.length) :
    ∃ a' : Aeneas.Std.U64, a'.val = a.val + 1 ∧
      io_utils.mp_mkostemps_loop inst h t flags i s r false a =
        Aeneas.Std.bind (random.mp_rand_next s) fun x =>
        Aeneas.Std.bind (io_utils.mkostemps_name x.1) fun y =>
        Aeneas.Std.bind (bstr.bstr0 (t.setSlice! i.val y.val)) fun p =>
        Aeneas.Std.bind (inst.«open» h p (((2#i32 ||| 64#i32) ||| 128#i32) ||| flags) 384#u32)
          fun z =>
        if z.1 ≥ 0#i32 then .ok (z.2, t.setSlice! i.val y.val, z.1, true) else
        Aeneas.Std.bind (inst.errno z.2) fun w =>
        if w.1 ≠ 17#i32 then .ok (w.2, t.setSlice! i.val y.val, z.1, true) else
        io_utils.mp_mkostemps_loop inst w.2 (t.setSlice! i.val y.val) flags i x.2 r false a' := by
  obtain ⟨a', ha', hv⟩ := u64_succ a ha
  refine ⟨a', hv, ?_⟩
  rw [io_utils.mp_mkostemps_loop]
  simp only [Bool.false_eq_true, ite_false, lift, Aeneas.Std.bind_ok, io_utils.O_RDWR,
    io_utils.O_CREAT, io_utils.O_EXCL, io_utils.EEXIST]
  refine (ite_eq_left ha).trans ?_
  congr 1
  funext x
  obtain ⟨i1, s1⟩ := x
  show Aeneas.Std.bind (io_utils.mkostemps_name i1) _ = Aeneas.Std.bind _ _
  congr 1
  funext y
  refine (put_name_port t i y hi fun t' =>
    Aeneas.Std.bind (bstr.bstr0 t') fun p =>
    Aeneas.Std.bind (inst.«open» h p (((2#i32 ||| 64#i32) ||| 128#i32) ||| flags) 384#u32) fun z =>
    Aeneas.Std.bind (if z.1 ≥ 0#i32 then .ok (z.2, s1, z.1, true) else
      Aeneas.Std.bind (inst.errno z.2) fun w =>
        Aeneas.Std.bind (if (w.1 != 17#i32) = true then .ok (z.1, true) else .ok (r, false))
          fun q => .ok (w.2, s1, q.1, q.2)) fun u =>
    Aeneas.Std.bind (a + 1#u64) fun a1 =>
      io_utils.mp_mkostemps_loop inst u.1 t' flags i u.2.1 u.2.2.1 u.2.2.2 a1).trans ?_
  congr 1
  funext p
  congr 1
  funext z
  by_cases hz : z.1 ≥ 0#i32
  · rw [ite_eq_left hz, ite_eq_left hz, Aeneas.Std.bind_ok, ha', Aeneas.Std.bind_ok,
      io_utils.mp_mkostemps_loop]
    rfl
  · rw [ite_eq_right hz, ite_eq_right hz, Aeneas.Std.bind_assoc]
    congr 1
    funext w
    by_cases hw : w.1 = 17#i32
    · rw [ite_eq_right (by simp [hw]), ite_eq_right (by simp [hw]), Aeneas.Std.bind_ok,
        Aeneas.Std.bind_ok, ha', Aeneas.Std.bind_ok]
    · rw [ite_eq_left (by simp [hw]), ite_eq_left hw, Aeneas.Std.bind_ok, Aeneas.Std.bind_ok, ha',
        Aeneas.Std.bind_ok, io_utils.mp_mkostemps_loop]
      rfl

theorem temp_end (inst : host.Host H) (h : H) (t : Slice Aeneas.Std.U8) (flags : Aeneas.Std.I32) (i : Usize)
    (s : random.MpRandState) (r : Aeneas.Std.I32) (a : Aeneas.Std.U64) (ha : ¬ a.val < 4294967295) :
    io_utils.mp_mkostemps_loop inst h t flags i s r false a = .ok (h, t, r, false) := by
  rw [io_utils.mp_mkostemps_loop]
  simp only [Bool.false_eq_true, ite_false, lift, Aeneas.Std.bind_ok]
  exact ite_eq_right ha

/-- `6 + suffixlen` in the port. -/
theorem temp_need {suf t : Achates.I32} (h : SInt.add (6 : Achates.I32) suf = .ok t) :
    core.num.I32.wrapping_add 6#i32 (i32 suf) = i32 t := by
  unfold SInt.add SInt.checked at h
  split at h
  · cases h
    have e : (core.num.I32.wrapping_add 6#i32 (i32 suf)).bv =
        (i32 (SInt.ofInt 32 (SInt.toInt (6 : Achates.I32) + SInt.toInt suf))).bv := by
      show (6#32 : BitVec 32) + suf.bv = BitVec.ofInt 32 (SInt.toInt (6 : Achates.I32) + suf.bv.toInt)
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
      rfl
    exact congrArg Aeneas.Std.IScalar.mk e
  · cases h

theorem temp_need_neg {t : Achates.I32} (h : SInt.toInt t < 0) :
    2 ^ 31 ≤ (IScalar.hcast .Usize (i32 t)).val ∧ 2 ^ 31 ≤ (SInt.toU 64 t).toNat := by
  have h0 : t.bv.toInt < 0 := h
  have hb := usize_bits
  have key : ∀ w, 32 ≤ w → 2 ^ 31 ≤ (t.bv.signExtend w).toNat := fun w hw => by
    have h1 : (t.bv.signExtend w).toInt = t.bv.toInt := BitVec.toInt_signExtend_of_le hw
    have h2 := t.bv.le_toInt
    have h3 := BitVec.toInt_eq_toNat_cond (t.bv.signExtend w)
    have h4 : (2 : Nat) ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    split at h3 <;> omega
  refine ⟨key _ hb, ?_⟩
  have h5 : (SInt.toU 64 t).toNat = (t.bv.signExtend 64).toNat := rfl
  rw [h5]
  exact key 64 (by decide)

theorem temp_need_pos {t : Achates.I32} (h : 0 ≤ SInt.toInt t) :
    (IScalar.hcast .Usize (i32 t)).val = (SInt.toInt t).toNat ∧
      (SInt.toU 64 t).toNat = (SInt.toInt t).toNat := by
  have h1 : (IScalar.hcast .Usize (i32 t)).val = (SInt.toU 64 t).toNat :=
    Moved.hcast_toU64 (i32 t) h
  have h2 : (IScalar.hcast .Usize (i32 t)).val = (SInt.toInt t).toNat := by
    rw [Loop.hcast_usize (i32 t) h, Aeneas.Std.UScalar.ofNatCore_val_eq]
    rfl
  exact ⟨h2, h1.symm.trans h2⟩

/-- C's test that the string has the characters. -/
theorem temp_test {L : Nat} {t : Achates.I32} (hL : L < 2 ^ 31) :
    decide (UInt.ofNat 64 L ≥ SInt.toU 64 t) = true ↔
      ¬ L < (IScalar.hcast .Usize (i32 t)).val := by
  have h1 : (UInt.ofNat 64 L).toNat = L := by
    simp only [UInt.toNat, UInt.ofNat, BitVec.toNat_ofNat]
    omega
  have h2 : UInt.ofNat 64 L ≥ SInt.toU 64 t ↔ (SInt.toU 64 t).toNat ≤ (UInt.ofNat 64 L).toNat :=
    Iff.rfl
  rw [decide_eq_true_iff, h2, h1]
  by_cases h : SInt.toInt t < 0
  · have := temp_need_neg h
    omega
  · have := temp_need_pos (by omega : 0 ≤ SInt.toInt t)
    omega

/-- Where C looks for them. -/
theorem temp_offset {L : Nat} {t : Achates.I32} (hL : L < 2 ^ 31)
    (h : ¬ L < (IScalar.hcast .Usize (i32 t)).val) :
    UInt.toInt (UInt.ofNat 64 L - SInt.toU 64 t) =
      ((L - (IScalar.hcast .Usize (i32 t)).val : Nat) : Int) := by
  by_cases h0 : SInt.toInt t < 0
  · have := temp_need_neg h0
    omega
  · have h1 := temp_need_pos (by omega : 0 ≤ SInt.toInt t)
    show (((UInt.ofNat 64 L).bv - (SInt.toU 64 t).bv).toNat : Int) = _
    have h2 : (UInt.ofNat 64 L).bv.toNat = L := by
      simp only [UInt.ofNat, BitVec.toNat_ofNat]
      omega
    have h3 : (SInt.toU 64 t).bv.toNat = (IScalar.hcast .Usize (i32 t)).val := by
      rw [h1.1, ← h1.2]
      rfl
    rw [BitVec.toNat_sub, h2, h3]
    omega

/-- The six characters the string must have there. -/
def exes : List Aeneas.Std.U8 := List.replicate 6 88#u8

/-- Where `strncmp` finds no other byte, the string has as many as it looked
at. -/
theorem ncmp_fits (s t : List Aeneas.Std.U8) :
    ∀ k i, Moved.ncmp s t k i = 0 → (∀ j, i ≤ j → j < i + k → Loop.cat t j ≠ 0#u8) →
      ∀ j, i ≤ j → j < i + k → Loop.cat s j ≠ 0#u8 := by
  intro k
  induction k with
  | zero => intro i _ _ j h1 h2; omega
  | succ k ih =>
    intro i h hs j h1 h2
    simp only [Moved.ncmp] at h
    by_cases hd : Loop.cat s i = Loop.cat t i
    · rw [ite_eq_left hd] at h
      by_cases h0 : Loop.cat s i = 0#u8
      · exact absurd (hd.symm.trans h0) (hs i (Nat.le_refl _) (by omega))
      · rw [ite_eq_right h0] at h
        by_cases hj : j = i
        · subst hj; exact h0
        · exact ih (i + 1) h (fun j' a b => hs j' (by omega) (by omega)) j (by omega) (by omega)
    · rw [ite_eq_right hd] at h
      exfalso; apply hd
      apply Aeneas.Std.UScalar.eq_of_val_eq
      omega

theorem temp_fits {s : List Aeneas.Std.U8} {i : Nat} (hi : i ≤ s.length)
    (h : Moved.ncmpI (s.drop i) exes 6 = 0#i32) : i + 6 ≤ s.length := by
  have h0 : Moved.ncmp (s.drop i) exes 6 0 = 0 := by
    rw [← Moved.ncmpI_val, h]
    rfl
  have h1 := Moved.cnt_ge (n := 6) fun j hj => ncmp_fits _ _ 6 0 h0 (fun j _ hj => by
    have : j < 6 := by omega
    interval_cases j <;> decide) j (Nat.zero_le _) (by omega)
  have h2 := Loop.cnt_length_le (s.drop i)
  rw [List.length_drop] at h2
  omega

/-- The port before the loop, where the string is too short. -/
theorem temp_short (inst : host.Host H) (h : H) (s : Slice Aeneas.Std.U8)
    (suf flags : Aeneas.Std.I32) (hL : (Loop.cnt s.val).length <
      (IScalar.hcast .Usize (core.num.I32.wrapping_add 6#i32 suf)).val) :
    io_utils.mp_mkostemps inst h s suf flags =
      Aeneas.Std.bind (inst.set_errno h 22#i32) fun h1 => .ok ((-1)#i32, h1, s) := by
  unfold io_utils.mp_mkostemps
  rw [Moved.strlen_cnt, Aeneas.Std.bind_ok]
  simp only [lift, Aeneas.Std.bind_ok, io_utils.EINVAL]
  refine ite_eq_left ?_
  show (Aeneas.Std.UScalar.ofNatCore _ _ : Usize).val < _
  rw [Aeneas.Std.UScalar.ofNatCore_val_eq]
  exact hL

/-- The port's test of the six characters, and the tries after it. -/
theorem temp_start (inst : host.Host H) (h : H) (s : Slice Aeneas.Std.U8)
    (suf flags : Aeneas.Std.I32) (hL : ¬ (Loop.cnt s.val).length <
      (IScalar.hcast .Usize (core.num.I32.wrapping_add 6#i32 suf)).val) :
    ∃ i : Usize, i.val = (Loop.cnt s.val).length -
        (IScalar.hcast .Usize (core.num.I32.wrapping_add 6#i32 suf)).val ∧
      io_utils.mp_mkostemps inst h s suf flags =
        if Moved.ncmpI (s.val.drop i.val) exes 6 ≠ 0#i32 then
          Aeneas.Std.bind (inst.set_errno h 22#i32) fun h1 => .ok ((-1)#i32, h1, s)
        else Aeneas.Std.bind (random.mp_rand_seed inst h 0#u64) fun x =>
          Aeneas.Std.bind (io_utils.mp_mkostemps_loop inst x.2 s flags i x.1 (-1)#i32 false 0#u64)
            fun y => if y.2.2.2 = true then .ok (y.2.2.1, y.1, y.2.1) else
              Aeneas.Std.bind (inst.set_errno y.1 17#i32) fun h3 => .ok (y.2.2.1, h3, y.2.1) := by
  have hc : (Aeneas.Std.UScalar.ofNatCore (Loop.cnt s.val).length (Moved.cnt_lt s) : Usize).val =
      (Loop.cnt s.val).length := Aeneas.Std.UScalar.ofNatCore_val_eq _
  obtain ⟨i, hi, hv⟩ := spec_exists (Aeneas.Std.UScalar.sub_spec
    (x := (Aeneas.Std.UScalar.ofNatCore (Loop.cnt s.val).length (Moved.cnt_lt s) : Usize))
    (y := IScalar.hcast .Usize (core.num.I32.wrapping_add 6#i32 suf)) (by rw [hc]; omega))
  rw [hc] at hv
  have hle := Loop.cnt_length_le s.val
  refine ⟨i, by omega, ?_⟩
  unfold io_utils.mp_mkostemps
  rw [Moved.strlen_cnt, Aeneas.Std.bind_ok]
  simp only [lift, Aeneas.Std.bind_ok, io_utils.EINVAL, io_utils.EEXIST]
  refine (ite_eq_right ?_).trans ?_
  · show ¬ (Aeneas.Std.UScalar.ofNatCore _ _ : Usize).val < _
    rw [hc]
    exact hL
  have hr := index_from_ok s i (hv.1.le.trans (by omega))
  have hrv := drop_val s i
  have hx : (Array.to_slice (Array.repeat 6#usize 88#u8)).val = exes := by
    rw [Array.val_to_slice]
    rfl
  rw [hi, Aeneas.Std.bind_ok, hr, Aeneas.Std.bind_ok, clib.strncmp, Moved.strncmp_loop_val,
    Aeneas.Std.bind_ok, hrv, hx, show (6#usize : Usize).val = 6 from rfl]
  by_cases h0 : Moved.ncmpI (s.val.drop i.val) exes 6 = 0#i32
  · rw [ite_eq_right (by simp [h0]), ite_eq_right (by simp [h0])]
    rfl
  · rw [ite_eq_left (by simp [h0]), ite_eq_left h0]

end

end Equiv
