import Equiv.CStrMoved
import Equiv.Errno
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
  refine ⟨Region.of_block hb hx hd, b, 0, _, rfl, ?_, rfl⟩
  · exact ⟨d, al, true, true, kd, par, dt⟩
  · rw [hx.2 b hlt, ← hb, Array.getElem?_eq_getElem hlt]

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
  refine ⟨⟨b, o, rfl, accessOk_in hU hacc⟩, Chain.region_past hU ?_ h.text, h.len,
    h.fmt.past hU ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have := h.len
    simpa [this] using hA
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    obtain ⟨blk, hb, hro⟩ := accessOk_writable hacc
    exact ⟨b, o, blk, rfl, hb, hro⟩

theorem setSlice_nul {l y : List Aeneas.Std.U8} {i : Nat} (h : i + y.length ≤ l.length) :
    (l ++ [⟨0⟩]).setSlice! i y = l.setSlice! i y ++ [⟨0⟩] := by
  have h1 : min y.length ((l ++ [(⟨0⟩ : Aeneas.Std.U8)]).length - i) = y.length := by simp; omega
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
            have h1 := region_lt' h.text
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
          · have h1 := region_wr_copy (n := 6) (k := i) (i := 0) (j := 6) hT hR rfl rfl
              (by omega) (by simp [hy]) rfl
              (by simp only [List.length_append, List.length_singleton]
                  have : s.val.length = l := hl
                  omega)
            have h2 : (y ++ [(⟨0⟩ : Aeneas.Std.U8)]).slice 0 6 = y := by
              simp [List.slice, ← hy]
            rw [h2, setSlice_nul (by have : s.val.length = l := hl; omega)] at h1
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
variable {H : Type} {γ : Type}

/-- `s[i..i + 6]` written with the six characters `y`. -/
theorem put_name_port (s : Slice Std.U8) (i : Usize) (y : Array Std.U8 6#usize)
    (h : i.val + 6 ≤ s.length) (k : Slice Std.U8 → Result γ) :
    (Aeneas.Std.bind (i + 6#usize) fun i2 =>
      Aeneas.Std.bind (core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := i, «end» := i2 })
        fun p => Aeneas.Std.bind (lift (Array.to_slice y)) fun s3 =>
          Aeneas.Std.bind (core.slice.Slice.copy_from_slice core.marker.CopyU8 p.1 s3) fun s4 =>
            k (p.2 s4)) = k (s.setSlice! i.val y.val) := by
  sorry

/-- One try of the port. -/
theorem temp_round (inst : host.Host H) (h : H) (t : Slice Std.U8) (flags : Std.I32) (i : Usize)
    (s : random.MpRandState) (r : Std.I32) (a : Std.U64) (ha : a.val < 4294967295)
    (hi : i.val + 6 ≤ t.length) :
    ∃ a' : Std.U64, a'.val = a.val + 1 ∧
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
  sorry

theorem temp_end (inst : host.Host H) (h : H) (t : Slice Std.U8) (flags : Std.I32) (i : Usize)
    (s : random.MpRandState) (r : Std.I32) (a : Std.U64) (ha : ¬ a.val < 4294967295) :
    io_utils.mp_mkostemps_loop inst h t flags i s r false a = .ok (h, t, r, false) := by
  rw [io_utils.mp_mkostemps_loop]
  simp only [Bool.false_eq_true, ite_false]
  exact ite_eq_right ha

end

end Equiv
