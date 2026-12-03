import Equiv.Libc
import Equiv.Port
/-!
Tier 2, C strings: `strlen` of the C model over a region that ends in a
NUL, the port's `strlen` loop and `cstr` over the slice that region holds,
and what `IsCStr` gives a script: the pointer's block, the port's content
slice, and the region of that content.
-/
open Achates
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Equiv

/-! ## The C side: `Libc.strlen` -/

/-- In `m`, `p` points to the bytes `c`, none of them NUL, followed by a
NUL: `c` is the content of the C string at `p`. -/
def NulAt (m : Mem) (p : Ptr) (c : List Aeneas.Std.U8) : Prop :=
  Region m p (c ++ [⟨0⟩]) ∧ ∀ x ∈ c, toU8 x ≠ 0

theorem cstr_go {m : Mem} {b : Nat} {off : Int} {blk : Block} {c : List Aeneas.Std.U8}
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (h0 : 0 ≤ off)
    (hsz : off + (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length ≤ blk.data.size)
    (hd : ∀ i (h : i < (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length),
      blk.data[off.toNat + i]? = some (byte (c ++ [⟨0⟩])[i]))
    (hz : ∀ x ∈ c, toU8 x ≠ 0) :
    ∀ k i acc, i ≤ c.length → c.length - i < k →
      (Libc.cstr.go (.obj b off) k i acc).run m =
        .ok (acc.reverse ++ (c.drop i).map toU8, m) := by
  simp only [List.length_append, List.length_singleton] at hsz hd
  intro k
  induction k with
  | zero => intro i acc _ h; omega
  | succ k ih =>
    intro i acc hi hk
    rw [Libc.cstr.go]
    simp only [StateT.run_bind]
    have hadd := run_add (off := off) (es := 1) (i := (i : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega)
    rw [hadd]
    simp only [Equiv.except_bind_ok]
    have hx := hd i (by omega)
    have hlt' : i < (c ++ [(⟨0⟩ : Aeneas.Std.U8)]).length := by simp; omega
    have ht : (off + (i : Int) * ((1 : Nat) : Int)).toNat = off.toNat + i := by push_cast; omega
    rw [run_loadByte (off := off + (i : Int) * ((1 : Nat) : Int)) hb hl (by push_cast; omega)
      (by push_cast; omega) (by rw [ht]; exact hx)]
    simp only [Equiv.except_bind_ok]
    by_cases hlt : i < c.length
    · have hne : toU8 ((c ++ [(⟨0⟩ : Aeneas.Std.U8)])[i]'hlt') ≠ 0 := by
        rw [List.getElem_append_left hlt]; exact hz _ (List.getElem_mem hlt)
      rw [if_neg hne, ih (i + 1) _ (by omega) (by omega)]
      rw [List.drop_eq_getElem_cons hlt]
      simp only [List.getElem_append_left hlt, List.map_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · have hi' : i = c.length := by omega
      subst hi'
      have he : toU8 ((c ++ [(⟨0⟩ : Aeneas.Std.U8)])[c.length]'hlt') = 0 := by
        simp; rfl
      rw [if_pos he]
      simp
      rfl

/-- The C model's `strlen` at a C string with content `c`. -/
theorem run_strlen {m : Mem} {p : Ptr} {c : List Aeneas.Std.U8} (h : NulAt m p c) :
    (Libc.strlen p).run m = .ok (UInt.ofNat 64 c.length, m) := by
  obtain ⟨⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩, hz⟩ := h
  unfold Libc.strlen Libc.cstr
  simp only [StateT.run_bind]
  rw [run_live (off := off) hb hl]
  simp only [Equiv.except_bind_ok]
  rw [cstr_go hb hl h0 hsz hd hz _ 0 [] (by omega)
    (by simp only [List.length_append, List.length_singleton] at hsz; omega)]
  simp only [Equiv.except_bind_ok, StateT.run_pure]
  simp
  rfl

theorem nulAt_frame {m m' : Mem} {p : Ptr} {c : List Aeneas.Std.U8} (h : NulAt m p c)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) : NulAt m' p c :=
  ⟨region_frame h.1 hf, h.2⟩

/-- The first bytes of a region are a region. -/
theorem CStr.region_prefix {m : Mem} {p : Ptr} {bs cs : List Aeneas.Std.U8}
    (h : Region m p (bs ++ cs)) : Region m p bs := by
  obtain ⟨b, off, blk, rfl, hb, hl, h0, hsz, hd⟩ := h
  simp only [List.length_append] at hsz hd
  refine ⟨b, off, blk, rfl, hb, hl, h0, by push_cast at hsz; omega, ?_⟩
  intro i hi
  have := hd i (by omega)
  rwa [List.getElem_append_left hi] at this

/-! ## The Rust side: the port's `strlen` loop and `cstr` -/

theorem CStr.mem_takeWhile_imp {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h'
      · assumption
      · exact ih h'
    · simp at h

theorem strlen_loop_ok (s : Aeneas.Std.Slice Aeneas.Std.U8) (c rest : List Aeneas.Std.U8) (hs : s.val = c ++ rest)
    (hc : ∀ x ∈ c, x ≠ 0#u8) (hr : ∀ h : rest ≠ [], rest.head h = 0#u8) (n : Aeneas.Std.Usize)
    (hn : n.val = c.length) :
    ∀ k (i : Aeneas.Std.Usize), i.val + k = c.length → rmpv_misc.clib.strlen_loop s i = .ok n := by
  have hlen : s.val.length = c.length + rest.length := by rw [hs, List.length_append]
  intro k
  induction k with
  | zero =>
    intro i hi
    have hin : i = n := by scalar_tac
    subst hin
    rw [rmpv_misc.clib.strlen_loop.eq_1]
    split
    · rename_i hlt
      have hlt' : i.val < s.val.length := by simpa [r_ult, BitVec.lt_def] using hlt
      rw [index_ok s i hlt']
      simp only [Aeneas.Std.bind_ok, result_bind_ok]
      have hrest : rest ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen; omega
      have : s.val[i.val]'hlt' = 0#u8 := by
        simp only [hs]
        rw [List.getElem_append_right (by omega)]
        rw [← hr hrest, List.head_eq_getElem]
        congr 1; omega
      rw [this]
      simp
    · rfl
  | succ k ih =>
    intro i hi
    have hlt : i.val < c.length := by omega
    have hlt' : i.val < s.val.length := by omega
    rw [rmpv_misc.clib.strlen_loop.eq_1]
    rw [if_pos (by simpa [r_ult, BitVec.lt_def] using hlt')]
    rw [index_ok s i hlt']
    simp only [Aeneas.Std.bind_ok, result_bind_ok]
    have hne : s.val[i.val]'hlt' ≠ 0#u8 := by
      simp only [hs]
      rw [List.getElem_append_left hlt]
      exact hc _ (List.getElem_mem hlt)
    rw [if_pos (by simpa using hne)]
    obtain ⟨j, hj, hjv⟩ := succ_ok i (by
      have := s.property; have := Aeneas.Std.Usize.max_def; scalar_tac)
    rw [hj]
    simp only [result_bind_ok, Aeneas.Std.bind_ok]
    exact ih j (by omega)

/-- What `IsCStr` gives: the pointer's block and offset, the port's content
slice `c` (what its `cstr` returns: the bytes before the first NUL), as the
two steps of the unfolded `cstr`, the region of that content, and that the
C string at the pointer has that content. -/
theorem IsCStr.elim {m : Achates.Mem} {p : Achates.Ptr} {s : Aeneas.Std.Slice Aeneas.Std.U8} (h : IsCStr m p s) :
    ∃ (b : Nat) (o : Int) (c : Aeneas.Std.Slice Aeneas.Std.U8), p = .obj b o ∧
      rmpv_misc.clib.strlen_loop s 0#usize = Aeneas.Std.Result.ok (Aeneas.Std.Slice.len c) ∧
      Aeneas.Std.core.slice.index.Slice.index (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
        { «end» := Aeneas.Std.Slice.len c } = Aeneas.Std.Result.ok c ∧
      c.val.length < 2 ^ 64 ∧ c.val.length ≤ s.val.length ∧
      Region m (.obj b o) c.val ∧ NulAt m (.obj b o) c.val := by
  obtain ⟨b, o, hp⟩ := region_obj h
  subst hp
  let P : Aeneas.Std.U8 → Bool := fun x => x != 0#u8
  have hsplit : s.val = s.val.takeWhile P ++ s.val.dropWhile P :=
    (List.takeWhile_append_dropWhile).symm
  have hle : (s.val.takeWhile P).length ≤ s.val.length :=
    (List.takeWhile_sublist P).length_le
  have hmax : (s.val.takeWhile P).length ≤ Aeneas.Std.Usize.max := Nat.le_trans hle s.property
  let c : Aeneas.Std.Slice Aeneas.Std.U8 := Aeneas.Std.Slice.from (s.val.takeWhile P) hmax
  have hcv : c.val = s.val.takeWhile P := Aeneas.Std.Slice.from_val _ _
  have hc : ∀ x ∈ c.val, x ≠ 0#u8 := by
    intro x hx
    rw [hcv] at hx
    have := CStr.mem_takeWhile_imp hx
    simpa [P] using this
  have hr : ∀ hne : s.val.dropWhile P ≠ [], (s.val.dropWhile P).head hne = 0#u8 := by
    intro hne
    have := List.head_dropWhile_not P hne
    simpa [P] using this
  have hsplit' : s.val = c.val ++ s.val.dropWhile P := by rw [hcv]; exact hsplit
  have hloop := strlen_loop_ok s c.val (s.val.dropWhile P) hsplit' hc hr (Aeneas.Std.Slice.len c)
    (Aeneas.Std.Slice.len_val c) c.val.length 0#usize (by simp)
  have hidx : Aeneas.Std.core.slice.index.Slice.index (Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice Aeneas.Std.U8) s
      { «end» := Aeneas.Std.Slice.len c } = Aeneas.Std.Result.ok c := by
    simp only [Aeneas.Std.core.slice.index.Slice.index, Aeneas.Std.core.slice.index.SliceIndexRangeToUsizeSlice.index]
    rw [if_pos (by show c.val.length ≤ s.val.length; rw [hcv]; exact hle)]
    congr 1
    rw [Aeneas.Std.Slice.eq_iff, Aeneas.Std.Slice.from_val, Aeneas.Std.Slice.len_val]
    show List.slice 0 c.val.length s.val = c.val
    conv_lhs => rw [hsplit']
    simp [List.slice]
  have hreg : Region m (.obj b o) (c.val ++ ([⟨0⟩] ++ (s.val.dropWhile P).tail)) := by
    unfold IsCStr at h
    by_cases hne : s.val.dropWhile P = []
    · rw [hne, List.append_nil] at hsplit
      rw [hne]
      rw [hcv]; simpa [← hsplit] using h
    · have hd := hr hne
      have : s.val.dropWhile P = 0#u8 :: (s.val.dropWhile P).tail := by
        rw [← hd]; exact (List.cons_head_tail hne).symm
      have h2 : s.val ++ [(⟨0⟩ : Aeneas.Std.U8)] =
          c.val ++ ([⟨0⟩] ++ (s.val.dropWhile P).tail) ++ [⟨0⟩] := by
        conv_lhs => rw [hsplit', this]
        simp
        rfl
      rw [h2] at h
      exact CStr.region_prefix h
  rw [← List.append_assoc] at hreg
  have hnul := CStr.region_prefix hreg
  have hle' : c.val.length ≤ s.val.length := by rw [hcv]; exact hle
  refine ⟨b, o, c, rfl, hloop, hidx, Nat.lt_of_le_of_lt hle' (length_lt s), hle',
    CStr.region_prefix hnul, hnul, ?_⟩
  intro x hx h0
  exact hc x hx (toU8_inj (by rw [h0]; rfl))

namespace CStr

/-! ## Locals that hold a pointer and a length

A compound literal such as `(struct bstr){s, strlen(s)}` is a local the C
side clears (`Mem.undefine`), stores its members into one by one and loads
as a whole. The lemmas below evaluate those stores to the members' bytes
side by side, and the loads of a member back to its value. -/

theorem s_store_ptr (p : Ptr) (v : Ptr) (m : Mem) :
    (Mem.store p v).run m = (Mem.storeBytes p (CVal.encode v) 8).run m := rfl
theorem s_store_uint {w : Nat} (p : Ptr) (v : UInt w) (m : Mem) :
    (Mem.store p v).run m = (Mem.storeBytes p (CVal.encode v) (w / 8)).run m := rfl
theorem s_store_sint {w : Nat} (p : Ptr) (v : SInt w) (m : Mem) :
    (Mem.store p v).run m = (Mem.storeBytes p (CVal.encode v) (w / 8)).run m := rfl

theorem size_leBytes (n v : Nat) : (leBytes n v).size = n := by simp [leBytes]
theorem size_encode_ptr (v : Ptr) : (CVal.encode v).size = 8 := by
  cases v <;> simp [CVal.encode, leBytes]
theorem size_encode_uint {w : Nat} (v : UInt w) : (CVal.encode v).size = w / 8 := size_leBytes _ _
theorem size_encode_sint {w : Nat} (v : SInt w) : (CVal.encode v).size = w / 8 := size_leBytes _ _

theorem setIfInBounds_append {α : Type} (a d : Array α) (k : Nat) (x : α) :
    (a ++ d).setIfInBounds (a.size + k) x = a ++ d.setIfInBounds k x := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_setIfInBounds, Array.getElem_append]
    grind

theorem write_append_aux (a d b : Array MByte) (k : Nat) :
    (List.range k).foldl (init := a ++ d)
        (fun d' i => d'.setIfInBounds (a.size + i) (b[i]?.getD .undef)) =
      a ++ (List.range k).foldl (init := d)
        (fun d' i => d'.setIfInBounds (0 + i) (b[i]?.getD .undef)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
    exact setIfInBounds_append _ _ _ _

/-- A write just after the bytes `a` leaves `a` and writes into the rest. -/
theorem write_append (a d b : Array MByte) (k : Nat) (h : a.size = k) :
    write (a ++ d) k b = a ++ write d 0 b := by
  subst h; exact write_append_aux a d b b.size

theorem write_prefix' (x : MByte) (n : Nat) (bs : Array MByte) (hn : bs.size ≤ n) (k : Nat)
    (hk : k ≤ bs.size) :
    (List.range k).foldl (init := Array.replicate n x)
        (fun d i => d.setIfInBounds (0 + i) (bs[i]?.getD .undef)) =
      Array.ofFn (n := n) fun i => if h : i.val < k then bs[i.val] else x := by
  induction k with
  | zero =>
    apply Array.ext
    · simp
    · intro i h1 h2; simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, Array.getElem_setIfInBounds,
        Array.getElem_ofFn, Array.size_ofFn]
      rw [Array.getElem_setIfInBounds (by simpa using h2)]
      by_cases hi : k = i
      · subst hi; simp [Array.getElem?_eq_getElem (show k < bs.size by omega)]
      · rw [if_neg hi, Array.getElem_ofFn]
        by_cases h : i < k
        · simp [h, show i < k + 1 by omega]
        · simp [h, show ¬ i < k + 1 by omega]

/-- A write at the start of fresh bytes leaves the bytes written and then
the rest of the fresh ones. -/
theorem write_head (x : MByte) (n : Nat) (bs : Array MByte) (h : bs.size ≤ n) :
    write (Array.replicate n x) 0 bs = bs ++ Array.replicate (n - bs.size) x := by
  unfold write
  rw [write_prefix' x n bs h bs.size (Nat.le_refl _)]
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.getElem_ofFn, Array.getElem_append, Array.getElem_replicate]

theorem extract_append_all (a b : Array MByte) (n : Nat) (h : a.size + b.size = n) :
    (a ++ b).extract 0 n = a ++ b := by
  subst h; rw [← Array.size_append]; exact Array.extract_size
theorem extract_append_left (a b : Array MByte) (n : Nat) (h : a.size = n) :
    (a ++ b).extract 0 n = a := by
  subst h; simp
theorem extract_append_right (a b : Array MByte) (k n : Nat) (h : a.size = k)
    (h' : a.size + b.size = n) : (a ++ b).extract k n = b := by
  subst h; subst h'; simp

theorem ptr_obj_bne_null (b : Nat) (o : Int) : (Ptr.obj b o != Ptr.null) = true := rfl
theorem ptr_obj_beq_null (b : Nat) (o : Int) : (Ptr.obj b o == Ptr.null) = false := rfl

/-- A stored object pointer reads back. -/
theorem decode_encode_obj (b : Nat) (o : Int) :
    CVal.decode (α := Ptr) (CVal.encode (Ptr.obj b o)) = .ok (Ptr.obj b o) := by
  simp [CVal.decode, CVal.encode, Ptr.decode, List.range, List.range.loop]
  rfl

theorem leNat_leBytes8 (v : Nat) : leNat (leBytes 8 v) = .ok (v % 2 ^ 64) := by
  have : leBytes 8 v = #[.byte (UInt8.ofNat (v >>> (8 * 0))), .byte (UInt8.ofNat (v >>> (8 * 1))),
      .byte (UInt8.ofNat (v >>> (8 * 2))), .byte (UInt8.ofNat (v >>> (8 * 3))),
      .byte (UInt8.ofNat (v >>> (8 * 4))), .byte (UInt8.ofNat (v >>> (8 * 5))),
      .byte (UInt8.ofNat (v >>> (8 * 6))), .byte (UInt8.ofNat (v >>> (8 * 7)))] := by
    apply Array.ext
    · simp [leBytes]
    · intro i h1 h2
      simp [leBytes] at h1
      rcases i with _|_|_|_|_|_|_|_|_ <;> rfl
  rw [this]
  simp only [leNat, Array.foldrM, Nat.shiftRight_eq_div_pow]
  simp [Array.foldrM.fold, pure, Except.pure, bind, Except.bind]
  omega

/-- A stored `size_t` reads back. -/
theorem decode_encode_u64 (v : UInt 64) :
    CVal.decode (α := UInt 64) (CVal.encode v) = .ok v := by
  show (do pure (UInt.ofNat 64 (← leNat (leBytes 8 v.toNat))) : Except Err (UInt 64)) = .ok v
  rw [leNat_leBytes8]
  have h : v.toNat % 2 ^ 64 = v.toNat := Nat.mod_eq_of_lt v.bv.isLt
  rw [h]
  simp [bind, Except.bind, pure, Except.pure, UInt.ofNat, UInt.toNat]

attribute [equiv_mem] Mem.undefine Mem.fill s_store_ptr s_store_uint s_store_sint size_encode_ptr
  size_encode_uint size_encode_sint Array.size_append write_append extract_append_all
  extract_append_left extract_append_right ptr_obj_bne_null ptr_obj_beq_null decode_encode_obj
  decode_encode_u64 Nat.reduceSub
attribute [equiv_mem low] write_head

-- A callee's result (`pure` of its value and memory) where the caller binds it.
attribute [equiv_mem] Equiv.except_pure

/-- The `bstr` a compound literal builds from a pointer to the bytes of `c`
and their number is a view of `c`. -/
theorem isBstr_mk {m : Mem} {b : Nat} {o : Int} {c : Aeneas.Std.Slice Aeneas.Std.U8}
    (h : Region m (.obj b o) c.val) :
    IsBstr m ⟨CVal.encode (Ptr.obj b o) ++ CVal.encode (UInt.ofNat 64 c.val.length)⟩ c := by
  refine ⟨by simp [size_encode_ptr, size_encode_uint], .obj b o, ?_, ?_, h⟩
  · show CVal.decode (α := Ptr) ((CVal.encode (Ptr.obj b o) ++
      CVal.encode (UInt.ofNat 64 c.val.length)).extract 0 (0 + 8)) = _
    rw [extract_append_left _ _ _ (size_encode_ptr _), decode_encode_obj]
  · show CVal.decode (α := UInt 64) ((CVal.encode (Ptr.obj b o) ++
      CVal.encode (UInt.ofNat 64 c.val.length)).extract 8 (8 + 8)) = _
    rw [extract_append_right _ _ _ _ (size_encode_ptr _)
      (by rw [size_encode_ptr, size_encode_uint]), decode_encode_u64]

/-! ## Dead blocks

`Unchanged` asks that every block a call pushed is dead at its end. Reading
that off the final memory block by block unfolds every store's function at
every block, a term that grows with each store. `liveAt` reads only the
`live` flag: a store keeps it, `kill` clears it, and the simplifier never
opens the stores. -/

/-- Block `i` exists and is live. -/
def liveAt (bs : Array Block) (i : Nat) : Bool :=
  match bs[i]? with
  | some b => b.live
  | none => false

theorem liveAt_push (bs : Array Block) (blk : Block) (i : Nat) :
    liveAt (bs.push blk) i = if i = bs.size then blk.live else liveAt bs i := by
  unfold liveAt
  rw [Array.getElem?_push]
  split_ifs <;> simp_all

theorem liveAt_kill (bs : Array Block) (j i : Nat) :
    liveAt (bs.modify j kill) i = if j = i then false else liveAt bs i := by
  unfold liveAt
  rw [Array.getElem?_modify]
  split_ifs with h
  · cases bs[i]? <;> simp [kill]
  · rfl

/-- A change to a block that keeps its `live` flag, as a store does. -/
theorem liveAt_modify (bs : Array Block) (j : Nat) (f : Block → Block)
    (hf : ∀ b, (f b).live = b.live) (i : Nat) : liveAt (bs.modify j f) i = liveAt bs i := by
  unfold liveAt
  rw [Array.getElem?_modify]
  split_ifs with h
  · cases bs[i]? <;> simp [hf]
  · rfl

theorem liveAt_ge (bs : Array Block) (i : Nat) (h : bs.size ≤ i) : liveAt bs i = false := by
  unfold liveAt
  rw [Array.getElem?_eq_none h]

/-- `bs'` holds every block of `bs` unchanged: what pushes and changes to
later blocks keep. Proved push by push and change by change, so its cost
does not grow with what the changes are. -/
def Kept (bs bs' : Array Block) : Prop := ∀ i, i < bs.size → bs'[i]? = bs[i]?

theorem kept_refl (bs : Array Block) : Kept bs bs := fun _ _ => rfl

theorem kept_push {bs bs' : Array Block} (h : Kept bs bs') (x : Block) : Kept bs (bs'.push x) := by
  intro i hi
  have h' := h i hi
  have hlt : i < bs'.size := by
    rcases Nat.lt_or_ge i bs'.size with h1 | h1
    · exact h1
    · rw [Array.getElem?_eq_none h1, Array.getElem?_eq_getElem hi] at h'
      cases h'
  rw [Array.getElem?_push_lt hlt, ← h', Array.getElem?_eq_getElem hlt]

theorem kept_modify {bs bs' : Array Block} (h : Kept bs bs') (j : Nat) (f : Block → Block)
    (hj : bs.size ≤ j) : Kept bs (bs'.modify j f) := by
  intro i hi
  rw [Array.getElem?_modify, if_neg (by omega)]
  exact h i hi

theorem kept_frame {m m' : Mem} (h : Kept m.blocks m'.blocks) :
    ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]? := h

/-- What a call made of the caller's blocks `bs0`: `bs` holds them
unchanged, then `k` pushed blocks, of which only those numbered in `L`
(counting from the first pushed) may be live. Each push, store and `kill`
has one lemma, so a proof is one pass over the final memory. -/
def Fr (bs0 bs : Array Block) (k : Nat) (L : List Nat) : Prop :=
  bs.size = bs0.size + k ∧ Kept bs0 bs ∧
    ∀ i, bs0.size ≤ i → liveAt bs i = true → (i - bs0.size) ∈ L

theorem fr_refl (bs : Array Block) : Fr bs bs 0 [] :=
  ⟨rfl, kept_refl bs, fun i hi h => by rw [liveAt_ge bs i hi] at h; cases h⟩

theorem fr_push {bs0 bs : Array Block} {k : Nat} {L : List Nat} (h : Fr bs0 bs k L) (x : Block) :
    Fr bs0 (bs.push x) (k + 1) (k :: L) := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_push, hs]; omega, kept_push hk x, ?_⟩
  intro i hi h
  rw [liveAt_push] at h
  split_ifs at h with he
  · have : i - bs0.size = k := by omega
    rw [this]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (hl i hi h)

theorem fr_modify {bs0 bs : Array Block} {k : Nat} {L : List Nat} (h : Fr bs0 bs k L) (j : Nat)
    (f : Block → Block) (hj : bs0.size ≤ j) (hf : ∀ b, (f b).live = b.live) :
    Fr bs0 (bs.modify j f) k L := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_modify, hs], kept_modify hk j f hj, ?_⟩
  intro i hi h
  rw [liveAt_modify bs j f hf] at h
  exact hl i hi h

theorem fr_kill {bs0 bs : Array Block} {k : Nat} {L : List Nat} (h : Fr bs0 bs k L) (j : Nat)
    (hj : bs0.size ≤ j) : Fr bs0 (bs.modify j kill) k (L.erase (j - bs0.size)) := by
  obtain ⟨hs, hk, hl⟩ := h
  refine ⟨by rw [Array.size_modify, hs], kept_modify hk j kill hj, ?_⟩
  intro i hi h
  rw [liveAt_kill] at h
  split_ifs at h with he
  exact (List.mem_erase_of_ne (by omega)).mpr (hl i hi h)

/-- A call that left none of its blocks live left the caller's memory
unchanged. -/
theorem unchanged_of_fr {m m' : Mem} {k : Nat} {L : List Nat} (h : Fr m.blocks m'.blocks k L)
    (hL : L = []) : Unchanged m m' := by
  obtain ⟨hs, hk, hl⟩ := h
  subst hL
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    rw [hk i hi, Array.getElem?_eq_getElem hi]
  · intro i hi hn
    have := hl i hn
    unfold liveAt at this
    rw [Array.getElem?_eq_getElem hi] at this
    cases hlive : m'.blocks[i].live
    · rfl
    · exact absurd (this hlive) (by simp)

end CStr

end Equiv

open Lean Elab Tactic Meta in
/-- Takes every `IsCStr m p s` apart (`Equiv.IsCStr.elim`): `p` becomes an
object pointer, and the context gets the port's content slice `c`, the two
steps of the port's `cstr s` as equations that give `c`, the region of `c`
at `p`, and `NulAt m p c` for `strlen`. -/
elab "cstr_intro" : tactic => withMainContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Equiv.IsCStr 3 then
      let h := mkIdent d.userName
      evalTactic (← `(tactic| (
        obtain ⟨_, _, _, h_obj, h_len, h_cut, h_lt, h_le, h_reg, h_nul⟩ := Equiv.IsCStr.elim $h
        subst h_obj
        clear $h)))
