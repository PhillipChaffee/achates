import Equiv.Cookies

/-!
# The file `load_cookies_from` reads

`stream_read_file2` opens a stream, reads all of it into an allocation
under the caller's `talloc_ctx`, and frees the stream. `load_cookies_from`
calls it, and so depends on every backend a file name may open. What it
needs of the call is said here (`Contract.readFile`): the port's
`stream_read_file2` gives the same bytes, and of all the call allocated
only their block is left. It is a hypothesis of the theorems that call it
until `stream_read_file2` has a theorem of its own, which then gives it.
-/

namespace Equiv
open Achates

/-- `r` is the `struct bstr` a call at `m` that left `m'` returned for the
port's `y`: `{NULL, ..}` for none, and nothing left; or the bytes and a NUL,
in the one allocation the call left, a talloc child of `ctx`. -/
def FileRead (m : Mem) (ctx : Ptr) (r : Agg) (y : Option Cookies.Text) (m' : Mem) : Prop :=
  r.bytes.size = 16 ∧ match y with
  | none => Agg.get Ptr r 0 = .ok .null ∧ Unchanged m m'
  | some t => ∃ nb blk, Agg.get Ptr r 0 = .ok (.obj nb 0) ∧
      Agg.get U64 r 8 = .ok (UInt.ofNat 64 t.val.length) ∧ m.blocks.size ≤ nb ∧
      (∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) ∧
      (∀ i b, m.blocks.size ≤ i → i ≠ nb → m'.blocks[i]? = some b → b.live = false) ∧
      m'.blocks[nb]? = some blk ∧ blk.live = true ∧ blk.kind = .talloc ∧ blk.dtor = none ∧
      blk.readonly = false ∧ blk.align = 16 ∧ blk.parent = parentOf ctx ∧
      blk.data.size = t.val.length + 1 ∧ Region m' (.obj nb 0) (t.val ++ [⟨0⟩])

/-- `f` is `stream_read_file2 (filename, talloc_ctx, flags, global,
max_size)`, and `g` the port's: for a file name and a `struct mpv_global`
(whose first member is a pointer, the log) that are not in the block of
`talloc_ctx`, itself no static object, `f` returns the bytes `g` returns,
in a new allocation under `talloc_ctx` (`FileRead`), and at most `max_size`
of them.

`max_size` is 999 or more. Where the stream's size is not known (a pipe, a
file in `/proc`), `stream_read_complete` reads into a first buffer of 1000
bytes whatever `max_size` is, and returns what it read when that does not
fill the buffer: up to 999 bytes, also for a `max_size` of 0. Every caller
here passes 1000000. `docs/research/contract-check/read_file_check.rs`
checks each claim against mpv's compiled function, and that the last one is
false without this premise. -/
def Contract.readFile {H : Type} (init : M Unit) (names : Ptr → Aeneas.Std.U64 → Prop)
    (f : Nat → Ptr → Ptr → I32 → Ptr → I32 → M Agg)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → rmpv_stream.global.MpvGlobal →
      Aeneas.Std.I32 → Aeneas.Std.Result (Option Cookies.Text × H)) : Prop :=
  ∀ (m : Mem) (h : H) (filename ctx global : Ptr) (flags max : I32)
    (s : Aeneas.Std.Slice Aeneas.Std.U8) (v : rmpv_stream.global.MpvGlobal),
    StaticsReady init m → ParentsIn m → TallocParent m ctx → NotStatic init ctx →
    (∃ b o, filename = .obj b o ∧ parentOf ctx ≠ some b ∧ IsCStr m filename s) →
    (∃ b lg, global = .obj b 0 ∧ parentOf ctx ≠ some b ∧ FieldIs m global 0 Ptr lg) →
    names global v.id → 999 ≤ SInt.toInt max →
    Equal (fun r m' y => FileRead m ctx r y.1 m' ∧
        ∀ t, y.1 = some t → ((t.val.length : Nat) : Int) ≤ SInt.toInt max)
      (fun fuel => f fuel filename ctx flags global max) m (g h s (i32 flags) v (i32 max))

/-! ## The port, up to the file's bytes -/

section
variable {par : Option Nat} {m M M' : Mem} {n : Nat} {q : Ptr} {fr : List Slot} {ctx : Ptr}

/-- `Filling`, and no allocation of the function's own has a destructor. -/
structure FileFilled (par : Option Nat) (m : Mem) (n : Nat) (q : Ptr) (v : List Aeneas.Std.U8) (M : Mem) : Prop where
  filling : Filling par m n q v M
  bare : NoDtorFrom (m.blocks.size + n) M

theorem FileFilled.modify {v : List Aeneas.Std.U8} {j : Nat} (h : FileFilled par m n q v M) (hj : j < n)
    (f : Block → Block) : FileFilled par m n q v { M with blocks := M.blocks.modify (m.blocks.size + j) f } :=
  ⟨h.filling.modify hj f, fun i b hi hb => h.bare i b hi (by
    rw [Array.getElem?_modify, if_neg (by omega)] at hb
    exact hb)⟩

theorem St.filled {v : List Aeneas.Std.U8} (hS : St (Filling par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hB : NoDtorFrom (m.blocks.size + n) M) : St (FileFilled par m n q v) m.blocks.size fr M :=
  ⟨⟨hS.world, hB⟩, hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩

theorem St.filling_of {v : List Aeneas.Std.U8} (hS : St (FileFilled par m n q v) m.blocks.size fr M)
    (hn : fr.length = n) : St (Filling par m n q v) m.blocks.size fr M :=
  ⟨hS.world.filling, hS.slots, fun _ _ f hj _ hW => hW.modify (hn ▸ hj) f⟩

/-- The state of a function with `n` locals once `stream_read_file2` gave
it a file: the allocation is a buffer the function may append to. -/
theorem St.file_read (hS : St (Still m n) m.blocks.size fr M) (hn : fr.length = n) {r : Agg}
    {t : Cookies.Text} (hR : FileRead M ctx r (some t) M') :
    ∃ d, Agg.get Ptr r 0 = .ok (.obj d 0) ∧ Agg.get U64 r 8 = .ok (UInt.ofNat 64 t.val.length) ∧
      St (FileFilled (parentOf ctx) m n (.obj d 0) t.val) m.blocks.size fr M' := by
  obtain ⟨-, d, blk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hR
  have hsz := hS.world.size
  have hd := (Array.getElem?_eq_some_iff.mp h6).1
  have hdead : ∀ i b, m.blocks.size + n ≤ i → i ≠ d → M'.blocks[i]? = some b → b.live = false := fun i b hi hne hb => by
    by_cases h : i < M.blocks.size
    · exact hS.world.past i b hi ((h4 i h).symm.trans hb)
    · exact h5 i b (by omega) hne hb
  refine ⟨d, h1, h2, St.filled ⟨⟨⟨by omega, fun i hi => (h4 i (by omega)).trans (hS.world.old i hi), fun i b hi hb hl => ?_,
    fun b hb hl => by rw [hb] at hl; cases hl⟩, .inr ⟨⟨d, blk, rfl, h6, h7, h8, h10⟩, ?_⟩, ?_, fun b hb => ?_⟩, fun j s hj => ?_,
    fun M1 j f hj _ hW => hW.modify (hn ▸ hj) f⟩ hn fun i b hi hb hl => ?_⟩
  · by_cases e : i = d
    · subst e
      rw [h6] at hb
      cases hb
      exact ⟨h8, h12⟩
    · rw [hdead i b hi e hb] at hl
      cases hl
  · exact Printf.region_prefix h14
  · rintro b blk' hq hb
    cases hq
    rw [h6] at hb
    cases hb
    rw [h13]
    omega
  · cases hb
    omega
  · obtain ⟨b, hb, hs⟩ := hS.slots j s hj
    exact ⟨b, (h4 _ (Array.getElem?_eq_some_iff.mp hb).1).trans hb, hs⟩
  · by_cases e : i = d
    · subst e
      rw [h6] at hb
      cases hb
      exact h9
    · rw [hdead i b hi e hb] at hl
      cases hl

/-- `St.grow` with `FileFilled`. -/
theorem St.grow_filled {v w : List Aeneas.Std.U8} {q' : Ptr} {j : Nat} {p0 : Option Ptr} {n0 : Option U64}
    (hS : St (FileFilled par m n q v) m.blocks.size fr M) (hn : fr.length = n)
    (hj : fr[j]? = some (bstrS p0 n0)) (hL : Loose fr) (hm : ParentsIn m)
    (hG : TaGrown M M' (.obj (m.blocks.size + j) 0) q)
    (hB : TaBstr M' (.obj (m.blocks.size + j) 0) q' w) (hF : TaFits M' q' w.length)
    (hQ : TaFresh M q q') (hK : KinStep par (m.blocks.size + n) M M') :
    St (FileFilled par m n q' w) m.blocks.size
      (fr.set j (bstrS (some q') (some (UInt.ofNat 64 w.length)))) M' := by
  have h := (hS.filling_of hn).grow hn hj hL hm hG hB hF hQ hK
  refine h.filled (by simpa using hn) (hK.plain (fun i hi => ?_) hS.world.bare)
  rintro ⟨b, hb, hl⟩
  have hlt := (Array.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b', h1, h2, -⟩ := hG.2.1 i hlt fun hq => by
    have := hS.world.filling.past i hq
    omega
  rw [Array.getElem?_eq_getElem hlt] at hb
  cases hb
  exact ⟨b', h1, h2.trans hl⟩

/-- The state of `load_cookies_from` before its first line: the buffer it
filled is the file's bytes and a NUL. -/
theorem St.cut_file {v : List Aeneas.Std.U8} (hS : St (FileFilled par m n q (v ++ [⟨0⟩])) m.blocks.size fr M)
    (hn : fr.length = n) :
    ∃ d, q = .obj d 0 ∧ St (Cookies.Loaded par m n d v .null []) m.blocks.size fr M := by
  have hB := hS.world.bare
  replace hS := hS.filling_of hn
  rcases hS.world.buf with ⟨-, h⟩ | ⟨⟨d, blk, rfl, hb, -⟩, hr⟩
  · simp at h
  · have hd := (Array.getElem?_eq_some_iff.mp hb).1
    refine ⟨d, rfl, ⟨⟨Nat.le_refl _, hS.world.past d rfl, hd, hS.world.world.old, hr, rfl, fun i b h1 h2 hb hl => ?_⟩,
      hS.slots, fun M1 j f hj _ hW => Cookies.Loaded.modify hW (hn ▸ hj) f⟩⟩
    obtain ⟨g1, g2⟩ := hS.world.world.past i b h1 hb hl
    exact ⟨g1, hB i b h1 hb hl, .inl g2⟩

end

end Equiv

namespace Equiv.Cookies
open Aeneas Aeneas.Std Result rmpv_stream

/-- `"Loading cookie file: %s\n"`. -/
def kLoading : Slice U8 := (Array.make 24#usize [
  76#u8, 111#u8, 97#u8, 100#u8, 105#u8, 110#u8, 103#u8, 32#u8, 99#u8, 111#u8, 111#u8, 107#u8,
  105#u8, 101#u8, 32#u8, 102#u8, 105#u8, 108#u8, 101#u8, 58#u8, 32#u8, 37#u8, 115#u8, 10#u8]).to_slice

/-- `"Error reading\n"`. -/
def kUnread : Slice U8 := (Array.make 14#usize [
  69#u8, 114#u8, 114#u8, 111#u8, 114#u8, 32#u8, 114#u8, 101#u8, 97#u8, 100#u8, 105#u8, 110#u8,
  103#u8, 10#u8]).to_slice

/-- The flags the port reads the file with. -/
def fileFlags : Achates.I32 := ⟨BitVec.ofNat 32 68⟩

/-- The port once the file is read, or not. -/
def cutFile {H : Type} (inst : host.Host H) (log : msg.MpLog) (x : Option Text × H) :
    Result (alloc.vec.Vec Cookie × H) :=
  match x with
  | (none, h2) => Aeneas.Std.bind (inst.mp_msg h2 log (Equiv.i32 5) kUnread (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice)
      fun h3 => ok (alloc.vec.Vec.new Cookie, h3)
  | (some t, h2) => Aeneas.Std.bind (cookies.load_cookies_from_data_loop (alloc.vec.Vec.deref t) 0#usize (alloc.vec.Vec.new Cookie))
      fun v => ok (v, h2)

theorem cut_none {H : Type} (inst : host.Host H) (log : msg.MpLog) (h2 : H) :
    cutFile inst log (none, h2) = Aeneas.Std.bind (inst.mp_msg h2 log (Equiv.i32 5) kUnread
      (Aeneas.Std.Array.empty rmpv_misc.cprintf.CArg).to_slice) fun h3 =>
        ok (alloc.vec.Vec.new Cookie, h3) := rfl

theorem cut_some {H : Type} (inst : host.Host H) (log : msg.MpLog) (h2 : H) (t : Text) :
    cutFile inst log (some t, h2) = Aeneas.Std.bind (cookies.load_cookies_from_data_loop
      (alloc.vec.Vec.deref t) 0#usize (alloc.vec.Vec.new Cookie)) fun v => ok (v, h2) := rfl

theorem flags_eq : Aeneas.Std.bind stream_h.STREAM_LOCAL_FS_ONLY (fun i => Aeneas.Std.bind (lift (~~~ i)) fun i1 =>
    Aeneas.Std.bind stream_h.STREAM_READ_FILE_FLAGS_DEFAULT fun i2 => lift (i2 &&& i1)) = ok (Equiv.i32 fileFlags) := by
  unfold stream_h.STREAM_READ_FILE_FLAGS_DEFAULT stream_h.STREAM_LOCAL_FS_ONLY stream_h.STREAM_ORIGIN_DIRECT
    stream_h.STREAM_READ stream_h.STREAM_LESS_NOISE
  rw [show (1#i32 <<< 5#i32 : Result I32) = ok 32#i32 from rfl, show (1#i32 <<< 2#i32 : Result I32) = ok 4#i32 from rfl,
    show (1#i32 <<< 6#i32 : Result I32) = ok 64#i32 from rfl]
  unfold lift
  simp only [Aeneas.Std.bind_ok]
  exact congrArg ok (by decide)

theorem load_eq {H : Type} (inst : host.Host H) (h : H) (g : global.MpvGlobal) (log : msg.MpLog)
    (s : Slice U8) : cookies.load_cookies_from inst h g log s =
      Aeneas.Std.bind (inst.mp_msg h log (Equiv.i32 5) kLoading
        (Array.make 1#usize [rmpv_misc.cprintf.CArg.Str (some s)]).to_slice) fun h1 =>
      Aeneas.Std.bind (stream.stream_read_file2 inst h1 s (Equiv.i32 fileFlags) g (Equiv.i32 1000000)) (cutFile inst log) := by
  rw [cookies.load_cookies_from.eq_def]
  have hf := flags_eq
  have hm : cookies.MAX_FILE_SIZE = Equiv.i32 1000000 := by
    unfold cookies.MAX_FILE_SIZE
    rfl
  have hv : msg.MSGL_V = Equiv.i32 5 := by
    unfold msg.MSGL_V
    rfl
  rw [hm, hv]
  obtain ⟨i, h1', hf⟩ := Equiv.bind_eq_ok hf
  obtain ⟨i1, h2, hf⟩ := Equiv.bind_eq_ok hf
  obtain ⟨i2, h3, hf⟩ := Equiv.bind_eq_ok hf
  unfold lift
  simp only [Aeneas.Std.bind_ok]
  refine LavfPort.step_congr _ fun h1 => ?_
  have hf' := Result.ok_injective hf
  have h2' := Result.ok_injective h2
  simp only [h1', h3, Aeneas.Std.bind_ok, h2', hf']
  refine LavfPort.step_congr _ fun ⟨data, h2⟩ => ?_
  cases data <;> rfl

/-- The NUL the C side appends to the file's bytes. -/
def kNul : Slice U8 := (Array.make 1#usize [0#u8]).to_slice

theorem nul_region {m : Achates.Mem} {p : Achates.Ptr} {s : Slice U8} (hs : s.val = [])
    (h : Equiv.IsCStr m p s) : Equiv.Region m p kNul.val := by
  unfold Equiv.IsCStr at h
  rw [hs] at h
  exact h

end Equiv.Cookies
