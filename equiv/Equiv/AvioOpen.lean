import Equiv.AvDict
import Equiv.AvOpt
import Equiv.Dtor
import Equiv.Env

/-!
# Opening an `AVIOContext`

`stream_lavf.c`'s `open_f` opens a URL with `avio_open2`, logs the options
that no part of libavformat took (`mp_avdict_print_unset` walks the
dictionary with `av_dict_get`), and frees the dictionary with
`av_dict_free`. This module holds what the three do.

* `WorldGrew m m'`: a call wrote no block of the model's memory; what it left
  after them is the world's (`WorldBlock`).
* `WorldGrewIn m m' rs`: the same, but for the bytes of the ranges `rs`.
* `Contract.avDictGet`, `Contract.avDictFree`: the walk and the end of a
  dictionary.
* `Host.avioOpen2`: `avio_open2` against the world's.
* `Host.avFreeEither`: `av_free` on a text of the C library's, or on an object of
  FFmpeg's own.
* `Host.AvioAnswers inst Live`: what the world says of a context stays what
  it was when the context was opened, while mpv logs and asks for options.

`docs/research/contract-check/av_dict_check.c` and `avio_open_check.c` check
the C side against FFmpeg.
-/

namespace Equiv
open Achates

/-- `av_free`, in a function that hands it both what `av_opt_get` returned and,
in a stream it opens and frees, a state of a cipher. -/
def Host.avFreeEither (f : Ptr → M Unit) : Prop := Host.avFree f ∧ Host.avFreeText f

/-- From `m` to `m'` every block is as it was, and every live block after
them is memory of the world, in no talloc tree. -/
def WorldGrew (m m' : Mem) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
    (∀ i (hi : i < m.blocks.size), m'.blocks[i]? = some m.blocks[i]) ∧
    ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none

/-- As `WorldGrew`, but for the bytes of the ranges `rs`, which the call may
have written. -/
def WorldGrewIn (m m' : Mem) (rs : List (Ptr × Nat)) : Prop :=
  m.blocks.size ≤ m'.blocks.size ∧
    (∀ i (h : i < m.blocks.size), ∃ blk', m'.blocks[i]? = some blk' ∧
      { blk' with data := m.blocks[i].data } = m.blocks[i] ∧
      blk'.data.size = m.blocks[i].data.size ∧
      ∀ j : Nat, (∀ r ∈ rs, ApartAt (.obj i j) 1 r.1 r.2) → blk'.data[j]? = m.blocks[i].data[j]?) ∧
    ∀ i blk, m.blocks.size ≤ i → m'.blocks[i]? = some blk → blk.live = true →
      WorldBlock blk ∧ blk.parent = none

/-- A call wrote no byte of its caller's but the dictionary's pointer at `p`,
which stands for `d` after it, and may have left memory of the world's own. -/
def DictPutOr (dicts : Ptr → Dict → Prop) (m m' : Mem) (p : Ptr) (d : Dict) : Prop :=
  WorldGrewIn m m' [(p, 8)] ∧ DictAt dicts m' p d

theorem WorldGrew.refl (m : Mem) : WorldGrew m m :=
  ⟨Nat.le_refl _, fun i hi => Array.getElem?_eq_getElem hi, fun i blk hi hb => by
    have := (Array.getElem?_eq_some_iff.mp hb).1
    omega⟩

theorem WorldGrew.same {m m' : Mem} (h : WorldGrew m m') {i : Nat} (hi : i < m.blocks.size) :
    m'.blocks[i]? = m.blocks[i]? := (h.2.1 i hi).trans (Array.getElem?_eq_getElem hi).symm

theorem WorldGrew.trans {m m1 m2 : Mem} (h : WorldGrew m m1) (h' : WorldGrew m1 m2) :
    WorldGrew m m2 := by
  refine ⟨Nat.le_trans h.1 h'.1, fun i hi => (h'.same (Nat.lt_of_lt_of_le hi h.1)).trans (h.2.1 i hi),
    fun i blk hi hb hl => ?_⟩
  by_cases h1 : i < m1.blocks.size
  · exact h.2.2 i blk hi ((h'.same h1).symm.trans hb) hl
  · exact h'.2.2 i blk (by omega) hb hl

theorem WorldGrew.of_unchanged {m m' : Mem} (h : Unchanged m m') : WorldGrew m m' :=
  ⟨h.1, fun i hi => by rw [h.2.1 i hi], fun i blk hi hb hl => by
    obtain ⟨h1, rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    rw [h.2.2 i h1 hi] at hl
    cases hl⟩

namespace Contract

/-- `av_dict_get (dict, "", t, AV_DICT_IGNORE_SUFFIX)`, the walk over a
dictionary that stands for `d`: with NULL for `t` it returns the entry 0,
with the entry `j` the entry `j + 1`, and NULL after the last. `ents q d i p`
says that `p` is the entry `i` of the dictionary at `q`. An entry is a
`{ char *key; char *value; }` whose texts are the port's. The call writes no
block of the model's memory; the entry and its texts may be in blocks the
model did not hold before, the world's. -/
def avDictGet (dicts : Ptr → Dict → Prop) (ents : Ptr → Dict → Nat → Ptr → Prop)
    (f : Ptr → Ptr → Ptr → I32 → M Ptr) : Prop :=
  ∀ (m : Mem) (q : Ptr) (d : Dict) (k : Ptr) (sk : Aeneas.Std.Slice Aeneas.Std.U8) (t : Ptr) (i : Nat),
    dicts q d → IsCStr m k sk → sk.val = [] → (i = 0 ∧ t = .null ∨ ∃ j, i = j + 1 ∧ ents q d j t) →
    ∃ r m', (f q k t 2).run m = .ok (r, m') ∧ WorldGrew m m' ∧
      (d.elems.val.length ≤ i → r = .null) ∧
      ∀ hi : i < d.elems.val.length, r ≠ .null ∧ ents q d i r ∧ ∃ pk pv,
        FieldIs m' r 0 Ptr pk ∧ FieldIs m' r 8 Ptr pv ∧
        IsCStr m' pk (Aeneas.Std.alloc.vec.Vec.deref d.elems.val[i].key) ∧
        IsCStr m' pv (Aeneas.Std.alloc.vec.Vec.deref d.elems.val[i].value)

/-- `av_dict_free (pm)`: it ends the dictionary, whose entries are
libavutil's own, sets the pointer at `pm` to NULL and writes nothing else. -/
def avDictFree (dicts : Ptr → Dict → Prop) (f : Ptr → M Unit) : Prop :=
  ∀ (m : Mem) (p : Ptr) (d : Dict), DictAt dicts m p d →
    ∃ m', (f p).run m = .ok ((), m') ∧ UnchangedIn m m' [(p, 8)] ∧ FieldIs m' p 0 Ptr .null

end Contract

namespace Host

/-- `avio_open2 (pp, url, flags, cb, dp)` against the world's, for the C
string `url`, the `AVIOInterruptCB` at `cb` whose `callback` is `icb`
(`interrupt_cb` of `stream_lavf.c`) and whose `opaque` is a `struct stream`
whose `cancel` is the port's, and the dictionary at `dp`: the same result,
and the options that are left are the port's. Where the world opened a
context the result is 0 or more, and `*pp` is a pointer to it, the start of a
block the model did not hold before, whose members
`av_class` (byte 0) and `seekable` (an `int` at byte 144) are what the world
says (`Live`); where not the result is negative. The call writes no block of
the model's memory but the 8 bytes at `pp` and those at `dp`; the context is
the world's. -/
def avioOpen2 {H : Type} (dicts : Ptr → Dict → Prop) (icb : Ptr)
    (Live : H → rmpv_stream.avio.AvioContext → Bool → I32 → Prop)
    (names : Ptr → Aeneas.Std.U64 → Prop) (f : Ptr → Ptr → I32 → Ptr → Ptr → M I32)
    (g : H → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.I32 → rmpv_stream.cancel.Cancel → Dict →
      Aeneas.Std.Result ((Aeneas.Std.I32 × Option rmpv_stream.avio.AvioContext) × H × Dict)) : Prop :=
  ∀ (m : Mem) (h : H) (pp url : Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (flags : I32) (cb st c : Ptr)
    (vc : rmpv_stream.cancel.Cancel) (dp : Ptr) (d : Dict), Writable m pp 8 8 → IsCStr m url s →
    FieldIs m cb 0 Ptr icb → FieldIs m cb 8 Ptr st → FieldIs m st 168 Ptr c → Named names c vc.ptr →
    DictAt dicts m dp d → OtherBlock pp dp →
    Equal (fun r m' y => y.1.1 = i32 r ∧ WorldGrewIn m m' [(pp, 8), (dp, 8)] ∧ DictAt dicts m' dp y.2.2 ∧
        match y.1.2 with
        | none => SInt.toInt r < 0
        | some k => 0 ≤ SInt.toInt r ∧ ∃ i cls sk, m.blocks.size ≤ i ∧ FieldIs m' pp 0 Ptr (.obj i 0) ∧
            names (.obj i 0) k.id ∧ FieldIs m' (.obj i 0) 0 Ptr cls ∧ FieldIs m' (.obj i 0) 144 I32 sk ∧
            Live y.2.1 k (cls != .null) sk)
      (fun _ => f pp url flags cb dp) m (g h s (i32 flags) vc d)

/-- The world's answers about a context `k` that is open (`Live h k c s`: in
the state `h` it has an `av_class` if `c`, and its member `seekable` is `s`):
the two questions are answered so, and neither they, nor `mp_msg`, nor
`av_opt_get` changes them. libavformat sets the two members when it opens the
context, and nothing between there and the end of `open_f` writes them. -/
structure AvioAnswers {H : Type} (inst : rmpv_stream.host.Host H)
    (Live : H → rmpv_stream.avio.AvioContext → Bool → I32 → Prop) : Prop where
  has : ∀ {h k c s}, Live h k c s → ∃ h', inst.avio_has_av_class h k = .ok (c, h') ∧ Live h' k c s
  seekable : ∀ {h k c s}, Live h k c s → ∃ h', inst.avio_seekable h k = .ok (i32 s, h')
  msg : ∀ {h k c s lg l t a h'}, Live h k c s → inst.mp_msg h lg l t a = .ok h' → Live h' k c s
  opt : ∀ {h k c s n o h'}, Live h k c s → inst.av_opt_get h k n = .ok (o, h') → Live h' k c s

end Host
end Equiv
