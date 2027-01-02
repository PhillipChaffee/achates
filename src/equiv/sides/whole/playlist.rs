//! `common/playlist.c`: playlists and entries that point to each other, which
//! the port keeps in a table by number (`CommonEquiv/Playlist.lean`).

use super::{Whole, tags};

/// The relation of the blocks with the table, and its readers.
const READ: (&str, &str) = (
    "CommonEquiv.PlaylistRead",
    "common/CommonEquiv/PlaylistRead.lean",
);
/// C's comparisons of pointers and its assertions.
const SAME: (&str, &str) = (
    "CommonEquiv.PlaylistSame",
    "common/CommonEquiv/PlaylistSame.lean",
);
/// The string literals of the assertions.
const STRINGS: (&str, &str) = ("CommonEquiv.Strings", "common/CommonEquiv/Strings.lean");
/// What a writer leaves.
const WRITE: (&str, &str) = (
    "CommonEquiv.PlaylistWrite",
    "common/CommonEquiv/PlaylistWrite.lean",
);
/// New blocks, and arrays that grow.
const GROW: (&str, &str) = (
    "CommonEquiv.PlaylistGrow",
    "common/CommonEquiv/PlaylistGrow.lean",
);

/// Copies of strings, and the calls a walk of a list makes.
const WALK: (&str, &str) = (
    "CommonEquiv.PlaylistWalk",
    "common/CommonEquiv/PlaylistWalk.lean",
);

/// An entry taken out of its list, and freed.
const FREE: (&str, &str) = (
    "CommonEquiv.PlaylistFree",
    "common/CommonEquiv/PlaylistFree.lean",
);
/// The static objects after a change of the table, for the assertions of a
/// callee.
const STATICS: (&str, &str) = (
    "CommonEquiv.PlaylistStatics",
    "common/CommonEquiv/PlaylistStatics.lean",
);

/// What a removal leaves, for the functions that remove in a loop.
const CLEAR: (&str, &str) = (
    "CommonEquiv.PlaylistClear",
    "common/CommonEquiv/PlaylistClear.lean",
);

/// The random numbers, and two entries that change places.
const SHUFFLE: (&str, &str) = (
    "CommonEquiv.PlaylistShuffle",
    "common/CommonEquiv/PlaylistShuffle.lean",
);

/// The entries of a list sorted.
const SORT: (&str, &str) = (
    "CommonEquiv.PlaylistSort",
    "common/CommonEquiv/PlaylistSort.lean",
);

/// The entries of a list handed to another.
const TRANSFER: (&str, &str) = (
    "CommonEquiv.PlaylistTransfer",
    "common/CommonEquiv/PlaylistTransfer.lean",
);

/// What a theorem asks of the memory.
const HELD: &str = "the memory holds the port's table (`Playlist.Play`): each live number is a live talloc \
     block with the same members, each freed one is a dead block, and each entry is under the list \
     it says it is in";
/// The same inside a function, where an entry may not be under its list yet.
const HELD_P: &str = "the memory holds the port's table (`Playlist.Table`), each entry under a list or none, which \
     the theorem takes as it is";
/// What it asks of the pointers it is given.
const NUMBERS: &str =
    "each pointer to a list or an entry is the block of a number of the table, live or freed";
/// What it asks of an array of parameters that the caller gives.
const ARGS: &str = "the parameters given are an array of as many as the count says, in memory that the call \
     does not write, and each string is shorter than 1 MiB";

/// The entry at a place of the list, or NULL.
pub(super) const FROM_INDEX: Whole = Whole {
    ops: "let let let if≥ Ptr.add Mem.load set< let if Mem.load Ptr.add Mem.load set else set \
          return",
    c: &["Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Std.I32"],
    modules: &[READ],
    shape: "list pointer and index arguments, entry pointer or NULL result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (i : Achates.I32) :
    Equiv.Equal (fun r m' y => m' = m ∧ r = N.entP y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) i) m
      (@R@ w pl (Equiv.i32 i))",
    tactic: include_str!("playlist_from_index_proof.txt"),
    ..tags::SET
};

/// One member of each entry of the list written.
pub(super) const STREAM_FLAGS: Whole = Whole {
    ops: "let let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add Mem.load Ptr.add \
          Mem.store let SInt.add set pure",
    c: &["Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Std.I32"],
    modules: &[WRITE],
    shape: "list pointer and integer arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (f : Achates.I32) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Entries w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) f) m
      (@R@ w pl (Equiv.i32 f))",
    tactic: include_str!("playlist_stream_flags_proof.txt"),
    ..tags::SET
};

/// Two strings copied, and the pair put at the end of an array that grows when it is full.
pub(super) const ADD_PARAM: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca do let Mem.storeAgg Mem.storeAgg Mem.loadAgg call \
          Mem.storeAgg Mem.loadAgg call Ptr.add Mem.storeAgg loop once loop once Ptr.add Mem.load \
          let Ptr.add Mem.load Talloc.ta_get_size UInt.div if≥ loop once Ptr.add Ptr.add Mem.load \
          Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
          Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Ptr.add Mem.load Ptr.add Mem.load \
          Ptr.add Mem.loadAgg Mem.storeAgg Ptr.add Mem.load SInt.add Mem.store break-if!= pure \
          Mem.popFrame pure",
    c: &["Ptr", "Agg", "Agg"],
    rust: &["playlist.Playlists", "playlist.EntryPtr", "Slice Std.U8", "Slice Std.U8"],
    modules: &[GROW],
    shape: "entry pointer and two bstr arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the entry has fewer than 2^20 - 1 parameters, and the two strings are shorter than 1 MiB",
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (e : @RR@.playlist.EntryPtr) (h_e : e.id.val < w.entries.val.length) (h_params : ∀ x, w.entries.val[e.id.val]? = some (some x) → x.params.val.length + 1 < Equiv.allocBound) (c_name : Achates.Agg) (s_name : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_name : Equiv.IsBstr m c_name s_name) (h_name_small : s_name.length < Equiv.allocBound) (c_value : Achates.Agg) (s_value : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_value : Equiv.IsBstr m c_value s_value) (h_value_small : s_value.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (fun r => r = .ent e.id.val ∨ r = .par e.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.ent e.id.val) 0) c_name c_value) m
      (@R@ w e s_name s_value)",
    tactic: include_str!("playlist_add_param_proof.txt"),
    ..tags::SET
};

/// How many entries the list has.
pub(super) const COUNT: Whole = Whole {
    ops: "let Ptr.add Mem.load return",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[READ],
    shape: "list pointer argument, integer result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun r m' y => m' = m ∧ Equiv.i32 r = y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_count_proof.txt"),
    ..tags::SET
};

/// The place of an entry that may be NULL or in another list, or -1.
pub(super) const TO_INDEX: Whole = Whole {
    ops: "let let let if!= Mem.load Ptr.ne set if return Ptr.add Mem.load return",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Option playlist.EntryPtr"],
    modules: &[SAME],
    adjacency: true,
    shape: "list pointer and entry pointer arguments, integer result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (e : Option @RR@.playlist.EntryPtr) (h_e : ∀ x, e = some x → x.id.val < w.entries.val.length) :
    Equiv.Equal (fun r m' y => m' = m ∧ Equiv.i32 r = y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) (N.entP e)) m
      (@R@ w pl e)",
    tactic: include_str!("playlist_to_index_proof.txt"),
    ..tags::SET
};

/// The first entry, or NULL.
pub(super) const FIRST: Whole = Whole {
    ops: "let Ptr.add Mem.load let if!= Mem.load Ptr.add Mem.load set else set return",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[SAME],
    shape: "list pointer argument, entry pointer or NULL result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun r m' y => m' = m ∧ r = N.entP y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_first_proof.txt"),
    ..tags::SET
};

/// The last entry, or NULL.
pub(super) const LAST: Whole = Whole {
    ops: "let Ptr.add Mem.load let if!= Mem.load Ptr.add Mem.load SInt.sub Ptr.add Mem.load set \
          else set return",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[SAME],
    shape: "list pointer argument, entry pointer or NULL result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun r m' y => m' = m ∧ r = N.entP y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_last_proof.txt"),
    ..tags::SET
};

/// The entry before or after one, by its place in the list it is in.
pub(super) const REL: Whole = Whole {
    ops: "let let let if== set else Libc.«__assert_fail» set Mem.load if!= return Mem.load Ptr.add \
          Mem.load SInt.add call return",
    c: &["Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.EntryPtr", "Std.I32"],
    modules: &[SAME, STRINGS],
    shape: "entry pointer and integer arguments, entry pointer or NULL result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (e : @RR@.playlist.EntryPtr) (h_e : e.id.val < w.entries.val.length) (d : Achates.I32) :
    Equiv.Equal (fun r m' y => m' = m ∧ r = N.entP y)
      (fun fuel => @C@ fuel (.obj (N.ent e.id.val) 0) d) m
      (@R@ w e (Equiv.i32 d))",
    tactic: include_str!("playlist_rel_proof.txt"),
    ..tags::SET
};

/// The entry to play after the current one, or before it.
pub(super) const NEXT: Whole = Whole {
    ops: "let let let if== set else Libc.«__assert_fail» set Ptr.add Mem.load let if!= Ptr.add \
          Mem.load set!= if< Ptr.add Mem.load SInt.sub call return else Ptr.add Mem.load let if!= \
          Ptr.add Mem.load set if> call return else Ptr.add Mem.load if!= return Ptr.add Mem.load \
          Mem.load Ptr.eq let if set else Libc.«__assert_fail» set if< Ptr.add Mem.load call \
          return Ptr.add Mem.load let if!= Ptr.add Mem.load set else Ptr.add Mem.load call set \
          return",
    c: &["Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Std.I32"],
    modules: &[SAME, STRINGS],
    adjacency: true,
    shape: "list pointer and integer arguments, entry pointer or NULL result",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (d : Achates.I32) :
    Equiv.Equal (fun r m' y => m' = m ∧ r = N.entP y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) d) m
      (@R@ w pl (Equiv.i32 d))",
    tactic: include_str!("playlist_next_proof.txt"),
    ..tags::SET
};

/// Two entries compared by the place each had before the shuffle, else by the one it has.
pub(super) const CMP: Whole = Whole {
    ops: "let let Mem.load let Mem.load let Ptr.add Mem.load let if≥ Ptr.add Mem.load Ptr.add \
          Mem.load set!= if Ptr.add Mem.load Ptr.add Mem.load let if== set else Ptr.add Mem.load \
          Ptr.add Mem.load set> return Ptr.add Mem.load Ptr.add Mem.load let if== set else Ptr.add \
          Mem.load Ptr.add Mem.load set> return",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.EntryPtr", "playlist.EntryPtr"],
    modules: &[SAME],
    shape: "two pointers to entry pointers, integer result",
    preconditions: &[
        HELD,
        NUMBERS,
        "each argument points to a pointer to an entry",
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (a b : Achates.Ptr) (x y : @RR@.playlist.EntryPtr) (h_x : x.id.val < w.entries.val.length) (h_y : y.id.val < w.entries.val.length) (h_a : (Achates.Mem.load Achates.Ptr a).run m = .ok (.obj (N.ent x.id.val) 0, m)) (h_b : (Achates.Mem.load Achates.Ptr b).run m = .ok (.obj (N.ent y.id.val) 0, m)) :
    Equiv.Equal (fun r m' y => m' = m ∧ Equiv.i32 r = y)
      (fun fuel => @C@ fuel a b) m
      (@R@ w x y)",
    tactic: include_str!("playlist_cmp_proof.txt"),
    ..tags::SET
};

/// The place of each entry of a part of the list written in it.
pub(super) const INDEXES: Whole = Whole {
    ops: "let let let let set let if< Ptr.add Mem.load set else Ptr.add Mem.load let if> Ptr.add \
          Mem.load set else set set set let loop break-if< once Mem.load Ptr.add Mem.load Ptr.add \
          Mem.store let SInt.add set pure",
    c: &["Ptr", "I32", "I32"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Std.I32", "Std.I32"],
    modules: &[WRITE],
    shape: "list pointer and two integer arguments, no result, table given back",
    preconditions: &[
        HELD_P,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (P : Nat → Option Nat) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Table N P Equiv.Playlist.noHole m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (s e : Achates.I32) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.DoneP (Equiv.Playlist.Entries w pl.id.val) N P m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) s e) m
      (@R@ w pl (Equiv.i32 s) (Equiv.i32 e))",
    tactic: include_str!("playlist_indexes_proof.txt"),
    ..tags::SET
};

/// The entry whose file is the playlist itself made the current one.
pub(super) const SET_CURRENT: Whole = Whole {
    ops: "let Ptr.add Mem.load if!= return let loop Ptr.add Mem.load break-if< let once Mem.load \
          Ptr.add Mem.load Ptr.add Mem.load let if!= Mem.load Ptr.add Mem.load Ptr.add Mem.load \
          Mem.load Ptr.add Mem.load Ptr.add Mem.load Libc.strcmp set!= if Ptr.add Mem.load Ptr.add \
          Mem.load Mem.store set break break-if SInt.add set pure",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[WRITE],
    shape: "list pointer argument, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (fun r => r = .lst pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_set_current_proof.txt"),
    ..tags::SET
};

/// A copy of a path that each entry of the list then points to.
pub(super) const PATH: Whole = Whole {
    ops: "let let Talloc.ta_xstrdup let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add \
          Mem.load let Ptr.add Mem.store let SInt.add set pure",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Slice Std.U8"],
    modules: &[WALK],
    shape: "list pointer and C string arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the path is a C string shorter than 1 MiB",
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (path : Achates.Ptr) (s : Aeneas.Std.Slice Aeneas.Std.U8) (h_path : Equiv.IsCStr m path s) (h_small : s.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Entries w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) path) m
      (@R@ w pl s)",
    tactic: include_str!("playlist_path_proof.txt"),
    ..tags::SET
};

/// Each of an array of parameters added to an entry.
pub(super) const ADD_PARAMS: Whole = Whole {
    ops: "let let let let loop break-if< once Ptr.add Mem.loadAgg Ptr.add Ptr.add Mem.loadAgg call \
          let SInt.add set pure",
    c: &["Ptr", "Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.EntryPtr", "Slice playlist.PlaylistParam"],
    modules: &[WALK],
    shape: "entry pointer, array and count arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        ARGS,
        "the entry has fewer than 2^20 parameters after the call",
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (e : @RR@.playlist.EntryPtr) (h_e : e.id.val < w.entries.val.length) (p : Achates.Ptr) (ps : Aeneas.Std.Slice @RR@.playlist.PlaylistParam) (n : Achates.I32) (h_n : n.toInt = ps.length) (h_p : Equiv.Playlist.ArgAt N (fun r => r = .ent e.id.val ∨ r = .par e.id.val) m p ps.val) (h_short : ∀ x ∈ ps.val, x.name.val.length < Equiv.allocBound ∧ x.value.val.length < Equiv.allocBound) (h_params : ∀ x, w.entries.val[e.id.val]? = some (some x) → x.params.val.length + ps.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (fun r => r = .ent e.id.val ∨ r = .par e.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.ent e.id.val) 0) p n) m
      (@R@ w e ps)",
    tactic: include_str!("playlist_add_params_proof.txt"),
    ..tags::SET
};

/// The parameters of each entry of the list replaced.
pub(super) const SET_PARAMS: Whole = Whole {
    ops: "let let let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add Mem.load Ptr.add \
          let Mem.store Mem.load Ptr.add Mem.load call let SInt.add set pure",
    c: &["Ptr", "Ptr", "I32"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Slice playlist.PlaylistParam"],
    modules: &[WALK],
    shape: "list pointer, array and count arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        ARGS,
        "the parameters are fewer than 2^20",
    ],
    statement: "(m : Achates.Mem) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (p : Achates.Ptr) (ps : Aeneas.Std.Slice @RR@.playlist.PlaylistParam) (n : Achates.I32) (h_n : n.toInt = ps.length) (h_p : Equiv.Playlist.ArgAt N (Equiv.Playlist.Params w pl.id.val) m p ps.val) (h_short : ∀ x ∈ ps.val, x.name.val.length < Equiv.allocBound ∧ x.value.val.length < Equiv.allocBound) (h_params : ps.length < Equiv.allocBound) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Params w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) p n) m
      (@R@ w pl ps)",
    tactic: include_str!("playlist_set_params_proof.txt"),
    ..tags::SET
};

/// One reference less, and the entry freed with the last.
pub(super) const UNREF: Whole = Whole {
    ops: "let Ptr.add Mem.load SInt.sub Mem.store Ptr.add Mem.load if< Mem.load let if!= set else \
          Libc.«__assert_fail» set Talloc.ta_free pure",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.EntryPtr"],
    modules: &[FREE, STRINGS],
    shape: "entry pointer argument, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (e : @RR@.playlist.EntryPtr) (h_e : e.id.val < w.entries.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.ofEnt e.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.ent e.id.val) 0)) m
      (@R@ w e)",
    tactic: include_str!("playlist_unref_proof.txt"),
    ..tags::SET
};

/// An entry taken out of the list, and freed unless it is reserved.
pub(super) const REMOVE: Whole = Whole {
    ops: "let let let if!= Mem.load Ptr.eq set let if set else Libc.«__assert_fail» set Ptr.add \
          Mem.load Ptr.eq if Ptr.add call Mem.store Ptr.add let Mem.store loop once Ptr.add \
          Mem.load let Ptr.add Mem.load let if< set else Libc.«__assert_fail» set Mem.load Ptr.add \
          Mem.load Ptr.add Ptr.add Ptr.add Mem.load Libc.memmove Ptr.add Mem.load SInt.sub \
          Mem.store break-if!= Ptr.add Mem.load call let Mem.store Ptr.add let Mem.store \
          Talloc.ta_set_parent Ptr.add let Mem.storeBits call pure",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "playlist.EntryPtr"],
    modules: &[STATICS, STRINGS],
    adjacency: true,
    shape: "list pointer and entry pointer arguments, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (e : @RR@.playlist.EntryPtr) (h_e : e.id.val < w.entries.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Out w pl.id.val e.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) (.obj (N.ent e.id.val) 0)) m
      (@R@ w pl e)",
    tactic: include_str!("playlist_remove_proof.txt"),
    ..tags::SET
};

/// Each entry removed from the end on, and the marks and the directory of the list reset.
pub(super) const CLEAR_LIST: Whole = Whole {
    ops: "let Ptr.add Mem.load SInt.sub let loop break-if≥ once Mem.load Ptr.add Mem.load call let \
          SInt.sub set Ptr.add Mem.load let if!= set else Libc.«__assert_fail» set Ptr.add let \
          Mem.store Ptr.add let Mem.store Ptr.add let Mem.store loop once Ptr.add Mem.load \
          Talloc.ta_free Ptr.add let Mem.store break-if!= pure",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[CLEAR, STRINGS],
    adjacency: true,
    shape: "list pointer argument, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Whole w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_clear_list_proof.txt"),
    ..tags::SET
};

/// Each entry but the current one removed from the end on, and two marks of the list reset.
pub(super) const CLEAR_OTHERS: Whole = Whole {
    ops: "let Ptr.add Mem.load SInt.sub let loop break-if≥ once Mem.load Ptr.add Mem.load Ptr.add \
          Mem.load Ptr.ne if Mem.load Ptr.add Mem.load call let SInt.sub set Ptr.add let Mem.store \
          Ptr.add let Mem.store pure",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[CLEAR, STRINGS],
    adjacency: true,
    shape: "list pointer argument, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Whole w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_clear_others_proof.txt"),
    ..tags::SET
};

/// All entries of a list put at a place of another.
pub(super) const TRANSFER_TO: Whole = Whole {
    ops: "let let let Ptr.ne let if set else Libc.«__assert_fail» set call let Ptr.add Mem.load \
          let loop once let Ptr.add Mem.load let if≤ set else Libc.«__assert_fail» set let loop \
          once Ptr.add Mem.load let Mem.load Talloc.ta_get_size UInt.div if≥ loop once Mem.load \
          Talloc.ta_calc_prealloc_elems Talloc.ta_calc_array_size Talloc.ta_xrealloc_size \
          Talloc.ta_dbg_set_loc Mem.store break-if!= break-if!= Mem.load Ptr.add Ptr.add Mem.load \
          Ptr.add Ptr.add Mem.load Libc.memmove Ptr.add Mem.load let Mem.store break-if!= let loop \
          break-if< once Mem.load Ptr.add Mem.load let Mem.store Ptr.add SInt.add Mem.store \
          Ptr.add Ptr.add Mem.load let Mem.store Mem.store Mem.load Ptr.add Mem.load Ptr.add \
          Mem.store Talloc.ta_steal_ Ptr.add Mem.load Talloc.ta_steal_ pure let SInt.add set \
          SInt.add call Ptr.add let Mem.store Ptr.add Ptr.add Mem.load Mem.store Ptr.add Ptr.add \
          Mem.load Mem.store let if!= Ptr.add Mem.load set else set return",
    c: &["Ptr", "I32", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "Std.I32", "playlist.PlaylistPtr"],
    modules: &[TRANSFER, STRINGS],
    adjacency: true,
    shape: "list pointer, int and list pointer arguments, int64_t result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the two lists have fewer than 2^20 entries together: a longer array is an allocation the \
         C model does not run",
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (src : @RR@.playlist.PlaylistPtr) (h_src : src.id.val < w.lists.val.length) (d : Achates.I32) (h_count : ∀ l ls, w.lists.val[pl.id.val]? = some (some l) → w.lists.val[src.id.val]? = some (some ls) → l.entries.val.length + ls.entries.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.i64 r = y.1 ∧ Equiv.Playlist.HandedOver N m w pl.id.val src.id.val m' y.2)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) d (.obj (N.lst src.id.val) 0)) m
      (@R@ w pl (Equiv.i32 d) src)",
    tactic: include_str!("playlist_transfer_to_proof.txt"),
    ..tags::SET
};

/// All entries of a list put after the current one of another.
pub(super) const TRANSFER_AT: Whole = Whole {
    ops: "let let Ptr.add Mem.load let Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load \
          SInt.add set Ptr.add Mem.load if SInt.add set let if≥ set else Libc.«__assert_fail» set \
          Ptr.add Mem.load let if≤ set else Libc.«__assert_fail» set call return",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "playlist.PlaylistPtr"],
    modules: &[TRANSFER, STRINGS],
    adjacency: true,
    shape: "two list pointer arguments, int64_t result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the two lists have fewer than 2^20 entries together: a longer array is an allocation the \
         C model does not run",
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (src : @RR@.playlist.PlaylistPtr) (h_src : src.id.val < w.lists.val.length) (h_count : ∀ l ls, w.lists.val[pl.id.val]? = some (some l) → w.lists.val[src.id.val]? = some (some ls) → l.entries.val.length + ls.entries.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.i64 r = y.1 ∧ Equiv.Playlist.HandedOver N m w pl.id.val src.id.val m' y.2)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) (.obj (N.lst src.id.val) 0)) m
      (@R@ w pl src)",
    tactic: include_str!("playlist_transfer_at_proof.txt"),
    ..tags::SET
};

/// All entries of a list put at the end of another.
pub(super) const APPEND_LIST: Whole = Whole {
    ops: "let let Ptr.add Mem.load call return",
    c: &["Ptr", "Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr", "playlist.PlaylistPtr"],
    modules: &[TRANSFER, STRINGS],
    adjacency: true,
    shape: "two list pointer arguments, int64_t result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the two lists have fewer than 2^20 entries together: a longer array is an allocation the \
         C model does not run",
    ],
    statement: "[Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (src : @RR@.playlist.PlaylistPtr) (h_src : src.id.val < w.lists.val.length) (h_count : ∀ l ls, w.lists.val[pl.id.val]? = some (some l) → w.lists.val[src.id.val]? = some (some ls) → l.entries.val.length + ls.entries.val.length < Equiv.allocBound) :
    Equiv.Equal (fun r m' y => Equiv.i64 r = y.1 ∧ Equiv.Playlist.HandedOver N m w pl.id.val src.id.val m' y.2)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0) (.obj (N.lst src.id.val) 0)) m
      (@R@ w pl src)",
    tactic: include_str!("playlist_append_list_proof.txt"),
    ..tags::SET
};

/// The entries of the list put in a random order, each with the place it had.
pub(super) const RANDOM_ORDER: Whole = Whole {
    ops: "Mem.alloca do let let loop Ptr.add Mem.load break-if< once Mem.load Ptr.add Mem.load \
          Ptr.add Mem.store let SInt.add set Ext.mp_rand_seed.call Mem.storeAgg let loop Ptr.add \
          Mem.load SInt.sub break-if< once Ptr.add Mem.load call let loop once Mem.load Ptr.add \
          Mem.load let Mem.load Ptr.add Mem.load Ptr.add Mem.load Mem.store Mem.load Ptr.add \
          Mem.store break-if!= let SInt.add set call pure Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["rmpv_misc.host.Host H", "H", "playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[SHUFFLE, STRINGS],
    named_only: true,
    shape: "list pointer argument and the outside world, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
        "the system has random bytes",
        "the call of the port comes back: nothing bounds how many random numbers it refuses",
    ],
    statement: "(H : Type) (inst : @RR@.rmpv_misc.host.Host H) (h : H) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) (h_random : ∃ v h', inst.av_random_bytes h = .ok (some v, h')) (h_ends : @R@ inst h w pl ≠ .div) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Shuffled w pl.id.val) N m m' y.2)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ inst h w pl)",
    tactic: include_str!("playlist_shuffle_proof.txt"),
    ..tags::SET
};

/// The entries of the list sorted by the place each had before the shuffle.
pub(super) const ORIGINAL_ORDER: Whole = Whole {
    ops: "let Ptr.add Mem.load if!= Mem.load Ptr.add Mem.load Ext.qsort.call call pure",
    c: &["Ptr"],
    rust: &["playlist.Playlists", "playlist.PlaylistPtr"],
    modules: &[SORT, STRINGS],
    shape: "list pointer argument, no result, table given back",
    preconditions: &[
        HELD,
        NUMBERS,
    ],
    statement: "(m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (N : Equiv.Playlist.Names) (w : @RR@.playlist.Playlists) (h_w : Equiv.Playlist.Play N m w) (pl : @RR@.playlist.PlaylistPtr) (h_pl : pl.id.val < w.lists.val.length) :
    Equiv.Equal (fun _ m' y => Equiv.Playlist.Done (Equiv.Playlist.Shuffled w pl.id.val) N m m' y)
      (fun fuel => @C@ fuel (.obj (N.lst pl.id.val) 0)) m
      (@R@ w pl)",
    tactic: include_str!("playlist_unshuffle_proof.txt"),
    ..tags::SET
};
