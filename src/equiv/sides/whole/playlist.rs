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

/// What a theorem asks of the memory.
const HELD: &str = "the memory holds the port's table (`Playlist.Play`): each live number is a live talloc \
     block with the same members, each freed one is a dead block, and each entry is under the list \
     it says it is in";
/// What it asks of the pointers it is given.
const NUMBERS: &str =
    "each pointer to a list or an entry is the block of a number of the table, live or freed";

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
