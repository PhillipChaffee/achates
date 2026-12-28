//! `common/av_common.c`'s functions that keep an `AVDictionary`
//! (`Equiv/AvDict.lean`).

use super::{LITERALS, Whole};

/// What stands for a dictionary, and `av_dict_set`'s contract.
pub(super) const DICT: (&str, &str) = ("Equiv.AvDict", "Equiv/AvDict.lean");
/// The steps of a walk over an array of texts.
pub(super) const TEXTS: (&str, &str) = ("Equiv.SimDict", "Equiv/SimDict.lean");

/// The pairs of a NULL-terminated array of `char *`, each set in a
/// dictionary.
pub(super) const SET_AVDICT: Whole = Whole {
    ops: "let let let loop let if!= SInt.mul Ptr.add Mem.load set!= break-if once SInt.mul \
          SInt.add Ptr.add Mem.load SInt.mul SInt.add Ptr.add Mem.load Ext.av_dict_set.call pure \
          let SInt.add set pure",
    c: &["Ptr", "Ptr"],
    rust: &["av_common.AvDictionary", "Slice (alloc.vec.Vec Std.U8)"],
    modules: &[DICT, TEXTS],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "pointer to a dictionary and an array of strings, no result, dictionary given back",
    preconditions: &[
        "the pointer to the dictionary is 8 writable bytes that hold what stands for the port's \
         entries (`DictAt`)",
        "the array is NULL and the port's list is empty, or it holds a pointer to each of the \
         port's strings and then NULL; the array and the strings are in other blocks than the \
         pointer to the dictionary",
        "the list has an even number of strings, each without a NUL",
    ],
    statement: "(dicts : Achates.Ptr → Equiv.Dict → Prop) (m : Achates.Mem) (@P0@ @P1@ : Achates.Ptr) (v_@P0@ : @RR@.av_common.AvDictionary) (s_@P1@ : Aeneas.Std.Slice (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (h_@P0@ : Equiv.DictAt dicts m @P0@ v_@P0@) (h_@P1@ : Equiv.StrsIn (fun i => ∀ o, @P0@ ≠ .obj i o) m @P1@ s_@P1@.val) (h_@P1@_even : s_@P1@.val.length % 2 = 0) :
    Equiv.Equal (fun _ m' y => Equiv.DictPut dicts m m' @P0@ y)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ v_@P0@ s_@P1@)",
    tactic: include_str!("av_set_proof.txt"),
};

/// The walk over a dictionary, and the port's.
const UNSET: (&str, &str) = ("Equiv.OpenLavf", "Equiv/OpenLavf.lean");

/// A message for each entry of a dictionary, which `av_dict_get` walks.
pub(super) const PRINT_UNSET: Whole = Whole {
    ops: "let let let let loop Ext.av_dict_get.call set break-if!= Mem.load Ptr.add Mem.load \
          Ext.mp_msg.call pure",
    c: &["Ptr", "I32", "Ptr"],
    rust: &[
        "host.Host H",
        "H",
        "msg.MpLog",
        "Std.I32",
        "av_common.AvDictionary",
    ],
    modules: &[UNSET, LITERALS],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "pointer the outside world keeps, a level and a dictionary, no result",
    preconditions: &["the dictionary stands for the port's entries (`dicts`)"],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (dicts : Achates.Ptr → Equiv.Dict → Prop) (ents : Achates.Ptr → Equiv.Dict → Nat → Achates.Ptr → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (@P0@ : Achates.Ptr) (v_log : @RR@.msg.MpLog) (@P1@ : Achates.I32) (@P2@ : Achates.Ptr) (v_dict : @RR@.av_common.AvDictionary) (h_@P2@ : dicts @P2@ v_dict) :
    Equiv.Equal (fun _ m' _ => Equiv.WorldGrew m m')
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@) m
      (@R@ inst h v_log (Equiv.i32 @P1@) v_dict)",
    tactic: include_str!("av_unset_proof.txt"),
};
