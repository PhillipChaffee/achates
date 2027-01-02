//! `struct mp_rect`, four `int`s read and written in place
//! (`common/common.c`, `CommonEquiv/Rect.lean`).

use super::{Whole, tags};

const STEPS: (&str, &str) = ("CommonEquiv.RectSteps", "common/CommonEquiv/RectSteps.lean");
const TURN: (&str, &str) = ("CommonEquiv.RectTurn", "common/CommonEquiv/RectTurn.lean");
const CUT: (&str, &str) = ("CommonEquiv.RectCut", "common/CommonEquiv/RectCut.lean");

/// Four members, each the larger or the smaller of two, then two tests.
pub(super) const INTERSECTION: Whole = Whole {
    ops: "let let Mem.load Mem.load let if> Mem.load set else Mem.load set Mem.store Ptr.add \
          Ptr.add Mem.load Ptr.add Mem.load let if> Ptr.add Mem.load set else Ptr.add Mem.load set \
          Mem.store Ptr.add Ptr.add Mem.load Ptr.add Mem.load let if> Ptr.add Mem.load set else \
          Ptr.add Mem.load set Mem.store Ptr.add Ptr.add Mem.load Ptr.add Mem.load let if> Ptr.add \
          Mem.load set else Ptr.add Mem.load set Mem.store Ptr.add Mem.load Mem.load let if> \
          Ptr.add Mem.load Ptr.add Mem.load set> return",
    c: &["Ptr", "Ptr"],
    rust: &["common.MpRect", "common.MpRect"],
    modules: &[STEPS],
    shape: "two struct pointer arguments, bool result, the first struct given back",
    preconditions: &["the two structs share no byte"],
    statement: "(m : Achates.Mem) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.common.MpRect) (h_@P0@ : Equiv.Rect.At m @P0@ v_@P0@) (@P1@ : Achates.Ptr) (v_@P1@ : @RR@.common.MpRect) (h_@P1@ : Equiv.Rect.At m @P1@ v_@P1@) (h_apart : Equiv.ApartAt @P0@ 16 @P1@ 16) :
    Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(@P0@, 16)] ∧ Equiv.Rect.At m' @P0@ y.2 ∧ y.1 = r)
      (fun fuel => @C@ fuel @P0@ @P1@) m
      (@R@ v_@P0@ v_@P1@)",
    tactic: include_str!("rect_intersection_proof.txt"),
    ..tags::SET
};

/// Two pairs of members swapped, all four copied through a local, and each
/// pair taken from a width where it is the wrong way round.
pub(super) const ROTATE: Whole = Whole {
    ops: "Mem.alloca do let let let let SInt.rem set if≥ SInt.sub set loop once Ptr.add Mem.load \
          let Ptr.add Mem.load Mem.store Mem.store break-if!= loop once Ptr.add Mem.load let \
          Ptr.add Ptr.add Mem.load Mem.store Ptr.add Mem.store break-if!= if== Mem.undefine \
          Ptr.add Mem.load Mem.store Mem.load Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store \
          Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg Mem.storeAgg Ptr.add Mem.load Mem.load \
          if< Mem.load SInt.sub Mem.store Ptr.add Ptr.add Mem.load SInt.sub Mem.store Ptr.add \
          Mem.load Ptr.add Mem.load if< Ptr.add Ptr.add Mem.load SInt.sub Mem.store Ptr.add \
          Ptr.add Mem.load SInt.sub Mem.store pure Mem.popFrame pure",
    c: &["Ptr", "I32", "I32", "I32"],
    rust: &["common.MpRect", "Std.I32", "Std.I32", "Std.I32"],
    modules: &[TURN],
    shape: "struct pointer and scalar arguments, no result, struct given back",
    preconditions: &["the four members of the struct have values"],
    statement: "(m : Achates.Mem) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.common.MpRect) (h_@P0@ : Equiv.Rect.At m @P0@ v_@P0@) (@P1@ : Achates.I32) (@P2@ : Achates.I32) (@P3@ : Achates.I32) :
    Equiv.Equal (fun _ m' y => Equiv.UnchangedIn m m' [(@P0@, 16)] ∧ Equiv.Rect.At m' @P0@ y)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ v_@P0@ (Equiv.i32 @P1@) (Equiv.i32 @P2@) (Equiv.i32 @P3@))",
    tactic: include_str!("rect_rotate_proof.txt"),
    ..tags::SET
};

/// Up to four rectangles, each built in a local and copied to the next place
/// of the caller's array.
pub(super) const SUBTRACT: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let let Mem.loadAgg \
          Mem.storeAgg call if return let Ptr.add Mem.load Ptr.add Mem.load if< let SInt.add set \
          Ptr.add Mem.undefine Mem.load Mem.store Ptr.add Mem.load Ptr.add Mem.store Ptr.add \
          Mem.load Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg Mem.storeAgg \
          Mem.load Mem.load if< let SInt.add set Ptr.add Mem.undefine Mem.load Mem.store Ptr.add \
          Mem.load Ptr.add Mem.store Mem.load Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store \
          Mem.loadAgg Mem.storeAgg Ptr.add Mem.load Ptr.add Mem.load if> let SInt.add set Ptr.add \
          Mem.undefine Ptr.add Mem.load Mem.store Ptr.add Mem.load Ptr.add Mem.store Ptr.add \
          Mem.load Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg Mem.storeAgg \
          Ptr.add Mem.load Ptr.add Mem.load if> let SInt.add set Ptr.add Mem.undefine Mem.load \
          Mem.store Ptr.add Mem.load Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store Ptr.add \
          Mem.load Ptr.add Mem.store Mem.loadAgg Mem.storeAgg return Mem.popFrame pure",
    c: &["Ptr", "Ptr", "Ptr"],
    rust: &["common.MpRect", "common.MpRect", "Array common.MpRect 4#usize"],
    modules: &[CUT],
    shape: "three struct pointer arguments, scalar result, an array of structs given back",
    preconditions: &[
        "the array's four places share no byte with the first struct",
        "the first `r` rectangles are compared, `r` being the result: C does not write the others, \
         and the port leaves them as they were (`Rect.Pieces`)",
    ],
    statement: "(m : Achates.Mem) (@P0@ : Achates.Ptr) (v_@P0@ : @RR@.common.MpRect) (h_@P0@ : Equiv.Rect.At m @P0@ v_@P0@) (@P1@ : Achates.Ptr) (v_@P1@ : @RR@.common.MpRect) (h_@P1@ : Equiv.Rect.At m @P1@ v_@P1@) (b : Nat) (o : Int) (v_res : Aeneas.Std.Array @RR@.common.MpRect 4#usize) (h_res : b < m.blocks.size) (h_apart : Equiv.ApartAt @P0@ 16 (.obj b o) 64) :
    Equiv.Equal (fun r m' y => Equiv.Rect.Pieces m m' b o v_res r y)
      (fun fuel => @C@ fuel @P0@ @P1@ (.obj b o)) m
      (@R@ v_@P0@ v_@P1@ v_res)",
    tactic: include_str!("rect_subtract_proof.txt"),
    ..tags::SET
};
