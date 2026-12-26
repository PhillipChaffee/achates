//! A keystream made in a local, block by block from a counter, and xored
//! into the caller's buffer (`Equiv/SimCtr.lean`).

use super::Whole;

/// The steps, and the contract of the block cipher.
const STEPS: (&str, &str) = ("Equiv.SimCtr", "Equiv/SimCtr.lean");
const CIPHER: (&str, &str) = ("Equiv.Aes", "Equiv/Aes.lean");

/// AES in counter mode over the caller's buffer, a local of 4096 bytes at a
/// time: C has the cipher's state behind a pointer, the port has it as a
/// value.
pub(super) const APPLY: Whole = Whole {
    ops: "Mem.alloca do let let let let Mem.undefine Ptr.add Mem.loadBytes call let Ptr.add \
          Ptr.add Mem.loadBytes call let UInt.div let UInt.rem let loop break-if> SInt.sub let \
          if> SInt.sub set else set let SInt.add SInt.add SInt.sub SInt.div let let loop \
          break-if< once let SInt.mul Ptr.add call Mem.storeBytes SInt.mul SInt.add Ptr.add call \
          Mem.storeBytes let SInt.add set Ptr.add Mem.load Ext.av_aes_crypt.call let loop \
          break-if< once Ptr.add Mem.load SInt.add Ptr.add Mem.load let Mem.store let SInt.add \
          set Ptr.add set SInt.sub set let set let set pure Mem.popFrame pure",
    c: &["Ptr", "U64", "Ptr", "I32"],
    rust: &[
        "stream_aes_ctr.Priv",
        "Std.U64",
        "Slice Std.U8",
        "Std.I32",
    ],
    modules: &[CIPHER, STEPS],
    structs: false,
    adjacency: false,
    shape: "struct pointer, writable bytes and scalar arguments, no result, bytes given back",
    preconditions: &[
        "the struct's `aes` is the state that `av_aes_init` made of the port's key (`ciphers`), and \
         its 16 bytes at `iv` are the port's",
        "the buffer holds the port's bytes, may be written, and is apart from the struct's 32 \
         bytes",
        "`len` is at most the length of the port's buffer",
    ],
    statement: "(ciphers : Achates.Ptr → @RR@.aes.AvAes → Prop) (m : Achates.Mem) (@P0@ : Achates.Ptr) (v_p : @RR@.stream_aes_ctr.Priv) (a : Achates.Ptr) (key : @RR@.aes.AvAes) (h_p_aes : v_p.aes = some key) (h_a : Equiv.FieldIs m @P0@ 8 Achates.Ptr a) (h_key : ciphers a key) (iv : Achates.Ptr) (h_iv_at : (Achates.Ptr.add @P0@ 1 16).run m = .ok (iv, m)) (h_iv : Equiv.Region m iv v_p.iv.val) (@P1@ : Achates.U64) (@P2@ : Achates.Ptr) (s_data : Aeneas.Std.Slice Aeneas.Std.U8) (h_data : Equiv.Region m @P2@ s_data.val) (h_data_rw : Equiv.Host.Writable m @P2@ s_data.length 1) (h_data_apart : Equiv.ApartAt @P0@ 32 @P2@ s_data.length) (@P3@ : Achates.I32) (h_len : Achates.SInt.toInt @P3@ ≤ (s_data.length : Int)) :
    Equiv.Equal (fun _ m' y => Equiv.UnchangedIn m m' [(@P2@, s_data.length)] ∧ y.length = s_data.length ∧ Equiv.Region m' @P2@ y.val)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ v_p (Equiv.u64 @P1@) s_data (Equiv.i32 @P3@))",
    tactic: include_str!("ctr_proof.txt"),
};
