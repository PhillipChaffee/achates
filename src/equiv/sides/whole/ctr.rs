//! A keystream made in a local, block by block from a counter, and xored
//! into the caller's buffer (`Equiv/SimCtr.lean`).

use super::{LITERALS, Whole};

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
    named_only: false,
    given: &[],
    shape: "struct pointer, writable bytes and scalar arguments, no result, bytes given back",
    preconditions: &[
        "the struct's `aes` is the state that `av_aes_init` made of the port's key (`ciphers`), and \
         its 16 bytes at `iv` are the port's",
        "the first `len` bytes of the buffer are the port's, may be written, and are apart from \
         the struct's 32 bytes",
        "`len` is at most the length of the port's buffer",
    ],
    statement: "(ciphers : Achates.Ptr → @RR@.aes.AvAes → Prop) (m : Achates.Mem) (@P0@ : Achates.Ptr) (v_p : @RR@.stream_aes_ctr.Priv) (a : Achates.Ptr) (key : @RR@.aes.AvAes) (h_p_aes : v_p.aes = some key) (h_a : Equiv.FieldIs m @P0@ 8 Achates.Ptr a) (h_key : ciphers a key) (iv : Achates.Ptr) (h_iv_at : (Achates.Ptr.add @P0@ 1 16).run m = .ok (iv, m)) (h_iv : Equiv.Region m iv v_p.iv.val) (@P1@ : Achates.U64) (@P2@ : Achates.Ptr) (s_data : Aeneas.Std.Slice Aeneas.Std.U8) (@P3@ : Achates.I32) (h_data : Equiv.Region m @P2@ (s_data.val.take (Achates.SInt.toInt @P3@).toNat)) (h_data_rw : Equiv.Host.Writable m @P2@ (Achates.SInt.toInt @P3@).toNat 1) (h_data_apart : Equiv.ApartAt @P0@ 32 @P2@ (Achates.SInt.toInt @P3@).toNat) (h_len : Achates.SInt.toInt @P3@ ≤ (s_data.length : Int)) :
    Equiv.Equal (fun _ m' y => Equiv.UnchangedIn m m' [(@P2@, (Achates.SInt.toInt @P3@).toNat)] ∧ y.length = s_data.length ∧ Equiv.Region m' @P2@ (y.val.take (Achates.SInt.toInt @P3@).toNat) ∧ y.val.drop (Achates.SInt.toInt @P3@).toNat = s_data.val.drop (Achates.SInt.toInt @P3@).toNat)
      (fun fuel => @C@ fuel @P0@ @P1@ @P2@ @P3@) m
      (@R@ v_p (Equiv.u64 @P1@) s_data (Equiv.i32 @P3@))",
    tactic: include_str!("ctr_proof.txt"),
};

/// What the callees made and the function keeps, the stores into the
/// caller's structs, the port's side, and the block of a copied string.
const KEPT: (&str, &str) = ("StreamEquiv.KeptBare", "stream/StreamEquiv/KeptBare.lean");
const PORT: (&str, &str) = ("Equiv.CtrPort", "Equiv/CtrPort.lean");
/// A text the port cuts out of another is no longer than it.
const LENGTHS: (&str, &str) = ("StreamEquiv.SlicePort", "stream/StreamEquiv/SlicePort.lean");
const NEW_BLOCK: (&str, &str) = ("Equiv.TreeKey", "Equiv/TreeKey.lean");
/// The steps of the callee that fills an allocation with what it decodes.
const OR_NULL: (&str, &str) = ("Equiv.OrNull", "Equiv/OrNull.lean");
const FILLED: (&str, &str) = ("Equiv.FillTactic", "Equiv/FillTactic.lean");

/// The key and the counter block in a stream's URL, decoded from hex: the
/// cipher's state, the counter and the inner URL stored into the stream
/// and its `priv`.
pub(super) const PARSE_URL: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let Ptr.add Mem.load let Mem.undefine \
          Mem.undefine Ptr.add Mem.load call Ext.bstr_split_tok.call let if Ptr.add Mem.load \
          set!= if Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Mem.undefine \
          Mem.undefine Mem.loadAgg Ext.bstr_split_tok.call Ptr.add Mem.load let if!= Ptr.add \
          Mem.load set!= let if Ptr.add Mem.load set!= let if Mem.loadAgg call set if Ptr.add \
          Mem.load Ptr.add Mem.load Ext.mp_msg.call return Ptr.add Mem.load SInt.mul let if!= \
          Mem.loadAgg call set if Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return \
          Ptr.add Ext.av_aes_alloc.call Mem.store Ptr.add Mem.load let if!= Ptr.add Mem.load \
          Mem.load Ptr.add Mem.load Ext.av_aes_init.call set< if return Ptr.add Mem.load \
          Libc.memcpy Ptr.add Mem.loadAgg call Mem.store return Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[CIPHER, KEPT, LENGTHS, PORT, LITERALS, NEW_BLOCK, OR_NULL, FILLED],
    structs: false,
    adjacency: false,
    named_only: false,
    given: &[],
    shape: "struct pointer and the outside world, scalar result, struct given back",
    preconditions: &[
        "the `struct stream` is a talloc allocation on `stream_aes_ctr.c`'s backend, with its \
         `priv` in a block of its own that is no static object; the `path` member and the 24 \
         bytes of `priv` at `aes` and `iv` may be written",
        "`path` and `url` hold the port's strings, the path's in another block than `priv`; the \
         path is shorter than 1 MiB, the bound of every string that is copied here",
        "every block's talloc parent is a block (`ParentsIn`)",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (blank : Achates.Ptr → Prop) (ciphers : Achates.Ptr → @RR@.aes.AvAes → Prop) (m : Achates.Mem) (h_statics : Equiv.StaticsReady @CR@.Statics.init m) (h_parents : Equiv.ParentsIn m) (@P0@ pb : Nat) (v_stream : @RR@.stream_h.Stream) (p : @RR@.stream_aes_ctr.Priv) (h_backend : v_stream.priv_ = .AesCtr p) (h_stream : Equiv.TallocParent m (.obj @P0@ 0)) (h_priv : Equiv.FieldIs m (.obj @P0@ 0) 80 Achates.Ptr (.obj pb 0)) (h_priv_rw : Equiv.AccessOk m pb 8 24 8 true) (h_priv_heap : Equiv.NotStatic @CR@.Statics.init (.obj pb 0)) (h_priv_stream : pb ≠ @P0@) (h_path_rw : Equiv.AccessOk m @P0@ 96 8 8 true) (path url log : Achates.Ptr) (h_path_at : Equiv.FieldIs m (.obj @P0@ 0) 96 Achates.Ptr path) (h_path : Equiv.IsCStr m path v_stream.path.slice) (h_path_priv : Equiv.OtherBlock (.obj pb 0) path) (h_path_small : v_stream.path.length < Equiv.allocBound) (h_url_at : Equiv.FieldIs m (.obj @P0@ 0) 88 Achates.Ptr url) (h_url : Equiv.IsCStr m url v_stream.url.slice) (h_log : Equiv.FieldIs m (.obj @P0@ 0) 152 Achates.Ptr log) :
    Equiv.Equal (fun r m' y => y.1 = (Equiv.i32 r) ∧ Equiv.NoDtorFrom m.blocks.size m' ∧
        ((y.1 = 0#i32 ∧ Equiv.Grown m m' (.obj @P0@ 0) ∧ y.2.2 = v_stream) ∨
          (y.1 = 1#i32 ∧ Equiv.GrownIn m m' (.obj @P0@ 0) [(.obj @P0@ 96, 8), (.obj pb 8, 24)] ∧
            ∃ a key p' path' q, y.2.2 = Equiv.CtrPort.opened v_stream p' path' ∧ p'.inner = p.inner ∧
              p'.aes = some key ∧ ciphers a key ∧ (∀ b o, a ≠ .obj b o) ∧ path'.val.length ≤ v_stream.path.val.length ∧ Equiv.FieldIs m' (.obj pb 0) 8 Achates.Ptr a ∧
              Equiv.Region m' (.obj pb 16) p'.iv.val ∧
              Equiv.FieldIs m' (.obj @P0@ 0) 96 Achates.Ptr q ∧ Equiv.IsCStr m' q path'.slice ∧
              Equiv.Tree.NewBlk m q)))
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ inst h v_stream)",
    tactic: include_str!("ctr_url_proof.txt"),
};
