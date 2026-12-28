//! The functions a backend's `open` or `open2` points to
//! (`StreamEquiv/Opening.lean`): each takes the stream just made and the
//! arguments of the open, and all have a statement of one form.

use super::Whole;

/// The steps of an open, and the port's side of one, a line for a step.
const STEPS: (&str, &str) = ("StreamEquiv.OpenSteps", "stream/StreamEquiv/OpenSteps.lean");
const PORT: (&str, &str) = ("StreamEquiv.OpenPort", "stream/StreamEquiv/OpenPort.lean");
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");
const TEXTS: (&str, &str) = ("Equiv.SimTexts", "Equiv/SimTexts.lean");

/// What every open takes.
pub(super) const STREAM: &str = "the stream is the block `stream_create_instance` made (`Newborn`): its \
                      strings, flags and handles are the port's stream's, it has no backend and \
                      no ring yet, a URL without NUL that with 8 bytes more is shorter than 1 MiB, and the static `stream_info` of its backend";
pub(super) const ARGS: &str = "the arguments are a `struct stream_open_args` in another block, whose \
                    members are the port's (`ArgsAt`), `global` with a log that is not NULL";
const NO_LIST: &str = "`special_arg` is not the list of `stream_concat.c`: only its own open is \
                       given one, and the port panics here";

/// `memory://` and `hex://`: the bytes of the URL, or of a `struct bstr` the
/// caller hands over, copied and served.
pub(super) const MEMORY: Whole = Whole {
    ops: "Mem.alloca do let let Ptr.add Mem.load call Mem.storeAgg call let if call pure Ptr.add Mem.load if!= Ptr.add Mem.load Mem.loadAgg Mem.storeAgg Mem.loadAgg call Mem.storeAgg let if!= Mem.loadAgg call set if Ptr.add Mem.load Ext.mp_msg.call return Mem.loadAgg call return Mem.popFrame pure",
    c: &["Ptr", "Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream", "stream_h.StreamOpenArgs"],
    modules: &[STEPS, PORT, LITERALS, TEXTS],
    structs: false,
    adjacency: false,
    named_only: true,
    given: &[],
    shape: SHAPE,
    preconditions: &[STREAM, ARGS, NO_LIST],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (wd : Equiv.StreamGen.World) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init wd K m @P0@ c ip gp v_s) (@P1@ : Achates.Ptr) (v_a : @RR@.stream_h.StreamOpenArgs) (G : List Nat) (h_args : Equiv.StreamGen.ArgsAt wd K G m @P0@ @P1@ v_a) (h_special : ∀ ss, v_a.special_arg ≠ .Concat ss) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = v_a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init wd K G m @P0@ c ip gp v_s r m' y.2.2.1)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ inst h v_s v_a)",
    tactic: include_str!("open_memory_proof.txt"),
};

const EAT: (&str, &str) = ("StreamEquiv.EatStart", "stream/StreamEquiv/EatStart.lean");
const ERRNO: (&str, &str) = ("Equiv.Errno", "Equiv/Errno.lean");

const ENV: &str = "a string of the environment is shorter than 1 MiB: the C model refuses to \
                   allocate 64 MiB or more";

/// `env://`: a copy of a variable of the environment.
pub(super) const ENVIRON: Whole = Whole {
    ops: "Mem.alloca do let let Ptr.add Mem.load call Mem.storeAgg call Mem.loadAgg call let Ext.getenv.call let Talloc.ta_free if!= Ptr.add Mem.load Ptr.add Mem.load Mem.load let if!= Mem.load set else set Ext.mp_msg.call return call call Mem.storeAgg Mem.loadAgg call return Mem.popFrame pure",
    modules: &[EAT, PORT, LITERALS, TEXTS, ERRNO],
    preconditions: &[STREAM, ARGS, ENV],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (wd : Equiv.StreamGen.World) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init wd K m @P0@ c ip gp v_s) (@P1@ : Achates.Ptr) (v_a : @RR@.stream_h.StreamOpenArgs) (G : List Nat) (h_args : Equiv.StreamGen.ArgsAt wd K G m @P0@ @P1@ v_a) (h_getenv_small : Equiv.Host.EnvFits inst.getenv Equiv.allocBound) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = v_a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init wd K G m @P0@ c ip gp v_s r m' y.2.2.1)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ inst h v_s v_a)",
    tactic: include_str!("open_env_proof.txt"),
    ..MEMORY
};

/// The literals of a function with many messages.
const WALKED: (&str, &str) = ("Equiv.StaticWalk", "Equiv/StaticWalk.lean");

pub(super) const NO_NULL: &str = "no object of the world's is named by NULL";

/// A client's protocol (`mpv_stream_cb_add_ro`): the callbacks its open
/// function fills in, and a cancel object where it set a `cancel_fn`.
pub(super) const CLIENT: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let Talloc.ta_alloc_size Talloc.ta_dbg_set_loc call let Ptr.add Mem.store Ptr.add Mem.load call call Mem.storeAgg Mem.loadAgg call let Mem.undefine Mem.undefine Ptr.add Mem.load Ext.mp_streamcb_lookup.call if return Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Mem.load Mem.load Ptr.add Mem.load match | | let if< if!= Ptr.add Mem.load Ext.mp_msg.call return Ptr.add Mem.load let if!= Ptr.add Mem.load set!= if Ptr.add Mem.load Ext.mp_msg.call return Mem.loadAgg Mem.storeAgg Ptr.add Mem.load let if!= Ptr.add Mem.load Mem.load match | | set≥ if Ptr.add let Mem.store Ptr.add let Mem.storeBits pure Ptr.add let Mem.storeBits Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add let Mem.store Ptr.add Mem.load let if!= Ptr.add Mem.load set!= if Ptr.add Ext.mp_cancel_new.call Mem.store Ptr.add Mem.load Ptr.add Mem.load Ext.mp_cancel_set_parent.call Ptr.add Mem.load Ptr.add Mem.load Mem.load Ext.mp_cancel_set_cb.call return Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[
        ("StreamEquiv.CbSteps", "stream/StreamEquiv/CbSteps.lean"),
        ("StreamEquiv.CbPort", "stream/StreamEquiv/CbPort.lean"),
        LITERALS,
    ],
    shape: "a new stream and the outside world with a client's callbacks, a status returned, the \
            stream given back",
    preconditions: &[STREAM, NO_NULL],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (young : Achates.Ptr → Prop) (h_null : ∀ n, ¬ names Achates.Ptr.null n) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ c ip gp v_s) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m @P0@ c ip gp v_s r m' y.2.2)
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ inst h v_s)",
    tactic: include_str!("open_cb_proof.txt"),
    ..MEMORY
};

/// The opens that set no backend.
const PLAIN_OPEN: (&str, &str) = ("StreamEquiv.PlainOpen", "stream/StreamEquiv/PlainOpen.lean");

/// An open that does nothing: the stream has nothing to read.
pub(super) const NOTHING: Whole = Whole {
    ops: "let return",
    c: &["Ptr"],
    rust: &["stream_h.Stream"],
    modules: &[PLAIN_OPEN],
    shape: "a new stream, a status returned, the stream given back",
    preconditions: &[STREAM],
    statement: "(names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ c ip gp v_s) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K [] m @P0@ c ip gp v_s r m' y.2)
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ v_s)",
    tactic: "exact h_new.opens_plain\n",
    ..MEMORY
};

/// An open that names the demuxer, which opens the URL itself.
pub(super) const NAMED: Whole = Whole {
    ops: "let Ptr.add let Mem.store return",
    modules: &[PLAIN_OPEN, WALKED],
    tactic: include_str!("open_named_proof.txt"),
    ..NOTHING
};

/// The range in a `slice://` URL (`parse_slice_range`), which the backend's
/// open parses into the `priv` it has just made: the port returns the two
/// ends with the status.
pub(super) const RANGE: Whole = Whole {
    ops: "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let Ptr.add Mem.load let Ptr.add Mem.load call Mem.storeAgg Mem.undefine Mem.undefine Mem.loadAgg Ext.bstr_split_tok.call let if Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Ptr.add Mem.loadAgg call Mem.store Mem.loadAgg call Mem.loadAgg Mem.storeAgg Mem.undefine Mem.undefine Mem.loadAgg Ext.bstr_split_tok.call let Ptr.add Mem.load if!= Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return let if!= Ptr.add Mem.load set!= if Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Mem.zero Ptr.add Mem.store Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.zero Ptr.add Mem.load call Mem.loadAgg Ext.m_option_parse.call if< return Mem.loadAgg call let if Ptr.add Mem.load call Mem.loadAgg Ptr.add Ext.m_option_parse.call if< return if Ptr.add Mem.load Mem.load SInt.sub if> Ptr.add Mem.load Ptr.add Mem.load Ext.mp_msg.call return Ptr.add Mem.load Mem.load SInt.add Mem.store Ptr.add Mem.load let if!= Ptr.add Mem.load Mem.load set< if Ptr.add Mem.load Ptr.add Mem.load Mem.load Ptr.add Mem.load Ext.mp_msg.call return return Mem.popFrame pure",
    c: &["Ptr"],
    rust: &["host.Host H", "H", "stream_h.Stream"],
    modules: &[
        ("StreamEquiv.RangeSteps", "stream/StreamEquiv/RangeSteps.lean"),
        WALKED,
    ],
    shape: "a stream with its backend's record and the outside world, a status returned, two \
            numbers returned with it by the port and stored in the record by C",
    preconditions: &[
        "the stream is an allocation of its own that no backend has finished opening, and its \
         `priv` is an allocation of 24 bytes under it, whose two numbers are 0 (`Backed`)",
        "the stream's strings are in blocks the open only reads, and the URL is shorter than \
         512 KiB",
    ],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (names : Achates.Ptr → Aeneas.Std.U64 → Prop) (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (keys : Achates.Ptr → Option @RR@.aes.AvAes → Prop) (K : Nat → Prop) (m : Achates.Mem) (@P0@ q : Nat) (inner : Achates.Ptr) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_s : Equiv.StreamGen.Backed @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ q 24 [Equiv.valC 0 (0 : Achates.I64), Equiv.valC 8 (0 : Achates.I64), Equiv.valC 16 inner] c ip gp v_s) :
    Equiv.Equal (fun r m' y => y.1.1 = Equiv.i32 r ∧ ∃ (s e : Achates.I64) (p : Achates.Ptr) (w : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8),
        y.2.2 = Equiv.StreamGen.withPath v_s w ∧ (r = 1 → y.1.2 = (Equiv.i64 s, Equiv.i64 e)) ∧
        Equiv.StreamGen.BackedLeft @CR@.Statics.init ⟨names, cbs, keys⟩ K m @P0@ q 24 [Equiv.valC 0 s, Equiv.valC 8 e, Equiv.valC 16 inner] { c with path := p } ip gp m' y.2.2)
      (fun fuel => @C@ fuel (.obj @P0@ 0)) m
      (@R@ inst h v_s)",
    tactic: include_str!("range_proof.txt"),
    ..MEMORY
};

const SHAPE: &str = "a new stream and the arguments of its open and the outside world, a status \
                     returned, stream and arguments given back";
