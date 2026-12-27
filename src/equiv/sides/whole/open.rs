//! The functions a backend's `open` or `open2` points to
//! (`StreamEquiv/Opening.lean`): each takes the stream just made and the
//! arguments of the open, and all have one statement ([`STATEMENT`]).

use super::Whole;

/// The steps of an open, and the port's side of one, a line for a step.
const STEPS: (&str, &str) = ("StreamEquiv.OpenSteps", "stream/StreamEquiv/OpenSteps.lean");
const PORT: (&str, &str) = ("StreamEquiv.OpenPort", "stream/StreamEquiv/OpenPort.lean");
const LITERALS: (&str, &str) = ("Equiv.StaticOnce", "Equiv/StaticOnce.lean");
const TEXTS: (&str, &str) = ("Equiv.SimTexts", "Equiv/SimTexts.lean");

/// What every open takes.
const STREAM: &str = "the stream is the block `stream_create_instance` made (`Newborn`): its \
                      strings, flags and handles are the port's stream's, it has no backend and \
                      no ring yet, and its URL is shorter than 1 MiB";
const ARGS: &str = "the arguments are a `struct stream_open_args` in another block, whose \
                    members are the port's (`ArgsAt`)";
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
    shape: SHAPE,
    preconditions: &[STREAM, ARGS, NO_LIST],
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (wd : Equiv.StreamGen.World) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init wd K m @P0@ c ip gp v_s) (@P1@ : Achates.Ptr) (v_a : @RR@.stream_h.StreamOpenArgs) (h_args : Equiv.StreamGen.ArgsAt wd K m @P0@ @P1@ v_a) (h_special : ∀ ss, v_a.special_arg ≠ .Concat ss) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = v_a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init wd K m @P0@ c ip gp v_s r m' y.2.2.1)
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
    statement: "(H : Type) (inst : @RR@.host.Host H) (h : H) (wd : Equiv.StreamGen.World) (K : Nat → Prop) (m : Achates.Mem) (@P0@ : Nat) (c : Equiv.StreamGen.CStream) (ip gp : Achates.Ptr) (v_s : @RR@.stream_h.Stream) (h_new : Equiv.StreamGen.Newborn @CR@.Statics.init wd K m @P0@ c ip gp v_s) (@P1@ : Achates.Ptr) (v_a : @RR@.stream_h.StreamOpenArgs) (h_args : Equiv.StreamGen.ArgsAt wd K m @P0@ @P1@ v_a) (h_getenv_small : Equiv.Host.EnvFits inst.getenv Equiv.allocBound) :
    Equiv.Equal (fun r m' y => y.1 = Equiv.i32 r ∧ y.2.2.2 = v_a ∧ Equiv.StreamGen.OpenLeft @CR@.Statics.init wd K m @P0@ c ip gp v_s r m' y.2.2.1)
      (fun fuel => @C@ fuel (.obj @P0@ 0) @P1@) m
      (@R@ inst h v_s v_a)",
    tactic: include_str!("open_env_proof.txt"),
    ..MEMORY
};

const SHAPE: &str = "a new stream and the arguments of its open and the outside world, a status \
                     returned, stream and arguments given back";
