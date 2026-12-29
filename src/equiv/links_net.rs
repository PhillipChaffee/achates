//! The contracts of the calls into libavformat that open a context
//! (`Equiv/AvioOpen.lean`), change the one they are given
//! (`Equiv/Avio.lean`, `Equiv/AvioSeek.lean`), or read and set its options
//! (`Equiv/AvOpt.lean`): more of [`super::HOST`]. The other contracts say that a callee writes
//! nothing but the buffers it is handed; a theorem takes these only where
//! its frame names the context ([`super::Linker::with_whole`]).

use super::{HostCall, HostContract};

/// The module that defines them, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Avio", "Equiv/Avio.lean");

/// The module of the calls that open a context and walk and end a
/// dictionary, and its file.
pub(crate) const OPEN_MODULE: (&str, &str) = ("Equiv.AvioOpen", "Equiv/AvioOpen.lean");

pub(crate) const CALLS: &[HostCall] = &[
    HostCall {
        c: "avio_write",
        contracts: &[HostContract {
            def: "Equiv.Host.avioWrite",
            method: "avio_write",
            args: "",
            words: "for a `size` from 0 to the length of the port's buffer, given its first `size` bytes, \
                    returns whenever the world's `avio_write` returns for the context the pointer \
                    and the port's handle name (`names`), and writes no byte of the model's \
                    memory but the context's own 208",
        }],
        named: true,
    },
    HostCall {
        c: "avio_flush",
        contracts: &[HostContract {
            def: "Equiv.Host.avioFlush",
            method: "avio_flush",
            args: "inst.avio_error",
            words: "returns whenever the world's `avio_flush` returns for the context the pointer \
                    and the port's handle name (`names`), writes no byte of the model's memory but \
                    the context's own 208, and leaves in its member `error` (an `int` at byte 84) \
                    what the world's `avio_error` gives after the flush",
        }],
        named: true,
    },
    HostCall {
        c: "avio_seek_time",
        contracts: &[HostContract {
            def: "Equiv.Host.avioSeekTime",
            method: "avio_seek_time",
            args: "",
            words: "returns what the world's `avio_seek_time` returns for the context the pointer \
                    and the port's handle name (`names`), and writes no byte of the model's \
                    memory but the context's own 208",
        }],
        named: true,
    },
    HostCall {
        c: "av_opt_get",
        contracts: &[HostContract {
            def: "Equiv.Host.avOptGet",
            method: "av_opt_get",
            args: "",
            words: "with `AV_OPT_SEARCH_CHILDREN`, for the context the pointer and the port's \
                    handle name (`names`): where the world's `av_opt_get` has a text for the \
                    name, returns 0 or more and leaves at the last argument the start of a new \
                    allocation that holds the text and a NUL; where it has none, returns a \
                    negative number; writes no other byte of the model's memory and allocates \
                    nothing else",
        }],
        named: true,
    },
    HostCall {
        c: "av_opt_set",
        contracts: &[HostContract {
            def: "Equiv.Host.avOptSet",
            method: "av_opt_set",
            args: "",
            words: "with `AV_OPT_SEARCH_CHILDREN`, returns what the world's `av_opt_set` returns \
                    for the context the pointer and the port's handle name (`names`), and writes \
                    no byte of the model's memory (the option is the protocol's own)",
        }],
        named: true,
    },
    HostCall {
        c: "avio_open2",
        contracts: &[HostContract {
            def: "Equiv.Host.avioOpen2",
            method: "avio_open2",
            args: "dicts (Achates.Ptr.fn \"Stream.Stream_lavf_c.interrupt_cb\") Live",
            words: "for a URL, a dictionary that stands for the port's options (`dicts`) and an \
                    `AVIOInterruptCB` of `interrupt_cb` and the stream whose `cancel` is the \
                    port's, returns what the world's `avio_open2` returns; where the world opens \
                    a context, leaves at the first argument a pointer to one that the port's \
                    handle names (`names`), in a block the model did not hold before, whose \
                    `av_class` and `seekable` are what the world says of it (`Live`); the options \
                    left are the port's; writes no other byte of the model's memory",
        }],
        named: true,
    },
];
