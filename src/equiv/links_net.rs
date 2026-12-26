//! The contracts of the calls into libavformat that change the context
//! they are given, or that read and set its options (`Equiv/Avio.lean`):
//! more of [`super::HOST`]. The other contracts say that a callee writes
//! nothing but the buffers it is handed; a theorem takes these only where
//! its frame names the context ([`super::Linker::with_net`]).

use super::{HostCall, HostContract};

/// The module that defines them, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Avio", "Equiv/Avio.lean");

pub(crate) const CALLS: &[HostCall] = &[
    HostCall {
        c: "avio_write",
        contracts: &[HostContract {
            def: "Equiv.Host.avioWrite",
            method: "avio_write",
            args: "",
            words: "for a `size` from 0 to the length of the port's buffer, given its bytes, \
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
];
