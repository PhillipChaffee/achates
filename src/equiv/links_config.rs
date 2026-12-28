//! The contracts of `mp_get_config_group`, one for each option group whose
//! method of the world the port calls (`Equiv/Host.lean`,
//! `Equiv/NetHost.lean`, `Equiv/MadeHost.lean`).

use super::{CONFIG_MADE, HostContract, REFERENCES_MADE};

/// The module that defines those of the network's options, with the path a
/// user gave and the digits of a number, and its file.
pub(crate) const NET_MODULE: (&str, &str) = ("Equiv.NetHost", "Equiv/NetHost.lean");

pub(super) const CONTRACTS: &[HostContract] = &[
    HostContract {
        def: CONFIG_MADE,
        method: "get_stream_opts",
        args: "{c_root}.Statics.g_stream_conf",
        words: "for `stream_conf` and the global the pointer and the port's `MpvGlobal` \
                name (`names`), keeps every block of the model's memory makes one \
                talloc allocation, under `ta_parent`, which it returns and which holds the world's \
                `buffer_size` (64 bits at byte 0) and `load_unsafe_playlists` (a `bool` \
                at byte 8)",
    },
    HostContract {
        def: REFERENCES_MADE,
        method: "get_access_references",
        args: "{c_root}.Statics.x_demux_conf",
        words: "for `demux_conf` and the global the pointer and the port's `MpvGlobal` \
                name (`names`), keeps every block of the model's memory makes one \
                talloc allocation, under `ta_parent`, which it returns and which holds the world's \
                `access_references` (a `bool` at byte 72)",
    },
    HostContract {
        def: "Equiv.Host.configMetaCp",
        method: "get_meta_cp",
        args: "{c_root}.Statics.x_demux_conf",
        words: "for `demux_conf` and the global the pointer and the port's `MpvGlobal` \
                name (`names`), keeps every block of the model's memory and returns a new \
                talloc allocation under `ta_parent` whose `meta_cp` (a `char *` at byte \
                152) points to the world's bytes and a NUL, in an allocation that ends \
                with it",
    },
    HostContract {
        def: "Equiv.Host.configNetwork",
        method: "get_network_opts",
        args: "{c_root}.Statics.g_mp_network_conf",
        words: "for `mp_network_conf` and the global the pointer and the port's `MpvGlobal` name \
                (`names`), keeps every block of the model's memory and returns a new talloc \
                allocation under `ta_parent` that holds the world's network options \
                (`NetOptsAt`: each at its byte, a `double` as its bits, a text as a C string or \
                NULL, the header lines as an array that ends in NULL), whose texts are in new \
                allocations",
    },
    HostContract {
        def: "Equiv.Host.configAvopts",
        method: "get_stream_lavf_avopts",
        args: "{c_root}.Statics.g_stream_lavf_conf",
        words: "for `stream_lavf_conf` and the global the pointer and the port's `MpvGlobal` name \
                (`names`), keeps every block of the model's memory and returns a new talloc \
                allocation under `ta_parent` whose `avopts` (a `char **` at byte 0) is NULL or \
                an array of the world's strings, an even number of them, that ends in NULL",
    },
];
