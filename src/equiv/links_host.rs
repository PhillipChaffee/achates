//! The contracts of the functions the port calls through its outside world
//! (the trait `Host`), one entry for a C function ([`HOST`]).

/// A function outside the selection that the port calls through its
/// outside world (the trait `Host`, `host.Host` in Lean): the contracts
/// that relate the C callee to the world's methods, in
/// `Equiv/Host.lean`. A theorem takes them only when its Rust side takes
/// the world; each contract holds for every state of the world.
pub(crate) struct HostCall {
    pub(crate) c: &'static str,
    /// The contracts, one for each method of the world the port calls for
    /// the C callee: a C function the port splits by its arguments
    /// (`lseek` with `SEEK_SET` and with `SEEK_END`) has one for each.
    pub(crate) contracts: &'static [HostContract],
    /// The contract takes the world's names for its objects (`names`): a
    /// C pointer and the port's number name the same object.
    pub(crate) named: bool,
}

/// One contract of a [`HostCall`].
pub(crate) struct HostContract {
    /// Its definition.
    pub(crate) def: &'static str,
    /// The method of the world it relates the C callee to.
    pub(crate) method: &'static str,
    /// What the definition takes before the world's names: terms of the
    /// emitted C, with `{c_root}` for its namespace (the option group's
    /// static object, `{c_root}.Statics.g_stream_conf`).
    pub(crate) args: &'static str,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The contract of `getenv` (`Equiv/Env.lean`), which a theorem that
/// takes it imports.
pub(crate) const GETENV: &str = "Equiv.Host.getenvWorld";

/// The contract of a list of names the world gives
/// (`Equiv/StrList.lean`), which a theorem that takes it imports.
pub(crate) const STR_LIST: &str = "Equiv.Host.strList";

/// What [`STR_LIST`] claims, in words.
const STR_LIST_WORDS: &str = "returns a new talloc array under NULL that holds the names the \
                              world's method of the same name returns, in its order, as C \
                              strings with no NUL byte inside, each an allocation under the \
                              array, and then NULL; there are fewer than 4096, each shorter \
                              than 4096 bytes; it leaves nothing else it made, and changes no \
                              block of the model's memory it did not make";

/// The contracts of `av_random_bytes` and of mpv's raw clock
/// (`Equiv/Entropy.lean`), which a theorem that takes them imports.
pub(crate) const RANDOM_BYTES: &str = "Equiv.Host.randomBytes";
pub(crate) const RAW_TIME: &str = "Equiv.Host.rawTime";

/// The contracts of what an open asks of the world (`Equiv/OpenHost.lean`),
/// which a theorem that takes them imports.
pub(crate) const CB_LOOKUP: &str = "Equiv.Host.streamCbLookup";
pub(crate) const CANCEL_CHILD: &str = "Equiv.Host.cancelNewChild";

/// The contracts of what the open of a file asks of the system
/// (`Equiv/FileHost.lean`), which a theorem that takes them imports.
pub(crate) const OPEN_PATH: &str = "Equiv.Host.openPath";

/// The contracts of the world's objects that end with a stream
/// (`Equiv/MadeHost.lean`), which a theorem that takes them imports.
pub(crate) const CONFIG_MADE: &str = "Equiv.Host.configMade";
pub(crate) const REFERENCES_MADE: &str = "Equiv.Host.referencesMade";
pub(crate) const LOG_MADE: &str = "Equiv.Host.logMade";

/// The binder of the world's names for its objects, which a theorem
/// takes for every naming.
pub(crate) const NAMES_BINDER: &str = "(names : Achates.Ptr → Aeneas.Std.U64 → Prop)";

/// The callees a theorem whose Rust side takes the outside world may take
/// with a contract. Each claims, of the C callee's memory, only what its
/// documentation guarantees: the model has no `errno` and keeps no state
/// of the world (the kernel's, the logger's, `FFmpeg`'s), as the port's
/// world keeps it outside the port's values, so a callee writes no byte
/// of the model's memory but the buffers it is handed.
pub(crate) const HOST: &[HostCall] = &[
    HostCall {
        c: "mp_msg",
        contracts: &[HostContract {
            def: "Equiv.Host.mpMsg",
            method: "mp_msg",
            args: "",
            words: "returns whenever the world's `mp_msg` returns, given the same level, the bytes \
                    of the format and the same arguments (an integer of the same width and value, \
                    a `double`'s bits, a `%s` string's bytes or NULL, a pointer of any value), and \
                    writes no byte of the model's memory; the C logger and the port's are not \
                    related",
        }],
        named: false,
    },
    HostCall {
        c: "mp_cancel_test",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelTest",
            method: "mp_cancel_test",
            args: "",
            words: "answers as the world's `mp_cancel_test` does for the object the pointer and \
                    the port's handle name (both NULL, or `names` relates them), and writes no \
                    byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "fstat",
        contracts: &[HostContract {
            def: "Equiv.Host.fstat",
            method: "fstat",
            args: "",
            words: "returns 0 exactly where the world's `fstat` says it succeeded, writes no byte \
                    of the model's memory but the 144 bytes of the `struct stat` it is handed, \
                    and there, on success, leaves `st_mode` (byte 24) and `st_size` (byte 48) as \
                    the world's `fstat` returns them",
        }],
        named: false,
    },
    HostCall {
        c: "fstatfs",
        contracts: &[HostContract {
            def: "Equiv.Host.fstatfs",
            method: "fstatfs_type",
            args: "",
            words: "returns 0 exactly where the world's `fstatfs_type` says it succeeded, writes \
                    no byte of the model's memory but the 120 bytes of the `struct statfs` it is \
                    handed, and there, on success, leaves `f_type` (byte 0) as the world's \
                    `fstatfs_type` returns it",
        }],
        named: false,
    },
    HostCall {
        c: "mp_cancel_get_fd",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelGetFd",
            method: "mp_cancel_get_fd",
            args: "",
            words: "returns the descriptor the world's `mp_cancel_get_fd` returns for the object \
                    the pointer and the port's handle name (both NULL, or `names` relates them), \
                    and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "mp_cancel_wait",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelWait",
            method: "mp_cancel_wait",
            args: "",
            words: "with a timeout of 0.2 s, answers as the world's `mp_cancel_wait` does with \
                    200 ms for the object the pointer and the port's handle name (both NULL, or \
                    `names` relates them), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "getenv",
        contracts: &[HostContract {
            def: GETENV,
            method: "getenv",
            args: "",
            words: "given a name with no NUL byte, returns NULL exactly where the world's `getenv` \
                    finds no variable, and otherwise a pointer to the world's bytes followed by a \
                    NUL, into no allocation of the program; it changes no block of the model's memory, and the string may be in a \
                    block the model did not hold (the environment), which is then the world's: \
                    no allocation of the program, read-only, with no destructor and no parent",
        }],
        named: false,
    },
    HostCall {
        c: "stat",
        contracts: &[HostContract {
            def: "Equiv.Host.stat",
            method: "stat",
            args: "",
            words: "given a path with no NUL byte, returns 0 exactly where the world's `stat` says \
                    it succeeded, writes no byte of the model's memory but the 144 bytes of the \
                    `struct stat` it is handed, and there, on success, leaves `st_dev` (byte 0), \
                    `st_ino` (byte 8) and `st_mode` (byte 24) as the world's `stat` returns them",
        }],
        named: false,
    },
    HostCall {
        c: "mkdir",
        contracts: &[HostContract {
            def: "Equiv.Host.mkdir",
            method: "mkdir",
            args: "",
            words: "given a path with no NUL byte, returns what the world's `mkdir` returns for the \
                    same mode, and writes no byte of the model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "poll",
        contracts: &[HostContract {
            def: "Equiv.Host.poll",
            method: "poll_in",
            args: "",
            words: "on the two `struct pollfd` `{fd, POLLIN, 0}` and `{c, POLLIN, 0}` that \
                    `stream_file.c`'s `fill_buffer` hands it, with 2 entries where `c` is at \
                    least 0 and 1 otherwise, writes no byte of the model's memory but those 16 \
                    bytes, and sets `POLLIN` in the second one's `revents` exactly where the \
                    world's `poll_in` says `c` is readable",
        }],
        named: false,
    },
    HostCall {
        c: "read",
        contracts: &[HostContract {
            def: "Equiv.Host.read",
            method: "read",
            args: "",
            words: "for a `len` from 0 to the length of the port's buffer, with the `len` bytes \
                    at the pointer writable, returns what the world's `read` returns (the C \
                    `ssize_t` as the `int` the C side keeps), from -1 to `len`; writes no byte of \
                    the model's memory but that many bytes at the pointer, and leaves there the \
                    first that many of the buffer the world gives back, which past them is the \
                    port's buffer as handed (the two read the same bytes from the same world; \
                    of the bytes at the pointer before the call it says nothing)",
        }],
        named: false,
    },
    HostCall {
        c: "write",
        contracts: &[HostContract {
            def: "Equiv.Host.write",
            method: "write",
            args: "",
            words: "for a `len` from 0 to the length of the port's buffer, returns what the \
                    world's `write` returns (the C `ssize_t` as the `int` the C side keeps) on the \
                    same bytes, and writes no byte of the model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "lseek",
        contracts: &[
            HostContract {
                def: "Equiv.Host.lseekSet",
                method: "lseek_set",
                args: "",
                words: "with `SEEK_SET`, returns what the world's `lseek_set` returns, and writes \
                        no byte of the model's memory",
            },
            HostContract {
                def: "Equiv.Host.lseekEnd",
                method: "lseek_end",
                args: "",
                words: "with offset 0 and `SEEK_END`, returns what the world's `lseek_end` \
                        returns, and writes no byte of the model's memory",
            },
        ],
        named: false,
    },
    HostCall {
        c: "close",
        contracts: &[HostContract {
            def: "Equiv.Host.close",
            method: "close",
            args: "",
            words: "returns whenever the world's `close` returns, and writes no byte of the \
                    model's memory; its result, which the C side does not read, is not compared",
        }],
        named: false,
    },
    HostCall {
        c: "avio_size",
        contracts: &[HostContract {
            def: "Equiv.Host.avioSize",
            method: "avio_size",
            args: "",
            words: "returns what the world's `avio_size` returns for the context the pointer and \
                    the port's handle name (`names`), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_seek",
        contracts: &[HostContract {
            def: "Equiv.Host.avioSeek",
            method: "avio_seek",
            args: "",
            words: "with `SEEK_SET`, returns what the world's `avio_seek` returns for the context \
                    the pointer and the port's handle name (`names`), and writes no byte of the \
                    model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_close",
        contracts: &[HostContract {
            def: "Equiv.Host.avioClose",
            method: "avio_close",
            args: "",
            words: "returns what the world's `avio_close` returns for the context the pointer and \
                    the port's handle name (`names`), and writes no byte of the model's memory",
        }],
        named: true,
    },
    HostCall {
        c: "avio_read_partial",
        contracts: &[HostContract {
            def: "Equiv.Host.avioReadPartial",
            method: "avio_read_partial",
            args: "",
            words: "for a `size` from 0 to the length of the port's buffer, with the `size` \
                    bytes at the pointer writable, returns what the world's `avio_read_partial` \
                    returns for the context the pointer and the port's handle name (`names`), at \
                    most `size`; writes no byte of the model's memory but that many bytes at the \
                    pointer, and leaves there the first that many of the buffer the world gives \
                    back, which past them is the port's buffer as handed",
        }],
        named: true,
    },
    HostCall {
        c: "mp_get_config_group",
        contracts: &[
            HostContract {
                def: CONFIG_MADE,
                method: "get_stream_opts",
                args: "{c_root}.Statics.g_stream_conf",
                words: "for `stream_conf` and the global the pointer and the port's `MpvGlobal` \
                        name (`names`), keeps every block of the model's memory and makes one \
                        talloc allocation, under `ta_parent`, which it returns and which holds \
                        the world's `buffer_size` (64 bits at byte 0) and \
                        `load_unsafe_playlists` (a `bool` at byte 8)",
            },
            HostContract {
                def: REFERENCES_MADE,
                method: "get_access_references",
                args: "{c_root}.Statics.x_demux_conf",
                words: "for `demux_conf` and the global the pointer and the port's `MpvGlobal` \
                        name (`names`), keeps every block of the model's memory and makes one \
                        talloc allocation, under `ta_parent`, which it returns and which holds \
                        the world's `access_references` (a `bool` at byte 72)",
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
        ],
        named: true,
    },
    HostCall {
        c: "mp_log_new",
        contracts: &[HostContract {
            def: LOG_MADE,
            method: "mp_log_new",
            args: "",
            words: "returns whenever the world's `mp_log_new` returns, given the bytes of the \
                    name, writes to no block of the model's memory and makes one talloc \
                    allocation, under `ta_parent`: the log it returns; the C logger and the \
                    port's are not related",
        }],
        named: false,
    },
    HostCall {
        c: "mp_get_lavf_protocols",
        contracts: &[HostContract {
            def: STR_LIST,
            method: "mp_get_lavf_protocols",
            args: "",
            words: STR_LIST_WORDS,
        }],
        named: false,
    },
    HostCall {
        c: "mp_get_lavf_demuxers",
        contracts: &[HostContract {
            def: STR_LIST,
            method: "mp_get_lavf_demuxers",
            args: "",
            words: STR_LIST_WORDS,
        }],
        named: false,
    },
    HostCall {
        c: "mp_msg_set_max_level",
        contracts: &[HostContract {
            def: "Equiv.Host.msgSetMaxLevel",
            method: "mp_msg_set_max_level",
            args: "",
            words: "returns whenever the world's `mp_msg_set_max_level` returns, given the same \
                    level, and writes no byte of the model's memory; the C logger and the port's \
                    are not related",
        }],
        named: false,
    },
    HostCall {
        c: "av_random_bytes",
        contracts: &[HostContract {
            def: RANDOM_BYTES,
            method: "av_random_bytes",
            args: "",
            words: "asked for 32 bytes, returns 0 exactly where the world's `av_random_bytes` gives \
                    four words, writes no byte of the model's memory but the 32 it is handed, and \
                    leaves the words there, each as the 64-bit integer at its place, where it \
                    returns 0",
        }],
        named: false,
    },
    HostCall {
        c: "mp_raw_time_ns",
        contracts: &[HostContract {
            def: RAW_TIME,
            method: "mp_raw_time_ns",
            args: "",
            words: "returns what the world's `mp_raw_time_ns` returns, and writes no byte of the \
                    model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "mp_streamcb_lookup",
        contracts: &[HostContract {
            def: CB_LOOKUP,
            method: "mp_streamcb_lookup",
            args: "{c_root}.Ext.«int(*)(void*,char*,struct_mpv_stream_cb_info*)».call inst.open_ro_fn cbs",
            words: "for the global the pointer and the port's `MpvGlobal` name (`names`) and the \
                    bytes of the protocol, returns true exactly where the world's \
                    `mp_streamcb_lookup` finds a client's protocol, and writes no byte of the \
                    model's memory but the two pointers it is asked for; where it finds one it \
                    leaves there the client's `user_data` and its open function, which is no \
                    function of the program's: called with that `user_data`, the URL and an \
                    `info` of zeros, that function returns what the world's `open_ro_fn` \
                    returns, writes no byte of the model's memory but the 48 of the `info`, and \
                    where it does not fail leaves there the callbacks `cbs` gives the \
                    registration the world made",
        }],
        named: true,
    },
    HostCall {
        c: "mp_cancel_new",
        contracts: &[
            HostContract {
                def: CANCEL_CHILD,
                method: "mp_cancel_new_child",
                args: "",
                words: "for a parent talloc accepts, returns where the world's \
                        `mp_cancel_new_child` returns, a pointer that names the world's new \
                        object, and writes no byte of the model's memory: the object is the \
                        world's, and its destructor with it",
            },
            HostContract {
                def: "Equiv.Host.cancelNew",
                method: "mp_cancel_new",
                args: "",
                words: "for a parent talloc accepts, returns, as the world's `mp_cancel_new` \
                        does in every state of the world, a pointer that names the world's new \
                        object, and writes no byte of the model's memory: the object is the \
                        world's, and its destructor with it",
            },
        ],
        named: true,
    },
    HostCall {
        c: "mp_cancel_set_parent",
        contracts: &[
            HostContract {
                def: "Equiv.Host.cancelChildParent",
                method: "mp_cancel_new_child",
                args: "",
                words: "returns for two objects of the world's, and writes no byte of the \
                        model's memory; what it does to them is a part of the world's \
                        `mp_cancel_new_child`",
            },
            HostContract {
                def: "Equiv.Host.cancelSetParent",
                method: "mp_cancel_set_parent",
                args: "",
                words: "returns for two objects of the world's, as the world's \
                        `mp_cancel_set_parent` does in every state of the world, and writes no \
                        byte of the model's memory",
            },
        ],
        named: true,
    },
    HostCall {
        c: "open",
        contracts: &[HostContract {
            def: OPEN_PATH,
            method: "open",
            args: "{c_root}.Ext.«__errno_location».call",
            words: "for a C string, the same flags and the mode as an `unsigned int`, returns \
                    the world's descriptor and writes no byte of the model's memory; where it \
                    returns a negative number, `__errno_location ()` then returns a pointer to \
                    the `errno` the world's `open` returns with it, in a block that is no \
                    object of the program's",
        }],
        named: false,
    },
    HostCall {
        c: "__errno_location",
        contracts: &[HostContract {
            def: "Equiv.Host.errnoReturns",
            method: "open",
            args: "",
            words: "returns, and writes no byte of the model's memory; what is at the pointer \
                    after a failed `open` is a part of the contract of `open`",
        }],
        named: false,
    },
    HostCall {
        c: "mp_strerror_buf",
        contracts: &[HostContract {
            def: "Equiv.Host.strerrorBuf",
            method: "mp_strerror",
            args: "",
            words: "given 80 writable bytes and that size, returns their start, and leaves \
                    there the bytes the world's `mp_strerror` returns for the number and a NUL; \
                    writes no other byte of the model's memory",
        }],
        named: false,
    },
    HostCall {
        c: "fcntl",
        contracts: &[
            HostContract {
                def: "Equiv.Host.fcntlGetfd",
                method: "fcntl_getfd",
                args: "",
                words: "with `F_GETFD` (1), returns what the world's `fcntl_getfd` returns, and \
                        writes no byte of the model's memory",
            },
            HostContract {
                def: "Equiv.Host.fcntlGetfl",
                method: "fcntl_getfl",
                args: "",
                words: "with `F_GETFL` (3), returns what the world's `fcntl_getfl` returns, and \
                        writes no byte of the model's memory",
            },
            HostContract {
                def: "Equiv.Host.fcntlSetfl",
                method: "fcntl_setfl",
                args: "",
                words: "with `F_SETFL` (4) and an `int`, returns where the world's `fcntl_setfl` \
                        returns, and writes no byte of the model's memory; its result, which \
                        the C side does not read, is not compared",
            },
        ],
        named: false,
    },
    HostCall {
        c: "mp_cancel_set_cb",
        contracts: &[HostContract {
            def: "Equiv.Host.cancelChildCb",
            method: "mp_cancel_new_child",
            args: "cbs",
            words: "returns for an object of the world's and the `cancel_fn` and cookie of a \
                    client's registration, and writes no byte of the model's memory; what it \
                    does is a part of the world's `mp_cancel_new_child`",
        }],
        named: true,
    },
];
