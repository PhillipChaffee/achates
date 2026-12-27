//! The library functions a theorem may take with a contract
//! (`Equiv/Contracts.lean`, `Equiv/Asprintf.lean`).

/// A library function a theorem may take, with the contract that says what
/// it does: for one the port models, what the model does.
pub(crate) struct Libc {
    pub(crate) c: &'static str,
    /// The library a statement names the function's contract by.
    pub(crate) of: &'static str,
    /// The contract's definition, applied to the C callee and the port's
    /// function, if there is one.
    pub(crate) contract: &'static str,
    /// What the definition takes before them: terms that name the port's
    /// types, with `{misc}` for the crate the model is in.
    pub(crate) args: &'static str,
    /// The port's model, below the crate that ports `misc/`; none where
    /// the port does the same with its own vectors.
    pub(crate) rust: Option<&'static str>,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The library functions (libc's, one of `FFmpeg`'s and one of mpv's
/// allocator) a theorem may take with a contract. Each contract claims only
/// what the function's documentation fixes or what was checked against the
/// compiled library (`docs/research/contract-check/`).
pub(crate) const LIBC: &[Libc] = &[
    Libc {
        c: "strncasecmp",
        of: "libc",
        contract: "Equiv.Contract.strncasecmp",
        args: "",
        rust: Some("clib.strncasecmp"),
        words: "returns what the port's `clib::strncasecmp` returns on the bytes it reads, and \
                writes nothing: the difference of the first two bytes that differ after \
                `tolower`, as glibc gives it, where `tolower` changes only `A` to `Z` (in the C \
                locale and C.UTF-8)",
    },
    Libc {
        c: "strcasecmp",
        of: "libc",
        contract: "Equiv.Contract.strcasecmp",
        args: "",
        rust: Some("clib.strcasecmp"),
        words: "returns what the port's `clib::strcasecmp` returns on two C strings, and writes \
                nothing: the difference of the first two bytes that differ after `tolower`, as \
                glibc gives it, where `tolower` changes only `A` to `Z` (in the C locale and \
                C.UTF-8)",
    },
    Libc {
        c: "memrchr",
        of: "libc",
        contract: "Equiv.Contract.memrchr",
        args: "",
        rust: Some("clib.memrchr"),
        words: "returns, for a count at most the length of the bytes it reads, the pointer to \
                the last of those bytes equal to `(unsigned char) c` or NULL, as the port's \
                `clib::memrchr` finds it, and writes nothing",
    },
    Libc {
        c: "strtoll",
        of: "libc",
        contract: "Equiv.Contract.strtoll",
        args: "{misc}.clib.Strtoll.value {misc}.clib.Strtoll.consumed",
        rust: Some("clib.strtoll"),
        words: "on a C string and 8 writable bytes at `endptr`, returns the value the port's \
                `clib::strtoll` returns (glibc's `__isoc23_strtoll`, which mpv's build calls), \
                writes no byte but those 8, for a base of 0 or 2 to 36 leaves there the \
                string's pointer moved by the bytes the number took, and for any other base \
                writes nothing",
    },
    Libc {
        c: "av_log2",
        of: "libc",
        contract: "Equiv.Contract.avLog2",
        args: "",
        rust: Some("common.mp_log2"),
        words: "(`FFmpeg`'s, which libavutil's `PUT_UTF8` calls) returns the floor of the base-2 \
                logarithm, 0 for 0, what the port's `mp_log2` returns on any value with the same \
                floor, and writes nothing",
    },
    Libc {
        c: "vsnprintf",
        of: "libc",
        contract: "Equiv.Contract.vsnprintf",
        args: "⟨{misc}.cprintf.PrintfArg.Int, {misc}.cprintf.PrintfArg.UInt, \
               {misc}.cprintf.PrintfArg.Long, {misc}.cprintf.PrintfArg.ULong, \
               {misc}.cprintf.PrintfArg.Double, {misc}.cprintf.PrintfArg.Str⟩ \
               {misc}.cprintf.PrintfError.Failed",
        rust: Some("cprintf.vsnprintf"),
        words: "given a format C string, a `va_list` whose next arguments are the port's \
                arguments one by one (an `int` or `long` as an integer of its width and value, a \
                `double` as its bits, a C string as its bytes, NULL as none) and `size` \
                writable bytes, does what the port's `cprintf::vsnprintf` says: where the port \
                gives the text, returns its length and writes only its first `size - 1` bytes \
                at most and a NUL; where the port fails as glibc does, returns -1 and writes \
                nothing past the `size` bytes; where the port refuses the call, nothing is \
                claimed",
    },
    Libc {
        c: "vsnprintf",
        of: "libc",
        contract: "Equiv.Printf.Contract.vsnprintfText",
        args: "",
        rust: None,
        words: "given a format C string of plain bytes, `%s` and `%.*s`, a `va_list` whose next \
                arguments are what these take (a C string; a precision of 0 or more and a \
                pointer to at least that many bytes) and `size` writable bytes, returns the \
                length of the text they spell, where that is below 2^31, and writes only its \
                first `size - 1` bytes at most and a NUL: each `%s` gives its string's bytes and \
                each `%.*s` at most the precision's number of bytes, up to the first NUL",
    },
    Libc {
        c: "ta_asprintf",
        of: "mpv's `ta/`",
        contract: "Equiv.Contract.taAsprintf",
        args: "",
        rust: None,
        words: "given a talloc parent, a format C string of plain bytes, \
                `%s` and `%.*s`, and the arguments these take (a C string; a precision of 0 or \
                more and a pointer to at least that many bytes), allocates under the parent a \
                block that holds just the text and a NUL, returns its start and writes nothing \
                else, for a text of less than 64 MiB: each `%s` gives its string's bytes and \
                each `%.*s` at most the precision's number of bytes, up to the first NUL",
    },
    Libc {
        c: "ta_talloc_asprintf_append",
        of: "mpv's `ta/`",
        contract: "Equiv.Contract.taAppend",
        args: "",
        rust: None,
        words: "given a talloc string that holds just its bytes and a NUL and has no child, a \
                format C string of plain bytes, `%s` and `%.*s`, and the arguments these take, none \
                of them in the string, which spell a text that is not empty, moves the string to \
                one new allocation with the same parent and destructor that holds just the \
                string's bytes, the text and a NUL, returns its start and writes nothing else, for \
                less than 64 MiB in all",
    },
    Libc {
        c: "ta_talloc_asprintf_append_buffer",
        of: "mpv's `ta/`",
        contract: "Equiv.Contract.taAppend",
        args: "",
        rust: None,
        words: "given a talloc string that holds just its bytes and a NUL and has no child, a \
                format C string of plain bytes, `%s` and `%.*s`, and the arguments these take, none \
                of them in the string, which spell a text that is not empty, moves the string to \
                one new allocation with the same parent and destructor that holds just the \
                string's bytes, the text and a NUL, returns its start and writes nothing else, for \
                less than 64 MiB in all",
    },
    Libc {
        c: "av_dict_get",
        of: "FFmpeg's libavutil",
        contract: "Equiv.Contract.avDictGet",
        args: "dicts ents",
        rust: None,
        words: "given an `AVDictionary` that stands for the port's entries (`dicts`), the key \"\" \
                and `AV_DICT_IGNORE_SUFFIX`, returns the first entry for NULL and the next for an \
                entry (`ents`), whose key and value are the port's texts, and NULL after the last; \
                writes no block, and what it points to that the model did not hold is the world's",
    },
    Libc {
        c: "av_dict_free",
        of: "FFmpeg's libavutil",
        contract: "Equiv.Contract.avDictFree",
        args: "dicts",
        rust: None,
        words: "given an `AVDictionary *` that stands for a dictionary (`dicts`), sets it to NULL and \
                writes nothing else",
    },
    Libc {
        c: "av_dict_set",
        of: "FFmpeg's libavutil",
        contract: "Equiv.Contract.avDictSet",
        args: "dicts",
        rust: None,
        words: "given an `AVDictionary *` that stands for the port's entries (`dicts`), a key and a \
                value that are C strings, and no flags, writes no byte of the model's memory but \
                that pointer, which stands afterwards for what the port's `av_dict_set` makes of \
                the entries: an entry whose key is the same but for the case of `A` to `Z` goes, \
                and the new one is the last",
    },
    Libc {
        c: "snprintf",
        of: "libc",
        contract: "Equiv.Contract.snprintfLld",
        args: "",
        rust: None,
        words: "given `%lld`, a `long long` and at least 21 writable bytes, writes no other byte, \
                and leaves there the digits the port's `conv_lld` makes of the number, and a NUL",
    },
];
