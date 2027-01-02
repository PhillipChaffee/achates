//! The library functions a theorem may take with a contract
//! (`Equiv/Contracts.lean`, `Equiv/Asprintf.lean`, `Equiv/Hash.lean`,
//! `Equiv/HexName.lean`).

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
    /// types, with `{misc}` for the crate the model is in, and [`COMPARE`]
    /// for the comparison the C body gives it.
    pub(crate) args: &'static str,
    /// The port's model, below the crate that ports `misc/`, or after
    /// [`HOLDER`] below the crate that holds that one; none where the port
    /// does the same with its own vectors.
    pub(crate) rust: Option<&'static str>,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// What a model's name starts with that is not in the crate that ports
/// `misc/` but in the one that holds it.
const HOLDER: &str = "super.";

/// Stands in [`Libc::args`] for the C function whose pointer the call gives
/// the library: its name, as the C model passes it, and the function.
const COMPARE: &str = "{compare}";

impl Libc {
    /// The contract's own arguments, for a theorem of the C function whose
    /// body is `calls`, in the library `root`.
    pub(crate) fn args_of(&self, calls: &str, root: &str) -> Result<String, String> {
        if !self.args.contains(COMPARE) {
            return Ok(self.args.to_owned());
        }
        let call = format!("Ext.{}.call ", self.c);
        let given = calls.split_once(&call).map(|(_, rest)| rest);
        given
            .and_then(|rest| rest.lines().next())
            .and_then(|line| line.split_once("(Ptr.fn \""))
            .and_then(|(_, rest)| rest.split_once('"'))
            .map(|(name, _)| {
                let function = format!("\"{name}\" {root}.{name}");
                self.args.replace(COMPARE, &function)
            })
            .ok_or_else(|| format!("no function's name is given to `{}`", self.c))
    }

    /// The port's model by its full name, where the crate that ports
    /// `misc/` is `misc_crate`.
    pub(crate) fn model(&self, misc_crate: &str) -> Option<String> {
        let rust = self.rust?;
        let holder = misc_crate.rsplit_once('.').map_or(misc_crate, |(h, _)| h);
        let below = rust.strip_prefix(HOLDER).map(|below| (holder, below));
        let (root, name) = below.unwrap_or((misc_crate, rust));
        Some(format!("{root}.{name}"))
    }
}

/// The contract of `strstr` (`Equiv/FileHost.lean`), which a theorem that
/// takes it imports.
pub(crate) const STRSTR: &str = "Equiv.Contract.strstr";

/// The contract of `av_gcd` (`Equiv/Gcd.lean`), which a theorem that takes
/// it imports.
pub(crate) const AV_GCD: &str = "Equiv.Contract.avGcd";

/// The library functions (libc's, some of `FFmpeg`'s and one of mpv's
/// allocator) a theorem may take with a contract. Each contract claims only
/// what the function's documentation fixes or what was checked against the
/// compiled library (`docs/research/contract-check/`).
pub(crate) const LIBC: &[Libc] = &[
    Libc {
        c: "strstr",
        of: "libc",
        contract: STRSTR,
        args: "",
        rust: None,
        words: "given two C strings, returns the first place in the first where the second \
                occurs, as a pointer into the first, or NULL where it does not, and writes \
                nothing",
    },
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
        c: "strtol",
        of: "libc",
        contract: "Equiv.Contract.strtoll",
        args: "{misc}.clib.Strtoll.value {misc}.clib.Strtoll.consumed",
        rust: Some("clib.strtoll"),
        words: "on a C string and 8 writable bytes at `endptr`, returns the value the port's \
                `clib::strtoll` returns (glibc's `__isoc23_strtol`, which mpv's build calls: a `long` is a `long long` here), \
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
        c: "av_gcd",
        of: "`FFmpeg`",
        contract: AV_GCD,
        args: "",
        rust: Some("super.avutil.av_gcd"),
        words: "returns what the port's `avutil::av_gcd` returns on the same two numbers, and \
                writes nothing",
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
        c: "mp_tprintf_buf",
        of: "mpv's `common/`",
        contract: "Equiv.Contract.tprintfName",
        args: "",
        rust: Some("io_utils.mkostemps_name"),
        words: "handed seven writable bytes, their number, the format `\"%06zx\"` in other bytes \
                and a `size_t`, returns the pointer to the seven bytes, leaves there the six \
                characters the port's `io_utils::mkostemps_name` gives for the number (its first \
                six hexadecimal digits, or all of them after zeros), none of them a NUL, and then \
                a NUL, and writes nothing else",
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
    Libc {
        c: "av_hash_alloc",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashAlloc",
        args: "hashes",
        rust: None,
        words: "given the name `MD5` or `SHA256` and a pointer that may be written, makes a new \
                block that is a context of that algorithm (`hashes`), stores its start at the \
                pointer and returns 0, and writes nothing else",
    },
    Libc {
        c: "av_hash_get_size",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashGetSize",
        args: "hashes",
        rust: None,
        words: "returns 16 for a context of MD5 and 32 for one of SHA-256, and writes nothing",
    },
    Libc {
        c: "av_hash_init",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashInit",
        args: "hashes",
        rust: None,
        words: "starts a context, which then stands for no bytes, and writes nothing else",
    },
    Libc {
        c: "av_hash_update",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashUpdate",
        args: "hashes",
        rust: None,
        words: "gives a started context the bytes it is handed, after those it stands for, and \
                writes nothing else; the pointer may be NULL where there are no bytes",
    },
    Libc {
        c: "av_hash_final",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashFinal",
        args: "hashes {misc}.hash.md5 {misc}.hash.sha256",
        rust: None,
        words: "leaves at its second argument the digest the port's `hash::md5` or `hash::sha256` \
                gives for the bytes the context stands for, 16 or 32 bytes, and writes nothing \
                else but the context, which then has to be started again",
    },
    Libc {
        c: "av_hash_freep",
        of: "`FFmpeg`",
        contract: "Equiv.Contract.hashFreep",
        args: "hashes",
        rust: None,
        words: "ends the context whose start is at its argument, stores NULL there, and writes \
                nothing else",
    },
    Libc {
        c: "ta_talloc_strdup_append_buffer",
        of: "mpv's `ta/`",
        contract: "Equiv.Contract.strdupAppendBuffer",
        args: "",
        rust: None,
        words: "given an allocation that holds just a string and its NUL, and a C string that is \
                not empty and not in it, returns the allocation, moved to a new block, with the \
                two strings one after the other, and writes nothing else",
    },
    Libc {
        c: "ta_talloc_strndup_append_buffer",
        of: "mpv's `ta/`",
        contract: "Equiv.Contract.strndupAppendBuffer",
        args: "",
        rust: None,
        words: "given an allocation that holds just a string and its NUL, and at least one byte \
                not in it, none of them a NUL, returns the allocation, moved to a new block, with \
                the bytes after the string, and writes nothing else",
    },
    Libc {
        c: "qsort",
        of: "libc",
        contract: "Equiv.Contract.qsort",
        args: "{compare}",
        rust: Some("super.clib.qsort"),
        words: "given an array of pointers and a comparison that agrees with the port's on any two \
                of them and writes nothing, leaves the pointers in the array as the port's \
                `clib::qsort` leaves its own (glibc 2.39's merge sort, with the memory it asks \
                for), and writes nothing else; where the comparison is undefined as soon as one of \
                two elements or more takes part, the call is undefined",
    },
];
