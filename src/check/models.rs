//! The functions outside the selection that the check has a model for, in
//! `lean/AchatesCheck`.

/// A function outside the selection that the check supplies a model for.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ExtModel {
    pub(crate) name: &'static str,
    pub(crate) lean: &'static str,
    /// The Lean type the model has; a C declaration that maps to another
    /// type is not this function.
    pub(crate) sig: &'static str,
    pub(crate) what: &'static str,
}

/// The one model that calls back into the emitted code.
pub(crate) const QSORT: &str = "qsort";

pub(crate) const EXT_MODELS: &[ExtModel] = &[
    ExtModel {
        name: "vsnprintf",
        lean: "AchatesCheck.Printf.vsnprintf",
        sig: "Ptr → U64 → Ptr → Ptr → M I32",
        what: "C vsnprintf in the C locale for the conversions d i u o x X c s f F %, with glibc's spelling of infinities and NaNs; other conversions are unsupported",
    },
    ExtModel {
        name: "vsscanf",
        lean: "AchatesCheck.Scanf.vsscanf",
        sig: "Ptr → Ptr → Ptr → M I32",
        what: "C vsscanf in the C locale for the conversions d i u o x X c s n and %, with C23's %i; floating-point conversions and the cases where glibc and C differ are unsupported",
    },
    ExtModel {
        name: "strncasecmp",
        lean: "AchatesCheck.Models.strncasecmp",
        sig: "Ptr → Ptr → U64 → M I32",
        what: "POSIX strncasecmp in the C locale, returning the difference of the lower-cased bytes as glibc does",
    },
    ExtModel {
        name: "strcasecmp",
        lean: "AchatesCheck.Models.strcasecmp",
        sig: "Ptr → Ptr → M I32",
        what: "POSIX strcasecmp in the C locale, returning the difference of the lower-cased bytes as glibc does",
    },
    ExtModel {
        name: "memrchr",
        lean: "AchatesCheck.Models.memrchr",
        sig: "Ptr → I32 → U64 → M Ptr",
        what: "GNU memrchr",
    },
    ExtModel {
        name: "strtoll",
        lean: "AchatesCheck.Models.strtoll",
        sig: "Ptr → Ptr → I32 → M I64",
        what: "glibc's __isoc23_strtoll, which the compiled C calls for strtoll: C23 strtoll with the 0b prefix; errno is not modelled",
    },
    ExtModel {
        name: "mp_msg",
        lean: "AchatesCheck.Models.mp_msg",
        sig: "Ptr → I32 → Ptr → List VArg → M Unit",
        what: "mpv's mp_msg (common/msg.c) on mp_null_log, the log every stream of the check has: nothing happens; another log or a negative level is unsupported",
    },
    ExtModel {
        name: "mp_cancel_test",
        lean: "AchatesCheck.Models.mp_cancel_test",
        sig: "Ptr → M Bool",
        what: "mpv's mp_cancel_test (misc/thread_tools.c) without a cancel object: false; with one it is unsupported",
    },
    ExtModel {
        name: "pthread_mutex_lock",
        lean: "AchatesCheck.Outside.pthread_mutex_lock",
        sig: "Ptr → M I32",
        what: "pthread_mutex_lock in a program of one thread, with glibc's mutex word, 1 while it is locked; a locked mutex is unsupported",
    },
    ExtModel {
        name: "pthread_mutex_unlock",
        lean: "AchatesCheck.Outside.pthread_mutex_unlock",
        sig: "Ptr → M I32",
        what: "pthread_mutex_unlock of a mutex the one thread locked; any other is undefined",
    },
    ExtModel {
        name: "pthread_mutex_init",
        lean: "AchatesCheck.Outside.pthread_mutex_init",
        sig: "Ptr → Ptr → M I32",
        what: "pthread_mutex_init: the mutex is unlocked",
    },
    ExtModel {
        name: "pthread_mutex_destroy",
        lean: "AchatesCheck.Outside.pthread_mutex_destroy",
        sig: "Ptr → M I32",
        what: "pthread_mutex_destroy: nothing happens; a locked mutex is undefined",
    },
    ExtModel {
        name: "pthread_mutexattr_init",
        lean: "AchatesCheck.Outside.pthread_mutexattr_init",
        sig: "Ptr → M I32",
        what: "pthread_mutexattr_init: it succeeds",
    },
    ExtModel {
        name: "pthread_mutexattr_settype",
        lean: "AchatesCheck.Outside.pthread_mutexattr_settype",
        sig: "Ptr → I32 → M I32",
        what: "pthread_mutexattr_settype with one of glibc's four kinds: it succeeds",
    },
    ExtModel {
        name: "pthread_mutexattr_destroy",
        lean: "AchatesCheck.Outside.pthread_mutexattr_destroy",
        sig: "Ptr → M I32",
        what: "pthread_mutexattr_destroy: it succeeds",
    },
    ExtModel {
        name: "pthread_condattr_init",
        lean: "AchatesCheck.Outside.pthread_condattr_init",
        sig: "Ptr → M I32",
        what: "pthread_condattr_init: it succeeds",
    },
    ExtModel {
        name: "pthread_condattr_setclock",
        lean: "AchatesCheck.Outside.pthread_condattr_setclock",
        sig: "Ptr → I32 → M I32",
        what: "pthread_condattr_setclock with the realtime or the monotonic clock: it succeeds",
    },
    ExtModel {
        name: "pthread_condattr_destroy",
        lean: "AchatesCheck.Outside.pthread_condattr_destroy",
        sig: "Ptr → M I32",
        what: "pthread_condattr_destroy: it succeeds",
    },
    ExtModel {
        name: "pthread_cond_init",
        lean: "AchatesCheck.Outside.pthread_cond_init",
        sig: "Ptr → Ptr → M I32",
        what: "pthread_cond_init: it succeeds",
    },
    ExtModel {
        name: "pthread_cond_destroy",
        lean: "AchatesCheck.Outside.pthread_cond_destroy",
        sig: "Ptr → M I32",
        what: "pthread_cond_destroy: it succeeds",
    },
    ExtModel {
        name: "pthread_cond_broadcast",
        lean: "AchatesCheck.Outside.pthread_cond_broadcast",
        sig: "Ptr → M I32",
        what: "pthread_cond_broadcast with no thread that waits: it succeeds",
    },
    ExtModel {
        name: "abs",
        lean: "AchatesCheck.Outside.abs",
        sig: "I32 → M I32",
        what: "C abs; INT_MIN is undefined",
    },
    ExtModel {
        name: "fabs",
        lean: "AchatesCheck.Outside.fabs",
        sig: "F64 → M F64",
        what: "C fabs",
    },
    ExtModel {
        name: "llrint",
        lean: "AchatesCheck.Outside.llrint",
        sig: "F64 → M I64",
        what: "C llrint in the default rounding mode; what does not fit is unsupported",
    },
    ExtModel {
        name: "lrint",
        lean: "AchatesCheck.Outside.llrint",
        sig: "F64 → M I64",
        what: "C lrint, as llrint for a 64-bit long",
    },
    ExtModel {
        name: "strnlen",
        lean: "AchatesCheck.Outside.strnlen",
        sig: "Ptr → U64 → M U64",
        what: "POSIX strnlen, which reads no byte past the terminator or the limit",
    },
    ExtModel {
        name: "strncpy",
        lean: "AchatesCheck.Outside.strncpy",
        sig: "Ptr → Ptr → U64 → M Ptr",
        what: "C strncpy, which fills the rest with zeros",
    },
    ExtModel {
        name: "strtol",
        lean: "AchatesCheck.Outside.strtol",
        sig: "Ptr → Ptr → I32 → M I64",
        what: "glibc's __isoc23_strtol, which for a 64-bit long is its strtoll",
    },
    ExtModel {
        name: "snprintf",
        lean: "AchatesCheck.Outside.snprintf",
        sig: "Ptr → U64 → Ptr → List VArg → M I32",
        what: "C snprintf, as vsnprintf on its own arguments",
    },
    ExtModel {
        name: "ta_asprintf",
        lean: "AchatesCheck.Outside.ta_asprintf",
        sig: "Ptr → Ptr → List VArg → M Ptr",
        what: "talloc's ta_asprintf (ta/ta_utils.c) with vsnprintf as above",
    },
    ExtModel {
        name: "ta_talloc_strdup_append",
        lean: "AchatesCheck.Outside.ta_talloc_strdup_append",
        sig: "Ptr → Ptr → M Ptr",
        what: "talloc_strdup_append (ta/ta_talloc.c): the text goes after the string",
    },
    ExtModel {
        name: "ta_talloc_strdup_append_buffer",
        lean: "AchatesCheck.Outside.ta_talloc_strdup_append_buffer",
        sig: "Ptr → Ptr → M Ptr",
        what: "talloc_strdup_append_buffer: the text goes at the last byte of the allocation",
    },
    ExtModel {
        name: "ta_talloc_strndup_append_buffer",
        lean: "AchatesCheck.Outside.ta_talloc_strndup_append_buffer",
        sig: "Ptr → Ptr → U64 → M Ptr",
        what: "talloc_strndup_append_buffer, at most so many bytes of the text",
    },
    ExtModel {
        name: "ta_talloc_asprintf_append_buffer",
        lean: "AchatesCheck.Outside.ta_talloc_asprintf_append_buffer",
        sig: "Ptr → Ptr → List VArg → M Ptr",
        what: "talloc_asprintf_append_buffer with vsnprintf as above",
    },
    ExtModel {
        name: "av_log2",
        lean: "AchatesCheck.Outside.av_log2",
        sig: "U32 → M I32",
        what: "libavutil's av_log2, 0 for 0",
    },
    ExtModel {
        name: "av_gcd",
        lean: "AchatesCheck.Outside.av_gcd",
        sig: "I64 → I64 → M I64",
        what: "libavutil's av_gcd; INT64_MIN is unsupported",
    },
    ExtModel {
        name: "av_reduce",
        lean: "AchatesCheck.Outside.av_reduce",
        sig: "Ptr → Ptr → I64 → I64 → I64 → M I32",
        what: "libavutil's av_reduce by continued fractions; INT64_MIN and a limit that is no int are unsupported",
    },
    ExtModel {
        name: "av_dict_get",
        lean: "AchatesCheck.Outside.av_dict_get",
        sig: "Ptr → Ptr → Ptr → I32 → M Ptr",
        what: "libavutil's av_dict_get in no dictionary: null; the check makes no AVDictionary",
    },
    ExtModel {
        name: "av_dict_free",
        lean: "AchatesCheck.Outside.av_dict_free",
        sig: "Ptr → M Unit",
        what: "libavutil's av_dict_free of no dictionary",
    },
    ExtModel {
        name: "fwrite",
        lean: "AchatesCheck.Terminal.fwrite",
        sig: "Ptr → U64 → U64 → Ptr → M U64",
        what: "C fwrite to stderr or stdout, which keeps the bytes; another stream is unsupported",
    },
    ExtModel {
        name: "fprintf",
        lean: "AchatesCheck.Terminal.fprintf",
        sig: "Ptr → Ptr → List VArg → M I32",
        what: "C fprintf to stderr or stdout, with vsnprintf as above",
    },
    ExtModel {
        name: "vfprintf",
        lean: "AchatesCheck.Terminal.vfprintf",
        sig: "Ptr → Ptr → Ptr → M I32",
        what: "C vfprintf to stderr or stdout, with vsnprintf as above",
    },
    ExtModel {
        name: "fflush",
        lean: "AchatesCheck.Terminal.fflush",
        sig: "Ptr → M I32",
        what: "C fflush of stderr or stdout, which is kept too",
    },
    ExtModel {
        name: "terminal_lock_output",
        lean: "AchatesCheck.Outside.terminal_lock_output",
        sig: "M Unit",
        what: "mpv's terminal_lock_output in a program of one thread: nothing happens",
    },
    ExtModel {
        name: "terminal_unlock_output",
        lean: "AchatesCheck.Outside.terminal_unlock_output",
        sig: "M Unit",
        what: "mpv's terminal_unlock_output in a program of one thread: nothing happens",
    },
    ExtModel {
        name: "terminal_in_background",
        lean: "AchatesCheck.Outside.terminal_in_background",
        sig: "M Bool",
        what: "mpv's terminal_in_background before the terminal is set up: false",
    },
    ExtModel {
        name: "terminal_get_size",
        lean: "AchatesCheck.Outside.terminal_get_size",
        sig: "Ptr → Ptr → M Unit",
        what: "mpv's terminal_get_size without a terminal: nothing happens",
    },
    ExtModel {
        name: "isatty",
        lean: "AchatesCheck.Outside.isatty",
        sig: "I32 → M I32",
        what: "POSIX isatty where files stand in for the terminal: 0",
    },
    ExtModel {
        name: "av_log_set_callback",
        lean: "AchatesCheck.Outside.av_log_set_callback",
        sig: "Ptr → M Unit",
        what: "libavutil's av_log_set_callback: nothing the check can see",
    },
    ExtModel {
        name: "avformat_network_init",
        lean: "AchatesCheck.Outside.avformat_network_init",
        sig: "M I32",
        what: "libavformat's avformat_network_init: it succeeds",
    },
    ExtModel {
        name: QSORT,
        lean: "AchatesCheck.Outside.qsort",
        sig: "Ptr → U64 → U64 → Ptr → M Unit",
        what: "C qsort with an emitted comparison function; a comparison that does not order the elements strictly is unsupported",
    },
    ExtModel {
        name: "clock_gettime",
        lean: "AchatesCheck.Outside.clock_gettime",
        sig: "I32 → Ptr → M I32",
        what: "POSIX clock_gettime, when time stands still",
    },
    ExtModel {
        name: "mp_time_ns",
        lean: "AchatesCheck.Outside.mp_time_ns",
        sig: "M I64",
        what: "mpv's mp_time_ns (osdep/timer.c), when time stands still",
    },
    ExtModel {
        name: "mp_time_sec",
        lean: "AchatesCheck.Outside.mp_time_sec",
        sig: "M F64",
        what: "mpv's mp_time_sec (osdep/timer.c), when time stands still",
    },
    ExtModel {
        name: "pthread_self",
        lean: "AchatesCheck.Outside.pthread_self",
        sig: "M U64",
        what: "pthread_self in a program of one thread",
    },
    ExtModel {
        name: "pthread_getcpuclockid",
        lean: "AchatesCheck.Outside.pthread_getcpuclockid",
        sig: "U64 → Ptr → M I32",
        what: "pthread_getcpuclockid of the one thread",
    },
    ExtModel {
        name: "pthread_setname_np",
        lean: "AchatesCheck.Outside.pthread_setname_np",
        sig: "U64 → Ptr → M I32",
        what: "glibc's pthread_setname_np, which refuses a name of more than 15 bytes",
    },
    ExtModel {
        name: "getenv",
        lean: "AchatesCheck.Outside.getenv",
        sig: "Ptr → M Ptr",
        what: "C getenv where no variable is set",
    },
    ExtModel {
        name: "getcwd",
        lean: "AchatesCheck.Outside.getcwd",
        sig: "Ptr → U64 → M Ptr",
        what: "POSIX getcwd in /; without room for that it is unsupported",
    },
    ExtModel {
        name: "av_random_bytes",
        lean: "AchatesCheck.Outside.av_random_bytes",
        sig: "Ptr → U64 → M I32",
        what: "FFmpeg's av_random_bytes, where the bytes are 3, 10, 17 and so on",
    },
];
