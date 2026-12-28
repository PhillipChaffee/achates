//! The terms the statements of the functions that make a stream give the C
//! functions named in a `stream_info` or a stream: each call through a
//! pointer to one of them is a call of that term.

use crate::equiv::links::Terms;

/// The `open` functions, of which `AllOpen` in
/// `StreamEquiv/Backends.lean` speaks.
const OPENS: Terms = &[
    ("Stream.Stream_avdevice_c.open_f", "c1 .AvdeviceOpenF"),
    ("Stream.Stream_cb_c.open_cb", "c1 .CbOpenCb"),
    ("Stream.Stream_edl_c.s_open", "c1 .EdlSOpen"),
    ("Stream.Stream_lavf_c.open_f", "c1 .LavfOpenF"),
    ("Stream.Stream_mf_c.mf_stream_open", "c1 .MfStreamOpen"),
    ("Stream.Stream_mpv_c.open_mpv", "c1 .MpvOpenMpv"),
    ("Stream.Stream_null_c.open_s", "c1 .NullOpenS"),
    ("Stream.Stream_aes_ctr_c.open2", "c2 .AesCtrOpen2"),
    ("Stream.Stream_concat_c.open2", "c2 .ConcatOpen2"),
    ("Stream.Stream_env_c.open2", "c2 .EnvOpen2"),
    ("Stream.Stream_file_c.open_f", "c2 .FileOpenF"),
    ("Stream.Stream_memory_c.open2", "c2 .MemoryOpen2"),
    ("Stream.Stream_slice_c.open2", "c2 .SliceOpen2"),
];

/// The `close` functions, of a statement that holds for any.
const ANY_CLOSES: Terms = &[
    ("Stream.Stream_aes_ctr_c.s_close", "c3 .AesCtrClose"),
    ("Stream.Stream_cb_c.s_close", "c3 .CbClose"),
    ("Stream.Stream_concat_c.s_close", "c3 .ConcatClose"),
    ("Stream.Stream_file_c.s_close", "c3 .FileClose"),
    ("Stream.Stream_lavf_c.close_f", "c3 .LavfCloseF"),
    ("Stream.Stream_slice_c.s_close", "c3 .SliceClose"),
];

/// The `close` functions the theorem of `free_stream` speaks of.
const CLOSES: Terms = &[
    (
        "Stream.Stream_aes_ctr_c.s_close",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .AesCtrClose",
    ),
    (
        "Stream.Stream_cb_c.s_close",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .CbClose",
    ),
    (
        "Stream.Stream_concat_c.s_close",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .ConcatClose",
    ),
    (
        "Stream.Stream_file_c.s_close",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .FileClose",
    ),
    (
        "Stream.Stream_lavf_c.close_f",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .LavfCloseF",
    ),
    (
        "Stream.Stream_slice_c.s_close",
        "Equiv.StreamGen.closeFns Equiv.StreamGen.free_stream.cyc .SliceClose",
    ),
];

/// The `fill_buffer` functions (`AllFill`), and nothing for the
/// `write_buffer` functions, which are never called.
const READS: Terms = &[
    ("Stream.Stream_aes_ctr_c.fill_buffer", "cf.aesCtr"),
    ("Stream.Stream_bstr_c.bs_fill_buffer", "cf.bs"),
    ("Stream.Stream_cb_c.fill_buffer", "cf.cb"),
    ("Stream.Stream_concat_c.fill_buffer", "cf.concat"),
    ("Stream.Stream_file_c.fill_buffer", "cf.file"),
    ("Stream.Stream_lavf_c.fill_buffer", "cf.lavf"),
    ("Stream.Stream_slice_c.fill_buffer", "cf.slice"),
    ("Stream.Stream_file_c.write_buffer", "_"),
    ("Stream.Stream_lavf_c.write_buffer", "_"),
];

/// The `get_size` functions (`AllSize`, `AllStill`).
const SIZES: Terms = &[
    ("Stream.Stream_aes_ctr_c.get_size", "cz .AesCtrGetSize"),
    ("Stream.Stream_bstr_c.bs_get_size", "cz .BsGetSize"),
    ("Stream.Stream_cb_c.get_size", "cz .CbGetSize"),
    ("Stream.Stream_concat_c.get_size", "cz .ConcatGetSize"),
    ("Stream.Stream_file_c.get_size", "cz .FileGetSize"),
    ("Stream.Stream_lavf_c.get_size", "cz .LavfGetSize"),
    ("Stream.Stream_slice_c.get_size", "cz .SliceGetSize"),
];

/// The `seek` functions (`AllSeek`).
const SEEKS: Terms = &[
    ("Stream.Stream_aes_ctr_c.seek", "cs .AesCtrSeek"),
    ("Stream.Stream_bstr_c.bs_seek", "cs .BsSeek"),
    ("Stream.Stream_cb_c.seek", "cs .CbSeek"),
    ("Stream.Stream_concat_c.seek", "cs .ConcatSeek"),
    ("Stream.Stream_file_c.seek", "cs .FileSeek"),
    ("Stream.Stream_lavf_c.seek", "cs .LavfSeek"),
    ("Stream.Stream_slice_c.seek", "cs .SliceSeek"),
];

/// Whether the terms are given to the `open` functions too.
pub(super) fn has_opens(given: &[Terms]) -> bool {
    given.contains(&OPENS)
}

/// Of a function that only makes a stream.
pub(super) const MAKES: &[Terms] = &[OPENS, ANY_CLOSES];
/// Of one that frees a stream too.
pub(super) const FREES: &[Terms] = &[OPENS, CLOSES];
/// Of one that reads it too.
pub(super) const READS_FILE: &[Terms] = &[OPENS, CLOSES, READS, SIZES];
/// Of one that seeks in it too.
pub(super) const WRAPS: &[Terms] = &[OPENS, CLOSES, READS, SIZES, SEEKS];
/// Of one that asks the streams it is given for their size.
pub(super) const ASKS_SIZE: &[Terms] = &[SIZES];
