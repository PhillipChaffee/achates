# Equality theorems for mpv's `common/`

mpv's `common/` has 198 functions of its own in the translation: the 197 of
its `.c` files and `mp_msg_test` of `msg.h`. Each has its Rust function in the
port. After the first round, 30 of them are proved equal, 6 have a statement
and no proof yet, and 162 have no statement yet. The tables below say which,
and what each of the others needs. No function was found where C and Rust
differ.

The selection also holds 62 helpers from other folders, mostly of `misc/`.
36 of them are proved. 7 are stated and open: `misc/`'s own theorems cover
these functions, but assume `misc/`'s static objects, so they do not carry
over as they are. 19 have no statement, and 14 of these have no Rust function.

```sh
make equiv-common   # write the statements, search, build
python3 docs/research/common-plan/common_plan.py .          # check the tables below
python3 docs/research/common-plan/common_plan.py . --write  # write them again
```

`equiv/common/results.json` and `equiv/common/summary.txt` hold the result for
every function, and how each Rust function was found. 146 of the 198 pairs
have the same name in the module of the same name. 48 lie in a part of the
file's module (37 of `msg.c`, 11 of `encode_lavc.c`), and 4 of `common.c` in
the module that the port keeps in its `misc` crate.

## What the theorems assume

Every hypothesis is in the theorem's text, and `results.json` lists it under
`preconditions`. Beyond the usual ones (the memory holds the arguments, and
Rust's borrow rules keep them apart) there are these:

| Theorems | Hypothesis |
| --- | --- |
| all of `tags.c` | The map is as talloc builds it (`Tags.Holds`): the struct, its two arrays and each string are allocations of their own, with no destructor and nothing else under them. It has fewer than 2^20 entries. |
| those that add to a map | The key and the value lie outside the map and are shorter than 1 MiB. |
| `mp_tags_replace`, `mp_tags_merge` | The two maps share no allocation. |
| `mp_tags_clear`, `mp_tags_replace` | Nothing hangs under the struct but the map's own allocations. C frees the rest too. |
| `mp_tags_dup`, `mp_dup_str_array` | The new parent is NULL or a live talloc allocation, and for `mp_tags_dup` not one of the map's own. |
| `mp_dup_str_array` | The list ends with NULL, has fewer than 2^20 strings, and each is shorter than 1 MiB. C returns NULL for an empty list, where the port returns an empty vector. |
| `codecs.c` | The list is as talloc builds it (`CommonCodecs.ListAt`), with fewer than 2^20 entries, two appended lists together. They share no allocation. |
| `mp_rect_union`, `mp_rect_intersection` | The two structs share no byte. |
| `mp_rect_subtract` | The array shares no byte with the first rectangle. Only the rectangles that the result counts are compared: C does not write the others. |
| `mp_gcd`, `mp_lcm` | FFmpeg's `av_gcd` returns what the port's returns. `docs/research/contract-check/av_gcd_check.c` compares the two. |

The bounds on sizes belong to the C model, which refuses an allocation of
64 MiB or more. They are not mpv's.

Two facts the next round must put into its statements. `mp_format_time_fmt`
needs a time that is not -0.0, as mpv is built with `-fno-signed-zeros`. The
playlist functions need `pl->entries[pl_index] == this`, which `playlist.h`
states, and `playlist_unshuffle` needs that not only some of the
`original_index` are -1, or the order `qsort` leaves is not defined.

## How to read the tables

The names under "Needs" come from the signatures. The C side names each
callee it has no definition for, and the Rust side names the types that stand
for C's pointers. So "needs" is what a statement lacks. A proof can need more.

- The logger comes first for `codecs.c` and for 32 functions of other files.
  They call `mp_msg`, which this selection also translates, so their
  C side asks for all that `mp_msg` calls, `abs` first. The port calls a
  method of its `Host` there. The C side has to be emitted with `mp_msg` left
  outside for every file but `msg.c`. Then the contract of `stream/`'s theorems
  fits, over this port's `Host`.
- New contracts should have the form of `equiv/Equiv/HostSeen.lean`, for a
  world whose answers change between calls.
- The locks, `msg.c` and `stats.c` hang together. The port's lock hands over
  the state it guards, and C's guards memory that the caller can also see.
- `playlist.c` is the largest part that needs one thing: 25 of its 31
  functions need only the numbers for playlists and entries.

The open theorems have no cause in common:

| Function | What its proof needs |
| --- | --- |
| `set_term_color`, `set_msg_color` | a proof over whole calls: a colour's digits chosen by arithmetic, then text appended to a talloc buffer |
| `match_mod` | `strcmp` against the port's comparison, in a theorem with a static table |
| `mp_msg_find_level` | a loop over a static table of names with `strcasecmp` |
| `mp_msg_sanitize` | a loop that writes a string in place in two nested walks |
| `flush_packets` | a loop over the sinks' queues of packets, each with a talloc array |

<!-- written by docs/research/common-plan/common_plan.py -->

### Counts

| File | Functions, all paired | Proved | Stated and open | Not stated |
| --- | --- | --- | --- | --- |
| `av_common.c` | 25 | 1 | 0 | 24 |
| `av_log.c` | 7 | 1 | 0 | 6 |
| `codecs.c` | 5 | 3 | 0 | 2 |
| `common.c` | 22 | 13 | 0 | 9 |
| `encode_lavc.c` | 22 | 0 | 0 | 22 |
| `msg.c` | 45 | 2 | 5 | 38 |
| `msg.h` | 1 | 0 | 0 | 1 |
| `playlist.c` | 31 | 0 | 0 | 31 |
| `recorder.c` | 10 | 0 | 1 | 9 |
| `stats.c` | 17 | 0 | 0 | 17 |
| `tags.c` | 13 | 10 | 0 | 3 |
| all | 198 | 30 | 6 | 162 |

### What the others need

| Name | What | Functions that need it | Need only it |
| --- | --- | --- | --- |
| locks | a lock that hands over its state | 47 | 8 |
| logger | `mp_msg` as the port's `Host` method | 34 | 2 |
| playlist numbers | numbers for playlists and their entries (`Playlists`) | 31 | 25 |
| FFmpeg codecs | contracts of FFmpeg's codec calls | 24 | 6 |
| log state | the state of `msg.c` (`mp_log`, its root, its buffers) against `MpLogFields`, `MpLogRoot`, `MpLogBuffer` | 24 | 4 |
| FFmpeg files | contracts of FFmpeg's muxer calls | 21 | 2 |
| encoder structs | the structs of `encode_lavc.c` and its encoder | 20 | 2 |
| mpv outside | contracts of mpv's functions outside `common/` | 19 | 0 |
| doubles | a C `double` against the port's 64 bits, with `fabs`, `lrint`, `llrint`, `av_d2q`, `av_reduce` | 18 | 3 |
| FFmpeg objects | FFmpeg's objects as numbers (`ffmpeg.*`) | 17 | 0 |
| stats numbers | numbers for the entries of `stats.c` (`StatsBase`) | 17 | 2 |
| C library | contracts of more of the C library (`abs`, `strnlen`, `strncpy`, `qsort`, `exit`) | 14 | 2 |
| FFmpeg packets | contracts of FFmpeg's packet calls | 14 | 0 |
| threads | threads and condition variables | 14 | 0 |
| terminal | the terminal and `FILE *` | 13 | 0 |
| FFmpeg log and options | contracts of FFmpeg's log, option and version calls | 12 | 1 |
| demuxer structs | the demuxer's structs (codec parameters, packets, streams) | 12 | 0 |
| clock | the clocks | 11 | 0 |
| recorder struct | `struct mp_recorder` and its sinks | 9 | 0 |
| calls by pointer | what talloc's destructors and the callbacks do, called through a pointer | 8 | 0 |
| global | `struct mpv_global` and its options | 7 | 0 |
| proof only | nothing in the statement: a proof | 6 | 6 |
| AVDictionary | `AVDictionary **` against `AvDictionary` outside a struct | 4 | 3 |
| AVRational | `AVRational *`, NULL or not, against `Option AvRational` | 4 | 1 |
| string shapes | text that may be a view of its source (`BstrDst`), and a C buffer with the formatter's result | 3 | 3 |
| filtered list | a template for `mp_tags_filtered`: a stack buffer written by `snprintf`, a new map, a list of patterns | 1 | 1 |
| size result | a C `size_t` result against `usize`, for a walk back over a string | 1 | 1 |
| world of msg.c | `MsgHost`, the world `msg.c` takes, read as `Host` is | 1 | 1 |

### An order that opens the most functions for each need

| Step | Needs | Statements it opens | Left |
| --- | --- | --- | --- |
| 1 | playlist numbers | 25 | 137 |
| 2 | locks, log state | 19 | 118 |
| 3 | doubles, stats numbers | 13 | 105 |
| 4 | threads | 6 | 99 |
| 5 | FFmpeg codecs | 6 | 93 |
| 6 | encoder structs, logger, mpv outside | 14 | 79 |
| 7 | C library, calls by pointer, clock, terminal | 22 | 57 |
| 8 | FFmpeg files | 5 | 52 |
| 9 | FFmpeg log and options, FFmpeg objects | 12 | 40 |
| 10 | FFmpeg packets, demuxer structs, global, recorder struct | 26 | 14 |
| 11 | AVRational | 4 | 10 |
| 12 | AVDictionary | 4 | 6 |
| 13 | string shapes | 3 | 3 |
| 14 | world of msg.c | 1 | 2 |
| 15 | size result | 1 | 1 |
| 16 | filtered list | 1 | 0 |

### `av_common.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `mp_to_av_stream_type` | proved (tier 1) | - | - |
| `mp_codec_params_to_av` | not stated | demuxer structs, FFmpeg objects, FFmpeg codecs, FFmpeg files | callees with neither a definition nor a contract (av_mallocz) |
| `mp_set_avctx_codec_headers` | not stated | demuxer structs, FFmpeg objects, FFmpeg codecs, FFmpeg files | callees with neither a definition nor a contract (av_mallocz) |
| `mp_get_codec_timebase` | not stated | demuxer structs, doubles | callees with neither a definition nor a contract (av_d2q) |
| `get_def_tb` | not stated | AVRational | argument `ptr<struct AVRational>` ↔ `Option avutil.AvRational` |
| `mp_pts_to_av` | not stated | AVRational, doubles | callees with neither a definition nor a contract (llrint) |
| `mp_pts_from_av` | not stated | AVRational, doubles | argument `ptr<struct AVRational>` ↔ `Option avutil.AvRational` |
| `mp_set_av_packet` | not stated | demuxer structs, FFmpeg objects, AVRational, FFmpeg packets, doubles | callees with neither a definition nor a contract (av_packet_unref) |
| `mp_set_avcodec_threads` | not stated | logger, FFmpeg objects, FFmpeg codecs | callees with neither a definition nor a contract (abs) |
| `add_codecs` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (av_codec_is_decoder) |
| `mp_add_lavc_decoders` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (av_codec_is_decoder) |
| `mp_add_lavc_encoders` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (av_codec_is_decoder) |
| `mp_get_lavf_demuxers` | not stated | FFmpeg files | callees with neither a definition nor a contract (av_demuxer_iterate) |
| `mp_get_lavf_protocols` | not stated | FFmpeg files | callees with neither a definition nor a contract (avio_enum_protocols) |
| `mp_codec_to_av_codec_id` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (avcodec_descriptor_get_by_name) |
| `mp_codec_from_av_codec_id` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (avcodec_descriptor_get) |
| `mp_codec_is_lossless` | not stated | FFmpeg codecs | callees with neither a definition nor a contract (avcodec_descriptor_get) |
| `mp_set_avdict` | not stated | AVDictionary | argument `ptr<ptr<struct AVDictionary>>` ↔ `avutil.AvDictionary` |
| `mp_avdict_print_unset` | not stated | logger, AVDictionary | callees with neither a definition nor a contract (abs) |
| `resolve_positional_arg` | not stated | FFmpeg objects, FFmpeg log and options | callees with neither a definition nor a contract (av_opt_next) |
| `mp_set_avopts` | not stated | logger, FFmpeg objects, FFmpeg log and options | callees with neither a definition nor a contract (abs) |
| `mp_set_avopts_pos` | not stated | logger, FFmpeg objects, FFmpeg log and options | callees with neither a definition nor a contract (abs) |
| `mp_free_av_packet` | not stated | FFmpeg objects, FFmpeg packets | callees with neither a definition nor a contract (av_packet_free) |
| `mp_codec_info_from_av` | not stated | demuxer structs, FFmpeg objects, FFmpeg codecs | callees with neither a definition nor a contract (av_get_profile_name) |
| `mp_codec_info_from_avcodecpar` | not stated | demuxer structs, FFmpeg objects, FFmpeg codecs | callees with neither a definition nor a contract (av_get_profile_name) |

### `av_log.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `av_log_level_to_mp_level` | proved (tier 1) | - | - |
| `get_av_log` | not stated | logger, FFmpeg objects, FFmpeg codecs | callees with neither a definition nor a contract (abs) |
| `avclass_item_name` | not stated | FFmpeg objects, FFmpeg log and options, calls by pointer | argument `ptr<void>` ↔ `ffmpeg.AvObject` |
| `mp_msg_av_log_callback` | not stated | logger, terminal, FFmpeg objects, FFmpeg codecs, FFmpeg log and options, calls by pointer | callees with neither a definition nor a contract (abs) |
| `init_libav` | not stated | locks, global, FFmpeg files, FFmpeg log and options | callees with neither a definition nor a contract (av_log_set_callback) |
| `uninit_libav` | not stated | locks, global, FFmpeg log and options | callees with neither a definition nor a contract (av_log_set_callback) |
| `check_library_versions` | not stated | logger, FFmpeg codecs, FFmpeg files, FFmpeg log and options, C library | callees with neither a definition nor a contract (abs) |

### `codecs.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `mp_add_decoder` | proved (loop) | - | - |
| `add_new` | proved (loop) | - | - |
| `mp_select_decoders` | not stated | logger | callees with neither a definition nor a contract (abs) |
| `mp_append_decoders` | proved (loop) | - | - |
| `mp_print_decoders` | not stated | logger | callees with neither a definition nor a contract (abs) |

### `common.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `mp_format_time_fmt` | not stated | doubles | callees with neither a definition nor a contract (fabs) |
| `mp_format_time` | not stated | doubles | callees with neither a definition nor a contract (fabs) |
| `mp_format_double` | not stated | doubles | argument `double:f64` ↔ `Std.U64` |
| `mp_rect_union` | proved (struct) | - | - |
| `mp_rect_contains` | proved (struct) | - | - |
| `mp_rect_intersection` | proved (loop) | - | - |
| `mp_rect_equals` | proved (struct) | - | - |
| `mp_rect_rotate` | proved (loop) | - | - |
| `mp_rect_subtract` | proved (loop) | - | - |
| `mp_snprintf_cat` | not stated | C library | callees with neither a definition nor a contract (strnlen) |
| `mp_append_utf8_bstr` | proved (loop) | - | - |
| `mp_parse_escape` | proved (loop) | - | - |
| `mp_append_escaped_string_noalloc` | not stated | string shapes | argument `ptr<struct bstr>` ↔ `Option (alloc.vec.Vec Std.U8)` |
| `mp_append_escaped_string` | not stated | string shapes | argument `ptr<struct bstr>` ↔ `Option (alloc.vec.Vec Std.U8)` |
| `mp_strerror_buf` | not stated | FFmpeg log and options | callees with neither a definition nor a contract (av_strerror) |
| `mp_tag_str_buf` | not stated | C library | callees with neither a definition nor a contract (strnlen) |
| `mp_tprintf_buf` | not stated | string shapes | result `ptr<char:i8>` ↔ `core.result.Result Unit rmpv_misc.cprintf.CommonPrintfError` |
| `mp_dup_str_array` | proved (loop) | - | - |
| `mp_log2` | proved (transport) | - | - |
| `mp_round_next_power_of_2` | proved (transport) | - | - |
| `mp_lcm` | proved (loop) | - | - |
| `mp_gcd` | proved (loop) | - | - |

### `encode_lavc.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `encode_lavc_init` | not stated | logger, locks, encoder structs, global, FFmpeg files | callees with neither a definition nor a contract (abs) |
| `encode_lavc_set_metadata` | not stated | logger, encoder structs | callees with neither a definition nor a contract (abs) |
| `encode_lavc_free` | not stated | logger, locks, encoder structs, FFmpeg files | callees with neither a definition nor a contract (abs) |
| `maybe_init_muxer` | not stated | logger, encoder structs, FFmpeg files | callees with neither a definition nor a contract (abs) |
| `find_mux_stream` | not stated | encoder structs | argument `ptr<struct encode_lavc_context>` ↔ `encode_lavc.EncodePriv` |
| `encode_lavc_expect_stream` | not stated | logger, encoder structs, mpv outside | callees with neither a definition nor a contract (abs) |
| `encode_lavc_add_stream` | not stated | logger, encoder structs, FFmpeg codecs, FFmpeg files | callees with neither a definition nor a contract (abs) |
| `encode_lavc_add_packet` | not stated | logger, encoder structs, FFmpeg objects, FFmpeg files, FFmpeg packets | callees with neither a definition nor a contract (abs) |
| `mp_encoder_get_mux_timebase_unlocked` | not stated | encoder structs | argument `ptr<struct encoder_context>` ↔ `encode_lavc.encoder.EncoderContext` |
| `encode_lavc_discontinuity` | not stated | locks, encoder structs | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `encode_lavc_printoptions` | not stated | logger, FFmpeg objects, FFmpeg log and options | callees with neither a definition nor a contract (abs) |
| `encode_lavc_showhelp` | not stated | logger, encoder structs, FFmpeg codecs, FFmpeg files, FFmpeg log and options | callees with neither a definition nor a contract (abs) |
| `encode_lavc_getstatus` | not stated | locks, clock, encoder structs | callees with neither a definition nor a contract (mp_time_sec) |
| `encode_lavc_didfail` | not stated | locks, encoder structs | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `encoder_destroy` | not stated | encoder structs, FFmpeg codecs, FFmpeg packets, mpv outside | callees with neither a definition nor a contract (av_packet_free) |
| `find_codec_for` | not stated | logger, encoder structs, FFmpeg objects, FFmpeg codecs, mpv outside | callees with neither a definition nor a contract (abs) |
| `encode_lavc_stream_type_ok` | not stated | logger, encoder structs, FFmpeg codecs, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_encoder_context_alloc` | not stated | logger, encoder structs, FFmpeg codecs, FFmpeg packets, mpv outside | callees with neither a definition nor a contract (abs) |
| `encoder_2pass_prepare` | not stated | logger, encoder structs, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_encoder_init_codec_and_muxer` | not stated | logger, encoder structs, FFmpeg codecs, FFmpeg files, FFmpeg packets, FFmpeg log and options, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_encoder_encode` | not stated | logger, encoder structs, FFmpeg objects, FFmpeg codecs, FFmpeg files, FFmpeg packets, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_encoder_update_log` | not stated | locks, global | callees with neither a definition nor a contract (pthread_mutex_lock) |

### `msg.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `match_mod` | open | proof only | memory: static tables against Aeneas constants: tier 2: symbolic execution stopped at `Achates.Libc.strcmp` on the C side: no rule applies to it, ... |
| `update_loglevel` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg_set_max_level` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg_level` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `term_msg_fileno` | proved (struct) | - | - |
| `term_msg_fp` | not stated | terminal, log state | result `ptr<struct _IO_FILE>` ↔ `msg.MpFile` |
| `is_status_output` | proved (struct) | - | - |
| `prepare_prefix` | not stated | log state, C library | callees with neither a definition nor a contract (abs) |
| `msg_flush_status_line` | not stated | terminal, log state, C library | callees with neither a definition nor a contract (abs) |
| `mp_msg_flush_status_line` | not stated | locks, terminal, C library | callees with neither a definition nor a contract (abs) |
| `mp_msg_set_term_title` | not stated | locks, terminal | callees with neither a definition nor a contract (fprintf) |
| `mp_msg_has_status_line` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `set_term_color` | open | proof only | loop: the script with the template's invariant does not close the theorem: The main goal is Agree (fun r m' y => TaGrown m m' text q_text ∧ ∃ q', ... |
| `set_msg_color` | open | proof only | loop: the script with the template's invariant does not close the theorem: The main goal is Agree (fun r m' y => TaGrown m m' text q_text ∧ ∃ q', ... |
| `pretty_print_module` | not stated | log state | a talloc buffer and another output: no frame states both a buffer that grows and another write |
| `test_terminal_level` | not stated | terminal, log state | callees with neither a definition nor a contract (terminal_in_background) |
| `append_terminal_line` | not stated | clock, log state | callees with neither a definition nor a contract (mp_time_sec) |
| `log_buffer_read` | not stated | log state | result `ptr<struct mp_log_buffer_entry>` ↔ `msg.MpLogBufferEntry` |
| `log_buffer_full` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `write_msg_to_buffers` | not stated | locks, threads, log state, calls by pointer, mpv outside | callees with neither a definition nor a contract (pthread_cond_wait) |
| `dump_stats` | not stated | terminal, clock, log state | callees with neither a definition nor a contract (fprintf) |
| `write_term_msg` | not stated | locks, threads, terminal, clock, log state, calls by pointer, C library, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_msg_sanitize` | open | proof only | memory correspondence: unsolved goals m : Achates.Mem text : Achates.Ptr s_text : Aeneas.Std.Slice Aeneas.Std.U8 h_text : BstrIn m text s_text ... |
| `utf8_tail_start` | not stated | size result | result `unsigned long:u64` ↔ `Std.Usize` |
| `mp_msg_va` | not stated | locks, threads, terminal, clock, calls by pointer, C library, mpv outside | callees with neither a definition nor a contract (abs) |
| `destroy_log` | not stated | log state | argument `ptr<void>` ↔ `msg.MpLogFields` |
| `mp_log_new` | not stated | log state | argument `ptr<struct mp_log>` ↔ `msg.MpLogFields` |
| `mp_msg_init` | not stated | locks, threads, log state | callees with neither a definition nor a contract (pthread_cond_init) |
| `log_file_thread` | not stated | locks, threads, terminal, clock, log state, C library | callees with neither a definition nor a contract (fflush) |
| `wakeup_log_file` | not stated | locks, threads | callees with neither a definition nor a contract (pthread_cond_broadcast) |
| `terminate_log_file_thread` | not stated | locks, threads, log state | callees with neither a definition nor a contract (fclose) |
| `check_new_path` | not stated | world of msg.c | the port calls mp_get_user_path through its outside world, which the Rust side does not take |
| `mp_msg_update_msglevels` | not stated | locks, threads, terminal, clock, log state, calls by pointer, C library, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_msg_force_stderr` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg_has_log_file` | not stated | locks | parameter lists differ: C has 1, Rust has 2 |
| `mp_msg_uninit` | not stated | locks, threads, terminal, log state, calls by pointer, C library, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_msg_set_early_logging_raw` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_destroy) |
| `mp_msg_set_early_logging` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_destroy) |
| `mp_msg_log_buffer_new` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_init) |
| `mp_msg_log_buffer_resize` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg_log_buffer_set_silent` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg_log_buffer_destroy` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_destroy) |
| `mp_msg_log_buffer_read` | not stated | locks, log state | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `mp_msg` | not stated | locks, threads, terminal, clock, calls by pointer, C library, mpv outside | callees with neither a definition nor a contract (abs) |
| `mp_msg_find_level` | open | proof only | loop: no invariant template fits the C loop: not tried: the loop templates take no callee given its emitted definition or a contract, and the ... |

### `msg.h`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `mp_msg_test` | not stated | locks | callees with neither a definition nor a contract (pthread_mutex_lock) |

### `playlist.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `playlist_entry_new` | not stated | playlist numbers, mpv outside | callees with neither a definition nor a contract (mp_file_url_to_filename) |
| `playlist_entry_add_param` | not stated | playlist numbers | parameter lists differ: C has 3, Rust has 4 |
| `playlist_entry_add_params` | not stated | playlist numbers | argument `ptr<struct playlist_entry>` ↔ `playlist.Playlists` |
| `playlist_set_params` | not stated | playlist numbers | argument `ptr<struct playlist>` ↔ `playlist.Playlists` |
| `playlist_update_indexes` | not stated | playlist numbers | parameter lists differ: C has 3, Rust has 4 |
| `playlist_insert_at` | not stated | playlist numbers | parameter lists differ: C has 3, Rust has 4 |
| `playlist_entry_unref` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_remove` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_clear` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_clear_except_current` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_move` | not stated | playlist numbers | parameter lists differ: C has 3, Rust has 4 |
| `playlist_append_file` | not stated | playlist numbers, mpv outside | callees with neither a definition nor a contract (mp_file_url_to_filename) |
| `playlist_populate_playlist_path` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_shuffle` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `cmp_unshuffle` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_unshuffle` | not stated | playlist numbers, C library | callees with neither a definition nor a contract (qsort) |
| `playlist_get_first` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_get_last` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_get_next` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_entry_get_rel` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_get_first_in_next_playlist` | not stated | playlist numbers, mpv outside | callees with neither a definition nor a contract (ta_talloc_strdup_append) |
| `playlist_get_first_in_same_playlist` | not stated | playlist numbers, mpv outside | callees with neither a definition nor a contract (ta_talloc_strdup_append) |
| `playlist_set_stream_flags` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_transfer_entries_to` | not stated | playlist numbers | parameter lists differ: C has 3, Rust has 4 |
| `playlist_transfer_entries` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_append_entries` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_entry_to_index` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_entry_count` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |
| `playlist_entry_from_index` | not stated | playlist numbers | parameter lists differ: C has 2, Rust has 3 |
| `playlist_parse_file` | not stated | logger, playlist numbers, demuxer structs, global | callees with neither a definition nor a contract (abs) |
| `playlist_set_current` | not stated | playlist numbers | parameter lists differ: C has 1, Rust has 2 |

### `recorder.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `add_stream` | not stated | recorder struct, demuxer structs, FFmpeg codecs, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (av_codec_get_id) |
| `mp_recorder_create` | not stated | logger, recorder struct, demuxer structs, global, FFmpeg codecs, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |
| `flush_packets` | open | proof only | struct: what the members' reads leave is not closed by tier 1's steps: unsolved goals H : Type inst : rmpv_common.host.Host H h : H m : ... |
| `mux_packet` | not stated | logger, recorder struct, demuxer structs, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |
| `mux_packets` | not stated | logger, recorder struct, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |
| `check_restart` | not stated | logger, recorder struct | callees with neither a definition nor a contract (abs) |
| `mp_recorder_destroy` | not stated | logger, recorder struct, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |
| `mp_recorder_mark_discontinuity` | not stated | logger, recorder struct, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |
| `mp_recorder_get_sink` | not stated | recorder struct, demuxer structs | argument `ptr<struct sh_stream>` ↔ `Std.U64` |
| `mp_recorder_feed_packet` | not stated | logger, recorder struct, demuxer structs, FFmpeg files, FFmpeg packets, doubles | callees with neither a definition nor a contract (abs) |

### `stats.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `stats_destroy` | not stated | locks, stats numbers | callees with neither a definition nor a contract (pthread_mutex_destroy) |
| `stats_global_init` | not stated | locks, stats numbers, global | callees with neither a definition nor a contract (pthread_mutex_init) |
| `add_stat` | not stated | stats numbers, doubles | argument `double:f64` ↔ `Std.U64` |
| `cmp_entry` | not stated | stats numbers | parameter lists differ: C has 2, Rust has 3 |
| `stats_global_query` | not stated | locks, clock, stats numbers, C library, mpv outside | callees with neither a definition nor a contract (clock_gettime) |
| `stats_ctx_destroy` | not stated | locks, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_ctx_create` | not stated | locks, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `find_entry` | not stated | stats numbers | parameter lists differ: C has 2, Rust has 3 |
| `static_value` | not stated | locks, stats numbers, doubles | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_value` | not stated | locks, stats numbers, doubles | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_size_value` | not stated | locks, stats numbers, doubles | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_time_start` | not stated | logger, threads, clock, stats numbers | callees with neither a definition nor a contract (abs) |
| `stats_time_end` | not stated | logger, clock, stats numbers | callees with neither a definition nor a contract (abs) |
| `stats_event` | not stated | locks, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `register_thread` | not stated | locks, threads, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_register_thread_cputime` | not stated | locks, threads, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |
| `stats_unregister_thread` | not stated | locks, threads, stats numbers | callees with neither a definition nor a contract (pthread_mutex_lock) |

### `tags.c`

| Function | State | Needs | What the generator says |
| --- | --- | --- | --- |
| `mp_tags_set_str` | proved (loop) | - | - |
| `mp_tags_set_bstr` | proved (loop) | - | - |
| `mp_tags_remove_str` | proved (loop) | - | - |
| `mp_tags_remove_bstr` | proved (loop) | - | - |
| `mp_tags_get_str` | proved (loop) | - | - |
| `mp_tags_get_bstr` | proved (loop) | - | - |
| `mp_tags_clear` | proved (loop) | - | - |
| `mp_tags_dup` | proved (loop) | - | - |
| `mp_tags_replace` | proved (loop) | - | - |
| `mp_tags_filtered` | not stated | filtered list | parameter lists differ: C has 3, Rust has 2 |
| `mp_tags_merge` | proved (loop) | - | - |
| `mp_tags_copy_from_av_dictionary` | not stated | AVDictionary | argument `ptr<struct mp_tags>` ↔ `tags.MpTags` |
| `mp_tags_move_from_av_dictionary` | not stated | AVDictionary | argument `ptr<struct mp_tags>` ↔ `tags.MpTags` |

<!-- end of what common_plan.py wrote -->
