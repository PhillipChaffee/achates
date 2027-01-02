# Pilot: mpv `stream/`

Goal: emit mpv's `stream/` folder as Lean the way `misc/` is emitted, and
check the result against the compiled C. The folder is harder than `misc/`:
`struct stream` has bit-fields and callbacks, the files share static tables,
and most functions take a live stream.

Target: the 17 files of `stream/` that the mpv build compiles, at the commit
pinned in rmpv. The selection holds 109 functions, plus 17 functions of
headers that they call.

## Result

| | Selected | Header |
| --- | ---: | ---: |
| Functions | 109 | 17 |
| Emitted | 109 | 17 |
| Not emitted | 0 | 0 |
| Checked against compiled C, and the check notices planted bugs | 62 | 12 |
| Checked, not shown sensitive (no bug could be planted, or none was noticed) | 19 | 5 |
| Emitted but not checkable | 28 | 0 |
| Disagreements with compiled C | 0 | 0 |

One function, `mp_parse_content_disposition`, was not emitted until the urls
round of the equality theorems ("The function that was not emitted").
The check also calls 2 functions of `stream.c` on a stream of each of the 6
files whose functions store the stream's callbacks, 24 calls in all: 9 of
them notice planted bugs, 15 do not, none disagrees (see "Callbacks reached
through stream.c").

`pilot/stream` is the output and builds with `lake build --wfail`.
`pilot/stream/summary.txt` has the line for every function;
`pilot/stream/check.txt` and `check.json` have the check.

`pilot/stream` also holds `misc/` functions emitted beside the selection
(`emit --with`, the Makefile's `STREAM_WITH`): the ones `stream/` calls
that read `misc/`'s static objects, themselves or through a callee, the
functions of their files that they call, `bstr_find` and `bstrrchr`. That is
21 functions and 8 header functions, which `summary.txt` counts with the
selection's own (130 of 130 selected functions emitted, and 25 of 25
header functions).
Each selection numbers the blocks of its own static objects, so
`misc/`'s definition of `mp_is_url` reads `"://"` at block 142, where
`stream/` keeps `"Icy-MetaInt"`. The copies beside `stream/` read
`stream/`'s own copies of those objects, numbered after `stream/`'s
(blocks 313 to 332), so no block of the selection moves.

## What the emitter learned

Each of these is general; none is keyed on an mpv name. Each has a fixture
that is compiled with clang, run, and compared with the Lean model
(`tests/fixtures/fidelity.c`, `tests/fixtures/constructs/`).

- **Bit-fields.** The place of each bit-field comes from clang
  (`-fdump-record-layouts-simple`), and the emitter refuses a record if
  that answer disagrees with what `offsetof` says about its other members.
  A read takes only the bits of the field and sign-extends a signed one. A
  write changes only those bits, truncates the way C does, and yields the
  value the field then holds. For `struct stream` the model and the
  compiled C agree that the record is 224 bytes and that `seekable` is bit
  1 of byte 144.
- **Objects of another file of the selection.** A static table may name an
  object that a later file defines (`stream_list` names every
  `stream_info_*`). Objects are declared first and initialised after, in
  an order that follows what each initialiser names.
- **Compound literals in static initialisers** become static objects of
  their own.
- **Unnamed enums** used as the type of a member get the integer type that
  clang gives them.
- **Case labels with operators** (`case 'a' + 1:`, `case A | B:`) are
  folded with C's integer rules.

- **Operands that only read, beside a call.** C leaves the operands of
  `a - f(s)` or `g(s->x, s->cb(s))` unsequenced. When exactly one operand
  writes, and it writes only inside a call, and the other operands only
  read plain scalars, the emitter evaluates the reads, makes the call, and
  reads again; if a value changed, the result is `unsupported "operands C
  does not sequence: a call changed what another operand reads"`.
  Otherwise the order cannot matter. A direct write beside a read
  (`*p + (*p = 3)`) is still refused. This emits `stream_seek_unbuffered`
  and `stream_read_complete`.
- **Members of packed records.** GNU C lets a record be packed, and
  libav's unaligned reads (`AV_RN64`, `AV_WB64`) go through the member of a
  packed union. Such a member is read and written with the alignment the
  record and its offset give, not the alignment of its type. Before, the
  model reported undefined behaviour for every key stream of
  `stream_aes_ctr.c`. An initialiser of a record inside a packed record is
  refused.

- **Calls through a pointer reach only functions of a compatible type.**
  A call through a pointer may reach a function whose address the
  selection takes. Before, every such function whose Lean signature
  matched was a candidate. Now its C type must also be compatible with the
  pointer's (the same return type and parameter types, both prototyped,
  both variadic or neither; C11 6.5.2.2p9 makes any other call undefined).
  Two Lean signatures are equal more often than two C types: `void *`
  and `struct stream *` are both `Ptr`. So `stream_cb.c` no longer lists
  the 7 stream `get_size` functions as what the client's `size_fn` may be,
  and `free_stream`, `s_close` and `stream_read_file` no longer list
  `priv_destructor` of `stream_aes_ctr.c` (a talloc destructor, `int
  (*)(void *)`) beside the `close` callbacks (`void (*)(struct stream
  *)`). A call that reaches no candidate is `unsupported`, as a call to a
  function outside the selection always was.
- **`__builtin_clz`, `__builtin_clzl` and `__builtin_clzll`** are modelled:
  `ub` on 0, and otherwise the width minus one minus `Nat.log2` of the
  argument. `mp_log2` of `common/common.c` uses it.
- **Objects outside the selection.** An object with external linkage that
  no file of the selection defines (`demux_conf`, the
  `m_option_type_*` objects the option tables name) gets a static block of
  the size and alignment clang gives its type, made by
  `Mem.allocOpaque`. Its address can be taken, compared, offset, passed to
  a function and stored by a static initialiser, so `&demux_conf` and
  `.type = &m_option_type_bool` are ordinary pointers. What it holds is not
  known: every byte is a fragment that no load decodes, so a read stops as
  `unsupported` until the emitted code has written the bytes it reads.
  `mp_null_log` was such an object, and `s->log = mp_null_log` reads it.
  `--with common/msg.c:mp_null_log` emits it with its initialiser now: the
  emitter takes one object of a file given beside the selection, as it
  takes one function. An object of incomplete type, or one
  with internal linkage, is still refused.
- **`offsetof`** is a constant. clang's JSON prints an `OffsetOfExpr`
  without its type or member designator, and its range lies in the macro
  of `<stddef.h>`. Achates preprocesses the file, parses the result, and
  pairs the n-th `OffsetOfExpr` of each top-level declaration in the two
  trees (they are one program); the range in the preprocessed text is
  `__builtin_offsetof(type, designator)`, which clang then evaluates as a
  probe, as it does `sizeof`. A type that cannot be named at file scope
  stays `unsupported` with clang's reason. `stream_conf`'s table gives
  `buffer_size` offset 0 and `load_unsafe_playlists` offset 8.
- **A static initialiser that points at another object** was already a
  store of that object's address (`Statics.g_*`, `Statics.cl_*`); with
  outside objects as blocks, it is the same store (`Statics.x_*`).
- **A constant condition in a static initialiser** is decided at compile
  time, as C decides it: mpv's option macros check types with
  `0 && (...)`, which as a branch left control flow in `Statics.init`
  that the equiv tactics, which follow it store by store, could not step
  over. Only `&&`, `||` and `?:` whose condition is an integer constant
  are folded, and only in static initialisers; in a function the branch
  stays.

`pilot/misc` was byte for byte what it was before the bit-field and packed
record changes. `make pilot-emit` now also emits `mp_log2` and
`mp_round_next_power_of_2` of `common/common.c` into `pilot/misc`
(`--select common/common.c:mp_round_next_power_of_2`); `stream/` calls the
second through `stream_resize_buffer`.

## Limits of the bit-field model

The memory model keeps a byte whole: it has no byte that is half written.
A write to a bit-field that shares a byte with bits never written stops as
`unsupported`, unless the field fills its bytes. Objects that start
zeroed (statics, `talloc_zero`, `= {0}`) never meet this; `struct stream`
is made with `talloc_zero`. A bit-field of a record without a name, and a
bit-field read from a record that is a value and not an object, are refused
at emit time.

## The function that was not emitted

`mp_parse_content_disposition` holds `MPMAX(bstrrchr(name, '/'),
bstrrchr(name, '\\'))`: two calls that C does not put in an order. The
emitter takes such an expression only where it can see that neither call
writes, and it could not read `bstrrchr`, which lay outside the selection.
`STREAM_WITH` names `bstrrchr` now, so it is emitted beside `stream/`, and
the function with it.

Four more were not emitted before objects outside the selection got
blocks and `offsetof` became a constant: `mp_parse_icy_metadata` (it takes
`&demux_conf`), `stream_create_instance` (`stream_conf`'s table names
`m_option_type_*` objects and uses `offsetof`; the function also reads
`mp_null_log` and takes `&demux_conf`), `mp_setup_av_network_options`
(`mp_network_conf` and `stream_lavf_conf`, the same) and
`parse_slice_range` (`&m_option_type_byte_size`). All four are emitted
now. What they do with the outside objects goes to option code outside the
selection (`mp_get_config_group`, `m_option_parse`), which the check has
no model of, so the check drives them up to that call.

## The check

`make check-stream` emits `misc/` and the helpers of `common/` that the
Makefile names beside `stream/` (`--with`), so what `stream/` calls there
(`bstr_*`, `mp_split_proto`, `mp_round_next_power_of_2`,
`mp_tags_set_bstr`) is the emitted definition, not a model. Seed 1, 2,000 inputs per function, up to 8
planted bugs per function, `--jobs 2`, 1,285 seconds on four shared cores,
of which 488 build the Lean driver (one module at a time).

- 145 functions run: 290,000 inputs, 184,199 compared with compiled C,
  4,574 aborts confirmed, 44,789 undefined in the model, 56,438
  unsupported, 0 disagreements.
- 581 planted bugs compiled, 344 caught, 237 survived; 15 set aside as
  equivalent (the preprocessed text did not change).

`make check-stream-fast`, part of `make ci`, runs 17 functions and the 6
calls of `stream_read_partial` on the other files' streams: 23 runs, 36,503
inputs compared, 0 disagreements, 101 of 153 planted bugs caught, 275
seconds with the driver built one module at a time.

The functions emitted since objects outside the selection got blocks and
`offsetof` became a constant, against compiled C:

| Function | Compared | Unsupported | Planted bugs caught | Where the check stops |
| --- | ---: | ---: | ---: | --- |
| `stream_create_instance` | 787 | 836 | 1 of 8 | `mp_get_config_group`, past the protocol match and `talloc_zero` |
| `mp_parse_icy_metadata` | 1,895 | 105 | 0 of 8 | `mp_tags_set_bstr`, `mp_get_config_group` |
| `parse_slice_range` | 422 | 34 | 1 of 8 | `m_option_parse` |
| `mp_setup_av_network_options` | not checkable | 2,000 | | `mp_get_config_group` |

Seven of the eight planted bugs of `stream_create_instance` survive; an
input that gets to `mp_get_config_group` stops there.
Callers that took `stream_create_instance` as a parameter before now get
its definition: `stream_slice.c`'s `open2` was not checkable and is now
checked and sensitive (440 compared, 3 of 8 caught); `stream_create`,
`open_output_stream`, `stream_read_file`, `stream_read_file2` and
`stream_memory_open` confirm aborts with the compiled C and stop at
`mp_get_config_group` otherwise.

### What a stream input is

A `struct stream *` parameter gets one of four shapes: null, a zeroed
stream, a stream `stream_bstr_open2` opened on generated bytes, or a stream
whose `priv` is the file's own record. In the last shape the callbacks the
file stores (`s->fill_buffer = fill_buffer` in `stream_concat.c`) are set
to the file's own functions, on both sides. After the call, the check
prints the whole stream: every member, the ring buffer's bytes, `priv`
(the record while it is the generated one; a new talloc block of the
record's size as `new` and the record), and each callback as `wired`,
`fn` or `null`.

### Callbacks reached through stream.c

mpv calls a file's callbacks through `stream.c` (`stream_read_partial`
calls `s->fill_buffer`). The check does the same: for each file whose
functions store callbacks, it calls the functions of other files that
reach those callbacks in the fewest calls, on a stream of that file. The C
harness includes the callbacks' file and links the caller from the
library, and the bugs are planted in the callbacks. These runs are listed
as "on a stream of" that file, apart from the per-function rows.

A callback that calls `stream_read_partial` on an inner stream reaches
itself through a pointer. The supply of definitions then ties the
recursive group together with a depth limit (8 calls); deeper nesting
stops as `unsupported`.

### Functions not checkable, by reason

| Reason | Functions |
| --- | --- |
| A parameter the check has no shape for: a pointer to a pointer it reads, a function pointer, bytes without a length | `parse_line`, `mp_icy_process`, `stream_create_with_args`, `stream_concat_open`, `apply_keystream` |
| mpv's option tables (`mp_get_config_group`) | `mp_setup_av_network_options` |
| `mp_msg` on a real log | `load_cookies_from`, `stream_print_proto_list` |
| libavformat or libavutil (`mp_get_lavf_demuxers`, `avio_*`, `av_dict_*`, `av_free`) | `stream_get_proto_list`, `get_safe_protocols`, `get_unsafe_protocols`, `priv_destructor` (aes), and `fill_buffer`, `write_buffer`, `seek`, `get_size` of `stream_lavf.c` |
| POSIX I/O (`open`, `read`, `write`, `lseek`, `fstat`, `fstatfs`) | `get_size`, `fill_buffer`, `write_buffer`, `seek`, `check_stream_network`, `open_f` of `stream_file.c` |
| A client's callbacks: `stream_cb.c` calls `read_fn`, `seek_fn`, `close_fn` of a `mpv_stream_cb_info` the client gives; the check gives null, and the call is undefined | `fill_buffer`, `seek`, `s_close` of `stream_cb.c` |
| `mp_streamcb_lookup` (the client registry) | `open_cb` |
| Every generated input is undefined in the model (arithmetic on a null pointer) | `mp_parse_content_disposition` |
| A `void *` that is really a `struct stream *` | `interrupt_cb` |

Checked but not shown sensitive, by reason: no bug could be planted
(`mp_icy_new`, `bstrto0`, `stream_control`, ...); the planted bugs sit past
an outside function without a model (`av_aes_crypt` in the key stream of
`stream_aes_ctr.c`, POSIX calls of `stream_file.c`, `av_opt_get`,
`avio_close`) or past `stream_create_instance` (`stream_read_file`); or the
inputs do not reach them (an aes key must be 32, 48 or 64 hex digits).

### The surviving planted bugs

The 202 of an earlier run were read; the run above has 237, and the new ones
were not. By cause:

- 86 sit past an outside function without a model or a function not
  emitted, which every input reaching them stops on.
- 19 change what the check does not observe: an `mp_assert` that holds on
  every input, a message to `mp_null_log`, a `talloc_free` (memory is
  not compared).
- Of the other 97, many are equivalent where they are reached: `while (1)`
  to `while (2)`; a flag of `mp_charset_guess` that only changes logging;
  `stream_drop_buffers` zeroes `buf_start`, `buf_cur` and `buf_end` before
  `stream_resize_buffer`, so changes to what that computes from them do not
  matter; `free_stream` of a wrapper stream frees an inner stream that is a
  talloc child of it anyway.
- The rest need inputs the generator rarely makes: `check_origin` needs
  both arguments equal to `STREAM_ORIGIN_*` values at once; `stream_write_buffer`
  writes only through `stream_file.c`, whose `write` has no model;
  `mp_icy_add_header` needs a line `Icy-MetaInt:` followed by a number.
- One is a limit of what is observed: `stream_read_complete` appends
  `padding` zero bytes past the returned length, and bytes past a `bstr`'s
  length are not printed, so `memset(..., 0, padding)` changed to 1
  survives.

## A live stream on both sides

`pilot/stream-checks` adds one written scenario to the generated inputs. It opens an
in-memory stream with `stream_bstr_open2`, resizes its buffer, then reads,
peeks, seeks and drops the buffer, and prints the result of every step.
`scenario.c` does this with mpv's compiled C; `StreamChecks.lean` does it
with the emitted definitions, callbacks included. The Lean build fails
unless the two texts are equal, and `make stream-scenario` fails unless
the compiled C still prints the committed text. This exercises
`stream_create`'s tail, `stream_read`, `stream_read_partial`,
`stream_peek`, `stream_read_peek`, `stream_seek`, `stream_tell`,
`stream_read_unbuffered`, `stream_drop_buffers`, `ring_copy`,
`stream_resize_buffer` and the fill and seek callbacks of
`stream_bstr.c`. It is one scenario, not generated inputs, and has no
planted bugs.

## For the proof step

- `lean/Achates/Memory.lean` gained `Mem.loadBits`, `Mem.storeBits` and
  `Mem.signedBits`. Nothing else in the runtime changed, but the cache
  keys of `equiv/tiers.json` depend on the runtime, so `make equiv` will
  search again.
- A port that is to be proved equal must give bit-field flags of `struct
  stream` the same observable values; their place in memory matters only
  where C code can see it.
- `Statics.init` now also makes objects of other files of the selection
  and the objects of compound literals.
- Two emitter changes add terms a proof meets. A recheck of operands C does
  not sequence adds a branch `if now != was then unsupported ...` after a
  call (`stream_seek_unbuffered`, `stream_read_complete`, and every other
  place a call sits beside reads). A member of a packed record is read as
  `Mem.loadBytes p n 1 >>= fun bs => monadLift (CVal.decode bs)` and
  written with `Mem.storeBytes p (CVal.encode v) 1` (only
  `apply_keystream` in `stream_aes_ctr.c`).
- `stream_read_complete`'s zero padding is not checked against the C (see
  above); a theorem about it should state the padding.
- `get_size` and `s_close` of `stream_cb.c` now reach no function through
  the client's `size_fn` and `close_fn` (no candidate has a compatible
  type), so they lost the `Ext` binders of the backends' callbacks; the
  call is `unsupported`. `s_close` keeps `av_free`.
