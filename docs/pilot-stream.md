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
| Emitted | 102 | 17 |
| Not emitted | 7 | 0 |
| Checked against compiled C, and the check notices planted bugs | 9 | 6 |
| Checked, no bug could be planted | 1 | 3 |
| Emitted but not driven by the automatic check | 92 | 8 |
| Disagreements with compiled C | 0 | 0 |

`pilot/stream` is the output and builds with `lake build --wfail`.
`pilot/stream/summary.txt` has the line for every function;
`pilot/stream/check.txt` and `check.json` have the check.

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

`pilot/misc` is byte for byte what it was before these changes.

## Limits of the bit-field model

The memory model keeps a byte whole: it has no byte that is half written.
A write to a bit-field that shares a byte with bits never written stops as
`unsupported`, unless the field fills its bytes. Objects that start
zeroed (statics, `talloc_zero`, `= {0}`) never meet this; `struct stream`
is made with `talloc_zero`. A bit-field of a record without a name, and a
bit-field read from a record that is a value and not an object, are refused
at emit time.

## The 7 functions not emitted

| Function | Reason |
| --- | --- |
| `mp_parse_icy_metadata` | reads `demux_conf`, an object defined outside the selection |
| `mp_parse_content_disposition` | `demux_conf`; and `MPMAX(bstrrchr(name, '/'), bstrrchr(name, '\\'))`, two calls of a function outside the selection that C does not sequence |
| `stream_create_instance` | `stream_conf` names `m_option_type_*` objects outside the selection and uses `offsetof`; also `mp_null_log`, `demux_conf` |
| `mp_setup_av_network_options` | `mp_network_conf` and `stream_lavf_conf`: `m_option_type_*` and `offsetof` |
| `parse_slice_range` | `m_option_type_byte_size` |
| `stream_seek_unbuffered` | `mp_msg(s->log, ..., stream_get_size(s))`: a read of `s->log` beside a call through `s->get_size`, which C does not sequence |
| `stream_read_complete` | `stream_get_size(s) - stream_tell(s)`: a call through a pointer beside a read of what it may write |

By reason: 5 functions need an object defined outside the selection, 3
have operands C does not sequence (one function has both).

**Objects outside the selection** are left not emitted. The emitter never
invents a value for one. A sound treatment exists, the one outside
functions get: the object's address as a parameter of the `Ext` class,
with nothing said about what it holds. It is not built. It would let
`mp_parse_icy_metadata` and `parse_slice_range` through; the three others
also need `offsetof`.

**Unsequenced operands** are still refused in all three places. In each,
one operand is a call whose body is not known (an outside function, or a
callback of the stream), so it cannot be shown that the order does not
matter. Selecting `misc/` together with `stream/` would give `bstrrchr` a
body and settle the first.

## The check

`make check-stream` runs every emitted function that can be driven from
its signature: seed 1, 10,000 inputs per function, up to 24 planted bugs
per function, 154 seconds.

- 19 functions driven, 190,000 inputs: 186,115 compared with compiled C,
  222 aborts confirmed, 3,663 undefined in the model, 0 unsupported,
  0 disagreements.
- 147 planted bugs compiled, 139 caught, 8 survived.

Driven: `col_dup`, `mp_icy_new`, `mp_icy_reset`, `mp_icy_active`,
`hex2dec`, `mp_url_unescape_inplace`, `mp_url_unescape`, `mp_url_escape`,
`check_origin`, `combine_origin`, and 9 header functions (`bstr0`,
`bstr_cut`, `bstrto0`, `bstrdup0`, `bstr_startswith`, `bstr_startswith0`,
`av_bswap32`, `av_bswap64`, `ta_oom_s`).

Not driven, by cause:

- The function takes a `struct stream *` (or a private record with
  pointer members). The check makes inputs from the shape of the types and
  has no shape for a record that holds pointers and callbacks.
- The function needs an outside function the check has no model for:
  `bstr_*` of `misc/`, `mp_msg`, libavformat, POSIX file calls.
- The function is reached only as a callback, or takes a `void *` that is
  more than a talloc parent.

## A live stream on both sides

`pilot/stream-checks` covers what the automatic check cannot. It opens an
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
