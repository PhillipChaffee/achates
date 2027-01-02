# Check report: emitted Lean against compiled mpv

`achates check` runs each emitted Lean definition and the C function it was
emitted from on the same generated inputs and compares what they leave
behind. Nothing in it is written per function: what inputs to make and what
to observe is decided from the C signature, the types, and how the body uses
each pointer parameter. Then bugs are planted in a copy of the C to show
that the comparison notices a change in behaviour.

This report says how the check works, what it found on mpv's `misc/`, and
what "checked" does and does not mean.

## How it works

1. **Emit.** The selection is emitted into `WORK/emitted`, as `achates emit`
   would.
2. **Plan.** For each emitted function, every parameter and the result get a
   *shape* (`src/check/shape.rs`), or the function is *not checkable* with
   the reason. A function that needs an external function the check has no
   model for is not checkable ("needs external X").
3. **Generate.** A generator seeded with `--seed` and the function's key
   (SplitMix64; adding a function does not change another's inputs) writes
   `--count` input lines (default 10,000). Integers are drawn from small
   values, the function's own constants (and those of what it calls) plus or
   minus one, the type's edges, powers of two, and uniform bits. Byte buffers
   are drawn from random bytes, printable bytes, special bytes, UTF-8
   sequences (valid, truncated, overlong, surrogate, out of range), the
   function's string constants, and copies, prefixes, suffixes and one-byte
   changes of earlier buffers of the same call; lengths cover 0, 1 to 8, and
   15/16/17, 31/32/33, ..., 127/128/129.
4. **Run the model.** A Lean driver (`WORK/driver`, built by Lake against
   the runtime and the emitted project) reads the same tokens, builds the
   input objects in the model's memory, calls the definition with fuel
   100,000 per loop, and prints one line per input.
5. **Run the C.** A C file includes the function's `.c` file (so static
   functions are reachable) and, for a header function, the unit's main
   file; it is compiled with the real build's flags (`harness.rsp`) and
   linked against `libmpv.a` (`harness-link.rsp`). It reads the same tokens,
   builds the same objects with `malloc` or talloc, calls the function, and
   prints a line in the same form.
6. **Compare** line by line (`src/check/compare.rs`).
7. **Plant bugs** (`src/check/mutate.rs`) and repeat step 5 and 6 for each
   mutant, with the Lean results of the original.

### Input kinds

| Shape | C type | Generated as | Observed after the call |
| --- | --- | --- | --- |
| integer, enum, `bool` | any integer type | see above, wrapped to the type | the value |
| float | `float`, `double` | specials (0, -0, inf, NaN, max, denormal, 2^32, 2^63, ...), random bits of the type, decimals | the bit pattern |
| `bstr` | `struct bstr` by value | null (1 in 24) or a buffer of exactly `len` bytes, embedded NUL allowed; when it sits in an in/out object (a talloc buffer the function may grow), half the time with 1 to 40 bytes of room after it | where `start` points relative to the inputs, and `len`; the bytes if it points elsewhere |
| C string | `char *`, `const char *` | null (1 in 48) or a buffer without NUL plus a terminator | as for `bstr`, or the string's bytes |
| talloc context | `void *` used only as a talloc parent (found by a fixed point over the call graph) | null or a fresh `ta_new_context` | where it points |
| out slot | `T **` that the function only writes | null slot | where the written pointer points |
| in/out object | pointer to a scalar or to a struct of scalars, fixed arrays, `bstr`s and such structs | null (1 in 12) or a heap object; a `bstr` inside one is talloc-allocated, as mpv's are | the object's bytes, member by member |
| string list | `char **` the function only indexes and tests for null | null (1 in 12) or an array of 0 to 5 C strings and a null | the strings, as input buffers |
| printf format and arguments | the `const char *` just before `...` or a `va_list` parameter, when they reach `vsnprintf` | one of 54 formats (`src/check/format.rs`: every flag, width, precision and `*` form, every length modifier the model covers, and the formats `misc/` passes), then a value of each type it asks for; a `va_list` is made by `va_start` in a variadic helper in C and by the runtime's `VaList` in Lean | the strings among the arguments, as input buffers |
| scanf format and targets | the same, when they reach `vsscanf` | one of 37 formats (integer, `%c`, `%s` and `%n` conversions with widths, suppression, length modifiers, literal text, the shapes mpv passes such as `%u:%u%n`), and for each conversion that assigns a heap object of its type with random bytes; the string read is number text half the time | each object's bytes |

| record | pointer to a struct with pointers, a lock or an atomic among the members the selection names (`src/check/heap.rs`) | null, or a zeroed talloc object that owns what it points to; see "Graphs of records" | every record of the input, member by member, with its talloc parent |
| array of records | pointer to a struct used as an array | as many records as the parameter beside it says; with no length beside it, a few, and a read past the last is undefined in the model and not compared | the records |
| callback | a function pointer the function only keeps or hands on | null | nothing |

Every input buffer that is not talloc-allocated is also reported after the
call, byte by byte, so a write through any pointer into the inputs is
compared. A pointer is never printed as an address: it is `null`,
`in<k>+<offset>` into the `k`-th input object, or the bytes it points to
when it points elsewhere (a new allocation). The start of a talloc input
buffer counts as "elsewhere", because `realloc` may or may not move it and
the model always moves it.

A function is not checkable when any of its parameters or its result has no
shape. The reasons the check gives are listed in the results below; the
common ones are unions, function pointers that are called, `void *` used as
something other than a talloc parent, pointers to pointers that are read, and
pointers to numbers used as arrays with no evident length.

### Graphs of records

A playlist points to its entries and each entry back to the playlist; a log
points to its root. The check builds such graphs from one table, which it
makes from the C types: for each record the function can reach, the members
that some function of the selection names, and what each is (a number, a
string, a record, a list and its length, a ring buffer, a lock, ...). A
member with no value the check can make, such as an FFmpeg object, is null.
The generator keeps the promises that mpv's records make to each other most
of the time: an entry mostly points back to the playlist it is made in and
mostly knows its place there. Now and then it does not, so that an
`mp_assert` on it fires. Three members (`status_lines`, `blank_lines`,
`module_indent`) stay below 41, because a loop runs that many times. An
object is never given as two arguments of one call.

After the call every record of the input is printed by its number: its
members, its talloc parent, or `freed`. A record the call made is printed
where a pointer leads to it. The harness keeps what the call frees until the
end, so that a pointer to freed memory is known to be one on both sides, and
runs each input in a process of its own, so that static storage is as it was
at the start, as it is in the model.

What a function writes to `stdout` and `stderr` is printed too, each write
after the stream it went to (`src/check/terminal.rs`). A function that asks
for the time, the thread, the environment, the working directory or random
bytes gets fixed answers on both sides (`src/check/alone.rs`): the time does
not move, there is one thread, no variable is set, the directory is `/`, and
the random bytes are 3, 10, 17 and so on.

### What each Lean outcome means

| Lean outcome | C run? | Counts as |
| --- | --- | --- |
| `ok` | yes | compared: every word of the two lines must agree |
| `ub` (undefined behaviour) | no | out of contract; counted per function |
| `assert` or `abort` | yes, in a child process | the C must die from `SIGABRT`; counted as out of contract and as "aborts confirmed" |
| `unsupported` (defined C the model does not cover) | no | counted per function; not compared |
| `fuel` (a loop ran 100,000 rounds) | yes, in a child process, when at most 8 inputs of the function give it | the C must still run after 9 s; counted as "without end in both". Otherwise a **failed check** |
| driver crash, stall (30 s without output), or memory over 4 GiB | no | **failed check** |

The C harness also fails the input when the call crashes, runs past 10 s
(`alarm`), or exceeds its CPU or memory limit; each of those differs from
any Lean line and so is a disagreement.

A function whose inputs are nearly all out of contract would pass without
showing anything, so the share is printed per function and kept in the JSON.

Floats agree when their bit patterns are equal, except that any NaN agrees
with any NaN (C fixes neither payload nor sign of a NaN result), and a zero
agrees with a zero of either sign (mpv is built with `-fno-signed-zeros`,
which lets the compiler choose). A zero whose sign shows in a text is not
covered by that, so a definition that carries the `signed-zeros` assumption
and takes a floating-point number runs twice on each input: as it is, and
with every `-0.0` read as `0.0`. C must agree with one of the two results,
and the report says how many inputs had two. In `common/` they are two of
20,000 for `mp_format_time_fmt`, where the compiled C sides with `0.0`. A byte the model holds as indeterminate
(`??`) agrees with any byte. Nothing else is relaxed.

### Pointer comparisons the layout decides

A definition that takes `Adjacency` (see "Pointer equality and the layout"
in `backend-report.md`) needs the layout's answer to whether a pointer one
past the end of an object equals a pointer into another. The check does
not know the compiled C's layout either, so it runs such a definition on
every input twice, once with an `Adjacency` that never and once with one
that always answers yes (`AchatesCheck.never`, `AchatesCheck.always`). The
driver prints each different result once, separated by `‖`; most inputs
never ask, or ask where the answer does not matter, and print one result as
before. The C agrees with the input when it agrees with one of the
results, since the layout it ran on gave one of the two answers; a mutant
is caught only when the C disagrees with all of them. An input is counted
as compared, aborted, undefined or unsupported by the first of its results
that the C can be compared with (`ok`, then an abort), else by undefined,
then unsupported. The number of inputs whose result depended on the answer
is printed per function and in the summary.

Why two constant answers stand for every layout here: a run that asks the
layout one question, or several with the same answer, gets the same
result as under one of the two constants. A run that asks several
questions the real layout answers differently would need a mixed answer;
the check does not try those. Of the 23 functions of `misc/` that take
`Adjacency`, the check can run two, `bstr_equals` and `bstr_equals0`, and
each asks at most once per run (one comparison of the two `start`s); the
other 21 are not checkable for reasons of their own (`pthread_*` and
`close` externals, `mp_append_utf8_bstr`, the union in `struct mpv_node`).
A function that is not run under both answers is one that cannot ask: the
emitter gives `Adjacency` to every function that may.

A selection function supplied from its own definition (a parameter, see
"Models of external functions") passes on the answer of the function it is
supplied to.

### Status per function

- **checked and sensitive**: the two agreed on every compared input, and at
  least one planted bug made them differ.
- **checked, agreement not shown to be sensitive**: they agreed, but no
  planted bug was caught (often because the function's text gives no
  mutation point, as in a one-line wrapper).
- **disagrees**: at least one input gave different results, or the model
  failed (out of fuel, stall). The first such input is reported with its
  tokens and both lines.
- **not checkable**: with the reason.
- **not emitted**: with the emitter's reason.

### Planted bugs

The mutation operators work on the tokens of the function's text and of its
direct callees defined in the same files the harness compiles (a callee in
another file is linked from `libmpv.a`, and a changed copy of its file would
define its neighbours twice). Comments, preprocessor lines and literals are
never changed. Operators: comparison (`<` and `<=`, `>` and `>=`, `==` and
`!=`), logical (`&&` and `||`), arithmetic (`+` and `-` where binary, `+=`
and `-=`, `++` and `--`, `<<` and `>>`, `/` to `*`, `%` to `/`), constant
(an integer literal plus one, in its own notation), statement (an
expression statement on a line of its own replaced by `;`). At most 24 per
function, picked by a seeded shuffle; the callees fill only what the
function's own text leaves.

A mutant is **caught** when some input's C line differs from the model's
line for the original. A mutant whose only differences are calls that ran
past the 10 s limit counts as caught only if the original's slowest call
took less than a quarter of the limit; the summary says how many were caught
that way. Mutants that do not compile are counted and not run. Survivors are
listed with file, line, operator and text.

### Resources and isolation

Each harness and driver runs in its own process group under `ulimit -v`
(4 GiB) and `ulimit -t`; the group is killed when the run ends or stalls, so
a child forked for an abort-expecting call cannot outlive it.

### Models of external functions

A function that calls something outside the selection needs a model of it
in Lean. The runtime's own models (`memcpy`, `memcmp`, `strlen`, `strchr`,
talloc, `__assert_fail`, `abort`, ...; see the back end report) are used as
they are. The check adds executable models for externals that are fully
specified and cheap (`lean/AchatesCheck/Models.lean`), supplied as
instances of the `Ext` classes, and only where the C declaration maps to
the model's Lean type. They are not part of the runtime and no emitted
definition refers to them, so agreement is evidence about the emitted
definition *and* the model together.

| External | Model |
| --- | --- |
| `strncasecmp`, `strcasecmp` | C locale; glibc's result, the difference of the lower-cased bytes |
| `memrchr` | GNU `memrchr` |
| `strtoll` | glibc's `__isoc23_strtoll`, which the compiled C calls (`0b` prefix accepted); `errno` not modelled; a base outside 0 and 2 to 36 is `unsupported` |
| `vsnprintf` (`AchatesCheck/Printf.lean`) | C11 7.21.6.1 in the C locale: `d i u o x X` with `hh h l ll j z t`, `c`, `s`, `f F`, `%%`; flags, width, precision and `*`. `%f` prints the exact decimal value rounded to the precision, a tie to even, as glibc does; infinities as glibc spells them. Arguments are read through the runtime's `VaList`, so a wrong type is undefined as for `va_arg`. Undefined as C says: invalid specifications, flags or lengths on conversions they do not apply to, `%s` of null, a buffer too small, overlap. `unsupported`: `e g a p n`, wide characters, `long double`, a NaN (glibc prints its sign, which Lean's `Float` does not keep), widths above 2^12 and a size from 2^63 on, where glibc gives up room so that the end does not wrap |
| `vsscanf` (`AchatesCheck/Scanf.lean`) | C11 7.21.6.2 in the C locale: white space, literal text, `%%`, `*`, widths, `d i u o x X` with every length modifier, `c`, `s`, `n`. Undefined as C says: a value the target cannot represent, a wrong target type, a target that overlaps the input, `%n` with `*` or a width. `unsupported`: the floating-point conversions and `[`, and every case where glibc does what C does not say: a lone `0x` (glibc reads 0), a negative number for an unsigned conversion (glibc negates it), `%Nc` cut short (glibc counts it), end of input after a suppressed conversion (glibc returns `EOF`), `%i` of `0b` (C23 binary, C17 zero) |

| the calls `common/` makes (`AchatesCheck/Outside.lean`, `Terminal.lean`) | `pthread_mutex_*`, `pthread_cond_*` and their attributes for one thread: a lock is locked or not, and locking a locked one, which would never return, is `unsupported`; the talloc text helpers (`ta_asprintf`, `ta_talloc_strdup_append`, ...); `snprintf`, `strtol`, `strncpy`, `strnlen`, `lrint` and the like; FFmpeg's `av_reduce`, `av_gcd`, `av_log2`, and its dictionary functions on an empty dictionary; `fwrite`, `fprintf`, `vfprintf`, `fflush` on the two streams; the clock, the thread, `getenv`, `getcwd`, `av_random_bytes` as said above; `qsort`, with the emitted comparison function, `unsupported` unless the comparison orders the elements strictly, since C says nothing of the result then |

`mp_log2` and `mp_round_next_power_of_2`, check models before, are now
emitted: the `misc/` selection takes them from `common/common.c`
(`--select common/common.c:mp_round_next_power_of_2`), and the `stream/`
check gets them with `--with`.

`ta_xstrdup` and `ta_xstrndup`, check models before, are now in the runtime
(`lean/Achates/Talloc.lean`), because the evaluation-order analysis needs
to know they only allocate. `ta_xmemdup` followed, so that the equality
theorems of its callers (`bstrdup`, the `open2` of `stream_env.c` and
`stream_memory.c`) unfold it rather than take it as a parameter that has
no contract; `check-stream-fast` checks it through `bstrdup`.

A function of the selection that the emitted code takes as a parameter, as
`bsearch` takes `lang_compare` (a header cannot import `language.c`), is
supplied by its own emitted definition with the check's fuel, when
everything it needs can be supplied in turn and it does not need itself.

Any other external makes the function "not checkable: needs external X".

## Running it

```sh
make check-misc        # all of misc/, writes pilot/misc/check.json and check.txt
make check-misc-fast   # a few functions, 2,000 inputs, 8 mutants each; part of make ci
make check-stream      # stream/, writes pilot/stream/check.json and check.txt
make check-common      # common/, writes pilot/common/check.json and check.txt
```

`achates check --help` lists the options: `--count` (default 10,000),
`--seed` (default 1), `--mutants` (default 24, 0 skips them), `--function`
(repeatable), `--jobs`, `--cflags-file`, `--link-file`, `--json`, `--work`.
`make check-misc-fast` takes about 1.5 minutes (half of it building the
Lean driver); `make ci` runs it whenever the mpv build is present, and
passes with Lean's bundled `clang` first or last on `PATH` (Achates
resolves `clang` and `cc` to absolute paths and tries each on a small
program; `ACHATES_CLANG` and `ACHATES_CC` override the choice, and
`ACHATES_LAKE` names the `lake` to run). The
command exits non-zero when any function disagrees. The JSON has no
times in it, so two runs with the same seed and inputs give the same file.

## Results on `misc/`

Run: `make check-misc` with `--jobs 3`, seed 1, 10,000 inputs per function,
at most 24 mutants per function, on 4 cores with other work. Wall time
25 min 54 s (1,554 s in the check itself, of which 114 s building the Lean
driver). Result: `pilot/misc/check.json`, summary in
`pilot/misc/check.txt`. `make check-misc` exits with status 2 because
`add_indent` disagrees (below), as it did before.

### Counts by status

The selection is the 141 functions of `misc/` and 6 of `common/` that they
call. Achates emits all of them. "Before" is the report that was committed
until then; some of the change since is from work on `stream/`, not on
`common/`.

| Status | Functions | Before (of 141) | Header functions |
| --- | ---: | ---: | ---: |
| checked and sensitive | 122 | 61 | 19 |
| checked, agreement not shown to be sensitive | 6 | 1 | 13 |
| disagrees | 1 (`add_indent`: out of fuel, see below) | 1 | 0 |
| not checkable | 18 | 78 | 1 |
| not emitted | 0 | 0 | 0 |

**Inputs:** 1,700,000 run through the model for 170 functions; 1,188,152
compared with the compiled C and equal; 174,906 failed assertions or aborts
in the model confirmed as `SIGABRT` in C; 102,976 undefined in the model
(not run in C); 228,684 unsupported by the model (not run in C); 1,467
failed checks, all `fuel` in `add_indent`; 5 inputs without end on both
sides, all of `equal_mpv_node`; 208 inputs whose result depends on the
layout.

**17 of the 170 functions have no result compared**, only aborts that both
sides agree on: `node_array_add`, `node_map_add`, `node_map_badd` and the
five `node_map_add_*` functions, `thread_pool_add`, `mp_thread_pool_queue`,
`mp_thread_pool_run`, `mp_save_to_file`, `mp_waiter_wakeup` and, in a
header, `mp_cond_signal`, `mp_cond_wait`, `mp_cond_timedwait` and
`mp_cond_timedwait_until`. Most are marked sensitive, since a planted bug in
the assertion is caught. That says nothing about what they return. Others
have few results: `mp_dispatch_queue_process` 5, `queue_dtor` 10,
`mp_dispatch_unlock` 13, `lang_compare` 23.

The 5 inputs without end are two nodes of the format `MPV_FORMAT_NODE`.
`equal_mpv_value` then compares `&a->u`, which is the node itself, for ever.
`client.h` does not list that format among those a node may have, so this is
outside the contract and not a bug of mpv. A proof needs it as a hypothesis.

`mp_waiter_wait` fills the waiter with the byte 0xCA at its end. The model
refused to read a `_Bool` that holds 202, and the harness printed 1 for it.
Both now show such a byte as it is.

### Why functions are not checkable

- 8 take a `char **` or an array that they read or pass on with no evident
  length: `bstr_in_list0`, `json_skip_whitespace`, `read_str`, `read_sub`,
  `json_parse`, `json_write`, `json_write_pretty` and
  `mp_guess_lang_from_filename`.
- 2 take bytes without an evident length: `mp_hash_to_bstr` and
  `write_json_str`.
- 8 reach a function with no model on every input that is defined:
  `bstrtod` (`strtod`), `mp_dispatch_run` and `mp_rendezvous`
  (`pthread_cond_wait`), `mp_mkostemps` (`errno`), `mp_path_isdir` and
  `mp_mkdirp` (`stat`), `add_thread` (`pthread_create`) and
  `mp_cancel_wait` (`mp_time_ns_add`).
- `bsearch`, which glibc defines in a header: the harness does not compile.

There is a model of a mutex for one thread: locking a locked mutex and
waiting for another thread are `unsupported`. Nothing here checks what
happens between threads.

### Per function

Out of contract is undefined plus aborts confirmed, as a share of inputs.
Mutants: caught / compiled (generated, set aside as equivalent).

| Function | Where | Status | Inputs | Compared | Aborts confirmed | UB | Unsupported | Out of contract | Mutants caught / compiled (generated, equivalent) | Survivors |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: |
| `bstrcmp` | misc/bstr.c:30 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 6 / 8 (8, 0) | 2 |
| `bstrcasecmp` | misc/bstr.c:47 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 6 / 8 (8, 0) | 2 |
| `bstrchr` | misc/bstr.c:64 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 2 (3, 0) | 0 |
| `bstrrchr` | misc/bstr.c:72 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 2 (10, 7) | 0 |
| `bstrcspn` | misc/bstr.c:87 | sensitive | 10000 | 9809 | 0 | 191 | 0 | 1.9% | 4 / 4 (4, 0) | 0 |
| `bstrspn` | misc/bstr.c:96 | sensitive | 10000 | 9823 | 0 | 177 | 0 | 1.8% | 4 / 4 (4, 0) | 0 |
| `bstr_find` | misc/bstr.c:105 | sensitive | 10000 | 9655 | 0 | 345 | 0 | 3.5% | 9 / 20 (20, 0) | 11 |
| `bstr_lstrip` | misc/bstr.c:113 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (5, 0) | 0 |
| `bstr_strip` | misc/bstr.c:122 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 11 / 11 (11, 0) | 0 |
| `bstr_split` | misc/bstr.c:130 | sensitive | 10000 | 9440 | 0 | 560 | 0 | 5.6% | 12 / 24 (24, 0) | 12 |
| `bstr_split_tok` | misc/bstr.c:147 | sensitive | 10000 | 7923 | 0 | 2077 | 0 | 20.8% | 17 / 24 (24, 0) | 7 |
| `bstr_splice` | misc/bstr.c:158 | sensitive | 10000 | 5816 | 0 | 4184 | 0 | 41.8% | 16 / 16 (16, 0) | 0 |
| `bstrtoll` | misc/bstr.c:175 | sensitive | 10000 | 3578 | 0 | 397 | 6025 | 4.0% | 9 / 12 (13, 0) | 3 |
| `bstr_splitchar` | misc/bstr.c:203 | sensitive | 10000 | 9633 | 0 | 367 | 0 | 3.7% | 13 / 24 (24, 0) | 11 |
| `bstr_strip_linebreaks` | misc/bstr.c:213 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 14 / 24 (24, 0) | 10 |
| `bstr_eatstart` | misc/bstr.c:223 | sensitive | 10000 | 8746 | 0 | 1254 | 0 | 12.5% | 1 / 1 (1, 0) | 0 |
| `bstr_eatend` | misc/bstr.c:231 | sensitive | 10000 | 8733 | 0 | 1267 | 0 | 12.7% | 2 / 2 (2, 0) | 0 |
| `bstr_lower` | misc/bstr.c:239 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 4 / 4 (4, 0) | 0 |
| `bstr_sscanf` | misc/bstr.c:245 | sensitive | 10000 | 8848 | 0 | 914 | 238 | 9.1% | 1 / 3 (3, 0) | 2 |
| `bstr_parse_utf8_code_length` | misc/bstr.c:256 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 12 / 12 (12, 0) | 0 |
| `bstr_decode_partial_utf8` | misc/bstr.c:264 | sensitive | 10000 | 9154 | 0 | 846 | 0 | 8.5% | 22 / 24 (24, 0) | 2 |
| `bstr_decode_utf8` | misc/bstr.c:295 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 22 / 24 (24, 0) | 2 |
| `bstr_split_utf8` | misc/bstr.c:303 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 13 / 24 (24, 0) | 11 |
| `bstr_validate_utf8` | misc/bstr.c:314 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 20 / 24 (24, 0) | 4 |
| `bstr_sanitize_utf8_latin1` | misc/bstr.c:339 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 21 / 22 (24, 0) | 1 |
| `resize_append` | misc/bstr.c:361 | sensitive | 10000 | 5619 | 2111 | 835 | 1435 | 29.5% | 7 / 16 (16, 0) | 9 |
| `bstr_xappend` | misc/bstr.c:374 | sensitive | 10000 | 9218 | 0 | 782 | 0 | 7.8% | 10 / 24 (24, 0) | 14 |
| `bstr_xappend_asprintf` | misc/bstr.c:384 | sensitive | 10000 | 9098 | 0 | 866 | 36 | 8.7% | 16 / 24 (24, 0) | 8 |
| `bstr_xappend_vasprintf` | misc/bstr.c:393 | sensitive | 10000 | 9025 | 0 | 940 | 35 | 9.4% | 15 / 24 (24, 0) | 9 |
| `bstr_case_startswith` | misc/bstr.c:415 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 15 / 24 (24, 0) | 9 |
| `bstr_case_endswith` | misc/bstr.c:421 | sensitive | 10000 | 9581 | 0 | 419 | 0 | 4.2% | 8 / 12 (12, 0) | 4 |
| `h_to_i` | misc/bstr.c:427 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 17 / 17 (17, 0) | 0 |
| `bstr_decode_hex` | misc/bstr.c:439 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 22 / 24 (24, 0) | 2 |
| `bstr_find_in_list0` | misc/bstr.c:464 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 4 / 4 (4, 0) | 0 |
| `bstr0` | misc/bstr.h:61 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 1 / 1 (1, 0) | 0 |
| `bstr_cut` | misc/bstr.h:226 | sensitive | 10000 | 9587 | 0 | 413 | 0 | 4.1% | 9 / 12 (12, 0) | 3 |
| `bstr_endswith` | misc/bstr.h:250 | sensitive | 10000 | 9525 | 0 | 475 | 0 | 4.8% | 3 / 3 (3, 0) | 0 |
| `bstr_endswith0` | misc/bstr.h:257 | sensitive | 10000 | 9725 | 0 | 275 | 0 | 2.8% | 3 / 4 (4, 0) | 1 |
| `bstr_startswith` | misc/bstr.h:238 | sensitive | 10000 | 9517 | 0 | 483 | 0 | 4.8% | 1 / 1 (1, 0) | 0 |
| `bstrcasecmp0` | misc/bstr.h:280 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 7 / 9 (9, 0) | 2 |
| `bstrcmp0` | misc/bstr.h:262 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 7 / 9 (9, 0) | 2 |
| `bstrdup0` | misc/bstr.h:39 | not shown sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 0 / 0 (0, 0) | 0 |
| `mp_isspace` | misc/ctype.h:8 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 11 / 11 (11, 0) | 0 |
| `mp_tolower` | misc/ctype.h:16 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (5, 0) | 0 |
| `mp_isupper` | misc/ctype.h:10 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 3 / 3 (3, 0) | 0 |
| `ta_oom_p` | ta/ta.h:161 | sensitive | 10000 | 9574 | 426 | 0 | 0 | 4.3% | 1 / 1 (1, 0) | 0 |
| `mp_charset_is_utf8` | misc/charset_conv.c:41 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 6 / 6 (6, 0) | 0 |
| `mp_charset_is_utf16` | misc/charset_conv.c:47 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 1 / 1 (1, 0) | 0 |
| `ms_bom_guess` | misc/charset_conv.c:57 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 4 (4, 0) | 2 |
| `mp_charset_guess` | misc/charset_conv.c:101 | sensitive | 10000 | 58 | 0 | 219 | 9723 | 2.2% | 7 / 23 (24, 1) | 16 |
| `mp_iconv_to_utf8` | misc/charset_conv.c:150 | not shown sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 0 / 0 (24, 24) | 0 |
| `bstr_startswith0` | misc/bstr.h:245 | sensitive | 10000 | 9761 | 0 | 239 | 0 | 2.4% | 1 / 2 (2, 0) | 1 |
| `ucdLookup` | misc/codepoint_width.c:617 | sensitive | 10000 | 6733 | 0 | 3267 | 0 | 32.7% | 13 / 14 (14, 0) | 1 |
| `ucdGraphemeJoins` | misc/codepoint_width.c:625 | sensitive | 10000 | 748 | 0 | 9252 | 0 | 92.5% | 5 / 5 (5, 0) | 0 |
| `ucdGraphemeDone` | misc/codepoint_width.c:631 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 2 (2, 0) | 0 |
| `ucdToCharacterWidth` | misc/codepoint_width.c:635 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 2 (2, 0) | 0 |
| `is_valid_partial_sequence` | misc/codepoint_width.c:664 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 19 / 24 (24, 0) | 5 |
| `term_disp_width` | misc/codepoint_width.c:680 | sensitive | 10000 | 9743 | 0 | 257 | 0 | 2.6% | 21 / 24 (24, 0) | 3 |
| `bstr_eatstart0` | misc/bstr.h:290 | not shown sensitive | 10000 | 8951 | 0 | 1049 | 0 | 10.5% | 0 / 1 (1, 0) | 1 |
| `queue_dtor` | misc/dispatch.c:63 | sensitive | 10000 | 10 | 9586 | 404 | 0 | 99.9% | 4 / 6 (6, 0) | 2 |
| `mp_dispatch_create` | misc/dispatch.c:83 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 4 (4, 0) | 2 |
| `mp_dispatch_set_wakeup_fn` | misc/dispatch.c:102 | sensitive | 10000 | 9602 | 0 | 398 | 0 | 4.0% | 1 / 2 (2, 0) | 1 |
| `mp_dispatch_set_onlock_fn` | misc/dispatch.c:118 | sensitive | 10000 | 9628 | 0 | 372 | 0 | 3.7% | 1 / 2 (2, 0) | 1 |
| `mp_dispatch_append` | misc/dispatch.c:126 | sensitive | 10000 | 9164 | 0 | 836 | 0 | 8.4% | 11 / 14 (14, 0) | 3 |
| `mp_dispatch_enqueue` | misc/dispatch.c:168 | sensitive | 10000 | 9572 | 0 | 428 | 0 | 4.3% | 6 / 15 (15, 0) | 9 |
| `mp_dispatch_enqueue_autofree` | misc/dispatch.c:184 | sensitive | 10000 | 424 | 0 | 9576 | 0 | 95.8% | 6 / 15 (15, 0) | 9 |
| `mp_dispatch_enqueue_notify` | misc/dispatch.c:197 | sensitive | 10000 | 9557 | 0 | 443 | 0 | 4.4% | 11 / 15 (15, 0) | 4 |
| `mp_dispatch_cancel_fn` | misc/dispatch.c:218 | sensitive | 10000 | 9479 | 0 | 521 | 0 | 5.2% | 9 / 10 (10, 0) | 1 |
| `mp_dispatch_queue_process` | misc/dispatch.c:272 | sensitive | 10000 | 5 | 2169 | 443 | 7383 | 26.1% | 7 / 24 (24, 0) | 17 |
| `mp_dispatch_interrupt` | misc/dispatch.c:331 | sensitive | 10000 | 9561 | 0 | 439 | 0 | 4.4% | 2 / 4 (4, 0) | 2 |
| `mp_dispatch_adjust_timeout` | misc/dispatch.c:347 | sensitive | 10000 | 9594 | 0 | 406 | 0 | 4.1% | 3 / 6 (6, 0) | 3 |
| `mp_dispatch_lock` | misc/dispatch.c:364 | sensitive | 10000 | 1124 | 1294 | 406 | 7176 | 17.0% | 11 / 21 (21, 0) | 10 |
| `mp_dispatch_unlock` | misc/dispatch.c:402 | sensitive | 10000 | 13 | 9598 | 389 | 0 | 99.9% | 9 / 11 (11, 0) | 2 |
| `mp_cond_broadcast` | osdep/threads-posix.h:165 | not shown sensitive | 10000 | 9584 | 416 | 0 | 0 | 4.2% | 0 / 0 (1, 0) | 0 |
| `mp_cond_destroy` | osdep/threads-posix.h:159 | not shown sensitive | 10000 | 9630 | 370 | 0 | 0 | 3.7% | 0 / 0 (1, 0) | 0 |
| `mp_cond_init` | osdep/threads-posix.h:138 | not shown sensitive | 10000 | 9617 | 383 | 0 | 0 | 3.8% | 0 / 0 (7, 0) | 0 |
| `mp_cond_timedwait_until` | osdep/threads-posix.h:204 | not shown sensitive | 10000 | 0 | 440 | 115 | 9445 | 5.5% | 0 / 0 (24, 0) | 0 |
| `mp_cond_timedwait` | osdep/threads-posix.h:183 | not shown sensitive | 10000 | 0 | 406 | 0 | 9594 | 4.1% | 0 / 0 (24, 0) | 0 |
| `mp_cond_wait` | osdep/threads-posix.h:177 | not shown sensitive | 10000 | 0 | 423 | 0 | 9577 | 4.2% | 0 / 0 (1, 0) | 0 |
| `mp_mutex_init` | osdep/threads-posix.h:112 | not shown sensitive | 10000 | 9610 | 0 | 390 | 0 | 3.9% | 0 / 0 (8, 0) | 0 |
| `mp_save_to_file` | misc/io_utils.c:61 | sensitive | 10000 | 0 | 198 | 0 | 9802 | 2.0% | 1 / 23 (24, 0) | 22 |
| `ta_oom_s` | ta/ta.h:174 | sensitive | 10000 | 9778 | 222 | 0 | 0 | 2.2% | 1 / 1 (1, 0) | 0 |
| `eat_c` | misc/json.c:59 | sensitive | 10000 | 8936 | 0 | 1064 | 0 | 10.6% | 4 / 4 (4, 0) | 0 |
| `eat_ws` | misc/json.c:68 | sensitive | 10000 | 8973 | 0 | 1027 | 0 | 10.3% | 10 / 11 (11, 0) | 1 |
| `read_id` | misc/json.c:83 | sensitive | 10000 | 8783 | 0 | 1217 | 0 | 12.2% | 15 / 17 (18, 0) | 2 |
| `add_indent` | misc/json.c:285 | **disagrees** | 10000 | 7875 | 0 | 658 | 0 | 6.6% | not run | - |
| `json_append` | misc/json.c:294 | sensitive | 10000 | 8910 | 307 | 783 | 0 | 10.9% | 11 / 24 (24, 0) | 13 |
| `json_append_str` | misc/json.c:341 | sensitive | 10000 | 7377 | 318 | 2305 | 0 | 26.2% | 11 / 24 (24, 0) | 13 |
| `mp_isalnum` | misc/ctype.h:14 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (5, 0) | 0 |
| `mp_isalpha` | misc/ctype.h:13 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 7 / 7 (7, 0) | 0 |
| `mp_isdigit` | misc/ctype.h:12 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 3 / 3 (3, 0) | 0 |
| `mp_islower` | misc/ctype.h:11 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 3 / 3 (3, 0) | 0 |
| `lang_compare` | misc/language.c:241 | not shown sensitive | 10000 | 23 | 0 | 9977 | 0 | 99.8% | 0 / 0 (0, 0) | 0 |
| `canonicalize` | misc/language.c:247 | not shown sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 0 / 1 (1, 0) | 1 |
| `mp_match_lang` | misc/language.c:254 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 22 / 24 (24, 0) | 2 |
| `mp_natural_sort_cmp` | misc/natural_sort.c:26 | sensitive | 10000 | 9583 | 0 | 417 | 0 | 4.2% | 20 / 21 (24, 0) | 1 |
| `node_init` | misc/node.c:12 | sensitive | 10000 | 173 | 9817 | 10 | 0 | 98.3% | 16 / 23 (23, 0) | 7 |
| `node_array_add` | misc/node.c:36 | sensitive | 10000 | 0 | 9529 | 471 | 0 | 100.0% | 2 / 24 (24, 0) | 22 |
| `node_map_add` | misc/node.c:48 | sensitive | 10000 | 0 | 9592 | 408 | 0 | 100.0% | 2 / 10 (10, 0) | 8 |
| `node_map_badd` | misc/node.c:54 | sensitive | 10000 | 0 | 9614 | 386 | 0 | 100.0% | 3 / 24 (24, 0) | 21 |
| `node_map_add_string` | misc/node.c:70 | sensitive | 10000 | 0 | 9602 | 398 | 0 | 100.0% | 1 / 4 (4, 0) | 3 |
| `node_map_add_bstr` | misc/node.c:79 | sensitive | 10000 | 0 | 9622 | 378 | 0 | 100.0% | 1 / 4 (4, 0) | 3 |
| `node_map_add_int64` | misc/node.c:88 | sensitive | 10000 | 0 | 9603 | 397 | 0 | 100.0% | 1 / 2 (2, 0) | 1 |
| `node_map_add_double` | misc/node.c:93 | sensitive | 10000 | 0 | 9574 | 426 | 0 | 100.0% | 1 / 2 (2, 0) | 1 |
| `node_map_add_flag` | misc/node.c:98 | sensitive | 10000 | 0 | 9637 | 363 | 0 | 100.0% | 1 / 2 (2, 0) | 1 |
| `node_map_get` | misc/node.c:103 | sensitive | 10000 | 9299 | 0 | 701 | 0 | 7.0% | 1 / 4 (4, 0) | 3 |
| `node_map_bget` | misc/node.c:108 | sensitive | 10000 | 9301 | 0 | 699 | 0 | 7.0% | 1 / 4 (4, 0) | 3 |
| `equal_mpv_value` | misc/node.c:123 | sensitive | 10000 | 4043 | 3032 | 2925 | 0 | 59.6% | 6 / 17 (18, 0) | 11 |
| `equal_mpv_node` | misc/node.c:166 | sensitive | 10000 | 9116 | 37 | 842 | 0 | 8.8% | 5 / 17 (18, 0) | 12 |
| `bstr_equals0` | misc/bstr.h:275 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 6 / 6 (6, 0) | 0 |
| `bstr_equals` | misc/bstr.h:267 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (5, 0) | 0 |
| `bstrto0` | misc/bstr.h:45 | not shown sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 0 / 0 (0, 0) | 0 |
| `mp_basename_bstr` | misc/path_utils.c:42 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (17, 12) | 0 |
| `mp_basename` | misc/path_utils.c:62 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 5 / 5 (17, 12) | 0 |
| `mp_dirname` | misc/path_utils.c:67 | sensitive | 10000 | 9803 | 0 | 197 | 0 | 2.0% | 2 / 2 (3, 0) | 0 |
| `mp_path_strip_trailing_separator` | misc/path_utils.c:85 | sensitive | 10000 | 9778 | 0 | 222 | 0 | 2.2% | 7 / 8 (8, 0) | 1 |
| `split_ext` | misc/path_utils.c:96 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 13 / 15 (24, 8) | 2 |
| `mp_strip_ext` | misc/path_utils.c:113 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 10 / 14 (15, 0) | 4 |
| `mp_get_ext` | misc/path_utils.c:120 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 8 / 12 (13, 0) | 4 |
| `mp_path_is_absolute` | misc/path_utils.c:125 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 2 / 2 (9, 7) | 0 |
| `mp_path_join_bstr` | misc/path_utils.c:142 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 8 / 8 (21, 13) | 0 |
| `mp_path_join` | misc/path_utils.c:163 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 6 / 6 (12, 6) | 0 |
| `mp_getcwd` | misc/path_utils.c:168 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 1 / 19 (24, 5) | 18 |
| `mp_normalize_path` | misc/path_utils.c:190 | sensitive | 10000 | 9997 | 0 | 0 | 3 | 0.0% | 8 / 14 (24, 7) | 6 |
| `mp_path_exists` | misc/path_utils.c:276 | not shown sensitive | 10000 | 192 | 0 | 0 | 9808 | 0.0% | 0 / 3 (3, 0) | 3 |
| `mp_is_url` | misc/path_utils.c:289 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 15 / 15 (15, 0) | 0 |
| `mp_split_proto` | misc/path_utils.c:309 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 16 / 17 (17, 0) | 1 |
| `bstr_find0` | misc/bstr.h:285 | not shown sensitive | 10000 | 9844 | 0 | 156 | 0 | 1.6% | 0 / 1 (1, 0) | 1 |
| `rotl_u64` | misc/random.c:31 | sensitive | 10000 | 4494 | 0 | 5506 | 0 | 55.1% | 4 / 4 (4, 0) | 0 |
| `splitmix64` | misc/random.c:36 | sensitive | 10000 | 9164 | 0 | 836 | 0 | 8.4% | 12 / 12 (12, 0) | 0 |
| `mp_rand_seed` | misc/random.c:44 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 16 / 22 (24, 2) | 6 |
| `mp_rand_next` | misc/random.c:67 | sensitive | 10000 | 9181 | 0 | 819 | 0 | 8.2% | 23 / 23 (24, 0) | 0 |
| `mp_rand_next_double` | misc/random.c:85 | sensitive | 10000 | 9158 | 0 | 842 | 0 | 8.4% | 24 / 24 (24, 0) | 0 |
| `mp_rand_in_range32` | misc/random.c:92 | sensitive | 10000 | 4439 | 5142 | 419 | 0 | 55.6% | 24 / 24 (24, 0) | 0 |
| `worker_thread` | misc/thread_pool.c:51 | sensitive | 10000 | 4883 | 0 | 380 | 4737 | 3.8% | 4 / 24 (24, 0) | 20 |
| `thread_pool_dtor` | misc/thread_pool.c:115 | sensitive | 10000 | 1885 | 7687 | 428 | 0 | 81.2% | 9 / 19 (20, 0) | 10 |
| `mp_thread_pool_create` | misc/thread_pool.c:153 | sensitive | 10000 | 734 | 8508 | 0 | 758 | 85.1% | 16 / 24 (24, 0) | 8 |
| `thread_pool_add` | misc/thread_pool.c:181 | sensitive | 10000 | 0 | 10000 | 0 | 0 | 100.0% | 1 / 19 (19, 0) | 18 |
| `mp_thread_pool_queue` | misc/thread_pool.c:213 | sensitive | 10000 | 0 | 10000 | 0 | 0 | 100.0% | 1 / 16 (16, 0) | 15 |
| `mp_thread_pool_run` | misc/thread_pool.c:219 | sensitive | 10000 | 0 | 10000 | 0 | 0 | 100.0% | 1 / 16 (16, 0) | 15 |
| `mp_cond_signal` | osdep/threads-posix.h:171 | not shown sensitive | 10000 | 0 | 420 | 0 | 9580 | 4.2% | 0 / 0 (1, 0) | 0 |
| `mp_thread_set_name` | osdep/threads-posix.h:221 | not shown sensitive | 10000 | 9805 | 0 | 195 | 0 | 1.9% | 0 / 0 (9, 0) | 0 |
| `mp_waiter_wait` | misc/thread_tools.c:35 | sensitive | 10000 | 4801 | 0 | 450 | 4749 | 4.5% | 2 / 7 (7, 0) | 5 |
| `mp_waiter_wakeup` | misc/thread_tools.c:60 | sensitive | 10000 | 0 | 4823 | 408 | 4769 | 52.3% | 1 / 6 (6, 0) | 5 |
| `mp_waiter_poll` | misc/thread_tools.c:70 | sensitive | 10000 | 9579 | 0 | 421 | 0 | 4.2% | 1 / 2 (2, 0) | 1 |
| `cancel_destroy` | misc/thread_tools.c:101 | sensitive | 10000 | 1725 | 0 | 455 | 7820 | 4.5% | 1 / 20 (21, 1) | 19 |
| `mp_cancel_new` | misc/thread_tools.c:123 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 3 / 5 (5, 0) | 2 |
| `trigger_locked` | misc/thread_tools.c:136 | sensitive | 10000 | 1765 | 0 | 411 | 7824 | 4.1% | 1 / 13 (14, 1) | 12 |
| `mp_cancel_trigger` | misc/thread_tools.c:157 | sensitive | 10000 | 1789 | 0 | 437 | 7774 | 4.4% | 3 / 13 (14, 1) | 10 |
| `mp_cancel_reset` | misc/thread_tools.c:164 | sensitive | 10000 | 1728 | 0 | 392 | 7880 | 3.9% | 2 / 19 (20, 1) | 17 |
| `mp_cancel_test` | misc/thread_tools.c:187 | not shown sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 0 / 0 (0, 0) | 0 |
| `retrigger_locked` | misc/thread_tools.c:207 | not shown sensitive | 10000 | 6096 | 0 | 0 | 3904 | 0.0% | 0 / 11 (12, 1) | 11 |
| `mp_cancel_set_cb` | misc/thread_tools.c:213 | sensitive | 10000 | 5713 | 0 | 419 | 3868 | 4.2% | 2 / 6 (6, 0) | 4 |
| `mp_cancel_set_parent` | misc/thread_tools.c:222 | sensitive | 10000 | 5103 | 0 | 448 | 4449 | 4.5% | 6 / 10 (10, 0) | 4 |
| `mp_cancel_get_fd` | misc/thread_tools.c:243 | sensitive | 10000 | 7831 | 0 | 455 | 1714 | 4.5% | 5 / 9 (9, 0) | 4 |
| `mp_append_utf8_bstr` | common/common.c:228 | sensitive | 10000 | 7480 | 0 | 2520 | 0 | 25.2% | 1 / 2 (3, 0) | 1 |
| `mp_parse_escape` | common/common.c:242 | sensitive | 10000 | 9121 | 0 | 879 | 0 | 8.8% | 11 / 24 (24, 0) | 13 |
| `mp_append_escaped_string_noalloc` | common/common.c:299 | sensitive | 10000 | 8017 | 0 | 1983 | 0 | 19.8% | 21 / 24 (24, 0) | 3 |
| `mp_append_escaped_string` | common/common.c:337 | sensitive | 10000 | 8082 | 0 | 1918 | 0 | 19.2% | 22 / 24 (24, 0) | 2 |
| `mp_log2` | common/common.c:400 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 3 / 3 (10, 7) | 0 |
| `mp_round_next_power_of_2` | common/common.c:418 | sensitive | 10000 | 10000 | 0 | 0 | 0 | 0.0% | 12 / 13 (20, 7) | 1 |

For the functions checked before the models for `common/`, the high
out-of-contract shares have one cause each, read from the model's reasons: `ucdGraphemeJoins` (92.5%) indexes `s_joinRules[state]` with any `int`
`state`, while its caller passes only the 0 to 3 its own tables give;
`ucdLookup` (32.7%) indexes its first table with `cp >> 11` for code points
above U+10FFFF, which its callers never pass;
`rotl_u64` (55%) shifts by 64 for `k = 0` and by more for `k > 64`;
`mp_rand_in_range32` (55%) has `min >= max`, an assertion; `bstr_splice`
(43%) moves `start` past the end; `resize_append` (30%) aborts on sizes
near `SIZE_MAX`; `bstr_split_tok` (21%) gets null out-pointers. The rest
are mostly null `bstr`s passed to `memcmp` or pointer arithmetic, which C
leaves undefined even with length 0.

## Results on `common/`

Run: `make check-common` with `--jobs 2`, seed 1, 2,000 inputs per function,
at most 8 mutants per function, on a machine with other work. Wall time
65 min 58 s. Result: `pilot/common/check.json`, summary in
`pilot/common/check.txt`. Nothing disagrees.

Achates emits all **197** functions of `common/`. 29 functions of headers
are checked with them.

| Status | Functions of `common/` | Header functions |
| --- | ---: | ---: |
| checked and sensitive | 150 | 17 |
| checked, agreement not shown to be sensitive | 19 | 12 |
| disagrees | 0 | 0 |
| not checkable | 28 | 0 |

**Inputs:** 450,000 run through the model for 225 functions; 285,178
compared with the compiled C and equal; 29,525 aborts confirmed; 71,088
undefined in the model; 64,205 unsupported. The rest are 4 inputs without
end on both sides.

**Mutants:** 1,104 compiled, 799 caught, 305 survived. 189 of the survivors
have a statement removed, most often one that frees memory or writes a log
message that the input's log drops; they were not looked at one by one.

"Checked" says least where little was compared. Four functions have no
result compared, only aborts or stops: `mp_recorder_create`, `add_stat`,
`playlist_parse_file` and the header's `mp_cond_wait`. Five more have fewer
than 50 inputs compared: `encode_lavc_add_packet` (6), `mp_msg_uninit` (17),
`mp_msg_update_msglevels` (30), `mp_codec_to_av_codec_id` (45) and
`encode_lavc_add_stream` (48).

`make check-common-fast`, part of `make ci`, runs 13 functions on 1,000
inputs each: 9,949 compared, 0 disagreements, 76 of 95 mutants caught.

### Why 28 functions are not checkable

- 21 always reach a function of FFmpeg with no model here, or stop at a
  null pointer before it. In `av_common.c` and `av_log.c`:
  `mp_codec_params_to_av`, `mp_set_avctx_codec_headers`, `mp_set_av_packet`,
  `add_codecs`, `mp_add_lavc_decoders`, `mp_add_lavc_encoders`,
  `mp_get_lavf_demuxers`, `mp_get_lavf_protocols`,
  `mp_codec_from_av_codec_id`, `mp_codec_is_lossless`, `mp_free_av_packet`,
  `mp_codec_info_from_av`, `mp_codec_info_from_avcodecpar`,
  `avclass_item_name` and `check_library_versions`. In `common.c`:
  `mp_strerror_buf`. In `encode_lavc.c`: `encode_lavc_printoptions`,
  `find_codec_for`, `encode_lavc_stream_type_ok`,
  `mp_encoder_init_codec_and_muxer` and `mp_encoder_encode`.
- 2 need mpv's option tables (`mp_get_config_group`): `encode_lavc_init` and
  `mp_encoder_update_log`.
- 3 read a member that points to an object of FFmpeg, which the check makes
  null: `mp_encoder_get_mux_timebase_unlocked`, `encoder_2pass_prepare` and
  `mux_packet`.
- `encoder_destroy` takes a `void *`, for which the check has no record to
  make, and reads past the bytes it is given.
- `mp_set_avopts` takes a `char **` that it passes on.

### What the runs on `common/` found

Faults of Achates, now fixed: `*p += f(p)` and `p->x = f(p)` used the left
side as it was before the call; an object of a file taken in part had zeros
in place of its value (`m_option_type_msglevels`). No function of `misc/` or
`stream/` was affected.

Faults of the check, now fixed:

- `playlist_unshuffle`: `cmp_unshuffle` does not order the entries when some
  have an `original_index` of -1 and others do not, and C then gives no
  meaning to `qsort`. The model now stops unless the comparison orders the
  elements. A proof about this function needs the same hypothesis.
- `init_libav`: static storage was kept from one input to the next in C.
  Each input now has a process of its own.
- `write_term_msg`: 2 inputs, of which the first was looked at. Its `lev` is
  -3, and `log->partial[-3]` lies over the members `root` and `prefix` of the
  same object, so that the 7 bytes appended there leave the number 7 in
  `prefix`. C gives this no meaning; the model does, as the access stays in
  the object (see `docs/backend-report.md`). The function returned on both
  sides, and then the harness read the 7 as the address of a string and
  crashed. It now reports an address that is not mapped as a number, as the
  model does. The levels `msg.h` names start at 0; the callers were not
  looked at.
- `playlist_get_first_in_next_playlist` and
  `playlist_get_first_in_same_playlist`: 2 inputs each loop for ever in C as
  well. In all four an entry's `pl_index` is not its place in the list, so
  its neighbour is the entry itself. `playlist.h` rules that out
  (`pl->entries[pl_index] == this`), so this is not a bug of mpv, but a
  proof needs the invariant as a hypothesis.

## Every disagreement and failure, with its root cause

The final run has no input on which the model and the compiled C give
different results. Everything below was found by the check on the way
there, on `misc/` or on its fixtures, and is fixed or classified.

| # | Where | Input | Model | C | Root cause | Change |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `resize_append` | one of the first 20 inputs of the first run, `C P H<bytes> <append_min>`; the first six were run one by one and were fine, so it was one whose `size + append_min` fell between the machine's memory and 2^47 | the driver was killed by the kernel for lack of memory | not run then; for such a request `talloc_realloc_size` fails and mpv's `ta_xrealloc` aborts, unless the machine has that much memory | **Achates runtime**: `Mem.alloc` held any request below 2^47 bytes as an array of that many bytes. The named assumption `alloc-succeeds` is false for such a request on this machine | The model now makes no allocation of 2^26 bytes or more; such a request is `unsupported`. Not made exact: whether a large request succeeds depends on the machine's memory, which C does not fix |
| 2 | `add_indent` | `P H 100000` (and every large `indent`) | correct result after 2 minutes; 10,000 inputs did not finish in 15 minutes | correct result in microseconds | **Achates runtime**: `Mem.alloc` read the block count after pushing the new block, which kept the old array alive across the push and copied all blocks on every allocation, so a loop of calls with locals was quadratic | Read the count first. Regression test `many_calls_do_not_make_the_model_quadratic` |
| 3 | `add_indent` | `P H0a344234 1637373116` (1,467 inputs with `indent` above 100,000) | `fuel` | not run | **Limit of the check**: `add_indent` appends `indent` spaces one call at a time; an `int` near 2^31 needs that many rounds, and the model's fuel is 100,000 rounds per loop | None. By the rule, out of fuel is a failed check, so `add_indent` is reported as **disagrees**. On the 7,875 inputs that finished, model and C agree |
| 4 | all functions | any | | `cc1: fatal error: target/check/run/.../harness.c: No such file` | **Harness**: the harness is compiled in the unit's directory, and the work directory was relative | Paths made absolute |
| 5 | `mp_rand_in_range32` mutants | inputs with `min >= max` | `assert` | the forked child kept running after its parent was killed (two processes found at 100% CPU for 22 minutes by the coordinator) | **Harness**: a call expected to abort runs in a forked child; killing the harness at its time limit left the child running | Every run is in its own process group, killed as a whole at the end; `ulimit -t` and `ulimit -v` apply to every process it forks; `alarm` ends each call after 10 s, in parent and child |
| 6 | all with talloc inputs | mutants | | | **Harness**: the equivalence test (below) compared preprocessed text, which contains the harness's own path through talloc's debugging macros, and then compared against a stale file from an earlier run | Path normalised; a function's run directory is cleared before it is checked |
| 7 | fixture tests | | | `CLOCK_MONOTONIC undeclared` | **Harness**: with `-std=c11` the C library hides POSIX | The harness defines `_POSIX_C_SOURCE` before its first include unless the build defines `_GNU_SOURCE` |
| 8 | `bstr_xappend_asprintf` | input 6350, `C P H3f41…5c55 F43 fffc0ff71b8ace32`: `%.17f` of a NaN whose sign bit is set | `ok ret=3`, the buffer ends in `nan` | `ok ret=4`, the buffer ends in `-nan` | **Achates runtime**: Lean's `Float` keeps a single NaN (`Float.ofBits` drops sign and payload), so the model could not know the sign glibc prints, and the bytes it gave any stored NaN were not the bytes C stores (`0.0 / 0.0` has its sign bit set on x86-64) | Storing a NaN is `unsupported` in the runtime; `%f` of a NaN is `unsupported` in the `vsnprintf` model. Fidelity case `t_nan_bytes` |
| 9 | fixture `scan_into` | `%i` of `"\t 0B103003"` | `ok ret=1`, target 2 | `ok ret=1`, target 0 | **Check model**: `%i` of a `0b` prefix is binary in C23 and the number 0 in C17; the fixture is built with `-std=c11`, mpv under `_GNU_SOURCE`, so glibc gives the two different functions | `%i` of `0b` is `unsupported` in the `vsscanf` model, as the symbol called is not known |
| 10 | `eat_c`, `eat_ws` | none: they agreed | | | **Harness**: a `char **` moved by `*s += 1` was taken for a list of strings the function only reads, so where `*s` pointed after the call was not compared | `+=`, `-=`, `++` and `--` through a dereference count as a write; such a parameter is a cursor, compared after the call |

No disagreement was traced to a wrong external model or to real mpv
misbehaviour.

### Achates bugs fixed

| Bug | Fix | Test that would have caught it |
| --- | --- | --- |
| `Mem.alloc` copied the whole block array on each allocation (quadratic run time for loops that call functions with locals) | `lean/Achates/Memory.lean`: read the block count before the push | `check::tests::many_calls_do_not_make_the_model_quadratic` (fixture `many_calls`, 270,000 calls): the driver stalls with the old code, a few seconds with the fix |
| The model tried to hold allocations up to 2^47 bytes, exhausting the machine's memory | `Mem.allocLimit = 2^26`, used by `Mem.alloc` and `ta_realloc_size`; the `alloc-succeeds` assumption text in every emitted definition says so (`pilot/misc` re-emitted) | `resize_append` on `misc/` in `make check-misc`; no small fixture, because the old failure is the machine running out of memory |
| A stored NaN got the bytes of Lean's one NaN, not those C stores | `Mem.store` and `Mem.storeList` are `unsupported` for a NaN (`CVal.noBytes`) | `emit::tests::t_nan_bytes`; row 8 above |

None changes an emitted definition's text other than its assumption
comment; all change what the runtime does.

## Sensitivity

This section reads the mutants of the run before the models for `common/`
(85 functions, 892 mutants compiled, 719 caught). The run above has 1,713
compiled, 1,078 caught and 635 survivors; the new survivors were not looked
at one by one.

| | Mutants |
| --- | ---: |
| candidates (every change the operators can make in the checked functions and their same-file callees) | 1,159 |
| generated (at most 24 per function) | 949 |
| set aside as equivalent (preprocessed text unchanged) | 46 |
| compiled | 892 |
| did not compile | 11 |
| **caught** | **719** (81% of compiled) |
| caught only by running past the time limit | 0 |
| survived | 173 |

The 46 equivalent mutants are all in `#if` branches this build does not
compile: `HAVE_DOS_PATHS` in `mp_basename_bstr` (32, counted once per
function whose run planted them) and `mp_path_is_absolute` (7), and the
`#else` of `HAVE_MEMRCHR` in `bstrrchr` (7). The argument is mechanical: the
preprocessor's output, with the copy's path read as the original's, equals
the original's, so the compiler sees the same program.

Of the 173 survivors, 113 are in a callee, planted while checking a caller:
68 in `bstr_splice` (callers pass it only non-negative, in-range bounds, so
its negative-index and clamping code is never reached from them; checked on
its own, `bstr_splice` caught all 16 of its mutants), 14 in
`resize_append`, 7 in `bstr_xappend_vasprintf` (from
`bstr_xappend_asprintf`; the same seven survive in its own check, below),
7 in `split_ext`, 6 in `bstrcasecmp`, 4 in `bstr0`, and 7 more. They are not
examined one by one and should be read as **unexplained** beyond that.

The 60 survivors in the checked function's own text, each examined:

| Function | Line | Change | Why it survives |
| --- | --- | --- | --- |
| `bstrcmp` | bstr.c:33 | `&&` → `\|\|` | Equivalent on glibc: with one length 0, `memcmp` is called with length 0 and returns 0, as not calling it does |
| `bstrcmp` | bstr.c:39 | `>` → `>=` | Equivalent: equal lengths returned 0 on line 37 |
| `bstrcasecmp` | bstr.c:50, 56 | same two | Same arguments, with `strncasecmp` |
| `bstrtoll` | bstr.c:178 | `51` → `52` | Equivalent: a larger buffer, of which at most 51 bytes are used |
| `bstrtoll` | bstr.c:179 | `50` → `51` | Not equivalent (and writes `buf[51]`, out of bounds): differs only for a string with more than 50 bytes of number after leading blanks. **Generator gap**: number text is at most 29 bytes |
| `bstrtoll` | bstr.c:181 | `0` → `1` | Equivalent: `strtoll` stops at the byte 1 as at the byte 0, and nothing reads past it |
| `bstr_decode_partial_utf8` | bstr.c:272, 288 | constants | unexplained |
| `bstr_validate_utf8` | bstr.c:321 (4) | the guess for a cut-off sequence, `bytes > 1 && s.len < 6` | unexplained; the guess only changes which of two negative codes is returned for some invalid tails |
| `resize_append` | bstr.c:364 | assertion dropped | Unreachable from inputs the harness can build: a `bstr` it makes never has `len` above its allocation's size |
| `resize_append` | bstr.c:365–368 (8) | growth amount and the `SIZE_MAX / 2` limit | **Observation gap**: they change only how much room is allocated, which the check does not observe (a talloc buffer's start is "elsewhere" and its size is not printed), or the limit above 2^63, where the model is `unsupported` and C aborts either way |
| `bstr_xappend` | bstr.c:378 | `+ 1` → `+ 2` | Observation gap: one more byte of room |
| `bstr_xappend` | bstr.c:381 | terminator dropped | **Observation gap**: the byte after `len` of a talloc buffer is not observed. A real difference to callers that use the buffer as a C string |
| `bstr_decode_hex` | bstr.c:444 | `/` → `*` (initial capacity) | Observation gap: room only |
| `bstr_decode_hex` | bstr.c:453 | `talloc_free(arr)` dropped | Equivalent in what can be observed: a leak |
| `bstr_cut` | bstr.h:230 (2), 233 | `<` → `<=`, `0` → `1`, `>` → `>=` | Equivalent: at the boundary both branches set `n` to the value it has |
| `ms_bom_guess` | charset_conv.c:59 (2) | loop bound 3 → 4 | Reads `utf_bom[3]`, out of bounds (undefined); survives because the neighbouring memory is not a prefix of any input |
| `ucdLookup` | codepoint_width.c:622 | `cp >> 0` → `cp << 0` | Equivalent: a shift by 0 |
| `is_valid_partial_sequence` | codepoint_width.c:670–676 (5) | range bounds of UTF-8 continuation checks | unexplained; probably inputs that hit exactly the bounds (0x80, 0x90, 0x9F, 0xBF) in that position are too rare |
| `term_disp_width` | codepoint_width.c:737, 750, 761 | constants, `w = 2` dropped | unexplained |
| `mp_natural_sort_cmp` | natural_sort.c:28 | `&&` → `\|\|` | probably equivalent (when one string ends, the next comparison in the loop returns the same result as the code after it); not proven |
| `mp_path_strip_trailing_separator` | path_utils.c:88 | `len > 0` → `len >= 0` | Reads `path[-1]`, out of bounds (undefined); survives because that byte is not `/` |
| `split_ext` | path_utils.c:105 (2) | `dot_pos < 0` → `<= 0` / `< 1` | Equivalent: leading dots were removed, so a dot is never at 0 |
| `mp_strip_ext` | path_utils.c:115 | `{0}` → `{1}` | Equivalent: `root.start` is not used when `root.len` is 0 |
| `mp_split_proto` | path_utils.c:314 | `&(bstr){0}` → `{1}` | Equivalent: a dummy target that is written and dropped |
| `bstr_sscanf` | bstr.c:251 | `va_end(va);` dropped | Undefined in C (a list started and not ended), and no change on x86-64, where `va_end` does nothing. The model would report it; the check runs mutants in C only |
| `bstr_sscanf` | bstr.c:252 | `talloc_free(ptr);` dropped | Equivalent in what can be observed: a leak |
| `bstr_xappend_asprintf` | bstr.c:389 | `va_end(ap);` dropped | As for `bstr_sscanf` line 251 |
| `bstr_xappend_vasprintf` | bstr.c:402 | `va_end(copy);` dropped | As for `bstr_sscanf` line 251 |
| `bstr_xappend_vasprintf` | bstr.c:407 (4) | `avail < 1` → `<= 1` or `< 2`, `size + 1 > avail` → `size + 2 >` or `>=` | **Observation gap**: each only makes the function grow the buffer and print a second time where the first print already fit, so the text and length are the same and only the room differs |
| `bstr_xappend_vasprintf` | bstr.c:408 | `size + 1` → `size + 2` (growth) | Observation gap: one more byte of room |
| `bstr_xappend_vasprintf` | bstr.c:409 | `size + 1` → `size + 2` (the second print's limit) | Equivalent: the output is `size` bytes and a terminator either way |
| `eat_ws` | json.c:70 | `while (1)` → `while (2)` | Equivalent |
| `canonicalize` | language.c:250 | `sizeof(langmap[0])` → `sizeof(langmap[1])` | Equivalent: the same size |
| `mp_match_lang` | language.c:275 | `int score = 0` → `1` | Equivalent: the start value survives only when the first part does not match, and then the score is negative and does not beat `best_score`, which starts at 0 |
| `mp_match_lang` | language.c:299 | `talloc_free(ta_ctx);` dropped | Equivalent in what can be observed: a leak |

Not one survivor was deleted or hidden; all are in `check.json` with file,
line, column and text.

## Named assumptions

| Assumption | Exercised? | Outcome |
| --- | --- | --- |
| `cmp-byte-difference` (`memcmp`, `strcmp`, `strncmp` return the byte difference; C fixes only the sign) | yes: 24 checked functions carry it; `bstrcmp` and `bstrcmp0` return `memcmp`'s result directly, with results such as 135 and -160 on 10,000 inputs each | **confirmed** for glibc on x86-64 as compiled here. The model was kept exact for this platform rather than the comparison relaxed to signs, because the Rust side will be compared against this C, not against every C |
| `talloc-model` | yes: `resize_append`, `bstr_xappend`, `bstr_decode_hex`, `add_indent`, `bstr_xappend_asprintf`, `bstr_xappend_vasprintf`, `bstr_sscanf`, `mp_match_lang`, `bstrdup0` and `bstrto0` carry it, the last ones through the runtime's `ta_xstrndup` | consistent on every compared input (allocation, reallocation, parent ownership; destructors were not reached) |
| `alloc-succeeds` | yes | **refuted** for requests of terabytes (row 1 above); the model now covers only requests below 2^26 bytes and calls larger ones `unsupported` |
| `signed-zeros` (`-fno-signed-zeros`) | yes: `mp_rand_next_double`, 9,158 compared | consistent; no zero results of either sign arose there. In `common/` 564 inputs of 5 functions have a result that depends on the sign of a zero, and C agreed with one of the two each time |
| `sequential-atomics` | only with one thread | the functions that rely on it are now run, each alone in its process, so that nothing tests the order between threads |
| `external-order` | yes: `worker_thread`, `mp_dispatch_lock` and `mp_dispatch_unlock`, and 32 checked functions of `common/` | consistent, with the outside calls that have a model |
| `external-reads` (`strncasecmp`, `strcasecmp`, `memrchr` write nothing) | yes: `mp_match_lang`, the one function that relies on it, 10,000 compared, with the check's models of the three | consistent; the models write nothing, and the compiled C agreed on every input |
| `block-numbering` | no | no function of `misc/` relies on it |
| glibc's C23 `strtoll` (`0b` accepted; `docs/research/c2rust.md`) | yes: 9 of `bstrtoll`'s inputs start with `0b` or `0B`, a binary digit, and base 0 or 2 | **confirmed**: the C23 model agrees on all; with the C17 model (`AchatesCheck.Models.strtollC17`) put in its place by hand, the check reports 9 disagreements, the first `"\t 0B0012..."` base 0, where C17 reads 0 and C23 reads 1 |

## Suspected mpv misbehaviour

None found by the check. Recorded for completeness, already known and
visible here as undefined inputs, not as disagreements: `rotl_u64(x, 0)`
shifts right by 64 (`misc/random.c:33`), undefined in C; the model reports
it on every input with `k = 0`.

## What "checked" means

A function reported **checked and sensitive** ran on 10,000 generated
inputs; on every input the model gave a defined result for, the compiled
mpv C (built with mpv's own flags, linked against `libmpv.a`) returned the
same value and left every observed object the same; every assertion
failure in the model was an abort in C; and at least one planted bug in the
C changed what the check saw.

It does **not** mean:

- that the two agree on all inputs: only on these, from one generator, with
  its gaps (lengths up to 129 bytes, number text up to 29 bytes, talloc
  room up to 40 bytes, one input object per pointer, and, records apart, never aliasing between
  parameters);
- anything about inputs the model calls undefined or unsupported: those are
  not run in C at all, and for some functions they are most inputs;
- that what is not observed agrees: the room in a talloc buffer, the byte
  after a `bstr`'s length, `errno`, timing, and output through anything
  other than parameters and the result;
- that the external models are right beyond what the inputs reached;
- for a function that takes `printf` or `scanf` arguments, anything about
  formats outside the check's two tables (54 and 37 formats), or about the
  conversions its models call `unsupported` (`%e`, `%g`, `%p`, `%lf`, ...);
- anything about the functions that are not checkable, or about what
  happens between threads.

A survivor in the table above is a place where a bug could hide from this
check; an unexplained one is a place nobody has shown it cannot.

## What to build next

1. Observe a talloc buffer's size and the byte after a `bstr`'s length, so
   that the capacity and terminator survivors become catchable (or are
   shown equivalent for callers).
2. Models of what FFmpeg's tables and objects give (`av_codec_iterate`,
   `avcodec_parameters_alloc`, `av_packet_unref`), which would bring most of
   the 28 functions of `common/` that are not checkable into reach.
3. Inputs with aliasing between pointer parameters, and lengths beyond 129
   bytes for functions with fixed buffers (`bstrtoll`'s 51 bytes).
4. A cheaper loop model in the runtime, so that `add_indent`-style inputs
   can run further than 100,000 rounds; and a generator that bounds count
   parameters it can see are loop bounds, recorded per function, instead
   of a blanket limit.
5. Make the 113 unexamined callee survivors and the unexplained own ones
   either caught (targeted inputs) or argued equivalent.
6. Inputs on which `node_array_add` and the `node_map_add*` functions
   return, as all of theirs abort or stop; and the floating-point
   conversions of `vsscanf` (`%lf`, as mpv's own callers of `bstr_sscanf`
   use), which need a correctly rounded decimal-to-binary conversion and
   glibc's handling of partial input.
