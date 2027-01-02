# Equality theorems between mpv's C and the rmpv port: generator and results

This is the last step of the pilot (`docs/pilot.md`, question 4): from a C
function of mpv's `misc/` as Achates emits it and its Rust counterpart as
Aeneas translates it, state the theorem that the two are equal, try to prove
it without a person, and count.

```sh
make equiv         # regenerate the statements, search, build (about 20 min from an empty cache, 20 s with nothing changed)
make equiv-stream  # the same for mpv's stream/ into equiv/stream (about 175 min of tries from an empty cache at --jobs 1); run make equiv first
make equiv-common  # the same for mpv's common/ into equiv/common; run make equiv first
make equiv-build   # only check the committed proofs and their axioms (about 15 min when every module changed)
```

| Path | Content |
| --- | --- |
| `src/equiv/` | `achates equiv`: name mapping, templates, the search (`search.rs`), the worker pool (`prove.rs`), the cache (`cache.rs`) |
| `equiv/` | The bridge Lake project (`equiv/README.md`): both sides, the correspondence library, the tier scripts and lemmas |
| `equiv/Equiv/Proved/`, `equiv/Equiv/Proved.lean` | Generated: one module for each theorem some tier proved, with that tier's script and budget, then a check of the proof's axioms; `Proved.lean` imports them all. Built by `make equiv-build`. |
| `equiv/Equiv/Trees.lean` | Generated: the relations of tagged trees (`struct mpv_node` against `MpvNode`) that the comparisons' theorems take |
| `equiv/Equiv/Structs.lean` | Generated: the relations of `misc/`'s structs in memory and as values returned (`struct mp_rand_state` against `MpRandState`) |
| `equiv/Equiv/Strings.lean`, `equiv/Equiv/Strings/` | Generated: one `StaticStr` theorem for each string literal a call of `__assert_fail` passes, in parts of at most 8 (`Part<k>.lean`) that `Strings.lean` imports |
| `equiv/stream/` | Generated: the same files for `stream/`, its proofs in `StreamEquiv/Proved/`, its struct relations in `StreamEquiv/Structs.lean`, its strings in `StreamEquiv/Strings.lean`, and in `StreamEquiv/Stated/` the contracts a theorem states for the callees it calls through a pointer, as definitions in a module of its own |
| `equiv/common/` | Generated: the same files for `common/`. [equiv-common.md](equiv-common.md) has its results, per function, and the plan for the rest |
| `equiv/open/Open.lean` | Generated, not built: every open theorem, stated, with the script of its last try and that try's first error |
| `equiv/results.json`, `equiv/summary.txt` | Generated: what happened to each of the 180 C functions, with each theorem's tries |
| `equiv/tiers.json` | Generated: the search cache, per theorem the outcome, tries, budgets and times under a key of what they depend on |

## Status now: 127 of 127 proved in `misc/`, 151 of 151 in `stream/`, and none left that assumes something of mpv's own paired functions

This round, close (`equiv-close`, from main at the second opens round,
e6f8855), took the 35 theorems of `stream/` that assumed that mpv's own
functions behind a pointer (each backend's `open`, `fill_buffer`, `seek`,
`get_size` and `write_buffer`) do what the port's do. Each of them now has
a second theorem, its *closed* one, that does not assume this. It is proved.

**What the theorems of `stream/` still assume, in plain words.**

1. *The outside does what it is said to do.* The C library, FFmpeg, mpv's
   host and mpv's functions outside `misc/` and `stream/` keep their
   contracts (`Equiv/Host.lean`, `Equiv/Contracts.lean`). A closed theorem
   takes them as one hypothesis, `h_host`: `IoHost` (18 contracts) or
   `OpHost` (those, 44 more, and some limits).
2. **The outside gives the same answer to the same question for the whole
   run**, except in the theorems named `_seen` (below). A contract holds for every state of the world, so a C callee's
   answer depends on its arguments alone. For `read` that is the descriptor
   and the length. A file of 1,000,003 bytes gave 8 calls of `read`, and 1
   of them repeats an earlier call (`read (3, buf, 131072)`) and gets other
   bytes: the theorems say nothing of that run. A file of 1,501 bytes gave 11
   calls and no such repeat. So small files are covered, larger ones often
   not, and neither is a cancel in the middle of a run. 47 of
   the 151 functions can ask the outside one thing more than once in a run, by
   a loop or by several calls, and so are touched by this: all 35 with a
   closed theorem and 12 others (`contract-check/repeat_calls.py`, an upper
   bound).
   28 of the 47 have a second theorem that does not assume it, and so do 20
   of the 35 closed ones: all that read, seek, write or ask for a size, up to
   `stream_read` and `stream_read_complete`. See "A world that goes on
   between calls", below. The other 19, and 15 closed theorems, still assume
   it: what opens a stream and `control`. What they need is in
   `docs/equiv-handoff.md`, "Lifting the frozen world".
3. *The C run ends*, for the 14 closed theorems of functions that open a
   stream (`RunEnds`). One setting of mpv's does not end: cookies are on,
   and the file of cookies is a URL that `stream_lavf.c` opens, alone or behind
   `slice://` or `aes-ctr://`. See "Facts about mpv", below.
4. *The arguments are what mpv passes*, and are not too large: the table of
   left-out calls, below. The C model refuses an allocation of 64 MiB, so
   the bounds are the model's and not mpv's.
5. *An AES object has one key.* `aesInit` and `aesCrypt` name one key for
   one C pointer. A run in which one object gets a second key is left out,
   and so is one in which `av_aes_alloc` gives an address again, after a
   free, for an object with another key.
6. *No program checks these:* how a statement names the world's objects
   (`names_kept`, `null`, `keyed`, `ciphers_kept`, a free choice), and the
   limits on sizes (`path`, `lines`, `texts`, `ring`, `AsksRoom`). See "No run
   can check these", below.

No proof depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`, and no theorem proved before is lost. The port did not change
(rmpv 2651abb).

| Selection | Proved, of the paired functions | Free of assumptions about paired functions, before | Now |
| --- | ---: | ---: | ---: |
| `misc/` | 127 of 127 | 127 | 127 |
| `stream/` | 151 of 151 | 116 | 151 |

Of the 151, 116 have one theorem, which never assumed such a thing, and 35
have two: the open one, which is stated for any functions behind the
pointers that do what the port's do, and the closed one, which is about
mpv's own. `results.json` has the closed theorem in the row of its function
(`closed`). The closed one counts. It does not take the place of the open
one, because it is proved from it. The brief of this round had 34 and 117:
its search did not look for `AllStill`, which `open2` of `stream_concat.c`
took.

**Calls that mpv makes and the theorems leave out.** The table in the next
section, "Status after the second opens round", is still right, and these
come with it:

| Theorem | Left out | Calls of mpv's |
| --- | --- | --- |
| the 47 of `repeat_calls.py`, and so all 35 closed ones | a run in which the outside answers one question in two ways (point 2) | common: any file read to its end that is longer than the buffer |
| the 14 that open a stream, closed | a run that does not end (point 3) | one setting; mpv crashes there |
| `stream_aes_ctr.c`'s, and all that may open such a stream | a second key for one object or address (point 5) | none in one stream: `parse_url` allocates one object and sets one key. Two streams one after the other may get one address |
| all that take a URL or a file name | the bound of 1 MiB is 8 bytes tighter | as before |
| `mp_parse_content_disposition` | as before: a header with no `filename*` | the change of the C model that would close it breaks too much (below) |

**How the assumption went away.**

* *More fuel changes no run* (`FuelMono`) is proved of the emitted code, by a
  tactic that walks a definition (`fuel_mono`, `tree_fuel`). It was an
  assumption (`h_close`, and a clause in each `All`).
* `io n` (`StreamEquiv/Io.lean`) is mpv's functions with fuel for `n` calls
  inside one another. `io_all` (`IoAll.lean`) proves `AllFill`, `AllSeek`,
  `AllSize`, `AllStill` and `AllWrite` of them, by induction over the depth of
  a stream: a slice reads the stream it wraps.
* An `open` calls `stream_create_with_args` again, and no depth bounds
  that. So the opens go by the fuel (`Op.lean`, `OpAll.lean`): a run
  of mpv's opens with fuel `n` that ends agrees with the port, and so does one
  with `n + 1`. `op_closed` gives the theorem for each run that ends.
* The generator writes the closed theorems (`src/equiv/closed.rs`), from the
  open statement: it tells the two forms apart by the families the binders
  name, and looks each contract up in `IoHost` or `OpHost`. The proof is
  one term. Where an open theorem gives no closed one, it says why.

**Do the contracts hold together?** `StreamEquiv/WorldHolds.lean` proves in
Lean that they do: `all_contracts` gives all of `OpHost`, and `IoHost` in
it, in one world, with one naming, one memory and one state. So no two of
them contradict one another. A contract also holds of a call that is
undefined, so a world could be a trick. `StreamEquiv/WorldRun.lean` therefore runs
mpv's C in that world, and `#guard_msgs` checks what comes out. A run counts
only if this one world gives all of it:

| URL | What the C does there | Counted |
| --- | --- | --- |
| `http://example.invalid/a` | opens through `stream_lavf.c`, reads, closes. No allocation of its own and no context is left | yes |
| `memory://hello`, `hex://68656c6c6f` | open, read, close | yes |
| `nothing://a`, `/a/file`, `env://HOME` | do not open, and leave nothing | yes, as failures |
| `slice://2-6@http://example.invalid/a` | stops at a call the world leaves undefined | no |

The first run is what the round was asked for. This world does not cover:
a file that opens (each call of the system fails in it), a client's
protocol, a variable of the environment that is set, cookies, and what
needs `m_option_parse`, `strtol`, `snprintf` or the cipher (`slice://`,
`aes-ctr://`), which it leaves undefined. Its network gives the byte `x` for
ever, so it has nothing of point 2. The runs are runs, not proofs. The
contracts' part is a proof.

Two pairs were found false together, or alone, on the way:

* `Host.avioClose` with `Host.avioOpen2` (the opens round found it): the
  contract now says that `avio_close` frees the context's block, and writes no
  other. `free_stream` has the context as one more root that it frees.
* `AllOpen` is false of mpv for the setting of point 3, so the 14 open
  theorems had a hypothesis that was not true of mpv. The closed ones do not
  take it.

**Facts about mpv that the work showed.**

* **An endless recursion.** With cookies on (`--cookies`) and
  `--cookies-file` a URL that goes to `stream_lavf.c`, opening any such stream
  reads the file of cookies, which opens a stream of `stream_lavf.c`, which
  reads the file of cookies. mpv's compiled code goes 9,800 calls deep and
  crashes with a stack overflow. `slice://` and `aes-ctr://` around such a URL do
  the same. A local file, or cookies off, ends.
  `contract-check/cookies_loop_check.c` shows all five, with a cap on the
  depth. By its form, `RunEnds` leaves out the runs that never end and
  nothing else. This setting is the only one found, by reading every caller
  of `stream_create*` and `stream_read_file*`; that there is no other is not
  proved. The port recurses in the same way, and so overflows its stack too.
  That is read from its text; the theorem says nothing of the run.
  `stream_curl.c` has the same cycle, and the port does not have that
  backend.

**The closed theorems.** Each is `Equiv.StreamGen.<name>_closed`, in
`StreamEquiv/Proved/<name>_closed.lean`. The heartbeats are those of its own
proof, which stands on the open theorem and the induction:

| Function | Contracts | Takes that the C run ends | Heartbeats | Seconds |
| --- | --- | --- | ---: | ---: |
| `load_cookies_from` (`cookies.c`) | `OpHost` | yes | 54,264 | 9.9 |
| `cookies_lavf` (`cookies.c`) | `OpHost` | yes | 54,634 | 9.3 |
| `stream_create_instance` (`stream.c`) | `OpHost` | yes | 20,517 | 6.8 |
| `stream_create_with_args` (`stream.c`) | `OpHost` | yes | 40,030 | 7.5 |
| `stream_create` (`stream.c`) | `OpHost` | yes | 40,325 | 8.3 |
| `open_output_stream` (`stream.c`) | `OpHost` | yes | 41,704 | 7.5 |
| `stream_read_unbuffered` (`stream.c`) | `IoHost` | no | 200 | 3.3 |
| `stream_read_more` (`stream.c`) | `IoHost` | no | 229 | 2.6 |
| `stream_read_partial` (`stream.c`) | `IoHost` | no | 209 | 23.5 |
| `stream_read_char_fallback` (`stream.c`) | `IoHost` | no | 176 | 2.6 |
| `stream_read` (`stream.c`) | `IoHost` | no | 213 | 2.6 |
| `stream_peek` (`stream.c`) | `IoHost` | no | 216 | 2.7 |
| `stream_read_peek` (`stream.c`) | `IoHost` | no | 248 | 3.0 |
| `stream_write_buffer` (`stream.c`) | `IoHost` | no | 219 | 3.3 |
| `stream_skip_read` (`stream.c`) | `IoHost` | no | 178 | 2.5 |
| `stream_seek_unbuffered` (`stream.c`) | `IoHost` | no | 257 | 2.9 |
| `stream_seek` (`stream.c`) | `IoHost` | no | 345 | 2.5 |
| `stream_seek_skip` (`stream.c`) | `IoHost` | no | 345 | 2.8 |
| `stream_skip_bom` (`stream.c`) | `IoHost` | no | 343 | 3.3 |
| `stream_read_complete` (`stream.c`) | `IoHost` | no | 477 | 2.6 |
| `stream_read_file` (`stream.c`) | `OpHost` | yes | 53,632 | 9.2 |
| `stream_read_file2` (`stream.c`) | `OpHost` | yes | 53,738 | 8.8 |
| `fill_buffer` (`stream_aes_ctr.c`) | `IoHost` | no | 270 | 2.6 |
| `seek` (`stream_aes_ctr.c`) | `IoHost` | no | 373 | 2.4 |
| `open2` (`stream_aes_ctr.c`) | `OpHost` | yes | 46,449 | 8.3 |
| `fill_buffer` (`stream_concat.c`) | `IoHost` | no | 421 | 2.5 |
| `seek` (`stream_concat.c`) | `IoHost` | no | 373 | 3.1 |
| `open2` (`stream_concat.c`) | `IoHost` | no | 209 | 2.9 |
| `stream_concat_open` (`stream_concat.c`) | `OpHost` | yes | 40,624 | 7.6 |
| `mp_setup_av_network_options` (`stream_lavf.c`) | `OpHost` | yes | 57,171 | 10.8 |
| `open_f` (`stream_lavf.c`) | `OpHost` | yes | 65,944 | 12.4 |
| `stream_memory_open` (`stream_memory.c`) | `OpHost` | yes | 40,607 | 7.1 |
| `fill_buffer` (`stream_slice.c`) | `IoHost` | no | 253 | 3.2 |
| `seek` (`stream_slice.c`) | `IoHost` | no | 373 | 2.5 |
| `open2` (`stream_slice.c`) | `OpHost` | yes | 61,539 | 10.4 |

**Theorems whose statement changed.** An open theorem and its closed one
say the same of the result.

| Theorem | Assumes now | Says now |
| --- | --- | --- |
| the 35 closed ones, against the open ones | none of `AllOpen`, `AllFill`, `AllSeek`, `AllSize`, `AllStill`, `AllWrite`, `h_close`. In their place `h_host`, which has a few contracts the function does not need, and for the 14 that open a stream that the C run ends | the same, of mpv's own functions |
| `close_f` of `stream_lavf.c`, `free_stream`, the `s_close` of slice, AES and concatenation | the new `avioClose`. A stream without a `close` has no context (`CloseFits`) | more: the context's block is freed |
| `open_s`, `open_mpv`, `s_open`, `mf_stream_open`, `open_f` of `stream_avdevice.c` | more: the stream is one just made (`Newborn`), not any stream | more: the whole of `OpenLeft`, so each block that was there is as it was |
| the other opens over `Newborn` | more: the stream's `info` pointer, that the URL has no NUL, and 8 bytes more room for the URL | the same |
| `stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `load_cookies_from`, `cookies_lavf`, `mp_setup_av_network_options` | more: the URL or name is shorter than 1 MiB less 8 bytes | the same |
| `open_f` of `stream_lavf.c` | three of its hypotheses are in `Newborn` now. `h_path` is 8 bytes tighter | the same |
| `get_size` of `stream_lavf.c` | the new `avioSize` | more: nothing of the stream changes, its context too (`Stays`) |
| `parse_url` | the same | more: the new path is no longer than the old one |
| `write_buffer` of `stream_file.c`, and all that take `write` | the new contract, which asks more of the callee's result and less of the buffer (below) | the same |

`avio_size` was found to change no byte of the context in the opens round,
which did not take it into the contract. Without it `AllStill` does not
follow, so the contract says it now. `avio_context_check.c` checks it
at 249 calls. libavformat's interface does not promise it.

**The new and changed contracts, and their checkers.** All ran on the real
code again at the end:

| Contract or hypothesis | In plain words | Checker |
| --- | --- | --- |
| `Host.avioClose` | returns what the world says, frees the context's block, writes no other byte | `contract-check/avio_context_check.c`: 249 calls, 0 against. Planted: the old claim, 10 against (`PLANT_CLOSE`) |
| `Host.avioSize` | changes no byte of the context | the same. Planted: a seek in its place, 104 of 258 against (`PLANT_SIZE`) |
| `Host.write` | returns -1 to `len`, reads the first `len` bytes alone, writes none | `contract-check/write_check.c`: 14 calls, 0 against. Planted: 2 |
| `HeldBy`, `Clan` | a stream's texts, log and options hang under the stream | `struct-check/close_tree_check.c`: 9 streams and the 11 they keep, 0 claims fail. Five planted bugs: 161, 12, 10, 9 and 2 fail |
| `EnvFits` | a variable of the environment is shorter than 1 MiB | `contract-check/env_fits_check.c`: Linux refuses a string of 128 KiB or more to a new program, 14 runs, 0 differ. Planted: 6. Not covered: a program that embeds libmpv and calls `setenv` |
| `RunEnds` | the C run ends | `contract-check/cookies_loop_check.c`: the setting where it does not, 5 settings, 0 differ. Planted: 3 |
| point 2 | who is touched | `contract-check/repeat_calls.py`: reads the emitted C, an upper bound |

**No run can check these:**

* `h_names_kept`, `h_null`, `h_keyed`, `h_ciphers` (fields `names_kept`,
  `null`, `keyed`, `ciphers_kept`): they say how the statement names the
  world's objects, and are a free choice of whoever uses the theorem. There
  is no code behind them. `all_contracts` shows that one choice meets them all.
* `h_path` (`path`), `lines`, `texts`, `h_alloc` (`AsksRoom`), `ring`: limits on
  an option, on a server's answer, or on the size of a file. mpv does not
  keep them; the model needs them.

**`NULL + 0`, tried and dropped.** With `Ptr.add` giving NULL for `NULL + 0`,
as C2y has it, a defined `p + i` no longer means that `p` points to an
object. The library's lemma for that (`run_add_ok_obj`) becomes false, and
36 files use it, more than 50 times. That is a round of its own, so the
runtime is as it was and `mp_parse_content_disposition` still says
nothing of an ordinary header.

**The library.**

| Module | Content |
| --- | --- |
| `Equiv/AvioClose.lean`, `HostWrite.lean` | the end of a context; a `write` of a whole buffer |
| `StreamEquiv/PlainOpen.lean` | the opens that set no backend |
| `StreamEquiv/TreeStill.lean`, `BstrFill.lean`, `TreeWrite.lean` | each backend's `get_size`, `seek`, `fill_buffer` and `write_buffer` in the form the `All` families ask for |
| `StreamEquiv/Io.lean`, `IoAll.lean` | mpv's own reads, seeks, sizes and writes, and the induction over the depth |
| `StreamEquiv/Op.lean`, `OpAll.lean` | mpv's own opens, and the induction over the fuel |
| `StreamEquiv/World.lean`, `WorldHolds.lean`, `WorldRun.lean` | the one world |

**Checks.** Both selections were searched whole. The first search of
`stream/` found a theorem that this round had lost, `write_buffer` of
`stream_file.c`: the struct tier could not meet the new premise of `write`.
A new step (`Equiv/HostWrite.lean`) does, the statement is as it was, and the
second search proves all 151. `lake build Equiv StreamEquiv` builds both
libraries, and `--no-build` finds nothing to do. The code gates pass. Of the
hygiene gates only the link check fails, on links to github.com, which
refuses this machine.

## Status after the second opens round: 127 of 127 proved in `misc/`, 151 of 151 in `stream/`

The close round ("Status now") closed what this section leaves open about
`AllOpen`, `AllFill`, `AllSeek`, `AllSize`, `AllStill`, `AllWrite` and `h_close`,
and changed the contracts `avioClose`, `avioSize` and `write`. The table of
left-out calls stands.

This round, opens (`equiv-opens`; an earlier round had the same name,
"Status after the opens round"; from main at the fourth ring round,
ff0eeeb, merged with main at the net round, 7affcb5, before its last
searches), took the last 18 paired functions of `stream/` that had no owner: the
functions that make a stream. All 18 are proved, so every function of
`misc/` and `stream/` that is paired with a Rust function has a proved
theorem. `stream/` is at 151
of 151 generated theorems (151 of the 151 functions
paired with a Rust function, three of them `common/`'s); `misc/` is as main
left it. No theorem
proved before is lost, and no proof depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`.

The port changed (rmpv, branch `equiv-opens`): the `close` of a slice, an
AES stream and a concatenation dropped the streams it wraps without the
world's `talloc_free`, so a client's registration leaked. The C code frees
them. The port now does too, with a difftest that fails without the fix.
The outputs belong to that port.

| Selection | Main | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 127 of 127 | 127 of 127 | 127 of 127 |
| `stream/` | 133 of 137 | 151 of 151 | 151 of 151 |

**Calls that mpv makes and the theorems leave out.** Read these first;
they stay on the list of open work:

| Theorem | Left out | Calls of mpv's |
| --- | --- | --- |
| `stream_create_instance`, `stream_create_with_args`, `stream_create`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_memory_open`, `stream_concat_open`, and the `open2` of slice, AES and concatenation | a run in which the option `stream-buffer-size` is above 16 MiB (`RingOption`) | none by default (128 KiB). The option allows 512 MiB |
| `stream_memory_open` | data of 1 MiB or more | 1 of 4: `demux_lavf.c`, for a subtitle file of 1 MiB or more whose text it had to convert to UTF-8. The other three hand over 8 KiB (`demux_playlist.c`), 200 KiB (`demux_libarchive.c`) and 1,000,000 bytes at most (`demux.c`, the `init` fragment that `demux_edl.c` read) |
| `load_cookies_from`, `cookies_lavf`, `mp_setup_av_network_options`, and the `open_f` of `stream_lavf.c` | a cookies' file whose name is 1 MiB long or more (`h_path`), or whose reading asks for 64 MiB or more (`AsksRoom`), and the row on `stream-buffer-size` | none of the last two: the file is read with a limit of 1,000,000 bytes, and the option is 128 KiB by default. Nothing bounds the name but the option that gives it |
| all that take a URL | a URL of 1 MiB or more; for `parse_slice_range` 512 KiB | a URL comes from the user or a playlist, so there is no bound. The one that is long in practice is `memory://` and `hex://`, whose URL is the data |
| `stream_env.c`'s `open2` | a variable of the environment of 1 MiB or more | Linux allows 128 KiB for one string of the environment |
| `stream_create_with_args` | a `special_arg` that is not what the backend takes (`SpecialOk`) | 1 of 6: `stream_curl.c` hands its own struct to its own backend, which the port does not have |
| `stream_read_file`, `stream_read_file2` | a file whose reading asks for an allocation of 64 MiB or more (`AsksRoom`), and the partial reads of `stream_read_complete` (`LeftOver`) | as `stream_read_complete`'s, in "Status after the fourth ring round" |
| `stream_concat_open` | nothing of its inputs. Where no stream is made, the C code leaves the caller's list to the caller, and the theorem does not compare the list the port hands back | 1 caller, `demux.c`, which hands over 2 streams |

The bounds on sizes are limits of the C model: it refuses an allocation of
64 MiB or more.

**What closed.** The heartbeats are the sum over the theorem's file, whose
hoisted theorems have a budget of 3,000,000 each. The figures are those of
this round's full search:

| Function | Heartbeats | Seconds | Template |
| --- | ---: | ---: | --- |
| `open2` (`stream_memory.c`) | 558,700 | 51.7 | `open::MEMORY` |
| `open2` (`stream_env.c`) | 46,978 | 10.0 | `open::ENVIRON` |
| `open_cb` (`stream_cb.c`) | 487,430 | 54.6 | `open::CLIENT` |
| `open_f` (`stream_file.c`) | 774,737 | 59.5 | `file::FILE` |
| `stream_control` (`stream.c`) | 373,707 | 39.6 | `lavf::STREAM_CONTROL` |
| `parse_slice_range` (`stream_slice.c`) | 2,807,782 | 199.6 | `open::RANGE` |
| `open2` (`stream_slice.c`) | 58,811 | 10.0 | `wraps::SLICE` |
| `open2` (`stream_aes_ctr.c`) | 78,028 | 9.1 | `wraps::AES_CTR` |
| `open2` (`stream_concat.c`) | 37,528 | 6.3 | `wraps::CONCAT` |
| `fill_buffer` (`stream_aes_ctr.c`) | 392,462 | 20.7 | the chain tier (`owned/change.lean`) |
| `stream_create_instance` (`stream.c`) | 330,292 | 40.8 | `create::INSTANCE` |
| `stream_create_with_args` (`stream.c`) | 284,875 | 36.9 | `create::WITH_ARGS` |
| `stream_create` (`stream.c`) | 5,616 | 2.7 | `made::CREATE` |
| `open_output_stream` (`stream.c`) | 1,922 | 2.4 | `made::OUTPUT` |
| `stream_memory_open` (`stream_memory.c`) | 66,648 | 9.1 | `made::MEMORY_OPEN` |
| `stream_concat_open` (`stream_concat.c`) | 66,165 | 8.8 | `made::CONCAT_OPEN` |
| `stream_read_file2` (`stream.c`) | 61,624 | 9.4 | `made::READ_FILE2` |
| `stream_read_file` (`stream.c`) | 5,713 | 2.7 | `made::READ_FILE` |

Proved again, because what they stand on or say changed:

| Function | Heartbeats | Seconds |
| --- | ---: | ---: |
| `stream_read_complete` (`stream.c`) | 196,892 | 19.2 |
| `load_cookies_from` (`cookies.c`) | 171,417 | 20.1 |
| `cookies_lavf` (`cookies.c`) | 71,468 | 11.6 |
| `mp_setup_av_network_options` (`stream_lavf.c`) | 317,429 | 46.9 |
| `open_f` (`stream_lavf.c`) | 169,688 | 18.6 |
| `fill_buffer` (`stream_lavf.c`) | 10,547 | 3.0 |
| `write_buffer` (`stream_lavf.c`) | 104 | 2.1 |
| `seek` (`stream_lavf.c`) | 60 | 2.1 |
| `get_size` (`stream_lavf.c`) | 63 | 2.1 |
| `control` (`stream_lavf.c`) | 406,414 | 43.2 |
| `parse_url` (`stream_aes_ctr.c`) | 2,050,591 | 211.9 |
| `stream_get_size` (`stream.c`) | 1,800,429 | 148.7 |
| `get_size` (`stream_slice.c`) | 2,415,832 | 194.4 |
| `get_size` (`stream_aes_ctr.c`) | 1,962,810 | 164.7 |

**Each of these templates takes exactly one function.** They are chosen by
the types of both sides and the whole list of the C side's operations,
never by name, but only one function has such a list. What is shared is
the library (below).

**What the theorems say.** A stream that was made is a new `struct stream`
under NULL that owns every block made with it: the relation `Tree` holds
of it, with its ring, its backend's record and the streams it wraps. The
backends' functions, `free_stream` and the reads and seeks of the fourth
ring round take it from there. Where no stream was made, nothing new is
left but memory of the world's (below). In both cases each byte that was
there before is as it was.

* `OpenLeft` (`StreamEquiv/Backends.lean`) is what a backend's `open`
  leaves: the stream with its backend, or a failure with the stream as
  `stream_create_instance` made it, ready to be freed.
* `Created` is what the functions that make a stream leave, and `FileGot`
  (`StreamEquiv/ReadMade.lean`) what `stream_read_file2` leaves: one new
  allocation under `talloc_ctx` with the bytes and a NUL, or
  `{NULL, 0}`.
* `stream_read_complete`, `stream_read_file2` and `stream_read_file` also
  say that the text is no longer than `max_size` where that is 999 or
  more (`ShortOf`). For less it is false, below.

**The memory of the world.** The C library, FFmpeg and `open` may leave
memory of their own in the model (`WorldGrown`): blocks that no talloc
function made and that have no parent. So a theorem says that every
*other* new live block is such a block, not that there is none. The
theorems of the net round say it too now (`GrownOr`, `DictPutOr`,
`KinOr`), since `stream_read_file2` is below them.

**Two things of mpv's that the work showed.**

* `stream_read_complete` does not keep to `max_size` for a stream of
  unknown size: its first buffer has 1,000 bytes whatever the limit is, so
  up to 999 bytes come back. `stream_read_file2` of `/proc/version` with
  `max_size` 0 gives all 125 bytes. It does no harm in mpv: every caller
  asks for 4,096 bytes or more but `mp.utils.read_file` of a script, and
  that allows a partial read, which does keep to the limit. The port does
  the same.
* `open_cb` leaves `priv->cancel` as `talloc` gave it, which is not
  zeroed, where the stream has no cancel object. Nothing reads it. The
  theorem claims nothing of those 8 bytes.

**`stream_read_file2` is no assumption any more.** The net round took it
as the hypothesis `h_read` of four theorems. Its theorem stands there
now, and the four are proved again with what it takes and what it says:
`AllOpen`, `AllFill`, `AllSize`, the bounds above, and new blocks of the
world's. `Contract.readFile` is gone. `read_file_check.rs` still compares
the function with the port's.

**Theorems of earlier rounds whose statement changed.** "Assumes more"
and "says less" are the two ways a theorem gets weaker.

| Theorem | Assumes now | Says now |
| --- | --- | --- |
| `load_cookies_from`, `cookies_lavf` | not `h_read` any more. In its place: `AllOpen`, `AllFill`, `AllSize`, `RingOption`, that `global_log`, `mp_null_log` and `talloc_free` return (`h_free`, `h_global_log`, `h_null_log`), that a name reads back as itself (`h_names_kept`), that `global->log` is not NULL, and a file name shorter than 1 MiB | less, by one point: a new live block may be the world's own (`GrownOr`). It was under the caller's context |
| `mp_setup_av_network_options`, `open_f` of `stream_lavf.c` | the same, and that the path the world gives for a user's file is shorter than 1 MiB (`h_path`) | less, by the same point (`DictPutOr`, `KinOr`). `open_f` says more of a stream that opened: what hangs under it, and the backend its `close` and `write_buffer` are of (`Housed` in `OpenLeft`). It also takes that the stream's path is shorter than 1 MiB and that `global->log` is not NULL (`Newborn`) |
| `write_buffer` of `stream_lavf.c` | less: not the context apart from the stream (`h_c_off`), and not a `priv` that is a context. That `write_buffer` is this function gives it (`WriteFits`) | the context's bytes that change are the stream's own now. What the program holds is as before |
| `seek`, `get_size` of `stream_lavf.c` | the whole stream (`Tree`), where they took the struct, its `priv` and its ring (`Rel_stream`, `Backend_stream_lavf`, `Own_stream`) | more: all the stream owns and nothing else changes, in the form that `AllSeek` and `AllSize` ask for. They said that no byte outside the struct changes, which is false of the context at a seek |
| `stream_get_size`, and the `get_size` of `stream_slice.c` and `stream_aes_ctr.c` | where the innermost stream is `stream_lavf.c`'s: that its context's 208 bytes are apart from the stream and from what its members point to (`Chain_stream_get_size`) | less there: those 208 bytes may change too. They said that no byte outside the streams changes. Libavformat 60.16 changed none in the calls the checker made; its interface does not promise it |
| `fill_buffer` of `stream_lavf.c`, and each function over `Tree` | `Tree` asks more: the allocations of a stream hang under it (`Clan`), `write_buffer` is of the backend its `priv` is, and the `priv` of a libavformat stream is a live block of the world's own that nothing hangs under (`CtxAt`) | the same more of the stream they leave. For a libavformat stream the context is among the blocks that may change |
| `control` | less: not the context apart from the stream (`h_c_out`), and not a `fill_buffer` of `stream_lavf.c` (`h_fill`) | the same, with the context among the stream's own blocks |
| `parse_url` | the same | more: no new block has a destructor, the key is no block of the model's, and the new path is shorter than 1 MiB |
| `stream_read_complete` | less: `AsksRoom` is asked for only where the limit does not give it, and `LeftOver` only for a partial read | more: the text is no longer than `max_size` where that is 999 or more (`ShortOf`) |
| `free_stream` | that the world's `talloc_free` returns wherever the port calls it (`h_free`, now with `Equiv.frees`). It was asked for the stream itself only: the port now calls it for the wrapped streams too | the same |
| the `s_close` of `stream_slice.c`, `stream_aes_ctr.c` and `stream_concat.c` | the same `h_free`, which is new for them | the same |

The three contracts of `avio_read_partial`, `avio_seek` and `avio_size` ask
less of FFmpeg than before (below). `getenvWorld` asks more of `getenv`:
that the string lies in memory of the C library's, in no allocation of
the program. Only `stream_env.c`'s `open2` takes it.

The checkers of the contracts and hypotheses that changed ran again on the
merged tree, their planted bugs too: `avio_context_check.c`,
`read_prefix_check.c`, `config_check.c`, `stream_tree_check.c`,
`stream_free_check.rs`, `read_file_check.rs`, `lavf_state_check.c`,
`getenv_check.c`, `strtoll_check.c`, `aes_check.rs`,
`file_host_check.c`, `open_host_check.c`, `open_state_check.c`,
`world_goes_on_check.c`.

**A world that goes on between calls.** The C model's memory has one more
number, `Mem.world`: the state of what lies outside. A program's own steps
leave it, and a function outside may change it and answer by it. A contract
of `Equiv/HostSeen.lean` takes any relation `sees` between such a number and
a state of the port's world. Where the number before a call is seen as the
port's state, the call does what the contract of the same name in
`Equiv/Host.lean` says, and the number after it is seen as the state the
port's method returns. So `read (3, buf, 131072)` may give other bytes each
time, and none at the end.

* 47 functions have a theorem with these contracts beside their own, with
  `_seen` after its name: every read, seek, write, size and close of a
  backend, and what `stream.c` makes of them (`stream_read`, `stream_peek`,
  `stream_seek`, `stream_write_buffer`, `stream_read_complete`,
  `stream_get_size` and the rest), and the lists of protocols. Each says what
  its own says, and that the world is seen as the port's state after the call.
* 20 of them are closed (`_seen_closed`): they assume nothing of mpv's own
  functions, only the contracts of the outside, as one hypothesis
  (`IoHostSeen`, `StreamEquiv/IoAllSeen.lean`).
* `StreamEquiv/WorldGoesOn.lean` states `stream_read` over a file
  (`stream_read_of_a_file`): for any bytes, and any most that the file gives
  at a call, mpv's `stream_read` and the port's return the same count and
  leave the same bytes in the caller's buffer, and both are at the same place
  in the file after it. `stream_reads_of_a_file` says it of a caller that
  reads again and again with any lengths, and `stream_seek_of_a_file` is the
  same of `stream_seek`. What is assumed: the stream is one
  that the port holds (`Tree`), made of mpv's own backends and not encrypted,
  and the caller's buffer is long enough and apart from the stream. The
  bytes may come from a descriptor, from FFmpeg or from a client.
* Each says all that the old one does: with the relation that always holds it
  is the old one. That is proved for one of each shape of proof
  (`StreamEquiv/FromSeen.lean`, `WorldGoesOn.lean`).
* The contracts can hold, all those of the reads, seeks and sizes at once:
  the file of `Equiv/HostSeenWorld.lean` and `HostSeenWorldMore.lean`, of any
  bytes and any size of its pieces. On a file of five bytes, read 4 at a time
  in pieces of 2, four equal calls give 2, 2, 1 and 0 bytes (`four_reads`).
  With the old contract no C function can do that: the call never returns
  (`still_never_returns`). The calls that make or free blocks have an example
  in `StreamEquiv/WorldSeenHolds.lean`.
* Left without one: the 39 functions of the opens, and `control` of
  `stream_lavf.c`, which calls one of them.

**The `AVIOContext` is one of the stream's own blocks.** `avio_open2`
leaves the context in the model's memory (`Host.avioOpen2`), and
libavformat keeps its state there. The contracts for `avio_read_partial`,
`avio_seek` and `avio_size` said that a call leaves it as it was. That was
false of every stream that `stream_lavf.c` opened: with libavformat 60.16,
a read changes up to 9 bytes of it and a seek up to 12. So a theorem that
took these contracts and one for `open_f` together was about no real run.

* The contracts now let the context's 208 bytes change, as `avio_write`'s
  did. `avio_read_partial` asks for a buffer in another block.
* `Leaf` (`StreamEquiv/Tree.lean`) lists the context among the stream's own
  blocks: live, of the world's, with no parent and nothing under it
  (`CtxAt`). A call on the stream may change its own blocks, so no
  statement about reads, seeks or the ring had to change its form. What
  the program holds beside the stream, and the texts and static objects of
  `K`, stay as they were, byte for byte.
* `write_buffer`, `seek`, `get_size`, `control` and `stream_control` no
  longer assume that the context is outside the stream. `write_buffer`,
  `seek` and `get_size` of `stream_lavf.c` are stated in the form that
  `AllWrite`, `AllSeek` and `AllSize` ask for.
* The four `All` contracts are about streams whose `priv` is of the backend
  the function belongs to. For `fill_buffer`, `seek` and `get_size`
  `Leaf` says so. For `write_buffer` nothing did: the new `WriteFits` does.

`contract-check/avio_context_check.c` runs 237 calls on a file, a cached
file and a `data:` URL, and finds no byte changed but the context's and
those read. With the old claim, 71 of them fail. That only a stream of
`stream_file.c` or `stream_lavf.c` has a `write_buffer`, and that the
context is none of the talloc allocations of the stream, is T3 of
`stream-check/stream_tree_check.c` (19,204 checks, 0 differ; planted:
671). That checker's F3, S1 and S2 did not see the context change: it
tracks what the program allocates, and libavformat's memory is not.

**Contracts that cannot all hold of mpv at once.** Each theorem with more
than one contract was read with this question: can they all be true of the
same mpv, with one naming of its objects and one memory?

* `Host.avioClose` with `Host.avioOpen2`: no. The real `avio_close` frees
  the context, and the contract leaves its block live and as it was. The
  theorems that take both are those that open a stream and free it. In them
  a use of the context after its close would not be undefined, and
  `Freed` counts the context as still there. No statement says that the
  block is dead, so none claims it. To close this, `free_stream`'s theorem
  (`Wraps`) needs the context as one more root that it frees.
* All contracts with one `names`: yes, if the numbers of the world's
  objects are apart. `names` relates contexts, cancel objects and globals
  alike, so a world that gave a context and a global one number would make
  `avioSize` speak of `avio_size` called on a global. rmpv's world numbers
  them apart.
* Any contract with itself: a contract holds for every state of the world
  (the frozen world of `Equiv/Host.lean`), so two calls with the same
  arguments and the same memory answer the same. `stream_file.c`'s loop
  that reads again at the end of a growing file, and two reads of one
  context into one buffer, are covered only where they do. The context is
  part of the memory now, so two reads that move it may answer differently.
* `Host.avFree` with `Host.avFreeText`: yes. One is about pointers outside
  the memory, the other about live blocks of the C library's.
* A client's callbacks (`readFn`, `seekFn`, `sizeFn`, `closeFn`) with
  `OpensRo`: yes. A client's open function leaves nothing live in the
  model's memory but the `info` it fills, so the `cookie` it hands out is
  a pointer outside the model, as a file descriptor is a number. What the
  callbacks do to the client's own memory is no write of the model's.

**The contracts of mpv's own functions through pointers.**

* `AllOpen` (`StreamEquiv/Backends.lean`): each `open` and `open2` does
  with a new stream what the port's does. It has the form of the opens'
  own theorems, for any memory, any set of blocks that are only read, and
  a stream of any depth, so an induction over the depth can close it. A
  stream wraps streams, so the opens of slice, AES and concatenation call
  `stream_create_with_args` again, and take it by the same form.
  **That induction is not written**, so the 14 theorems that take
  `AllOpen` say nothing by themselves of a stream whose backend's `open`
  does not do this. Five backends' opens (`null`, `mpv`,
  `avdevice`, `mf`, `edl`) have theorems from an older template that
  relates less than `OpenLeft`, and would have to be stated again first.
* `AllStill` (`StreamEquiv/ConcatSize.lean`): each `get_size` changes no
  block that was in use. `stream_concat.c`'s `open2` asks each stream it was
  given for its size while it holds the list. For a stream that holds an
  `AVIOContext` this says more than the contract of `avio_size`: the
  checker saw `avio_size` change no byte of the context, but
  libavformat's interface does not promise it.
* `closeFns` (`StreamEquiv/CloseFuel.lean`) is no hypothesis: a stream's
  `close` functions are the emitted ones, tied by their fuel. What is
  taken is that more fuel changes no run of them (`h_close`), which no run
  can check.

**Why the cancel objects are not linked.** `mp_cancel_new` and its like
are mpv's own (`misc/thread_tools.c`). They work with mutexes, condition
variables and a pipe, which the C model does not have, and the port asks
its world for them. So they are contracts, and so is
`mp_streamcb_lookup`, which reads the client API's table under a lock.
`mp_null_log` is linked now: the emitter takes one object of a file given
beside (`--with FILE:NAME`).

**The new hypotheses and contracts, and their checks.** Each checker is in
`docs/research/`, ran on mpv's compiled code or the real library, also at
the edges of the arguments (0, negative, NULL, empty, an unknown size),
and finds its planted bugs:

| Contract or hypothesis | In plain words | Checker |
| --- | --- | --- |
| `Newborn`, `ArgsAt`, `SpecialAt`, `SpecialOk`, `AllStill` | the stream an `open` gets is one just made; the arguments are the port's, none written; `special_arg` is what the backend takes; `get_size` writes nothing | `contract-check/open_state_check.c`: 73 checks, 0 differ. Planted: 4 |
| `AllOpen` | above | none in C alone: it compares C with Rust. rmpv's difftest (`crates/stream-difftest`, `tests/difftest/open.rs`, `aes.rs`, `small.rs`) opens right and wrong URLs of every backend but `stream_lavf.c`'s on both. `OpenLeft`'s claims on the shape of the memory are checked by `stream-check/stream_tree_check.c` for the streams that opened, not for those that failed |
| `configMade`, `referencesMade`, `logMade` | the option group or the log is one new allocation under the parent given. The log's own parent is not NULL (mpv asserts it) | `contract-check/config_check.c`: 62 checks, 0 differ. Planted: 6 |
| `RingOption` | `stream-buffer-size` is from 4 KiB to 16 MiB | the same: what the option's table takes, and the default |
| `streamCbLookup`, `OpensRo`, `cancelNewChild`, `cancelChildParent`, `cancelChildCb` | a client's protocol is found where it was registered; its open function gets a zeroed `info`; the cancel functions return and write nothing of the caller's | `contract-check/open_host_check.c`: 28 checks, 0 differ. Planted: 2 |
| `openPath`, `errnoReturns`, `strerrorBuf`, `fcntlGetfd`, `fcntlGetfl`, `fcntlSetfl`, `cancelNew`, `cancelSetParent`, `strstr` | what `stream_file.c` asks of the system | `contract-check/file_host_check.c`: 55,344 checks, 0 differ. Planted: 8,115 |
| `Host.Seen.read`, `fstat`, `poll`, `cancelTest`, `cancelWait`, `cancelGetFd`, `mpMsg` | each call answers by the state the last one left, and leaves the next one | `contract-check/world_goes_on_check.c`: 27,285 checks on mpv's own reads, 0 differ. Planted (one call, one answer): 71 |
| `Host.Seen.lseekSet`, `write`, `close`, `fstatfs`, the six of an `AVIOContext`, a client's four, `avOptGet`, `avOptSet`, `avioSeekTime`, `strList`, `getenvWorld`, `configMetaCp`, `aesCrypt` | the same, for what the backends call beside their reads | `contract-check/backends_go_on_check.c`: 4,187 checks on mpv's own streams, 0 differ. Planted (one call, one answer): 70 |
| `strtol` | glibc's, beside `strtoll` | `contract-check/strtoll_check.c`: 3,271,294 cases in each locale, 0 differ. Planted: 84, and 503,276 |
| `aesAlloc`, `aesInit` | the net round's; here also with negative key lengths | `contract-check/aes_check.rs`: 9 refused lengths, 0 differ |
| `h_free`, `h_global_log`, `h_null_log` | the world's `talloc_free`, `global_log` and `mp_null_log` return | `contract-check/stream_free_check.rs` for the first: 112 checks, 0 differ. Planted: 80. The others hand back a member and a constant in rmpv |
| `EnvFits` | a string of the environment is shorter than 1 MiB | none: a limit |

*No run can check these*, so the theorems rest on them as written:

* `h_names_kept`, `h_null`, `h_keyed`, `h_ciphers`: how the statement names
  the objects of the world. A pointer to one reads back as itself, none is
  named by NULL, and one that names a cipher with a key names the object.
* `h_close`, and the fuel clause of `AllOpen` and `AllStill`: more fuel
  changes no run. It is a fact about the emitted C.
* `HeldBy`: a stream's texts, log and options hang under the stream. ta
  hands out no list of children. `stream.c`'s calls name the stream as the
  parent.
* `AsksRoom`: the run asks for less than 64 MiB at a time.

**`young`, a premise of the cancel functions.** `mp_cancel_set_parent` and
`mp_cancel_set_cb` crash for a NULL object, and a triggered object that is
put under itself never returns. So their contracts are for an object that
`mp_cancel_new` just returned (`young`), which is what mpv hands them. The
contracts of earlier rounds for `mp_msg`, `mp_log_new` (`logNew`),
`mp_msg_set_max_level`, `mp_cancel_get_fd` and `mp_cancel_wait` do not say
that the log or the object is not NULL. mpv crashes or stops there, so
they are false for NULL, and should get such a premise too. No theorem
uses them for NULL.

**The library.**

| Module | Content |
| --- | --- |
| `Equiv/HeapBorn.lean` | a struct that a function makes itself, its children, and `talloc_free` of it where it fails |
| `Equiv/MadeHost.lean`, `OpenHost.lean`, `FileHost.lean` | the contracts above |
| `Equiv/StaticWalk.lean` | the literals of a function by one walk over the static objects: a tenth of the memory for a function with 20 messages |
| `StreamEquiv/Opening.lean`, `Backends.lean`, `Infos.lean` | the new stream, the arguments, what an open leaves, and the table of backends |
| `StreamEquiv/Create*.lean` | the steps of `stream_create_instance` and `stream_create_with_args` |
| `StreamEquiv/CallArgs.lean`, `LocalArgs.lean`, `CloseFuel.lean`, `FreeMade.lean`, `ReadMade.lean` | a caller that makes a stream with arguments of its own, frees it, or reads it |
| `StreamEquiv/Wrapped.lean`, `SlicePort.lean`, `Aes*.lean`, `Concat*.lean`, `Range*.lean` | the opens that wrap streams |

## Status after the net round: 127 of 127 proved in `misc/`, 133 of 137 in `stream/`

Three things that this section leaves open are closed by the opens round
("Status after the second opens round"): the hypothesis `h_read`, why `write_buffer` does not give
`AllWrite`, and the two older contracts that do not fit the new ones.

This round, net (`equiv-net`, from c816b37, merged with main at the
last round, 2d81c71), took 14 functions of `stream/`: the ICY tags and the
`Content-Disposition` header of `network.c`, the two functions of
`cookies.c` that read a file of cookies, the five of `stream_lavf.c` that
talk to FFmpeg, and the two AES helpers of `stream_aes_ctr.c`. **All 14 are
proved, four of them from an assumption about `stream_read_file2`, a
function of mpv's own** (below). Three functions of `common/` that they call are emitted, paired
with the port's and proved too: `mp_tags_set_bstr`, `mp_set_avdict` and
`mp_avdict_print_unset`. No theorem proved before is lost, and no proof
depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

The outputs belong to rmpv 578f6b4. This round did not change the port.

| Selection | Last round (main) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 127 of 127 | 127 of 127 | 127 of 127 |
| `stream/` | 116 of 121 | 133 of 137 | 133 of 151 |

The 148 paired functions of `stream/` are 151 with the three of `common/`.
Of the 148 alone, 130 are proved.

**Four of the theorems rest on an assumption about a function of mpv's
own, `stream_read_file2`, that its theorem has not replaced yet.** Read
this first. They are `load_cookies_from`, `cookies_lavf`,
`mp_setup_av_network_options` and the `open_f` of `stream_lavf.c`: they
read the cookies' file through that function, which opens a stream, reads
it to its end and frees it. The assumption is their hypothesis `h_read`
(`Equiv.Contract.readFile` and `Equiv.FileRead`, `Equiv/CookieFile.lean`).
**It is stronger than what the opens round has proved of the function**:

* `FileRead` says that every other new block is dead. The theorem of the
  opens round says that every other new live block is the outside world's,
  with no parent.
* That theorem takes that the URL is shorter than 1 MiB, and `LeftOver`
  and `AsksRoom` (the table of calls left out, below). `h_read` names none
  of these.

The opens round puts its theorem in place of `h_read` as its last step. The
four theorems must then be proved again from the weaker statement, and take
its hypotheses as well. Until then, they say something of mpv only where
`h_read` holds. In plain words, `h_read` says:

* It holds for every memory with the program's static objects in place, in
  which every live block's talloc parent is a block, and for a
  `talloc_ctx` that is NULL or a live talloc allocation, and no static
  object. The file name is a C string that the port's bytes match.
  `global` is what the port's handle names, and starts with a pointer
  (`log`). Neither lies in the block of `talloc_ctx`. `max_size` is 999 or
  more: the one call here passes 1,000,000.
* Where the C call returns, the port's returns too. If the port gives no
  text, the C result's `start` is NULL and the memory is as before. If it
  gives a text, the C result is the start of a new talloc allocation and
  the length of the text. The allocation is a child of `talloc_ctx` with no
  destructor. It holds the text and one NUL. Every block that was there
  is as before, and every other new block is dead.
* The text is no longer than `max_size`.

The premise on `max_size` was missing at first, and without it the
assumption is false of mpv's C code, so the four theorems proved nothing.
`stream_read_complete` reads a stream of unknown size into a first buffer
of 1000 bytes whatever `max_size` is, and returns up to 999 bytes whole:
mpv gives the 125 bytes of `/proc/version` for a `max_size` of 0. The opens
round found this. The contract had no checker, and the report said so. It
has one now (`read_file_check.rs`, below), and the first statement fails it.

**Calls that mpv makes and the theorems leave out.** Read these first;
they stay on the list of open work. All are in `stream/`. The first row is
this round's, and the others are the fourth ring round's ("Status after
the fourth ring round", below):

| Theorem | Left out | Calls of mpv's |
| --- | --- | --- |
| `mp_parse_content_disposition` | a header with no `filename*` part, or with one whose value has no two `'` in it: that is, every header with a plain `filename=` only | its one caller, `stream_curl.c`, passes what the server sent, so an ordinary header is left out. The C code then computes `NULL + 0` (`bstr_split_tok` on the empty `ext`, or `bstr_cut` on the empty `name`). C17 says that this is undefined, and so does the C model. C2y defines it, and compilers do what C2y says |
| `stream_peek`, `stream_read_more` | a request for more than 2^24 bytes (`h_ask`) | `stream_peek` has 3 callers. `demux_lavf.c` reads ahead of a format it cannot seek in with requests of 2^16 to 2^28 bytes: the last 4 of its 13 are left out. `demux_sbr.c` asks for the value of an option, 128 by default. The third is `stream_read_peek` |
| `stream_read_peek` | the same | none: each of its 19 callers asks for 10 MiB at most |
| `stream_read_complete` | a run that asks for an allocation of 64 MiB or more (`AsksRoom`) | 5 of its 8 callers allow a file that long (`encode_lavc.c`, `demux_lavf.c`, `demux_mf.c`, `demux_sbr.c` and `stream_read_file2`). They are left out for such a file only. The other 3 ask for 1,000,000 bytes at most |
| the same | a partial read of a stream with a multiple of 2^32 bytes left, or one byte less (`LeftOver`) | 1: `player/javascript.c`'s `read_file`, on a file of that length. mpv then never returns (below) |
| all 24 | a stream whose `requested_buffer_size` is above 2^24 (`RingAsk`, from the ring round), and so `stream_lavf.c`'s `control` too | none by default (128 KiB). The option `stream-buffer-size` allows 512 MiB |
| all 24 | a stream of a backend that the port does not have: DVD, Blu-ray, CD, DVB, archives and curl | the build of mpv the C comes from has none of them |

The rows of 2^24 bytes and of 64 MiB are limits of the C model: it refuses
an allocation of 64 MiB or more. The first row would go if the model
defined `NULL + 0` (`Ptr.add`, `lean/Achates`), as C2y does. That changes
the runtime of every proof, so it was not done here.

**What closed.** The heartbeats are the sum over the theorem's file, whose
hoisted theorems have a budget of 3,000,000 each. The figures are those of
this round's full search:

| Function | Heartbeats | Seconds | Template |
| --- | ---: | ---: | --- |
| `mp_parse_content_disposition` | 2,474,401 | 196.7 | `net::DISPOSITION` |
| `mp_icy_add_header` | 1,995,433 | 181.7 | `icy::ADD_HEADER` |
| `mp_icy_process` | 78,131 | 16.8 | `icy::PROCESS` |
| `mp_icy_get_metadata` | 88,332 | 11.0 | `meta::GET` |
| `mp_parse_icy_metadata` | 1,483,329 | 131.9 | `meta::PARSE` |
| `load_cookies_from` | 156,628 | 19.1 | `cookies::LOAD` |
| `cookies_lavf` | 74,261 | 11.9 | `cookies::LAVF` |
| `write_buffer` | 113 | 2.1 | `avio::WRITE` |
| `control` | 406,146 | 43.2 | `lavf::CONTROL` |
| `read_icy` | 173,060 | 23.4 | `lavf::READ_ICY` |
| `mp_setup_av_network_options` | 328,716 | 50.8 | `lavf::NETWORK_OPTIONS` |
| `open_f` (`stream_lavf.c`) | 178,005 | 21.3 | `lavf::OPEN_URL` |
| `apply_keystream` | 32,322 | 5.4 | `ctr::APPLY` |
| `parse_url` | 2,019,759 | 230.0 | `ctr::PARSE_URL` |
| `mp_tags_set_bstr` | 44,167 | 6.1 | `tags::SET` |
| `mp_set_avdict` | 4,118 | 2.7 | `av::SET_AVDICT` |
| `mp_avdict_print_unset` | 33,529 | 6.4 | `av::PRINT_UNSET` |

**Each of these templates takes exactly one function**, and so does
`sims_split::split_char` (`bstr_splitchar`). They are chosen by the types
of both sides and the whole list of the C side's operations, never by
name, but only one function has such a list. What is shared is the
library: a world for each kind of memory and one rule for each kind of
step (below).

**What the theorems take**, in plain words. Every one of them takes that
the program's static objects are in place, and all that work with talloc
take that every live block's parent is a block (`ParentsIn`, checked by
`blocks_check.c`):

| Theorem | Hypotheses of its own |
| --- | --- |
| `write_buffer` | the stream is the port's with all it wraps (`Tree`). Its `priv` is the `AVIOContext` the port's handle names, which is in no block of the stream's. `len` is more than 0 and at most the length of the port's buffer |
| `control` | the stream is the port's with all it wraps (`Tree`, which holds that the ring can take the size asked for its buffer), on this backend. The context is in no block of the stream's. The two questions the port asks its world of the context (whether its class is there, and whether `read_seek` is) are answered as the C code reads them from its members. The argument is what the command asks for. A text of an option is shorter than 512 KiB |
| `read_icy` | a text of an option is shorter than 512 KiB |
| `mp_setup_av_network_options` | the pointer to the dictionary holds what stands for the port's entries, and is no static object. The header lines and the referrer are less than 64 MiB in all. `target_fmt` is not in the dictionary's block. Two conversions of a `double` are what C does (`Doubles`). `h_read` |
| `open_f` | the stream is one that `stream_create_instance` has just made (`Newborn`). The URL has no NUL and is shorter than 1 MiB. NULL stands for the empty dictionary. A text of an option is shorter than 1 MiB. What the world says of a context stays while mpv logs and asks for options (`AvioAnswers`). As the function before: the 64 MiB, `Doubles`, `h_read` |
| `mp_icy_add_header` | the line is shorter than 2^30 - 1 bytes, and the headers so far than 2 MiB. The struct is in a block of its own |
| `mp_icy_process` | `usize` has 64 bits, as `size_t` has here. The metadata read so far has the 4,080 bytes that its one length byte allows. The callback writes nothing but its own bytes and does what the port's does (`Sink`) |
| `mp_parse_icy_metadata`, `mp_icy_get_metadata` | the headers are shorter than 1 MiB, and the packet than 512 KiB |
| `mp_tags_set_bstr` | the tags are the port's, each part of them in a block under the struct (`TagsAt`). There are fewer than 2^20. The key and the value are shorter than 1 MiB and in none of these blocks |
| `mp_parse_content_disposition` | the header is shorter than 512 KiB, and the option `metadata-codepage` than 1 MiB. The caller's talloc context is not the stream's ring buffer |
| `load_cookies_from`, `cookies_lavf` | the file name is a C string (`cookies_lavf` also takes NULL). `h_read` |
| `mp_set_avdict` | the list has a string for each key: the C code reads past the end of a list of odd length. The dictionary's pointer is in another block than the list and its strings |
| `mp_avdict_print_unset` | the dictionary stands for the port's entries |
| `parse_url` | the path is shorter than 1 MiB, and `priv` is a block of its own |
| `apply_keystream` | the cipher in `priv` is one that `av_aes_init` made of the port's key. The first `len` bytes of the buffer are the port's, apart from the 32 of `priv` that are used. Nothing is asked of the bytes after them, which `fill_buffer` may leave as they were |

`mp_parse_icy_metadata` and `mp_parse_content_disposition` say of a block
they leave that it is under the caller's context or under none, and that
it has no destructor (`GrownOrLoose`): a converted text may stay without a
parent, which the theorem of `header_to_utf8` does not rule out.

**Why `write_buffer` does not give `AllWrite`.** The ring round's theorems
take `AllWrite` (`StreamEquiv/`), what every backend's `write_buffer`
does. Two of its clauses are false of `stream_lavf.c`'s, so its theorem
says a little less, and `AllWrite` must change before it can be proved:

1. It says that no byte outside the stream's blocks changes. But
   `avio_write` and `avio_flush` change the `AVIOContext`, 208 bytes that
   the C code reads (`error`). The theorem allows these.
2. It takes a stream with this `write_buffer` and any `priv`. The port
   panics where `priv` is not a libavformat context. The theorem takes
   that it is one.

**Two older contracts do not fit the new ones.** `Host.avioReadPartial`
and `Host.avioSeek` say that the calls write no byte of the model's memory
but the caller's buffer. That was so while the model's memory held no
`AVIOContext`. `Host.avioOpen2` now puts the context in it, because the C
code of `stream/` reads its members, and libavformat's `avio_read_partial`
and `avio_seek` do write there: a read of 16 bytes from a file changed 5 of
the context's 208 bytes, and a seek 2 (libavformat 60.16). `avio_size`
changed none in the same runs, but its contract has the same form. No
theorem takes contracts of both kinds, so each theorem says something. But
a stream that `open_f` opened does not meet the older two, nor the
`stream_lavf.c` clauses of `AllFill` and `AllSeek`, which have their form. A
theorem that opens such a stream and then reads it would take assumptions
that are not all true. So the older contracts and the four `All` contracts
must allow the context's bytes to change before `stream_lavf.c`'s functions
are put together. This is open work, and no checker covers it yet:
`read_prefix_check.c` looks at the caller's buffer only.

**The contracts that are new**, each with a checker in
`docs/research/contract-check/` that ran against the real library or mpv's
own build:

| Contract | Of | Checker | Planted bugs |
| --- | --- | --- | --- |
| `Equiv.Printf.Contract.vsnprintfText` | glibc's `vsnprintf` with `%s` and `%.*s` alone, for a port that has no model of it | `vsnprintf_text_check.c`: 400,000 cases, 0 differ | three: each differs |
| `Equiv.Host.avioWrite`, `avioFlush` | FFmpeg's | `avio_write_check.c`: all clauses hold | a wrong member fails; a size one too large reads past the buffer |
| `avOptGet`, `avOptSet`, `avFreeText` | `av_opt_get`, `av_opt_set`, and `av_free` of a text | `av_opt_check.c`: 240 calls, 0 differ | 180, 266 and 180 differ |
| `avioSeekTime`, and what the context's classes answer (`ProtocolAt`) | `avio_seek_time` | `avio_seek_check.c`: 2,000 seeks and 5 protocols, 0 differ | 5, 1,995 and 1,000 differ |
| `avioOpen2`, `AvioAnswers` | `avio_open2` | `avio_open_check.c`: 240 opens, 0 differ | 120, 120, 160 and 160 differ |
| `avDictSet`, `avDictGet`, `avDictFree` | `av_dict_set`, `av_dict_get`, `av_dict_free` | `av_dict_check.c`: 23,750 sets, 0 differ | 92,544, 58,437, 12,575 and 23,750 differ |
| `aesAlloc`, `aesInit`, `aesCrypt` | FFmpeg's AES | `aes_check.rs`: 3,000 keys, 60,000 calls, 0 differ | all 3,000 keys differ |
| `taAppend` | `ta_talloc_asprintf_append` and its `_buffer` | `ta_asprintf_append_check.c`: 400,000 cases, 0 differ | 400,000, 400,000 and 299,846 differ |
| `configNetwork`, `configAvopts`, `userPath`, `snprintfLld`, `Doubles` | `mp_get_config_group` for two more groups, `mp_get_user_path`, `snprintf` with `%lld`, and the timeout's `double` | `net_options_check.c`, in mpv's build: 596,747 checks, 0 differ | 2, 32, 98,473 and 132,935 differ |
| `Sink` | the callback `ring_write` of `stream_curl.c`, the only one that mpv hands to `mp_icy_process` | `sink_check.c`: 200,000 calls, 0 differ | 88,318, 200,000 and 90,495 differ |
| `configMetaCp`, changed | `mp_get_config_group`: the string `meta_cp` lies in a new block that ends when the copy does | `config_check.c`: 18 checks, 0 differ | 4 differ |
| `readFile` | mpv's own `stream_read_file2` | `read_file_check.rs`, with the port beside it: files, pipes, `/proc` files and other URLs, `max_size` from 0 to 1,000,000, 6,720 calls, 0 differ | without the premise 290 differ, and with a block one byte shorter 3,850 |

The contracts that these theorems take and that are older than this round
have the checkers of the rounds that wrote them, in the same directory:
`mpMsg` (`host_check.c`), `strncasecmp`, `strcasecmp`, `strtoll`,
`memrchr`, `avLog2`, `vaKept` (`vsnprintf_va_check.c`), `taAsprintf`
(`ta_asprintf_check.c`), and `configStream` and `configAccessReferences`
(`config_check.c`).

**The hypotheses on the state a function is called in**, and what checks
that they hold where mpv calls it. Two checkers are new:

| Hypothesis | Of | Checker | Planted bugs |
| --- | --- | --- | --- |
| the ICY reader's struct and its two buffers (`IcyAt`), and the 4,080 bytes | `mp_icy_add_header`, `mp_icy_process`, `mp_icy_get_metadata` | `icy_state_check.c`: 200 readers, 790,890 checks, 0 differ | 3,837 and 39,024 differ |
| the tags' blocks (`Tags.Holds`), and that the key and the value are in none of them | `mp_tags_set_bstr` | the same: every function of `tags.c` that changes tags, and the calls from `network.c`, 27,324,551 checks, 0 differ | 581,156 differ |
| the stream just made (`Newborn`), and NULL for the empty dictionary | `open_f` | `lavf_state_check.c`: 10 opens, 291 checks in all, 0 differ | 10 differ |
| the `AVIOContext` is in no block of the stream's | `write_buffer`, `control` | the same | |
| the list has a value for each key, and the dictionary's pointer lies apart | `mp_set_avdict`, `mp_setup_av_network_options` | the same, at the calls of `stream_lavf.c` and of `demux_lavf.c` | 7 differ |
| the talloc context, the file name and `global`, and a `max_size` of 999 or more | `load_cookies_from`, `cookies_lavf` | the same | 5 differ |
| `priv` is an allocation of its own, and the AES state has a key | `parse_url`, `apply_keystream` | the same | |
| the stream with all it wraps (`Tree`), and a buffer apart from it | `write_buffer`, `control`, `apply_keystream` | `stream-check/stream_tree_check.c`, of the ring round | its own three |
| `ParentsIn`; `Doubles`; `Sink`; `ProtocolAt`; `AvioAnswers` | | `blocks_check.c`; `net_options_check.c`; `sink_check.c`; `avio_seek_check.c`; `avio_open_check.c` | in their files |

**What no program checks**, and why:

* **The limits on lengths**: 512 KiB, 1 MiB, 2 MiB, 64 MiB, and 2^20 tags
  or entries. They are limits of the C model, which refuses an allocation
  of 64 MiB, and not facts about mpv. A user's option or a server's header
  may be longer. The theorems say nothing of such a call.
* **One state of the ICY reader is left out.** `mp_icy_reset` keeps the
  headers' buffer. After more than 512 KiB of headers and a reset, that
  buffer is longer than `IcyAt` allows, until as many bytes are there
  again (`icy_state_check.c` prints such a case).
* **What `stream_curl.c` passes.** It is the only caller of
  `mp_parse_content_disposition` and of the `mp_icy_` functions, and is
  not in the build that the C comes from. In its text, the talloc context
  is its own `priv`, which is not the ring buffer, and the bytes it hands
  on are libcurl's.
* **The argument that `control` gets for each command** (`ControlArgAt`).
  A `void *` does not show its type. In the text of `demux_lavf.c` the
  two calls pass a `struct stream_avseek` and NULL, as the port's
  `ControlArg` has them.
* **The static objects are in place** (`StaticsReady`), as every theorem
  with a string literal takes. Nothing in mpv can change them: the object
  files of `stream/` and of the `common/` and `misc/` functions it uses
  have no object in `.data` or `.bss` (`objdump -t`), apart from the
  bookkeeping of `ta.c`'s debug mode.
* **The relations** `names`, `dicts`, `ents`, `ciphers` and `blank`. They
  only say which C pointer stands for which value of the port, and any
  choice that keeps the contracts will do. `usize` has 64 bits by the
  target's definition.

**Theorems that say more now.** `mp_iconv_to_utf8`,
`bstr_sanitize_utf8_latin1` and `header_to_utf8` say that an allocated
result is in a new block (`FreshBstr`), and `bstr_decode_hex` that what it
allocates is (`StartNew`). The callers of this round need that.

**How.** A goal may be written out whole now (`src/equiv/sides/whole.rs`):
its statement, its script and the shape that it is chosen by, in
`src/equiv/sides/whole/`. The generator fills in the names, the callees,
the literals and the contracts. The library has a world for each kind of
memory these functions work in (each on `Equiv/Sim.lean`):

| World | Memory | Used by |
| --- | --- | --- |
| `SimKept`, `SimCtr` | buffers of the caller's | the AES helpers |
| `SimIcy*`, `SimHeld` | a struct with a buffer of its own | the ICY reader |
| `Tags`, `SimTags`, `SimMade`, `OneMade` | tags, by the role of each block | the tags |
| `SimTexts` | texts of FFmpeg's, freed again | `read_icy`, `control` |
| `SimScratch`, `Loose` | a talloc context of the function's own | `mp_parse_content_disposition` |
| `Cookies`, `CookieText` | a list of structs in one block each | the cookies |
| `SimDict`, `NetHeads` | a dictionary of FFmpeg's | the network options |
| `FarHeap`, `StreamEquiv/LavfOpen` | a stream just made, and all of the above | `open_f` |

The planning of `stream/`'s goals takes 15 seconds, where it took five
minutes: each goal is made once (`src/equiv/sides/made.rs`). With `--only`,
the new option `--keep` keeps what the search proves, so a caller can be
tried next.

**What is left open in `stream/`**: 18 of the 151 paired
functions. Four have a statement and no proof: `open2` of
`stream_memory.c`, of `stream_env.c` and of `stream_slice.c`, and
`parse_slice_range` (all four at `struct`'s last step, as before this
round). The other 14 have no statement: `stream_create_instance`,
`stream_create_with_args`, `stream_create`, `open_output_stream`,
`stream_control`, `stream_read_file`, `stream_read_file2`,
`stream_memory_open`, `stream_concat_open`, `open2` of `stream_concat.c`
and of `stream_aes_ctr.c`, `fill_buffer` of `stream_aes_ctr.c`, `open_cb`,
and `open_f` of `stream_file.c`. `equiv/stream/results.json` has the
reason for each. The opens round works on these.

**Checks.** Each selection was searched whole, and once more: the last
run of each takes every outcome from the cache. `lake build Equiv
StreamEquiv` builds both libraries, and `--no-build` finds nothing to do.
`make check-stream` compares 181,667 inputs with compiled C, and 0 differ.
The code gates pass. Of the hygiene gates, only the link check fails: eight
links to github.com, which refuses this machine. No two modules of the
library declare one name (`docs/research/toolchain/duplicate_names.lean`).

## Status after the last round of `misc/`: 127 of 127 proved in `misc/`, 116 of 121 in `stream/`

This round, last (`equiv-last`, from the escape2 round, 74909a7, merged
with main at the urls, the json and the fourth ring round, ff0eeeb), took
the functions of `misc/` that no other round had: eight that were open
or had no statement, and two hypotheses of theorems that were proved
already. All ten targets are done. **Each of the 127 functions of `misc/`
that are paired with a Rust function now has a statement, and 127 of the
127 are proved.** `stream/` is at 116 of 121 (116 of 148). No
theorem proved before is lost, and no proof depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`.

The outputs belong to rmpv 578f6b4, which is not on rmpv's main: the port
changed twice ("The port", below).

| Selection | Fourth ring round (main) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 119 of 122 | 127 of 127 | 127 of 127 |
| `stream/` | 116 of 121 | 116 of 121 | 116 of 148 |

**Calls that mpv makes and the theorems leave out.** Read these first;
they stay on the list of open work. All are in `stream/`, from the fourth
ring round ("Status after the fourth ring round", below):

| Theorem | Left out | Calls of mpv's |
| --- | --- | --- |
| `stream_peek`, `stream_read_more` | a request for more than 2^24 bytes (`h_ask`) | `stream_peek` has 3 callers. `demux_lavf.c` reads ahead of a format it cannot seek in with requests of 2^16 to 2^28 bytes: the last 4 of its 13 are left out. `demux_sbr.c` asks for the value of an option, 128 by default. The third is `stream_read_peek` |
| `stream_read_peek` | the same | none: each of its 19 callers asks for 10 MiB at most |
| `stream_read_complete` | a run that asks for an allocation of 64 MiB or more (`AsksRoom`) | 5 of its 8 callers allow a file that long (`encode_lavc.c`, `demux_lavf.c`, `demux_mf.c`, `demux_sbr.c` and `stream_read_file2`). They are left out for such a file only. The other 3 ask for 1,000,000 bytes at most |
| the same | a partial read of a stream with a multiple of 2^32 bytes left, or one byte less (`LeftOver`) | 1: `player/javascript.c`'s `read_file`, on a file of that length. mpv then never returns (below) |
| all 24 | a stream whose `requested_buffer_size` is above 2^24 (`RingAsk`, from the ring round) | none by default (128 KiB). The option `stream-buffer-size` allows 512 MiB |
| all 24 | a stream of a backend that the port does not have: DVD, Blu-ray, CD, DVB, archives and curl | the build of mpv the C comes from has none of them |

The first three are limits of the C model: it refuses an allocation of
64 MiB or more.

**What closed.** The heartbeats are the sum over the theorem's file, whose
hoisted theorems have a budget of 3,000,000 each; the figures are those of
this round's full search (`--prove`, `--jobs 1`):

| Theorem | Heartbeats | Seconds | Template | Takes |
| --- | ---: | ---: | --- | --- |
| `mp_rand_seed` | 13,724 | 3 | `sides/sims_seed.rs`, `Equiv/SimSeed.lean` | one function |
| `mp_guess_lang_from_filename` | 3,255,677 | 208 | `sides/sims_lang.rs`, `Equiv/SimLang.lean`, `SimLangScan.lean` | one function |
| `term_disp_width` | 2,802,350 | 172 | `sides/sims_width.rs`, `Equiv/SimWidth.lean`, `SimWidthItems.lean` | one function |
| `mp_mkostemps` | 374,825 | 29 | `sides/sims_name.rs`, `Equiv/SimTempName.lean` | one function |
| `mp_hash_to_bstr` | 42,821 | 8 | `sides/sims_hash.rs`, `Equiv/SimHash.lean` | one function |
| `mp_save_to_file` | 476,267 | 42 | `sides/sims_save.rs`, `Equiv/SimTempFile.lean` | one function |
| `mp_normalize_path` | 3,857,091 | 213 | `sides/sims_normal.rs`, `Equiv/SimNormal.lean`, `SimPath.lean`, `SimPathRound.lean` | one function |
| `mp_charset_guess` | 3,057,286 | 199 | `sides/sims_guess.rs` (the urls round's) | two: `misc/`'s and `stream/`'s copy |
| `mp_append_escaped_string`, stronger | 5,937,380 | 305 | `sides/sims_unescape.rs`, `Equiv/SimFirstView.lean` | one function |

**Seven new templates take exactly one function each.** A template takes a
function by the types of both sides and the list of its C side's
operations, never by name, but such a list is long, and only one function
has it.

**What this round's theorems leave out.** Nothing that mpv does in ordinary use.
In plain words:

| Theorem | What it leaves out |
| --- | --- |
| `mp_rand_seed`, `mp_mkostemps`, `mp_save_to_file` | a system that has no random bytes to give. The C then mixes the addresses of the function and of a local into the clock's value, and no port can compute those. `mp_rand_seed` needs random bytes only for the seed 0 |
| `mp_hash_to_bstr` | an algorithm other than `MD5` and `SHA256`, the two that the port has. mpv's four callers pass no other |
| `mp_normalize_path` | mpv started in a directory whose path has about 2^20 bytes or more (the C model refuses an allocation of 64 MiB or more, and the bound of a string is taken far below that) |
| `mp_append_escaped_string` | nothing new. It left out calls of ordinary use before ("The view", below) |

**The view that `mp_append_escaped_string` leaves.** Its theorem took a
hypothesis, `h_dst_held`: `dst` holds an allocation, or the string has an
escape before its closing quote. That left out 86,592 of 193,177 checked
calls of `expand_escaped_string` (`player/command.c`). The hypothesis is
gone. The theorem now says what `dst` is in two cases:

* a talloc buffer that holds the port's bytes (`Equiv.TaBstr`), as before;
* or, only where `dst` held no allocation and the string has no escape
  before its closing quote, a view of the string's own bytes that holds
  the port's bytes (`Equiv.FirstView`). In C, the "guarantee copy"
  compares `dst->start` with `src->start` after `src` moved on, so it
  sees no view that has bytes. `docs/research/outs-check/held_check.py`
  runs both of mpv's callers: 68,227 of the 86,592 calls leave a view and
  18,365 no bytes, 0 differ, and none of `read_str`'s 75,736 calls is one
  of them. Planted: `held`, `copy`, `parent`, `caller`: each fails.
  `outs_check.c` checks the statement on 27 written cases.

`read_str` calls the function only for a string with an escape. Its script
takes the theorem without the second case
(`sims::unescape::copied_to`), from a hypothesis `h_dst_copied` that the
script proves.

The second case is a bug of mpv's, not of the port: `expand_escaped_string`
goes on to append to that view as if it were an allocation. For `a"b` this
stops at an assertion in a build with talloc's checks
(`docs/research/outs-check/held_check.py --view`), and is undefined in one
without.

**The hypothesis on the port alone that is gone.** `read_str`, `read_sub`
and `json_parse` took `Equiv.Read.EscapeRoom`: the port's reader of escapes
returns and gives fewer than 2 MiB. It is a theorem now
(`Equiv/EscapeTotal.lean`): for each string shorter than 1 MiB, the port's
`mp_append_escaped_string` returns, and gives at most twice as many bytes
as the string has. The proof goes through the port's `strtoll`, `bstr_cut`,
`bstr_splice`, and its writer of UTF-8.

**The port** (rmpv `phillip/equiv-wip-last`), where it did not do what the
C does:

* b89ac5a: `mp_save_to_file` makes the calls that the C makes, one by one
  (`fdopen`, `fwrite`, `fclose`, `close`), where it had one call of the
  world for the four. `mp_charset_guess` logs the five lines that mpv logs.
* 578f6b4: a stream of the port's world kept the bytes of a write that had
  failed and tried them again at the `fclose`, which then failed where
  glibc's does not. The checker of the contracts found it.

Each has a difftest. The Aeneas side of `misc/` and of `stream/` is
translated again.

**The hypotheses that are new, and their checks:**

| Theorem, hypothesis | In plain words | Checker, and its planted bugs |
| --- | --- | --- |
| `mp_guess_lang_from_filename`, `h_lang_start_heap`, `h_flags_heap` | the two integers that it writes are no variables at file scope: it reads its table of flag words after it wrote through them | `docs/research/callers-check/callers_check.py`, at mpv's 3 callers: none outside. Planted: `static`, `pointer`, `caller`: each fails |
| `mp_mkostemps`, `h_errno_template`, `h_template_short` | the string is apart from `errno` and shorter than 2^31 bytes | the same, at mpv's 2 callers. Planted: `literal`: fails |
| `mp_hash_to_bstr`, `h_algorithm_known` | the name is `MD5` or `SHA256` | the same, at mpv's 4 callers. Planted: `algorithm`: fails |
| `mp_hash_to_bstr`, `mp_save_to_file`, `mp_normalize_path`, the parents of the blocks | each live block's parent is a block that the memory holds. talloc keeps this so | `docs/research/contract-check/blocks_check.c` |
| `mp_normalize_path`, `Equiv.Host.PathsFit`, `CwdSmall` and the bound on a string of the environment | the paths that the system gives are shorter than 1 MiB | `docs/research/contract-check/realpath_check.rs`, up to 11,884 bytes: 576 and 60 cases, 0 differ. Planted: 67 and 288 cases differ |

**The contracts that are new**, each with a checker in
`docs/research/contract-check/`:

| Contract | Of | Checker | Planted bugs |
| --- | --- | --- | --- |
| `Equiv.Contract.tprintfName` | `mp_tprintf_buf` with `"%06zx"` | `tprintf_name_check.rs`: 5,048,960 numbers, 0 differ | 2,437,731 differ |
| `hashAlloc`, `hashInit`, `hashUpdate`, `hashFinal`, `hashGetSize`, `hashFreep` | FFmpeg's six `av_hash_*` functions, for MD5 and SHA-256 | `av_hash_check.rs`: 1,848 digests, 0 differ | 3 digests of each differ |
| `Equiv.Host.Files`: `fdopen`, `fwrite`, `fclose`, `close`, `rename`, `unlink` | glibc's calls, against the port's world | `files_check.rs`: 4,106 cases, 0 differ | 1,006 cases and 1 case differ |
| `Equiv.Host.Files.realpath` | glibc's | `realpath_check.rs` (above) | above |
| `strdupAppendBuffer`, `strndupAppendBuffer` | mpv's appends to a talloc string | `ta_append_check.c`: 400,000 cases, 0 differ | 398,672, 400,000 and 299,885 differ |
| `vsnprintfBlocks`, `getcwdBlocks`, `statBlocks`, `getenvBlocks`, `taAsprintfBlocks` | what a callee leaves of the program's allocations. Only a function that frees a talloc context of its own needs it | `blocks_check.c`: 80,000 calls, 0 differ; `av_hash_check.rs` for `vsnprintf` | five bugs, 9,984 to 20,000 calls differ |

The contract of `mp_msg` (`Equiv.Host.mpMsg`) says what it said, for the
argument type of either translation: `misc/` and `stream/` each have their
own `cprintf::CArg`, with the same constructors (`Equiv.Host.LogArg`).

**Memory.** Lean keeps the info trees of a file until the file ends, and
the file of `mp_normalize_path` passed 3 GB with them. A generated file
is now elaborated without them (`equiv_quiet`, `Equiv/Tactic.lean`), and
that one needs 1.33 GB.
`bstr_case_startswith` was seen at 3,001,636 kB in this round: that number
counts the pages of mapped `.olean` files. Its own memory peaked at
632,280 kB, the same as in the three rounds before.

**What is left open in `misc/`**: nothing.

**Checks.** After the merge with the fourth ring round, a full search of
`misc/` and one of `stream/`, then a second of each. The second of `misc/`
took every result from the cache. The second of `stream/` searched one
theorem again, the open `stream_slice_open2`, with the same outcome.
`lake build Equiv StreamEquiv`, and then the same with `--no-build`,
which finds every module up to date. A script over the library's sources
found six names that two modules declare. Four were this round's, which
have other names now. The other two are on main: each is one lemma with
one statement in two modules, which Lean allows. A scratch file then
imports every module of the library but the proofs. The merge broke one proof of the ring round, `stream_file.c`'s `fill_buffer`, as
`ArgsAre` now has the argument type as a parameter: `TreeFile.lean` names
the type, and the proof is back at its former size. All tests pass, with
those that compare the committed proofs with what the generator writes.
Full-lint's gates `code` and `hygiene` pass but for the link check, which
github.com answers with 403 here. The checkers above ran, each also with
its planted bugs. The difftests of rmpv 578f6b4 pass.

## Status after the fourth ring round: 119 of 122 proved in `misc/`, 116 of 121 in `stream/`

This round, ring (`equiv-ring`, from main at the urls round, merged with
main at the json round, c816b37, before its last searches), took the ring
buffer of `stream/stream.c` and the reads and seeks built on it: 24
functions, all stated before and none proved. All 24 are proved. Their
statements are new, as the old ones were false. `stream/` is at 116 of
121 generated theorems (116 of the 148 functions paired with a Rust
function); `misc/` is as the json round left it, 119 of 122 (119 of 127).
The port is not changed (rmpv 6d234bf). No theorem proved before is lost,
and no proof depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

| Selection | Urls round | Json round (main) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 110 of 114 | 119 of 122 | 119 of 122 | 119 of 127 |
| `stream/` | 92 of 121 | 92 of 121 | 116 of 121 | 116 of 148 |

**Calls that mpv makes and the theorems leave out**: the table in "Status
now" has them.

**A fault of mpv's, found on the way.** `stream_read_complete` takes the
bytes left and one more as an `int`, the size of its first buffer. In a
partial read of a file of 2^32 bytes that is 1, and of 2^32 - 1 bytes it
is 0. The buffer grows by half of itself, which is 0, so the function never
returns. Of 2^31 - 1 to 2^32 - 2 bytes it is negative, and mpv aborts on the
allocation. A
script reaches both with `mp.utils.read_file` on such a file.
`docs/research/stream-check/left_over_check.c` shows both on mpv's own
code. The port has the same loop, so nothing was changed in it.

**Why the old statements were false.** They related a `struct stream` at
one address and framed what the C side writes by byte ranges.

* A caller's buffer was a region of defined bytes; mpv hands buffers it
  has never written.
* `stream_read_more` hands `stream_read_unbuffered` a pointer into the
  stream's own ring. The port takes the ring out of the stream to lend a
  slice of it, so the callee's stream had no ring and the relation failed.
* Nothing related the stream that a slice, a concatenation or an AES
  stream wraps, and the frame said that it does not change.

**The design: a stream by the blocks it owns.** Every object that these
functions write is a whole allocation. So what is apart from what is a
fact about block numbers, not about byte ranges.

* `Tree wd K d m p v N` (`StreamEquiv/Tree.lean`): the stream at `p` is
  the port's `v` and wraps others at most `d` deep. `N` lists the blocks
  its reads and seeks may write: its struct, its ring, its backend's
  `priv`, and the same of each stream it wraps. Each block is listed once.
  `K` holds the blocks that stay as they are: static objects and strings.
* `Bare` is `Tree` without the ring. `stream_read_unbuffered` and each
  backend's `fill_buffer` take it, so the ring is a caller's buffer like
  any other.
* `Moved m m' A A' W` (`Equiv/Owned.lean`) is the frame: only the blocks
  of `A` and the bytes of `W` changed, and each new live block is in `A'`.
  It composes, so each callee is a step.
* `AllFill`, `AllSeek`, `AllSize` and `AllWrite` are the contracts of the
  backends' functions, reached through the struct's pointers. They have
  the form of these theorems themselves.
* A C number is written as the image of the port's (`Equiv/Image.lean`),
  and conditions and bounds are `omega` over whole numbers. `bv_decide` is
  in none of these proofs.
* `tree_run` (`StreamEquiv/TreeRun.lean`) runs both sides one step at a
  time and takes the theorems of callees as steps.

**The templates.** `Shape::of` (`src/equiv/owned.rs`) picks one by what the
C function does (its loops, its calls, its parameters), never by name. The
texts are in `src/equiv/owned/`. **14 of the 17 take exactly one
function**:

| Template | Takes |
| --- | --- |
| no loop (`RUN`) | 7: `stream_read_partial`, `stream_read_peek`, `stream_seek_unbuffered`, `stream_seek`, `stream_seek_skip`, and the helpers `stream_drop_buffers` and `stream_rebase_position`, proved before by the struct tier |
| `pass.lean`: a call handed on to the stream it wraps | 3: `stream_slice.c`'s `fill_buffer` and `seek`, `stream_aes_ctr.c`'s `seek` |
| `leaf.lean`: a read from outside | 2: `fill_buffer` of `stream_cb.c` and `stream_lavf.c` |
| `copy.lean`, `replace.lean`, `fill.lean`, `grow.lean` | 1 each: `ring_copy`, `stream_resize_buffer`, `stream_read_unbuffered`, `stream_read_more` |
| `fuller.lean`, `skip.lean`, `read.lean`, `write.lean`, `byte.lean` | 1 each: `stream_peek`, `stream_skip_read`, `stream_read`, `stream_write_buffer`, `stream_read_char_fallback` |
| `retry.lean`, `strung.lean`, `find.lean` | 1 each: `stream_file.c`'s `fill_buffer`, `stream_concat.c`'s `fill_buffer` and `seek` |
| `look.lean`, `gather.lean` | 1 each: `stream_skip_bom`, `stream_read_complete` |

A few library lemmas also speak of one function: `stream_get_size_owned`,
`stream_file_get_size_owned`, `Tree.tell` and `Tree.tell_alone` (of
`stream_tell`), `port_copy_le` and `port_peek_le`, and the definitions that
name `stream_read_complete`'s loop on the port's side
(`StreamEquiv/TreeGather.lean`).

**What closed** (this round's full search, `--prove`, `--jobs 1`):

| Theorem | Heartbeats of 8,000,000 | Seconds |
| --- | ---: | ---: |
| `ring_copy` | 51,848 | 5.4 |
| `stream_resize_buffer` | 388,185 | 24.0 |
| `stream_read_unbuffered` | 11,041 | 3.0 |
| `stream_read_more` | 322,237 | 22.8 |
| `stream_read_partial` | 42,954 | 5.1 |
| `stream_read_char_fallback` | 29,458 | 4.2 |
| `stream_read` | 48,243 | 6.0 |
| `stream_peek` | 12,975 | 3.7 |
| `stream_read_peek` | 9,431 | 3.9 |
| `stream_write_buffer` | 43,972 | 5.2 |
| `stream_skip_read` | 51,375 | 5.8 |
| `stream_seek_unbuffered` | 231,754 | 21.5 |
| `stream_seek` | 800,258 | 55.0 |
| `stream_seek_skip` | 60,172 | 7.3 |
| `stream_skip_bom` | 129,949 | 23.4 |
| `stream_read_complete` | 189,703 | 15.5 |
| `stream_aes_ctr.c`'s `seek` | 14,128 | 4.3 |
| `stream_cb.c`'s `fill_buffer` | 20,881 | 4.2 |
| `stream_concat.c`'s `fill_buffer` | 83,043 | 8.8 |
| `stream_concat.c`'s `seek` | 68,767 | 9.3 |
| `stream_file.c`'s `fill_buffer` | 451,308 | 31.7 |
| `stream_lavf.c`'s `fill_buffer` | 10,272 | 2.8 |
| `stream_slice.c`'s `fill_buffer` | 69,104 | 7.9 |
| `stream_slice.c`'s `seek` | 21,093 | 5.4 |

**The hypotheses, and their checks.** In plain words:

| Hypothesis | In plain words | Checker, and its planted bugs |
| --- | --- | --- |
| `h_s` (`Tree`, `Bare`), `h_statics` (`KeptIn`) | the struct, the ring, the `priv` and the same of each stream it wraps are allocations of their own, no two of them one; the strings and static objects are in none | `docs/research/stream-check/stream_tree_check.c`, claims T1 and T2: streams of a file, a client's callbacks, memory and libavformat, slices, AES streams and a concatenation of five, on mpv's own code: 149,802 checks, 0 differ |
| `h_fill` (`AllFill`), `h_seek`, `h_size`, `h_write` | each backend's function and the port's do the same to a stream of that backend: it writes only the stream's own blocks (a read, not even the struct or the ring; `get_size`, not the struct) and the bytes it says it read, at most the number asked for | the same program, claims F1 to W1: a hook before every backend's function, with a copy of all of mpv's memory before each call: 17,869 checks, 0 differ. Planted: a slice's read that writes one byte more, 673 differ; a `get_size` that counts in the struct, 829; a `seek` that writes the URL, 496. That the port does the same is what rmpv's difftests of `stream/` compare |
| `h_buf`, `h_buf_off`, `h_buf_room`, `h_len` | the caller may write `len` bytes at its buffer, in none of the stream's blocks; bytes to write are not fewer than 0 | `docs/research/stream-check/stream_calls_check.c`: it plays 14 files with libmpv and checks each call of `stream.c` from another file, some 2,000: 0 broken. Planted: 3 bad calls, 3 found |
| `h_buf_pos` | a backend's `fill_buffer` is asked for more than 0 bytes | `stream_tree_check.c`, F1 |
| `h_ask`, `h_alloc` (`AsksRoom`), `RingAsk` | the sizes above | `stream_calls_check.c`, R1 and C2 |
| `h_parents` (`ParentsIn`) | from an earlier round | `docs/research/parents-check` |
| `h_ctx`, `h_ctx_off` | the parent of the result is NULL or a talloc allocation, none of the stream's | `stream_calls_check.c`, C1 |
| `h_left` (`LeftOver`) | the partial reads above | `docs/research/stream-check/left_over_check.c`: 12 file sizes around 2^31, 2^32 and 2^33, 0 differ. Planted: 2 differ |
| `h_fn` | the stream's member points to this very function | it is the function's own call |

**Two contracts with the world are stronger.** `Equiv.Host.read` and
`Equiv.Host.readFn` now say that an error is -1, never less. The first is
POSIX. The second is `mpv/stream_cb.h`'s word to a client, and
`readFn` also takes that a client writes no byte past the count it
returns, which the header does not say. A client that breaks either is
outside the theorems. The checkers are `read_prefix_check.c` and
`client_cb_check.c` in `docs/research/contract-check/`, both extended.

**What the contracts of the backends still assume.** They are hypotheses,
and no Lean theorem joins them to the proofs yet:

* The theorems of the wrapping backends are at depth `d + 1` with the
  contracts at depth `d`, so induction over the depth would close the
  cycle. That induction is not written.
* `stream_bstr.c`'s `fill_buffer`, the `seek` of the backends that wrap
  none, each `get_size` and `stream_file.c`'s `write_buffer` are proved,
  but by the older statements, which relate a stream by byte ranges. They
  would have to be stated by blocks too.
* `stream_aes_ctr.c`'s `fill_buffer` has no proof: it needs a contract for
  libavutil's AES.
* `AllFill` and its like also take that more fuel changes no run. That is
  a fact about the emitted C and no run can check it.

**What is left open in `stream/`** (five of the 121 generated theorems):
`mp_parse_content_disposition`, `stream_slice.c`'s `parse_slice_range`,
and the `open2` of `stream_memory.c`, `stream_env.c` and
`stream_slice.c`, each where it stopped before. None was a target. The
last still takes the backends' `fill_buffer` and `seek` by their older
statements, which are false, so it must be stated by blocks before it is
tried again. No proved theorem takes those contracts. The
other 27 paired functions have no statement; `equiv/stream/summary.txt`
gives the reason for each.

**Checks.** A full search of `stream/` and one of `misc/` on the merge
with the json round, then a second of both that took every result from
the cache and changed nothing. `lake build Equiv StreamEquiv` checks
every module, and Lake then finds all of them up to date. It first found
four names that two library modules declared, one of them this round's
each time. This round's have other names now. The axioms of each of the
235 proofs are the three above, and no generated file has a `sorry`. The
code gates pass. So do the hygiene gates, but for the link check, which
GitHub answers with 403 here. The checkers in the table ran with 0
differences, and each of their planted bugs was found.

## Status after the json round: 119 of 122 proved in `misc/`, 92 of 121 in `stream/`

This round, json (`equiv-json`, from the tree3 round, 3e3f087, merged
with main at the escape2 round, 74909a7, and after the urls round,
before its last searches), took `misc/json.c`: first its five writers,
then its reader. All nine functions are proved: `write_json_str`,
`json_append`, `json_append_str`, `json_write`, `json_write_pretty`,
`read_id`, `read_str`, `read_sub` and `json_parse`. Eight of them had no
statement before. `misc/` is at 119 of 122 generated theorems (119 of
the 127 functions paired with a Rust function), `stream/` at 92 of 121
(92 of 148). The port is not changed (rmpv 6d234bf). One statement that
was proved before changed: `mp_append_escaped_string`'s, which says one
fact more ("The NUL that the reader of escapes leaves", below). No
theorem proved before is lost, and no proof depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.

| Selection | Tree3 round (3e3f087) | Urls round (main) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 106 of 114 | 110 of 114 | 119 of 122 | 119 of 127 |
| `stream/` | 75 of 114 | 92 of 121 | 92 of 121 | 92 of 148 |

**What each theorem leaves out**, or takes from a contract:

| Theorem | Values it leaves out | Sizes it assumes | What it does not say | Contracts |
| --- | --- | --- | --- | --- |
| `write_json_str` | none | the string is shorter than 1 MiB, the buffer than 2 MiB before and after | whether a NUL follows the buffer's bytes | `vsnprintf` |
| `json_append` | a tree that holds a NaN with its sign bit set | the text that it appends is shorter than 1 MiB, the buffer than 2 MiB before and after | the same | `vsnprintf` |
| `json_append_str`, `json_write`, `json_write_pretty` | the same as `json_append` | the same as `json_append` | the same | `vsnprintf` |
| `read_id` | none | the text is shorter than 1 MiB | where it returns -1, what the node holds; whose child a new allocation is | none |
| `read_str` | none | the text is shorter than 1 MiB; no string in it with an escape gives 2 MiB or more (`Equiv.Read.EscapeRoom`) | the same as `read_id` | `av_log2`, `strtoll` |
| `read_sub`, `json_parse` | none; but which NaN `strtod` gives is lost, as the C model has one | the same as `read_str` | the same as `read_id` | `av_log2`, `strtoll`, and `errno` after `strtoll` and after `strtod` |
| `mp_append_escaped_string` (the escape2 round's, stronger now) | a buffer without an allocation, where the string has no escape before its closing quote: C leaves a view there, not a copy | the buffer is shorter than 2 MiB before and after | nothing new | `av_log2`, `strtoll` |

*The NaN.* C prints `-nan` for a NaN whose sign bit is set, and the C
model's `double` has one NaN, without a sign, so the model prints `nan`
for it (`Equiv.Json.Printed`). Every other `double` is in the theorems,
the other NaNs and both infinities among them.

*The sizes* are the C model's: it refuses an allocation of 64 MiB or
more.

*The NUL after a writer's text.* mpv's code writes one after every
append. The theorem of `bstr_xappend` does not say so, and the writers'
rest on it.

*The node where a reader returns -1.* `json.h` says that it is invalid
then. The theorems say that the text, the cursor and the memory around
it are as the port has them.

**What closed.** The figures are those of this round's full search of
`misc/` (`--prove`, `--jobs 1`). The heartbeats are the sum over the
theorem's file, whose hoisted theorems have a budget of 3,000,000 each:

| Theorem | Heartbeats | Seconds | Template |
| --- | ---: | ---: | --- |
| `write_json_str` | 289,508 | 96.6 | a string written with escapes |
| `json_append` | 223,882 | 77.6 | a tree written |
| `json_append_str` | 7,860 | 3.5 | a tree appended to a C string |
| `json_write` | 353 | 2.7 | a call handed on |
| `json_write_pretty` | 354 | 2.9 | a call handed on |
| `read_id` | 10,418 | 4.0 | a name read |
| `read_str` | 284,702 | 74.4 | a string in quotes read |
| `read_sub` | 412,068 | 65.3 | a value and a list read |
| `json_parse` | 412,080 | 81.6 | a value and a list read |

**The templates.** Each takes a function by the types of both sides and
the exact list of its C side's operations (`sims::ops`), never by name.
As such a list is long, **every one but one takes exactly one function**:

| Template | Takes | Generator | Library |
| --- | --- | --- | --- |
| A string written with escapes | `write_json_str` | `sides/sims_writer.rs` | `Equiv/SimWriteStr.lean`, `PrintfRun.lean`, `PrintfConv.lean` |
| A tree written, by a function that calls itself | `json_append` | `treearg.rs`, `sides/sims_writer.rs`, `sides/tree_args.rs` | `Equiv/SimWriteTree.lean`, `WriteTreeLoop.lean`, `WriteTreeSteps.lean`, `JsonTree.lean`, `JsonText.lean`, `TreeOutside.lean`, `AppendCall.lean`, `FloatBits.lean` |
| A tree appended to a C string behind a `char **` | `json_append_str` | `sides/sims_writer.rs`, `tastr.rs` | `Equiv/TaStr.lean`, `SimTaStr.lean` |
| A function that hands such a call on | `json_write` and `json_write_pretty` | the same | the same (`sim_handed_on`) |
| A name read off a text | `read_id` | `tree_read.rs`, `sides/tree_reads.rs` | `Equiv/Read.lean`, `SimRead.lean` |
| A string in quotes read off a text | `read_str` | the same, `ended.rs` | `Equiv/ReadStr.lean`, `ReadEscape.lean`, `ReadCalls.lean`, `TaEnded.lean` |
| A value and a list of values, by two functions that call each other | `read_sub` and `json_parse`, one theorem each from the one template | `tree_read_value.rs`, `sides/tree_reads.rs` | `Equiv/ReadList.lean`, `ReadSub.lean`, `ReadValue.lean`, `NumberErrno.lean`, `SimReadSub.lean`, `SimReadValue.lean` |

**The writers.** `write_json_str` appends `"\\%c"` or `"\\u%04x"` with
`bstr_xappend_asprintf` where the port appends the letter or two hex
digits itself. `Equiv/PrintfRun.lean` runs the port's printf engine on
the two formats, so the contract of `vsnprintf` gives the C side's bytes.
`json_append` is proved by induction on the depth of the tree, which no
part of the buffer holds (`Equiv.memWithout`): appending moves the
buffer and changes no byte of the tree. A `char **dst`
(`Equiv.TaStr`) is NULL with the port's vector empty, or the start of a
talloc allocation with the bytes and then a NUL.

**The design of the reader.** It was written down before the work, and
held:

* *The relation.* The reader changes its text in place: it ends a string
  with a NUL and hands out a pointer into the text. So the node it gives
  reads the text. `Equiv.Read.Stays` says what the caller needs of it:
  the node is related to the port's value at any place its 16 bytes are
  moved to, in every memory that keeps the new allocations and the
  text's bytes *before the cursor*. The rest of the text may change, and
  the next call changes it. `Equiv.Read.Gives` is the whole claim of a
  reader: the same number, the cursor where the port's position is, the
  text as the port's, and where the number is 0 the node, which stays.
* *The induction.* `json_parse` with `max_depth` d calls `read_sub` with
  d - 1, which calls `json_parse` with the same depth. So
  the theorems of the two are proved together, by induction on the
  depth (`Equiv.Read.ValueSpec.all`): `read_sub` at d from `json_parse`
  at d, and `json_parse` at d from `read_sub` at d - 1. Where `max_depth`
  is 0 or less, `json_parse` returns -1 at once. More fuel is no
  change for the two together (`read_fuel_mono`), as neither has it
  without the other.
* *The list.* `read_sub` grows two arrays with talloc while the elements
  already in them read the text and their own allocations.
  `Equiv.Read.ListAt` holds that state: the elements stay across a move
  of their array and across the next element's read.
* *The numbers.* `json_parse` reads `errno` after `strtoll` and
  `strtod`. The port's models of the two return whether the number was
  out of range. See the contracts below.

**The NUL that the reader of escapes leaves.** `read_str` hands the
bytes that `mp_append_escaped_string` appended on as a C string, and
that function's theorem did not say that a NUL follows them. Now it
does: its statement is one fact stronger than the escape2 round's
(`Equiv.TaFreshEnd` for `Equiv.TaFresh`, `src/equiv/ended.rs`). Its
script states the theorems of `bstr_xappend`, `mp_append_utf8_bstr` and
`mp_parse_escape` again with that fact and proves each by its own
script; those functions' own theorems are stated as before. It took
337.0 s and 5,720,365 heartbeats over its file.

**The hypotheses that are new, and their checks.** In plain words:

| Theorem, hypothesis | In plain words | Checker, and its planted bugs |
| --- | --- | --- |
| the four writers of a tree, `Equiv.Json.Printed` | the tree holds no NaN with its sign bit set (above) | `docs/research/json-check/json_write_check.c`: mpv's own code on 100,000 random trees, and the text of 1,000,000 doubles: 0 differ. Planted: `-DPLANT_NAN`, 175,312 differ |
| the same, `Equiv.memWithout` | no part of the tree is in the buffer, or in the `struct bstr` or pointer that holds it | the same program. Planted: `-DPLANT_ALIAS`, 9,989 differ |
| the same, `h_src_small` | the text of the tree is shorter than 1 MiB. It is a limit of the C model, which refuses an allocation of 64 MiB or more | the same program |
| the readers, `h_src_str`, `h_src_pos`, `h_src_small` | the cursor is in the text or at its NUL, and the text is shorter than 1 MiB (the C model's limit again) | `docs/research/json-check/json_read_check.c`: every call that mpv's own `json.c` makes of the four on 200,000 random texts, 816,780 calls: 0 differ. Planted in the claims: `-DPLANT_TEXT`, 385,667 differ; `-DPLANT_STAY`, 104,172 |
| the readers, `h_dst_src`, `h_dst_text`, `h_src_apart` | the node, the cursor and the text lie apart | the same program. Planted: `-DPLANT_APART`, 110,637 differ |
| `read_str`, `read_sub`, `json_parse`, `Equiv.NotStatic` | none of the three is a static object or a string literal of the program | the same program. Planted: `-DPLANT_STATIC`, 816,780 differ |
| the same, `h_src_room` (`Equiv.Read.EscapeRoom`) | the port's reader of escapes gives fewer than 2 MiB for each string with an escape that is no longer than the text | `docs/research/json-check/escape_room_check.rs`: 4,177,251 strings, each gives no more bytes than it has, so the hypothesis holds of every text shorter than 1 MiB. Planted: `--cfg plant`, 1,442,428 give more. It is proved since, and the checker removed ("Status after the last round of `misc/`") |
| `read_sub`, `json_parse`, `h_p_errno` and the four after it | `errno` is an `int` that may be written, apart from the node, the cursor and the text, and no static object of the program | `json_read_check.c`. Planted: `-DPLANT_ERRNO`, 816,780 differ |

**The contracts that are new** (`Equiv/NumberErrno.lean`), of `read_sub`
and `json_parse`:

* `contract_errno`: `__errno_location ()` returns the same address every
  time, and writes nothing but the word at it.
* `contract_strtoll_errno` and `contract_strtod_errno`: on a C string and
  8 writable bytes, with `errno` 0, the call returns the port's number,
  moves the end pointer by the bytes the number took, leaves `errno` 0
  exactly where the port says that the number is in range, and writes
  nothing else.

`docs/research/contract-check/number_errno_check.rs` runs glibc's two
functions and the port's on 432,800 strings each: 0 differ. Planted:
`--cfg plant` (an underflow is taken to be in range), 10,511 cases of
`strtod` differ; `--cfg plant_keep` (`errno` is not set to 0 first),
349,401 of `strtoll` and 378,783 of `strtod`.

The older contract of `strtoll`, which `mp_parse_escape` takes, says that
the call writes the end pointer alone. Said of `errno` too, the two would
disagree on every number out of range. So the new contracts are of the
two calls that C makes, the number's and then `__errno_location ()`: the
model's word takes its value when its address is asked for.

The contracts can all be met. `Equiv.Contract.numberErrno_together`
(`Equiv/NumberErrnoModel.lean`) gives a `strtoll`, a `strtod` and an
`__errno_location` that meet the older contract of `strtoll` and the
three new ones together, about one `errno` word, and that return
wherever the port's functions do. The theorem takes two facts about the
port's two functions as hypotheses: they read a string up to its first
NUL, and a number takes no more bytes than the string has.

**What is left open in `misc/`** (three of the 122 generated theorems):
`term_disp_width`, `mp_guess_lang_from_filename` and `mp_rand_seed`, as
after the escape2 round. The other five paired functions have no
statement; `equiv/summary.txt` gives the reason for each.

**Checks.** One full search of `misc/` and one of `stream/` on the merge
with the urls round, and a second of `misc/`, which searched the two
theorems whose callee's module the first had written. `lake build Equiv
StreamEquiv`, and then the same with `--no-build`, which finds every
module up to date. A scratch file that imports every module of the
library but the proofs, which finds a name defined twice: there was one,
and this round's is renamed. The tests of `src/equiv`, which compare the
committed proofs with what the generator writes. Full-lint's gates
`code` and `hygiene`: all pass but the link check, which github.com
answers with 403 here. The checkers above, each also with its planted
bugs. The port did not change, so its difftests were not run again.

## Status after the urls round: 110 of 114 proved in `misc/`, 92 of 121 in `stream/`

That round, urls (`equiv-urls`, from the handles round, merged with main
at the tree3 round, 3e3f087, and at the escape2 round, 74909a7, before
its last searches), brought the step logic of the escape rounds
(`equiv/Equiv/Sim.lean`) to `stream/`'s functions about strings, URLs
and lists of names. Its 14 targets had no proof. 13 have one now, and so
do three functions that were not on its list: `stream/`'s copy of
`bstrrchr`, `mp_charset_guess` and `stream_print_proto_list`. One target
stays open, `mp_parse_content_disposition`. `misc/` stays at 110 of 114
generated theorems (110 of the 127 functions paired with a Rust
function), and `stream/` is at 92 of 121 (92 of 148; `bstrrchr` is new
in the selection). The port is not changed (rmpv 6d234bf). No theorem
proved before is lost, and no proof depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`.

| Selection | Tree3 round (3e3f087) | Escape2 round (main, 74909a7) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 106 of 114 | 110 of 114 | 110 of 114 | 110 of 127 |
| `stream/` | 75 of 114 | 76 of 114 | 92 of 121 | 92 of 148 |

**What closed.** The figures are those of this round's full search of
`stream/` (`--prove`, `--jobs 1`). The heartbeats are the sum over the
theorem's file, which first proves the theorems of its callees, each
under a budget of its own:

| Theorem | Tier | Heartbeats | Seconds | Template |
| --- | --- | ---: | ---: | --- |
| `mp_url_unescape_inplace` | loop | 77,020 | 9.0 | `sims_text.rs`, `Equiv/SimText.lean` |
| `mp_url_unescape` | loop | 78,091 | 9.9 | `sims_text.rs`, `Equiv/SimTextCopy.lean` |
| `mp_file_url_to_filename` | loop | 761,005 | 68.2 | `sims_text.rs`, `Equiv/SimGrown.lean` |
| `mp_file_get_path` | loop | 942,994 | 85.0 | `sims_text.rs`, `Equiv/SimGrown.lean` |
| `mp_url_escape` | loop | 267,357 | 56.1 | `sims_percent.rs`, `Equiv/SimPercent.lean` |
| `normalize_url` | loop | 886,884 | 121.7 | `sims_listed.rs`, `Equiv/SimListed.lean` |
| `check_stream_network` | loop | 9,647 | 3.8 | `sims_known.rs`, `Equiv/SimKnown.lean` |
| `parse_line` | loop | 18,336 | 3.8 | `sims_columns.rs`, `Equiv/SimColumns.lean` |
| `get_safe_protocols` | loop | 196,234 | 19.3 | `sims_lists.rs`, `Equiv/SimLists.lean` |
| `get_unsafe_protocols` | loop | 539,697 | 66.7 | `sims_lists.rs`, `Equiv/SimLists.lean` |
| `stream_get_proto_list` | loop | 882,886 | 93.2 | `sims_lists.rs`, `Equiv/SimTables.lean` |
| `stream_has_proto` | loop | 680,706 | 85.0 | `sims_lists.rs`, `Equiv/SimTables.lean` |
| `header_to_utf8` | loop | 2,577,377 | 196.6 | `sims_stolen.rs`, `Equiv/SimStolen.lean` |
| `stream_print_proto_list` | loop | 967,582 | 103.6 | `sims_lists.rs`, `Equiv/SimShown.lean` |
| `mp_charset_guess` | loop | 455,126 | 56.6 | `sims_guess.rs`, `Equiv/SimGuess.lean` |
| `bstrrchr` | loop | 75,705 | 7.4 | the loop tier, as `misc/` has it |

**Every template of this round takes one function.** There are 16. Each
takes a pair by how its arguments pass and by the exact list of its C
side's operations, and none names a mpv function, but no other function
of the two selections has the same list. The one for `mp_is_url` takes
it in both selections. The parts of the library that the scripts are
made of are not tied to one function: the unescaping loop serves
`mp_url_unescape_inplace` and, on a copy, its three callers; the rules
for lists of names serve five functions; the script for a callee at a
NULL out-pointer (`Equiv/SimNull.lean`) serves the callers of
`mp_split_proto`.

**The strings and URLs.** `mp_url_unescape_inplace` writes the string it
reads: `Equiv/SimText.lean` runs its loop in a world where one block, the
string's, changes, and the bytes behind the write position are the port's
output. A write past the read position cannot happen, as an escape is
three bytes and its result one. Its callers copy the string first
(`talloc_strdup`, which stops at the first NUL), and the same loop then
runs on the copy. `mp_split_proto` and `mp_is_url` have a cheaper script
(`Equiv/SimScan.lean`). `mp_url_escape` allocates three bytes for each
byte and fills them from the start (`Filled`, `Equiv/SimFilled.lean`),
and `normalize_url` walks a static list of prefixes.

**The lists of names.** `get_safe_protocols`, `get_unsafe_protocols`,
`stream_get_proto_list`, `stream_has_proto` and `stream_print_proto_list`
grow a talloc array of `char *`, copy names under it, take lists from
their callees and free them. `NamesHeld` (`Equiv/HeldNames.lean`) is the
memory of such a function: which arrays it holds, each with its names, and
which locals. There is one rule for each thing the C side does with them.
What a callee returns is stated by one relation now, `Equiv.NewNames k`,
in place of `Made` and `NewStrList`: nothing the call made is live but
the list, the list is the port's, and it has fewer than `2 ^ k` names,
each shorter than 4096 bytes. The bound is needed because the model has
no allocation of 64 MiB: a caller that joins lists must know that they
are short. The generator picks `k` from the callees (`width`,
`src/equiv/strlist.rs`): 12 for FFmpeg's lists, 14, 16 and 18 above
them. The static tables (`safe_protos`, `stream_list` and the
descriptions it points to) are read from a snapshot of what
`Stream.Statics.init` leaves (`Equiv/Snapshot.lean`,
`Equiv/StaticRows.lean`, `Equiv/StaticMembers.lean`), which is computed
once for all theorems.

**`ParentsIn` speaks of live blocks only.** The lists round had widened
this hypothesis to every block, live or freed, as the model's
`ta_realloc_size` gave the new block as the parent to each block that
named the old one, freed ones too. C has no such freed blocks, and the
wide form could not be kept across a call of the outside world: the
contract of `mp_msg` says that the program's blocks are as they were, but
nothing of the freed blocks a logger may leave behind.
`stream_print_proto_list` logs first and then asks for the list. Now the
model moves the live children only (`lean/Achates/Talloc.lean`), as C
does, and `Equiv.ParentsIn m` says: every live block names as its parent,
if it has one, a block the memory holds. That is what
`docs/research/parents-check` always checked against mpv's `ta.c`. Every
theorem that assumes it says more than before.

**`mp_charset_guess` is paired by the port's own form of it**
(`src/equiv/logged.rs`). The C function logs, and the port writes that as
a function of `network.rs`, `charset_guess`, that asks the misc function
for the charset and logs what C logs. `stream/`'s copy is stated against
that one. `misc/`'s own copy stays without a statement. The theorem says nothing of the logger itself: it holds for any
pointer and any logger, and the contract of `mp_msg` compares the
messages.

**`header_to_utf8`: an allocation moved under the caller's context.** It
takes `text` as it is or what `mp_iconv_to_utf8` allocated, tells the two
apart by comparing the pointers (`conv.start != text.start`), and moves
the allocation with `talloc_steal`. Its frame is weaker than that of the
other functions that allocate (`Equiv.GrownOrLoose`,
`Equiv/Loose.lean`): every live block the call leaves is a talloc
allocation under `tmp`, **or one without a parent**. So the theorem does
not rule out a leak: a second allocation, or the string itself left
without a parent. The reason is in the callee's theorem, which says that
all it leaves is without a parent, not that this is one block; and in C
two pointers to different objects may compare equal where one is the end
of its object, so that the test may answer that nothing was allocated.
What the function returns, and what it writes, is proved in full.

**The hypotheses that are new, and their checks.** In plain words:

| Theorem, hypothesis | In plain words | Checker, and its planted bugs |
| --- | --- | --- |
| `parse_line`, `h_cols` and two more | `cols` points to 7 pointers that the function may write; these 56 bytes, the 8 bytes of `ptr` and the line lie apart | `docs/research/columns-check/columns_check.c`, new: mpv's own `cookies.c` on 20,000 files, 178,817 calls, 0 outside the hypotheses, 0 differ. Planted: an array on the string's bytes (`-DPLANT=1`), a port that stores a column too early (`-DPLANT=2`: 174,048 differ); each is caught |
| `mp_url_escape`, `h_ok` | `ok` is NULL where the port has `None`, and else a C string of the port's bytes | `docs/research/optstr-check/optstr_check.c`, new: mpv's own function on 92,820 cases, 455 with NULL: 0 differ. Planted: a port that takes `None` for `~` (380 differ), a C side given NULL for an argument (36,691 differ) |
| the list functions, `Contract` of FFmpeg's two lists (stronger than before) | the list has fewer than 4096 names, each shorter than 4096 bytes | `docs/research/contract-check/lavf_list_check.c`, wider: 40 protocols and 354 demuxers. Five planted bugs, each caught |
| every theorem with `h_parents` (weaker than before) | every live block names as its parent, if it has one, a block the memory holds | `docs/research/parents-check/parents_check.c`: 20,000 calls, 69,439 links, 0 broken. Planted: a `ta_free` that keeps the children; caught after call 22 |

`check_stream_network` uses the contract of `fstatfs`, which the host
check already covered (`docs/research/contract-check/host_check.c`).

**Where `mp_parse_content_disposition` stops.** It was not emitted:
`MPMAX(bstrrchr(name, '/'), bstrrchr(name, '\\'))` holds two calls that C
puts in no order, and the emitter could not see that they do not write,
as `bstrrchr` was outside the selection. `STREAM_WITH` names `bstrrchr`
now, all 109 functions of `stream/` are emitted, and the function has a
statement. No template takes it, and the search leaves it open. What a
proof needs, in this order:

1. *Its frame.* The statement says that every live block the call leaves
   is under `talloc_ctx`. The function frees its context `tmp` with all
   that is under it, so what `header_to_utf8` leaves without a parent
   would stay live. The proved theorem of `header_to_utf8` does not rule
   that out (above). So either the theorems of `bstr_xappend`,
   `bstr_sanitize_utf8_latin1`, `mp_iconv_to_utf8` and `header_to_utf8`
   say that the call leaves one block (and that this block is the
   result's), or this function is stated with `GrownOrLoose` too, which
   is the smaller change and the weaker theorem.
2. *Its loop.* It cuts a header into `name=value` parts, with
   five `struct bstr` locals, one `continue` and one `break`. The port has that loop
   in a function of its own, `disposition_filenames`, which keeps `plain`
   and `ext` as vectors, not views, so the invariant relates two local
   views to two vectors.
3. *The options.* The contract of `mp_get_config_group`
   (`Equiv.Host.configMetaCp`) keeps the blocks the program had, and says
   that the options are a new allocation under `tmp`. It says nothing of
   what else the call leaves: the string `meta_cp` may lie in another new
   block, live and under nothing. With this contract the frame of the
   statement does not follow at all. The contract must say that the
   call's new live blocks are under `tmp`, and
   `docs/research/contract-check/config_check.c` must check it.

The first and the third are gaps in what the callees' theorems and
contracts say. They do not show that the C and the port differ, nor that
the function cannot be proved.

**What else is open in `stream/`** (28 more generated theorems) is as the
handles round and the tree3 round left it, below. `mp_icy_*`,
`cookies_lavf` and `load_cookies_from` are not this round's.

**Checks.** The full searches ran with one Lean process at a time.
`misc/`'s search before the merge of the escape2 round tried 112 of the
114 theorems, and took the other two from an earlier run of the same day
(two hours); the search on the merge took 111 from it and proved
`mp_is_url`, `mp_split_proto` and `mp_match_lang` again. `stream/`'s
search was stopped for the merge after ten theorems; on the merge it took
those ten from the cache and tried the other 111 (70 minutes). `ring_copy`
and `stream_seek_unbuffered` stop at the watchdog's 3 GB, and
`stream_read_unbuffered` runs out of heartbeats, as in earlier rounds.
`normalize_url` is proved close to that limit, with a peak of 2.9 GB. The
library's files were built one by one, and then `lake build Equiv
StreamEquiv` built every proof against them, which found nothing to
report. The checkers of the table pass on the real code and catch each
planted bug.

A search does not notice that two library files define the same name,
as no attempt file imports both. The escape2 round and this one had eleven
such names; this round's were renamed at the merge.

## Status after the escape2 round: 110 of 114 proved in `misc/`, 76 of 114 in `stream/`

That round, escape2 (`equiv-escape2`, from the escape round, fc25d66,
merged with main at the handles round, 7195e9d, and at the tree3 round,
3e3f087, before its last searches),
took the four targets the escape round left: `mp_iconv_to_utf8` (both
selections), `bstr_split_utf8`, `mp_append_escaped_string` and
`mp_match_lang`. All are proved, each by a new template of the step
logic (`equiv/Equiv/Sim.lean`). `misc/` is at 110 of 114 generated
theorems (110 of the 127 functions paired with a Rust function),
`stream/` at 76 of 114 (76 of 147). The port is not changed (rmpv
6d234bf). Two statements that were open changed, `mp_append_escaped_string`'s
and `mp_match_lang`'s; no statement of a theorem proved before did. No
theorem proved before is lost, and no proof depends on an axiom other
than `propext`, `Classical.choice` and `Quot.sound`.

| Selection | Tree3 round (main, 3e3f087) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 106 of 114 | 110 of 114 | 110 of 127 |
| `stream/` | 75 of 114 | 76 of 114 | 76 of 147 |

**What closed.** The figures are those of this round's full searches
(`--prove`, `--jobs 1`); `misc/`'s are of the search of all 107 theorems
before the merge of the tree3 round, which the search after it took from
the cache. The heartbeats are the sum over the theorem's
file, which first proves the theorems of its callees, each under a
budget of its own:

| Theorem | Tier | Heartbeats | Seconds | Template |
| --- | --- | ---: | ---: | --- |
| `mp_iconv_to_utf8` (`misc/`) | loop | 4,332,732 | 285.1 | `sims_hand_on.rs`, `Equiv/SimHandOn.lean` |
| `mp_iconv_to_utf8` (`stream/`) | loop | 2,109,888 | 133.9 | the same |
| `bstr_split_utf8` | loop | 2,585,165 | 182.7 | `sims_split.rs`, `Equiv/SimSplit.lean` |
| `mp_append_escaped_string` | loop | 5,622,046 | 428.8 | `sims_unescape.rs`, `Equiv/SimUnescape.lean` |
| `mp_match_lang` | loop | 2,071,391 | 230.0 | `sims_match.rs`, `Equiv/SimMatch.lean` |

Each template takes a function by how its arguments pass and by the
exact list of its C side's operations (`sims::ops`), but for the first,
which takes a class of functions: any that returns its one `struct bstr`
argument where a flag is set, and else what one callee returns for it,
whatever its other arguments are. It takes two functions, the two copies
of `mp_iconv_to_utf8`. **The other three take one function each**, and
the script of `mp_match_lang` names the port's loop functions, as its
lemmas are about them.

**`mp_iconv_to_utf8`: a callee's allocation handed on.** In a build
without iconv, which is this one, the C side returns its argument or
what `bstr_sanitize_utf8_latin1(NULL, buf)` returns. The callee's
theorem is the step. Two facts were missing. The callee asks that every
block's parent is a block (`ParentsIn`) of a memory in which the
caller's locals are already made: `Pristine` is the world of a function
that has called nothing yet, whose locals have no parent. And the result
must not lie in one of the caller's locals, which end before it is read:
the callee is stated again with where an allocated result lies
(`FreshBstr`, a block made after the call), which its own script proves.

**`bstr_split_utf8`: one store through the caller's pointer.** `Wrote`
(`Equiv/SimSplit.lean`) is the world after it: the caller's blocks are
those of a memory that is the one at the call but for the 16 bytes
written, and every rule for a view works on that memory.

**`mp_append_escaped_string`: the work is in a C function that has no
port.** `mp_append_escaped_string_noalloc` has the loop; the port writes
it inline and leaves out the copy the C caller makes. The generator
states the caller's own theorem about that function, with two facts more
(the `struct bstr` moved stays in its block; the buffer is no NULL where
the function returns true), proves it by `sim_unescape`, and takes it as
the step of the caller (`Sides::work`, `sim_unescaped`). The loop runs
in the world `Regrow` of the escape round, with `mp_parse_escape`'s
theorem as the step at a backslash.

**`mp_match_lang`: an array of the function's own, and a loop in a
loop.** The C side splits `lang` at `-` and appends each part, a `struct
bstr`, to a talloc array under a context it made; then it splits each
string of the list and compares part by part; then it frees the context.
The port keeps the parts as pairs of a start and a length.

* `Parts m n c q d` (`Equiv/SimParts.lean`) is the world: the caller's
  blocks as they were, and past the locals two live blocks, the context
  `c` and the array `q` under it, of the bytes `d`. There is one rule
  for each thing the C side does with them: make the context, move the
  array to a larger block, write and read an element, free both.
* `PartsAt m s l d` relates the array to the port's vector: the first
  elements of `d` are the views that the pairs `l` cut out of `s`.
* `Equiv/SplitPort.lean` and `Equiv/MatchPort.lean` say what the port's
  loops do in one pass, among them that each pair is a part of `s`.
* `canonicalize` may return a view of a static table, not of its
  argument, so the template takes a callee that reads the static objects
  as it is stated, without where its view lies (`parts::as_stated`).
  `ta_oom_p`, which has no port and no theorem, is unfolded
  (`Template.unfolded`).
* The theorem of `bstr_split` says for this caller which block both of
  its views lie in, and each is a view of a view. The leaf of
  `Equiv/LocalCStrView.lean` (the escape round's, for `bstrtoll`) now
  covers a function that also returns such a view: 288,877 heartbeats,
  where the older leaves ran past 3,000,000.

**The hypotheses that are new, and their checks.** In plain words:

| Theorem, hypothesis | In plain words | Checker, and its planted bug |
| --- | --- | --- |
| `mp_append_escaped_string`, `h_dst_held` (weaker than before) | the buffer of `dst` holds a talloc allocation already, or `src` has a backslash before its closing quote. It was the first half alone, which json's `read_str` does not meet | `docs/research/outs-check/held_check.py`, new: runs both callers mpv has, compiled as they are, on 200,000 random strings each. `read_str`: 75,736 calls, 0 outside. `expand_escaped_string` (`player/command.c`): 193,177 calls, 86,592 outside (below). Planted: `read_str` calls it for every string (`--plant held`), a third caller (`--plant caller`); each is caught |
| `mp_append_escaped_string`, `h_dst_ctx` | the buffer is not itself the talloc parent the call is given: a growth may free the buffer, and the next allocation would be made under it | the same program: 0 calls outside at either caller. Planted: the caller passes its buffer as the parent (`--plant parent`); it is caught |
| `mp_match_lang`, `h_lang_small` | `lang` is shorter than 1 MiB. It is a limit of the C model, not of mpv: the model refuses an allocation of 64 MiB or more, and the array takes 16 bytes for as little as two bytes of `lang` | `docs/research/match-check/match_check.c`, new: mpv's own `language.c` against the port's function on 200,060 cases, 75,655 with a match, tags of up to 4 MiB among them: 0 differ, so the bound hides no difference. Planted (`-DPLANT`, the function sees the first 2^20 - 1 bytes of a string): 26 of the 48 cases of 2^20 bytes or more differ, no shorter one does |

`mp_iconv_to_utf8` and `bstr_split_utf8` have the statements they had.
Without `h_lang_small` the open statement of `mp_match_lang` was false:
from about 2^21 parts on the model stops as `unsupported`, which agrees
with no result of the port. The rule that adds it is by shape
(`takes_apart` in `src/equiv/short.rs`: a C string that a function views
as a `struct bstr` and whose parts it appends to an array in a context
of its own), and adds nothing to any other statement.

**A bug in mpv that the first hypothesis leaves out.** Where `dst` holds
no allocation and `src` has no escape before its closing quote,
`mp_append_escaped_string` leaves `dst` a view into the bytes of `src`,
though its comment promises a copy. `expand_escaped_string` starts with
no buffer and appends to it next. On the text `a"b` that append asks
talloc for the size of memory talloc never made, and mpv stops at an
assertion in `ta/ta.c` (`h->canary == CANARY`);
`held_check.py --view` runs mpv's own code to that point. The port
returns a vector and has no such case. The theorem says nothing of that
call. mpv is not changed here.

**What is left open in `misc/`** (4 of the 114 generated theorems).
This round did not work on them, and no round has shown that one cannot
be proved. In this round's search each stops where it did before:

| Theorem | Where its try stops |
| --- | --- |
| `write_json_str` | allocation tier: the C side loops (two loops, one in the other, that append), and no loop template of the tier fits; `simp` made no progress after 1,549,179 heartbeats |
| `term_disp_width` | tier 2m, at a `storeBytes`: three loops of its own that read static tables, and a template takes one |
| `mp_guess_lang_from_filename` | tier 2m, at an `alloca`: its loops call `strncasecmp`, and the loop templates take no callee with a contract |
| `mp_rand_seed` | loop tier: out of 3,000,000 heartbeats in `whnf` ("Status after the nostate round" has the place in the proof) |

`mp_match_lang`'s script runs a loop inside a loop by the step logic, so
the first three are worth a try with a template of that kind; none was
made. The other 13 paired functions have no statement;
`equiv/summary.txt` gives the reason for each.

**Checks.** The full searches ran with one Lean process at a time.
`misc/`'s search of all 107 theorems before the merge of the tree3 round
took two hours. After the merge 101 of 114 came from the cache and the
other 13, `node.c`'s, were tried again and proved again (33 minutes).
`stream/`'s tried all 114 (115 minutes with the build of what the
theorems import), because this round changed `Equiv/FuelMono.lean`,
which every attempt file imports. The second run of `misc/` had nothing to try;
that of `stream/` tried again only `ring_copy` and
`stream_seek_unbuffered`, whose Lean processes the watchdog stops at
3 GB, as in earlier rounds. Neither changed a theorem.
`lake build` of both selections' libraries passes. It failed once after
the searches, on a lemma name that `SimCopy.lean` and `SplitPort.lean`
both had: no attempt file imports both, so no search can see that, and
only the build of the root does. The lemma was renamed and
`mp_match_lang` searched again; its figures are those of that search.
The two checkers of the table pass on the real code and catch each
planted bug.

## Status after the tree3 round: 106 of 114 proved in `misc/`, 75 of 114 in `stream/`

That round, tree3 (`equiv-tree3`, from the tree2 round, 5da1744, merged
with main at the escape round, fc25d66, and at the handles round,
7195e9d, before its full searches), worked on the seven functions of
`misc/node.c` that add to a node's map, and proves all seven:
`node_map_badd`, `node_map_add`, `node_map_add_int64`,
`node_map_add_double`, `node_map_add_flag`, `node_map_add_string` and
`node_map_add_bstr`. The theorem of `node_init` now says too that the
node it makes is owned, which the adders ask for and no theorem gave.
`misc/` is at 106 of 114 generated theorems (106 of the 127 functions
paired with a Rust function); `stream/` stays at 75 of 114 (75 of 147).
The writers and the reader of `misc/json.c` are open as before; they
were not this round's. The port is not changed (rmpv 6d234bf). No
theorem proved before is lost. One statement of a theorem proved before
changed, `node_init`'s, and it gives more under the same hypotheses. No
proof depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

| Selection | Handles round (main, 7195e9d) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 99 of 107 | 106 of 114 | 106 of 127 |
| `stream/` | 75 of 114 | 75 of 114 | 75 of 147 |

**What closed.** The figures are those of this round's full search of
`misc/` on the final code (`--prove`, `--jobs 1`), which the two-hour
limit of the session's tool stopped once and which went on from its
cache. The heartbeats are the sum over the theorem's file, which proves
the theorems of its callees first, each under a budget of 3,000,000, so
a sum can pass that figure:

| Theorem | Tier | Heartbeats, its file's sum | Seconds | Its callees' theorems in the file |
| --- | --- | ---: | ---: | --- |
| `node_map_badd` | loop | 2,708,804 | 222.8 | `node_init`, `bstrdup0` |
| `node_map_add` | loop | 2,718,820 | 214.9 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd` |
| `node_map_add_int64` | loop | 3,461,389 | 294.0 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd`, `node_map_add` |
| `node_map_add_double` | loop | 3,480,410 | 296.4 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd`, `node_map_add` |
| `node_map_add_flag` | loop | 3,456,655 | 262.1 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd`, `node_map_add` |
| `node_map_add_string` | loop | 3,639,677 | 280.5 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd`, `node_map_add` |
| `node_map_add_bstr` | loop | 3,628,021 | 257.1 | `bstr0`, `node_init`, `bstrdup0`, `node_map_badd`, `node_map_add`, `bstrto0` |
| `node_init` (stated again, with the ownership) | loop | 2,260,696 | 169.4 | none |
| `node_array_add` (proved again on that; its statement is as it was) | loop | 2,452,133 | 194.4 | `node_init` |

**The five templates.** Each takes a pair by its shape: the types of
both sides, the callees, and the lines of the port. None names a
function.

| Template | Takes | Generator | Library |
| --- | --- | --- | --- |
| A function that adds a key and an element to a node's map | `node_map_badd`: a C side `(Ptr, Agg, I32) → M Ptr` whose port takes the tree, the key's bytes and an `i32` and returns `(usize, tree)`; the callees are the maker of a node and the function that copies the key | `src/equiv/tree_map_add.rs`, `map_add_goal` (`src/equiv/sides/tree_adds/map.rs`) | `Equiv/TreeGrowAt.lean`, `Equiv/TreeMap.lean`, `Equiv/TreeKey.lean` |
| A function that makes a `struct bstr` of a C string key and calls such an adder | `node_map_add` | `src/equiv/tree_key_add.rs`, `key_add_goal` (`src/equiv/sides/tree_adds/keyed.rs`) | `Equiv/TreeCall.lean` |
| A function that has such an adder add an element and stores a scalar and its tag in it | `node_map_add_int64`, `node_map_add_double`, `node_map_add_flag` | `src/equiv/tree_set.rs`, `set_goal` (`src/equiv/sides/tree_adds/set.rs`) | `Equiv/TreeSet.lean` |
| A function that has such an adder add an element and makes it a copy of a C string | `node_map_add_string` | `src/equiv/tree_set_str.rs`, `set_str_goal` (`src/equiv/sides/tree_adds/set_str.rs`) | `Equiv/TreeSetStr.lean` |
| A function that has such an adder add an element and makes it a copy of a `struct bstr` it keeps in a local | `node_map_add_bstr` | `src/equiv/tree_set_bstr.rs`, `set_bstr_goal` (`src/equiv/sides/tree_adds/set_bstr.rs`) | `Equiv/TreeSetBstr.lean` |

**The adder's theorem** (`node_map_badd`; `node_map_add`'s is the same
with a C string for the key, `h_key : Equiv.IsCStr m key s_key`, and
`Equiv.Tree.MapOut` for `BstrOut`):

```lean
theorem node_map_badd (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (Z : Nat → Prop) (h_Z : ∀ b, Z b → b < m.blocks.size) (dst : Achates.Ptr)
    (v_dst : rmpv_misc.node.MpvNode) (h_dst : Equiv.Gen.Own_mpv_node m dst v_dst Z)
    (h_dst_keys : ∀ x, v_dst = .NodeMap x → x.keys.val.length = x.values.val.length)
    (h_dst_room : ∀ x, v_dst = .NodeMap x → x.values.val.length < Equiv.Tree.addBound)
    (key : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8))
    (h_key : Equiv.IsBstr m key s_key) (h_key_small : s_key.length < Equiv.allocBound)
    (h_key_out : ∀ x, v_dst = .NodeMap x → Equiv.Tree.BstrOut m dst key)
    (format : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Tree.MapGrown m m' dst ∧ Equiv.Gen.Own_mpv_node m' dst
      y.2 Z ∧ Equiv.Tree.ElemAt m' dst r y.1.val ∧ ∃ x0 x e, v_dst = .NodeMap x0 ∧ y.2 =
      .NodeMap x ∧ x.keys.val.length = x.values.val.length ∧ x.values.val[y.1.val]? = some e ∧
      (open rmpv_misc in node.node_init node.MpvNode.None (Equiv.i32 format) (some v_dst)) =
      .ok e)
      (fun fuel => Misc.Misc.Node_c.node_map_badd fuel dst key format) m
      (rmpv_misc.node.node_map_badd v_dst s_key (Equiv.i32 format))
```

In words: the node at `dst` is related to the port's tree and, if it is
a map, owns its list and its two arrays. Then the two sides fail
together (the C side at `mp_assert` where the node is no map, the port
at its assertion) or both return. (As in every theorem here, a run of
the C side that is undefined is outside the claim.) A key with no bytes
is outside the theorem: `h_key` says its start is not NULL. The C side
stops at an assertion there, and the port takes a slice, which always
has a start. After the call the node is related to the tree the port
returns and owns its arrays again (`Own_mpv_node`), the pointer the C
side returns is the address of the element at the index the port
returns (`ElemAt`), that index holds the node the port's `node_init`
makes for the tag (the last conjunct, which the setters read the tag
from), and the memory is the caller's but for the map's three blocks
(`MapGrown`: every block but the list's and its two arrays' is kept, an
allocation whose talloc parent was an array that moved follows it, each
live block the call made is a talloc allocation, and each array is
afterwards in the block it was in or in one the call made).

`Z` is any set of blocks the memory has that no element and no key of
the map depends on, and the theorem says that this is so after the call
as well. The empty set is always one, and gives the theorem without
`Z`. It is there for a caller that has a block of its own on the way:
`node_map_add_bstr` keeps its `struct bstr` in a local from before the
adder's call to its return. It takes the adder's theorem with that
local's block added to its own `Z`, and so knows, when the local ends,
that no element or key depended on it.

**The setters' theorem** (`node_map_add_double`; the other four differ
in the value's binders alone):

```lean
theorem node_map_add_double (m : Achates.Mem)
    (h_statics : Equiv.StaticsReady Misc.Statics.init m) (Z : Nat → Prop)
    (h_Z : ∀ b, Z b → b < m.blocks.size) (dst : Achates.Ptr) (v_dst : rmpv_misc.node.MpvNode)
    (h_dst : Equiv.Gen.Own_mpv_node m dst v_dst Z)
    (h_dst_keys : ∀ x, v_dst = .NodeMap x → x.keys.val.length = x.values.val.length)
    (h_dst_room : ∀ x, v_dst = .NodeMap x → x.values.val.length < Equiv.Tree.addBound)
    (key : Achates.Ptr) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8))
    (h_key : Equiv.IsCStr m key s_key) (h_key_small : s_key.length < Equiv.allocBound)
    (h_key_out : ∀ x, v_dst = .NodeMap x → Equiv.Tree.MapOut m dst key) (v : Achates.F64)
    (v_v : Aeneas.Std.U64) (h_v : Equiv.Tree.BitsOf v v_v) :
    Equiv.Equal (fun (_ : Unit) m' y => Equiv.Tree.MapGrown m m' dst ∧ Equiv.Gen.Own_mpv_node
      m' dst y Z)
      (fun fuel => Misc.Misc.Node_c.node_map_add_double fuel dst key v) m
      (rmpv_misc.node.node_map_add_double v_dst s_key v_v)
```

In words: under the adder's hypotheses the two sides fail together or
both return, and then the node at `dst` is related to the tree the
port returns and owns its arrays, and the memory is the caller's but
for the map's three blocks. The port's tree is the adder's with the
new element set to the value, so the theorem says that the C side's
element holds the value's tag and the value. A `double` is related by
its bits (`Equiv.Tree.BitsOf v v_v`: `v` is no NaN and its 64 bits are
the port's `u64`): the port's parameter is the bit pattern of the
`double`, and the generator states this for every scalar setter with
an `F64` parameter. `node_map_add_string` takes a C string
(`h_val : Equiv.IsCStr m val s_val`), and the port's element holds the
bytes before the first NUL. `node_map_add_bstr` takes a `struct bstr`
of live bytes (`h_val : Equiv.IsBstr m val s_val`), and the port's
element holds all of its bytes, a NUL among them or not, as the C
side's block does before the NUL it adds.

**The maker's theorem gives the node owned.** `node_init`'s theorem has
one conjunct more: `∀ Z, Equiv.Gen.Own_mpv_node m' dst y Z`. In words:
the node the call left at `dst` owns its list as the adders ask, and as
it has no element and no key, none depends on any block. It is the
hypothesis `h_dst` of every adder, which no theorem concluded before.
A caller that makes a map and then adds a key it had before the call
also needs that the new list is none of the blocks that were there
(`h_key_out`). That follows from the maker's theorem (`MadeAt`: the
node stays related whatever becomes of the old blocks, so none of them
is its list), which a proof outside the repository confirmed; no lemma
in the library says it yet. The proof reads
the new facts off the steps of the call (`Equiv/TreeMade.lean`): the
list is the talloc block the call pushed, in another block than the
node, and its three members are the zeros it was made with.

**How they are proved.**

* `Equiv/TreeGrowAt.lean`: `MP_TARRAY_GROW` on one member of a list,
  for any offset and element size (`growAtC`, `growAt_run`). The
  statement is about the memory alone (`KeptOut`, `Grew`): which blocks
  the growth keeps and where the array is afterwards. A map grows two
  arrays, the elements (16 bytes each, at byte 8 of the list) and the
  keys (a pointer each, at byte 16), and each growth is a frame for the
  other.
* `Equiv/TreeMap.lean`: `OwnMap Z R K tag m p xs ks`, a node whose list
  owns two arrays in two more blocks, where no element or key depends
  on one of the three blocks or on a block of `Z` (`Apart`). `mapAddC` is the C side with
  the maker of the node and the copier of the key left open; the
  emitted `node_map_badd` is `mapAddC` of `node_init` and `bstrdup0`
  by unfolding. `equal_mapAdd` proves it against any port result from
  the two callees' theorems. The key's local (16 bytes, ended at the
  return) is inside this proof, so ownership is rebuilt after the
  local ends from the hypotheses, which are stated before it began.
* `Equiv/TreeKey.lean`: `equiv_alloc_new` proves the copier's theorem
  with the block of the copy (`NewBlk`: one the call made). The
  allocation tier's own theorem gives `Grown` and `IsCStr`, which do
  not say where the copy lies, and a key is owned only in a block of
  its own.
* `Equiv/TreeCall.lean`: `keyAddC` and `equal_keyAdd`, the caller that
  makes a `struct bstr` of a C string (`bstr0`) and calls the adder.
  The adder's hypotheses and result move across the call that leaves
  the memory as it was (`bstrOut_view`, `mapGrown_unchanged`).
* `Equiv/TreeSet.lean`: `SetAt`, a memory that differs from another in
  the 16 bytes of one element and in blocks made since. The node owns
  its arrays with that element replaced (`ownMap_setAt`), because the
  other elements and the keys are `Apart` from the array's block.
  `setAtC` and `equal_setScalar` are the function that calls the adder
  and stores the tag and a scalar through the address.
* `Equiv/TreeSetStr.lean`: the steps after the adder with any copier
  that allocates under the list and returns a C string in a block of
  its own (`strTail`, `agree_strTail`), and `setStrC` and
  `equal_setStr`, the function with talloc's `ta_xstrdup`.
* `Equiv/TreeSetBstr.lean`: `setBstrC` and `equal_setBstr`, the
  function that keeps a `struct bstr` in a local, with any copier that
  allocates under the list and returns a C string in a block of its
  own. The local is no talloc allocation, so it is none of the map's
  three blocks (`OwnMap.taBlk`), and no element depends on it, so the
  node is owned after it ends (`ownMap_drop`) and the memory is the
  caller's but for the map's blocks (`mapGrown_drop`). The bytes of the
  `bstr` and the local itself are in blocks the adder keeps
  (`mapGrown_block`). The copier's theorem (`bstrto0`'s) is stated again
  with the block of the copy, as `bstrdup0`'s is for the adder.
* `Equiv/TreeMade.lean`: a talloc allocation through the steps of a call
  (`ta_made`), and `tree_made_own`, the ownership of the node a maker
  made.
* The generated `Equiv/Trees.lean`: `Own_mpv_node` has a last
  parameter `Z`, the empty set where it is left out, and
  `Own_mpv_node.kept` carries it to a memory that keeps every block.
  `Rel_mpv_node.tag_member` is new: the tag member of a related node
  holds its constructor's tag. The setters use it for the tag the
  adder's maker wrote.

**The hypotheses and their check.** In plain words:

| Hypothesis | In plain words | In the checker |
| --- | --- | --- |
| `h_statics` | the variables at file scope and the string literals are as the program's start left them (the C side's `assert`s read their messages) | none: it is about the memory given |
| `h_Z` | `Z` is a set of blocks the memory has at the call (it names no block made later) | H9, with the caller's local as `Z` |
| `h_dst : Own_mpv_node m dst v_dst Z` | the node is related to the port's tree; if it is a map, its union holds the start of a talloc allocation, the list, in another block than the node; the list's two arrays are each NULL with no element or the start of a talloc allocation of its own with room for the elements, apart from the node, the list and each other; nothing an element or a key points to, at any depth, lies in one of those three blocks or in a block of `Z`; if it is no list, the eight bytes of its union are written | H1, H4, H5, H9 |
| `h_dst_keys` | a map node has as many keys as elements in the port's tree | H2 |
| `h_dst_room` | a map node has fewer than 2^21 - 1 elements (when an array is full the C side asks talloc for twice the count and two more, and the C model refuses an allocation of 2^26 bytes) | H3 |
| `h_key`, `h_key_small`, `h_key_out` | the key is a `struct bstr` of live bytes, the port's slice, whose start is not NULL (for `node_map_add`: a pointer that is not NULL, to the bytes of the port's slice and then a NUL; where the slice holds a NUL itself both sides stop at the first); it is shorter than 2^20 (the C model's bound for one copy); its bytes lie in none of the map's three blocks, since the growth may free two of them before the key is copied | H6 |
| `h_v : Equiv.Tree.BitsOf v v_v` (`node_map_add_double`) | the `double` is no NaN and its 64 bits are the port's argument. The NaN is left out because the C model does not store one (it does not keep a NaN's sign and payload); it is a limit of the model, not of the C or the port | C10, which also stores a NaN and reads its 64 bits back |
| `h_val`, `h_val_small`, `h_val_out` (`node_map_add_string`) | the value is a pointer that is not NULL, to the bytes of the port's slice and then a NUL (both sides stop at the first NUL); it is shorter than 2^20; its bytes and its NUL lie in none of the map's three blocks (the adder runs before the copy and may free two of them) | H7 |
| `h_val`, `h_val_small`, `h_val_out` (`node_map_add_bstr`) | the value is a `struct bstr` of live bytes, the port's slice, whose start is not NULL (the C side asserts it); it is shorter than 2^20; its bytes lie in none of the map's three blocks | H8 |

`docs/research/tree-check/node_map_check.c` checks them, and the
theorems' claims, against mpv's `misc/node.c` and `ta/ta.c`, compiled
as they are (`docs/research/tree-check/node_lib.c` includes
`misc/node.c`). It builds maps with mpv's own makers, maps in maps
included, and before each of 356 calls it tests H1 to H9 on the real
memory (it tracks `malloc` to know where each talloc allocation starts
and ends). After each call it tests the claims C1 to C13 of its header:
the result is the element at the old count; the old elements and keys
hold the bytes they held; the new key is a C string of the key's bytes
in an allocation the call made, under the list; nothing is freed; each
array is where it was or grown to twice the count and two more; the
node is owned again; after a typed add the new element holds the tag
and the value (for a string, a copy in an allocation of its own under
the list), and nothing an element or a key points to lies in the
caller's local that held the bytes of the key and of the value (C13,
the claim about `Z`). Before the first add it checks the maker's claim,
that a map node and an array node `node_init` made, with no parent and
under a map, own their list (C14). It then checks that a node of each
other tag, a map with a NULL list, a key with no bytes, a NULL C string
key, a NULL string value and a value with no bytes each stop at an
assertion. It prints two lines of "yes" and exits 0. Twelve planted
bugs each make it exit 1:

| Planted bug | What it does | What fails |
| --- | --- | --- |
| `-DPLANT_GROW` | mpv's adders do not grow the arrays | the adds crash |
| `-DPLANT_KEYS` | the list loses its array of keys before the adds | H2 |
| `-DPLANT_INSIDE` | an element is given a string that lies in the array of keys | H5 |
| `-DPLANT_KEY_INSIDE` | a call is given a key whose bytes lie in the array of elements | H6 |
| `-DPLANT_LONG` | a call is given a key of 2^20 bytes | H6 |
| `-DPLANT_VAL_INSIDE` | `node_map_add_string` is given a string that lies in the array of elements | H7 |
| `-DPLANT_NOCOPY` | `node_map_add_string` stores the string it is given, not a copy | C11 |
| `-DPLANT_SET` | the value read back after a typed add is compared with another | C10 |
| `-DPLANT_BSTR_INSIDE` | `node_map_add_bstr` is given bytes that lie in the array of keys | H8 |
| `-DPLANT_NOCOPY_BSTR` | `node_map_add_bstr` stores the start of the `struct bstr`, not a copy | C13 |
| `-DPLANT_LOCAL` | an element is given a string that lies in the caller's local | H9 |
| `-DPLANT_ONELIST` | `node_init` gives every node the list it made first | C14 |

**What is open, and where each stops.** This round found no
fact about the C or the port that makes one of these theorems false.

| Function | Where it stops, and what it needs |
| --- | --- |
| `read_id`, `read_str`, `read_sub`, `json_parse` | As after the tree round: not this round's |
| `write_json_str`, `json_append`, `json_append_str`, `json_write`, `json_write_pretty` | As after the tree round: not this round's |

**Checks.**

* The full search of `misc/` (`--prove`, `--jobs 1`, under the 3 GB
  watchdog) tried all 114 theorems: 106 proved, 8 open, and all 99
  that were proved on main are among the 106. The two-hour limit of
  the session's tool stopped it once, after 48 theorems; started again,
  it took those from its cache and tried the other 66. The full search
  of `stream/` took 112 of 114 theorems from the cache of the handles
  round (nothing they depend on changed) and tried the 2 no cache
  keeps, `ring_copy` and `stream_seek_unbuffered`, which the watchdog
  stops, as on main: 75 proved, the same as on main.
* The statement of each theorem proved on main was compared with the
  one proved now, by their text: 98 of `misc/`'s 99 and all 75 of
  `stream/`'s are the same, and `node_init`'s has its new conjunct.
* `lake build Equiv StreamEquiv` under the watchdog builds the modules
  that changed, each proof with its check of the axioms (`#guard_msgs`
  over `#print axioms`), and exits 0; then `lake build --no-build Equiv
  StreamEquiv` says "All targets up-to-date (4481 jobs)".
* `docs/research/tree-check/node_map_check.c`, built and run as its
  header says: two lines of "yes", 356 calls, exit 0; with each of the
  twelve planted bugs, exit 1 at the place the table gives.
  `node_init_check.c` ("61 cases, 0 differ", exit 0; exit 1 with each
  of its two plants) and `node_add_check.c` (exit 0; exit 1 with each
  of its three plants) ran again, because they share `node_lib.c`.
* The generator's tests of the new parts: the C side with a `bstr` in a
  local is taken, and not one that copies something else than what it
  keeps, that passes another key, that takes a pointer or that returns
  a value; the port is taken, and not one that copies the key; the
  statement carries `Z` and the script adds the local's block to it;
  the copier's theorem is stated again with the block of the copy with
  and without the static objects among its hypotheses; the maker's
  statement has the ownership only for a tree whose nodes own their
  lists.
* `./gates code`: "all gates pass" (format, lint, doc, tests, coverage,
  cognitive, file-length), with the test that the committed proofs are
  what the generator writes. `./gates hygiene`: everything passes but
  the link check, which is refused by github.com (403) in this session
  for links that were there before.

**Not verified.** The checker runs mpv's C, not the port: that the
port does the same is the theorems' part. Its 356 calls are of maps it
built; it does not read mpv's callers of the adders, so nothing checks
that every caller in mpv meets H5 to H8 (a key or a value that lies
inside the map it is added to). `h_statics` has no checker, as
before. `BitsOf` leaves the NaN out of `node_map_add_double`'s
theorem: the checker shows the C side stores a NaN's bits, and no
theorem says the port does the same for one.

**Found on the way.** A reported heartbeat count is the sum over a
theorem's file: the setters' files prove `node_init`, `bstrdup0`,
`node_map_badd` and `node_map_add` first, and their sum is past
3,000,000 while each proof is under its own budget. An
`.ilean` file is one line of megabytes: do not search build
directories with a tool that prints the line. `MpvNodeList` is an
inductive type with one constructor (see "Status after the tree2
round"), so the setters' scripts let the port's own evaluation give
the result. A continuation passed to `ev_bind_mono` must be a closed
term or an earlier `have`: a `?_` filled later leaves "No goals" at
its bullet. A value that a later goal finds by unification has to be a
named goal (`refine f (bl := ?bl) ..` and `rotate_left`): with `_` the
step fails, and `first` then reports the error of its last alternative.
The spell check reads the short names of hypotheses in Lean files too,
and rejects some of them.

## Status after the handles round: 99 of 107 proved in `misc/`, 75 of 114 in `stream/`

This round, handles (`equiv-handles`, from 2cb0c90, with main at the
escape round, fc25d66, merged before its last search), worked on
what a theorem may say of the memory after a call that frees a stream or
opens one: the destructors under a stream, the functions that close a
stream that wraps others, and `free_stream`. It makes the emitted C run
a talloc destructor (`src/emit/destructors.rs`,
`lean/Achates/Destructor.lean`), gives the calls that free streams a
frame in which blocks die (`equiv/Equiv/Freed.lean`), and proves
`free_stream` and the `s_close` of `stream_slice.c`, `stream_aes_ctr.c`
and `stream_concat.c`, so `stream/` is at 75 of 114 theorems (of 147
paired functions), and `misc/` stays at 99 of 107 (of 127 paired). The
port is unchanged. One contract and two hypotheses are new, each with a
checker (below). No theorem proved before is lost, and no proof depends
on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
The work on the dispatchers (`stream_create` and its callers) and on
callee theorems as steps is not done; where each target stops is below.

| Selection | Lists2 round (2cb0c90) | Escape round (main, fc25d66) | Now |
| --- | ---: | ---: | ---: |
| `misc/` | 83 of 92 | 99 of 107 | 99 of 107 |
| `stream/` | 69 of 111 | 71 of 113 | 75 of 114 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`):

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `free_stream` | chain | 60,146 | 7.1 |
| `stream_slice.c`'s `s_close` | chain | 61,903 | 7.1 |
| `stream_aes_ctr.c`'s `s_close` | chain | 61,900 | 7.1 |
| `stream_concat.c`'s `s_close` | chain | 62,279 | 7.4 |

`free_stream` had no statement before ("argument `ptr<struct stream>` ↔
`Option stream_h.Stream`"); the three closing functions had one with the
frame `UnchangedIn`, which is false of them (below), and no proof.

**The emitted C runs a destructor** (`src/emit/destructors.rs`,
`lean/Achates/Destructor.lean`). The model's `ta_free` stops as
`unsupported` on a tree in which a block has a destructor, because the
Lean runtime cannot call back into emitted code. `stream_aes_ctr.c`'s
`open2` sets one (`priv_destructor`, on the record it allocates under
the stream), and `stream_create_instance` frees the stream when `open2`
fails, so every theorem about a function that can free an `aes-ctr`
stream was a claim about a run that stops, which no theorem allows. Now
an emitted function that frees a pointer whose C type says that its
tree may hold a destructor (the struct at its root has, somewhere in the
selection, an allocation under it that gets one) calls `ta_free_run`
and passes it the emitted functions the destructor may be.
`ta_free_run` runs the one destructor of the tree, clears it, and frees
the tree. Two things differ from C, and the assumption
`talloc-destructor` on each such definition says so: the destructor
runs while the whole tree is live, where C first frees the siblings
allocated after the destructor's block; and a tree with two
destructors, or one that is not known at the call, still stops as
`unsupported`. 19 definitions carry it (`mp_thread_pool_create` in
`misc/`, 18 in `stream/`). Both pilots are emitted again, and every
proof was run again against them: none broke. `achates check` ran
again on the functions whose emitted code changed and on the Makefile's
fast list, against mpv's compiled C (48 functions of `stream/`, 2000
inputs each: 58,300 compared, 0 disagreements, and each function's
counts as in the committed `pilot/stream/check.json`;
`mp_thread_pool_create`: 0 disagreements). `pilot/*/check.json` are
not written again. `pilot/stream-checks`, the scenario on a live
`struct stream`, did not build on main: since the classes of calls
through a pointer that names no function of the selection were added
(the indirect round), `StreamChecks.lean` had no instance of the three
its calls reach, and no gate builds it. It has them now, and
`make pilot-build` passes.

**The frame of a call that may open another stream**
(`equiv/Equiv/Dtor.lean`). `Opened` and `Rebuffered` say that every
block a call made and kept is a talloc block without a destructor (or
the world's, `WorldBlock`). That is true of a call that opens no other
stream, and false of `stream_slice.c`'s `open2`, whose inner stream may
be an `aes-ctr` one. The lost round changed both frames. This round
keeps them where they are true, and gives only a function that may open
another stream the weaker `OpenedInner`: a new block may have the one
destructor (`NewDtor`: `priv_destructor`, with NULL or FFmpeg's AES
state in the record's `aes`), and may have no parent (the root of
another stream's tree). Today only `stream_slice_open2` is stated with
it. Both frames also say now that the call stored no pointer to an old
block other than static memory in an old block (`NoNewAlias`,
`equiv/Equiv/Alias.lean`), which a caller that ends a local after the
call needs; `stream_bstr_open2` is proved again with it (struct tier,
1,275,132 heartbeats, 84.3 s).
`docs/research/destructor-check/destructor_check.py --model` checks
`Dtor.lean`'s claims against the emitted C: one destructor is set, on a
block the same function has just made with `talloc_zero`, large enough
that its byte 8 holds a whole pointer; byte 8 of that record is written
only with what `av_aes_alloc` returned; the destructor reads that
pointer, hands it to `av_free` and does nothing else; and no other
function of its file calls `av_free`. It passes on the emitted C and
fails on each of six planted changes. Its first mode, on mpv's sources,
still finds exactly the destructors named below, and catches its two
plants.

**Freeing a stream and the streams it wraps** (`src/equiv/closing.rs`,
`closing_proof.rs`, `sides/closings.rs`; `equiv/Equiv/Freed.lean`,
`Wraps.lean`, `Keeps.lean`, `Closing.lean`; the generated
`StreamEquiv/Closings.lean`). `free_stream` calls the function in the
stream's `close` and frees the stream. The `s_close` of
`stream_slice.c` and `stream_aes_ctr.c` call `free_stream` on their
inner stream, and `stream_concat.c`'s on each stream of its list. So one
call frees a tree of streams, and the four functions call each other.

* The frame is `Freed m m' rs`: the blocks of the talloc trees whose
  roots are `rs` are dead, every block made since is dead, and every
  other block of `m` is as it was. `free_stream`'s theorem concludes it
  for the stream and all it wraps; a closing function's concludes it
  for the wrapped streams (`rs.tail`), with the stream's own relation
  kept for what the port returns.
* The hypothesis is `Chain_free_stream names cbs m s v_s rs`. In plain
  words: `s` is NULL and the port's value is `none`, or `s` points to a
  stream that the relation relates to the port's, and so does each
  stream its backend keeps (the `inner` of a slice or `aes-ctr` stream,
  the list of a concatenation), and those they keep. Each is the start
  of a talloc block with a tree that `talloc_free` can free
  (`Equiv.TaTree`: at most one block of the tree has a destructor,
  which is `priv_destructor` on a block other than the root, with NULL
  or FFmpeg's AES state in its `aes`). The record `priv` points to is
  in the stream's own tree. A stream reads no block of the trees of the
  streams it keeps, and two streams kept side by side read none of each
  other's. Where `close` is the function of a backend that keeps no
  stream (`stream_cb.c`, `stream_file.c`, `stream_lavf.c`), the
  backend's own state holds, as that function's theorem takes it.
  `docs/research/struct-check/close_tree_check.c` checks the structure
  on mpv's compiled C with mpv's own talloc: it opens 7 streams that
  keep 10 others (slices of slices, `aes-ctr`, a concatenation), reads
  talloc's headers, and finds each stream a root of its own tree, no
  shared block, no pointer from a tree into a kept stream's tree but
  the record's, `priv`, `url`, `path` and `buffer` in the stream's own
  tree, and at most one destructor of the stream code's own, on the
  record. Then it frees each and sees the kept streams freed and no
  other. It fails on each of three planted changes (a kept stream under
  its keeper's record, a pointer to a kept stream's `url` in the outer
  stream, a destructor on the outer stream's `url`).
* The destructors that the check leaves out are those of the blocks
  `mp_log_new`, `mp_get_config_group` and `mp_cancel_new` make under a
  stream. They are the outside world's: the contracts of the first two
  (`Host.logNew`: the memory is unchanged; `Host.NewCopy`: the copy has
  no destructor and nothing live under it) keep them out of the model's
  memory, and `mp_cancel_new` has no contract yet (`open_cb` and
  `open_f` call it, and neither has a theorem). A contract for it must
  say the same, or `TaTree` is false of a stream with a cancel handle.
* The contract of `av_free` (`Equiv.Host.avFree`, `src/equiv/calleefn.rs`)
  is of a new kind, a C callee that no call of the port stands for: the
  port keeps its AES state in the stream and drops it with the stream.
  In plain words: given NULL or a pointer to no block of the model's
  memory, `av_free` returns and writes no byte of the model's memory, or
  the C is undefined (a pointer FFmpeg did not allocate).
  `docs/research/contract-check/av_free_check.c` runs the libavutil the
  build links: 2000 calls, 667 of them on NULL, with canaries around
  and beside each allocation, 0 stray writes and 0 other blocks freed;
  it fails on each of two planted bugs (1333 stray writes; 2000 other
  frees).
* The hypothesis `h_free` of `free_stream` and of the three closing
  functions that call it back: no call of the world's `talloc_free` fails
  in the port's run (the run is the same in `Equiv.frees inst`, a world
  whose `talloc_free` always returns, `Equiv/Frees.lean`). The real one
  (rmpv's `Table::remove`) drops the entries of its tables that the
  stream's handles name, and panics on a handle with no entry.
  `docs/research/contract-check/stream_free_check.rs` opens and frees 112
  streams of 14 kinds on the real world: 0 calls fail; with a planted
  double release, 80 fail.
* The proof is generated: one step for each function `close` may hold
  (from that function's theorem, or for the three that call back, the
  induction hypothesis), the loop of `stream_concat.c`'s `s_close` over
  its list (`Equiv.EachLoop`), and the induction over `Equiv.Wraps`
  (`Equiv.wraps_agree`), at a fuel above the number of streams.

**A finding in the port, not changed in this round** (the opens round
changed it, "Status after the second opens round"). rmpv's `s_close` of
`stream_slice.rs`, `stream_aes_ctr.rs` and `stream_concat.rs` closes
each wrapped stream and drops it (`p.inner = None`, `p.streams =
Vec::new()`), so the world's `talloc_free` never sees it. What the
wrapped stream's record names in the world (a client's registration
with its closures, an `mp_cancel` child) stays for the life of the
process. A scratch program confirmed it: after `free_stream` of
`slice://1-9@mine://x` the client's registration is still held; after
`mine://x` alone it is not. The C frees it. The theorems do not see
this, because they compare the results and the model's memory, not the
world's tables.

**A generator bug of this round, found when its output was compiled.**
`stream_slice_open2`'s contract of `open_cb` claimed
`Backend_stream_cb m' stream ..` on success, but that predicate takes
the registrations' callbacks first and the statement of an open binds
none, so the module did not elaborate. An open on a backend whose
predicate takes a value of the outside world now claims only its frame
(`src/equiv/opened.rs`, with a test).

**Four more, found by the checks before the search.** The generator
wrote the closing definitions to `<library>/Closing.lean`. For
`stream/` that is `StreamEquiv/Closing.lean`; for `misc/` it is
`Equiv/Closing.lean`, the hand-written module of the steps, and a
search of `misc/`, which has no closing function, removed it. The
generated module is now `<library>/Closings.lean`
(`src/equiv/project.rs`). The new `Equiv/Keeps.lean` declared two names
that `Equiv/TaLoop.lean` declares (`Equiv.Keeps`, `Equiv.fieldIs_same`),
so no file could import both; they are now `KeepsIn` and
`fieldIs_of_block`. After the merge of the strings round,
`Equiv/Dtor.lean`'s `Quiet` met `Equiv/SimFrame.lean`'s; this round's is
now `QuietRun`. A file that imports every module of the library
and every stated contract elaborates. And `src/equiv/links.rs` was past
the limit of 1000 counted lines, with two functions past the limit of
complexity, which the gates report; what a theorem assumes of a callee
left a variable is now in `src/equiv/links_assume.rs`.

**Where each target stops.** A "cannot" would be a fact about C or the
port; none of these is one. Each is what Achates needs and does not
have.

| Target | Where it stops |
| --- | --- |
| Callee theorems as steps: `stream_memory.c`'s and `stream_env.c`'s `open2`, `parse_slice_range` | Not built. Stated as before; the struct tier stops as before (`stream_memory.c`'s `open2` at 998,531 heartbeats, `stream_env.c`'s at 482,997, `parse_slice_range` at 294,291). With each callee's theorem given by hand as a step, the first two stop at their first call, `bstr0(stream->url)`, inside the block of the local `data`: the tier writes the memory as one explicit term and carries a fact only across `Unchanged`, and `local_assoc` brings only a call of the world out of a local's block. A tool for straight-line functions with locals and calls is designed, not written (`docs/equiv-handoff.md`, "Open"). It needs five library changes first: `Grown` and `GrownIn` must say that a new block has no destructor (`Opened` needs it of what `bstrdup` makes); a `ParentsIn` for live blocks only; the results of `bstrdup`, `bstrdup0`, `bstrto0` and `bstr_decode_hex` stated as new blocks; `bstr0` stated with the block of its view and `bstr_eatstart0` with where its view lies; and `special_arg`'s `Bstr` case with a view that is not NULL. The statements are also false as they stand on a URL, a `special_arg` or an environment string of 2^26 bytes or more, which the model refuses as `unsupported`: each needs a bound as a checked hypothesis, and the stream as a talloc parent. |
| The lost round's 7 statements (`stream_create`, `open_output_stream`, `stream_concat_open`, `stream_memory_open`, `stream_read_file`, `stream_read_file2`, `stream_print_proto_list`) | Not rebuilt: "argument `ptr<struct mpv_global>` ↔ `global.MpvGlobal`" and the others, as in the table of `equiv/stream/summary.txt`. They need the relations of that round again (a pointer or NULL against an `Option`, an array and its count against a `Vec`, a `struct stream **` output, a stream made under no parent, and the global and `mp_cancel` as named handles). With them, that round found the struct tier's first `simp` past its cap of steps on the first three and tier 1's on `stream_memory_open`, and the statements of the two `stream_read_file` past 3 GB. |
| `stream_slice.c`'s `open2` | Stated, with `OpenedInner`; its contracts elaborate again. The struct tier's first `simp` passes its cap of steps (61,770 heartbeats). Past it: `parse_slice_range`, the dispatcher `stream_create_with_args`, and `free_stream`, which it calls on the inner stream. A caller of `free_stream` holds the three closing functions as contracts, so it needs `free_stream`'s theorem with those three left as hypotheses; that form is not generated. |
| `stream_create_instance`, `stream_create_with_args` | No statement. `sinfo` against the port's `StreamInfoRef` (15 variants, each a C static object; `Concat` is not in `stream_list`). `stream_create_instance` also calls `stream_resize_buffer`, which is open (out of heartbeats at its top tier), frees the log `mp_log_new` made (its contract must then say the result is a new block the model frees, with the destructor `destroy_log` left to the world), and with `STREAM_SILENT` loads `mp_null_log`, an extern object whose bytes the model leaves opaque. |
| `stream_print_proto_list` | No statement (the global's logger). Its callee `stream_get_proto_list` is open (three nested loops through `get_safe_protocols`), and the loop templates take no callee with a contract. |
| `open_cb` | "callees with neither a definition nor a contract (`mp_cancel_new`)". C makes three calls (`mp_cancel_new`, `mp_cancel_set_parent`, `mp_cancel_set_cb`) where the port makes one, `mp_cancel_new_child`, whose real implementation (rmpv's `real/cancel.rs`) is those three in a row. So this is not a difference of behaviour: it needs a contract that relates a run of three C calls to one call of the world, a kind the linker does not have. `mp_streamcb_lookup` and the client's `open_fn` need contracts too. |
| `load_cookies_from` | "parameter lists differ: C has 4, Rust has 3": C takes a talloc parent the port has no use for. Then C's linked list against the port's `Vec`. |
| `stream_aes_ctr.c`'s `open2`, `parse_url`, `apply_keystream`, `fill_buffer` | As before: the contracts of `av_aes_alloc`, `av_aes_init` and `av_aes_crypt` are checked and not taken. `av_aes_alloc` can now have a contract of the new kind (`src/equiv/calleefn.rs`); it is not written. |

**Costs.** Every key of the cache changed, because the runtime gained
`Destructor.lean`, so every theorem was tried again (`--jobs 1`, one
Lean process at a time under a 3 GB limit, beside other rounds' Lean on
4 cores). Main moved five times while this round ended (the nostate,
tree, strings, tree2 and escape rounds); after each merge the search
went on from the cache. For `misc/`, the search after the first merge
tried all 104 theorems in 130 minutes, the one after the strings round
17 in 37 minutes, the one after the tree2 round 6 in 9 minutes, the one
after the escape round 9 in 32 minutes. For `stream/`, one run tried
107 of the 114 theorems in 70 minutes (62 of tries); a run that the
third merge stopped had tried the other 7, and the run after the escape
round tried 5 in 13 minutes. On the final tree each search ran twice:
the second run of `misc/` took 20 seconds (nothing to try), that of
`stream/` 9 minutes, of which 8 are the two tries the watchdog stops
(`ring_copy`, `stream_seek_unbuffered`), which no cache keeps, as on
main. The two summaries of each differ only in which outcomes come
from the cache and in the numbers of those two tries. Before the
merges, a search of `misc/` on this round's own base proved the same 83
of 92 as before it (87 minutes); every module of both selections'
proofs was also built again against the emitted C with the destructors'
run (175 modules, one at a time, 2 h 42 min), and none failed. The
heaviest modules are as before (`stream_rebase_position` 2.89 GB,
`stream_drop_buffers` 2.80 GB).

## Status after the escape round: 99 of 107 proved

That round, escape (`equiv-escape`, from the strings round, 1cd9e05,
merged with main at the tree2 round, 5da1744, before its full searches),
had five targets, in this order: `mp_parse_escape`, `bstr_split_utf8`,
`mp_append_escaped_string`, `mp_iconv_to_utf8` (both selections) and
`mp_match_lang`. It proves the first. `misc/` is at 99 of 107 generated
theorems (99 of the 127 functions paired with a Rust function);
`stream/` is as it was, 71 of 113 (71 of 147). The other four targets
are open, each at the place the table below says; the round wrote no
code for them. The port is not changed (rmpv 6d234bf). No theorem
proved before is lost, and no statement of a proved theorem changed. No
proof depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

| Selection | Tree2 round (5da1744) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 98 of 107 | 99 of 107 | 99 of 127 |
| `stream/` | 71 of 113 | 71 of 113 | 71 of 147 |

**What closed.** The figures are those of this round's first full
search of `misc/` (`--prove`, `--jobs 1`). The heartbeats are the sum
over the theorem's file, which proves the theorems of six callees
first, each under a budget of 3,000,000:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `mp_parse_escape` | loop | 3,410,009, its file's sum (3M each) | 248.9 | 1.35 GB |

With its callees' theorems given, the script of `mp_parse_escape`
itself takes about 42,000 heartbeats. The rest of the sum is the
callees: `bstr_xappend` (1.9M), `bstr_cut`, `bstr_splice`,
`bstr_lstrip`, `bstrtoll` and `mp_append_utf8_bstr`.

**The theorem**, with the two contracts shortened:

```lean
theorem mp_parse_escape (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (talloc_ctx : Achates.Ptr) (h_talloc_ctx : Equiv.TallocParent m talloc_ctx)
    (dst : Achates.Ptr) (q_dst : Achates.Ptr) (v_dst : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (h_dst : Equiv.TaBstr m dst q_dst v_dst.val)
    (code : Achates.Ptr) (s_code : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_code : Equiv.BstrIn m code s_code)
    (h_dst_code : Equiv.TaApartRef m dst q_dst code)
    (h_dst_fits : Equiv.TaFits m q_dst v_dst.val.length) (h_dst_short : Equiv.TaRoom v_dst.val)
    (h_dst_room : ∃ y, (rmpv_misc.common.mp_parse_escape v_dst s_code) = .ok y ∧
      Equiv.TaRoom y.2.val)
    (h_dst_heap : Equiv.NotStatic Misc.Statics.init dst)
    (h_code_heap : Equiv.NotStatic Misc.Statics.init code)
    [Misc.Ext.av_log2] (contract_av_log2 : ..) [Misc.Ext.strtoll] (contract_strtoll : ..) :
    Equiv.Equal (fun r m' y => Equiv.TaGrownIn m m' dst q_dst [(code, 16)] ∧ y.1.1 = r ∧
        Equiv.BstrIn m' code y.1.2 ∧
        ∃ q', Equiv.TaBstr m' dst q' y.2.val ∧ Equiv.TaFits m' q' y.2.val.length ∧
          Equiv.TaFresh m q_dst q')
      (fun fuel => Misc.Common.Common_c.mp_parse_escape fuel talloc_ctx dst code) m
      (rmpv_misc.common.mp_parse_escape v_dst s_code)
```

In words: `dst` points to a `struct bstr` whose talloc buffer holds the
bytes of `v_dst`, and `code` to a `struct bstr` that views the bytes of
`s_code`. Then the C side returns where the port does, with the port's
truth value. After the call `code` views the slice the port gives back,
and `dst` holds the vector the port gives back, in the buffer it had or
in a block the call made. Nothing else changed but the buffer, the 16
bytes at `dst` and at `code`, and new talloc blocks. This is the
statement of the outputs round ("Status after the outputs round",
below) with one more
hypothesis, `h_code_heap`.

**The hypotheses and their check.** In plain words:

| Hypothesis | In plain words | Checker, and its planted bug |
| --- | --- | --- |
| `h_statics` | the variables at file scope and the string literals are as the program's start left them (the C side's `assert`s read their messages) | none: it is about the memory given |
| `h_talloc_ctx` | `talloc_ctx` is NULL or a live talloc allocation | `docs/research/tabuf-check/xappend_check.c`, whose cases take both; planted: 7 of its 11 cases differ |
| `h_dst`, `h_code` | `dst` holds a talloc buffer with the vector's bytes; `code` holds a view of the slice's bytes | `docs/research/outs-check/outs_check.c`: 10 cases of `mp_parse_escape` against the port's results; planted (`-DPLANT`): `code` kept wherever the C side returns false, the surrogate case differs |
| `h_dst_code` | the 16 bytes at `code`, and the bytes it views, are apart from the 16 bytes at `dst` and from its buffer (Rust's `&mut Vec<u8>` and `&[u8]`) | the same cases, each built so |
| `h_dst_fits`, `h_dst_short`, `h_dst_room` | the buffer holds at most max(1 MiB, twice the bytes plus 1); the vector is shorter than 2 MiB; the port returns, and its vector is shorter than 2 MiB | `docs/research/tabuf-check/bound_check.c` and `room_check.c`; planted (`-DPLANT=1`, `=2`): 382 and 6030 cases differ |
| `h_dst_heap` | `dst` points to a local or an allocation, not to a variable at file scope or a string literal | none ("Status after the appends round": it is about the argument) |
| `h_code_heap`, new | the same of `code` | `docs/research/outs-check/code_local_check.py`, new: every call of `mp_parse_escape` in mpv's C files passes the address of a local `bstr` as `code` (there is one call, `mp_append_escaped_string_noalloc`'s, with its local `t`); planted: that local made `static` (`--plant static`), and a second caller that passes a variable at file scope (`--plant global`); each is caught |
| `contract_av_log2`, `contract_strtoll` | as for `mp_append_utf8_bstr` and `bstrtoll`, which the function calls | `docs/research/contract-check/av_log2_check.c` and `strtoll_check.c`, each with its planted bug |

**Why `h_code_heap`.** On the path of a UTF-16 surrogate pair the C
side moves `*code` past the first `\uNNNN` (`*code = bstr_cut(*code,
6)`), reads the second one, and then calls `mp_append_utf8_bstr`. That
callee's theorem assumes the static objects as the initialiser left
them (`StaticsReady`), which says that every static block is unchanged.
After the store to `*code` this holds only where `code` is no static
object. The rule is the generator's, by shape (`heaps` in
`src/equiv/shape.rs`): where the C side reads static objects, a
`struct bstr` it writes through a pointer beside a talloc buffer gets
the hypothesis the buffer's `struct bstr` has. It adds `h_src_heap` to
the open statement of `mp_append_escaped_string` too, and changes no
other statement. Like `h_dst_heap` it is a fact about the argument. For
`mp_parse_escape` mpv has one caller, and the checker reads it.

**How it is proved** (`src/equiv/sides/sims_escape.rs`,
`Equiv/SimRegrow.lean`, `Equiv/SimEscape.lean`). The function was open
since the misc2 round: out of heartbeats at the top tier, with its
seven locals, five callees and about 160 operations. It is now a
template of the step logic of the strings round (`Equiv/Sim.lean`),
with three things that logic did not have:

* **A world in which the caller's memory changes** (`Regrow`,
  `Equiv/SimRegrow.lean`). `Still` and `Filling` keep the caller's
  blocks as they were, and the steps that read a view need that
  (`Quiet`). `Regrow m n p q rb ro mb q' v s` names a memory `mb`, the
  caller's blocks as they are now: `TaGrownIn` from the start, with the
  buffer at `q'` holding `v` and the 16 bytes at `(rb, ro)` holding a
  view of `s`. The world is `Quiet` at `mb`, so every view step works
  on it. Two rules move `mb`: a callee that grows the buffer
  (`St.regrow_grow`), and a store of a `struct bstr` to `*code`
  (`St.regrow_store`, which also gives `TallocParent` and, for a `code`
  that is no static object, `StaticsReady` in the new memory). The
  leaf (`St.left_regrow`) gives the theorem's relation from the world.
* **The port's equation in place of the port's term.** The room
  hypothesis says that the port returns: `port = .ok y0`. The script
  rewrites the goal's port side to `.ok y0` and then follows that
  equation beside the C side: it opens the port's function in the
  equation, takes each `bind` apart (`r_bind_ok`), and at each test
  rewrites the equation with the branch the C side took
  (`sim_escape_if`). So each callee is a step of the C side alone whose
  port result is already known (`Sim.call_ok`), and the room each
  growing callee needs is the hypothesis itself. At the end the
  equation says what `y0` is.
* **A `switch` that sets a local** (`Sim.cut_char`): the C side's ten
  cases set `replace`; the port calls `simple_escape`. The script
  proves the `switch` once, as "the local holds what the port's
  function returns", and goes on from there (`Sim.cut`).

The template takes a function by how its arguments pass (a talloc
parent, a talloc buffer, a `struct bstr` through a pointer) and by the
exact list of its C side's operations, as the other eight do
(`sims::ops`). Its tactic `sim_escape` is given the statement's
hypotheses and the five callees' theorems by name; the port's four
helper functions are opened by the head of the equation
(`sim_port_open`), not by name. It takes one function.

**Three things in the library and the generator that stopped the
function before the script ran.** Each is fixed by a rule, and each
would have stopped any other caller of the same callees:

* `Equiv/SlotLoop.lean` held both the facts of a `bstr` moved through
  a pointer and the steps that extend the loop tier's tactics
  (`pass_leaf`, `inv_close`, `inv_fact`, `sym_step_loop`). The step
  logic builds on the facts (`Equiv/SimOut.lean`), so every theorem a
  template proves had the steps too, and beside them the loop of a
  callee of another shape runs out of its budget: `bstr_lstrip`,
  358,231 heartbeats without them, over 3,000,000 with them. The facts
  are now in `Equiv/SlotFacts.lean`, which `SimOut` imports; the steps
  stay in `SlotLoop`, for the theorems of that shape. The six proved
  theorems that reach either module were searched again and are proved
  as before (`bstr_decode_partial_utf8`, `bstr_decode_utf8`,
  `bstr_validate_utf8`, `bstr_sanitize_utf8_latin1`, `lang_compare`,
  `canonicalize`).
* `bstrtoll` had not been a callee of a theorem that says where its
  views lie. For a caller that pops its locals its theorem also says
  `SlotView m' rest [str]`: the rest lies in the block of `bstrtoll`'s
  own argument. That takes two callees' facts (`bstr_cut`'s view of
  `bstr_lstrip`'s view), where the leaf of `Equiv/SlotView.lean` looks
  for one; and on the way there that leaf calls `slot_bstr`, whose
  alternative in `Equiv/Views.lean` (a length stored alone) unifies
  without `with_reducible` and uses the whole budget on this memory
  before it fails. `Equiv/LocalCStrView.lean` has the leaf
  (`cstr_view_leaf`): 256,479 heartbeats. It is imported by
  `Equiv/SimEscape.lean` alone. `Views.lean` is not changed: every
  theorem with a view imports it.
* A template's callees were all stated with where in its argument the
  view starts (`TailAt`, `cstr_views::tail_in_have`). `bstr_cut` takes
  a position from the end for a negative `n`, and has no such theorem
  (`grind` fails on it). `Template.tails` says whether the script needs
  it; this template does not.

**Where the other four targets stop.** None is a "cannot": each names
what is not built. The round did not work on them beyond the search.

| Function | Its try in this round's search | What it needs |
| --- | --- | --- |
| `bstr_split_utf8` | loop tier: "`simp` made no progress" (199.2 s, 2,669,283 of 3M, 0.91 GB), after the call of `bstr_decode_utf8`, as before | A template of the step logic. The steps exist: the callee that leaves a view in a local (`St.call_out`), and the branch on the sign of its result (`sim_validate`). What is missing is a world for its one store through `out_next`, a block of the caller: `Regrow` without the buffer, with `St.regrow_store`'s proof as the model, and a leaf for `SplitOrNull` |
| `mp_append_escaped_string` | allocation tier: "`simp` made no progress" (152.0 s, 3,975,348 of 4M), as before | Its loop is in `mp_append_escaped_string_noalloc`, which the port writes inline, so the template must open that callee. Each pass appends (`bstr_xappend`) and at a backslash calls `mp_parse_escape`, whose theorem is now there to take as the step, in the world `Regrow`, whose rules are the ones a pass needs. Then the "guarantee copy" under `Adjacency`. `h_dst_held` stays: where `dst` holds no allocation and `src` has no escape, mpv leaves `dst` a view into `src` (`outs_check.c`, the 3 "view" cases), so the theorem cannot cover that case as the C is. json's `read_str` calls it with `unescaped = {0}`, but only for a string with an escape, where C allocates at the first append; a statement for that path would assume "no allocation, and an escape before the end or the first quote", and needs the loop's proof first |
| `mp_iconv_to_utf8` (`misc/` and `stream/`) | allocation tier: stops at the C side's first `Achates.Mem.zero` (17.0 s, 227,077 heartbeats), as before | A rule for `Mem.zero` of a local at that tier, or a template of the step logic, then the sanitizer's theorem as the step of its one working path |
| `mp_match_lang` | tier 2m: stops at the first `@forIn` (18.0 s, 214,216 heartbeats), as before | The three items of "Lists of C strings" ("Status after the lists2 round"): it has three loops of its own |

**Templates that take one function.** `sim_escape` takes
`mp_parse_escape` alone. The eight of the strings round are as they
were: each takes one function, and the sanitizer's also takes
`stream/`'s copy. `mp_append_escaped_string` would be the second user
of `Regrow` and of the port's equation, not of `sim_escape`.

**Checks.**

* The search of each selection, twice, on the merged tree (`--prove`,
  `--jobs 1`, one Lean process under a 3 GB watchdog). `misc/`: 107
  theorems; the first run took 98 from the cache and searched 9 (the
  six that reach `SlotLoop` or `SimOut`, all proved as before;
  `mp_parse_escape`, proved; `bstr_split_utf8` and
  `mp_append_escaped_string`, open as before); the second took all 107
  from the cache. `stream/`: 113 theorems; the first run took 108 from
  the cache and searched 5 (its copies of `bstr_sanitize_utf8_latin1`,
  `bstr_decode_utf8` and `bstr_decode_partial_utf8`, proved as before,
  and the two the watchdog stops, `ring_copy` and
  `stream_seek_unbuffered`); the second tried those two again, and the
  two `tiers.json` differ in those two theorems' seconds and kill
  lines alone.
* With its callees' theorems given, `sim_escape` on the generated
  statement: 42,373 heartbeats.
* `docs/research/outs-check/code_local_check.py` on rmpv's
  `formal/.mpv`: "1 calls, 0 not of a local, as expected", exit 0; with
  `--plant static` and `--plant global` the check fails and the program
  says the planted bug is caught.
* `docs/research/outs-check/outs_check.c`, built and run again as its
  header says: "27 cases, 3 outside the hypothesis, 0 differ", exit 0;
  with `-DPLANT`, "8 differ", exit 1.
* The generator's tests of the new parts (`cargo test`): the template
  takes `mp_parse_escape` from the committed `pilot/misc` and writes
  the tactic call; it takes no C side with a `case` less, with `*code`
  not stored after the append, or with the surrogates joined another
  way, nor other arguments or fewer callees
  (`src/equiv/sides/sims_escape_tests.rs`); the statement has
  `h_other_heap` beside `h_dst_heap` where the C side reads static
  objects, and not otherwise (`src/equiv/truthout_tests.rs`).
* `lake build Equiv StreamEquiv` under the watchdog builds the six
  proof modules that changed and `mp_parse_escape`'s, each with its
  check of the proof's axioms (`#guard_msgs` over `#print axioms`), and
  then `lake build --no-build Equiv StreamEquiv` says "All targets
  up-to-date (4433 jobs)".
* `./gates code`: "all gates pass" (format, lint, doc, tests, coverage,
  cognitive, file-length), with the test that the committed proofs are
  what the generator writes. `./gates hygiene`: everything passes but
  the link check, which fails on `github.com`'s answer 403 to eight
  links of other documents.

**Not verified.** Nothing ran the proved theorem against compiled C
beyond `outs_check.c`'s 10 cases of `mp_parse_escape`, which were
written for the statement of the outputs round. `h_dst_heap` has no
checker, as before. The checker of
`h_code_heap` reads mpv's sources by pattern (a call's third argument
and a declaration in the same function body); it does not compile
them. The four open targets were searched and not worked on.

## Status after the tree2 round: 98 of 107 proved

The tree2 round (`equiv-tree2`, from 755c772, merged with main at the
strings round, 1cd9e05, before its last search), worked on the
functions that add to a tagged tree: the adders of `misc/node.c`, then
the writers and the reader of `misc/json.c`, 17 paired functions with
no proof, in that order. It states and proves the first,
`node_array_add`, with a template for a function that adds an element
to the list of a tree's node, and a library theorem for the whole of
such a function. `misc/` is at 98 of 107 generated theorems (98 of the
127 functions paired with a Rust function); `stream/` is as it was, 71
of 113 (71 of 147). The other 16 are open, each at the place the table
below says. The port is not changed (rmpv 6d234bf). No theorem proved
before is lost. One statement changed: `node_init` now gives more (the
node it makes is related wherever its bytes are), and is proved again.
No proof depends on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`.

| Selection | Strings round (1cd9e05) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 97 of 106 | 98 of 107 | 98 of 127 |
| `stream/` | 71 of 113 | 71 of 113 | 71 of 147 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`); the heartbeats are the sum over the
theorem's file, which proves the theorem of `node_init` again as it
states it, each under a budget of 3,000,000. The peak memory is that of
the try:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `node_array_add` | loop | 1,973,599 | 197.5 | 1.39 GB |
| `node_init` (stated again) | loop | 1,788,175 of 3M | 168.3 | 1.39 GB |

`node_init`'s figures are those of this round's first full search; the
last one, after a hypothesis was renamed in `Equiv/TreeGrow.lean`, took
it from the cache and searched `node_array_add` alone.

**A function that adds an element to a node's list**
(`node_array_add`; `src/equiv/tree_add.rs`, `add_goal` in
`src/equiv/sides/tree_adds.rs`, `src/equiv/tree_own.rs`,
`Equiv/TreeGrow.lean`, `Equiv/TreeApart.lean`). The C side loads the
node's list, stops at `mp_assert` unless the tag is
`MPV_FORMAT_NODE_ARRAY` and the list is not NULL, grows the array of
elements when it is full (`MP_TARRAY_GROW`: `ta_get_size`, then
`ta_xrealloc_size` to twice the count and two more), has `node_init`
write the next element under the node, counts it and returns its
address. The port asserts the tag, has its `node_init` make the node,
pushes it and returns its index and the tree. The generator takes a
pair for this template by its types: a C side `(Ptr, I32) → M Ptr`
whose port takes the tree and an `i32` and returns `(usize, tree)`;
the list it adds to is the one whose tag the port's assertion names,
and the maker is the C callee whose theorem gives `MadeAt`. The
theorem:

```lean
theorem node_array_add (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (dst : Achates.Ptr) (v_dst : rmpv_misc.node.MpvNode)
    (h_dst : Equiv.Gen.Own_mpv_node m dst v_dst)
    (h_dst_keys : ∀ x, v_dst = .NodeArray x → x.keys.val = [])
    (h_dst_room : ∀ x, v_dst = .NodeArray x → x.values.val.length < Equiv.Tree.addBound)
    (format : Achates.I32) :
    Equiv.Equal (fun r m' y => Equiv.Tree.ListGrown m m' dst ∧
        Equiv.Gen.Own_mpv_node m' dst y.2 ∧ Equiv.Tree.ElemAt m' dst r y.1.val)
      (fun fuel => Misc.Misc.Node_c.node_array_add fuel dst format) m
      (rmpv_misc.node.node_array_add v_dst (Equiv.i32 format))
```

In words: for every node and every tag, the two sides fail together
(the C side at `mp_assert`, its own or `node_init`'s; the port at its
assertions) or both return. Then the node at `dst` is related to the
tree the port returns and owns its list again (`Own_mpv_node`), the
pointer the C side returns is the address of the element at the index
the port returns (`ElemAt`: the list's `values` plus 16 times the
index), and the memory is the caller's but for the list's block and
the block of its array (`ListGrown`: every other block is kept, an
allocation whose talloc parent was the array that moved follows it,
and each block the call made that is live is a talloc allocation).

**Where a tree lies.** The relation of trees (`Rel_mpv_node`) says what
each node reads as, not where it lies, and a call that moves the array
needs the second. Two definitions say it:

* `Apart R n al X m p v` (`Equiv/TreeApart.lean`): `v` is related at
  `p`, and at any `p'` in any memory `m'` that keeps every block
  outside `X` and has at `p'` the `n` bytes `m` has at `p`. It says
  that the node depends on its own bytes and on blocks outside `X`.
  `MadeAt R n al m m' p v` is `R m' p v` with `Apart` for `X` the
  blocks `m` had: what a maker gives, since everything the new node
  points to is in blocks the call made.
* `OwnArr R tag m p xs` (`Equiv/TreeGrow.lean`): the node at `p` has
  the tag `tag`; its union holds the start of a live talloc allocation
  that may be written, the list, in another block than the node; the
  list holds the count of `xs`, no keys (NULL), and for its elements
  NULL with none, or the start of a live talloc allocation of its own
  with room for them, where each element is `Apart` from the list's
  block and the array's.

`Own_mpv_node` is generated beside `Rel_mpv_node` (`Equiv/Trees.lean`):
the relation, and `OwnArr` for a list with no keys, and for a node with
no list that its union reads as a pointer. `Rel_mpv_node.of_own_NodeArray`
gives the relation back from `OwnArr`, which is how the adder hands
`node_init` its parent.

**The library theorem.** `Equiv.Tree.addC` is the C side of such a
function with the maker left open; the emitted `node_array_add` is
`addC` of `node_init`, the tag 7, the three strings and the line of the
assertion and the place talloc records, by unfolding (Lean finds the
parameters by unification). `equal_arrayAdd` proves `addC` against any
port result, from the maker's theorem at the memory after the growth
(`hinit`) and from what the port does with the maker's node (`hok`,
`hfail`). Its proof follows the C side: the growth either keeps the
array (`ta_get_size` says there is room) or moves it to a new block
(`regrown`), and in both cases every element is still related, by
`Apart`; the maker writes the next 16 bytes, which `MadeUnder` frames
and `MadeAt` moves to the array's block; the count is stored. The
count is under `addBound` (2^21 - 1), so the size the C side asks for
is under the 2^26 bytes at which the C model refuses an allocation.
`equal_addReject` is the other case: the tag is another one, the three
strings of `__assert_fail` are read, and the C side stops where the
port's assertion fails.

`node_init`'s template now gives `MadeAt` in place of the relation
alone (`tree_made_at`, `Equiv/TreeApart.lean`): the script is the
same 28 cases, and each member is closed either through the copy to
`dst` (the bytes are the same at `p'`) or in a block the call made (it
is kept).

**The hypotheses and their check.** In plain words:

1. `h_dst : Own_mpv_node m dst v_dst`. The node is related to the
   port's tree. If it is a list with no keys, the node's union points
   to the start of a talloc allocation (the list) that does not hold
   the node; the list's `keys` is NULL; its `values` is NULL with no
   element, or the start of a talloc allocation of its own with room
   for the elements; and nothing an element points to, at any depth,
   lies in the list's allocation or in the array's. If it is no list,
   the eight bytes of its union are written (the C side loads
   `dst->u.list` before it tests the tag).
2. `h_dst_keys`: an array node has no keys in the port's tree. The C
   side adds an element and no key, and the port keeps the keys it had.
3. `h_dst_room`: an array node has fewer than 2^21 - 1 elements. When
   the array is full the C side asks talloc for twice the count and two
   more elements of 16 bytes, and the C model refuses an allocation of
   2^26 bytes or more.

`docs/research/tree-check/node_add_check.c` checks them, and the
theorem's claims, against mpv's `misc/node.c` and `ta/ta.c`, compiled
as they are. It builds arrays with mpv's own makers (`node_init`,
`node_array_add`, and a string set the way `node_map_add_string` sets
one), with arrays in arrays, and before each of 464 calls of
`node_array_add` it tests the hypotheses on the real memory (it tracks
`malloc` to know where each talloc allocation starts and ends). After
each call it tests the claims: the result is the element at the old
count, the count is one more, the old elements hold the same bytes,
the new element is what `node_init` makes, the node and the keys are
as they were, nothing is freed, the array is grown to exactly twice
the count and two more when it was full and is in place otherwise, the
node is owned again, and each allocation an element held keeps its
talloc parent. It then checks that a node of each other tag, and an
array node with a NULL list, stops at `mp_assert`. It prints two lines
of "yes" and exits 0. Three planted bugs each make it exit 1:
`-DPLANT_GROW` (mpv's adders do not grow the array: the adds crash),
`-DPLANT_KEYS` (the list is given an array of keys: hypothesis 2
fails) and `-DPLANT_INSIDE` (an element is given a string that lies in
the array of elements: the last part of hypothesis 1 fails).

**What is open, and where each stops.** None of these has a proof.
None is blocked by a fact about the C or the port that makes its
theorem false.

| Function | Where it stops, and what it needs |
| --- | --- |
| `node_map_badd` | (Proved in the tree3 round, "Status after the tree3 round".) "no template yet: a tagged tree argument". The C side is `node_array_add`'s with three things more: the key, a `struct bstr` by value, is kept in a local (16 bytes, ended at the return) and `mp_assert(key.start)` reads it; the array of keys is grown the same way (8 bytes an element, at byte 16 of the list); and `bstrdup0` copies the key under the list and the copy is stored in `keys[num]`. Its tail is `Equiv.Tree.tailC`, and its first growth `Equiv.Tree.growC`, as they are. It needs: `OwnArr` with the keys (a second owned array whose elements are C strings, each element of either array `Apart` from three blocks, not two); `grow_run` over the element size and the member's offset (16 and 8 are written into it now); the frame of one array over the growth of the other; `bstrdup0`'s theorem as a second open callee, with more than it gives now: it gives `Grown` and `IsCStr` of the result, which do not say that the copy lies in a block the call made, and the keys' array is owned only if each key lies outside the list's blocks (it also needs the key shorter than `allocBound`, and the key's own bytes outside the list's blocks, since the growth may free them); and `equal_arrayAdd`'s proof again over those steps |
| `node_map_add` | (Proved in the tree3 round, "Status after the tree3 round".) `mp_assert(key)`, `bstr0(key)`, then `node_map_badd`: a caller of that theorem, which does not exist. The tiers that take callers do not take a tree argument, so it needs a small template of its own |
| `node_map_add_string`, `node_map_add_bstr`, `node_map_add_int64`, `node_map_add_double`, `node_map_add_flag` | (Proved in the tree3 round, "Status after the tree3 round".) Each calls `node_map_add` and writes through the pointer it returns; the port calls `node_set` with the index. `ElemAt` and `Own_mpv_node` of the adder's result are what they need from it: the store changes the 16 bytes of one element, which is `Apart`, so the node is owned again with that element replaced. For a `double` the relation compares the bits (`Payload::Bits`), so the argument is related by its bits. They wait for `node_map_add` |
| `read_id`, `read_str`, `read_sub`, `json_parse` | As after the tree round. `read_str` also needs `mp_append_escaped_string`, which the escape round works on |
| `write_json_str`, `json_append`, `json_append_str`, `json_write`, `json_write_pretty` | As after the tree round: not started this round |

**Not there yet: the maker's node, owned.** (Done in the tree3 round,
"Status after the tree3 round".) `node_init`'s theorem
says what the node it makes reads as, and that it depends on blocks
the call made. It does not say that the list of a node it makes is one
of those blocks, so `Own_mpv_node` of that node does not follow from
it, and a caller that makes an array and then adds to it (`read_sub`)
cannot yet chain the two theorems. `node_array_add`'s own result is
owned, so a chain of adds composes. The facts are at hand where
`tree_made_at` closes the node (the list is the block `talloc_zero`
pushed).

**Next.** `node_map_badd`, by the route its row gives. In order: (1)
split `grow_run` into a statement about the memory alone (the member at
an offset holds an array of elements of a size; after the growth the
list's block differs in that member only, the array is the same block
or a new one with the same first bytes, every other block is kept but
for the parent of the old array's children) and the step that moves the
elements by `Apart`; (2) let `OwnArr` take the set of blocks its
elements are apart from, and the keys' pointer, so that a map is two
owned arrays over the same three blocks; (3) give the allocation tier's
theorem of a function that copies a string the block of its result; (4)
the theorem of the map's adder over those, with the key's local. The
rest of the adders follow from it with two small templates (a caller of
an adder; an adder and a store through its result).

**Found on the way.** `achates equiv` without `--prove` rewrites
`equiv/results.json` and `equiv/open/Open.lean` as if nothing were
proved; restore them (`git checkout`) or run with `--prove`. Aeneas
writes a Rust struct as an inductive type with one constructor, so
Lean's `{ x with f := v }` does not take it ("is not a structure"):
the adder's script lets the port's own evaluation give the result
(`refine ⟨_, by add_rust [..], ..⟩`). `ta_get_parent` answers only for
the child made last (ta keeps the parent in the first of the list of
children); the check walks to that child. A proof step that must see
through the end of a local needs `accessOk_kill_ne`: `slot_ok` does not
look under `kill`. `decide` refuses a goal that mentions a variable of
the case (`Tag_mpv_node (.String x)`): unfold the tag first.

## Status after the strings round: 97 of 106 proved

The strings round (`equiv-strings`, from 2cb0c90, merged with main at
the tree round, 755c772, before its last search), worked on the last
open string functions of `misc/`: `mp_dirname`, `bstr_validate_utf8`,
`canonicalize` with `lang_compare`, `mp_mkdirp`,
`bstr_sanitize_utf8_latin1` (and its copy in `stream/`),
`mp_parse_escape`, `mp_append_escaped_string` and `mp_match_lang`. It
proves the first six, and `stream/`'s copy of the sanitizer; the last
three are open, and where each stops, and what it needs, is below. The
port is unchanged. `lang_compare` has a theorem for the first time, so
`misc/` has 106 theorems. Of the 127 C functions of `misc/` that are
paired with a Rust function, 97 are proved; of `stream/`'s 147,
71. No theorem proved before is lost, and no proof depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

| Selection | Tree round (755c772) | Now | Now, of the paired functions |
| --- | ---: | ---: | ---: |
| `misc/` | 91 of 105 | 97 of 106 | 97 of 127 |
| `stream/` | 70 of 113 | 71 of 113 | 71 of 147 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`); the heartbeats are the sum over the
theorem's file, which proves the theorems of its callees again as it
states them, each under a budget of 3,000,000. The peak memory is that
of the build of the theorem's module, alone, after the search:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `mp_dirname` | loop | 624,753 | 73.0 | 0.63 GB |
| `bstr_validate_utf8` | loop | 2,314,816 | 240.6 | 0.70 GB |
| `lang_compare` | loop | 618,436 | 55.5 | 0.64 GB |
| `canonicalize` | loop | 684,097 | 56.8 | 0.64 GB |
| `mp_mkdirp` | loop | 52,433 | 9.7 | 0.20 GB |
| `bstr_sanitize_utf8_latin1` | loop | 4,376,737 | 394.8 | 1.49 GB |
| `stream/` `bstr_sanitize_utf8_latin1` | loop | 2,156,534 | 163.2 | 1.10 GB |

The sanitizer's file proves five callees' theorems before its own
(`bstr_parse_utf8_code_length`, `bstr_decode_partial_utf8`,
`bstr_decode_utf8`, `bstr_xappend`, `mp_append_utf8_bstr`); with them
assumed, its own proof takes 91,345 heartbeats. `stream/`'s copy is
proved at the same tier, by the same template ("`stream/`'s copy",
below).

Seven theorems proved before were searched again, as a module they
import changed, and are proved as before: `bstr_decode_partial_utf8`
(2,122,077 heartbeats, 192.7 s), `bstr_decode_utf8` (2,207,314, 200.1
s), `split_ext` (1,322,372, 182.3 s), `mp_get_ext` (1,088,130, 149.3 s),
`mp_strip_ext` (1,423,720, 214.4 s), `mp_basename` (578,463, 56.9 s) and
`mp_basename_bstr` (570,537, 55.1 s). The statements of the last two are
stronger (below). `#print axioms` of each proof gives `propext`,
`Classical.choice` and `Quot.sound`.

**One step of both sides at a time** (`equiv/Equiv/Sim.lean` and the
modules beside it). The tiers before this round run the C side: they
turn the C function into the outcome of each step, and the simplifier
goes over what is left of the function after every one. That is too
much work for a function of a hundred steps whose callees loop, which
is where these targets stopped (out of heartbeats, or a `simp` that
made no progress). `Sim P c m r` keeps both programs as they are: `c` is
what is left of the C function, `m` its memory, `r` what is left of the
port, `P` what is asked at the end. A rule takes the first step off `c`,
off `r` or off both, and leaves the rest as one term it does not look
into, so a proof costs one small `refine` for each step:
`mp_mkdirp`'s whole proof takes 52,433 heartbeats. The memory is a
variable after each step, and `St W k fr M` says what holds of it: the
function's locals are the blocks from `k` on, each with a slot that says
what a read of it gives (`aggS`, `bstrS`, `valS`, `rawS`, `strS`), and
the world `W` holds of the rest (`Still`: the caller's memory is as it
was; `Filling`: besides, one talloc buffer of the function's own, below).
The step tactic (`sim_step`, `Equiv/SimTactic.lean`) looks at the name
of the operation the C side does next and applies the one rule for it.
It never tries alternatives: an operation with no rule is an error that
names it. A callee is one step, by its theorem (`sim_call`), where more
fuel does not change the callee's run (`FuelMono`).

**The templates** (`src/equiv/sides/sims.rs`). A template is a tactic of
one of the modules below with a step for each operation of the C side,
in order. It takes a function whose arguments pass as it says and whose
C side does exactly that list of operations; the names of the locals,
the constants and the functions called may be any. So each template is
narrow: of the functions in the two selections, each takes one (the
sanitizer's also takes `stream/`'s copy of the same function). There are
eight:

| Template (module) | Takes | Proves |
| --- | --- | --- |
| `sim_after_last` (`SimCStr`) | a `bstr` function that finds the last of a byte with one callee and returns what is after it with another | `mp_basename_bstr` |
| `sim_start_of` (`SimCStr`) | a function that makes a `bstr` of its C string argument, hands it to such a function, and returns the start of what it gets | `mp_basename` |
| `sim_measured` (`SimCStr`) | a function that measures such a pointer from the start of the string and returns the bytes before it, or a literal | `mp_dirname` |
| `sim_validate` (`SimUtf8`) | a loop over a callee that moves a view, with a second loop on the way out that the port has as a function | `bstr_validate_utf8` |
| `sim_row_compare` (`SimRows`) | the function `bsearch` calls: a key against one record of a static table | `lang_compare` |
| `sim_find_row` (`SimRows`), with `sim_bsearch` | a lookup in a static table with glibc's `bsearch` | `canonicalize` |
| `sim_mkdirs` (`SimCopy`) | a copy of a C string that the function cuts in place, hands to the outside world, and frees | `mp_mkdirp` |
| `sim_fill` (`SimFill`) | a copy that the function builds in a `struct bstr` of its own with two callees that grow it, and returns | `bstr_sanitize_utf8_latin1` |

**`mp_dirname`, and where `mp_basename`'s pointer lies.** `mp_dirname`
measures the pointer `mp_basename` returns: `ret.len = mp_basename
(path) - path`. For the difference to be the port's length, the pointer
must lie inside the string or at its end, which the relation of
`mp_basename` did not say: `CTail` gave `r = p + k` and the port's
result as the content without its first `k` bytes, which is true of
every `k` past the end where the result is empty. `CTail` now adds `k ≤`
the content's length, and `mp_basename_bstr`'s theorem, as
`mp_basename` takes it, says the same of a view of a `bstr`
(`Equiv.TailIn`, `equiv/Equiv/CStrViews.lean`). Both are stronger
conclusions under the same hypotheses, proved again. The bound is in
these two relations and not in `Tail` or `TailFrom`, which
`bstr_splice`, `bstr_cut` and their callers state: `bstr_splice` does
not clamp a start past the end of its argument, so `Tail` holds there
with `k` past the end, and the theorems that keep `Tail` (`split_ext`,
`mp_get_ext`, `mp_strip_ext`, `bstr_decode_hex`) need no more.
`mp_dirname`'s statement is as it was (`h_path_short`, the string is
shorter than 2^31 bytes, and `memrchr`'s contract). The port takes
`bstr0 (path)` first, a call the C side does not make, which the script
steps on the port's side alone.

**`bstr_validate_utf8`.** The outer loop decodes one character after
another with `bstr_decode_utf8 (s, &s)`. At the first that is not valid
a second loop looks at the bytes there once more, to tell a sequence cut
off by the end of the string from a wrong one, and returns from inside
it; the port has that loop as a function of its own (`validate_cutoff`).
The script takes the outer loop with a rule for a loop of both sides
whose rounds go on or leave the function (`Sim.loop_same`), the rest
getting shorter (`decode_utf8_lt`), and the second with a rule for a C
loop against a port function (`Sim.loop_both`). The decoder leaves the
rest of the string in the caller's local, so its theorem, as this caller
states it, also says that the view it leaves points into the block of
the `bstr` it was given (`SlotView`): the view is then one of the
caller's memory at its own call, like every other view it holds. The
leaf of the decoder's proof that copies its local back proved only the
`bstr`; what it proves of the copy is now a rule that other modules
extend (`copy_back_fact`, `equiv/Equiv/SlotLoop.lean`). The statement
has no hypothesis but `IsBstr` of the argument.

**`lang_compare` and `canonicalize`: a search in a static table.**
`canonicalize (lang)` looks its argument up in `langmap`, a static array
of 206 `struct lang`, with glibc's `bsearch`, which is C code of the
selection too (the inline one of `bits/stdlib-bsearch.h`) and calls
`lang_compare` through a pointer. The port has the same loop written out
over an array of records.

* The table is related to the port's array by its entries
  (`Equiv.IsRows`, `src/equiv/entry.rs`, `equiv/Equiv/SimRows.lean`): the
  206 records of 8 bytes at the table's address are the port's records,
  each laid out as the C struct. It is a theorem and no hypothesis:
  `static_rows` follows the initialiser's writes to the table's block
  and the kernel goes over the list once (43,235 heartbeats).
* `lang_compare` has a theorem to state. Its parameters are `const void
  *`: what one points to is what the function casts it to, where every
  use of the parameter is that one cast (`structs::read_as`,
  `src/equiv/structs.rs`). The
  first is a `struct bstr` behind a pointer (`BstrIn`). The second is new,
  `Equiv.Entry langmap 8 206 lang i`: in plain words, `lang` points to
  the start of record `i` of the table's 206 records of 8 bytes, where
  the port's function takes the index `i`. The function is static, and
  only `bsearch` calls it.
* `bsearch` gets a theorem as its caller calls it, with `lang_compare`'s
  theorem as the step of its loop (`sim_bsearch`): it gives null where
  the port's loop finds nothing, and else a pointer to the record the
  port's loop ends at. `canonicalize`'s script (`sim_find_row`) takes it
  as one step and returns the record's `canonical` string as a view of
  the static table, or its argument.

`canonicalize`'s statement is the one that was open; `lang_compare`'s is
new. Both assume `strncasecmp`'s contract, as `bstrcasecmp` does.
`docs/research/entry-check` checks, on mpv's own `language.c` and glibc's
`bsearch`: that the 206 entries are laid out as the port's; that each of
the 12,329 calls `bsearch` makes of `lang_compare` on 1,656 keys is
inside the hypotheses (the first argument a `struct bstr` whose bytes are
outside it, the second the start of an entry); and that `canonicalize`
returns the port's bytes for every key. With a planted pointer one byte
into an entry, all 1,656 first calls are outside the hypotheses; two
more planted bugs, in the search's middle and in the record's layout,
make 1,620 and 584 keys differ.

**`mp_mkdirp`: a copy cut in place.** C copies the path
(`talloc_strdup`); at each `/` it writes a NUL over the byte, calls
`mkdir` on the copy, which now ends there, and writes the `/` back; at
the end it frees the copy. The port copies nothing: it calls `mkdir` on
the bytes before the `/`. The copy is a block of the function's own, so
the proof keeps it as it keeps a local: a slot (`strS`) that holds a list
of bytes. A store sets one byte of the list, `ta_free` ends the block as
the end of a frame ends a local, and the caller's memory is as it was
(`Unchanged`). The statement had `ParentsIn m` (the function frees an
allocation) and the contracts of the world's `mkdir` and `stat`. One
hypothesis is new:

* `h_dir_small : s_dir.length < Equiv.allocBound`: in plain words, the
  path is shorter than 2^20 bytes (1 MiB). It is the bound every theorem
  of a function that allocates takes ("Allocation under a talloc
  parent"), a limit of the C model and not of mpv: the model's allocator
  refuses 64 MiB or more, a result that agrees with nothing, and the
  port copies nothing. `docs/research/mkdirp-check` compiles mpv's
  `path_utils.c` with `mkdir` and `stat` recorded and compares the calls
  with the port's on 8,021 paths, up to 64 MiB and beyond: no call
  differs (23,290 compared), so the bound hides no difference. With a
  copy cut at 1 MiB, planted, the 18 longer cases differ.

On the empty path C reads the byte after the copy's NUL (`cdir = path +
1`), which is undefined, so the theorem asks nothing of the port there,
and the checker leaves that path out.

**`bstr_sanitize_utf8_latin1`: a copy built in a `struct bstr` of the
function's own.** It goes through its argument one character at a time
with `bstr_decode_utf8`. At a byte that is no UTF-8 it appends the bytes
before it to a local `struct bstr` (`bstr_xappend`), then the byte as a
character of Latin-1 (`mp_append_utf8_bstr`), and goes on after it. It
returns the local where it replaced a byte, and its argument where it
did not; the port returns `Option<Vec<u8>>`. The statement is the one
that was open (`TallocParent`, the argument shorter than `allocBound`,
`av_log2`'s contract, for every `Adjacency`; the result `Grown m m'
talloc_ctx` and `OrNull (· = s) IsBstr`: the argument itself for `None`,
else the vector's bytes), with one more hypothesis, below. What the
proof needed:

* *The world of a function that fills a buffer* (`Filling par m n q v`,
  `equiv/Equiv/SimGrow.lean`): the caller's blocks are as they were, each
  live block past the `n` locals is a talloc allocation under `par`, and
  `q` is the buffer, of the bytes `v`. A callee that appends says
  `TaGrown` of the memory it leaves, which is stated for any caller and
  allows three things this caller rules out: that a block's parent
  changed because it was the buffer (no block names a block that does
  not exist, `ParentsIn`, and those past the locals have the parent
  `par`, which is older than the buffer); that an allocation the callee
  made has another parent than the one it was given; and that the buffer
  is a block of the caller's (it starts as NULL).
* *The parent of each allocation a C function makes*
  (`equiv/Equiv/Kin.lean`). `TaGrown` does not name the parent of a new
  allocation, and the caller of the sanitizer is told that every
  allocation it left is under `talloc_ctx` (`Grown`). `KeepsKin par k f`
  says it for the run of `f`: where every live talloc allocation from
  block `k` on has the parent `par`, so it has after `f`. It is a fact
  about the C function alone, and `kin_run` proves it from the
  function's body, as `fuel_mono` proves `FuelMono`: each of the
  runtime's operations has a rule, and a call of an emitted function is
  unfolded. `Sim.call_kin` is the step of a callee with that fact beside
  its theorem.
* *Two pointers against two numbers* (`equiv/Equiv/SimFill.lean`). The C
  side keeps `left.start` and `first_ok`, pointers into the argument's
  bytes; the port keeps the rest as a slice and `first_ok` as a number.
  The decoder's theorem, as this caller states it, says where the view
  it leaves ends (`Equiv.SlotEnds`, `equiv/Equiv/SimOut.lean`; the
  generator adds it where the template asks, `with_end` of
  `src/equiv/blocks.rs`): the view ends where the one it was given
  ended. So the pointer of the rest is the argument's, moved on by as
  many bytes as the rest is shorter, and `left.start - first_ok` is the
  port's `pos - first_ok`. `ViewStays`, the fact the decoder's leaf
  proves of the local it copies back, is stronger for it; the decoder,
  the partial decoder and the validator prove as before.
* *The buffer stays small.* What the function has appended is never more
  than twice the bytes it has read, an invariant of the loop. With the
  argument shorter than 2^20 bytes the buffer stays below 2^21, the
  bound each callee's theorem asks for (`TaRoom`), and the port's
  appends return (`xappend_ok`, `putc_ok`, `fill_port`).
* *The test at the end*, `first_ok != left.start`, compares two pointers.
  The model leaves the answer for pointers into different blocks to the
  layout (`Adjacency`), so the theorem is for every layout, as it was
  stated. Here both point into the argument's one live block, where the
  answer is the offsets' (`St.ne_in`).

One hypothesis is new on this statement:

* `h_parents : Equiv.ParentsIn m`: in plain words, every block of the
  memory, live or freed, names as its parent, if it has one, a block the
  memory holds (since the urls round only of live blocks: "Status after
  the urls round"). A statement that leaves its caller an allocation
  (`Grown`) now takes it where the function reaches a realloc
  (`ta_xrealloc_size`): the buffer moved on the way, and the model's
  `ta_realloc_size` gives every block whose parent is the allocation it
  moves the new block as its parent, so a block that named a number the
  memory does not hold yet would change with it
  (`src/equiv/parents.rs`, a fourth rule beside the three of "Which
  theorems assume `ParentsIn`", "Status after the lists round"). It is
  the hypothesis the theorems of functions that free an allocation
  take, with its checker, `docs/research/parents-check`: a walk of
  20,000 talloc calls on mpv's own `ta.c`, `ta_realloc_size` among them
  (3,636), after each of which every parent link is to a block the
  allocator holds (69,439 links, none broken; with a planted `ta_free`
  that leaves the children, it finds one after call 22). The rule adds
  the hypothesis to the two theorems of `bstr_sanitize_utf8_latin1`,
  `misc/`'s and `stream/`'s, and to no other statement.

The bound on the argument, `h_s_small` (shorter than 2^20 bytes), was in
the statement before; no checker covered it for this function.
`docs/research/sanitize-check` compiles mpv's `bstr.c` and compares the
function with the port, written out in C with none of mpv's code, on
20,031 arguments up to 64 MiB: where the port gives `None`, C returns
its argument, the same pointer and length (471 cases); else the same
bytes, in an allocation under the parent it was given (19,560 cases,
510,739,535 bytes). No case differs, so the bound hides no difference.
With a planted limit on the buffer (`resize_append` gives up where the
allocation it must grow holds 2^21 bytes or more), 11 of the 12 cases of
2^21 + 3 bytes or more that copy differ, and no shorter one.

**`stream/`'s copy.** `stream/` compiles `bstr.c` again, and the port's
function there is the same Rust function. For `bstr_decode_utf8` that
makes `misc/`'s theorem the proof (the transport tier). It does not
here: the function allocates, so its theorem assumes the selection's
static objects (`StaticsReady Stream.Statics.init m`), and the transport
tier leaves out a theorem that assumes another selection's. The first
search of this round tried the allocation tier, which stopped at
`Mem.storeBytes` on the C side (12.8 s). The template now proves the
copy where it is. Three things were missing in the generator, none of
them about this function:

* A step by a callee's theorem had none for `bstr_decode_utf8`: its
  statement in `stream/` gives an instance binder a function of `misc/`
  (`mp_log2`, which `bstr_parse_utf8_code_length` reaches). The step is
  now `misc/`'s theorem, stated again where the template asks for more
  (where the view it returns lies) and proved by `misc/`'s script after
  the transport's rewrites (`Sides::linked_summary_of`,
  `src/equiv/sides/linked.rs`).
* The lemmas of the template's module name `misc/`'s copies of the
  port's functions. The script first rewrites the callees' theorems,
  the contract of `av_log2` and the goal to those copies; each rewrite
  is an equation between two translations of the same Rust function,
  proved by unfolding (`Site::placed`, `src/equiv/sides/sims.rs`).
* `sim_fuel_mono` unfolded the one callee that is handed an instance and
  read the instance's member. `bstr_decode_utf8` hands its instance on
  to `bstr_decode_partial_utf8`, and that one to
  `bstr_parse_utf8_code_length`, so the tactic now unfolds every call
  that is handed one (`unfoldGiven`, `Equiv/SimTactic.lean`).

The theorem is proved at the loop tier (2,156,534 heartbeats over its
file, 163.2 s). It has the hypotheses of `misc/`'s theorem, with
`stream/`'s static objects in place of `misc/`'s, and `mp_log2` given as
`misc/`'s emitted definition. `SimTactic.lean` changed with the third
point, so the search proved the eleven theorems of `misc/` that import
it again.

**Where `mp_parse_escape` stops** (`misc/`). The search's one try is the
loop tier's, as before: out of heartbeats at `whnf` (cached from an
earlier round's search: 6,004,916 heartbeats over its file, 344.9 s). This
round did not try it under `Sim`. Its statement and the theorems of all
its callees exist (`bstr_xappend`, `bstr_cut`, `bstr_splice`,
`bstrtoll` with `bstr_lstrip`, `mp_append_utf8_bstr`). What a `Sim`
template for it needs, none of it a fact about the C or the port:

* A world in which the caller's memory changes. `Still` and `Filling`
  keep every block of the caller's as it was, and the steps on a view
  rely on it (`Quiet`). `mp_parse_escape` writes two things of its
  caller's: the `struct bstr` behind `code` (`*code = bstr_cut (*code,
  n)`), and `dst`, a talloc buffer of the caller's that a callee grows
  (`TaBstr`, `TaGrownIn`). On each path at most one call grows `dst`, and
  the stores to `code` come after it, so one world after that call would
  do; the path with a surrogate pair stores to `code` before its second
  `bstrtoll`, and returns false after it with `code` moved. The
  statement does not claim that `code` stays where the function returns
  false ("Status after the outputs round").
* The `switch` of 11 arms as one step. The emitted C tests the case index
  in a chain of 10 `if`s under each arm. A table over the 256 bytes that
  the kernel decides would leave three cases: a replacement found, `x`,
  and `u` or none.
* Steps for a callee that takes the address of a local of one byte
  (`&replace`, `&c`, as `(bstr){&c, 1}`) and for `bstrtoll (num, &num,
  16)`, which writes the rest back to the local it reads, with the fact
  that the local and the buffer are apart (`TaApart` of a block of the
  frame).
* The port's side: lemmas that its helpers (`simple_escape`,
  `parse_hex_escape`, `parse_unicode_escape`, `parse_surrogate_pair`)
  return where `h_dst_room` says the whole call does, with `strtoll`'s
  contract.

**Where `mp_append_escaped_string` stops** (`misc/`). Its try is the
allocation tier's, as before (cached: `simp` made no progress, 3,971,822
of 4M heartbeats, 135.8 s). It needs `mp_parse_escape`'s theorem as a
step, so it waits on the above. Besides: its loop is in the static
callee `mp_append_escaped_string_noalloc`, which the port has no
function for (the port writes that loop inline), so a template must
relate C's loop and its returns from inside to the port's loop and the
code after it; the callee hands `mp_parse_escape` a local `struct bstr`
it has not set whole, which the argument steps (`at_calls`, `at_args`)
do not take; and the proof may need that the talloc context and the
buffer are different blocks, a hypothesis that would need a checker.
That C keeps `dst` as a view of `src` where `dst->start` is NULL and no
escape is found is real C behaviour and no obstacle: the statement
rules it out (`h_dst_held`, "Status after the outputs round", with
`docs/research/outs-check`).

**Where `mp_match_lang` stops** (`misc/`). Its try is tier 2m's, as
before: it stops at the C side's first loop (cached from the lists2
round's search: `forIn`, 214,216 heartbeats, 18.0 s). `canonicalize`, one of the
three things it waited on ("Status after the lists2 round"), is proved
now. What is left to build:

* The generator gives `canonicalize`'s theorem to no caller yet. A
  callee's theorem is a step of its callers only where it takes no more
  than its arguments (`Sides::summary`, `src/equiv/sides.rs`), and
  `canonicalize`'s holds `lang_compare` as the function behind
  `bsearch`'s pointer (the row's `linked`). So the second search of this
  round had nothing new to try for `mp_match_lang`, and took its outcome
  from the cache.
* A relation for a talloc array of `struct bstr` against the port's
  vector of slices: the function splits `lang` with `bstr_split` and
  appends each part with `MP_TARRAY_APPEND` (`ta_xrealloc_size`) under a
  context it made (`talloc_new`), and frees the context at the end.
* A template for its loops: the split of `lang`; the walk of `langs`, a
  `StrList`; and inside it the split of each entry, with a `continue` and
  two `break`s, scoring each part against the parts of `lang` with
  `canonicalize` and `bstrcasecmp`.

`write_json_str` was not worked on this round; it stops where the misc5
round left it ("Status after the misc5 round"). `term_disp_width`,
`mp_guess_lang_from_filename` and `mp_rand_seed` are the nostate
round's, and stop where that round left them ("Status after the nostate
round").

**`stream/`.** `stream/` has 113 theorems and 71 proved: the nostate
round's 70 and the sanitizer's copy. `ring_copy` and
`stream_seek_unbuffered` are tried in every run, and the watchdog stops
both at 3 GB, as before (after 339.7 s and 297.5 s in the last one).

**The two targets the nostate round handed over.** `mp_iconv_to_utf8`,
in both selections, calls the sanitizer on its working path, so the
search tried it again with the sanitizer proved. It stops where it
stopped, at the first `Mem.zero` of the allocation tier (17.0 s in
`misc/`, 20.2 s in `stream/`), which comes before that call. This round
did no more on it. `bstr_split_utf8` was searched again and stops as
before (`simp` made no progress, 197.7 s). The step it asks for, a
branch on the sign of `bstr_decode_utf8`'s result that opens the
matching half of the callee's claim, is in this round's step logic:
the validator's script and the sanitizer's take it. It does not reach
`bstr_split_utf8` yet, because that function writes `*out_next`, a
block of its caller, and the two worlds of the step logic keep the
caller's memory as it was. It needs the world `mp_parse_escape` needs
(above), and then a template of its own.

**Checks.**

* The search of each selection, twice, on the merged tree (`--prove`,
  `--jobs 1`, one Lean process under a 3 GB watchdog). `misc/`: 106
  theorems, all from the cache, in both runs, and the same `tiers.json`.
  `stream/`: 113 theorems, 111 from the cache; each run tries the two
  the watchdog stops again, and the two `tiers.json` differ in those two
  entries alone (the size at the kill and the time).
* What the cache holds was searched in this round as follows. Before
  the merge of the tree round, on main at the nostate round: nine
  theorems of `misc/` (the six of the table above but `lang_compare` and
  `canonicalize`, and `split_ext`, `mp_get_ext`, `mp_strip_ext`,
  `mp_basename`, `mp_basename_bstr`), `mp_getcwd`, and `stream/`'s copy
  of the sanitizer. On the round's base, before both merges:
  `lang_compare`, `canonicalize`, `bstr_decode_utf8` and
  `bstr_decode_partial_utf8`. Each merge left their keys as they were,
  so no later search tried them again.
* `lake build` of the whole package, after the first search of
  `stream/`: exit 0, and `lake build --no-build Equiv StreamEquiv` after
  it finds both root modules up to date. Each proof module ends with `#print axioms` under
  `#guard_msgs`, so the build checks that every proof depends on
  `propext`, `Classical.choice` and `Quot.sound` alone. No Lean file of
  this round has `sorry`, `admit`, `native_decide`, `bv_decide` or an
  `axiom`.
* The four checkers of this round's hypotheses, each on mpv's own code
  and each with its planted bug: `entry-check` (206 of 206 entries of
  the table; 12,329 calls of the comparison, none with an argument
  outside the table), `mkdirp-check` (8,021 paths, none differs; 18
  differ with the copy cut at 1 MiB), `parents-check` (20,000 calls,
  69,439 parent links, none broken; a broken one after call 22 with the
  planted `ta_free`), `sanitize-check` (20,031 arguments, none differs;
  11 differ with the planted limit). They ran before the merges, which
  change neither them nor mpv's sources.
* `./gates code` (format, lint, doc, tests, coverage, cognitive,
  file-length) passes on the committed tree, the two tests that compare
  the committed outputs with what the generator writes among them.
  `./gates hygiene` passes but for its link check, which fails on
  `github.com`'s answer 403 to eight links of other documents and on
  nothing else.

**Costs.** The last search that tried this round's theorems, before
the merge of the tree round, took 24 min for `misc/` at `--jobs 1`, all
of it the tries of the nine theorems it searched, and the builds of
their nine modules, one at a time, took 25 min, the largest at 1.63 GB
(`mp_strip_ext`). Its search of `stream/` took 18 min, 12 of them tries
(9 the two the watchdog stops). After that merge each search of `misc/`
takes 40 s, from the cache, and the two searches of `stream/` 13 and 16
min, 8 and 11 of them those two tries; the build of the whole package
had nothing left to do. Before these, the round searched `misc/` in full three times as
its modules changed (32, 20 and 5 min of search). Of this round's
processes, only `cargo` and the C checkers ran beside the one Lean
process.

## Status after the tree round: 91 of 105 proved

That round, tree (`equiv-tree`, from 143195c, main at the nostate
round), worked on the functions that build a tagged tree: the builders
of `misc/node.c` and the reader and writers of `misc/json.c`, 18 paired
functions with no theorem, in that order. It states and proves the
first, `node_init`, with a template for the maker of one node, so
`misc/` is at 91 of 105 generated theorems (91 of the 127 functions
paired with a Rust function); `stream/` is as it was, 70 of 113 (70 of
147). The other 17 are open, each at the place the table below says.
The port is not changed (rmpv 6d234bf). No theorem proved before is
lost, the goals of the theorems the base had are the same text, and no
proof depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

| Selection | Nostate round (143195c) | Now |
| --- | ---: | ---: |
| `misc/` | 90 of 104 | 91 of 105 |
| `stream/` | 70 of 113 | 70 of 113 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`), and the peak memory that of the try:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `node_init` | loop | 1,778,431 of 3M | 157.0 | 1.36 GB |

**The maker of a node** (`node_init`; `src/equiv/tree_make.rs`,
`make_goal` in `src/equiv/sides/trees.rs`, `Equiv/TreeBuild.lean`). The
C function writes one node through `dst`, with the tag it is given,
and for a list or a byte array allocates the zeroed struct the node
points to (`talloc_zero`) under the pointer the parent node holds, or
under none. The port takes the tag and the parent as an `Option` and
returns the node. The generator takes a pair for this template by its
types: a C side `(Ptr, I32, Ptr) → M Unit` whose port takes the tree,
an `i32` and an `Option` of the tree and returns the tree. The theorem:

```lean
theorem node_init (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (dst : Achates.Ptr) (h_dst : Equiv.Host.Writable m dst 16 8)
    (v_dst : rmpv_misc.node.MpvNode) (format : Achates.I32) (parent : Achates.Ptr)
    (v_parent : Option rmpv_misc.node.MpvNode)
    (h_parent : Equiv.OrNull Equiv.IsNull
      (Equiv.Tree.Holds (Equiv.Gen.Rel_mpv_node (fun _ => True)) m) parent v_parent) :
    Equiv.Equal (fun (_ : Unit) m' y => Equiv.Tree.MadeUnder m m' parent [(dst, 16)] ∧
        Equiv.Tree.Holds (Equiv.Gen.Rel_mpv_node (fun _ => True)) m' dst y)
      (fun fuel => Misc.Misc.Node_c.node_init fuel dst format parent) m
      (rmpv_misc.node.node_init v_dst (Equiv.i32 format) v_parent)
```

In words: for every tag, the two sides fail together (the C side at
`mp_assert`, the port at its own assertion) or both return, and then
the node at `dst` is related to the port's node, and the memory is the
caller's with the 16 bytes at `dst` written and with talloc
allocations added whose parent is the pointer the parent node's union
holds (`MadeUnder`: `GrownIn` of `Equiv/Outs.lean` under that pointer,
NULL for no parent). The port's `dst` argument is any node (`v_dst`):
the port does not read it. The size and the alignment of the node are
those clang gives for the struct.

The proof is a script the generator writes from the tree's description:
it splits on the parent (none; each constructor that holds a list; any
other, where both sides fail) and on the tag (each tag of the tree's
enum, then every other value), and runs the struct tier on each of the
28 cases. Three things are new in the library:

* `Building m M ctx rs ks`, the frame of a call under way: the blocks
  of `m` are kept but for the bytes of the regions `rs`, and each later
  block that is live is one of the function's locals `ks` or a talloc
  allocation under `ctx`. One lemma for each step the struct tier
  leaves in the final memory (a push, a write into a new block, a write
  inside a region, a copy of a struct, the end of a local) carries it;
  with no local left it is `GrownIn`. `made_frame` applies them, as a
  `struct_close` of the tier.
* The frames of `FieldIs` over the same steps (`fieldIs_kill`,
  `fieldIs_push`, `fieldIs_wr_apart`, `fieldIs_wr_encode`,
  `fieldIs_wr_copy`, `fieldIs_wr_zero`, `fieldIs_pushed_zero`), which
  `field_made` applies from the last step back to the one that set the
  member. The C side builds the node in a local (`(struct mpv_node){
  .format = format }`) and copies the 16 bytes to `dst`, so a member of
  the node made is read through the copy (`bytesAt`) and then through
  the zeros or the store in the local.
* `tree_made`, which opens the relation at depth 2 and closes each
  member with `field_made`. An empty list and an empty byte array are
  the zeroed block, with NULL for their arrays.

**The hypothesis and its check.** `h_dst : Equiv.Host.Writable m dst
16 8` says that `dst` points to room for a node: 16 bytes, aligned to
8, of an object that is alive when the call starts and may be written.
Without it the statement is false in the model: a `dst` that is the
block the call's own local gets (the next block's index) is written
without undefined behaviour and is dead when the call returns. C
callers cannot name that block; mpv's give `node_init` a node of their
own or `&list->values[list->num]` after they grew the array.
`docs/research/tree-check/node_init_check.c` checks both the claims
and the hypothesis against mpv's `misc/node.c` and `ta/ta.c`, compiled
as they are. For 12 tags (the enum's 0 to 9, then 10 and -1) and 5 parents
(none, an array, a map, a flag node, an empty node) it compares the
node, the allocations and the bytes around `dst` with what the port's
`node_init` and `zero_node` give, written in the check from the port's
code; where the port fails it checks that the C side aborts. For the
hypothesis it builds `misc/node.c` as a shared object, so that every
call of `node_init`, mpv's own from `node_array_add` and
`node_map_badd` too, comes first to a `node_init` of the check that
tests the room at `dst`. It prints "yes" for each of 61 cases and
exits 0. Two planted bugs each make it exit 1: `-DPLANT` (the check
claims the allocation has no talloc parent, also under a parent node:
6 cases differ) and `-DPLANT_GROW` on the shared object (mpv's adders
do not grow the array, so `node_init` gets no room: the room case
differs).

**What is open, and where each stops.** None of these has a theorem.
The generator stops at `tree_goal` (`src/equiv/sides/trees.rs`): "no
template yet: a tagged tree argument", or at the row the table names.
Each needs a template of its own; none is blocked by a fact about the C
or the port that makes its theorem false.

| Function | Where it stops, and what it needs |
| --- | --- |
| `node_array_add` | The C side reads `list->num`, asks talloc for the size of the `values` allocation (`ta_get_size`), reallocates it when it is full (`ta_xrealloc_size`), calls `node_init` on the next element and returns its address; the port pushes the new node and returns its index and the tree. The relation of trees (`Rel_mpv_node_list`) says that each element can be read at `values + 16 i` and no more. Four things are missing. (1) Where things lie: `values` as NULL or the start of a live talloc allocation, and the list, the arrays and what the elements point to in blocks apart from each other. The model's `ta_realloc_size` copies the elements to a new block, frees the old one and gives every block that named it as parent the new one, so each element's relation must be moved to equal bytes at a new address, which holds only where what the element points to lies elsewhere. `Rel_mpv_node.kept` moves the relation only to a memory that keeps every block. (2) A frame for a call that frees a block of the caller's: `GrownIn` and `MadeUnder` keep each block. (3) A bound on the count: the model stops as unsupported at an allocation of 2^26 bytes, and the C side asks for `16 * 2 * (num + 1)`. (4) A result relation of the C side's pointer to the element against the port's index. (5) One more clause in `node_init`'s theorem, which is the step for the call (its `Writable` holds for the element after the array has grown): it says that the node made is related, not that the list it points to is a block the call made. The caller stores the new count after the call, and must know that this store is apart from the new node's list to keep the node related |
| `node_map_badd` | As `node_array_add`, with two arrays grown (`values` and `keys`) and the key copied under the list (`bstrdup0`, which has a theorem) and stored in `keys`; the C side takes the key as a `struct bstr` by value |
| `node_map_add` | `mp_assert(key)`, `bstr0(key)`, then `node_map_badd`: a caller of that theorem, which does not exist |
| `node_map_add_string`, `node_map_add_bstr`, `node_map_add_int64`, `node_map_add_double`, `node_map_add_flag` | Each calls `node_map_add` and writes through the pointer it returns; the port calls `node_set` with the index. They need `node_map_add`'s theorem with a result that lets a store through the pointer change that one element of the tree. The first two also allocate the string under the list (`talloc_strdup`, `bstrto0`). `node_map_add_double` takes a `double` where the port takes its bits (`u64`): no statement relates a `double` argument yet |
| `read_id` | The C side moves `*src` over an identifier with one loop; the port has a loop function for each branch of its first test (`read_id_loop0`, `read_id_loop1`). Then the C side either writes a NUL into the text and leaves the node's string a pointer into the text, or copies the identifier under `ta_parent` (`talloc_strndup`); the port always copies, and writes the NUL into its slice. The theorem needs a cursor loop, a write into the text that is given back, an allocation under a parent and a string node written through `dst`, where the three templates that do one each (`cursor_loop.rs`, `inplace.rs`, `tree_make.rs`) do not compose: the node's string and the text given back are the same bytes |
| `read_str` | As `read_id`, and its loop reads one byte ahead (`cur[1]`); with an escape it calls `mp_append_escaped_string` on a `bstr` that holds no allocation, which that function's theorem excludes (`h_dst_held`), and that theorem is itself open |
| `read_sub`, `json_parse` | Not generated: "callees with neither a definition nor a contract (`__errno_location`)". They call each other, so they need one theorem for both by induction on `max_depth`. `json_parse` sets `errno` to 0 twice and leaves what `strtod` left, which its caller can read; the port's `parse_number` keeps no `errno` (its `strtoll` and `strtod` return a range flag), so the theorem must leave the word of `errno` out of what it claims, as a region written. `strtoll` with base 0 and `strtod` are libc's, against the port's own parsers (`clib::strtoll`, `cfloat::strtod`): they need contracts that say what libc's give for each text, hex floats and the locale's decimal point included. `read_sub` grows the list as the adders do and keeps key strings that point into the text |
| `write_json_str` | Generated, open at the allocation tier: "the C side loops, and no loop template of the allocation tier fits". Two loops, one inside the other; the outer appends through `bstr_xappend` and `bstr_xappend_asprintf` (`"\\u%04x"`, under the contracts of `vsnprintf`) |
| `json_append` | Recursive over the tree, with a loop over a list's elements that calls `add_indent`, `write_json_str` and itself, and `bstr_xappend_asprintf` with `"%f"` for a double against the port's `cfloat::format_f`. It needs `write_json_str`, an induction over the tree's depth as the comparisons have, and a contract for `%f` |
| `json_append_str`, `json_write`, `json_write_pretty` | "no template yet: argument `ptr<ptr<char:i8>>` ↔ `alloc.vec.Vec Std.U8`": each wraps a `char **` in a local `bstr`, calls `json_append` and stores the buffer back. Callers of `json_append`'s theorem, which does not exist |

**Next.** The relation that says where a tree lies (the first row) is
the step that opens `node_array_add`, the other adders and
`read_sub`: generate it beside `Rel_mpv_node` with the blocks each node
owns, prove from it the relation the readers take (`Rel_mpv_node`), and
prove once, by induction on the depth as `Rel_mpv_node.kept` is, that
an element moves to equal bytes when its blocks are kept. `node_init`
then gives the node it makes in that relation, over blocks the call
made, and the adders take and give it.

**Found on the way.** `make -n equiv` is no dry run: the recipe names
`$(MAKE)`, so make runs it, search and all. A goal's text must end in
`:= by` and the line `TACTIC`: without it the try fails at `#print`.
`equiv_struct` needs a hypothesis that is a conjunction or an
existential (`casesm*` fails with none); the script adds one where a
case has none.

## Status after the nostate round: 90 of 104 proved

The nostate round (`equiv-nostate`, from 2cb0c90, with main at the
lists2 round) worked on the functions of `misc/` that keep no handle
and no tagged tree: the generator's state (`random.c`), the working
directory and the joins of two paths (`path_utils.c`), `bstr_lower`,
`resize_append`, `bstr_split_utf8`, and the functions the report had
down as blocked by `errno`. It states 12 theorems more in `misc/` and 2
in `stream/`, and proves 7 of them in `misc/` and 1 in `stream/`, so
`misc/` is at 90 of 104 generated theorems (90 of the 127 functions
paired with a Rust function) and `stream/` at 70 of 113 (70 of 147).
It changes the port once (rmpv 6d234bf, a bug the round's checker of
`errno` found, below). No theorem proved before is lost, the goals of
the theorems the base had are the same text, and no proof depends on an
axiom other than `propext`, `Classical.choice` and `Quot.sound`.

| Selection | Lists2 round (2cb0c90) | Now |
| --- | ---: | ---: |
| `misc/` | 83 of 92 | 90 of 104 |
| `stream/` | 69 of 111 | 70 of 113 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`), and the peak memory that of the try:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `bstr_lower` | loop | 184,046 (3M each) | 17.8 | 0.27 GB |
| `resize_append` | alloc | 430,252 of 4M | 43.0 | 0.32 GB |
| `stream/`'s `resize_append` | alloc | 432,307 of 4M | 30.6 | 0.32 GB |
| `mp_getcwd` | loop | 160,910, its file's sum (3M each) | 31.6 | 0.73 GB |
| `mp_path_join_bstr` | loop | 2,174,002, its file's sum (3M each) | 104.3 | 0.77 GB |
| `mp_path_join` | loop | 2,237,970, its file's sum (3M each) | 114.8 | 0.77 GB |
| `mp_rand_next` | struct | 354,910 of 4M | 24.8 | 0.34 GB |
| `mp_rand_in_range32` | loop | 964,306, its file's sum (3M each) | 65.1 | 0.55 GB |

Each of the templates below takes one function of the two selections
today. Each is written over the callees, the relation and the literals
of the function it takes, and the generator checks the shape of the
function's emitted text before it uses one (the loops by a text with
holes, `src/equiv/pattern.rs`); no proof is written for a function by
name.

**Room in a talloc buffer** (`resize_append`; `src/equiv/taroom.rs`,
`Equiv/TaSpace.lean`). The C function takes a `struct bstr *` and a
count, and makes the buffer large enough for that many bytes more. The
port's vector makes its own room, so its function takes the count alone
and only tests it. The theorem says what the C side leaves in the
buffer the port does not take: the `struct bstr` holds the bytes it
held, in its buffer or in a block the call made, and that buffer has
room for the count after them (`TaSpace`) and keeps the size bound of
`Equiv/TaBuf.lean` (`TaFits`). The lists2 round had this function down
as one the generator "does not make" a theorem for; this is that
theorem. It holds for every `size_t` and `usize` that are the same
number, so it needs no hypothesis about the width of `usize`.

**A `bstr` written in place** (`bstr_lower`; `src/equiv/inplace.rs`,
`src/equiv/sides/inplace.rs`, `Equiv/InPlace.lean`). The C loop
replaces each byte of its argument by what `mp_tolower` gives for it;
the port's loop updates its slice and gives it back. The invariant
(`PlaceInv`) is the caller's memory with the port's slice so far
written over the argument's bytes. Where the block may not be written
(a string literal), the C side's store is undefined behaviour, and the
theorem claims nothing of that run.

**A member that is an array of integers** (`mp_rand_next`;
`src/equiv/arrays.rs`, `Equiv/ArrayMember.lean`, `Equiv/Several.lean`,
and the generated `Equiv/Structs.lean`). `mp_rand_state` keeps
`uint64_t v[4]`, the port `[u64; 4]`. The struct's relation
(`Rel_mp_rand_state`) is one `FieldIs` for each element at its own
byte, with the port's element as `elt v.v k`. The port reads and
writes an element with `Array.index_usize` and `Array.update`, which
fail past the end; two lemmas give the element and the changed array
where the index and the length are literals. Their bound is an
instance, `[NeZero (n - k)]`, which Lean finds for numerals by
computing: a hypothesis `k < n` on a rewrite lemma is never discharged
by `simp only` (handoff, "Traps met"). The function has several locals,
so the struct tier's steps for a local take a memory given by its parts
(`Several.lean`). An array of bytes stays out of its struct's relation,
as before (`stream_aes_ctr.c`'s `iv`): putting it in moved the key of
every struct theorem of `stream/`.

**A loop that draws until a number is in range**
(`mp_rand_in_range32`; `src/equiv/sides/in_range.rs`,
`src/equiv/draws.rs`, `Equiv/InRange.lean`, `Equiv/Reject.lean`). The C
side draws and tests in one `do ... while`; the port draws once and
calls a loop function of its own. Nothing in either bounds the number
of draws, so the theorem is about the calls that end: it assumes that
the port's call is not `div` (`h_ends`). From that, the fixpoint
induction Lean gives the port's loop function yields a number of draws,
which is the C side's fuel. The theorem takes `mp_rand_next`'s and
`mp_round_next_power_of_2`'s as steps.

**`errno`** (`src/equiv/errno.rs`, `Equiv/Errno.lean`). C keeps `errno`
in a word of the thread's memory, whose address `__errno_location ()`
returns; the port asks its world for it and tells it. A theorem about a
C function that reaches `__errno_location` now takes the word's address
(`p_errno`), and assumes that the program may write the word
(`h_errno`) and that it is none of the static objects
(`h_errno_static`). The contracts of the world's callees in such a
theorem (`WithErrno.getcwd`, `.stat`, `.open`, `.getenv`) let the
callee write the word besides its buffer, and say that after a call
that fails the word holds the number the world's `errno` gives
(`ErrnoIs`). After a call that succeeds they claim nothing: POSIX
leaves `errno` unspecified there. The theorem's own claim says the same
of the function: where its result says it failed, the word and the
world agree. Only a function whose C side reaches `__errno_location`
and whose port asks its world for `errno`, or sets it there, gets this
mode (`errno::kept`), so no other statement moved. The report's "Why `errno` has no contract"
(under "Callees taken as parameters") gave a design in three parts, one
of them a change of the port; this one leaves the port as it is.

**A buffer that grows until the world's answer fits** (`mp_getcwd`;
`src/equiv/sides/regrow.rs`, `Equiv/Regrow.lean`,
`Equiv/GrownWorld.lean`). The C asks `getcwd` with 20 bytes and doubles
the buffer, with `talloc_realloc_size`, as long as the call fails with
`ERANGE`; before that it returns the value of `PWD` where that names
the same directory as `"."` (two calls of `stat`). The port does the
same through its world. The frame, `GrownWorld`, is `GrownIn` with one
more kind of new block: memory of the world's, where `getenv`'s string
lies. The number of passes has a bound because the theorem assumes that
no buffer of 1 MiB is too small (`CwdFits`).

**`ta_asprintf`, and two paths joined** (`mp_path_join_bstr`,
`mp_path_join`; `src/equiv/links_libc.rs`,
`src/equiv/sides/asprintf.rs`, `Equiv/Asprintf.lean`). The C joins with
`talloc_asprintf (ctx, "%.*s%s%.*s", ..)`; the port has no such call
and builds the bytes in a vector. The report said a contract "would
relate `ta_asprintf` to the port's `cprintf`, which the port does not
call here". The contract written (`Contract.taAsprintf`) names no
function of the port's at all: it says what the text is
(`Contract.Spelled`), for a format of plain bytes, `%s` and `%.*s`, and
that the call allocates a block for just that text and a NUL under the
parent and writes nothing else. The proof then shows that the port's
vector holds that text. `mp_path_join` calls `bstr0` twice and ends
with a call of `mp_path_join_bstr` on both sides, which its proof takes
as one step (`agree_tail_both`).

**String literals as theorems of their own** (`src/equiv/prove.rs`,
`hoist`). A script that needs the bytes of a string literal
(`Region m Statics.str_N ..`) proved the fact inside the theorem, and
Lean passed 3 GB on `mp_getcwd` and on the two joins. `hoist` now moves
such a fact, like a callee's theorem, into a theorem
`<name>.callee_<fact>` before the main one. The goals of the theorems
the base had did not move (the comparison under "Checks").

**Where `mp_rand_seed` stops.** Stated (a struct returned by value:
`src/equiv/byvalue.rs`, `Equiv/ByValue.lean`; the world's random bytes
and clock: `Equiv/Entropy.lean`) and tried at the loop tier with the
script of `src/equiv/sides/passes.rs`, which unrolls both loops: their
number of passes is a literal, 3. The try runs out of its 3,000,000
heartbeats at `whnf` after 160.2 s (0.26 GB). The script now runs to
the tier's closers; one of them, `value_loaded`
(`Equiv/ByValue.lean`), does not close the goals
`ValueIs ⟨bytesAt (wr (wr ..)) ..⟩ k U64 _` of the seeded path. The
offsets of the C loop's stores are terms such as `(1#32 + 1#32).toInt *
8`, not computed, so the lemmas that read a store apart from another
(`run_load_wr_apart`) do not apply, and the closer's last `rfl` unfolds
the whole memory. With `BitVec.reduceAdd`, `BitVec.reduceToInt` and
`Int.reduceMul` in the tier's rewrite set or in the closer's, Lean
passes 3 GB within 30 s of reaching the closers; which term grows was
not found. What it needs: the offsets computed at each store as the
loop unrolls, before the next pass. On the way the round fixed five
things in its own modules, each a cause of an earlier stop: the C
function is not in the unfold set because its body names its own
address (`Def::recursive` counts `Ptr.fn "mp_rand_seed"`), so the
script names it; `casesm*` of the struct tier fails with "no match"
where no hypothesis is a conjunction, so the script adds one; the
generic equation of the port's loop unrolls for ever once the binds
substitute, so the script rewrites with the equation at each index the
loop takes; the port's values (products of 64-bit constants) slowed
every step of the tier, so they are computed apart and kept folded
(`Passes.Later`) until the C side has run; and the step for the call
of `av_random_bytes` admitted its goal on an error (below).

**Where `bstr_split_utf8` stops.** Stated with `SplitOrNull`
(`src/equiv/bstrref.rs`, `Equiv/SplitOrNull.lean`): the C returns the
first code point's bytes and writes the rest through `out_next`, or
returns `(bstr){0}` and writes nothing where the bytes decode to no
code point; the port returns both parts, and the slice it took as the
rest in that case. The try at the loop tier fails with "`simp` made no
progress" after 247.0 s (2,638,429 heartbeats, 0.91 GB). The run now
takes the call of `bstr_decode_utf8` by its theorem: the callee is
handed a local the function made, and the rule for such an argument
asked for an `Unchanged` fact from an earlier call, which a first call
does not have (a new `bstr_arg` alternative gives it). After the call
both branches stand at the C side's next step in the callee's final
memory, with the callee's claim unopened: `(0 ≤ r → the views) ∧ (r < 0
→ the memory and the slice are as they were)`. What it needs: a step
that splits on the sign of the callee's result and opens the matching
half of its claim, then the store through `out_next` on the first
branch and `split_null_leaf` on the second.

**Where the other targets stop.** None of these is a "cannot": each
names what is not built.

| Function | State | Where it stops, and what it needs |
| --- | --- | --- |
| `mp_iconv_to_utf8` (`misc/` and `stream/`) | stated, open | The logger is left out of the statement: this build has no iconv (`HAVE_ICONV` is off), and what is left of the C never reads `log` (`src/equiv/dropped.rs`). The try at the allocation tier stops at the C side's first `Achates.Mem.zero` (22.3 s, 226,147 heartbeats). Its one working path calls `bstr_sanitize_utf8_latin1`, which had no theorem on this round's base; another round works on it |
| `term_disp_width` | stated, open | `cut_pos`, a pointer into the argument's bytes that the C side may store, against the port's offset (`src/equiv/viewpos.rs`, `Equiv/ViewPos.lean`). The try at tier 2m stops at the first `storeBytes` (16.3 s). The function has 3 loops of its own and reads static tables; a loop template takes one loop |
| `mp_guess_lang_from_filename` | stated, open | `lang_start` and `flags`, integers the C only writes through pointers that may be NULL, against the port's results (`src/equiv/intout.rs`, `Equiv/IntOut.lean`). Its statement did not parse until this round's last change: the parameter is called `name`, a token in every file that imports Aeneas (`src/equiv/sides/tokens.rs` quotes it). The try at tier 2m now stops at the first `Achates.Mem.alloca` (32.1 s). The function has an outer `while (true)` with a walk over letters and a loop over suffixes inside; no template takes nested loops |
| `mp_hash_to_bstr` | not stated | Its first callee without a contract is `av_hash_alloc`. A contract would cover the six `av_hash_*` calls together, with FFmpeg's context as a block of the model's memory, against the port's own `md5` and `sha256`; then a loop that appends `"%02X"` of each byte. libavutil takes more names than the port and ignores their case (`av_hash_alloc` returns 0 for `"sha256"` and for `"SHA512"` here), where the port stops on any name but `"MD5"` and `"SHA256"`: mpv's four callers pass these two (`lcms.c`, `shader_cache.c`, `wayland_common.c`, `configfiles.c`), so the theorem would assume the name is one of them |
| `mp_mkostemps` | not stated | With `errno` modelled, the first callee without a contract is `mp_tprintf_buf` (`"%06zx"`). After it: `mp_rand_seed` (open, above), a template string changed in place, a loop that returns early and changes the world, and `open` with a mode |
| `mp_save_to_file` | not stated | The first callee without a contract is `close`. The port merges `fdopen`, `fwrite`, `fclose` and `close` into one call of its world (`write_and_close`), so a contract would pair four C calls with one method, which no contract does yet |
| `mp_normalize_path` | not stated | The first callee without a contract is `realpath`; then two talloc appends (`ta_talloc_strdup_append_buffer`, `ta_talloc_strndup_append_buffer`) and one loop over the path's parts with a `switch` in it |
| `read_sub`, `json_parse` | not stated | The `errno` mode does not apply either (the port's functions take no world), so the generator names `__errno_location`. `json_parse` sets `errno` to 0, calls `strtoll` or `strtod`, and reads `errno`, and `read_sub` calls it; the port's functions take no world, and `clib.strtoll` gives the overflow in its result. A statement needs `errno`'s word as memory the C side may write, with no claim of what it holds. Both also take the tagged tree, which is left for a later round |
| `stream_file.c`'s `open_f` | not stated | The `errno` mode does not apply: `stream/`'s port neither asks its world for `errno` nor sets it, its world's `open` returns `(fd, errno)`. So the generator still names `__errno_location` first. A contract of `open` for it would say that the word holds the number the method returns. Also without a contract: `fcntl`, `strstr`, `strtol`, `mp_strerror_buf`, `mp_cancel_new` and `mp_cancel_set_parent` (another round works on `mp_cancel`) |

**No theorem: `mp_charset_guess`** (`misc/` and `stream/`'s copy). This
one is a fact about the port. The C writes five lines through its
logger (`mp_verbose`, which is `mp_msg` at level 5: "Forcing charset", "Data
has a BOM", "Data looks like UTF-8", "Charset auto-detection failed",
"Using charset"; mpv `misc/charset_conv.c`, lines 105 to 135, and
`pilot/misc/Misc/Misc/Charset_conv_c.lean`, lines 97 to 127).
The port's function takes no world and logs nothing; its module comment
says "The C logs what it decides; the port does not"
(rmpv `crates/misc/src/charset_conv.rs`). `mp_msg` has a contract with
the world's `mp_msg`, so a statement would pair five calls of the world
on the C side with none on the port's. The rule this round used for a
logger: where the C never reads it, the statement leaves it out
(`mp_iconv_to_utf8`); where the C writes through it, the difference is
real. The two functions return the same charset; a theorem needs the
port to log, or a decision that log lines are outside what "equal"
means, which is not the generator's to take.

**Hypotheses and contracts, in plain words.** Each has a checker under
`docs/research` that passes on the real code and fails with a planted
bug; the round ran each again on its last commit (results under
"Checks").

| Theorem | Assumed | In plain words | Checker |
| --- | --- | --- | --- |
| `resize_append` | `h_s_fits`, `h_s_short`, `h_append_min_small`, `h_s_heap` | The buffer holds at most max(1 MiB, twice the bytes plus 1); the string is shorter than 2 MiB; the room asked for is at most 1 MiB; the `struct bstr` is no static object | `tabuf-check/room_check.c`; `usize-check/` for the 64 bits of `size_t` and `usize` |
| `mp_rand_in_range32` | `h_ends` | The port's call ends: it draws until a number is in range, and nothing bounds how many draws that takes | `random-check/random_check.c` (2,000,000 calls, at most 19 draws) |
| `mp_getcwd` | `h_errno`, `h_errno_static`, `h_errno_cwd`, `h_getenv_small` | `errno`'s word may be written and is no static object; no buffer of 1 MiB is too small for the working directory's path; no string of the environment has 1 MiB | `contract-check/errno_check.rs` |
| `mp_getcwd` | `h_parents` (`ParentsIn`, not new: "Status after the lists round") | Every talloc block's parent is in the memory | `parents-check/parents_check.c` |
| `mp_getcwd` | `errnoLocation`, `WithErrno.getcwd`, `.getenv`, `.stat` | As each theorem's comment says them: the address of `errno` does not change; a callee writes its buffer and `errno`'s word only; after a call that fails the word holds the world's number; `getenv`'s string is the world's memory, apart from the word | `contract-check/errno_check.rs` |
| the two joins | `Contract.taAsprintf` | Given a parent, a format of plain bytes, `%s` and `%.*s`, and their arguments, the call allocates under the parent a block with just the text and a NUL and writes nothing else, for a text below 64 MiB | `contract-check/ta_asprintf_check.c` |
| the two joins | `h_p1_small`, `h_p2_small` | Each path is shorter than 1 MiB | the same |
| `mp_rand_seed` (open) | `h_random`, `Host.randomBytes`, `Host.rawTime` | Where the seed is 0 the system has random bytes to give; `av_random_bytes` writes the 32 bytes it is handed and nothing else; the clock answers what the world's does | `random-check/random_check.c`, `errno_check.rs` |

`h_random` cuts off a path on which the two sides do differ: where
`av_random_bytes` fails, the C mixes the addresses of `mp_rand_seed`
and of a local into the clock's value, and the port seeds from the
clock alone. The model refuses integers made from addresses, so the
theorem is about the runs where the bytes come; the checker shows 8
processes reaching 8 states with the clock held still. Two smaller
differences lie outside the theorems. `mp_raw_time_ns` reads
`CLOCK_MONOTONIC_RAW` and the port's own world the time since 1970: a
theorem that takes `rawTime` is about a port whose world is asked the
clock mpv reads. `getcwd` with a size of 0 gives `EINVAL` in glibc and
`ERANGE` in the port's world; neither side asks for it, and the
contract takes a size above 0.

**A bug in the port, fixed** (rmpv 6d234bf on 36f599a, branch
`phillip/equiv-wip-nostate` of rmpv; no pull request). `os::getcwd`
used `nix::unistd::getcwd`, which reports `ERANGE` for every size once
the path is longer than `PATH_MAX`. The port's `mp_getcwd` then doubled
its buffer until the size overflowed, where mpv returns the path.
`errno_check.rs` found it (72 cases differed). The fix takes the path
from `std::env::current_dir()`; the difftest `cwd_and_normalize` has a
deep directory case that fails without it. The file is outside the
Aeneas translation, so no Lean of the port changed, and no theorem's
key.

**Two traps in the proof steps, both fixed in the round's own
modules.** The last alternative of a `first`, and a `case tag => ..`
inside it, runs with error recovery: where it fails, Lean logs the
error and admits the goal, so the step "succeeds" and the file fails
later or elsewhere. `access_among` (`Equiv/Several.lean`) and
`random_call` (`Equiv/Entropy.lean`) did this; each now ends with an
alternative that fails, and uses `case'` where a case need not close.
No proved theorem relied on it: every proof module's `#print axioms`
is checked by `#guard_msgs`, and a file with a logged error is not a
proof. The second is the rewrite lemma with a bound as a hypothesis
(above, under the array member).

**Checks.**

* The search ran on this branch with main still at 2cb0c90 (no other
  round had landed): `misc/` and then `stream/`, each twice (`--prove`,
  `--jobs 1`, under the watchdog). The first `misc/` run took 92
  outcomes from the cache and searched the 12 new theorems; the second
  took 103 and tried `mp_guess_lang_from_filename` again, whose
  statement was fixed between the two (above). The first `stream/` run
  took 109 from the cache and searched 4; the second took 111 and
  tried `ring_copy` and `stream_seek_unbuffered` again, whose tries the
  watchdog stopped in both runs at 3.00 to 3.06 GB, as in the rounds
  before. No proof module the base had changed.
* Before the search, a test that writes every goal the generator makes
  (statement, scripts and the digest of its sources; not committed) ran
  on the base and on this branch: the goals of all 92 and 111 theorems
  the base had are the same text, so the search took each from its
  cache.
* After the search, every module that changed was built one at a time
  under the watchdog. The build of `Equiv.Proved`, which imports every
  proof, failed: two of the round's modules declared a name another
  module has (`start_eq`, in `Equiv/InPlace.lean` and
  `Equiv/Measure.lean`; `unchanged_of_except`, in `Equiv/Several.lean`
  and `Equiv/CStrWorld.lean`). Each built alone, as did every proof
  that imports one of the two (handoff, "Traps met"). The round renamed
  its own (`place_start_eq`, `several_unchanged`), and a hypothesis the
  spell check flags. The text of the two modules is in the keys of 5
  theorems, so `misc/` was searched twice more: the third run took 99
  outcomes from the cache and proved `bstr_lower`, `mp_getcwd`,
  `mp_rand_next` and `mp_rand_in_range32` again (`mp_rand_seed` stops
  where it did), and the fourth took all 104. Then the round's 16
  library modules and `Equiv/Structs.lean`, the 8 new proof modules,
  `Equiv.Proved`, `Equiv` and `StreamEquiv.Proved` were built one at a
  time, and `lake build` of the whole package had nothing left to
  build (4373 jobs).
* Each of the 8 new proof modules ends with `#print axioms` of its
  theorem under `#guard_msgs`, which gives `propext`,
  `Classical.choice` and `Quot.sound`. No Lean file of the round uses
  `sorry`, `admit`, `native_decide`, `bv_decide` or `axiom` outside a
  comment.
* A scratch file that imports every module of `Equiv/`, `Equiv`, the 23
  modules of stated contracts, `StreamEquiv.Structs`,
  `StreamEquiv.Strings` and `StreamEquiv.Proved` elaborates, after the
  renames: no name is declared twice.
* The checkers, each built and run on the last commit of the code, on
  the real code and with each planted bug:

  | Checker | On the real code | With a planted bug |
  | --- | --- | --- |
  | `tabuf-check/room_check.c` | 9882 cases, 9583 judged, 0 differ | 382 and 6030 differ |
  | `usize-check/usize_check.c`, `.rs` | 64 bits each | neither compiles |
  | `contract-check/ta_asprintf_check.c` | 400,000 cases, 0 differ | 400,000, 400,000 and 299,710 differ |
  | `random-check/random_check.c` | 20,000 calls of `av_random_bytes`, 0 differ; 8 processes, 8 states; 2,000,000 calls of `mp_rand_in_range32`, 0 differ, at most 19 draws | 20,000 and 8 calls differ; 8 processes, 1 state; 529,588 calls differ |
  | `contract-check/errno_check.rs` | 2862 cases of `getcwd`, `stat`, `open` and `getenv` and 2400 of `av_random_bytes` and `clock_gettime`: 0 differ; exits 0 | each of `plant`, `plant_size` and `plant_env` exits 1 (with `plant`, 1012 of the 1560 `open` cases differ) |

* The 611 tests of the generator pass, and the 7 of its command line,
  among them the new ones
  for a libc contract that names no function of the port's
  (`links_tests.rs`) and for a binder called `name`
  (`sides/tokens.rs`). The two pilot tests, which compare the committed
  outputs with what the generator writes, pass on the final outputs
  (104 and 113 theorems).
* `./gates code` passes: format, lint, doc, tests (on one thread,
  `RUST_TEST_THREADS=1`, beside other rounds' Lean processes),
  coverage, cognitive complexity and file length. It failed at first on
  cognitive complexity, whose limit is 15: three functions the round
  had grown (`script_of` in `src/equiv/sides.rs`, 17;
  `add_imported_modules` in `src/equiv/sides/modules.rs`, 23; `relate`
  in `src/equiv/sides/relations.rs`, 17). Each was split with no change
  of what it does: the pilot tests, which compare every generated file
  and so every key, pass after it. `./gates hygiene` passes but for the
  link check, whose only errors are 8 links to github.com that answer
  403 from this machine. The spell check flagged two names of the
  round's, both renamed before the last search: a hypothesis of
  `Equiv/InPlace.lean` and a variable of `errno_check.rs`.

**Costs.** The first `misc/` run took 16 minutes (953 s, for 12
tries; its peak 0.91 GB, `bstr_split_utf8`'s try) and the second 74 s;
the third, after the renames, 5.6 minutes for 5 tries, and the fourth
34 s. The `stream/` runs took 12 and 11 minutes, of which 7 each are
the two tries the watchdog stops. The builds after the search took
about 8 and 3 minutes of Lean. No try of a new theorem is near the watchdog's
3 GB: the largest is `mp_path_join`'s, at 0.77 GB.

## Status after the lists2 round: 83 of 92 proved

That round, lists2 (`equiv-lists2`, from 150318e, with main at the misc5
round and the misc4 round merged before its search: `equiv-m4m`, first
at fcf2286, then at 348112c), worked on the loops over lists of C
strings, `add_len_bounds`, the statement of `stream_slice_open2`, the
`open2` of `stream_env.c` and `stream_memory.c`, `mp_tags_set_bstr`,
`parse_line` and `mp_url_escape`. It adds a loop template for a search
of a list of C strings, with the steps it needs (`src/equiv/strloop.rs`,
`equiv/Equiv/StrListLoop.lean`), fixes `add_len_bounds`, and moves the
contracts a theorem states as its callees' theorems into definitions in
a module of their own (`src/equiv/stated.rs`). The port is unchanged,
and no hypothesis or contract is new. Its search is the first with the
changes of the lists, misc4 and misc5 rounds together. It proves again
what those rounds proved, the misc4 round's three (`bstrtoll`,
`bstr_split` and `stream/`'s `mp_split_proto`, "Status after the misc4
round") among them, and closes `bstr_find_in_list0` and `bstr_in_list0`,
so `misc/` is at 83 of 92 and `stream/` at 69 of 111.
`stream_slice_open2`'s statement now elaborates; where its try stops,
and where every other target stops, is below. No theorem proved before
is lost, and no proof depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

| Selection | Lists round (150318e) | Misc4 round (8eb353f) | Misc5 round (6c99722) | Now |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 77 of 90 | 79 of 87 | 79 of 92 | 83 of 92 |
| `stream/` | 68 of 111 | 69 of 106 | 68 of 111 | 69 of 111 |

**What closed.** The heartbeats and seconds are those of this round's
search (`--prove`, `--jobs 1`); the peak memory is that of the build of
the theorem's module, one at a time, after the search:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `bstr_find_in_list0` | loop | 1,393,552, its file's sum (3M each) | 87.3 | 0.81 GB |
| `bstr_in_list0` | loop | 1,411,480, its file's sum (3M each) | 90.5 | 0.80 GB |

`bstr_find_in_list0`'s file proves the theorems of its callees again as
it states them (`bstrcmp0`, `bstr0`, `bstrcasecmp`, `bstrcasecmp0`),
then its own; `bstr_in_list0`'s proves the same four and
`bstr_find_in_list0`'s again, and takes the last as the step of its one
call. Both assume `strncasecmp`'s contract, which `bstrcasecmp` takes.
The misc4 round's three are proved again: `bstrtoll` (loop, 852,378
heartbeats, 62.6 s), `bstr_split` (loop, 965,620, 72.8 s) and
`stream/`'s `mp_split_proto` (loop, 2,608,667 heartbeats, its file's
sum, 199.4 s). `#print axioms` of each proof gives `propext`,
`Classical.choice` and `Quot.sound`.

**A search of a list of C strings** (`src/equiv/strloop.rs`,
`equiv/Equiv/StrListLoop.lean`). `bstr_find_in_list0` walks
`char **list` with an `int` index, from 0 while the list holds a string
there, calls a callee of the selection on each string (`bstrcmp0` or
`bstrcasecmp0`), returns the index where the callee says yes, and -1
after the NULL; `bstr_in_list0` calls it and compares the result with
-1. The port walks its `&[Vec<u8>]` with an index in `<name>_loop` and
returns -1 after the last vector. The template checks both shapes (the C
side's locals are the copies of its `bstr` arguments, written once; the
index starts at 0 and steps by 1; the Rust loop starts at 0 on the
function's own arguments and walks the list's slice), and its script is
the `Count` rule of `src/equiv/calls/count.rs` over the list's length, with
the callees' theorems as the steps. Three steps are new, in a module
that only these theorems import, so no other theorem's script changes:

* the C side's `list + n` and the pointer it loads there, in a memory
  that keeps the list's blocks (`StrList.add`, `StrList.load`), and the
  test of that pointer against NULL, which is false before the end
  (`StrList.bne_null`);
* the C string at place `n` as a callee's argument (`StrList.cstr`, a
  `cstr_arg` alternative);
* the list in a later memory, as a callee's premise, where
  `bstr_in_list0` hands it to `bstr_find_in_list0` after it pushed its
  local copies (`StrList.frame`, the new argument step `strlist_arg` of
  `Equiv/LoopTactic.lean`).

The relation is the lists round's `StrList m list s_list.val`: in plain
words, `list` points to an array that holds, for each vector of `s_list`
in order, a pointer to live memory holding its bytes and then a NUL, and
then NULL.

The template does not take the other targets of this kind. The four
lists of `stream/` append to a talloc array as they walk, and run an
inner loop; `mp_match_lang` has three loops of its own (below).

**`add_len_bounds` on a slice of vectors** (`equiv/Equiv/Lemmas.lean`).
It added a length bound for every slice in scope with a lemma for byte
slices, and failed on the list's `Slice (Vec U8)`. It now tests the
element type and passes such a slice by. The two tests are nested `if`s:
a `←` in the condition of `if a && (← b)` runs before `a` is tested, on
every hypothesis, and `appArg!` then panics on one that is not an
application. Every try imports the module, so every theorem's key
changed, and the search tried everything again.

**Contracts as definitions** (`src/equiv/stated.rs`). A theorem whose C
side calls a function of the selection through a pointer takes, for each
such callee, its theorem's statement as a contract
(`contract_<callee>`). Lean needed more than 3 GB to elaborate such
binders where there were many (`stream_slice_open2`: 18 of its 42
contracts are such statements). Now each one is a definition,
`<theorem>.contract_<callee>`, in a module of the theorem's own,
`StreamEquiv/Stated/<theorem>.lean`, which the theorem imports; its
binder names the definition, and every tier's script unfolds the binder
first. The words of each contract are the same. 23 theorems of `stream/`
state such contracts, 144 in all; each has its module. The module of
`stream_slice_open2` builds in 3 seconds at 117 MB, and the theorem's
statement elaborates. The pass runs on the final goals: a chain's steps
restate a dispatcher's statement as written and replay its prelude, so
they keep the contracts inline. A module imports what its theorem does,
and the module of an open's frame (`Equiv/Open2.lean`) where a contract
names `Equiv.Opened`: `stream_slice_open2`'s own frame is `Rebuffered`,
and its contracts for the backends' `open2` name `Opened`. A theorem's
proved module, where a caller imports it as a callee's step, is compared
with the statement after the split (`proved_module`).

**Where `stream_slice_open2` stops.** Its statement now elaborates
(above), and the struct tier tries it. The try stops in 11.6 s, at
63,576 heartbeats, where a `simp` passes its cap of steps. Run alone,
the first `simp` of `equiv_struct` passes it too, even on the goal alone
(10 s, 0.26 GB): it unfolds the 615 definitions that the theorem
reaches. A callee's theorem is a step at its call where it has one
(`plan`, `src/equiv/sides/pointers.rs`): here, the 11 functions of the
backends that the stream's pointers may run. The rest is inlined, and
the C side reaches every stream type's `open` through
`stream_create_with_args`, which opens the inner stream.
`stream_create_with_args` has no theorem (C gives the stream back
through `struct stream **ret`, and the port returns it: "parameter lists
differ: C has 2, Rust has 1"), nor has `free_stream`
(`ptr<struct stream>` against `Option<Stream>`, "no template yet"), and
`parse_slice_range` is open (below). What it needs, and could be built:
theorems of those three as steps at their calls; for the first two, a
shape for a stream given back through a pointer and one for a stream
pointer that may be NULL, with the relation of a stream of any backend
(handoff, "The arguments of an open").

**`parse_slice_range`** calls `mp_split_proto`, whose `stream/` copy is
proved since the misc4 round. This search tried it with that proof in
place, and the struct tier did not take it as a step: `plan` gives
callees' theorems as steps only to a theorem whose relations name one of
the stream's function pointers. So the tier inlines `mp_split_proto`,
with `mp_is_url`'s loop under it, and `bstr_split_tok`, and a `simp`
passes its cap of steps (294,291 heartbeats, 34.6 s). What it needs, and
could be built: the theorems of direct callees as steps in any theorem,
at calls that hand a callee a local by address (`&proto_with_range`), as
the env and memory opens need (below).

**Where `stream_env_open2` and `stream_memory_open2` stop.** This
round's search stops where the lists round's did, with the same
heartbeats (unsolved goals: `stream_env_open2` at 482,997 in 38.1 s,
`stream_memory_open2` at 998,531 in 78.0 s): their relations name none
of the stream's function pointers, so `plan` gives them no callee's
theorem as a step, and the struct tier inlines every callee. The lists
round found what they need: their callees' theorems as steps at their
calls, in place of the callees' bodies. The `stream/` copies of their
callees are proved (`bstr0`, `bstr_eatstart0`, `bstrdup0`, `bstrdup`,
`stream_bstr_open2`, and `bstr_decode_hex` for `stream_memory_open2`;
`bstr_eatstart0` and `bstrdup0` at the transport tier, which carries
`misc/`'s theorem over to the stream crate's copy), so this round tried
that by hand: the struct tier's script of each theorem, with those
theorems as kept steps (`have h_bstr0 := @Equiv.StreamGen.bstr0`, and so
on, before `keep_rels`, as the generator writes a callee's step) and the
callees left out of the definitions `equiv_struct` unfolds. Both tries
stop at the first call, `bstr0(stream->url)`, unsolved: in 11 s at 0.27
GB (`stream_env_open2`) and in 14 s at 0.32 GB (`stream_memory_open2`).
The C side pushes its local `data` (16 bytes, its address is taken) and
calls `bstr0` inside the block of that local
(`StateT.run (bstr0 fuel url) {blocks := m.blocks.push ..}`), and
`local_assoc` (`Equiv/Locals.lean`) brings only the world's calls
(`Ext.*.call`) to the front of a local's block, so `callee_call` never
sees the call at the head of the goal. To repeat it: in `equiv/`, take
the theorem's try from `equiv/stream/open/Open.lean`, import the
callees' modules (`StreamEquiv.Proved.<callee>`), make the changes
above, and run `lake env lean FILE`.

Past that call, the theorems' premises name facts that the tier does not
hold as hypotheses, and `callee_call` takes a premise only from a
hypothesis, up to reducible unfolding (`premiseOf?`,
`Equiv/Dispatch.lean`). Read from the theorems, not tried:

* `bstr0` takes `IsCStr` of the URL in the memory with `data` pushed;
  the relation gives it in `m`.
* `bstr_eatstart0(&data, "env://")` takes `BstrIn` of `data` after the
  store of `bstr0`'s result (`BstrIn.store`, `Equiv/BstrRef.lean`,
  builds it, but only the loop tier's `bstr_arg` uses it), `IsCStr` of
  the literal, and `OtherBlock` of the local and the literal's block.
* The callees' frames are `UnchangedIn` (`bstr_eatstart0`) and `Grown`
  (`bstrdup0`, `bstrdup`), and `carry` takes facts across `Unchanged`
  only.
* `bstrdup0` and `bstrdup` take a length below `allocBound`. For
  `stream_env_open2`'s `bstrdup(stream, bstr0(val))` that is the length
  of `getenv`'s string, which no contract bounds: `Host.getenvWorld`
  says it is a C string in a block of the world.
* Where `getenv` returns NULL, `stream_env_open2` prints `data` with
  `%.*s`, and the model of `mp_msg` takes the pointer of a `%s` argument
  as a C string (`Host.ArgIs`), so the call needs `IsCStr` at
  `data.start`. The bytes of `data` end at the URL's NUL, but
  `bstr_eatstart0`'s theorem gives `BstrIn` of the new view and not
  where it lies. Stated with where the view lies, as the misc4 round
  states `bstr_lstrip` and `bstr_cut` again (`Equiv/ViewBlock.lean`), it
  would give it.
* `stream_memory_open2` copies a `bstr` through `args->special_arg`
  where it is set (`Special_stream_open_args`), and hands `&data` to
  `bstr_decode_hex`, whose theorem takes `BstrSlot` of it, `OtherView`,
  the length of `bstrdup`'s result below `allocBound`, and `ParentsIn`.

Each of these could be built; none is a fact about C or the port.

**Where the four list functions of `stream/` stop.** As in the lists
round, the loop tier does not try them ("no invariant template fits the
C loop: not tried: the loop templates take no callee given its emitted
definition or a contract, and the contract steps (libc contracts alone)
do not fit"), and the search's one try stops: at tier 1 for
`get_safe_protocols`, `get_unsafe_protocols` and `stream_get_proto_list`
(unsolved goals, 19.6 to 25.7 s), and at the struct tier for
`stream_has_proto` (unsolved goals, 26.0 s). The search template above
is the innermost step of what they need, not the template itself. Each
is a fact about the generator:

* `get_safe_protocols` runs three loops, one inside the other: over
  FFmpeg's protocols (the world's `strList`), over the static table
  `safe_protos` (a 2-D array: each row a name and its aliases, NULL at
  the end) until a row's first name is the protocol (`strcmp`, then
  `break` out of the table's loop), and over that row's names, each
  appended (`MP_TARRAY_APPEND`: `ta_get_size`, then
  `ta_calc_prealloc_elems`, `ta_xrealloc_size` under NULL where the
  array is full; `ta_xstrdup` under the array). Then a fourth loop over
  FFmpeg's demuxers appends `"sdp"` and `"udp"` where a demuxer is
  `sdp`, then the NULL, and it frees the two lists. The port walks
  FFmpeg's list with an index and calls `append_safe` (itself two loops)
  for each name, then `get_safe_protocols_loop1` for the demuxers. A
  proof needs an invariant of the outer walk that relates the talloc
  array built so far (`NewStrList` of the port's vector, the array's
  block grown under NULL) and the steps of one append, and the walk of
  the static table as a step of one pass, by its theorem: a function of
  three loops at the tier that takes one.
* `get_unsafe_protocols` calls `get_safe_protocols`, which has no
  theorem, then walks FFmpeg's list against the safe list.
* `stream_get_proto_list` walks the static `stream_list` (14 pointers),
  and for each stream type calls its `get_protocols` through a pointer
  (`get_safe_protocols` or `get_unsafe_protocols`, open) or reads its
  static `protocols`, walks that list and appends each name, then frees
  the list a call returned.
* `stream_has_proto` walks the same lists with `strcmp` against its
  argument and returns at the first match; it stops at the same callees.
  Its outer walk is over 14 constant entries, so it could run whole, and
  the inner walk of a static list too; the walk of the list a
  `get_protocols` returns is the search above, inside a function rather
  than a function of its own.

**Where `mp_match_lang` stops** (`misc/`). The template above does not
take it ("no invariant template fits the C loop: not tried: the loop
templates take no callee given its emitted definition or a contract"),
and the search's one try, at tier 2m, stops at the C side's first loop
(`forIn`, 214,216 heartbeats, 18.0 s). It has three loops of its own:
the split of `lang` into parts with `bstr_split`, each appended to a
talloc array of `struct bstr` under a context it made (`talloc_new`,
`MP_TARRAY_APPEND`); the walk of `langs`, a `StrList`; and inside it the
split of each entry, with a `continue` and two `break`s, scoring each
part against the parts of `lang` with `canonicalize` and `bstrcasecmp`.
It frees the context at the end. `bstr_split` is proved since the misc4
round; `canonicalize` is not (a `bsearch` over the static table
`langmap`, "Status after the misc4 round"). What it needs, and could be
built: `canonicalize`'s theorem; a relation for a talloc array of
`struct bstr` against the port's vector of slices; and a template for
nested loops, where this round's takes one.

**Where `mp_tags_set_bstr` stops.** It is `common/tags.c`'s, outside
both selections, so its callers (`mp_parse_icy_metadata` and, through
it, `mp_icy_get_metadata`; `stream_lavf.c`'s `read_icy`) need a contract
for it. It writes `struct mp_tags` (`char **keys`, `char **values`,
`int num_keys`): it looks the key up with `bstrcasecmp0`, and either
replaces that value's C string (freeing the old one) or grows both
arrays with `MP_RESIZE_ARRAY` and appends two `bstrto0` copies under the
struct. A contract needs a relation for a counted list of C strings
(`num_keys` places, no NULL at the end, each string a talloc child of
the struct) against `MpTags`'s vectors of byte vectors; the lists
round's `StrList` is the NULL-terminated kind. Not built. With it, the
callers would still stop at other callees: `mp_parse_icy_metadata` calls
`bstr_split_tok` and `mp_get_config_group` beside the outside world (no
contract), and `mp_charset_guess` and `mp_iconv_to_utf8`, which take a
`struct mp_log` (no template); `read_icy` calls `av_opt_get` and
`av_free` (FFmpeg's allocations, which the model's memory does not
hold). `header_to_utf8` has no caller in the emitted C; its own
parameter lists differ (C 4, Rust 3).

**Where `parse_line` and `mp_url_escape` stop.** `parse_line` takes
`char **ptr`, a cursor (which has a relation), and `char *cols[7]`,
which it fills with pointers into the line: `cols[0]` is the start, and
each next one is just past a tab. The port fills a `[usize; 7]` of
offsets. A relation would say, of the memory after the call, that each
`cols[i]` the C side wrote is the line's start plus the port's `i`-th
offset. It also has two nested loops (the columns, and within each the
scan for a byte below 32). Not built. `mp_url_escape` takes `ok`, a C
string or NULL, against `Option<&[u8]>`. The relation can be written
from existing definitions,
`Equiv.OrNull Equiv.IsNull (Equiv.IsCStr m) ok s_ok`, with the bytes
free of NUL as `IsCStr` says. The shape code (`src/equiv/shape.rs`) has
no argument of that kind: each place that treats a C string argument
(its length bound, its apartness from the result, its frame) needs the
`Option` case. Not built. With it, the theorem would be stated and stop
at its loop: it writes the escaped bytes through a cursor into a buffer
of `3 * strlen(url) + 1` bytes it allocated, with `strchr` on two
strings for each byte, which no loop template of the allocation tier
takes.

**Checks.**

* The round's search ran once, on this branch after the merges of the
  misc4 round and of main's misc5 round (10823d2; the commits after it
  change the docs, move code of the generator between files, and rename
  a hypothesis, below): `misc/` and then `stream/`, each twice, so that
  a callee the first run proved is a step of its callers in the second
  (`--prove`, `--jobs 1`, under the watchdog). The changes to
  `Equiv/Lemmas.lean` and `Equiv/LoopTactic.lean` enter every theorem's
  key, so the first runs searched all 92 and all 111 theorems again. The
  second runs changed no proof. The hygiene gate's spell check then
  flagged the name of a hypothesis in `Equiv/StrListLoop.lean` (now
  `h_ge`); the round built that module and the modules that import it
  again, one at a time, and ran the `misc/` search a third time, which
  took 90 outcomes from the cache and proved again, with the same
  heartbeats, the two theorems that import it. Against the outputs of both rounds it
  merged (the misc4 round's, 8eb353f, and main's, 6c99722), `misc/`
  proves `bstr_find_in_list0` and `bstr_in_list0` besides, and no
  theorem proved in either is open now.
* Before the search, every module the package's roots import, built one
  at a time under the watchdog, in the order of their imports: the
  proofs of all 150 proof modules hold with the changed library and both
  merges. After it, the 4 modules that changed, built the same way, then
  `lake build` of the whole package (4329 jobs, nothing left to build).
  Each of the 152 proof modules ends with `#print axioms` of its theorem
  under `#guard_msgs`, which gives `propext`, `Classical.choice` and
  `Quot.sound`. No Lean file of the library or of the outputs uses
  `sorry`, `admit`, `native_decide`, `bv_decide` or `axiom` outside a
  comment.
* A scratch file that imports every module of `Equiv/`, `Equiv`, the 23
  modules of stated contracts, `StreamEquiv.Structs`,
  `StreamEquiv.Strings` and `StreamEquiv.Proved` elaborates, before the
  search and after it, so the round's new modules
  (`Equiv/StrListLoop.lean`, `StreamEquiv/Stated/`) and the merged
  rounds' (`Equiv/LocalCStr.lean`, `Equiv/ViewBlock.lean`,
  `Equiv/Printf.lean`) declare no name twice.
* The tries by hand above (the env and memory opens with their callees'
  theorems, the first `simp` of `stream_slice_open2`'s try) ran after
  the build, each as one Lean process under the watchdog.
* `./gates code` passes: format, lint, doc, tests (with the two pilot
  tests that compare the committed outputs with what the generator
  writes, run again on the final outputs), coverage (about 96.9% of
  lines and 97.1% of functions), cognitive complexity and file length,
  with the tests on one thread (`RUST_TEST_THREADS=1`): on four, the
  timing test `many_calls_do_not_make_the_model_quadratic` took 10.8 s
  beside the coverage run and other rounds' Lean processes. It failed at
  first on two counts, both fixed. The merges took `src/equiv/calls.rs`
  and `src/equiv/sides.rs` past the file-length gate's 1000 effective
  lines (1003 and 1008), so the search's loop rule (`Count`) moved,
  unchanged, to `src/equiv/calls/count.rs`, and the list search's
  script to `src/equiv/sides/strlist.rs`; and a doc link this round
  wrote did not resolve. `./gates hygiene` passes but for the link
  check, whose only errors are 8 links to github.com that answer 403
  from this machine. It failed at first on the spelling above and on a
  double blank line that the merge of the docs left.
* Once, before the merges, the round ran more than one Lean process at a
  time. `achates equiv --only stream_slice_open2 --prove` built the
  imports of every goal with `lake build`, which builds in parallel, and
  up to four Lean processes ran for 10 minutes (the largest at 1.77 GB,
  under the watchdog). The round stopped them by the process ids it had
  recorded, and from then on built every module one at a time before a
  try (handoff, "Traps met"). Two of the passes of that build were
  stopped the same way when main moved, so that the merges came first.

**Costs.** The `misc/` search took 75 minutes (its peak 2.85 GB), and
its second run 27 seconds, all from the cache. The `stream/` search took
97 minutes, and its second run 11: it took 109 outcomes from the cache
and tried `ring_copy` and `stream_seek_unbuffered` again, whose tries
the watchdog stopped in both runs, at 3.01 to 3.08 GB, as in the misc4
and integ2 rounds. Building every module one at a time before the search
took three passes, because main moved twice: the last, after both
merges, built 166 modules in 105 minutes (5,986 s of builds: 4 of the
library, 136 proof modules, the 23 modules of stated contracts and 3
roots). After the search, the 4 modules that changed (the two new
proofs, `Equiv.Proved` and `Equiv`) took 3.5 minutes, and the same with
`Equiv/StrListLoop.lean` after the spelling fix; the third `misc/` run
took 3.4 minutes. The heaviest
builds stay under the watchdog's 3 GB: `mp_split_proto` at 2.90 GB,
`stream_rebase_position` at 2.89 GB and `stream_drop_buffers` at 2.79
GB.

## Status after the misc5 round: 79 of 92 proved

This round, misc5 (`equiv-misc5`, from 96e766a, with the lists round,
150318e, merged before its search), worked on `bstr_xappend_asprintf`
and `bstr_xappend_vasprintf`, then `write_json_str`, then `json.c`'s
writers (`json_write`, `json_write_pretty`, `json_append_str`). It
states and proves the two printf functions of `misc/`, through a
template of their own, a clause of `vsnprintf`'s contract on the
`va_list`s, and a hypothesis on the port's printf engine, each checked
by a program that catches a planted bug. The port is unchanged.
`write_json_str` and the three writers stay open; where each stops is
below. No theorem proved at the lists round is lost, and no proof
depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`.

| Selection | Lists round (150318e) | Now |
| --- | ---: | ---: |
| `misc/` | 77 of 90 | 79 of 92 |
| `stream/` | 68 of 111 | 68 of 111 |

| Proved | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `bstr_xappend_vasprintf` | loop (the template's script) | 311 | 2.2 |
| `bstr_xappend_asprintf` | loop (the template's script) | 316 | 2.3 |

The search took 89 of `misc/`'s 92 theorems and 108 of `stream/`'s 111
from the cache, and tried the rest: the two new statements,
`write_json_str`, whose statement has a new binder (below), and the
three `stream/` theorems whose last tries the watchdog had stopped in
the lists round (`ring_copy`, `stream_seek_unbuffered`,
`stream_slice_open2`). It stopped them again, at 3.0, 3.0 and 3.3 GB.

**The two functions.** `bstr_xappend_vasprintf(talloc_ctx, s, fmt, ap)`
formats with `vsnprintf` into the spare room of the `struct bstr` at
`s`, through a copy of its `va_list` (`va_copy`, then `va_end`), and
where the text does not fit, grows the buffer with `resize_append` and
formats again through the list it was given; it returns the count, or
`vsnprintf`'s -1 where that fails. `bstr_xappend_asprintf(talloc_ctx,
s, fmt, ...)` starts a `va_list` on its own arguments and calls it. The port's two functions take the
arguments as one slice of `PrintfArg` and return `Result<i32,
PrintfError>` with the vector. Before this round neither was stated:
the parameter lists differ (C has a `va_list`, or none for `...`).

**What the statements say** (`src/equiv/printf.rs`). The argument
template binds a `va_list` `ap` to the C side's argument list `va_ap :
List VArg` and to the port's slice `s_ap`, with `VaHolds m ap va_ap`
(the list's next arguments are `va_ap`) and `ArgsAre k m va_ap
s_ap.val` (each one is the port's, by the contract's `ArgIs`: an `int`
as `Int`, a `long` as `Long`, a `double` as its bits, a C string as its
bytes). For `...`, the emitted function's `List VArg` is the argument,
with `ArgsAre`. The result template relates the C `int` to the port's
`Result<i32, PrintfError>` (`Equiv.PrintfRes`): the count where the
port returns one, and -1 where it returns an error. The buffer is
related as `bstr_xappend`'s: `TaBstr` before and after, `TaGrown`,
`TaFits` and `TaFresh`. The other hypotheses are those of a talloc
`bstr` (`h_s_fits`, `h_s_short`, `h_s_room`, `h_s_heap`), that the
format is a C string, that the C strings among the arguments are in
other blocks than the `struct bstr` and its buffer (`ArgsApart`, as
Rust's borrows make the `&mut Vec<u8>` and the `&[u8]`s), and the two
below.

**The proof** (`equiv/Equiv/Printf.lean`, `src/equiv/sides/printf.rs`).
`vasprintf_template` and `asprintf_template` are proved once, over the
C bodies with their callees taken as parameters (`vasprintfC`,
`asprintfC`, `resizeC`) and the port's (`vasprintfR`). They step the
model's `va_list` operations (`VaList.enter`, `start`, `copy`,
`passing`, `end`), the two calls of `vsnprintf` through its contract,
and `resize_append` with the allocation tier's steps; the frame's
`TaGrown` is carried through the locals. The generated script names
the emitted functions and the static objects `resize_append` reads,
shows the emitted bodies are the template's (`rfl`, and a case split of
the port's `?`), and applies `vasprintf_equal` or `asprintf_equal`.
The search tries it at the loop tier, as the other templates.

**A clause of `vsnprintf`'s contract: `Contract.vaKept`**
(`equiv/Equiv/Printf.lean`). In plain words: where libc's `vsnprintf`
returns, the arguments of every variadic call are still there; every
`va_list` but the one it was handed is as it was; and that one, though
its position may have moved, keeps its owner and is not ended. The C
function goes on to `va_end` its copy and to read the other one, so
the proof needs this; the contract said nothing of the `va_list`s. It
is a binder of every theorem that assumes `vsnprintf`'s contract
(`contract_vsnprintf_va`, `src/equiv/links_clause.rs`). It is defined beside the
template, not in `Equiv/Contracts.lean`: that module is in every
theorem's cache key, and a statement that names the clause imports
`Equiv.Printf` (`sides/modules.rs`). Checked by
`docs/research/contract-check/vsnprintf_va_check.c`: an outer variadic
call with a `va_list` of its own live calls an inner one, which copies
its list twice and hands one copy to glibc's `vsnprintf` with a random
format (integer, floating and string conversions, flags, widths and
precisions, with `*`) over 16 integer and 8 `double` slots. It checks
that the original list and the other copy keep their 24 bytes, and
that reading all the arguments through them, and through the outer
list, still gives the values passed. With glibc 2.39: "vsnprintf
va_lists: 1000000 calls, 0 changed". With `-DPLANT`, the inner call
hands `vsnprintf` its original list: "1000000 calls, 1555914 changed",
exit 1.

**A hypothesis: the port models the call's format and arguments**
(`h_ap_modelled`, `h_args_modelled`). In plain words: the port's
`cprintf::vsnprintf` formats the format with the arguments, or fails
where glibc fails (`Failed`); it refuses no conversion as one it does
not model (`Unsupported`) and no argument as of another kind than its
conversion reads (`BadArgument`). The contract of `vsnprintf` relates
glibc to the port only where the port returns the text or `Failed`;
where the port refuses a call, C still formats it, so without the
hypothesis the statements are false. A caller discharges it for its own
format. `docs/research/contract-check/vsnprintf_modelled_check.rs`
checks it at every call of the two functions in `misc/` and `stream/`:
seven calls, each listed with its file, line and text (the check fails
where mpv's source differs, or where a call it does not list appears),
each run with 100,000 random argument lists of the C types it passes,
promoted, through the port's `vsnprintf`: "vsnprintf modelled: 7
calls, 700000 argument lists, 0 refused (0 failed as glibc fails)".
Built with `--cfg plant`, it adds a call that reads a wide character
(`%lc`), which the port does not model, and exits 1: "100000 refused".

**`stream/`'s copies are not paired: a fact about the port.** The port's
`stream` crate never calls `bstr_xappend_asprintf` or
`bstr_xappend_vasprintf`: `network.rs` formats the two lines that
`stream/network.c` formats with it itself (lines 162 and 244). So
Charon leaves the two out of the stream's translation
(`pilot/stream-lean/translate.sh` keeps the printf engine out of it on
purpose), and the summary says "not matched: no
`rmpv_stream.rmpv_misc.bstr.bstr_xappend_asprintf` in the Aeneas
output". Its C copies have no Rust function to be equal to. `vsnprintf`'s
contract is not offered to `stream/` for the same reason
(`Linker::with_rust`).

**Where `write_json_str` stops.** Its statement now has the binder
`contract_vsnprintf_va` (and imports `Equiv.Printf`); its one try, at
the allocation tier, stops where it did: `simp` makes no progress, after 1,549,178 of 4M heartbeats (73.9 s). Three things are
missing, none of them a fact that stops a proof:

* The port does not call `bstr_xappend_asprintf`. Where C appends
  `"\\%c"` with the escape letter, or `"\\u%04x"` with the byte, the port
  appends `\` and the letter, or `\u00` and two hex digits, with
  `bstr_xappend` (`json.rs`, lines 304 to 322). So the C call has no
  port call to pair with, and a proof needs lemmas about the port: its
  `cprintf::vsnprintf` gives these bytes for these formats: `"\\%c"`
  for the five letters of `special_escape`, and `"\\u%04x"` for the
  other bytes from 1 to 31 (the scan stops only at a byte below 32, at
  `"` and at `\`). They are about Aeneas's translation of the printf
  engine on fixed formats; none is written.
* No loop template takes it. It has two loops: a scan for the next byte
  to escape, inside a `while (1)` that breaks at the NUL. The loop
  templates take one loop that counts (`ta_count`, as `add_indent`),
  and a statement with contract binders gets none of them
  (`sides.rs`, `LINKED_LOOP`): a callee theorem that assumes a contract
  is not yet a step of a loop.
* Each pass appends a view into `str` after the buffer may have grown:
  `TaApart` of `str`'s block and the new buffer, from `TaApartPtr` at
  the start and `TaFresh` of each call. No lemma carries it yet.

**Where `json_write`, `json_write_pretty` and `json_append_str` stop.**
They are not stated: "argument `ptr<ptr<char:i8>>` ↔ `alloc.vec.Vec
Std.U8`". Each is `json_append` on a `bstr` made from `*dst`, with the
start written back. A relation for `char **dst` (a pointer to a C
string in a talloc block, which the call may move, against the port's
`Vec<u8>`, which the port first truncates at its first NUL) would state
them, but no proof could follow: `json_append` has no theorem ("a tagged
tree argument (`Rel_mpv_node`), which only the comparison template
takes"). `json_append` recurses over the tree, calls `write_json_str`
(open) for a string when `indent` is not 0, and calls
`bstr_xappend_asprintf` with `"%" PRId64` and `"%s%f%s"` where the port
appends `format_d` and `format_f` (`cfloat.rs`) itself. As for
`write_json_str`, that needs lemmas about the port: its printf engine's
`%ld` gives `format_d`'s bytes, and its `%f` gives `format_f`'s (both
come to `cfloat::fixed_text` for a finite `double`, so this one is
about the sign, `inf` and `nan`, not two algorithms). Its `double` case
also tests `isfinite` on the C model's `double`, a Lean `Float`, of which
Lean proves nothing (`lean/Achates/Float.lean`): as the comparisons'
do, its statement would leave out trees that hold a `double`, unless
the model gives `double`s facts. With those, the
order of work is: `write_json_str` (above), then `json_append` by
induction over the tree's depth (the trees round's `Rel_mpv_node` and
its induction, with an appending step for each node), then the relation
of `char **dst` and the three writers. This round wrote none of these.

**What was checked, and how.**

* Both searches, `achates equiv --prove --jobs 1` with the Makefile's
  selections, each one Lean process under a watchdog that stops it past
  3 GB of anonymous memory: `misc/` in 103 s, `stream/` in 572 s.
  The searches started before the misc4 round was merged (`equiv-m4m`),
  so this round's outputs are from its own base, 150318e.
* Every proof module builds: the 79 of `misc/` and the 68 of `stream/`,
  one at a time under the watchdog, and `Equiv.Proved` and
  `StreamEquiv.Proved`, which import them. Each module checks with
  `#guard_msgs` that its theorem depends on `propext`,
  `Classical.choice` and `Quot.sound` alone. Before the search, 142 of
  the 145 proof modules had to be built (they import modules the lists
  round changed): 89 minutes one at a time, the heaviest
  `stream_rebase_position` at 2.92 GB, `mp_split_proto` at 2.89 GB and
  `stream_drop_buffers` at 2.80 GB.
* The two statements, as the generator writes them, were first proved
  in a scratch file with the template's script, and `#print axioms`
  gave the three axioms. `Equiv/Printf.lean` builds in about 30 s.
* The two new checkers, built and run, each with its planted bug: each
  prints what the top of its file says. `vsnprintf_modelled_check.rs`
  was also run on a copy of mpv's tree with a call of the pair added
  to `stream/cookies.c`, and with the format of `hash.c`'s call
  changed: it names both and exits 1.
* The unit tests of the new code: the argument and result templates
  (`shape_tests.rs`, `printf.rs`), the variadic parameter of an emitted
  function (`lean.rs`), the contract's clause as a binder of its own
  (`links_tests.rs`), and the script (`sides/printf_tests.rs`, on the
  emitted C and the port's Lean of the two functions,
  `testdata/printf_c.lean` and `printf_rust.lean`).
* `./gates code` passes, with `RUST_TEST_THREADS=1`: format, lint, doc,
  the tests, coverage (96.9% of lines, 97.1% of functions), cognitive
  and file-length. The pilot tests compare the committed outputs with
  what the generator writes, and now expect 92 and 111 statements.
  `./gates hygiene` passes but for the link check, whose only errors are
  github.com's 403s. The first runs found a function past 100 lines, two
  past the cognitive limit, two files past 1000 lines and two names the
  spell check reads as typos; each was split or renamed, not allowed.

## Status after the misc4 round: 79 of 87 proved

This round, misc4 (`equiv-misc4`, from 54fc242, with the integ2 round
(96e766a) merged before its search), takes `misc/`'s open theorems in
the order of its brief. `bstrtoll` and `bstr_split` close, and so does
`stream/`'s copy of `mp_split_proto`. No theorem that the integ2 round
proved is lost.

| Selection | Integ2 round | Now |
| --- | ---: | ---: |
| `misc/` | 77 of 87 | 79 of 87 |
| `stream/` | 68 of 106 | 69 of 106 |

The round changes `strtoll`'s contract, so that a base the function does
not take writes nothing, and its checker now catches a libc that writes
`*endptr` for such a base. It adds the steps for a C string in a
function's own array (`Equiv/LocalCStr.lean`), a leaf that shows where a
loop callee's view lies (`Equiv/ViewBlock.lean`), and a loop rule that
leaves the fuel bound open for the calls after the loop (`ev_loop`,
`Equiv/LoopTactic.lean`). It adds no hypothesis. The port is unchanged.
The other targets stay open; the table "Open, and why" below gives where
each stops and what blocks it. None of them is a "cannot": each stops at
a template or a step that achates does not have yet.

**What closed.** The heartbeats and seconds are those of the round's
search of each selection (`--prove`, `--jobs 1`); the peak memory is
that of the search of each theorem alone (`--only`):

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `bstrtoll` | loop | 852,385, its file's sum (3M each) | 59.8 | 0.61 GB |
| `bstr_split` | loop | 965,624, its file's sum (3M each) | 73.5 | 0.69 GB |
| `stream/`'s `mp_split_proto` | loop | 2,608,666, its file's sum (3M each) | 158.6 | 1.44 GB |

`bstrtoll`'s file proves three theorems: `bstr_lstrip`'s, stated again
with where its view lies (370,744 heartbeats), `bstr_cut`'s (199,773),
and its own (270,819). `stream/`'s `mp_split_proto` file proves the
theorems of its callees again as it states them: `mp_is_url`'s takes
2,077,389 heartbeats, `bstr_split_tok`'s 310,136, and its own about
180,000. `bstr_split`'s file proves `bstr_cut`'s and `bstr_splice`'s
theorems stated again with where their views lie (200,355 and 319,031
heartbeats in a second run of the file), `bstrcspn`'s (133,184), and
its own (302,608). `#print axioms` of each proof gives `propext`,
`Classical.choice` and `Quot.sound`.

**What changed.**

* **`strtoll`'s contract for a base it does not take**
  (`equiv/Equiv/Contracts.lean`, `Equiv.Contract.strtoll`). C11
  (7.22.1.4) defines the conversion only for a base of 0 or 2 to 36.
  For another base, glibc returns 0 and sets `errno` to `EINVAL` before
  it reads the string or writes `*endptr`. The contract gave the pointer
  stored at `*endptr` only for a base the function takes (`BaseOk`), and
  for another base it let the call write any 8 bytes at `endptr`. Now,
  for another base, it says that no byte of memory changes
  (`Unchanged m m'`). It still says that the call writes no byte outside
  the 8 bytes at `endptr`, and it does not model `errno`. A caller that reads `endptr` after a
  call with a bad base, as `bstrtoll` does (`endptr - buf`), reads its
  local as it was before the call: in `bstrtoll` that local was never
  written, so the C side's read is undefined, and the theorem says
  nothing there. The checker (`docs/research/contract-check/strtoll_check.c`)
  now also tests, for each bad base, that `*endptr` keeps the value it
  had before the call: 1,635,647 cases agree in each of the `C` and
  `C.UTF-8` locales. A planted libc that stores `nptr` at `*endptr` for
  a bad base (`-DPLANT_END`) differs on 503,276 cases in each locale,
  and the older plant (`-DPLANT`) on 42.
* **A C string in a function's own array**
  (`equiv/Equiv/LocalCStr.lean`). `bstrtoll` copies at most 50 bytes of
  its view into its local `char buf[51]` (`memcpy`), stores a 0 after
  them, passes `buf` and the address of its local `endptr` to `strtoll`,
  and cuts its view at `endptr - buf`. The steps, each a case of the
  slot run's step or leaf:
  * `memcpy_under` takes a `memcpy` from a region of a caller's block
    into a block that the function pushed. The region's block was there
    before the function pushed its locals, so the copy into a local
    leaves it as it was (`lt_pushed`, `u_memcpy_region`).
  * `cstr_arg` shows that the local holds a C string (`IsCStr`): the
    bytes copied, up to their first 0, then a 0 (`isCStr_local`,
    `cstr_bytes`).
  * `contract_arg` shows that the 8 bytes of the local `endptr` can be
    written at the call.
  * `strtoll_facts` splits on whether the base is one that `strtoll`
    takes. For such a base, it reads back the pointer stored at
    `endptr` (`load_of_field`). For another base, the memory is the
    memory before the call.
  * `diff_local` takes the difference of two pointers into the local
    array. The difference is the count of bytes that `strtoll` read,
    and as an `int` it is the port's count (`i32_toS_count`).
  * 8 bytes of a local that the function never wrote decode to no
    pointer, and a read of them is undefined (`decode_undef8`,
    `get_undef8`).
  * The slot leaves take a `bstr` stored through `rest` whose view lies
    in the block of `str`, through two callees: `bstr_lstrip` and then
    `bstr_cut` (`sameBlock_trans`).
* **A loop callee's view lies in the block of its argument**
  (`equiv/Equiv/ViewBlock.lean`). Where a callee's theorem is stated
  again with where its view lies (`SameBlock [str] r`), its file proved
  it with the callee's loop template, whose leaf left the `SameBlock`
  unproved. This was the misc3 round's stop for `bstrtoll` and
  `mp_parse_escape`. `view_block_leaf` proves the loop's leaf, then the
  `SameBlock` of each result the run returns (`agree_and_block`). The
  generator adds it after a loop rule where the restated theorem has a
  view and a `bstr` (`src/equiv/blocks.rs`, `with_block`).
* **The generator** (`src/equiv/calls.rs`, `src/equiv/sides.rs`,
  `src/equiv/sides/modules.rs`). A slot run whose callees take a
  contract leaves the contract's fuel as goals, and its leaves now close
  them (`contract_fuel`). A theorem whose run takes `strtoll`'s contract
  and a `bstr` slot imports `Equiv.LocalCStr`, and the module's text
  enters its key.
* **`stream/`'s copy of `mp_split_proto`** (`src/equiv/carry.rs`,
  `src/equiv/blocks.rs`, `src/equiv/sides/linked.rs`,
  `equiv/Equiv/LoopTactic.lean`). The copy calls `misc/`'s
  `bstr_split_tok` through an instance binder given its emitted
  definition (`Ext.bstr_split_tok.call`), and `misc/`'s proof of its own
  copy did not carry over, for three reasons:
  * The statement had no bound on `path`. `misc/`'s theorem of
    `bstr_split_tok` holds for a `str` shorter than 2^31 bytes, and the
    generator gave a callee's bound to its caller only for a call by
    name. `carry_linked` reads the bound from the first selection's
    proved theorem. The statement now has `h_path_short`, as `misc/`'s
    copy has.
  * The callee's theorem was not stated for the local `&r` that the
    caller hands it. `at_linked_calls` does for a call through a binder
    what `at_calls` does for a call by name, so the file imports
    `Equiv.LocalSlot`, whose steps give the local's facts at the call.
  * `ev_call` keeps the fuel bound open after a callee with a loop
    (`ev_bind_mono`) only where another call with a loop follows, and it
    looked for one only under the callee's root. The callee of the first
    selection is under another root (`Misc`, not `Stream`). `ev_call` now
    also takes a C function of another root (`isCFun`: it takes the fuel
    and runs in the C model's monad).
* **A counting scan before calls with loops** (`bstr_split`;
  `src/equiv/loops.rs`, `scan_rule`; `src/equiv/calls.rs`,
  `scan_steps`; `equiv/Equiv/LoopTactic.lean`, `ev_loop`;
  `equiv/Equiv/FuelMono.lean`, `ev_bind_loop`). `bstr_split` counts the
  leading bytes of `str` that the C string `sep` holds, as `bstrspn`
  does, then calls `bstr_cut`, `bstrcspn` (a loop), `bstr_cut` again
  for the store through `rest`, and `bstr_splice`. Its statement has a
  slot (`rest`), and a statement with a slot got only the callee steps,
  the slot loop and the fill loop. Three changes close it:
  * `scan_rule` checks the loop as the counting template does (the copy
    of `str` never written, a counter from 0 that each pass adds 1 to,
    the port's loop on the same counter from 0) and writes the rule for
    `ev_loop`. That tactic runs the loop rule under the fuel bound and
    leaves the bound open (`ev_bind_loop`, which `ev_bind_mono` proves),
    because `bstrcspn`, called after the loop, has a loop of its own.
    `loop_pass` is the loop rule's step, which `loop_rule` and `ev_loop`
    now share.
  * The invariant names the bytes of the copy of `str` as the bytes of
    `str` itself (`str.bytes`), not as some 16 bytes that hold its
    pointer and length. The views that `bstr_cut` and `bstr_splice` make
    of the copy after the loop then lie in the block of `str`
    (`SameBlock`), which the leaf needs for the `bstr` stored through
    `rest` (`BstrIn`).
  * `scan_steps` writes the script: the loop rule first, then the steps
    of the calls and of the store through `rest`, then the slot leaves.
    `pushed_lt_facts` (`Equiv/LocalCStr.lean`) moves the store through
    `rest` below the function's two locals, so that the leaf sees the
    caller's block written once. `Equiv/Measure.lean`'s
    `more_block_facts` does the same, but importing that module adds
    its leaf cases, and with them the leaf ran out of 4M heartbeats.
* **`--only` builds what the named theorems import** (`src/equiv/mod.rs`,
  `src/equiv/prove.rs`). It built the imports of every theorem, so a
  search of one theorem of `stream/` first built all of
  `StreamEquiv/Proved/`, with Lake building two modules at a time.

**Open, and why.** The brief's other targets, in its order, where the
round's search left them:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `mp_parse_escape` | The loop tier: out of heartbeats at `whnf`; 6,004,921 heartbeats over its file (3M each), 326.4 s (1.19 GB alone) | The size of the C term. In a scratch run with the callees' proofs left out, the first 12 steps of the slot run take 1,160,797 heartbeats, and they stop at the fourth of the C side's seven locals (`Mem.alloca`). The run needs about 60 steps, and each step works on the whole program left: a `switch` of 11 arms (`for _ in Once.mk`), each arm under the same chain of 10 tests of the case index, and three escapes that each append local bytes (`bstr_xappend`), splice (`bstr_splice`), parse a number into the local `num` with `bstrtoll`, and join a surrogate pair for `mp_append_utf8_bstr`. What would close it: a step that takes a `switch` as one split on the index, so that each arm runs with its own code only, and `bstrtoll`'s theorem, proved now, as the step at each of its three calls |
| `mp_append_escaped_string` | The allocation tier: `simp` made no progress; 3,971,817 of 4M, 129.6 s | Its loop is in its callee `mp_append_escaped_string_noalloc`, which the port has no function for: the port writes that loop inline. No loop template of the allocation tier takes a callee given its emitted definition, and the loop calls `mp_parse_escape`, open above, at each backslash, then `bstr_cut`, `bstr_splice` and `bstr_xappend` |
| `mp_dirname` | The loop tier: the script leaves the C side's call of `mp_basename` ("The main goal is .."); 738,334 of 3M, 56.8 s | First, the port calls `bstr0(path)` before `mp_basename`, and the C side does not: a step for a call on one side only, which turns `bstr0` of `path` into its content (`Loop.cnt`) and gives the port's slice as a region of `path`. Second, `mp_basename`'s theorem gives `CTail p s r y`: `r` lies `k` bytes after `p`, and `y` is the content without its first `k` bytes, with no bound on `k`. C's length is `mp_basename(path) - path`, that is `k`, and the port's is `path.len - basename.len`. They are equal only if `k` is at most the content's length. So `CTail` needs that bound, and so does `TailFrom` (`Equiv/Views.lean`), which the theorems of `mp_basename_bstr`, `mp_get_ext`, `mp_strip_ext` and `split_ext` give, and each of those proofs must show it. Then the store of the length into the local `ret`, the test `len == 0`, the static `"."`, and the leaf of a `bstr` built in a local |
| `bstr_sanitize_utf8_latin1` | The allocation tier, at the first store into its locals (`Mem.storeBytes`), before the loop; 110,261 of 4M, 9.2 s | A loop template for a loop that grows a local talloc `bstr` (`new`) through callees (`bstr_xappend`, `mp_append_utf8_bstr`) and moves the local `left` through `bstr_decode_utf8`, against the port's loop over `(new, replaced, first_ok)`. The three callees have theorems |
| `bstr_validate_utf8` | Tier 2, at the C side's loop (`forIn`); 12,131 of 4M, 2.6 s | Two loops of its own, one inside the other: the outer one calls `bstr_decode_utf8` with the address of the local `s`; where that fails, the inner one checks the bytes of a cut sequence, and the function returns from inside both. The port puts the inner loop in a function of its own (`validate_cutoff`). Each loop template takes one loop of the function's own |
| `mp_mkdirp` | The struct tier, unsolved goals at the C side's inlined call of `mp_path_exists`; 17,027 of 4M, 3.2 s | The call of `stat` sits under a `map` inside a `bind`, which neither `local_assoc` nor `local_map` takes. Past it, its loop writes into a copy it allocated (`talloc_strdup` with no parent) and calls `strchr` and the world's `mkdir` on each turn. The struct tier has no loop rule |
| `canonicalize` | Tier 2, at `UInt.div` in the C side's `bsearch`; 76,899 of 4M, 6.1 s | `bsearch` over the static table `langmap`, with `lang_compare` as its callback: no loop template takes a bisection, and no relation covers a static table of structs |

The eighth open `misc/` theorem, `write_json_str`, is one of the JSON
writers the brief leaves; no fix of this round reaches it. It stops at
the allocation tier as before (`simp` made no progress; 1,547,575 of
4M, 75.5 s).

**Checks.**

* The round's search ran once, on this branch after the merge of the
  integ2 round (2ae107b): `misc/` and then `stream/`, each twice, so
  that a callee the first run proved is a step of its callers in the
  second (`--prove`, `--jobs 1`, under the watchdog). The library changes
  (`Equiv/Contracts.lean`, `Equiv/LoopTactic.lean`,
  `Equiv/FuelMono.lean`) enter every theorem's key, so the first runs
  searched all 87 and all 106 theorems again. Against the integ2
  round's outputs, `misc/` proves `bstrtoll` and `bstr_split` besides,
  `stream/` its copy of `mp_split_proto`, and no theorem proved there is
  open now.
* Before the search, every module the package's roots import, built one
  at a time under the watchdog: the proofs of all 145 proof modules hold
  with the changed library. After it, the 9 modules that changed, built
  the same way, then `lake build` of the whole package (4267 jobs,
  nothing left to build). Each of the 148 proof modules ends with
  `#print axioms` of its theorem under `#guard_msgs`, which gives
  `propext`, `Classical.choice` and `Quot.sound`. No Lean file of the
  library or of the outputs uses `sorry`, `admit`, `native_decide`,
  `bv_decide` or `axiom` outside a comment or a string.
* A scratch file that imports every module of `Equiv/`, `Equiv`,
  `StreamEquiv.Structs`, `StreamEquiv.Strings` and `StreamEquiv.Proved`
  elaborates, so the two new modules declare no name that another
  declares.
* `./gates code` passes on the regenerated outputs: format, lint, doc,
  tests (with the two pilot tests that compare the committed outputs
  with what the generator writes), coverage (96.94% of lines and 97.19%
  of functions), cognitive complexity and file length. `./gates
  hygiene` passes but for the link check, whose only errors are 8 links
  to github.com that answer 403 from this machine.
* The new unit tests: the scan template writes the rule `bstr_split`
  was proved with, and refuses a scalar argument or a loop that also
  writes the `bstr` (`src/equiv/loops.rs`); `carry_linked` and
  `at_linked_calls` (`src/equiv/carry.rs`, `src/equiv/blocks.rs`); the
  contract fuel among the slot leaves (`src/equiv/calls.rs`).

**Costs.** The `misc/` search took 67 minutes (its peak 2.85 GB), and
its second run 23 seconds, all from the cache. The `stream/` search
took 79 minutes and its second run 9. The watchdog stopped the tries of
`ring_copy` and `stream_seek_unbuffered` in both runs, at 3.01 to 3.10
GB, as in the integ2 round. Building every module one at a time took
102 minutes before the search (169 modules: 21 of the library, then the
proofs and the roots) and 20 minutes after it (9).
The heaviest builds stay under the watchdog's 3 GB:
`stream_rebase_position` at 2.92 GB, `mp_split_proto` at 2.89 GB and
`stream_drop_buffers` at 2.83 GB.

## Status after the lists round: 77 of 90 proved

This round, lists (`equiv-lists`, from 54fc242, with the integ2 round,
96e766a, merged before its search), worked on `stream/`'s lists of
protocols, the `open2` of `stream_env.c` and of `stream_memory.c`, and
the functions that stop at them. It adds a relation between a C array
of C strings and the port's `Vec<Vec<u8>>`, a contract for the two
FFmpeg lists the C side builds such an array from, and a contract for
`getenv` that says where its string lives. It widens the hypothesis
`ParentsIn` to every block, and gives it to the theorems of functions
that call one that frees what it made, and of those that make a list.
The port is unchanged. It closes none of its targets; where each stops
is below. It states eight theorems that were not, all open, so `misc/`
is at 77 of 90 and `stream/` at 68 of 111. No theorem proved at the
integ2 round is lost, and no proof depends on an axiom other than
`propext`, `Classical.choice` and `Quot.sound`.

| Selection | Integ2 round (96e766a) | Now |
| --- | ---: | ---: |
| `misc/` | 77 of 87 | 77 of 90 |
| `stream/` | 68 of 106 | 68 of 111 |

The search took 85 of `misc/`'s 90 theorems and 97 of `stream/`'s 111
from the cache, and tried the rest. It proved again the three proved
theorems whose keys this round changed:

| Proved again | Tier | Heartbeats | Seconds | Its key changed by |
| --- | --- | ---: | ---: | --- |
| `bstr_decode_hex` (`misc/`) | loop | 914,549 | 63.9 | `Equiv/Parents.lean` |
| `bstr_decode_hex` (`stream/`) | loop | 878,941 | 57.0 | `Equiv/Parents.lean` |
| `stream_bstr_open2` | struct | 691,491 | 45.7 | `Equiv/Open2.lean` |

It also tried `parse_slice_range` (it imports `Equiv/Open2.lean`) and
`stream_read_complete` (`Equiv/Parents.lean`), which stop where they
stopped in the integ2 round, and `ring_copy` and
`stream_seek_unbuffered`, whose last tries the watchdog had stopped; it
stopped them again, at 3.2 and 3.0 GB.

**A NULL-terminated `char **` against `Vec<Vec<u8>>`**
(`equiv/Equiv/StrList.lean`). `StrList m p l` says: for each `i` below
the length of `l`, the pointer at byte `8 * i` of `p` points to a C
string with the bytes of `l[i]`, and the pointer at byte `8 * l.length`
is NULL. `NewStrList m m' p l` adds that `p` is the start of a block
that `m` did not have. `Made m m' ctx` is the frame of a call that
makes such a list: each block of `m` is in `m'` as it was, and each new
live block is a talloc block without a destructor, whose parent is
`ctx` or another new block. (Since the urls round one relation, `NewNames`,
takes the place of both: "Status after the urls round".) It holds only where no block of `m` names a
block the call makes as its parent: the model's `ta_realloc_size` gives
every block whose parent is the old array the new one, live or freed,
so a block of `m` that named a number the array then takes would move
with it. Each theorem with this frame assumes `ParentsIn` (below), which
says no block does: the generator gives it to every statement with this
frame. The generator relates a C result of type `char **`
to a port result of type `Vec<Vec<u8>>` with `NewStrList`, and takes
`Made` as the frame where nothing else is written.

**The contract `Equiv.Host.strList`**, for `mp_get_lavf_protocols` and
`mp_get_lavf_demuxers` (`common/av_common.c`, outside both selections).
In plain words: the call returns a new talloc array with no parent and
no destructor. The array holds one C string for each name in the
world's list, in the world's order, and a NULL after the last. Each
string is a talloc child of the array, without a destructor. The call
leaves live nothing else it made, changes no block the program had, and
leaves every block's parent in the memory. No name has a NUL byte. The
port's method of `Host` with the same name returns the same names as a
`Vec<Vec<u8>>`. In Lean the call's frame is `ListOnly m m' list`:
`Made` under NULL, where the new live blocks are the array, with no
parent, and allocations under it, and `ParentsIn m'`. The contract
assumes `ParentsIn m` where the call starts, for the reason `Made`
needs it. `docs/research/contract-check/lavf_list_check.c`
checks it. It runs mpv's two functions, cut out of `av_common.c`,
against the compiled FFmpeg, with talloc's allocations counted, and
compares them with the world's lists that it walks itself
(`avio_enum_protocols`, `av_demuxer_iterate`): the names and their
order, the NULL, each block's parent and destructor, the blocks the
call makes, and that freeing the array frees them all. With
libavformat 60.16.100 it finds 40 protocols and 354 demuxers, and no
difference. It catches three planted bugs: a world that lists the
output protocols (`-DPLANT=1`: 40 differ), strings allocated without
the array as parent (`-DPLANT=2`), and a copy of each string allocated
under NULL and never freed (`-DPLANT=3`: "the call left 81 new blocks,
not 41"). Build and run lines are at the top of the file. Until late in
this round the contract's Lean frame was weaker than these words and
the check: it let the call leave other blocks live and move the parent
of a block the program had to a new block. A caller whose frame is
`Unchanged` (`stream_has_proto`, below) could not hold under it.

With the contract, five theorems are stated that were not:
`get_safe_protocols`, `get_unsafe_protocols`, `stream_get_proto_list`,
`stream_has_proto` and `stream_slice.c`'s `open2`, so `stream/` has 111
statements where it had 106. `stream_get_proto_list`
and `stream_has_proto` take the binder for every function the
selection does not define that C calls through a pointer
(`Stream.Ext.«char**(*)(void)»`); the static `stream_list` there points
only at `get_safe_protocols` and `get_unsafe_protocols`.

**A list of C strings as an argument** (`src/equiv/strlist.rs`). Three
`misc/` functions read such a list where the port takes `&[Vec<u8>]`:
`bstr_find_in_list0`, `bstr_in_list0` and `mp_match_lang`. The argument
now has a template with the same relation: `StrList m list s_list.val`.
In plain words: `list` points to an array that holds, for each vector of
`s_list` in order, a pointer to live memory holding its bytes and then a
NUL, and then NULL. A NULL list, which the C side also accepts, is not
covered. The three are stated, so `misc/` has 90 statements where it had
87. Each loops over the list, which no loop template takes (as for the
four functions below), and its try stops at the first step of its
script: `add_len_bounds` (`Equiv/Lemmas.lean`) adds a length bound for
every slice in scope with a lemma for byte slices only, and fails on
the list's `Slice (Vec U8)`. The fix, a test of the slice's element
type, changes a module every try imports, so every theorem's cache key;
it waits for a round that searches everything again. Writing them showed a bug of the template: a `_Bool` argument was
written `Achates.Bool`, which Lean does not know (`stream_get_proto_list`'s
`safe_only` and `bstr_find_in_list0`'s `case_sensitive` are the first);
it is now Lean's `Bool`, which the emitted C takes. Against the integ2
round's statements, this round states eight new theorems, five in
`stream/` (above) and these three, and changes four: `stream_env_open2`
takes `getenvWorld` in place of `getenv` (below), and it,
`stream_memory_open2`, `stream_resize_buffer` and `misc/`'s
`mp_mkdirp` gain `ParentsIn` (below). Nothing else in any statement
changed. Each of the twelve elaborates in Lean (checked with `sorry` in
a scratch file), except `stream_slice_open2` (below).

The other functions that stopped at `get_safe_protocols` now stop at a
shape the generator has no template for. Each is a fact about the
generator, and each could be built:

| Function | Where it stops now |
| --- | --- |
| `stream_create_instance` | "parameter lists differ: C has 3, Rust has 2": C writes the new stream through `struct stream **ret`, the port returns it with the code, as `(i32, Option<Stream>)` |
| `stream_create_with_args` | "parameter lists differ: C has 2, Rust has 1": the same, through `struct stream **ret` |
| `stream_concat_open` | "parameter lists differ: C has 4, Rust has 3": C takes the streams as a `struct stream **` and its count, the port as one `Vec<Stream>` |
| `stream_create` | the argument `ptr<struct mp_cancel>` against `cancel.Cancel` has no relation |
| `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_memory_open` | the argument `ptr<struct mpv_global>` against `global.MpvGlobal` has no relation |
| `load_cookies_from`, `stream_print_proto_list` | "logger: the C side takes a `struct mp_log`, which the port drops" |

**`getenv`'s string is the world's** (`equiv/Equiv/Env.lean`,
`equiv/Equiv/Open2.lean`). The args round's statement of
`stream_env_open2` could not be proved: the old contract let `getenv`'s
string be in any new block, and `Opened`, the frame of an open, allows
only new talloc blocks. glibc's `getenv` returns a pointer into the
environment block, which the program did not allocate and must not
free. The contract `Equiv.Host.getenvWorld` now says so. In plain
words: given a name with no NUL byte, `getenv` returns NULL exactly
where the world's `getenv` finds no variable, and otherwise a pointer
to the value's bytes followed by a NUL. It keeps every block of the
model's memory as it was. Each new live block it shows is the world's
(`WorldBlock`): static, read-only, without a destructor, and without a
parent. `Opened` and the step invariant `OpenedExcept` now allow a new
block that is either a talloc block as before or the world's. The
checker `docs/research/contract-check/getenv_check.c` now also checks
that the pointer is into an entry of `environ` (the world's memory, not
an allocation of the program) and that the call allocates nothing (the
bytes `malloc` holds, glibc's `mallinfo2`, are the same before and
after). Over 40 cases it finds no difference. It catches the old planted bug (`-DPLANT`: 13 differ)
and a new one, a `getenv` that returns a fresh copy (`-DPLANT_COPY`:
9 strings outside the environment, 9 allocations). The old contract
`Equiv.Host.getenv` in `Host.lean` is now unused. It stays, because an
edit of `Host.lean` changes the cache key of 46 `stream/` theorems.

**Which theorems assume `ParentsIn`** (`src/equiv/parents.rs`). (Since
the urls round it speaks of live blocks only, and the model's
`ta_realloc_size` moves only live children: "Status after the urls
round".) In plain words, `Equiv.ParentsIn m` says: every block, live or freed, of
any kind, names as its parent, if it has one, a block the memory holds.
The C model's `ta_free` frees every live allocation whose chain of
parents reaches the block freed, and a call's allocation takes the next
block number. In a memory where a live allocation names a number past
the end, a call that allocates a block and frees it frees that
allocation too, and the port touches nothing of the kind. The model's
`ta_realloc_size` gives every block whose parent is the allocation it
moves the new block as its parent, live or freed, of any kind, so a
block that names a number past the end changes too (below). Until this
round the hypothesis spoke only of live talloc allocations, and only a
function that takes a talloc parent and frees an allocation assumed it
(`bstr_decode_hex`). That missed `stream_env_open2`, which frees the
name it looked up and takes no parent: its statement was false. Three
rules now say where a theorem assumes it:

* a function that calls `ta_free` itself, whatever it frees;
* a function that calls, by name, one that frees a local it declares:
  an allocation it made (`stream_memory.c`'s `open2` calls
  `bstr_decode_hex`). A callee that frees only a pointer it read from
  memory or was given (`stream_resize_buffer` frees the stream's old
  ring, `free_stream` the stream it is given) passes nothing on: one
  such call frees a block the caller's memory had;
* a statement whose frame is `Made` (a call that grows a list), whatever
  it frees.

Thirteen statements assume it now. Three did before: `bstr_decode_hex`
in `misc/` and in `stream/`, and `stream_read_complete`; their text is
the same, and the hypothesis says more. Ten are new here:
`stream_env_open2`, `stream_memory_open2`, `stream_slice_open2`,
`get_safe_protocols`, `get_unsafe_protocols`, `stream_get_proto_list`,
`stream_has_proto` and `stream_resize_buffer` in `stream/`, and
`mp_match_lang` and `mp_mkdirp` in `misc/` (the misc4 round's target:
it frees the copy of the path it made, so its statement was false too).
No proved theorem's statement text changes.
`stream_resize_buffer` frees only the stream's old ring, so it needs the
hypothesis less than the rule gives it; it is not proved. The rules do
not find a caller that makes a block and then frees it through a callee
that reads it from memory: a call that replaces the stream's ring twice
(`stream_read` through `stream_read_more`) frees the first new ring. The
ring functions keep their statements, which the ring rounds work on.
`docs/research/parents-check/parents_check.c` checks the hypothesis
against mpv's talloc (no live allocation names a block the allocator
does not hold after any of 20,000 calls) and catches a planted bug
(`-DPLANT`: a `ta_free` that keeps the children). For a freed block, or
one that is not talloc's, which C does not have, it is a fact of the
model: a new block has no parent (`Mem.alloc`), a parent is set only
from a live talloc allocation (`Talloc.setParent` of `Talloc.block`) or,
where `ta_realloc_size` moves an allocation, to the new block, and
freeing a block keeps its parent. The two proved theorems that assume
it, `bstr_decode_hex` in `misc/` and in `stream/`, check with the wider
hypothesis: their modules build (70 s and 64 s).

**Where the four list functions stop.** `get_safe_protocols`,
`get_unsafe_protocols`, `stream_get_proto_list` and `stream_has_proto`
each loop over a list of C strings: the FFmpeg lists, or the stream
types' lists (the static `stream_list`, and each type's `protocols` or
`get_protocols()`). The loop tier does not try them: its invariant
templates take no callee given by its emitted definition or by a
contract, and the contract steps, which know libc's contracts alone, do
not fit `strcmp`, `talloc_strdup` and `MP_TARRAY_APPEND` over a list
(`achates equiv --only`: "no invariant template fits the C loop: not
tried"). The search tries each once, at its first tier, and stops
there: tier 1 for the first three (unsolved goals, 16 to 22 s) and the
struct tier for `stream_has_proto` (unsolved goals, 21 s). The port's
loops have another shape too: `get_safe_protocols`
walks the FFmpeg list with an index and calls `append_safe` for each
name, where C runs an inner loop over the static `safe_protos` table and
breaks out of it. What they need, and could be built: an invariant for a
walk of a `StrList` with an index, in which each pass may append to a
talloc array under NULL, and the inner walk of a static table as a step.

**Why `ParentsIn` speaks of every block: `stream_has_proto`.** Its
frame is `Unchanged`: every block of `m` exactly as it was, and every
new block freed. It calls `get_safe_protocols` through the stream types'
`get_protocols`, whose `MP_TARRAY_APPEND` reallocates the array, and the
model's `ta_realloc_size` gives every block whose parent is the old
array the new one, live or not. Two things made the statement false.
With the hypothesis on live talloc allocations only, a freed block of
`m`, or one that is not a talloc block, that named the array's number
as its parent then changed. And the contract of the FFmpeg lists let the
call leave other blocks live, which nothing frees. Now the hypothesis
speaks of every block, and the contract says what its words and its
check say. So the statement is true: no block of `m` changes, and
freeing the lists frees all they made. It is not proved (above).
`mp_match_lang` had the first flaw, and is true now in the same way: it
grows its array of language parts with `MP_TARRAY_APPEND` under a
context it made, its frame is `Unchanged`, and it frees what it made, so
it assumes `ParentsIn`.

**Where `stream_env_open2` stops.** Its statement now says what is
true, and the struct tier tries it. The args round's try stopped at the
first step of the inlined `bstr_eatstart0`: `Mem.undefine` of
`bstr0`'s compound literal, a local of the callee. This round's search
stops there too (unsolved goals at 482,997 heartbeats, 30.4 s; run
again alone, its goal's C side starts with that `Mem.undefine` of 16
bytes). Four steps written
this round take the try further
(`docs/research/open2-locals/Steps.lean`): a local a callee declares
without a value, in a memory the tier writes as a structure;
`strlen` of a C string a hypothesis gives, in a memory that kept its
blocks, with the facts `static_strings` gives for the literals; block
numbers of a callee's locals as numbers, so that `omega` proves two of
them equal or apart; and the size of a struct copy from the access the
C side made there. With the first three, the try stops within the
budget at the load of the prefix's length in the inlined
`bstr_startswith` (164 s, 2.6 GB). With all four, it runs out of the
struct tier's 4,000,000 heartbeats (204 s, 2.94 GB); with 20,000,000 it
passes the watchdog's 3 GB at 200 s. The goal printed there is about
13,800 lines: the relation of the stream's members, and memory terms
that repeat each earlier memory in their fields. The tier inlines every
callee into one goal (`bstr_eatstart0`, `bstr_eatstart`,
`bstr_startswith`, `bstr_cut`, `bstrdup0`, `bstrdup`,
`stream_bstr_open2`), and the function does not fit. The steps are
therefore not in the library: they move the stop, and close nothing.

What it needs, and could be built: the proved theorems of its callees
as steps at their calls (`callee_call`, `Equiv/Dispatch.lean`), in
place of their bodies. `stream_bstr_open2` is proved in `stream/`.
`bstr_eatstart` and `bstrdup0` are proved in `misc/`, about `misc/`'s
port (`rmpv_misc`), where this call is to the stream crate's copy
(`rmpv_stream.rmpv_misc.bstr`), so the stream copies need theorems of
their own. A callee's theorem needs its premises at the call:
`bstr_eatstart(&data, ..)` takes `BstrIn m s s_s`, a `bstr` at `s` with
the bytes of `s_s`, where `s` is the caller's local `data`.
`callee_call` takes premises only from the statement's relations
(`keep_rels`); a step must build `BstrIn` for a local from the bytes the
C side copied into it (here `bstr0(stream->url)`: the URL's pointer and
its `strlen`). That is the step for a call that reads and writes a
local struct through a pointer. Not built this round.

**Where `stream_memory_open2` stops.** Its body starts as
`stream_env_open2`'s (`bstr0` of the URL, then `bstr_eatstart0` with
`"hex://"` and with `"memory://"`), so its try meets the same steps
and the same budget (this round's search: unsolved goals at 998,531
heartbeats, 66.4 s, as in the integ2 round). Past them, it calls `bstr_decode_hex`, which has a
loop, and the struct tier takes loop-free functions only. `stream/`'s
`bstr_decode_hex` is proved (the misc3 round), so it can be a step at
its call. Its premises are `IsBstr m hex s_hex` for the value
`bstrdup` returned, and `BstrSlot m out` for `&data`, the caller's
local: 16 bytes the callee may write. As for `stream_env_open2`, the
missing step is a relation for a local struct, built from what the C
side wrote, that a callee's theorem can take. The theorem also takes
`ParentsIn m`, which the statement of `stream_memory_open2` now has
(above). Not built this round.

**Where `stream_slice_open2` stops.** Its statement is too large to
elaborate. It takes 42 contracts: the backends' functions it may call
through the stream's pointers, the `open` functions of every stream type
it may reach through `stream_create`, and the world's calls. Lean needs
more than 3 GB to elaborate the binders alone, with `True` in place of
the conclusion: the watchdog stops it after 15 seconds. Without the
contracts the binders take 162 MB; the first 10 contracts, 154 MB; the
next 11, 162 MB; the first 15, 1.6 GB (6.6 seconds of elaboration; the
kernel is not the cost); the first 21, more than 3 GB. No single pair
of contracts is the cause. So a search cannot start a try: this
round's search stopped at 3.05 GB after 13 seconds. What would
fix it, and could be built: contracts stated once, in a module of their
own, as a definition the theorem takes as one hypothesis, so that each
theorem does not elaborate them again.

**`parse_slice_range`** calls `mp_split_proto`. `stream/`'s copy of
`mp_split_proto` is the misc4 round's target and is not proved in this
round's base. `parse_slice_range` waits for it.

**`mp_tags_set_bstr`** (`common/tags.c`, outside both selections) does
not use this round's relation. It writes `struct mp_tags`: `keys` and
`values` are counted arrays of C strings (`num_keys`), not
NULL-terminated, and it grows them with `MP_RESIZE_ARRAY`. It needs a
counted sibling of `StrList` (`PtrArray` with `IsCStr` elements has the
shape), and a contract or its body in a selection. Its callers
(`stream_lavf.c`'s `mp_icy_get_metadata` and `mp_parse_icy_metadata`)
also call `header_to_utf8` and `av_opt_get`, which have no contract.
Not done this round.

**The functions after them** were not worked on. Their first stops, from
this round's statements: `free_stream`: the argument `ptr<struct
stream>` against `Option<Stream>` (a stream that may be NULL) has no
relation; `open_cb`: `mp_cancel_new` has neither a definition nor a
contract; `parse_line`: the argument `ptr<ptr<char>>` against `Array
Usize 7` has no relation; `mp_url_escape`: the argument `ptr<const
char>` against `Option<Slice<u8>>` (a string that may be NULL) has no
relation.

**What was checked, and how.**

* Both searches, `achates equiv --prove --jobs 1`, each one Lean process
  under a watchdog that stops it past 3 GB of anonymous memory: `misc/`
  in 100 s, `stream/` in 1,110 s. The watchdog stopped three tries:
  `stream_slice_open2` (its statement, above), `ring_copy` and
  `stream_seek_unbuffered`.
* Every proof module builds: the 77 of `misc/`, the 68 of `stream/`,
  and `Equiv.Proved` and `StreamEquiv.Proved`, which import them. The
  last build, after the search, one module at a time under the
  watchdog, rebuilt three of them and found the others up to date. Each
  module checks with `#guard_msgs` that its theorem depends on
  `propext`, `Classical.choice` and `Quot.sound` alone. The two proof
  modules of `bstr_decode_hex` were also built with the wider
  `ParentsIn` before the search (70 s and 64 s).
* The twelve new or changed statements, elaborated with `sorry` in
  scratch files, each with its imports: all but `stream_slice_open2`.
* The three checkers, built and run again at the end of the round, each
  with its planted bugs: each prints what the top of its file says.
  `lavf_list_check.c` finds no difference, and catches `-DPLANT=1`, `2`
  and `3`; `getenv_check.c` finds no difference over 40 cases, and
  catches `-DPLANT` and `-DPLANT_COPY`; `parents_check.c` finds no
  broken parent after 20,000 calls, and catches `-DPLANT` after call 22.
* `./gates code` passes, with `RUST_TEST_THREADS=1`: format, lint, doc,
  the tests, coverage (96.9% of lines, 97.2% of functions), cognitive
  and file-length. The pilot tests compare the committed outputs with
  what the generator writes, and now expect 90 and 111 statements.
  `./gates hygiene` passes but for the link check, whose only errors are
  github.com's 403s.

**Costs.** Before the search, 122 of the 145 proof modules, and
`Equiv.Proved`, had to be built: this worktree had not built them, or
they import `Parents.lean` or `Fill.lean`, which this round changed.
One at a time, that took 85 minutes (5,107 s). The heaviest stay under
the watchdog's 3 GB: `misc/`'s `mp_split_proto` at 2.89 GB,
`stream_rebase_position` at 2.88 GB and `stream_drop_buffers` at
2.80 GB. Run before they were built, a `--only` search ran `lake build`
on several at once, near 3 GB each, and was stopped (handoff, "Traps
met").

## Status after the integ2 round: 77 of 87 proved

This round, integ2, merges three rounds that ran side by side and
searches both selections once with all their changes: main at the args
round (182375b, "Status after the args round"), the misc3 round
(`equiv-misc3`, 31fa1c8, "Status after the misc3 round") and the third
ring round (`equiv-ring3`, 1102dfa, "Status after the third ring
round"). `misc/` is at 77 of 87, as after the misc3 round. `stream/` is
at 68 of 106. No theorem that any of the three proved is lost. The
port is unchanged, and this round adds no template, hypothesis,
contract or checker.

| Selection | Args round | Misc3 round | Third ring round | Integ2 round |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 73 of 87 | 77 of 87 | 73 of 87 | 77 of 87 |
| `stream/` | 66 of 106 | 68 of 103 | 66 of 103 | 68 of 106 |

All three rounds started from the integ round (38c595a) with the
indirect round merged, so each stated 103 `stream/` theorems, and the
args round added three. What each round did:

* **The args round** states the arguments of a stream's open (`struct
  stream_open_args` given back read-only, and `special_arg` through
  `Special_stream_open_args` and `Equiv.PtrArray`), the values
  `parse_slice_range` writes into its backend's record, and the memory
  an open leaves when a callee allocates under the stream. It adds the
  hypotheses `h_args_special`, `h_args_not_concat` and the three of
  `stream->priv`, with `special_check.py`, and checks the contracts of
  `av_aes_alloc`, `av_aes_init` and `av_aes_crypt` (`aes_check.rs`) and
  which blocks under a stream can have a destructor
  (`destructor_check.py`). Its three new statements, `stream_memory_open2`,
  `stream_env_open2` and `parse_slice_range`, are open.
* **The misc3 round** closes `bstr_decode_hex`, `mp_append_utf8_bstr`,
  `mp_path_exists` and `mp_path_isdir`, and the `stream/` copies of the
  first two. It adds the loop template that fills a talloc array
  (`Equiv/Fill.lean`), a function's locals as a frame above the
  caller's memory (`Equiv/Framed.lean`), `PUT_UTF8` into a local array
  (`Equiv/Utf8.lean`), the struct tier's steps for a C string handed to
  the world (`Equiv/CStrWorld.lean`), and the hypothesis `ParentsIn`
  (`Equiv/Parents.lean`) with `parents_check.c`.
* **The third ring round** makes the step for `__assert_fail`
  (`Equiv/Assert.lean`, with each selection's strings module in parts
  of at most 8), and imports a callee's module where the last search
  proved its theorem as the caller states it, in place of proving it
  again. It closes none of its targets, and shows why the read and seek
  family is false as stated (its reason 8).

**The merges.** The code conflicts were in `src/equiv/shape.rs`,
`src/equiv/sides.rs` and `src/equiv/sides/modules.rs`, and each kept
both sides: the misc3 round's `parents` and `transport` modules beside
the args round's `relations`, and the third ring round's `asserts`
beside the misc3 round's `cstr_world`, `fill` and `utf8`. The other
conflicts were in the docs and in the generated outputs, which this
round's search wrote again. In this report, each round's "Status now"
is now its own section, and its mentions of "Status now" name it. With
all three rounds, the gate on file length passes, `SHAPE_MODULES`
has no entry twice, and one scratch file that imports every module of
`Equiv/`, `Equiv.Strings`, `StreamEquiv.Structs` and
`StreamEquiv.Strings` elaborates, so no two rounds declare one name.

**The searches.** The tier caches (`tiers.json`) were merged entry by
entry before the search: where one round's key differed from the other
two's, that round had changed the statement and its entry was taken,
else main's. The search takes an entry only where its key equals the
key of the merged statement, so a wrong pick costs a try, never a
result. `misc/` took 85 outcomes from the cache and searched 2 again:
`mp_append_utf8_bstr`, proved as in the misc3 round (2,011,364 of 3M
heartbeats, 114 s), and `mp_parse_escape`, open where it stopped there
(5,068,391 heartbeats over its file, 276 s). `stream/` took 76 from the
cache and searched 30 (63 minutes at `--jobs 1`). Among them
`stream_drop_buffers` and `stream_rebase_position` close as in the
third ring round (2,607,146 and 2,672,012 of 4M heartbeats), the three
`get_size` of the chain tier close as before, and `stream/`'s copy of
`mp_append_utf8_bstr` closes as in the misc3 round (2,019,028 of 3M).
Each search ran a second time, as the third ring round's did, so that
a callee the first one proved is a step of its callers. `misc/`'s took
all 87 from the cache. `stream/`'s took 104 and tried again the two
whose tries the watchdog had stopped, which a stopped try's entry
never spares: both passed 3 GB again.

The watchdog stopped two tries at 3 GB, in both searches:
`ring_copy` and `stream_seek_unbuffered`. The other two of the four
that passed 3 GB in the args and misc3 rounds, `stream_read_unbuffered`
and `stream_concat.c`'s `fill_buffer`, stop under it, as in the third
ring round: the first runs out of heartbeats at `whnf` (4,016,643 of
4M, 259 s) now that it imports its callees' modules, the second at
`simp`'s cap of steps (257,174 heartbeats, 29 s).

**What closed.** Nothing new: this round's searches prove again what
the three rounds proved. Against each round's outputs, the theorems
proved now:

| Selection | Proved in the args round and not now | Proved now and not in the args round |
| --- | --- | --- |
| `misc/` | none | `bstr_decode_hex`, `mp_append_utf8_bstr`, `mp_path_exists`, `mp_path_isdir` (the misc3 round's) |
| `stream/` | none | the copies of `bstr_decode_hex` and `mp_append_utf8_bstr` (the misc3 round's) |

Neither the misc3 round nor the third ring round proved a theorem that
is open now.

**Open, and why.** Every open theorem stops where it stopped in the
round that last changed it, with the same error and, within 150, the
same heartbeats:

* the 10 open `misc/` theorems, as in "Status after the misc3 round"
  ("Open, and why");
* `stream_memory_open2`, `stream_env_open2` and `parse_slice_range`,
  as in "Status after the args round" ("Where each target stops");
  their keys are the args round's, so the search took them from the
  cache. `stream_memory_open2` still stops at its local
  (`bstr_eatstart0(&data, "hex://")`), before its call of
  `bstr_decode_hex`, whose `stream/` copy is now proved;
  `parse_slice_range` still unfolds the `stream/` copy of
  `mp_split_proto`, which stays open (below);
* the ring, the read and seek family and `stream_resize_buffer`, as in
  "Status after the third ring round" ("Open, and why", and the table
  of each try with a dispatch);
* `stream/`'s copies of `mp_split_proto` and
  `bstr_sanitize_utf8_latin1`, as in "Status after the misc3 round";
* the rest of the 38 open `stream/` theorems, as in the first `stream/`
  table ("stream/, and theorems about a struct in memory") and the
  sections it names.

**Checks.**

* Before the search, `cargo clippy --all-targets -D warnings` and
  `./gates code` on the merged code: format, lint, doc, cognitive
  complexity and file length pass. The only failing tests were the two
  pilot tests that compare the committed outputs with what the
  generator writes, as the outputs were then one side's; they pass
  after the search.
* After the searches, every module the two selections import, built
  one at a time under the watchdog, then `lake build` of the whole
  package (4257 jobs). Each module of `Equiv/Proved/` (77) and
  `StreamEquiv/Proved/` (68) ends with `#print axioms` under
  `#guard_msgs`. A scratch file with `#print axioms` of each of the 145
  proved theorems gives `propext`, `Classical.choice` and `Quot.sound`
  for each, and no other axiom. No Lean file of the library or of the
  outputs uses `sorry`, `native_decide`, `bv_decide` or `axiom` outside
  a comment.
* A scratch file that imports every module of `Equiv/`, `Equiv`,
  `Equiv.Strings`, `StreamEquiv.Structs`, `StreamEquiv.Strings` and
  `StreamEquiv.Proved` elaborates.
* `./gates code` passes with `RUST_TEST_THREADS=1`. Its coverage step
  was run again by itself with a `target/` in the checkout to write its
  report to, as in the args round: 96.92% of lines and 97.15% of
  functions. `./gates hygiene` passes but for the link check, whose
  only errors are 8 links to github.com that answer 403 from this
  machine.

**Costs.** The `misc/` search took 7 minutes (its peak 1.27 GB), and
its 77 proof modules 58 minutes, built one at a time. The `stream/`
search took 63 minutes and its second one 9. The heaviest module
builds stay under the watchdog's 3 GB: `mp_split_proto` at 2.91 GB
(2.89 to 2.92 GB in earlier rounds), `stream_rebase_position` at 2.90
GB and `stream_drop_buffers`, built alone, at 2.80 GB (2.89 and 2.81 GB
in the third ring round).

## Status after the args round: 73 of 87 proved

This round, args, states the arguments of a stream's open (`struct
stream_open_args`) and what its `special_arg` points to, the values
`parse_slice_range` writes into its backend's record, and the memory an
open leaves when a callee allocates for it. It checks on mpv's sources
which backend sees which `special_arg` and which blocks under a stream
can have a destructor, and checks against the compiled FFmpeg the
contracts of `av_aes_alloc`, `av_aes_init` and `av_aes_crypt`. It
starts from the indirect round and merges main at 38c595a (the integ
round). `misc/` is at 73 of 87, as in main. `stream/` is at 66 of
106: main's 63 and the indirect round's three of `stream_cb.c`
(`seek`, `get_size` and `s_close`). Three theorems are new, and none
of them is proved: `stream_memory_open2`, `stream_env_open2` and
`parse_slice_range`. No theorem proved in main or in the indirect
round is open now. The port is unchanged.

| Selection | Indirect round | Integ round (main 38c595a) | Now |
| --- | ---: | ---: | ---: |
| `misc/` | 71 of 87 | 73 of 87 | 73 of 87 |
| `stream/` | 64 of 103 | 63 of 102 | 66 of 106 |

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `stream_cb_seek` | struct | 85,232 of 4,000,000 | 7.8 |
| `stream_cb_get_size` | struct | 96,057 of 4,000,000 | 8.7 |
| `stream_cb_s_close` | struct | 62,217 of 4,000,000 | 7.2 |
| `stream_memory_open2` (open) | struct | 995,353 of 4,000,000 | 64.8 |
| `stream_env_open2` (open) | struct | 481,772 of 4,000,000 | 31.5 |
| `parse_slice_range` (open) | struct | 294,290 of 4,000,000 | 28.3 |

**The merge.** The conflicts were in `equiv/Equiv/Host.lean` (both
sides kept: main's contracts of the world's reads, and the indirect
round's client callbacks, `optionParseByteSize`, `foreign_fn` and
`run_ub`), in the docs, and in the generated outputs, which this round
generates again. In this report, the indirect round's section is now
"Status after the indirect round". In the table of open `stream/`
theorems in "stream/, and theorems about a struct in memory", the row
of `stream_cb.c`'s `fill_buffer` is the indirect round's, and the rows
of `ring_copy`, `stream_lavf.c`, `stream_file.c` and
`stream_read_complete` are main's.

**The arguments of an open** (`src/equiv/shape.rs`, `read_only`). C's
`open2(stream_t *stream, const struct stream_open_args *args)` only
reads the record; the port takes `args: &mut StreamOpenArgs` and so
gives the value back. A struct argument that the C side takes through a
`const` pointer, and that the port gives back with the type it took, is
now "given back read-only": the claim relates the port's value given
back to the C record after the call (`Rel_stream_open_args m' args
y...`), and the frame keeps the record's bytes. The record's relation
leaves out `special_arg`, so the port may change that field
(`stream_concat.c`'s `open2` moves the list out) while the C side only
reads it.

**What `special_arg` points to** (`src/equiv/special.rs`,
`Equiv/PtrArray.lean`). `special_arg` is a `void *` whose record
depends on the backend: `stream_memory_open` points it to a `struct
bstr`, `stream_concat_open` to `stream_concat.c`'s own `struct priv`
(a `struct stream **` at byte 0 and an `int` count at byte 8). The port
has the enum `SpecialArg`: `Null`, `Bstr(Vec<u8>)`, `Concat(Vec<Stream>)`.
The generator writes one predicate with the relations:

```lean
def Special_stream_open_args (m : Achates.Mem) (p : Achates.Ptr) (v : rmpv_stream.backend.SpecialArg) : Prop :=
  match v with
  | .Null => Equiv.FieldIs m p 40 Achates.Ptr .null
  | .Bstr b => ∃ q, Equiv.FieldIs m p 40 Achates.Ptr q ∧ Equiv.BstrField m q 0 b.val
  | .Concat l => ∃ q, Equiv.FieldIs m p 40 Achates.Ptr q ∧ Equiv.PtrArray Equiv.StreamGen.Rel_stream m q 0 8 l.val
```

`Equiv.PtrArray R m p oa on l` is a record at `p` with a count at byte
`on` (the length of `l`, below 2^31) and, at byte `oa`, a pointer to an
array whose `i`-th pointer points to a struct that `R` relates to
`l[i]`. A theorem whose C side reads `special_arg` takes the predicate
(`h_args_special`). Where the port's own body panics on a variant
(`| backend.SpecialArg.Concat _ => fail panic`), the theorem also
takes that the field is not that variant (`h_args_not_concat`).

**No statement where `special_arg` holds streams the C side calls
through.** `stream_concat.c`'s `open2` calls `stream_get_size` on each
stream of the list, and so calls through each stream's `get_size`
pointer. `Rel_stream` relates a stream's members, not the backends its
function pointers run (that is `Backend_<file>`, one for each backend),
so a statement that took `PtrArray Rel_stream` would let the C side
call any function there. The generator does not state it, and the row
says why: "`args`'s member `special_arg` may hold `Concat`'s structs,
and the C side calls functions through pointers: the relation of that
record relates the structs' members, not the backends their function
pointers run". A relation for the list needs, for each stream, the
backend its pointers name and that backend's record (`Backend_*`),
which is the relation of a stream of any backend that `free_stream`
and the dispatchers also need.

**The memory an open leaves through its callees**
(`src/equiv/opened.rs`). The frame `Opened` (an open: each block of
the memory before keeps its bytes but those of the ranges it names,
the stream's 224 among them, and each new live block is a talloc block
without a destructor under the stream or under another new block) was
taken only where the function's own body allocates under the stream. `stream_env.c`'s and `stream_memory.c`'s `open2` allocate
in callees: `bstrdup0(stream, data)`, `bstrdup(stream, ...)`,
`bstr_decode_hex(stream, ...)`, `stream_bstr_open2(stream, ...)`. The
generator now follows a call that passes the struct where the callee's
parameter is a talloc parent (`talloc_ctx`, `ta_parent`), or where the
callee in turn allocates under it, four calls deep. Without it, their
statements would claim `UnchangedIn`, which is false for them.
`parse_slice_range` takes `Opened` the same way, through
`bstrto0(stream, inner_url)`.

**Values the port returns that C writes into its backend's record**
(`src/equiv/privout.rs`). `parse_slice_range` stores the two ends it
parses into the `struct priv` that `stream->priv` points to
(`p->slice_start`, `p->slice_max_end`, bytes 0 and 8) and returns a
status; the port returns `(status, start, max_end)`. Where the port's
result leads with such a tuple, and each extra value has the type of a
scalar member of the backend's record (`Rel_priv_stream_slice`), the
template states the theorem of the status alone, takes the record as
a binder with three hypotheses, lets the call write its bytes, and
claims the members on success:

```lean
(stream_priv : Achates.Ptr) (h_stream_priv : Equiv.FieldIs m stream 80 Achates.Ptr stream_priv)
(h_stream_priv_zero : Equiv.FieldIs m stream_priv 0 Achates.I64 ⟨0⟩ ∧ Equiv.FieldIs m stream_priv 8 Achates.I64 ⟨0⟩)
(h_stream_priv_apart : Equiv.StreamGen.Apart_stream m stream v_stream stream_priv 24)
...
Equiv.Opened m m' stream [(stream, 224), (stream_priv, 24)] ∧ y.1.1 = (Equiv.i32 r) ∧
  (y.1.1 = rmpv_stream.stream_h.STREAM_OK →
    Equiv.FieldIs m' stream_priv 0 Achates.I64 ⟨y.1.2.1.bv⟩ ∧ Equiv.FieldIs m' stream_priv 8 Achates.I64 ⟨y.1.2.2.bv⟩) ∧
  Equiv.StreamGen.Rel_stream m' stream y.2.2
```

On an error the claim says nothing of the two members: C may have
written `slice_start` before it fails, where the port returns 0.

**New hypotheses, in plain words.**

* `h_args_special` (`stream_memory_open2`): `special_arg` holds what
  the port's `SpecialArg` holds: NULL for `Null`; a pointer to a
  `struct bstr` of the same bytes for `Bstr`; for `Concat`, a pointer
  to a record with the related streams and their count.
* `h_args_not_concat` (`stream_memory_open2`): the port's
  `special_arg` is not `Concat`. The port's `open2` panics there
  (`unreachable!`), where C would read a list of streams as a `struct
  bstr`. In mpv, a backend's `open2` sees NULL in `special_arg` or a
  pointer to the record its own file reads it as.
  `docs/research/special-check/special_check.py` checks that on every C
  file of mpv's tree: each initializer that sets `.special_arg` also
  sets `.sinfo` to a backend, nothing sets either alone, a copy of the
  args changes only `url`, `stream_create_with_args` opens only the
  backend `sinfo` names when it is set, `stream_create_instance` gives
  the args only to `open2` (an old-style `open` runs only where
  `special_arg` is NULL), and the backend each initializer names reads
  `special_arg` as the type the initializer points it to. On mpv's tree
  it finds three pairings (`stream_memory_open`: `bstr` for
  `stream_info_memory`; `stream_concat_open`: `struct priv` for
  `stream_info_concat`; `stream_curl.c`: `struct curl_open_args` for
  `stream_info_curl`) and exits 0. It catches both planted bugs
  (`--plant swap`: `stream_memory_open` names `stream_info_concat`;
  `--plant drop`: it names no backend).
* `h_stream_priv`, `h_stream_priv_zero`, `h_stream_priv_apart`
  (`parse_slice_range`): `stream->priv` points to a record of 24 bytes
  whose two `int64_t` at bytes 0 and 8 hold 0, and which shares no byte
  with the stream's memory. Its one caller, `stream_slice.c`'s `open2`,
  allocates the record with `talloc_zero` under the stream, stores it in
  `stream->priv`, and calls `parse_slice_range` before anything else
  writes it.

**Contracts checked, not yet taken by a theorem: `av_aes_alloc`,
`av_aes_init`, `av_aes_crypt`** (`docs/research/contract-check/aes_check.rs`).
For encryption, as `stream_aes_ctr.c` calls them:

* `av_aes_alloc()` returns NULL, or a new block of `av_aes_size` (288)
  bytes that no other pointer reaches.
* `av_aes_init(a, key, key_bits, 0)`, with `a` such a block and
  `key_bits / 8` bytes at `key`, returns a negative value where the
  port's `av_aes_init(key, key_bits)` is `None`. Where it is `Some(s)`,
  it returns 0, and the block holds the port's round keys from the last
  to the first (FFmpeg keeps them in that order for encryption): its 16
  bytes at `16 * i` are those of the port's round key `s.rounds - i`;
  the `int` at byte 272 holds `s.rounds`. It writes no byte outside the
  block.
* `av_aes_crypt(a, dst, src, count, NULL, 0)`, with `a` as
  `av_aes_init` left it for `s`, writes into the `16 * count` bytes at
  `dst` what the port's `av_aes_crypt(s, buf, count)` leaves in `buf`
  from the bytes at `src`, and writes no other byte but the 32 of the
  block's state (bytes 240 to 271).

The check links the system's FFmpeg (6.1.1, `libavutil.so.58`) and the
port's `aes.rs` into one program: 3000 random keys (1000 of each
length), 5 lengths FFmpeg refuses, and 30000 calls of `av_aes_crypt`
with guard bytes around `dst` and a copy of the block before each call.
None differs, and it exits 0. With the planted bug (`--cfg plant`: the
round keys in the port's order, first to last) every key differs, 3000
of 3000, and it exits 1. So the port's key schedule can be related to
FFmpeg's: the relation is the order of the round keys.

**Destructors under a stream**
(`docs/research/destructor-check/destructor_check.py`). (This is the
state of the args round. Since the handles round the emitted C runs the
one destructor a stream's tree may hold, and `free_stream`'s theorem
takes `Equiv.TaTree` in place of "no block has a destructor": see
"Status after the handles round".) The model's
`ta_free` fails as unsupported on a block with a destructor
(`lean/Achates/Talloc.lean`), so a theorem that frees a stream can hold
only where the stream's blocks in the model's memory have none. The
checker lists each destructor a stream's talloc tree can get in mpv,
from the C files the build compiles under `stream/` and each function
of the build they call, four calls deep. It finds exactly:

* `stream_aes_ctr.c`'s `open2`: `priv_destructor` on its `priv`,
  allocated under the stream. This block is in the model's memory.
* `mp_log_new` (`destroy_log`): `stream_create_instance` makes the
  stream's log under the stream, and `stream_create_with_args` a log
  under NULL. Its contract (`Host.logNew`) says the log is the world's,
  not a block of the model's memory.
* `mp_get_config_group` (`cache_destroy` and the option data's
  destructor, through `m_config_cache_alloc`): the options of
  `stream_create_instance` (under the stream), `stream_lavf.c` and
  `network.c`. Its contracts (`Host.configStream` and the others, with
  `NewCopy`) give the copy without a destructor, and say that what
  talloc frees with it is the world's.
* `mp_cancel_new` (`cancel_destroy`): `stream_file.c`'s `open_f`
  always, and `stream_cb.c`'s `open_cb` when the client gave a cancel
  function, each under its `priv`. It has no contract yet; one that
  keeps the cancel object the world's, as the two above, keeps it out
  of the model's memory too.

It exits 0 when it finds exactly these, and fails on anything more or
less. It catches both planted bugs (`--plant direct`:
`stream_memory.c`'s `open2` sets a destructor; `--plant callee`: it
calls `mp_dispatch_create`, which sets one). So, in the model, only an
`aes_ctr` stream has a block with a destructor; a theorem that frees a
stream can take, in plain words, "no block under the stream has a
destructor", and claims nothing of an `aes_ctr` stream.

**Where each target stops.** A "cannot" below is a fact about C or the
port; the rest is what Achates would need, and was not built this
round.

| Target | Where it stops, and why |
| --- | --- |
| 1. The template for `StreamOpenArgs`, a relation for `special_arg`, a relation for an array of struct pointers | Built (above). |
| `stream_memory.c`'s `open2` (`stream_memory_open2`) | Stated (takes `h_args_special`, `h_args_not_concat` and `mp_msg`'s contract). The struct tier makes no step: "unsolved goals" (995,353 of 4,000,000 heartbeats, 67.5 s) with the whole run of the C side left, from its start. The C side keeps `data`, a `struct bstr` set to a view of the URL, in a stack block, and hands its address to `bstr_eatstart0` (`bstr_eatstart0(&data, "hex://")`), which reads it before it writes it. The struct tier unfolds `bstr_eatstart0` and `bstr_eatstart` on that local and does not close what they leave. No step takes a call that hands a callee a local it reads before it writes it: `at_calls` (`src/equiv/blocks.rs`) takes a local set to `(bstr){0}`, or 16 bytes the callee fills whatever they hold. Past it: `bstr_decode_hex`, whose `stream/` copy has no theorem (the misc3 round's target), then `stream_bstr_open2`'s theorem as a step. |
| `stream_env.c`'s `open2` (`stream_env_open2`) | Stated (takes the contracts of `getenv` and `mp_msg`). The struct tier makes no step, for the same local (`bstr_eatstart0(&data, "env://")`): "unsolved goals" (481,772 heartbeats, 33.0 s). Past it, the claim cannot be proved as stated: `Host.getenv` lets the world's string lie in a new block of any kind (the environment is not one of the program's objects), and `Opened` allows a new live block only if it is a talloc block without a destructor. `Opened` must allow the world's new blocks that are not talloc blocks, or `getenv`'s contract must say which kind its block is. Then the struct tier needs, in a row, steps for `bstrdup0` (an allocation under the stream), `getenv`, `talloc_free` of that copy, and either `mp_msg` (no variable) or `bstrdup` and `stream_bstr_open2`. |
| `stream_concat.c`'s `open2` | Not stated: its list of streams in `special_arg` (above). |
| 2. `parse_slice_range` | Stated, with the template for values written into the backend's record (above). The struct tier's `simp` passes its cap of steps (294,290 heartbeats, 30.3 s): it unfolds the emitted definitions of the callees, `bstr_split_tok` (`misc/`'s, linked) and `mp_split_proto` (the `stream/` copy, with its loop), where it needs their theorems as steps. The `stream/` copy of `mp_split_proto` is open (the misc3 round's target). |
| `stream_slice.c`'s `open2` | "a callee left a parameter has no contract (`stream_lavf.c`'s `get_safe_protocols`: no template yet: result `ptr<ptr<char:i8>>` ↔ `alloc.vec.Vec (alloc.vec.Vec Std.U8)`)". It opens its inner stream with `stream_create_with_args`, the dispatcher, which reaches every backend: `get_safe_protocols` (a NULL-terminated list of C strings against a vector of byte vectors; it also calls `mp_get_lavf_demuxers`, which has no contract) and every backend's `open2`, its own among them, so its theorem and the dispatcher's need each other (an induction over the depth of nesting, as the `chain` tier does for `get_size`). It also calls `free_stream` (below). |
| 3. `stream_aes_ctr.c`'s `open2` | "callees with neither a definition nor a contract (`av_aes_alloc`)". The contracts are written and checked (above), and the port's key schedule can be related to FFmpeg's. They are not taken by a theorem: the linker pairs a C callee with a model of libc of the `misc` crate, with a method of `Host`, or with a port function that takes the world. `av_aes_alloc` has no port counterpart at all (the port computes the key schedule as a value, `Priv.aes: Option<AvAes>`), so its contract is of a fourth kind, with no port function; `av_aes_init` and `av_aes_crypt` pair with `aes.rs` of the `stream` crate, which takes no world, a fifth. Each kind needs its place in the linker and the struct tier's step. Past them: the frame, as `Opened` says each new block has no destructor and `open2` sets `priv_destructor` on its `priv`; then `stream_create_with_args`, as for `stream_slice.c`. `parse_url` stops at `av_aes_alloc` too and calls `bstr_decode_hex`; `apply_keystream` and `fill_buffer` stop at `av_aes_crypt`, in a loop over the blocks. |
| 4. `free_stream` | (Proved in the handles round, "Status after the handles round".) "argument `ptr<struct stream>` ↔ `Option stream_h.Stream`", as before. The destructors are settled (above): in the model's memory only an `aes_ctr` stream's `priv` has one, so the theorem can take that no block under the stream has a destructor. Not built: a stream or NULL as the argument (NULL against `None`); a frame in which the stream's block and its talloc descendants die (every frame so far keeps each block); and the call through `s->close`, which reaches each backend's `s_close` (`stream_aes_ctr.c`'s and `stream_slice.c`'s free their inner stream with `free_stream` again), so a relation of a stream of any backend (each backend's `Backend_*` for the pointers it names). |
| The 9 dispatchers (`stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_concat_open`, `stream_memory_open`, `load_cookies_from`) | "a callee left a parameter has no contract (`stream_lavf.c`'s `get_safe_protocols`: ...)". Before this round the first callee named was `stream_aes_ctr.c`'s `open2`, which now has a template (the arguments) and stops at `av_aes_alloc`. They reach every backend through `sinfo`: `get_safe_protocols`, each `open2` (of which only `stream_bstr_open2` is proved, and two more are stated) and `free_stream`. `stream_get_proto_list`, `stream_print_proto_list` and `stream_has_proto` call `get_protocols` through `sinfo` too, and stop at the same callee. |
| 5. `open_cb` | "callees with neither a definition nor a contract (`mp_cancel_new`)", as in "Status after the indirect round". Not worked on this round. The destructor check adds one fact: `mp_cancel_new` sets `cancel_destroy` on the block it makes under `priv`, so its contract, of whatever form, must keep that block the world's (as `mp_log_new`'s and `mp_get_config_group`'s do), or a stream with a cancel handle has a block with a destructor. `mp_streamcb_lookup` is as before. |
| 6. `parse_line`, `mp_url_escape`, `mp_tags_set_bstr` | As in "Status after the open2 round"; not worked on this round. `mp_tags_set_bstr` and `get_safe_protocols` need the same relation: a list of pointers to C strings against a vector of byte vectors. |

**Checked.**

* The three new statements, each searched alone (`--only stream_env_open2` and so on) before the final search, and the first error of each read from its try with `lake env lean`: the numbers and goals in the table above.
* `special_check.py`, `aes_check.rs` and `destructor_check.py`, each on the real sources and with each of its planted bugs, as above.
* The tests of `src/equiv/`, among them those of the arguments given back read-only (`shape.rs`), of `special_arg` (`special_tests.rs`), of the values written into the backend's record (`privout_tests.rs`) and of the callees that allocate under the stream (`opened_tests.rs`); `cargo clippy --all-targets -D warnings`; the cognitive complexity of every function (at most 15).
* The final searches, one Lean process at a time (`--jobs 1`):
  `misc/` 87 theorems, 83 from the cache and 4 searched again
  (`canonicalize`, `mp_path_exists`, `mp_mkdirp`, `mp_path_isdir`),
  each open as before; `stream/` 106 theorems, 30 from the cache and 76
  searched. The container restarted 72 minutes into that search, after
  16 of the 76. Each theorem's entry is saved in the cache when its
  search ends, so the next run took the 14 that had ended whole from
  the cache and searched the other 62 (5640 s). 66 are proved, and no
  theorem proved in main or in the indirect round is open now. Four
  tries passed the 3 GB that the watchdog allows and were stopped, the
  same four as in the integ round (`ring_copy`,
  `stream_concat_fill_buffer`, `stream_read_unbuffered`,
  `stream_seek_unbuffered`). Every other open theorem stops where it
  stopped in main's outputs, but `stream_read_partial`: its `simp`
  passes its cap of steps, as in the locals round, where main's run
  went out of heartbeats at `whnf`.
* Every module of `Equiv/Proved/` (73) and `StreamEquiv/Proved/` (66)
  built after the searches, one at a time. Each ends with `#print
  axioms` under `#guard_msgs`, which fails the build unless the theorem
  depends on exactly `propext`, `Classical.choice` and `Quot.sound`.
* `./gates code` passes with `RUST_TEST_THREADS=1`: the load-sensitive
  timing test (`many_calls_do_not_make_the_model_quadratic`) failed
  once while the searches ran and passes with the tests one at a time.
  The coverage step was run again by itself, because with the cargo
  target directory outside the checkout the gate had no `target/` to
  write its report to: 96.94% of lines, 96.09% of regions and 97.12% of
  functions. `./gates hygiene` passes, but for the link check, which
  the sandbox's proxy answers with 403 for github.com.

## Status after the misc3 round: 77 of 87 proved

This round, misc3, takes `misc/`'s open theorems in the order of its
brief. Four of them close: `bstr_decode_hex`, `mp_append_utf8_bstr`,
`mp_path_exists` and `mp_path_isdir`, and so do the copies of the first
two in `stream/`. The round adds two loop templates, the steps of a
function's own locals, the struct tier's steps for a C string handed to
the outside world, and one hypothesis, `ParentsIn`, with a program that
checks it. It adds no contract. Before its search it merges main
after the integ round (38c595a) and the indirect round
(`equiv-indirect`, 2966406). `misc/` is at 77 of 87 (73 before), and
`stream/` at 68 of 103. The port is unchanged. The other targets stay
open; the table "Open, and why" below gives where each stops and what
blocks it. None of them is a "cannot": each stops at a template or a
step that achates does not have yet.

| Selection | Integ round | Indirect round | Now |
| --- | ---: | ---: | ---: |
| `misc/` | 73 of 87 | 71 of 87 | 77 of 87 |
| `stream/` | 63 of 102 | 64 of 103 | 68 of 103 |

`stream/`'s 68 are the integ round's 63, the indirect round's three of
`stream_cb.c` (`seek`, `get_size`, and `s_close`, which that round made
a theorem), and the copies of `bstr_decode_hex` and
`mp_append_utf8_bstr`. No theorem that either merged round proved is
lost, in either selection.

**The merges.** Each conflict was in the docs or in the generated
outputs, which this round's search wrote again. The tier caches
(`tiers.json`) were merged entry by entry: an entry that one side
changed took that side's, and an entry that both changed (4 of
`misc/`, 72 of `stream/`) was searched again, as its key differs from
both. The indirect round's section of this report came in under the
open2 round's heading; it is "Status after the indirect round" now, and
its mentions of "Status now" name it. The code merged without
conflicts. The indirect round's additions to `Equiv/Host.lean` (the
client's callbacks, `Foreign`, `run_ub`) reach this round's steps
through `Equiv/Locals.lean`. Searched alone after that merge,
`mp_path_exists`, `mp_path_isdir`, `bstr_decode_hex` and
`mp_append_utf8_bstr` used the heartbeats they used before it, within
10. With both rounds' changes, `src/equiv/shape.rs` and
`src/equiv/sides.rs` passed the limit of 1000 lines: the helpers of the
Rust side's product types moved to `src/equiv/products.rs` (the file
main's args round made, with its text), and the proof by another
selection's theorem to `src/equiv/sides/transport.rs`.
The generator's tests, the pilot tests among them, show that it writes
the same outputs.

**A loop that fills a talloc array it allocated before**
(`src/equiv/sides/fill.rs`, `equiv/Equiv/Fill.lean`,
`equiv/Equiv/FillTactic.lean`). `bstr_decode_hex` allocates
`talloc_array(ctx, char, hex.len / 2)`, decodes each pair of hex digits
with `h_to_i`, stores the byte and counts it, and frees the array at a
byte that is not a hex digit. The port reserves a vector of the same
capacity, pushes the same bytes in a recursive loop over the slice left,
and returns `None` or `Some` of the vector. The template's invariant
(`Equiv.FillInv`): the memory is the caller's with the C side's three
blocks (`Equiv.fillMem`), the copy of the argument holds a view of the
bytes left, the array holds the port's vector, and the count is its
length. The theorem of `bstr_splice` is stated again with where its view
lies (`SameBlock [str] r ∧ TailAt str s_str r y ..`), so that a pass
knows the view left is the tail of the argument. The script is the
callees' theorems and seven lines of the tactics of `FillTactic`.

**Every live talloc allocation's parent is held** (`Equiv.ParentsIn`,
`equiv/Equiv/Parents.lean`, `src/equiv/parents.rs`). This is the round's
new hypothesis. In plain words: every live talloc allocation names as
its parent, if it has one, a block the memory holds. The C model's
`ta_free` frees every live allocation whose chain of parents reaches the
block it frees, and a new allocation takes the next block number. In a
memory where a live allocation named a parent past the end,
`bstr_decode_hex`'s `talloc_free(arr)` would free that allocation too,
which the port never touches. No C program builds such a memory: talloc
sets a parent only from a live allocation, and frees an allocation's
children with it. The statement of a function that takes a talloc
parent and calls `ta_free` itself assumes it: `bstr_decode_hex` in
`misc/` and `stream/`, and `stream/`'s `stream_read_complete`.
The checker, `docs/research/parents-check/parents_check.c`, compiles
mpv's own `ta/ta.c` and `misc/bstr.c` and wraps `malloc`, `calloc`,
`realloc` and `free`. It makes a seeded random walk of 20,000 calls
(allocations under a member of a pool or under none, `ta_set_parent`,
`ta_realloc_size`, `ta_free`, and `bstr_decode_hex` on valid and bad hex
text) and after each call checks that every parent link of every block
the allocator holds names a held block or none. It checks 69,439 links,
finds none broken, and exits 0. Built with `-DPLANT`, where `ta_free`
leaves its children's links to the freed block, it reports a broken link
after call 22 and exits 1.

**A function's locals as a frame above the caller's memory**
(`equiv/Equiv/Framed.lean`, `equiv/Equiv/FrameSteps.lean`,
`equiv/Equiv/FrameTactic.lean`). The memory of a function's body is now
`framed m fr`: the caller's memory `m` with the list `fr` of its locals'
blocks after it, in the order the function makes them. A store into a
local changes one element of `fr` (`framed_store`, and `framed_store_pass`
in a pass of a loop), and a load reads one. The caller's blocks stay as
they were (`sameOld_framed`), so what the statement says of them holds in
the frame: the static objects, the talloc parent and a talloc `bstr`
(`staticsReady_framed`, `tallocParent_framed`, `taBstr_framed`,
`taFits_framed`). A `bstr` built over a local array is a view of the
port's slice of it (`isBstr_view`, `framed_region_fill`). Where the frame
ends after a callee grew a talloc buffer of the caller, the memory is the
one the caller's statement gives (`frame_end`). C's arithmetic on `int`
either is undefined or has the value of the mathematical operation
(`sadd32_ok` and the others, `op_err`), and a step that can only fail
undefined hands its value on (`agree_lift`, `pass_lift`). The tactics
`frame_load`, `frame_store`, `frame_add`, `frame_diff`, `frame_loadAgg`
and `c_op` each take one operation of the C side.

**`PUT_UTF8` into a local array, then appended** (`src/equiv/sides/utf8.rs`,
`equiv/Equiv/Utf8.lean`). `mp_append_utf8_bstr` writes a code point's
UTF-8 bytes into `char data[8]` with libavutil's `PUT_UTF8`: one byte
below 128; otherwise a first byte from `av_log2`, whose contract gives
the port's `mp_log2`, and a loop that writes the rest six bits at a time.
It then appends `(bstr){data, p - data}` with `bstr_xappend`. The port
fills an array of eight bytes the same way in a recursive loop and
appends the slice it filled. The template checks the shape: the sizes of
the five locals, what the C side does before, in and after its loop, the
one callee `bstr_xappend`, the one contract, and the port's loop. The
script is the callee's theorem, `loop_intro`, and `utf8_append` with the
names. The loop's invariant: the C side's output pointer is `data + n`,
the port's loop from the current state returns the final array and
count, the C side's `shift` holds the port's, and the memory is the
frame with the port's first `n` bytes in `data` (`fillBytes`). The
measure is `shift / 6`.

**A C string handed to the outside world**
(`src/equiv/sides/cstr_world.rs`, `equiv/Equiv/CStrWorld.lean`).
`mp_path_exists` and `mp_path_isdir` hand their C string argument to
the world's `stat`, with a local `struct stat` (144 bytes) for the
answer, and `mp_path_isdir` then reads `st_mode` at byte 24. The port
calls the world's `stat` on `cstr` of its slice. Their shape started at
tier 2, which has no step for a call of the world. A statement that
takes a C string, no `bstr`, the world and no allocation now starts at
the struct tier, whose `host_call` takes the call through the contract
(`Equiv.Host.stat`). The struct tier gets five steps for it. The
generator puts `isCStr_world` in the theorem's list: `IsCStr` is the
bytes with their NUL, a pointer that is not NULL, and the port's `cstr`
of the bytes, which is their content before the first NUL, held as a C
string, with no NUL byte in it. The port's `cstr` stays folded, so that
this fact rewrites the port's call. `local_cstr` gives `IsCStr` of the
content at the memory of the call, past the local the function pushed,
as the contract takes it. `local_unwrap` and `local_map` bring the C
side's `return stat (..) == 0`, a call whose answer is mapped before the
rest, to the form `host_call` takes. `local_iff` puts the contract's
`y.1.1 = true ↔ r = 0` as the test of the answer's bits, where the goal
compares it with what the C side returns. `local_unchanged` shows that
the memory at the end is the caller's: only the local changed, and it
ended.

**`stream/`'s `mp_split_proto` runs to its last call, and stops there**
(`src/equiv/sides/linked.rs`, `src/equiv/views.rs`). The linked path took
no C side that reaches a loop. It now takes one whose loops are all in
callees of the first selection, with each callee's theorem as its step,
and the run up to a linked call that loops takes the store form, as for
a callee of the same selection (`views::adjust_linked`). The script runs
to the leaf of the call of `bstr_split_tok` and stops there: `call_step`
refuses the callee, "`Misc.Misc.Bstr_c.bstr_split_tok` has a loop: its C
side is not the same at every fuel" (2,507,870 of 3M heartbeats,
176 s). The leaf needs the bind under a fuel bound (`ev_bind_mono`) that
`misc/`'s copy gets from `ev_call` on the loop path; the linked path's
leaves have no such step yet.

**What closed.** Each with the try that proved it (`--jobs 1`). A
theorem's count is its file's sum, which proves its callees again as
steps:

| Theorem | Tier | Heartbeats | Time |
| --- | --- | ---: | ---: |
| `misc/` `bstr_decode_hex` | loop | 914,543 of 3M | 72.1 s |
| `misc/` `mp_append_utf8_bstr` | loop | 2,011,364 of 3M | 127.3 s |
| `misc/` `mp_path_exists` | struct | 26,153 of 4M | 4.9 s |
| `misc/` `mp_path_isdir` | struct | 35,547 of 4M | 4.7 s |
| `stream/` `bstr_decode_hex` | loop | 878,927 of 3M | 64.4 s |
| `stream/` `mp_append_utf8_bstr` | loop | 2,019,029 of 3M | 127.4 s |

**Open, and why.** The round's other targets, in the brief's order, then
`misc/`'s other open theorems:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `write_json_str` | The allocation tier: `simp` makes no progress; 1,547,580 of 4M heartbeats, 82 s | Two loops, one inside the other; the outer one calls `bstr_xappend` and `bstr_xappend_asprintf`. `bstr_xappend_asprintf` has no theorem (below), so the escapes `\%c` and `\u%04x` have no step, and as the C side reaches `vsnprintf`'s contract, no loop template is tried |
| `bstrtoll` | The loop tier: its file states `bstr_lstrip`'s theorem again with where its view lies (`SameBlock [str] r`), and that proof's leaf leaves the `SameBlock` unproved; 707,123 of 3M, 56 s. Its own run then stops at the C side's `memcpy` into its local `buf` | `bstr_lstrip`'s theorem, stated again with where its view lies, needs its loop leaf to show that the view it returns lies in `str`'s block (`SameBlock [str] r`). The run then needs a step for `memcpy` of at most 50 bytes of the view into the local `char buf[51]`, a contract for `strtoll` on that local (with a checker), and `rest` cut at `endptr - buf`. This round's frame steps take the stores into `buf` and the `bstr` built after it, not `memcpy` or `strtoll` |
| `mp_parse_escape` | The loop tier, its one try in this round's search: its file stops with the same first error as `bstrtoll`'s, in the theorem of `bstr_lstrip` stated again with where its view lies; 5,068,394 heartbeats over the file, 283 s. Before, the allocation tier took the first of the C side's seven locals (`Mem.alloca`) and stopped at the second | Seven locals, and callees that reach `strtoll` (`bstrtoll`, three calls) and `av_log2` (`mp_append_utf8_bstr`). With `mp_append_utf8_bstr` proved, `bstrtoll` is the callee left without a theorem; then each call needs its step at the caller's locals, which the frame steps give for stores and loads only. As the C side reaches contracts, the generator takes the contract path, which tries no loop template |
| `mp_append_escaped_string` | The allocation tier: `simp` makes no progress, near the end of its budget; 3,971,822 of 4M, 148 s | Its loop, in `mp_append_escaped_string_noalloc`, which the port has no function for, calls `mp_parse_escape`, open above |
| `mp_dirname` | The loop tier: the script leaves the C side's call of `mp_basename` ("The main goal is .."); 738,341 of 3M, 60 s | The port calls `bstr0(path)` before `mp_basename`, and the C side does not: a step for a call on one side only. Then `mp_basename`'s theorem on the port's slice, the pointer difference from `CTail`, the fact that the length kept is at most the content's (`TailFrom`, `Equiv/Views.lean`), and the `bstr` the C side builds in its local |
| `bstr_split` | Tier 2, at the C side's loop (`forIn`); 183,234 of 4M, 12 s | Its statement has a slot (`rest`), and for such a statement only callee steps and the slot loop template are tried. It needs a template for its own loop, which counts the leading bytes of `str` that the C string `sep` holds (`strchr`), then `bstrcspn`'s theorem as a step, and the steps `bstr_split_tok` has for its two outputs |
| `bstr_sanitize_utf8_latin1` | The allocation tier: the run stops at the first store into its locals (`Mem.storeBytes`), before the loop; 110,261 of 4M, 10 s | Its loop grows the local `bstr new` through `bstr_xappend` and `mp_append_utf8_bstr`, and moves the local `left` through `bstr_decode_utf8`. The three now have theorems, and the frame steps of this round take the stores into the locals. What is missing is a loop template for a loop that grows a local talloc `bstr` through callees, against the port's loop over `(new, replaced, first_ok)`. As the C side reaches `av_log2`'s contract, the generator takes the contract path, which tries no loop template |
| `bstr_validate_utf8` | Tier 2, at the C side's loop (`forIn`); 12,131 of 4M, 3 s | Two loops of its own (the outer one calls `bstr_decode_utf8`, the inner one checks the bytes of a cut sequence), and each loop template takes one loop |
| `json_write`, `json_write_pretty`, `json_append_str` | Not generated: no template for `char **dst` against `Vec<u8>` | A relation of `char **dst`, a talloc C string that grows, to the port's `Vec<u8>`, whose length the port finds with `strlen`. `json_write` and `json_write_pretty` also need `json_append`'s theorem, and `json_append` takes an `mpv_node` tree, which only the comparison template takes. Not worked on this round |
| `bstr_xappend_asprintf`, `bstr_xappend_vasprintf` | Not generated: "parameter lists differ", and a `va_list` against a slice | The relations exist (`Equiv.Contract.ArgsAre`, `VaHolds`, used by `vsnprintf`'s checked contract). Missing, as in "Status after the growth round": an argument template that binds `ArgsAre` for C's `...` and `VaHolds` with `ArgsAre` for a `va_list`; a result template for the port's `Result<i32, PrintfError>` against C's `int`; steps for the model's `VaList` operations, which no tier has; and the two calls of `vsnprintf` in `bstr_xappend_vasprintf`, each through the contract. Not worked on this round |
| `canonicalize` | Tier 2, at `UInt.div` in the C side's `bsearch`; 76,899 of 4M, 7.5 s | `bsearch` over the static table `langmap`, with `lang_compare` as its callback: no loop template takes a bisection, and no relation covers a static table of structs |
| `mp_mkdirp` | The struct tier, which it now starts at as `mp_path_exists` does: unsolved goals at the C side's inlined call of `mp_path_exists`; 17,027 of 4M, 4.0 s | The call of `stat` sits under a `map` inside a `bind`, which neither `local_assoc` nor `local_map` takes. Past it, the port's `mp_path_exists` takes `cstr` of the content again, which needs `cstr` of a slice with no NUL byte. Then its loop writes into a copy it allocated (`talloc_strdup` with no parent) and calls `strchr` and the world's `mkdir` on each turn: the struct tier has no loop rule, and no loop template writes, allocates or calls the world |

**Checked**
by the round's search of each selection after the merges
(`achates equiv --prove`, `--jobs 1`): `misc/` took 80 outcomes from
the cache and searched 7 theorems again, the 4 that close and
`mp_parse_escape`, `canonicalize` and `mp_mkdirp`; `stream/` took 30
from the cache and searched 73. The container restarted after 12 of
`stream/`'s 73 tries; the search, run again, took the 10 that had
ended from the cache and tried the other 63, among them the 2 that the
watchdog had stopped. The spell check then asked for other names of
four hypotheses in `Equiv/Fill.lean` and `Equiv/Utf8.lean`, which
changed the keys of the theorems whose files import them. A third run
tried those again, `bstr_decode_hex` and `mp_append_utf8_bstr` in each
selection, with the four tries the watchdog stops: the same outcomes,
within 10 heartbeats. The table "What closed" gives that run's tries.
Also by the search of each closed theorem alone
(`--only`, `--prove`, `--jobs 1`), before the merge of the indirect
round and after it; by `#print axioms` in each proof (`propext`,
`Classical.choice` and `Quot.sound`, no more); by the unit tests of the
two templates (`src/equiv/sides/fill_tests.rs`,
`src/equiv/sides/utf8_tests.rs`), each with C and port test data that
its checks refuse when one step is changed, and of where the C string
steps apply (`src/equiv/sides/cstr_world.rs`); by `parents_check.c`
with and without its planted bug; by a build of every committed proof,
one module at a time under the watchdog, then of the whole project
(`lake build`); and by `./gates code`, its tests with
`RUST_TEST_THREADS=1` and its coverage step run again with a `target/`
to write its report into, and `./gates hygiene`, whose link check fails
only on github.com's 403s.

**Costs.**
The `misc/` search took 9 minutes, and its peak was 1.31 GB. The
`stream/` search took about 70 minutes before the restart and 95
after it. The third run took 4 minutes in `misc/` and 28 in
`stream/`, 22 of them in the four tries the watchdog stops. The watchdog stopped the same four tries it
stopped after the integ round, each at 3 GB: `stream_read_unbuffered`,
`stream_seek_unbuffered`, `stream_concat.c`'s `fill_buffer` and
`ring_copy`. Alone, `mp_append_utf8_bstr` peaks at 0.94 GB, and the
library's new modules build in under 10 s each.

**`SEARCH_VERSION`** is unchanged. The round adds library files that only
the new templates' attempts import (`Equiv/Fill.lean`,
`Equiv/FillTactic.lean`, `Equiv/Parents.lean`, `Equiv/Framed.lean`,
`Equiv/FrameSteps.lean`, `Equiv/FrameTactic.lean`, `Equiv/Utf8.lean`,
`Equiv/CStrWorld.lean`), whose text enters those theorems' keys.

## Status after the third ring round: 73 of 87 proved

This round, the third ring round (`equiv-ring3`, from 38c595a), went on
with `stream/`'s ring and the read and seek family. It made the step for
`__assert_fail`, and a theorem now imports the module of a callee that
the last search proved, where it proved the theorem as the caller states
it, in place of proving it again. It merged the indirect round (585222a)
early. `misc/` is at 73 of 87, as at 38c595a. `stream/` is at 66 of 103.
It was at 63 of 102 at 38c595a. The indirect round adds `stream_cb.c`'s
`seek`, `get_size` and `s_close` (one of them a new theorem). This
round closes none of its target theorems. Its search proves
`stream_drop_buffers` and `stream_rebase_position` again (below). The
port is unchanged. There is no new hypothesis, contract or checker.

| Selection | Integ round (38c595a) | Indirect round (merged) | Now |
| --- | ---: | ---: | ---: |
| `misc/` | 73 of 87 | 71 of 87 | 73 of 87 |
| `stream/` | 63 of 102 | 64 of 103 | 66 of 103 |

The indirect round started before the integ round, so its search had
neither the second ring round's steps nor the locals round's library.
There `stream_drop_buffers` and `stream_rebase_position` ran out of
heartbeats (4,013,955 and 4,011,889), and its `tiers.json` records
them so. This round's search tried both again, with both rounds' steps,
and proved both. No theorem proved at 38c595a or at 585222a is lost.
No proof depends on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`.

| Proved again | Tier | Heartbeats | Seconds | Its module's build |
| --- | --- | ---: | ---: | --- |
| `stream_drop_buffers` | struct | 2,607,149 | 203.5 | 206 s, 2.81 GB |
| `stream_rebase_position` | struct | 2,672,012 | 211.0 | 206 s, 2.89 GB |

Both modules build close to the watchdog's 3 GB. A change that makes
either proof heavier will stop its build.

The search ran twice. A callee the search proves is a step of its
callers only in the next search, which reads it from the cache. So the
second search took `stream_drop_buffers` as a step of
`stream_seek_unbuffered` and `stream_read_partial`, and tried those two
again, and `ring_copy`, whose try the watchdog had stopped. It took the
other 100 theorems from the cache.

**What changed.**

* **The step for `__assert_fail`** (`equiv/Equiv/Assert.lean`). The C
  model's `__assert_fail` reads its three strings (the condition, the
  file and the function) with `cstr` before it throws `assertFail`, and
  `cstr` is `unsupported` on a byte that is no defined byte. So the step
  needs the three strings at the call. `StaticAt m b` says that block
  `b` of `m` is live and read-only and holds a C string from its start.
  It holds in the memory `Statics.init` leaves (`StaticStr.at`), and the
  struct tier's C side keeps it: a defined write reaches no read-only
  block (`StaticAt.ne_of_access`), and a block pushed, a block ended
  that is not `b`, and a call of the world (`Unchanged`) leave it. With
  the three strings' `StaticAt`, the C side's `__assert_fail` stops with
  `assertFail` (`run_assert_fail`). `assert_step`, a case of
  `struct_case`, takes that stop at a call of `__assert_fail` on the C
  side, and it agrees with exactly the port's failures
  (`agree_assert_fail`, `agree_assert_ok`).
* **The selection's strings module** (`src/equiv/asserts.rs`,
  `equiv/stream/StreamEquiv/Strings.lean`). Following `Statics.init` to
  one block (`eff_run`) costs about 600,000 heartbeats and 1.1 GB, so a
  theorem cannot pay it for each string it needs. The generator writes
  one module for a selection, with one theorem for each string literal
  that a call of `__assert_fail` passes: `cstr_<b> : Equiv.StaticStr
  <Statics>.init <b>`, proved once, when the module is built. `stream/`
  has 34 such strings and `misc/` 79. Each proof keeps its run of `init`
  in memory until its module is written: `misc/`'s 79 in one module
  passed the watchdog's 3 GB after 46 s, and `stream/`'s 34 took 1.85 GB.
  So the generator writes the theorems in parts of at most 8
  (`Strings/Part<k>.lean`), each built on its own: `misc/`'s 10 parts in
  19 to 27 s at 0.9 to 2.3 GB, `stream/`'s 5 in 6 to 12 s at 0.3 to 0.6
  GB. `Strings.lean` imports the parts. A theorem whose unfolded C
  definitions call `__assert_fail` imports `Equiv.Assert` and the
  strings module, and their text enters its key. The parser gives a
  definition written on one line no body, and the generator first read
  a string's block from the body, so it found no string. It reads the
  block from the definition's line now (`block_of`), and its test builds
  the definitions with the parser from the emitter's text.
* **A callee proved as stated is imported**
  (`src/equiv/sides/pointers.rs`). A theorem whose C side calls through
  a member of a struct of function pointers (a dispatch) took the
  theorems of the member's backends as steps, and its file stated and
  proved each of them again (`<theorem>.callee_<backend>`). In
  `stream/`'s open file there were 189 of them, 9 for each of
  `stream_read_unbuffered` and `stream_seek_unbuffered`. Now, where the
  last search proved the callee's theorem and its module in `Proved/`
  states the theorem exactly as the caller's goal states it now
  (`stated_alike`), the file imports that module and takes the theorem
  as a step (`have h_<callee> := @<namespace>.<callee>`). The module's
  text enters the caller's key. The open file now states no callee
  theorem again. A theorem the chain tier proved is not imported: its
  module states the chain's goal (`stream_get_size`), not the plain goal
  a caller takes, so its caller still unfolds it.
* **A function called by name is a step too.** A theorem with a
  dispatch also takes as a step each function it calls by name whose
  module states its theorem as now. `stream_tell` is now a step of
  `stream_seek`, `stream_seek_skip`, `stream_concat_seek`,
  `stream_read_complete` and `stream_skip_bom`, and `bstr_startswith0`
  of `stream_skip_bom`. None of these five callers was proved before,
  and none is proved now. `stream_drop_buffers` becomes a step of
  `stream_seek_unbuffered` and `stream_read_partial` only once the cache
  records it as proved, so only in the search after the one that proves
  it (the second search, above).

**Open, and why.**

| Target | This round's try | Where it stops, and what blocks it |
| --- | --- | --- |
| The step for `__assert_fail` | Made | Done |
| `stream_resize_buffer` | The search's try. Out of heartbeats at `whnf` (4,006,482 of 4M, 297 s) | `ring_copy`'s body, which it runs inline with any keep (next row). A scratch run with the step for `__assert_fail` was stopped by the watchdog at 3 GB after 705 s |
| `ring_copy` | Scratch runs, and the search's try. The search's try passes 3 GB (after 201 s, and after 208 s in the second search) | The library's struct tier passes 3 GB. With another split policy (below), memory stays under 1.9 GB and heartbeats stop it. The loop ends at about 3.16M of its 4M, and the 21 false goals left need at least 0.76M more |
| `stream_seek_unbuffered` | Its callees' theorems imported. First search, out of heartbeats at `whnf` (4,006,274 of 4M, 204 s). Second search, with `stream_drop_buffers` as a step, stopped by the watchdog at 3 GB after 162 s | Heartbeats in the struct tier's loop with `stream_drop_buffers` unfolded, and memory with it as a step (below) |
| `stream_read_unbuffered` | Its callees' theorems imported. Out of heartbeats at `whnf` (4,016,643 of 4M, 252 s) | Heartbeats in the struct tier's loop. Memory no longer stops it (below) |
| `stream_concat.c`'s `fill_buffer` | The search's try only | As in "Status after the second ring round", false as stated, since its sub-streams have no relation. Its try no longer passes 3 GB. A `simp` passes its step limit after 257,174 heartbeats (30 s) |
| `stream_lavf.c`'s `fill_buffer` | Not tried | As before: the statement gives the buffer as a `Region`, and the `avio_read_partial` contract takes its bytes writable. A `Writable` hypothesis in words, with a checker, is not made |
| `stream_cb.c`'s `fill_buffer` | Not tried | As in "Status after the indirect round": the stream's facts across the client's `read_fn`, which writes the buffer |
| The read and seek family (10) | The search's tries only | False as stated (reason 8 below). A change to the port alone does not make the statements true |

**`ring_copy`, where it stops.** The search's try passes 3 GB in one
`bv_close`, on a branch where the port's second `copy_from_slice` fails
because the lengths of its two slices differ. In this round's scratch
runs (`Open.lean`'s statement, with the struct tier's script and a
different `split_refute`), that branch is cheap to refute at the level
of numbers: `simp` turns the slice lengths and the port's `usize`
arithmetic into `Nat`, and `omega` closes it, about 20,000 heartbeats
for each. The policy that does it: a branch where the port does not
fail is refuted only by a cheap `simp` (at most 20,000 heartbeats), else
kept for the end. On a branch where the port fails and the C side does
not, a split on a slice's length is refuted in numbers, and any other
split by `simp`, `simp_all`, then `bv_close` with at most 150,000
heartbeats, else kept. Then the loop ends at about 3.16M heartbeats, at
1.4 to 1.9 GB, with 31 goals. After the frames, 29 are left: 21 `False` goals,
6 `Region` goals and 2 `UnchangedIn` goals with two writes. The 21 are
the port's index and slice checks on paths where C's `memcpy` was
defined. A new step gives the ring's numbers from each defined access
to it (`RingAt.access_facts`: the offset and the end of the access are
within the ring, whose length is `mask + 1` and at most 2^29). With
those facts `bv_close`, at most 300,000 heartbeats each, refutes 13 of
the 21, for about 0.76M heartbeats in all (9,000 to 176,000 each). The
other 8, the checks of the second copy, stop at 47,000 to 125,000
heartbeats each. So the tier's loop and the 13 alone take about 3.9M of
the struct tier's 4M, before the 8, the `Region` goals and the
`UnchangedIn` goals. The policy is not in the library: it changes every
struct theorem's splits, and it does not close `ring_copy`. What would:
a step that copies a slice within a ring at the port's level, as one
`memcpy` against one `copy_from_slice`, so that the loop does not split
on each check of each copy.

**`stream_seek_unbuffered` and `stream_read_unbuffered`.** Until this
round each file proved the theorems of its 9 callees again before its
own. At 38c595a the watchdog stopped both tries at 3 GB (after 454 s and
434 s). Now each file imports the 9 modules. The search counts a try's
heartbeats over all the theorems of its file (`equiv_budget` logs each
one's), so the indirect round's counts (7.56M of a 4M budget) held the
callees' proofs too. In this round's first search both tries run out of
the struct tier's 4M heartbeats at `whnf`, and the watchdog stops
neither. `stream_read_unbuffered` takes 252 s, not 478 s.
`stream_seek_unbuffered` takes 204 s, with `stream_drop_buffers`
unfolded. That search proved `stream_drop_buffers`, so in the second
search `stream_seek_unbuffered` took it as a step. That try passed 3 GB
after 162 s. So the step makes the try heavier, not lighter. Why is not
measured. `stream_drop_buffers` calls `stream_resize_buffer(s, 0, 0)`,
so with it unfolded the try also runs that body with no keep. Where the
loop's heartbeats go in either theorem is not measured either. A
profile of one try is the next step, before another step for them.

The same imports make every try with a dispatch cheaper. The table
gives the last try of each such open theorem. The indirect round's
counts hold the callees' proofs, and this round's do not.

| Theorem | Indirect round's search | This round's first search | Second search |
| --- | --- | --- | --- |
| `stream_read_unbuffered` | out of heartbeats, 7,562,011 heartbeats, 478 s | out of heartbeats, 4,016,643 heartbeats, 252 s | from the cache |
| `stream_seek_unbuffered` | out of heartbeats, 7,561,589 heartbeats, 451 s | out of heartbeats, 4,006,274 heartbeats, 204 s | stopped at 3 GB, 162 s |
| `stream_seek` | out of heartbeats, 7,862,263 heartbeats, 328 s | out of heartbeats, 4,307,401 heartbeats, 109 s | from the cache |
| `stream_skip_read` | out of heartbeats, 7,559,614 heartbeats, 468 s | out of heartbeats, 4,004,461 heartbeats, 182 s | from the cache |
| `stream_read_char_fallback` | unsolved goals, 6,778,830 heartbeats, 474 s | unsolved goals, 3,283,977 heartbeats, 220 s | from the cache |
| `stream_read_more` | unsolved goals, 6,420,226 heartbeats, 403 s | unsolved goals, 2,852,505 heartbeats, 145 s | from the cache |
| `stream_peek` | unsolved goals, 5,131,380 heartbeats, 370 s | unsolved goals, 1,584,771 heartbeats, 137 s | from the cache |
| `stream_read` | unsolved goals, 4,913,075 heartbeats, 374 s | unsolved goals, 1,338,953 heartbeats, 117 s | from the cache |
| `stream_read_peek` | unsolved goals, 4,697,637 heartbeats, 333 s | unsolved goals, 1,138,870 heartbeats, 99 s | from the cache |
| `stream_write_buffer` | unsolved goals, 4,693,209 heartbeats, 350 s | unsolved goals, 1,148,512 heartbeats, 87 s | from the cache |
| `stream_read_partial` | out of heartbeats, 7,560,627 heartbeats, 468 s | `simp` step limit, 1,675,801 heartbeats, 53 s | out of heartbeats, 4,005,941 heartbeats, 194 s |
| `stream_aes_ctr_seek` | `simp` step limit, 3,745,522 heartbeats, 319 s | `simp` step limit, 194,366 heartbeats, 25 s | from the cache |
| `stream_slice_seek` | `simp` step limit, 3,730,467 heartbeats, 278 s | `simp` step limit, 178,933 heartbeats, 28 s | from the cache |
| `stream_concat_seek` | `simp` step limit, 3,736,529 heartbeats, 269 s | `simp` step limit, 186,063 heartbeats, 29 s | from the cache |
| `stream_skip_bom` | `simp` step limit, 3,704,662 heartbeats, 268 s | `simp` step limit, 153,445 heartbeats, 20 s | from the cache |
| `stream_seek_skip` | `simp` step limit, 3,708,384 heartbeats, 243 s | `simp` step limit, 156,213 heartbeats, 16 s | from the cache |
| `stream_read_complete` | `simp` step limit, 3,615,052 heartbeats, 234 s | `simp` step limit, 59,423 heartbeats, 9 s | from the cache |
| `stream_slice_fill_buffer` | `simp` step limit, 3,621,903 heartbeats, 224 s | `simp` step limit, 66,415 heartbeats, 8 s | from the cache |
| `stream_concat_fill_buffer` | stopped at 3 GB, 1,880,739 heartbeats, 262 s | `simp` step limit, 257,174 heartbeats, 30 s | from the cache |

"`simp` step limit" is the error ``simp` failed: maximum number of steps
exceeded`` from a step of the script that is not under `try`. The 7
that stopped so before stop so again, now within 30 s. Which `simp` of
the struct tier it is was not measured. The two `simp only` steps
before its loop are the ones not under `try`. With `stream_drop_buffers`
as a step, `stream_read_partial` gets past it and runs out of heartbeats.

**The read and seek family, reason 8.** `stream_read_more` reads into
the stream's own ring: `stream_read_unbuffered(s, &s->buffer[pos],
read)` (`stream.c` line 584), which calls `s->fill_buffer(s, buf, len)`
with that pointer. The port cannot lend the stream and a slice of its
ring at once, so it takes the ring out of the stream
(`core::mem::replace`), fills a slice of it, and puts it back. The
statements of `stream_read_unbuffered` and of each backend's
`fill_buffer` take the stream's relation `Rel_stream m s v_s`, whose
`RingField` relates the C ring to the port's `buffer`, and
`Apart_stream m s v_s buf len`, whose `FieldApart` at offset 216 says
that the buffer `buf` shares no byte with the port's `buffer.len()`
bytes of the ring. With the port as it is, `Rel_stream` is false at the
call: the port's stream holds an empty `buffer` there, and `RingAt`
takes a ring of `mask + 1` bytes. A port that kept the ring in the
stream (a split borrow of the ring and the stream's other members)
would make `Rel_stream` hold at the call, but then `Apart_stream` is
false, since C's `buf` is in the ring. So the change is to the
statements, not to the port: a relation of a stream without its ring
(`Rel_stream` without `RingField`, and `Own_stream` and `Apart_stream`
without the ring's facts), which the callees that do not touch the ring
take. `stream_read_more` then gives the ring's bytes around the call:
those outside the buffer are unchanged, by the callee's `UnchangedIn`.
Each backend's `fill_buffer` reads its own state, not the ring, and its
frame already names only the stream's struct and the buffer. This is not
made.

**Checks.** The final `lake build` of the library passes (4227 jobs),
with both selections' `Proved/` modules and the strings modules and
their parts. Each `Proved/` module checks its proof's axioms with
`#guard_msgs`, and `tiers.json` records no axiom for any proof but
`propext`, `Classical.choice` and `Quot.sound`. No module of the library
or of the outputs uses `sorry`, `native_decide`, `bv_decide` or `axiom`
outside a comment. `./gates code` passes (format, lint, doc, tests,
coverage, cognitive, file-length). `./gates hygiene` passes but for the
link check, whose only errors are 8 links to github.com that answer 403
from this machine.

The stream pilot test failed in this round's first run of the gates.
It wrote the outputs without the selection's own proofs, so its
`stream_aes_ctr_get_size` stated its callees' theorems again. The pilot
tests now copy those proofs into their bridge first, as the search reads
them, and they compare the strings modules and parts too. A line
planted in a strings part makes the `misc/` test fail. The new unit
tests are `the_literals_an_assert_passes_by_block` (it fails with the
old reading of a block from a definition's body),
`the_module_proves_each_block_once`,
`a_part_proves_at_most_eight_literals`,
`a_proof_of_the_same_statement_is_alike` and
`a_changed_hypothesis_or_another_theorem_is_not`. The move of the
strings module's methods to `sides/modules.rs` changes no output. The
binaries before and after it write the same bytes for `stream/` without
`--prove`.

## Status after the integ round: 73 of 87 proved

This round, integ, merges three rounds that ran side by side and
searches both selections once with all their changes: the locals round
("Status after the locals round"), main at the open2 round (4590c38,
"Status after the open2 round") and the second ring round
(`equiv-ring2`, 1ee868b, "Status after the second ring round").
`misc/` is at 73 of 87, as after the locals round. `stream/` is at 63
of 102: the locals round's 60, `stream_bstr_open2` from the open2
round, and `stream_drop_buffers` and `stream_rebase_position` from the
second ring round. No theorem that any of the three proved is lost. The
port is unchanged, and this round adds no hypothesis, contract or
checker.

| Selection | Locals round | Open2 round | Second ring round | Now |
| --- | ---: | ---: | ---: | ---: |
| `misc/` | 73 of 87 | 71 of 87 | 71 of 87 | 73 of 87 |
| `stream/` | 60 of 101 | 61 of 102 | 41 of 73 | 63 of 102 |

The second ring round started before the statics and opens rounds, so
it stated fewer `stream/` theorems.

| Theorem | Tier | Heartbeats | Seconds | Peak of its module's build |
| --- | --- | ---: | ---: | ---: |
| `stream_bstr_open2` | struct | 691,491 | 50.5 | 1.00 GB |
| `stream_drop_buffers` | struct | 2,556,749 | 222.0 | 2.80 GB |
| `stream_rebase_position` | struct | 2,620,907 | 198.2 | 2.86 GB |

The second ring round measured 2.54M and 2.61M heartbeats for the last
two, with scratch runs of 2.8 to 2.9 GB. With the locals round's and the
open2 round's library beside its steps they stay under the watchdog's
3 GB.

**The merges.** Each conflict was in the docs, in the generated outputs
(regenerated here), or in one doc comment
(`src/equiv/sides/modules.rs`, which now names both `LocalSlot` and
`Open2`). `SHAPE_MODULES` keeps the locals round's `LocalSlot`; the
open2 round adds its modules through `opened::opens`, not through that
list. `Equiv.lean` keeps the second ring round's rule: the root imports
`Equiv.RingSteps`, and only a theorem that takes `Rebuffered` imports
`Equiv.Rebuffer`.

**A name two rounds declared.** The open2 round's `Equiv/Open2.lean`
and the second ring round's `Equiv/RingSteps.lean` both declare
`Equiv.obj_bne_null`, with the same statement. `Open2` imports
`RingSteps`, so after the merge `Open2` did not build ("has already
been declared"). No textual conflict showed it. `Open2` now takes the
lemma from `RingSteps`, where it is `@[simp]`. `stream_bstr_open2`'s
script names it, and its proof still closes.

**The searches.** `misc/` took all 87 outcomes from the cache: its keys
hash the closure of the library's main modules (`LIBRARY` in
`src/equiv/project.rs`), and neither the open2 round nor the second
ring round changed a module in it. Each of its 73 proof modules was
built again against the merged library, one at a time, before the
search. `stream/` was searched in full, all 102 theorems at `--jobs 1`
(171 minutes, with two other searches running on the machine). Four
tries passed 3 GB and were stopped, the same four as in the locals
round: `ring_copy`, `stream_concat_fill_buffer`,
`stream_read_unbuffered` and `stream_seek_unbuffered`. Every open
theorem stops where it stopped in the locals round, except
`stream_read_partial`, which runs out of heartbeats at `whnf`, as in the
open2 and second ring rounds, where the locals round's `simp` passed its
cap of steps.

**Open, and why.** The 14 open `misc/` theorems are as in "Status
after the locals round". The 39 open `stream/` theorems are in the
first `stream/` table ("stream/, and theorems about a struct in
memory"), and where each stops in "Status after the second ring round"
(`stream_resize_buffer`), "Status after the locals round", "Status
after the opens round", "Status after the statics round" and "Status
after the reads round".

**Checks.** `lake build` of the whole package. A scratch file that
imports every module of `Equiv/`, `Equiv.Proved`,
`StreamEquiv.Structs` and `StreamEquiv.Proved` elaborates, so no two
modules declare one name. `#print axioms` of each of the 136 proved
theorems gives `propext`, `Classical.choice` and `Quot.sound` only.
`./gates code` and `./gates hygiene` pass, but for the link check,
which the sandbox's proxy answers with 403 for github.com.

## Status after the second ring round: 71 of 87 proved

This round, the second ring round, went on with the `stream/` theorems
that reach `stream_resize_buffer`, from where the reads round left them.
`stream_drop_buffers` and `stream_rebase_position` are proved, at the
struct tier (2,541,626 and 2,605,820 heartbeats). `misc/` is at 71 of
87, as before, and `stream/` at 41 of 73 (39 after the reads round). The branch starts from the reads round (50afafa, on main
6aa3337). It has not merged main 7f5fbdf, which does not have the reads
round yet. No theorem proved before is lost. The port is unchanged, and
no statement changed: there is no new hypothesis, contract or checker.

The two close by the struct tier's script as it was, with new cases of
its steps and closers. These are in `Equiv/RingSteps.lean` and
`Equiv/Rebuffer.lean`, which only the theorems that take `Rebuffered`
import. `stream_resize_buffer` waits on the step for `__assert_fail`,
which is not made, and on `ring_copy`'s splits (below). The other
targets were not tried this round; the reads round's notes on each
stand.

**What changed.**

* **A read after a call of the world** (`Equiv/RingSteps.lean`). After
  `MP_DBG`'s `mp_msg`, the C side reads the stream's members in the
  memory after the call, in which `ta_alloc_size` has pushed the new
  ring. The facts are about the memory before the call, and the call's
  contract relates the two (`Unchanged m0 m1`). `unchangedRun`, a `simp`
  procedure in `equiv_unfold`, takes a read (`Mem.load`, `Ptr.add` or
  `Mem.loadBits` of an object) in `m1`, or in `m1` with a block pushed,
  of a block that `m0` had: it is the same read in `m0`
  (`run_load_local`, with the block from `unchanged_get` or
  `unchanged_push_get`). That `m0` had the block comes from an `AddOk`
  or `AccessOk` of the memory `m0` is writes on (`blockLt?`). This is the
  reads round's design, as a `simp` procedure in place of a case of
  `struct_case`, so that it also reads the relation's members at the
  end. `access_call`, a case of the memory lemmas' discharger
  (`wr_disch`), gives an access in a memory built on `m1` (stores, blocks
  pushed and ended, then the call) from the same access in `m0`. `simp`
  reads a member after a store to it in the memory with the new ring
  pushed only with that access. `call_sizes` and `unchanged_sizes` give
  the arithmetic that `m1` has at least the blocks of `m0`
  (`unchanged_size`).
* **The old ring's end** (`Equiv/RingSteps.lean`). `ta_free_step` also
  states that the ring it frees is not the stream's block
  (`ring_ne_of_apart`, from the stream's `Own_` facts), so that `simp`
  reads the stream's members through the ring's end (`run_load_kill`).
* **The port's new ring** (`Equiv/RingSteps.lean`). `vec![0; n]` is its
  `n` zeros (`from_elem_u8`, in `equiv_unfold`). The vector steps of the
  port's `ring_copy` (`is_empty`, `deref_mut`) are unfolded once the C
  side has come to its result (`port_vec`), with the length of each
  ring (`ringAt_length`): a ring is not empty, so the port's branch for
  an empty one is refuted. When each `simp` of the loop unfolded them,
  `simp` passed its recursion limit on `stream_drop_buffers`.
* **A function inlined into its caller** (`map_call`).
  `stream_rebase_position` runs `stream_drop_buffers` inline in its own
  `do`, so its C side reaches `mp_msg` through nested binds. `map_call`
  now reassociates the C side's binds too (`bind_assoc`), so that
  `host_call` finds the call at the head of both sides.
* **Closers of a path that replaced the ring** (`Equiv/Rebuffer.lean`),
  each a case of `struct_close`:
  * `ring_new` is new. The reads round's macro called `ring_pow2`, a
    tactic with no rule, so it closed no goal. Now it carries the new
    ring's `RingAt` back from the end, through the stores, the old ring's
    end and the call, to the push (`ringAt_kill`, `ringAt_wr`,
    `ring_through`), and proves the premises of `ringAt_push_new` there.
    The talloc facts at the push are the old ring's, carried to it. The
    length is the rounding of the ask, which is at most 16 MiB
    (`h_s_ask`): a power of 2 at most `ringMax`, whose sign extension and
    mask are exact (`ring_round`).
  * `region_call_frame` takes a region or an optional C string of the
    stream (`url`, `path` and the other members `Own_stream` keeps
    apart) through the stores apart from it, the blocks pushed, the old
    ring's end and the call. Apart from the old ring: the stream's
    `RingApart` facts, which `own_facts` did not take, taken at the
    members' pointers (`ring_aparts`), then `region_kill_ring` and
    `optRegion_kill_ring` (`ring_kill_region`). Through the call: the
    call's contract (`region_through`).
  * `ring_shrink` takes the path that keeps the ring. There
    `stream_drop_buffers` sets `buf_end` to 0, so the ring after has
    fewer bytes defined than the ring before: `RingAt` at its own end
    (`ringAt_take`).
* **What `Equiv.lean` imports.** `Equiv/Rebuffer.lean` now imports
  `Equiv.Host` (for `region_carry`) and `Equiv.Round`, which import the
  stream port's translation. `Equiv.lean` imported `Equiv.Rebuffer`, so
  `misc/`'s library would have imported that translation too. It now
  imports `Equiv.RingSteps` in its place, and the stream proofs and
  attempt files that take `Rebuffered` build `Equiv.Rebuffer`.

**Open, and why.**

Each try below is this round's, from the search that wrote the outputs,
with the reads round's try of the same theorem in brackets. "Not tried"
means that this round made nothing for it; the search still ran it.

| Target | This round's try (the reads round's) | Where it stops, and what blocks it |
| --- | --- | --- |
| A step that reads an older block after a push | Made: `unchangedRun` and `access_call` | Done |
| `stream_drop_buffers` | **Proved** at the struct tier: 2,541,626 heartbeats, 208 s (out of heartbeats: 4,040,163, 278 s) | Done |
| `stream_rebase_position` | **Proved** at the struct tier: 2,605,820 heartbeats, 211 s (out of heartbeats: 4,052,565, 254 s) | Done |
| The step for `__assert_fail` | Not made | The C model's `__assert_fail` reads its three static strings, and a static string's bytes cost about 600,000 heartbeats and 1.1 GB each to prove (below) |
| `stream_resize_buffer` | Out of heartbeats: 4,008,725, 310 s (the same: 4,006,233, 246 s) | The step for `__assert_fail`, and `ring_copy`'s splits, which the C side runs inline with any keep (below) |
| `ring_copy` | Not tried. Stopped at 3 GB after 227 s (the same, after 186 s) | Inside one `bv_close`, on a false branch where the lengths of the second `copy_from_slice` differ ("Status after the reads round") |
| `stream_seek_unbuffered`, `stream_read_unbuffered` | Not tried. Stopped at 3 GB after 496 s and 548 s (the same, after 415 s and 428 s) | Their files prove 9 callee theorems again before their own (below) |
| `stream_concat.c`'s `fill_buffer` | Not tried. Stopped at 3 GB after 289 s (the same, after 239 s) | False as stated: its sub-streams have no relation ("Why each open theorem is open") |
| `stream_lavf.c`'s `fill_buffer` | Not tried, and not run again: its outcome comes from the cache (goals left at its call of `avio_read_partial`: 69,446 heartbeats, 8 s) | The statement gives the buffer as a `Region`, and the contract takes its bytes writable ("Status after the reads round", reason 3) |
| The read and seek family (10) | Not tried. Each ends as in the reads round, with up to 70,000 more heartbeats, but `stream_read_partial`: out of heartbeats, 7,623,988, 537 s (`simp` passed its cap of steps: 5,246,545, 328 s) | False as stated for reasons 3 and 8 of the read and seek round ("Status after the reads round") |

**`stream_drop_buffers` and `stream_rebase_position`, how they close.**
A scratch run of each alone, with the struct tier's script and a line
after each step, shows the path. The rounding, `map_call` and
`host_call` for `mp_msg`, `ta_alloc_step` and `ta_dbg_step` apply as in
the reads round. Then `unchangedRun` reads the stream's members in the
memory after the call, the C side runs `ring_copy` inline with a keep of
0, `ta_free_step` frees the old ring, and the C side stores the new
ring's members. For `stream_drop_buffers` the tier's loop ends at
2,500,789 heartbeats with two goals, the path that keeps the ring and
the path that replaces it. `split_conj` makes 18 goals of them, and the
closers close all 18 by 2,667,231 heartbeats (207 s, 2.82 GB at most).
`stream_rebase_position` is the same with one more store: its loop ends
at 2,556,124, and the closers end at 2,742,502 (208 s, 2.88 GB). With
the search's script as the search runs it, under 4M, they used
2,694,657 heartbeats (207 s, 2.81 GB) and 2,769,436 (232 s, 2.90 GB).
The search proved them with 2,541,626 and 2,605,820 heartbeats (208 s
and 211 s), and the watchdog stopped neither. Both are close to its 3
GB: a theorem that adds a step to either path may pass it.

**The step for `__assert_fail`, where it stops.** `stream_resize_buffer`
has six `assert`s (`stream.c` lines 294, 295, 301, 319, 320 and 321):
`keep >= s->buf_end - s->buf_cur`, `keep <= new` before and after the
rounding, and three on what `ring_copy` kept. The port asserts the same
six with `assert!`. On a path where one fails, the C side calls
`__assert_fail` with three static C strings: the condition, the file
and the function. The C model's `__assert_fail` reads all three
(`showCStr`, through `cstr`) and then throws `assertFail`, and the
port's side is a `fail`: the two agree (`Stop`). But `cstr` reads each
byte with `loadByte`, which is `unsupported` on a byte that is not a
byte, and `unsupported` agrees with nothing. So the step needs the bytes
of the three strings at the call. They come from `h_statics`
(`StaticsReady`): `static_region` proves one string's bytes by running
`Statics.init` (`eff_run`), as `host_call` does for `mp_msg`'s format
string, and on `stream_drop_buffers` that one proof costs about 600,000
heartbeats and 1.1 GB. The six asserts name 7 strings, and each path
that fails an assert needs 3, so proved in the theorem they would cost
more than its budget. The design: the generator writes a module of the
selection's static strings, with one theorem for each string that
`StaticsReady` gives its bytes (`IsCStr`, by `static_region`, once, when
the module is built), and the theorems that call `__assert_fail` import
it. Then a step: at `__assert_fail e f l fn` at the head of the C side,
with `IsCStr` of the three, the C side is `.error (.assertFail ..)`, by a
lemma like `run_strlen` of `Equiv/CStr.lean`; and the closer `Stop`
against the port's `fail`. `stream_read_unbuffered` and the read family
have `assert`s too.

**`stream_resize_buffer`, where it stops.** In the search it runs out of
its 4M heartbeats, as before (4,008,725, 310 s); no scratch run looked
further this round. Its paths that fail an `assert` need the step
above. Past the asserts,
it runs `ring_copy` inline with any keep, so the splits that pass 3 GB in
`ring_copy`'s own theorem come back here. On `stream_drop_buffers`,
whose keep is 0, the copy's branches cost little. So it waits on the
step for `__assert_fail` and on a cheaper refutation of `ring_copy`'s
slice lengths ("Status after the reads round").

**`stream_seek_unbuffered` and `stream_read_unbuffered`.** In the
search the watchdog stops both at 3 GB, as before. Their files prove the theorems of 9 backend functions again
before their own, as steps, which left 1.6 GB in use in the reads
round's scratch run. `stream_seek_unbuffered` also runs
`stream_drop_buffers` inline on success, and that path alone takes 2.7M
heartbeats and 2.8 GB in `stream_drop_buffers`'s own theorem.
`stream_read_unbuffered` has two `assert`s, which need the step above.
Next: the attempt file imports a callee's module from the same selection
in place of proving its theorem again, as `stream/` imports `misc/`'s
proved modules (`first_proofs`, `src/equiv/project.rs`). The module must
be built before the search tries the caller.

**Checked.** The outputs come from one search of each selection, as
`make equiv` and `make equiv-stream` run it but with `--jobs 1`, on this
branch, under the 3 GB watchdog. Before it, each proof module was
rebuilt alone, with no failure. `misc/`: 87 theorems, all from the
cache, as no file their attempts import changed; 71 proved, as in the
reads round. `stream/`: 73 theorems, 50 from the cache and 23 tried:
the 22 whose statements take `Rebuffered`, whose keys hold the text of
`Equiv/RingSteps.lean` and `Equiv/Rebuffer.lean`, and `ring_copy`, whose
stopped try the cache never takes. 41 proved: the 39 of the reads round
at the same tiers, and `stream_drop_buffers` and
`stream_rebase_position` at the struct tier, each on `propext`,
`Classical.choice` and `Quot.sound` only. Every proved module then built
again, with its check of axioms, and so did the whole project (`lake
build`). Before the search, scratch runs of the two theorems with the
search's script, on the built modules, closed with no error under the
watchdog (above). `Equiv/RingSteps.lean` and `Equiv/Rebuffer.lean`
build with their examples: `access_call` on an access after a call and
a block pushed, and its failure where no call is in the way. `./gates
code` and `./gates hygiene` pass, but for the link check, which
github.com refuses from this machine.

## Status after the indirect round: 71 of 87 proved

This round, indirect, gives Achates a way to state a call through a
pointer to a function the program does not define, the contracts of a
libmpv client's callbacks, and a third kind of contract: a C function
outside both selections paired with a function of the port that takes
the world. `misc/` is unchanged, at 71 of 87. `stream/` is at
64 of 103 (61 of 102 before): `stream_cb.c`'s `seek`, `get_size`
and `s_close` are proved. `s_close` is a new theorem: before, its call
through the client's pointer asked the linker for `av_free`. The port is
unchanged.

**A call through a pointer the selection does not know**
(`indirect` in `src/emit/expr/call.rs`). Achates emits a call through a
pointer as a `match` on the pointer: one arm for each function of the
selection with the pointer's C type, NULL undefined, and one arm for
any other pointer. That last arm was `unsupported`, which agrees with no
result of the port, so no theorem whose C side calls a client's
function could hold. The arm now calls a parameter of the definition, a
class named after the pointer's C type with its spaces taken out, with
the pointer and then the call's arguments:

```lean
def seek [Ext.«long(*)(void*,long)»] (fuel : Nat) (s : Ptr) (newpos : I64) : M I32 := do
  ...
  let t6 : I64 ← (match t4 with
    | Ptr.null => ub "call through a null pointer"
    | _ => Ext.«long(*)(void*,long)».call t4 t5 newpos_v)
```

A theorem takes the class as it takes an external function
(`[Ext.av_free]`, "Callees taken as parameters"). `Externals.lean`
documents each: "Calls through a pointer of C type `T` to a function the
selection does not define: the pointer, then the call's arguments". 17
emitted functions of `stream/` and 6 of `misc/` have such an arm; 53
and 18 take a class, for their own arm or a callee's.
`achates check` has no model of these classes, so it stubs them as it
stubs any callee it has no model of (`unsupported "the check has no
model of .."`): what it runs is what it ran before. Its runs against
the compiled C are below ("Checked").

**A client's callbacks** (`src/equiv/callbacks.rs`;
`equiv/Equiv/Host.lean`, "A client's callbacks"). A libmpv client adds
a protocol with an open function, which fills an `mpv_stream_cb_info`:
a cookie and five functions. `stream_cb.c` keeps the info at the start
of its `priv` and calls the functions through it, the cookie first. The
port keeps a `StreamCbInfo` instead: the number of the registration the
world made for the open, and for each function whether it is set; it
calls the world's method of the same name. A theorem whose C side calls
through such a pointer takes `cbs : U64 → Equiv.Host.Callbacks`, and
holds for every `cbs`: `cbs k` is what the client's open function put in
the `mpv_stream_cb_info` of the registration the port numbers `k`. The
stream's backend is related by `Backend_stream_cb`, generated into
`StreamEquiv/Structs.lean` (`CLIENTS` in `callbacks.rs`):

```lean
def Backend_stream_cb (cbs : Aeneas.Std.U64 → Equiv.Host.Callbacks) (m : Achates.Mem)
    (p : Achates.Ptr) (v : rmpv_stream.stream_h.Stream) : Prop :=
  ∃ q w, v.priv_ = rmpv_stream.backend.Priv.Cb w ∧ Equiv.FieldIs m p 80 Achates.Ptr q ∧
    Equiv.Host.CbInfoAt cbs m q w.info
```

`CbInfoAt cbs m q info` says that the info at `q` holds the cookie and
the five pointers `cbs` gives for the registration `info.id`, at bytes 0,
8, 16, 24, 32 and 40; that each function's pointer is NULL exactly where
the port's flag says the function is not set; and that none of them is a
function the model names (`Foreign`). The last is a hypothesis about
the client, in words: the client's functions are its own, none of the
functions whose address the program takes, which the model names
(`Ptr.fn`). In `stream/` those are 47 functions, each `static` in
mpv's `stream/`, which a client has no name for. It refutes the arms a
call through the pointer has for the selection's functions of the same
type (`foreign_fn`): `s_close`'s `void(*)(void*)` has one, for
`stream_aes_ctr.c`'s `priv_destructor`. The classes such an arm needs and
no other step does (`priv_destructor` calls `av_free`) are taken with no
contract (`arm_only` in `src/equiv/links.rs`): the client's call never
reaches them. `stream_cb.c` calls `read_fn`, `seek_fn` and `close_fn`
without a test for NULL. Where the client set none, the call through
NULL is undefined, which agrees with whatever the port does
(`run_ub`).

**New contracts** (`POINTER` in `src/equiv/callbacks.rs`), each a
hypothesis of a theorem whose C side calls through that member of the
info:

| Contract | The C call | The method | Premises | Claims |
| --- | --- | --- | --- | --- |
| `readFn` | `read_fn (cookie, buf, nbytes)`, the pointer at byte 8 | `read_fn` | `buf` holds the port's slice; `nbytes` is its length | the same result; writes no byte but the `nbytes` at `buf` (what `stream_cb.h` lets `read_fn` write); leaves there the slice the world gives back |
| `seekFn` | `seek_fn (cookie, offset)`, byte 16 | `seek_fn` | none | the same result; writes no byte |
| `sizeFn` | `size_fn (cookie)`, byte 24 | `size_fn` | none | the same result; writes no byte |
| `closeFn` | `close_fn (cookie)`, byte 32 | `close_fn` | none | returns where the method returns; writes no byte |

In each, the C call is the one through the pointer and with the cookie
that `cbs` gives for the registration `info.id`, and the method is the
world's for `info`. The client's memory is not the model's: the port
keeps the client's state in the world, so a write there is no write of
the model's memory, as for the kernel's ("The outside world").

The dispatchers keep ruling `stream_cb.c`'s variant out
(`Backends_<function>`, where the `Cb` variants imply `False`): a
pointer contract joins only a theorem whose statement takes `cbs`, and
none of theirs does. A dispatcher that also covers a client's stream
would take `cbs` and `Backend_stream_cb` in that arm.

**Checked against the compiled C.**
`docs/research/contract-check/client_cb_check.c` links mpv's
`libmpv.a` (the build the emitted C is checked against), registers a
scripted client with `mpv_stream_cb_add_ro`, opens a stream of its
protocol with `stream_info_cb`, and checks the layout the contracts name
(an `mpv_stream_cb_info` of 48 bytes, the cookie at 0 and the functions
at 8, 16, 24, 32 and 40; the info at byte 0 of `stream_cb.c`'s `struct
priv`; `priv` at byte 80 of `struct stream`) and the calls: the stream's
`fill_buffer`, `seek`, `get_size` and `close` call the client's
functions with its cookie and their arguments and return their results,
and no byte outside the buffer changes (a canary allocation under the
stream, and the bytes around the buffer). 24 checks, none differs.
Built with `-DPLANT`, the check claims `read_fn` at byte 16 and the
cookie of `close_fn` at byte 8: 2 of the 24 differ, and it exits with 1.

**A function of the port that takes the world: the third kind of
contract** (`src/equiv/worldfn.rs`). A contract paired a C callee with a
pure model in the port (a libc function's, `LIBC`) or with a method of
the world (`HOST`). `stream_slice.c`'s `parse_slice_range` calls
`m_option_parse`, mpv's option parser (`options/m_option.c`, outside
both selections), where the port calls its own
`m_option::parse_byte_size`, which takes the world because it logs
through it. The new kind (`WORLD_FNS`) pairs the C callee with the
port's function applied to the world's instance. A theorem whose Rust
side takes the world, and whose port's translation has the function,
takes:

```lean
[Stream.Ext.m_option_parse]
(contract_m_option_parse : Equiv.Host.optionParseByteSize
  Stream.Statics.x_m_option_type_byte_size Stream.Ext.m_option_parse.call
  (rmpv_stream.m_option.parse_byte_size inst))
```

The proof leaves the port's function folded and takes the contract as
the step of the call (`host_call`). In words: for an option whose `type`
(byte 8 of `struct m_option`) is `&m_option_type_byte_size` and whose
`flags` (byte 16), `validate` (byte 72) and `help` (byte 80) are 0 or
NULL, `m_option_parse (log, opt, name, param, dst)`, from a memory where
`name` and `param` are `struct bstr`s that hold the port's slices and
`dst` points to an `int64_t` that holds the port's `dst`, returns what
`parse_byte_size (h, log, name, param, dst)` returns, writes no byte but
the 8 at `dst`, and leaves there the value the port returns (the one
`dst` held, where the parse fails). The loggers are not related, as for
`mp_msg`. `parse_slice_range` builds such an option: `.type =
&m_option_type_byte_size` and every other member 0.

**Checked against the compiled C.**
`docs/research/contract-check/option_parse_check.rs` links mpv's
`libmpv.a` and rmpv's `rmpv-stream`, and calls both functions on 200000
generated texts: numbers of every form `bstrtoll` reads (signs, leading
spaces, hexadecimal and octal, the limits of `int64_t` and past them),
each suffix the port knows in either case and some it does not, empty
texts and stray bytes, with a random value at `dst` before and guard
bytes around the C side's `int64_t`. None differs (111136 texts parse,
88864 fail on both sides). It prints the layout the contract names
(`type` at 8, `flags` at 16, `validate` at 72, `help` at 80, 88 bytes).
Built with `--cfg plant`, the check expects a failed parse to leave 0 at
`dst`: the 88864 failures differ, and it exits with 1. rmpv's difftest
`parse_byte_size_c` (`crates/stream-difftest`) also compares the
messages the two log.

**What closed.**

| Theorem | Tier | Heartbeats | Time |
| --- | --- | --- | --- |
| `stream/` `stream_cb_seek` | struct | 85,211 of 4,000,000 | 9.3 s |
| `stream/` `stream_cb_get_size` | struct | 96,037 of 4,000,000 | 10.5 s |
| `stream/` `stream_cb_s_close` | struct | 62,208 of 4,000,000 | 8.1 s |

**Where each other row stops.** A "cannot" below is a fact about C or
the port; the rest is what Achates would need, and was not built this
round.

| Rows | Where they stop, and why |
| --- | --- |
| `stream_cb.c`'s `fill_buffer` | Generated; the struct tier stops at the call of `read_fn`. The port hands the world `&mut buffer[..max_len]`, the slice of the first `max_len` bytes, where C hands the pointer and `(size_t)max_len`. `host_call` finds a contract's premises among the hypotheses, and the theorem has `Region m buffer s_buffer` and `max_len` at most its length, not the region of the prefix (`List.slice 0 k s_buffer`) nor `nbytes = k`. Both follow (a region holds each of its prefixes), and the step needs a rule that proves them. After the call, the memory differs in the buffer's first `max_len` bytes: every fact about the stream must be carried across that write, from the stream's apartness from the buffer (`Apart_stream`), and the port's buffer is the old one with the world's slice set at 0 (`setSlice!`). That is the carry that `stream_file.c`'s and `stream_lavf.c`'s `fill_buffer` need across `read` and `avio_read_partial` ("stream/, and theorems about a struct in memory"), which the ring round builds for calls of the world that write the caller's buffer. `readFn` would then also say that the world gives back a slice as long as the one it took (a Rust `&mut [u8]` cannot change its length): without it, the bytes past a shorter slice are not known. Left for after the ring round reaches main, to build on its steps rather than beside them |
| `open_cb` | "callees with neither a definition nor a contract (`mp_cancel_new`)". Three things stand before a statement. (1) C makes three calls, `mp_cancel_new(p)`, `mp_cancel_set_parent(p->cancel, stream->cancel)` and `mp_cancel_set_cb(p->cancel, p->info.cancel_fn, p->info.cookie)`, where the port makes one world call, `h.mp_cancel_new_child(&st.cancel, &p.info)`. The linker pairs each C callee with one function or method of the port, and the port has none for the first two: its one call does the work of the three. A contract of the three as one step needs the linker to pair a sequence of C calls with one call of the port, which it does not do yet. And `mp_cancel_new` (`misc/thread_tools.c`) makes a talloc block under `p` with a destructor (`cancel_destroy`) and initialises a mutex and a condition (`pthread_mutex_init`, `pthread_cond_init`): a block of the model's memory that the port does not have (its handle is the world's), and a destructor the model's `ta_free` does not run (as `free_stream`, below). (2) `mp_streamcb_lookup(global, proto, &user_data, &open_fn)` (`player/client.c`, outside both selections) writes the client's open function and user data into two locals and returns a `bool`, where the port gets `Option<OpenRo>` from `h.mp_streamcb_lookup(&st.global, &proto)`. A contract needs a relation of the client's registry (its open functions by protocol) to the world's `OpenRo`, as `cbs` relates the callbacks after an open. (3) `open_fn(user_data, url, &info)` through the pointer (class `int(*)(void*,char*,struct_mpv_stream_cb_info*)`) against `h.open_ro_fn(&open_fn, &st.url)`. Its contract is where `cbs` comes from: the 48 bytes it writes into the local `info` are what `cbs` gives for the registration the world numbers. With the three, the claim of `open_cb` is the frame of an open (`Opened`: `priv` allocated under the stream, `proto` too) and, on `STREAM_OK`, `Backend_stream_cb cbs m' s y`. None of this was built this round |
| `free_stream` | (Proved in the handles round, "Status after the handles round".) "argument `ptr<struct stream>` ↔ `Option stream_h.Stream`", as before. The call through `s->close` now has its class (`void(*)(struct_stream*)`), so a client's stream no longer ends in `unsupported` there; its `close` is `stream_cb.c`'s `s_close`, now proved. Three things remain, none done this round: a stream or NULL as the argument (NULL against `None`, which `OrNull` states for results); a frame in which the stream's block and its talloc descendants die (every frame so far keeps each block of the memory before); and `stream_aes_ctr.c`'s `talloc_set_destructor(p, priv_destructor)`, for which the model's `ta_free` is `unsupported`. For the last, a model of destructors (`ta_free` runs the destructor before it frees) or a hypothesis that no block under the stream has a destructor: false for an `aes_ctr` stream (and for a client's stream with a cancel handle), so the theorem would claim nothing of those, and the hypothesis would need its words and a check against `ta.c` |
| `parse_slice_range` | Past the linker now (the contract above), it stops at the shape: "no template yet: result `int:i32` ↔ `Std.I32 × Std.I64 × Std.I64`". C writes the start and the end into its `struct priv` (`p->slice_start`, `p->slice_max_end`, through `stream->priv`) and returns the code, where the port returns the code with the two values. A template needs the two `int64_t` behind `stream->priv` against the components of the port's result; the starting values (`open2` zeroes `priv` with `talloc_zero`, and C leaves `slice_max_end` as it was where the range has no end, where the port starts from 0), so a hypothesis that both are 0; and no claim about them where the code is an error (C may have written `slice_start`; the port returns 0). Not built this round |
| `stream_slice.c`'s `open2` | "a callee left a parameter has no contract (`stream_aes_ctr.c`'s `open2`)": it opens its inner stream with `stream_create_with_args`, the dispatcher, which reaches every backend's `open2`, its own among them. It also needs `parse_slice_range`'s theorem and the template for `StreamOpenArgs` (below) |
| `stream_aes_ctr.c`'s `open2` | "callees with neither a definition nor a contract (`av_aes_alloc`)", as before. `av_aes_alloc()` returns FFmpeg's `AVAES`, an object of FFmpeg's that the model's memory does not hold, and the port does nothing at that point: it computes the key schedule itself (`aes.rs`) and keeps it as a value (`Priv.aes: Option<AvAes>`). So there is no port function to pair it with, by any of the three kinds. A contract of `av_aes_alloc` alone could say only that it returns a pointer that is no block of the model's memory and writes no byte; `av_aes_init(p->aes, key, 128, 0)` fills FFmpeg's object from `key`, and its contract would relate that pointer to the port's `AvAes` value, the relation `av_aes_crypt` needs in `fill_buffer`. Each is buildable as a new contract with its words and a check against FFmpeg; not done. Past them: `talloc_set_destructor` (as `free_stream`) and the template for `StreamOpenArgs` |
| The `open2` of `stream_memory.c`, `stream_env.c` and `stream_concat.c`; `special_arg` | As in "Status after the open2 round": the template for the arguments given back (`StreamOpenArgs`), and `special_arg` in `Rel_stream_open_args`, which needs a relation for an array of struct pointers (concat). Not done this round: adding the member re-keys every struct theorem of `stream/`, and no `open2` that reads it is provable yet |
| The 9 dispatchers | As before: each reaches every backend's `open2` through `sinfo->open2`, and those stop as above |
| `parse_line`, `mp_url_escape`, `mp_tags_set_bstr` | As in "Status after the open2 round"; not worked on this round |

**Checked.**

* The final searches, one Lean process at a time (`--jobs 1`): `misc/`
  87 theorems, 83 from the cache and 4 searched again (`canonicalize`,
  `mp_path_exists`, `mp_mkdirp`, `mp_path_isdir`, whose emitted C
  changed), each open as before; `stream/` 103 theorems, 30 from the cache and 73
  searched (10317 s): 64 proved, the 61 before and the three of
  `stream_cb.c`, and no theorem proved before is open now. Two tries
  passed the 3 GB that the round's memory watchdog allows and were
  stopped (`ring_copy`, `stream_concat_fill_buffer`), as in the round
  before; their entries read "lean exited with exit status: 137".
* Every module of `Equiv/Proved/` (71) and `StreamEquiv/Proved/` (64)
  built after the searches, one at a time. Each ends with `#print
  axioms` under `#guard_msgs`, which fails the build unless the theorem
  depends on exactly `propext`, `Classical.choice` and `Quot.sound`.
* `achates check` of `stream/` against the compiled C, as `make
  check-stream` runs it, for 89 of its 100 function names: first the 18
  names of the functions with an arm (39 functions bear them, and the
  check also calls 18 of them on a stream of another file), then the
  rest in parts, as one `achates check` process holding all of them
  passed 3 GB. No disagreement, and every line the runs printed for a
  function (its result, what stopped its inputs, its surviving mutants)
  is a line of the committed `pilot/stream/check.txt`. The other 11
  (`stream_create`, `stream_create_with_args`, `stream_drop_buffers`,
  `stream_memory_open`, `stream_peek`, `stream_print_proto_list`,
  `stream_read`, `stream_read_char_fallback`, `stream_read_complete`,
  `stream_read_file`, `stream_read_file2`) were not run again: one run
  of them passed 3 GB, and the next filled the shared disk to the
  limit its guard allows. Each takes a class only for a callee's arm.
* `achates check` of the 18 functions of `misc/` whose emitted text
  changed (the 6 with an arm, and 12 that take a class for a callee's
  arm), once with the base commit's Achates and once with this
  branch's: the same line for each function and the same totals. 16 are
  not checkable, for reasons the classes do not touch (a member that is
  a union, a parameter that is a function pointer, inputs that stop
  first at a callee the check has no model of); `canonicalize` and
  `mp_match_lang` are checked, 4000 inputs compared with the compiled C,
  no disagreement.
* `client_cb_check.c` and `option_parse_check.rs`, each with its planted
  bug, as above.
* The tests of `src/emit/` and `src/equiv/`, among them the arm's
  emission (`src/emit/tests.rs`), the classes the linker takes as
  parameters with and without `cbs` (`callbacks.rs`), and the third
  kind (`worldfn.rs`); `./gates code` and `./gates hygiene`.

## Status after the open2 round: 71 of 87 proved

This round, open2, proves `stream/`'s `stream_bstr_open2`, the end of
every `open2` that opens a stream on a `bstr`, and writes down where
each other row of the round stops. `misc/` is unchanged, at 71 of 87.
`stream/` is at 61 of 102 (60 of 101 before): the theorem is new (no
template stated it before, for want of the apartness of two structs),
and it is proved. The port is unchanged.

**A struct a call opens on a backend** (`src/equiv/opened.rs`,
`equiv/Equiv/Open2.lean`). `stream_bstr_open2(s, args, data)` sets the
stream's callbacks (`fill_buffer = bs_fill_buffer`, `seek`, `get_size`)
and `seekable`, allocates `priv` under the stream with `talloc_zero`,
points `s->priv` at it, moves the data's allocation under `priv` with
`ta_set_parent(data.start, p)`, and copies `data` into `priv`. The port
builds a new `Stream` with `FillBufferFn::BsFillBuffer` (and the other
two) and `Priv::Bstr(Priv { data })`. The frame of a struct given back,
`UnchangedIn m m' rs`, says that no block after the caller's is live
and that every block keeps its parent: false of this. A theorem whose C
function makes a talloc allocation with a struct argument it gives back
as the parent, in its own body, now states its memory after by
`Equiv.Opened m m' s rs`. In words: every block of the memory before is
there after, with its bytes but for the regions `rs`, and with its
talloc parent or a parent the call made; every block after them that
is live is a talloc allocation with no destructor, whose parent is
`s`'s block or another block the call made. Where the port's own body
builds the variant of one of the struct's backends (here
`Priv::Bstr`), the claim also says that once the call returns the code
the port returns next to that state (`STREAM_OK`), the struct runs on
that backend: its `priv` points to a `struct priv` that
`Rel_priv_stream_bstr` relates to the port's state. That is what a
caller needs before it calls `fill_buffer` through the stream. The
claim, as generated:

```lean
Equiv.Opened m m' s [(s, 224)] ∧ y.1 = (Equiv.i32 r) ∧ Rel_stream m' s y.2 ∧
  (y.1 = rmpv_stream.stream_h.STREAM_OK → Backend_stream_bstr m' s y.2)
```

The rule finds the code as the first value of the port's `ok (..)` that
builds the variant, and only takes a constant's name there; with none,
the theorem claims the frame alone. Of the stream functions, only
`stream_bstr_open2` takes this frame now: the others that allocate under
their stream in their own body stop before a statement. The `open2` of
`stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c`, and
`open_cb`, are in the table below; the `open_f` of `stream_file.c` and
of `stream_lavf.c` call `__errno_location` and `av_dict_free`, which
have neither a definition nor a contract.

**New hypotheses** (`src/equiv/shape.rs`, `apartness`), two pairs no
predicate stated before, of the kind every theorem of a struct given
back takes ("the bytes of `s` and of `args` are apart, as Rust's borrow
rules make them"):

* `h_s_args : Apart_stream_open_args m args v_args s 224`: the 224 bytes
  of the stream share no byte with the `struct stream_open_args` (48
  bytes) nor with its `url` string. Rust takes `&mut Stream` and
  `&StreamOpenArgs`.
* `h_s_data : ViewApart (Apart_stream m s v_s) data s_data.length`: the
  bytes `data` views share no byte with the stream nor with any region
  its members point to. Rust takes the data as an owned `Vec<u8>` next
  to the `&mut Stream`; mpv's two callers pass a `bstrdup` they just
  made.

A `bstr` argument the port takes as a `Vec<u8>` is now related by its
slice (`IsBstr m data s_data.slice`).

**`ta_set_parent` needs no contract.** The C model defines it
(`lean/Achates/Talloc.lean`): for NULL it does nothing; otherwise the
allocation's parent becomes the new parent's block, or none for NULL;
a pointer that is not the start of a live talloc allocation is
undefined, on either side. The proof uses that definition
(`run_ta_set_parent` and its two undefined cases), so the theorem
assumes nothing about it. What could be wrong is the model, against
mpv's `ta.c`, which keeps a list of children per allocation and stores
the parent in the first child only.
`docs/research/struct-check/set_parent_check.c` runs `ta.c` and the
model side by side: 2000 random runs of 200 steps (allocations under a
parent or none, `ta_set_parent` with NULL on either side, frees), with
no step that makes an allocation its own ancestor (`ta.c` cannot free
such a cycle, and its own comment says such links are not allowed).
After each step every allocation's bytes are unchanged, and each
`ta_free` releases exactly the allocations the model's `descendants`
gives, as destructors on the `ta.c` side report. It prints `0 differ`
and exits with 0. Built with `-DPLANT`, the model keeps the old parent
where the new one is NULL: it prints `4861 differ` and exits with 1.

**Checked against the compiled C.**
`docs/research/struct-check/open2_check.c` includes mpv's
`stream_bstr.c` as it is and runs `stream_bstr_open2` with `ta.c` on a
stream whose bytes are a pattern and data that a talloc allocation under
the stream holds, as the callers' `bstrdup(stream, ..)` makes it. It
returns 1; of the stream's 224 bytes only the four members and the
bit-field's bit change; the data's bytes do not; `priv` is a 16-byte
allocation holding the data's start and length; freeing `priv` frees
the data, and freeing the stream frees both. The parents are seen
through what each free releases, because `ta_get_parent` returns the
parent's header, which lies below the parent (80 bytes in this build;
`ta.c` returns `ch->parent`, a `struct ta_header *`); mpv never calls
it. Built with `-DPLANT`, the
check claims the data stays under the stream, and it fails.

**Steps** (`equiv/Equiv/Open2.lean`, and `equiv/Equiv/Bits.lean` for
the bit-field; only the theorems whose statement names `Opened` import
them, and their text enters only those keys,
`src/equiv/sides/modules.rs`):

* `ta_zalloc_size` under the stream (`ta_zalloc_step`, which also
  records the memory's size before the new block), `ta_dbg_set_loc`
  (`ta_loc_step`), `ta_oom_p` of an object pointer (`obj_bne_null`), and
  `ta_set_parent` (`ta_set_parent_step`). Each splits on whether talloc
  accepts its pointers; the undefined cases close at once (C undefined
  asks nothing of Rust).
* The store of the one-bit field `seekable` (`Mem.storeBits`), stated
  as a write of the byte's new value (`bitsByte`), so that later reads
  of the other members are reads through an ordinary write
  (`run_storeBits_val`, `run_loadBits_wr_val_same`,
  `run_loadBits_wr_val_other`).
* The function pointers stored and read back (`decode_encode_fn`),
  against the port's enums through the relation's maps
  (`fn_backend_*`).
* `data`, a `struct bstr` passed by value: the C side copies it into a
  local of 16 bytes and reads it back at offsets 0 and 8
  (`bytesAt_wr_push_new`, `run_load_wr_agg`); `agg_unify` makes the two
  reads of `data.start` one variable.
* The memory after a parent changed: `reparentMem`, irreducible so that
  `assumption` does not unfold it (it spent up to 17 s doing so), with
  the frame of each region, C string and ring of the stream across it
  (`opened_region`, `opened_ring`, `reparent_frame`). A block the call
  allocates under the stream's block is not the ring's block, because
  the ring's bytes are apart from the struct's (`ne_ring_of_apart`,
  `ring_struct_ne`).
* `Opened` itself (`opened_frame`), through `OpenedExcept`, which also
  lists the locals that end before the return.

**What closed.**

| Theorem | Tier | Heartbeats | Time |
| --- | --- | --- | --- |
| `stream/` `stream_bstr_open2` | struct | 687,739 of 4,000,000 | 53.7 s |

**Where each other row of the round stops.** Each is a fact about the C
side, the port, or what a statement would have to say.

| Rows | Where they stop, and why |
| --- | --- |
| The `open2` of `stream_memory.c`, `stream_env.c` and `stream_concat.c` | Still "output through a pointer: Rust returns `stream_h.StreamOpenArgs`, which no parameter gives back". The C side takes `const struct stream_open_args *` and never writes it; the port takes the struct by value and gives it back. A template for that is short (the claim `Rel_stream_open_args m' args y.4`, the C struct unchanged against the port's returned struct, which these three return as they took it). Past it, each still stops. `special_arg` is a `void *` that points to a `bstr` for memory, to a `struct priv` of `stream_concat.c` (`streams`, `num_streams`) for concat, and is NULL for the others; the port has `SpecialArg::{Null, Bstr(Vec<u8>), Concat(Vec<Stream>)}`. A relation can match on the port's variant, as `Backend_*` match on `priv_`: NULL against `Null`, a `struct bstr` that `IsBstr` relates against `Bstr(v)`, and against `Concat(list)` a `struct priv` whose `streams` hold pointers to streams related to the list. The last needs a relation of an array of struct pointers, which no relation has yet ("Cursors and lists of strings"). The member belongs in `Rel_stream_open_args`, which is generated into `StreamEquiv/Structs.lean`, whose whole text is in every struct theorem's key: adding it searches every struct theorem of `stream/` again. With no `open2` that reads `special_arg` provable yet, it was not added this round. Then memory calls `bstr_decode_hex` (open: the locals round's target), env calls `getenv` (the world's contract exists, `Equiv.Host.getenv`) and `talloc_free` of a C string it allocated, and all three log through the world and end in `stream_bstr_open2` (memory, env) or loop over the sub-streams (concat) |
| `stream_aes_ctr.c`'s `open2` | "callees with neither a definition nor a contract (`av_aes_alloc`)". `av_aes_alloc` returns an FFmpeg `AVAES`, which the model's memory does not hold, against nothing in the port (`Priv.aes: Option<AvAes>` is a value made later by `av_aes_init`). A contract would have to relate an FFmpeg pointer to a port value that only `av_aes_init`'s call makes, and that has no contract either. Past it: `talloc_set_destructor` (the model fails on freeing an allocation with a destructor, so every later free of the stream is `unsupported`) and `stream_create_with_args` with a copy of the arguments (`args2 = *args`) against the port's swap of `url` |
| `stream_slice.c`'s `open2` and `parse_slice_range` | "callees with neither a definition nor a contract (`m_option_parse`)". `m_option_parse` is mpv's option parser (`options/m_option.c`), outside both selections; the port calls its own `parse_byte_size`, which logs through the world. A contract pairs a C callee with a pure model (libc) or with one method of `Host` (the world). This one would pair `m_option_parse` with a port function that takes the world, a third kind. Writing it needs its plain words (for `m_option_type_byte_size` and the text `bstr`, the C call's result and the `int64_t` it writes against `parse_byte_size`'s result and value, with what each logs on a bad value), the linker's support for the kind, and a checker that runs mpv's `m_option_parse` against `parse_byte_size` with a planted bug. It would give `parse_slice_range` a statement, not `open2`: `open2` opens its inner stream with `stream_create_with_args`, the dispatcher, which reaches every backend's `open2` again, its own among them, so its theorem and the dispatcher's need each other (an induction over the depth of nesting, as the `chain` tier does for `get_size`), and it calls `free_stream` (below). `stream_aes_ctr.c`'s `open2` does both too. Not written this round |
| `stream_cb.c`'s `s_close`, `open_cb`, `fill_buffer`, `seek`, `get_size` | Each calls a function of the libmpv client through a pointer the client set (`close_fn`, `open_fn`, `read_fn`, `seek_fn`, `size_fn`). Achates emits a call through a pointer as a `match` on the pointer over the selection's functions of that C type, NULL undefined, and any other pointer `unsupported`. For a client's function every real call is then `unsupported`, which agrees with no result of the port (`Agree` asks C to return, be undefined, or abort), so the theorem is false whatever the port does. The port calls the world (`h.close_fn(&p.info)`). Stating such a call needs a change to how Achates emits it (`indirect` in `src/emit/expr/call.rs`), not to the generator: the last arm would call an external class for the pointer's C type, as the emitter already does for an external function (`[Ext.av_free]`), so that the theorem can take, as it takes a world method's contract, a contract that this call agrees with the port's `Host` method (`close_fn`, `read_fn` ...) on the same arguments, with `names` relating the pointer to the client's registration. Every emitted function with a call through a pointer would change with it, among them the dispatchers that call `fill_buffer` and `seek` through the stream (whose theorems now rule the last arm out by the backends' maps), so every theorem through them would be searched again. Not done this round. Past it: `open_cb` calls `mp_cancel_new`, `mp_cancel_set_parent` and `mp_cancel_set_cb` (`misc/thread_tools.c`, 8 `pthread_*` calls with no contract) where the port makes one world call (`h.mp_cancel_new_child`), and `mp_streamcb_lookup` (`player/client.c`), outside both selections |
| `free_stream` | "argument `ptr<struct stream>` ↔ `Option stream_h.Stream`": the stream may be NULL (NULL against `None`, a relation `OrNull` already states for results). It frees the stream and everything under it (`talloc_free(s)`), so its frame must let blocks die: every block of the memory before is there after, but the stream's block and its talloc descendants, which are dead. It calls `s->close` through a pointer, which for `stream_cb.c` is the client's (above), and for the other backends their own `s_close`. And `stream_aes_ctr.c` sets a destructor on its `priv` (`talloc_set_destructor(p, priv_destructor)`), for which the model's `ta_free` is `unsupported` (it does not call destructors), so for such a stream the C side agrees with no result: the theorem would need a hypothesis that the stream's blocks have no destructor, or a model of destructors. Not done this round |
| The 9 dispatchers (`stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_concat_open`, `stream_memory_open`, `load_cookies_from`) | "a callee left a parameter has no contract (`stream_aes_ctr.c`'s `open2`)". They reach every backend's `open2` through `sinfo->open2`, which the dispatcher resolves to all six. Each of the six needs a theorem or a contract first; only `stream_bstr_open2`, which none of them calls directly, is proved |
| `parse_line` (`cookies.c`) | "argument `ptr<ptr<char:i8>>` ↔ `Array Std.Usize 7#usize`": `char *cols[7]`, pointers into the line, against seven offsets. No relation takes an array of pointers, and it has nested loops ("Cursors and lists of strings") |
| `mp_url_escape` | "argument `ptr<const char:i8>` ↔ `Option (Slice Std.U8)`": `ok`, a C string that may be NULL, against an `Option` of a slice. It also allocates its result under a parent in a loop that grows it ("Allocation and growth") |
| `mp_tags_set_bstr` (callee of `mp_icy_get_metadata`, `mp_parse_icy_metadata`) | It is `common/tags.c`'s, outside both selections, and writes `struct mp_tags`: `char **keys`, `char **values` and their count, talloc arrays of C strings, against `MpTags` with vectors of byte vectors. No relation takes an array of pointers to C strings, so a contract has nothing to state its effect with |
| `mp_icy_add_header`, `mp_icy_process` (`vsnprintf`) | The contract of `vsnprintf` exists and is checked (`docs/research/contract-check/vsnprintf_check.rs`), but it pairs C's `vsnprintf` with `rmpv_misc`'s `cprintf::vsnprintf`, and `stream/`'s port never calls that: it formats by hand with `printf.rs`. Changing the port to call `cprintf::vsnprintf` would not give a theorem either: the C side does not call `vsnprintf` here but `bstr_xappend_asprintf`, which takes `...` and calls `bstr_xappend_vasprintf` with a `va_list`, and neither has a statement in `misc/` ("parameter lists differ", "argument `ptr<struct __va_list_tag>` ↔ `Slice cprintf.PrintfArg`"). The port stays as it is; what is missing is a theorem of `bstr_xappend_asprintf` against the port's formatting, which needs a relation of a `va_list` to the port's argument list |

**Checked** by the search of `stream_bstr_open2` alone (`achates equiv
--only stream_bstr_open2 --prove --jobs 1`), by the final searches of
both selections, by a trial of the struct tier's script copied out of
`Equiv/Struct.lean` with timing marks between its closers (every goal
closed, 48 s), by the check at the end of the proof module that its
axioms are `propext`, `Classical.choice` and `Quot.sound`, by unit tests
of the generator (`src/equiv/opened_tests.rs`: the frame and the claim,
a port that keeps no state, an allocation under no argument, a struct
not given back, and the code next to the state;
`src/equiv/shape_tests.rs`: a `Vec` argument related by its slice), by
`docs/research/struct-check/set_parent_check.c` and
`docs/research/struct-check/open2_check.c` (above, built and run with
and without `-DPLANT`), by the pilot tests, and by the gates.

## Status after the locals round: 73 of 87 proved

This round, locals, lets a theorem hand one of the C side's own locals
to a callee, and take a second callee with a loop in one run. It merges
main at the opens round (7f5fbdf) and the reads round (`equiv-reads`,
50afafa), whose library changes give every theorem a new key too, so
the searches that wrote these outputs ran once, with the three rounds'
changes. `misc/` is at 73 of 87 (71 before): `mp_strip_ext` and
`mp_split_proto` close.
`stream/` is at 60 of 101, as on main: its search tried all 101
theorems again, and each ends as in the last search that tried it, the
reads round's or main's, but for the copy of `mp_append_utf8_bstr`,
which stops where `misc/`'s does (below).
The port is unchanged. This round adds no contract and no kind of
hypothesis. The reads round's hypothesis that a stream's `log` holds a
pointer, and the contracts of the world's reads, come with its merge
("Status after the reads round"). The round's other targets stay open;
the table "Open, and why" below gives where each stops and what blocks
it.

**`call_step` fails at once at a callee with a loop**
(`Equiv.Loop.fuelFree`, `equiv/Equiv/LoopTactic.lean`). A theorem of a
function with a loop holds above a fuel bound only, so the step's
`∀ f g, c f = c g` is false, and `rfl` unfolded the loops before it
failed: at `split_ext`, `mp_strip_ext`'s try passed 3 GB. `call_step`,
`lit_call_step` (`Equiv/CallSteps.lean`) and `known_call_step`
(`Equiv/TaLoop.lean`) now refuse such a callee and say why. `ev_call`
takes it under the fuel bound. In the same change, `tier2_intro`'s
`simp` of the slices' lengths is a `try` (`Equiv/Lemmas.lean`), in place
of the second `tier2_intro` that `Equiv/AllocStruct.lean` added for a
function with no slice argument.

**A callee given a local the caller set to `(bstr){0}`**
(`equiv/Equiv/LocalSlot.lean`, `blocks::at_local`). `mp_strip_ext`
declares `bstr root = (bstr){0}`, hands `&root` to `split_ext` and then
reads `root`. For that call, `split_ext`'s theorem is stated again: it
assumes `NullBstrIn m p s` (the 16 bytes at `p` hold `(bstr){0}`, which
the port has as `&s[..0]`) and gives back `SlotOrNull m' p s args`:
either a view into the block of one of `args` that the 16 bytes hold
(`BstrIn`, `SlotView`), or the `(bstr){0}` still there. The callee's
proof takes the local apart (`null_in_cases`). Where the callee's
theorem is another selection's, the statement takes that selection's
script (`restated`). `LocalSlot`'s steps prove the local's facts at the
call from the caller's `Mem.zero` of it, read it after the call in each
case (`slot_or_null_facts`), and end where the caller pops it
(`local_pop_leaf`).

**A local the callee only writes** (`blocks::at_calls`). `mp_split_proto`
hands `&r`, a local it never set, to `bstr_split_tok`, whose theorem
assumes `BstrSlot m out_left`. Such an argument may now be the caller's
own local, and the attempt imports `LocalSlot`. At the call, `bstr_arg`
proves the local's block 16 bytes, live, writable and aligned in the
memory the caller pushed (`BstrSlot.of_unchanged`); a `BstrSlot` of a
caller's `BstrIn` framed (`BstrIn.toSlot`); a new block another block
than a C string's (`OtherBlock.fresh_cstr`); and a block the caller may
write another block than a read-only static object's
(`OtherBlock.static`, with the static block's fields as `eff_run`
leaves them, as `static_region` reads them).

**A second callee with a loop in one run** (`equiv/Equiv/FuelMono.lean`).
`ev_run` fixed the fuel bound at the first call of a function with a
loop, and the rest of the C side ran at one fuel `fuel ≥ N`, where a
second such call has no bound of its own. `mp_split_proto` calls
`mp_is_url`, then `bstr_split_tok`, and both loop. `FuelMono c` says
that the C side's run at fuel `n + 1` is its run at `n`, unless that one
ran out of fuel. `fuel_mono` proves it of a generated C function from
its structure: binds, loops over `Fuel.mk` and `Once.mk`, tests and
matches, each constant unfolded once. Where another call of a function
with a loop follows, `ev_call` binds the callee with `ev_bind_mono`:
its theorem holds from some bound on, its run is the same at every
larger fuel, and the goal stays `∃ n, ∀ fuel ≥ n, ..`. A test on the
callee's `Bool` before the next call splits both sides under the bound
(`ev_split`). The generator emits `ev_run_store` where the C side
stores between the two calls (`mp_split_proto`'s `Mem.undefine r 16`;
`views::stores_before_loop`).

**The caller's leaf after a callee that wrote its local and its pointer**
(`local_view_pop_leaf`). `bstr_split_tok`'s facts about the two
`bstr`s it wrote are taken out of their conjunction (`written_slot_facts`, a
`call_facts`), so that `local_slot_step` reads `r` after the call. At
the leaf, the callee's frame `UnchangedIn` reaches the caller's memory
past the pop without the region in `r` (`butIn_weaken`), and past the
store after the pushes (`but_unchanged`). The views in `r` and in
`out_url` point into `path`'s block (`SlotView`), which the pop keeps
(`IsBstr.keep`, `BstrIn.keep`).

**`bstr_split_tok`'s statement with where its views lie closes.**
`mp_split_proto`'s attempt states `bstr_split_tok` again with
`SlotView` after each `BstrIn`, which its own theorem does not have,
and proves it with its own script. That proof had not run before, and
it did not close: `view_store_leaf` could not keep the view at
`out_left` past the later store at `out_right`. It now does
(`SlotView.store_beside`, with `accessOk_modify_write` for the access
under the earlier store). `bytesAt_wr_beside` moved from
`Equiv/Measure.lean` to `Equiv/Write.lean` for it.

**A proved module with more than one theorem elaborates them one at a
time** (`src/equiv/outputs.rs`, `with_budget`). A try elaborates each
theorem of its file before the next (`equiv_budget` sets
`Elab.async false`), but a proved module did so only for a chain's
steps. `mp_split_proto`'s module also holds the theorems of the callees
its proof takes as steps, `mp_is_url` and `bstr_split_tok` among them,
and built side by side they passed 3 GB: the watchdog stopped the
module's build at 3.06 GB, and at 3.03 GB with the olean alone. One at
a time, its build peaks at 2.90 GB. Every module with more than one
theorem now elaborates them one at a time.
Of `misc/`'s modules, the 22 it changes differ only by that line
above each theorem, and the two new ones, `mp_strip_ext`'s and
`mp_split_proto`'s, have it too. Of `stream/`'s, 5 change, by that
line alone.

**What closed.** Each with the try that proved it, as the cache keeps
it (`--jobs 1`). A theorem's count is the sum over its file, which
proves its callees again as steps; each declaration in it has the
tier's budget:

| Theorem | Tier | Heartbeats | Time |
| --- | --- | ---: | ---: |
| `mp_strip_ext` | loop | 1,521,339 of 3M | 149.2 s |
| `mp_split_proto` | loop | 4,014,678, its file's sum (3M each) | 335.1 s |

In `stream/` none closes. Its copy of `mp_split_proto` stays open: the
generator gives it `misc/`'s `bstr_split_tok` as linked
(`src/equiv/sides/linked.rs`), and the linked path takes no C side with
a loop, so this round's steps are not tried on it
(`docs/equiv-handoff.md`, "Next").

**Open, and why.** The round's targets, in the brief's order:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `mp_parse_escape` | The allocation tier with every callee unfolded, its one try: the run takes the first of the C side's seven locals (`Mem.alloca`) and stops at the second; 2,075,665 of 4M heartbeats, 90 s | Its callees reach `strtoll` and `av_log2`, which have contracts, so the generator takes the contract path, whose steps (libc contracts alone) do not fit, and tries no loop template. The callees that reach them, `bstrtoll` (called three times) and `mp_append_utf8_bstr`, are open themselves (below), so neither is a step yet |
| `bstr_decode_hex` | The allocation tier: the run stops at `hex.len / 2` (`UInt.div`), before `talloc_array`; 95,102 of 4M, 8 s | No rule of the tier divides. After the division, its loop stores each decoded byte into the array it allocated before the loop, and frees the array at a byte that is no hex digit: no loop template of the allocation tier takes a loop that stores into an allocation |
| `write_json_str` | The allocation tier: `simp` makes no progress; 1,547,580 of 4M, 82 s | Two loops, one inside the other; the outer one calls `bstr_xappend` and `bstr_xappend_asprintf`. `bstr_xappend_asprintf` has no theorem (no template: the parameter lists differ), so the escapes `\%c` and `\u%04x` have no step, and as it reaches `vsnprintf`'s contract, no loop template is tried |
| `mp_append_utf8_bstr` | The allocation tier: the run stops at the C side's first store into its locals, the undefined bytes of `char data[8]` (`Mem.storeBytes`); 416,913 of 4M, 24 s. Before the round it stopped at its first step, `tier2_intro`'s `simp` of the slices' lengths, as it has no slice argument | `PUT_UTF8` writes 1 to 4 bytes into `data` through a pointer it moves, in a loop whose count comes from `av_log2`'s contract; as it reaches that contract, no loop template is tried |
| `bstrtoll` | The loop tier: its file states `bstr_lstrip`'s theorem again with where its view lies (`SameBlock [str] r`), and that proof's leaf leaves the `SameBlock` unproved (`case rest`); 707,123 of 3M, 56 s. Its own run then stops at the C side's `memcpy` into its local `buf` | `bstr_lstrip`'s loop leaf must show that the view it returns lies in `str`'s block. The run then needs a step for `memcpy` of at most 50 bytes of the view into the local `char buf[51]`, `strtoll`'s contract on that local with `endptr` a pointer into it, and `rest` cut at `endptr - buf` |
| `mp_append_escaped_string` | The allocation tier: `simp` makes no progress, near the end of its budget; 3,971,822 of 4M, 148 s | Its loop (in `mp_append_escaped_string_noalloc`, which the port has no function for) calls `mp_parse_escape`, open above; as it reaches `strtoll`'s and `av_log2`'s contracts, no loop template is tried |
| `mp_dirname` | The loop tier: the script leaves the C side's call of `mp_basename` ("The main goal is .."); 738,341 of 3M, 60 s | The port calls `bstr0(path)` before `mp_basename`, and the C side does not: a step for a call on one side only. Then `mp_basename`'s theorem on the port's slice of the content, the pointer difference from `CTail`, the fact that the length kept is at most the content's (`TailFrom`, `Equiv/Views.lean`), and the `bstr` the C side builds in its local |
| `bstr_split` | Tier 2, at the C side's loop (`forIn`); 183,234 of 4M, 12 s | Its statement has a slot (`rest`), and for such a statement only callee steps and the slot loop template are tried. It needs a template for its own loop, which counts the leading bytes of `str` that the C string `sep` holds (`strchr`), then `bstrcspn`'s theorem as a step, and the steps `bstr_split_tok` has for its two outputs |
| `bstr_sanitize_utf8_latin1` | The allocation tier: the run stops at a store into its locals (`Mem.storeBytes`), before the loop; 110,261 of 4M, 10 s | Its loop calls `bstr_decode_utf8`, `bstr_xappend` and `mp_append_utf8_bstr` (open); as it reaches `av_log2`'s contract, no loop template is tried |
| `bstr_validate_utf8` | Tier 2, at the C side's loop (`forIn`); 12,131 of 4M, 3 s | Two loops of its own (the outer one calls `bstr_decode_utf8`, the inner one checks the bytes of a cut sequence), and each loop template takes one loop |

**Checked**
by the `misc/` search after the merges (`achates equiv --prove`,
`--jobs 1`), which tried all 87 theorems again: the 71 that main
(7f5fbdf) and the reads round (50afafa) prove are proved again, at the
tiers they had, and `mp_strip_ext` and `mp_split_proto` are proved; by
the same search before the merges, with this round's changes alone,
which ended the same; by a search of those two again after
`LocalSlot`'s step was renamed; by the `stream/` search, which tried
all 101 theorems again (above); by `#print axioms` in each proof's try
(`propext`, `Classical.choice` and `Quot.sound`, no more); by a build
of every committed proof, one module at a time under the watchdog, then
of `Equiv.Proved` and `StreamEquiv.Proved`, which import them all, and
of the whole project (`lake build`); by a file that imports every
module of the library; by the unit tests of the generator; and by
`./gates code` (its timing test with `RUST_TEST_THREADS=1`) and
`./gates hygiene`, whose link check fails only on github.com's 403s.

**Costs.**
The `misc/` search after the merges took 66 min (3,943 s) for its 87
theorems (60 min, 3,626 s, before them), at a peak of 2.81 GB, as
`mp_split_proto` alone, near the 3 GB the round's watchdog allows.
Alone (`--only`, `--jobs 1`), `mp_strip_ext` took 1,520,934 of its 3M
heartbeats, in 130 s, at a peak of 1.63 GB, and `mp_split_proto`
4,014,671 in its file, in 322 s. The `stream/` search took 186 min
(11,162 s) for its 101 theorems. Four of its tries pass 3 GB and the
watchdog stops them, as in the reads round's search: `ring_copy`,
`stream_concat.c`'s `fill_buffer`, `stream_read_unbuffered` and
`stream_seek_unbuffered`. Built one at a time, `mp_split_proto`'s module
peaks at 2.90 GB. A module that elaborates its theorems one at a time
builds slower and in less memory: `bstr_split_tok`'s in 116 s at
0.83 GB, from 64 s at 1.15 GB.

**`SEARCH_VERSION`** is unchanged. The round changes library files that
every attempt imports (`Equiv/LoopTactic.lean`, `Equiv/CallSteps.lean`,
`Equiv/Lemmas.lean`, `Equiv/Write.lean`, and `Equiv/FuelMono.lean`,
new), which are in the global key, so both searches tried every theorem
again.

## Status after the opens round: 71 of 87 proved

This round, opens, proves `stream/`'s `match_proto` and `interrupt_cb`, and
writes down where each other row of the round stops. `misc/` is
unchanged, at 71 of 87. `stream/` is at 60 of 101 (58 of 99 before): both theorems are new,
and both are proved. The port is unchanged.

**A pointer moved from a C string argument, or NULL** (`Res::OptMoved`
in `src/equiv/shape.rs`, `src/equiv/cstr_views.rs`).
`match_proto(url, proto)` returns `url + l + 3`, `url`, or NULL. The
port returns `Some(l + 3)`, `Some(0)`, or `None`. A `char *` result
against an `Option` of a `usize`, of a function with C string
parameters, is now this kind. The generator looks for the C string
parameter that every pointer the function returns, other than NULL, is
moved from: the parameter, a local copy of it, or such a pointer moved
by `Ptr.add`, through any number of locals (`cstr_views::moved_from`).
Where there is no such parameter, it refuses the row and says so. The
statement is `Equiv.OrNull Equiv.IsNull (Equiv.MovedBy url) r y`: NULL
against `None`, or a pointer into `url`'s block, `k` bytes after `url`,
against `Some(k)`.

**The new hypothesis** (`src/equiv/short.rs`, `moved`). In words:
`s_url` is shorter than 2^31 bytes, so that the port's `i32` sum of the
`int`s C moves `url` by does not overflow. The rule: the result is of
this kind, and the C side moves that parameter, or its local copy, by
an `int` (`Ptr.add url 1 (SInt.toInt ..)`). The port computes `l + 3`
as an `i32` and then widens it to `usize`. C adds `l` and then 3 to the
pointer. From `l = 2^31 - 3` on, the port's sum overflows: Rust panics
(Aeneas: `fail`), and C returns `url + l + 3`. A match needs `l + 3`
bytes in `url`, so only a `url` of 2^31 bytes or more reaches it.
Without the hypothesis the theorem is false.

**Checked against compiled C** (`docs/research/views-check/match_proto_big.c`).
The program copies `match_proto` and the helpers of `mp_is_url` from
mpv, and writes the port's `match_proto` again in C, with the `i32`
sum checked. It maps one block of 1 MiB again and again to make a `url`
of the length it is given, with a `proto` of that length minus 3 and
`"://"` after it. For a `url` of 2^31 bytes, C returns
`url + 2147483648` and the port's sum overflows: the program reports
the difference (exit 1). For 2^31 - 1 bytes and for 100 bytes the two
agree (exit 0). With `plant`, the port adds 2 instead of 3, and the
program reports the difference at 100 bytes (exit 1).

**Steps** (`equiv/Equiv/CStrMoved.lean`). Only theorems of this kind
import the module (`src/equiv/sides/modules.rs`). Its alternatives of
`ev_run`, `sym_step_loop` and `loop_leaf` apply only where the goal
mentions `Equiv.MovedBy`, and its alternative of `contract_arg` only to
the count it states (`hcast_toU64`). Where they do not apply, Lean
falls back to the older alternatives, so every other theorem runs what
it ran before. The loop tier's script for
`match_proto` is the usual `ev_run [..] 0; calls_run; contract_fuel`:

* `strlen(proto)` against the port's `cstr_len`, as the length of the
  string's content, and C's `int` of it as the port's `i32`
  (`moved_strlen`).
* The tests, each with the facts its outcome gives (`moved_split`,
  `moved_facts`). After `strncasecmp(url, proto, l)` returned 0 with
  `l > 0`: `url`'s content is at least `l` bytes long
  (`strncasecmp_facts`). This comes from a lemma of the port's
  `clib::strncasecmp` loop (`strncasecmp_zero`): where it returns 0
  over `n` bytes and the second string has no NUL in them, the first
  has none either. After `strncmp` returned 0 over 3 bytes: `url`'s
  content reaches `l + 3` (`strncmp_facts`).
* `Ptr.add` on `url`, to a place within its content or at its NUL
  (`moved_add`).
* The model's `strncmp(url + l, "://", 3)` against the port's `strncmp`
  loop on `cstr_from(url, l)`: both give the same comparison of the two
  lists (`run_strncmp_at`, `strncmp_loop_val`) (`moved_strncmp`).
* The port's `l + 3`, which the hypothesis keeps below 2^31
  (`moved_iadd`).
* The count `strncasecmp`'s contract takes: C's `size_t` of the
  positive `int` against the port's `usize` of the same `i32`
  (`hcast_toU64`).
* The leaves: NULL against `None`, `url` against `Some(0)`, and
  `url + l + 3` against `Some(l + 3)`.

`mp_is_url`'s theorem is a step: `ev_call` finds it under the fuel
bound, and its loop fixes the bound in that branch. It is the theorem
`stream/` proved over its own `"://"`, stated again in the caller's
file. Such a restated callee now keeps the proof modules of the first
selection that its own steps apply (`Sides::summary`): `mp_is_url`'s
proof applies the `misc/` theorems of `bstr_find0`, `mp_isalpha` and
`mp_isalnum`.

**A `void *` the port types as a struct** (`void_struct` in
`src/equiv/shape.rs`). `interrupt_cb(void *ctx)` is the callback FFmpeg
calls with the `struct stream *` mpv handed it (`stream_lavf.c:399`).
The port takes `&Stream`. Where exactly one C struct of the selection
is related to the port's type, a `void *` parameter against that type
now takes that struct's relation, as a `struct stream *` would. Where
no struct is, or more than one, the row is refused as before. The
theorem of `interrupt_cb` then has the shape of `stream_tell`'s with the
outside world, and assumes `mp_cancel_test`'s contract, which exists.

**What closed.**

| Theorem | Tier | Heartbeats | Time |
| --- | --- | --- | --- |
| `stream/` `match_proto` | loop | 1,366,010 of 3,000,000 | 122.8 s |
| `stream/` `interrupt_cb` | struct | 19,451 of 4,000,000 | 3.5 s |

**The open2 family: not closed.** No row of it is generated, and each
stops before a template:

| Rows | Where they stop | What a template needs |
| --- | --- | --- |
| The `open2` of `stream_memory.c`, `stream_env.c` and `stream_concat.c` | "output through a pointer: Rust returns `stream_h.StreamOpenArgs`, which no parameter gives back" | The C side takes `const struct stream_open_args *`. The port takes `&mut StreamOpenArgs` for every backend, because three of them change the arguments (`stream_concat.c` takes the sub-streams out of `special_arg`; `stream_aes_ctr.c` and `stream_slice.c` swap `url`). So the template must state the C side's struct, unchanged, against the port's returned struct, which the port changes. A template that returned the struct unchanged was tried in an earlier round and taken back (commit 605aac4): each statement it made was false, for two reasons that still hold. First, each C side keeps blocks it allocates under the stream (`talloc_zero` of `priv`, `bstrdup` of the data), and the frame of a struct given back says the call keeps no new block. Second, `Rel_stream_open_args` leaves out `special_arg`, which the memory and concat backends read: the C side's `void *` (a `bstr *` for memory, the list of sub-streams for concat) against the port's `SpecialArg` enum. After the template, `stream_memory.c`'s `open2` calls `bstr_decode_hex`, which is open (the locals round's target), and all three end in `stream_bstr_open2` or write the stream's members |
| `stream_bstr_open2` | "no apartness yet for `s` (`ptr<struct stream>`), given back, and `args` (`ptr<const struct stream_open_args>`)" | A predicate that the two struct pointers are apart. Then it writes four function pointers of the stream (`fill_buffer = bs_fill_buffer` and so on) against the port's enums (`FillBufferFn::BsFillBuffer`), allocates `priv` under the stream with `talloc_zero` and keeps it (the frame with an allocation kept, above), sets `priv` (a `void *`) against `Priv::Bstr(Priv { data })`, and calls `ta_set_parent(data.start, p)`, which has no contract |
| `stream_aes_ctr.c`'s `open2` | "callees with neither a definition nor a contract (`av_aes_alloc`)" | `av_aes_alloc` returns FFmpeg's `AVAES`, which the model's memory does not hold (target 3 below). After it, the same template as its siblings, `talloc_set_destructor` (the model fails on freeing an allocation with a destructor), and a call of `stream_create_with_args` with a copy of the arguments (`args2 = *args`) against the port's swap of `url` |
| `stream_slice.c`'s `open2` and `parse_slice_range` | "callees with neither a definition nor a contract (`m_option_parse`)" | `m_option_parse` is mpv's option parser, outside both selections. The port calls its own `parse_byte_size`, which logs through the world. A contract must name a port function that takes the world, and the linker has no such contract kind: a libc contract names a pure model, and a world contract a method of `Host`. `open2` then needs the template above |
| `stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_concat_open`, `stream_memory_open`, `load_cookies_from` | "a callee left a parameter has no contract" (`stream_aes_ctr.c`'s `open2`) | They reach every backend's `open2` through `sinfo->open2`, a pointer the dispatcher resolves to all six. Each of the six needs a theorem first, and those stop as above |

**Callees with neither a definition nor a contract.** For each, why a
contract cannot be written now:

| Callee | Rows | Why no contract |
| --- | --- | --- |
| `ta_talloc_asprintf_append_buffer` | `cookies_lavf` | A contract pairs the C callee with one port function. The port has none here: `cookies_lavf_list` expands the format `"%s=%s; path=%s; domain=%s; %s\n"` by hand with `printf.rs` (`text_new`, `put`, `conv_s`, `done`). What would work instead is a step, not a contract: lemmas that `conv_s` and `done` give what the model of C's formatting gives for `%s`, used where the C side calls the formatter. `cookies_lavf` also calls `load_cookies_from`, which is not generated (the open2 family), and walks a linked list of `struct cookie_list_type` against the port's `Vec`, which no relation states |
| `mp_tags_set_bstr` | `mp_icy_get_metadata`, `mp_parse_icy_metadata` | It is `common/tags.c`'s, outside both selections. It writes `struct mp_tags`: `char **keys` and `char **values`, talloc arrays of C strings, and their count. The port has `MpTags` with vectors of byte vectors. No relation takes an array of pointers to C strings (as `bstr_find_in_list0` in "Cursors and lists of strings"), so a contract has nothing to state its effect with. `mp_parse_icy_metadata` also calls `header_to_utf8` (no template, below) |
| `vsnprintf`, whose contract names `rmpv_misc`'s `cprintf::vsnprintf` | `mp_icy_add_header`, `mp_icy_process` | The contract exists and is checked (`docs/research/contract-check/vsnprintf_check.rs`), but `stream/`'s port never calls `cprintf::vsnprintf`, so its translation does not have it. The C side calls `bstr_xappend_asprintf`, and the port formats by hand with `printf.rs` (`mp_icy_add_header`: `text_new`, `put(conv_s(name, ..))`, `put(b": ")`, ...). No contract can pair two calls where one side has none. What is missing: lemmas of `printf.rs`'s `conv_s` and `done` against the model's `%.*s`, and a theorem of `bstr_xappend_asprintf` itself, which has no statement (a `va_list`, and parameter lists that differ, as in `misc/`). `mp_icy_add_header` also calls `bstrtoll` (the locals round's target), and `mp_icy_process` calls the client's `write_cb` through a pointer |
| `av_free` | `stream_cb.c`'s `s_close` | `s_close` calls `p->info.close_fn(p->info.cookie)`, a function of the libmpv client, which the client's `open_fn` put in `info`. The model emits a call through a pointer as a `match` on the pointer: each function of the selection with that C type, here only `stream_aes_ctr.c`'s `priv_destructor`, which calls `av_free`; NULL is undefined behaviour; any other pointer is `unsupported` ("call through a pointer to a function the selection does not know with this type"). So the linker asks for `av_free`, but the client's `close_fn` is never `priv_destructor`: with a contract for `av_free`, the C side of every real call is still `unsupported`, and agrees with no result of the port, which calls the world (`h.close_fn(&p.info)`). What is missing is a call through a pointer the client set, as a world method on the C side too: a change to how the model emits such a call |
| `av_aes_crypt` | `stream_aes_ctr.c`'s `apply_keystream` and `fill_buffer` | It reads `p->aes`, FFmpeg's `AVAES` (round keys, and a pointer to its `crypt` function), which `av_aes_alloc` allocated and `av_aes_init` filled. The model's memory does not hold FFmpeg's objects, and the port keeps the key as a value (`Priv.aes: Option<AvAes>`, `aes.rs`). A contract would need a relation of an FFmpeg pointer to a port value, which only a call of `av_aes_init` could give, and that has no contract either. `apply_keystream` then also has a stack array of 4096 bytes, written in a loop with `AV_WB64` against the port's `wb64` |

**No template.** Each row, and where it stops:

| Row | Where it stops |
| --- | --- |
| `header_to_utf8` (`network.c`) | "parameter lists differ: C has 4, Rust has 3". C takes `tmp`, `s`, `text` and `cp`; the port takes the world, `s`, `text` and `cp`. `tmp` is a talloc parent that is not the last parameter, and `talloc_steal(tmp, conv.start)` moves the result under it. The result is a `bstr` that is the input itself (`conv.start == text.start`) or a new allocation, against `Option<Vec<u8>>`. Then its callees: the C side calls `mp_charset_guess`, which is not generated (its port logs through the world, which the Rust side does not take), where the port calls its own `charset_guess(h, ..)`; and `mp_iconv_to_utf8`, which has no template (next row) |
| `mp_iconv_to_utf8` (the copy) | "logger: the C side takes a `struct mp_log`, which the port drops". mpv is built without iconv (`HAVE_ICONV 0`), so the C side returns `buf` or `bstr_sanitize_utf8_latin1(NULL, buf)` and never reads `log`. A template that drops an unread logger would state it. The theorem then needs `bstr_sanitize_utf8_latin1`'s as a step, and that is open (the allocation tier stops at a `Mem.storeBytes`) |
| `resize_append` (the copy) | "argument `unsigned long:u64` ↔ `Std.Usize`", as in `misc/` (the section "Allocation and growth") |
| `interrupt_cb` | Proved (above) |
| `parse_line` (`cookies.c`) | "argument `ptr<ptr<char:i8>>` ↔ `Array Std.Usize 7#usize`": `char *cols[7]`, pointers into the line, against seven offsets. No relation takes an array of pointers, and it has nested loops ("Cursors and lists of strings") |
| `free_stream` | "argument `ptr<struct stream>` ↔ `Option stream_h.Stream`": a stream that may be NULL. It frees the stream and every block under it, so it needs a frame in which those blocks die; the frame of a struct argument says no block dies. It calls `s->close` through a pointer ("Other shapes") |
| `mp_url_escape` | "argument `ptr<const char:i8>` ↔ `Option (Slice Std.U8)`": `ok`, a C string that may be NULL. It also allocates its result and loops ("Allocation and growth") |
| `stream_bstr_open2`, and the `open2` of `stream_concat.c`, `stream_env.c` and `stream_memory.c` | The open2 family, above |

**`open_cb` and `stream_cb.c`: cannot be proved in this model.** Each
calls the libmpv client's functions through pointers, and the model has
no value for such a call:

* `open_cb` calls the client's `open_fn(user_data, url, &info)`, which
  `mp_streamcb_lookup` found in the client's registry. The emitted call
  is `match open_fn with | Ptr.null => ub .. | _ => unsupported ..`: no
  function of the selection has `open_fn`'s C type, so every call that
  finds a function ends in `unsupported`, and the C side agrees with no
  result of the port, which calls the world (`h.open_ro_fn`). The row is
  "not generated" before that: `mp_cancel_new`, the first callee (by
  name) with neither a definition nor a contract. `mp_streamcb_lookup`
  (`player/client.c`) has none either, nor do `mp_cancel_set_parent` and
  `mp_cancel_set_cb`. `mp_cancel_new`'s definition (`misc/thread_tools.c`)
  allocates with talloc and calls 8 `pthread_*` functions with no
  contract, where the port makes one world call
  (`h.mp_cancel_new_child`). Contracts for all of these would still
  leave `open_fn`'s `unsupported`.
* `stream_cb.c`'s `fill_buffer`, `seek` and `get_size` are generated and
  open ("struct: what the members' reads leave is not closed by tier 1's
  steps"). Each calls the client's `read_fn`, `seek_fn` or `size_fn`
  through `p->info`, emitted the same way: for a client's function the
  C side ends in `unsupported`, which agrees with no result of the
  port. A proof could only come from hypotheses that rule the client's
  functions out, and then the theorem would say nothing of a stream the
  client opened. `s_close` is above (`av_free`).
* What a proof needs is a kind of call the model does not have: a call
  through a pointer that the client set, emitted as a call of the
  outside world (as the port has it), with a hypothesis that the pointer
  is the client's. That is a change to Achates's C model (how
  `achates emit` writes a call through a pointer), not a template or a
  contract.

**Checked** by the searches of `match_proto` and of `interrupt_cb`
alone (`achates equiv --only <name> --prove --jobs 1`), by the final
searches of both selections (`misc/`: 87 theorems, all from the cache;
`stream/`: 101, 97 from the cache, and 4 searched: `match_proto` and
`interrupt_cb` proved, and `stream_concat.c`'s `fill_buffer` and
`ring_copy` stopped by the watchdog at 3 GB, as before), by `lake
build` of the two new proof modules and of `StreamEquiv.Proved`, one at
a time, by unit tests of the generator (`src/equiv/shape_tests.rs`: the
result kind with the hypothesis and its words, and a `void *` against a
struct with one relation, none, or a failed one;
`src/equiv/cstr_views.rs`: the parameter the result is moved from, and
the refusal where there is none; `src/equiv/short.rs`: the rule of the
hypothesis), by `docs/research/views-check/match_proto_big.c` (above:
compiled and run at 100 bytes, 100 bytes with `plant`, 2^31 - 1 bytes
and 2^31 bytes), by the check at the end of each new proof module that
its axioms are `propext`, `Classical.choice` and `Quot.sound`, by the
pilot tests, and by the gates.

## Status after the statics round: 71 of 87 proved

This round, statics, gives `stream/` its own copies of the `misc/`
functions it calls that read `misc/`'s static objects. `misc/` is
unchanged by it, at 71 of 87 after the outputs round. `stream/` is at
58 of 99 (39 of 72 before the round, 39 of 73 after the outputs round):
the copies add 23 theorems and the `stream/` functions that call them
add 3, and 19 of the 26 are proved. The port is unchanged. No contract
and no kind of hypothesis is added: the copies of `bstr_xappend` and
`mp_append_utf8_bstr` take the growth round's hypotheses of a talloc
buffer that grows, with `stream/`'s own static objects in `NotStatic`,
and the copy of `bstr_decode_hex` takes the outputs round's statement.

**Functions emitted beside the selection** (`achates emit --with`,
`src/emit/mod.rs`). Each selection numbers its own static objects'
blocks, so `misc/`'s definition of `mp_is_url` reads `"://"` at block
142, where `stream/`'s memory holds `"Icy-MetaInt"` (the round of
results that are NULL or related). `--with <file>:<f>,<g>` takes
selectors as `--select` does. The functions it names, and the functions
of the same file they call, are emitted after the selection's own, and
their static objects are numbered after the selection's own. So the
selection's definitions stay as they were: emitted again without
`--with`, `pilot/stream` is byte for byte what the round before
committed, and with it, blocks 0 to 312 hold what they held, and the
copies read `stream/`'s own copies of `misc/`'s objects, at blocks 313
to 332. The Makefile's `STREAM_WITH` names `mp_is_url` and
`mp_split_proto` (`misc/path_utils.c`), `bstr_find`, `bstr_xappend`,
`bstr_xappend_asprintf`, `bstr_strip_linebreaks`, `bstr_decode_hex` and
`bstr_sanitize_utf8_latin1` (`misc/bstr.c`), `mp_charset_guess` and
`mp_iconv_to_utf8` (`misc/charset_conv.c`), and `mp_append_utf8_bstr`
(`common/common.c`). With what they call in their files, and the header
functions they reach, that is 28 more rows of `stream/` (154 C
functions; 126 before). A caller in `stream/` now calls the copy as a
function of its own selection, not `misc/`'s definition through a
binder. `bstr_find` reads no static object, but `mp_is_url` calls it:
linked from `misc/`, the loop templates refuse it ("the loop templates
take no callee given its emitted definition"), and beside, it is a
callee of `mp_is_url`'s own selection, as in `misc/`.

**The linker names the first real blocker** (`value`,
`src/equiv/links.rs`). A definition of another selection that reads
that selection's static objects is refused only where it is otherwise
usable. A definition whose own callees get no value names that callee
instead, as a row did before the round of results that are NULL or
related.

**A file whose directory has no crate** (`crate_of`,
`src/equiv/project.rs`). The port of `common/common.c`'s
`mp_append_utf8_bstr` is in `rmpv_misc`'s module `common`, which
`stream/`'s translation holds as `rmpv_stream.rmpv_misc.common`. The
naming rule gave `rmpv_stream.common`, which does not exist, and the row
was "not matched". A file of a directory with no crate of its own is
now ported in the one crate the Aeneas file holds that has the file's
module, if the selection's own crate has no such module.

**A callee proved by another selection's theorem, as a step**
(`src/equiv/calls.rs`, `src/equiv/sides/linked.rs`,
`src/equiv/blocks.rs`). `stream/`'s copy of `bstr_strip_linebreaks`
calls `bstr_splice`, whose `stream/` theorem `misc/`'s proves
(transport). Two things kept that theorem from being a step. First,
the steps run only where some callee's proof merges the branches, and
that was read from the callee's tactic, here the transport's `rw`. A
step now carries whether its proof merges them (`merged`); for a
transported theorem, that is the first selection's proof's. Second, a
step is stated again with where its views lie (`blocks::with_block`),
which the first selection's theorem does not state, so `apply` of it
failed. Such a step now keeps the transport's rewrites and then runs
the first selection's own script (`restated`), as a callee linked from
`misc/` already did (`bstr_getline`, the callers round). A step whose
statement does not change keeps the `apply`.

**What closed.** Each with the try that proved it, as the cache keeps
it (`--jobs 1`):

| Theorem | Tier | Heartbeats | Time |
| --- | --- | ---: | ---: |
| `mp_is_url` | loop | 1,153,068 of 3M | 114.1 s |
| `bstr_strip_linebreaks` | loop | 573,692 of 3M | 64.8 s |
| `ms_bom_guess` | loop | 199,758 of 3M | 24.7 s |
| `mp_charset_is_utf8` | loop | 87,620 of 3M | 15.7 s |
| `bstr_xappend` | allocation | 1,899,669 of 4M | 120.2 s |
| `bstr_decode_utf8`, `bstr_decode_partial_utf8`, `bstr_find0`, `bstr_find`, `bstr_endswith0`, `bstr_endswith`, `bstr_parse_utf8_code_length`, `bstr_splice`, `h_to_i`, `mp_isalnum`, `mp_isalpha`, `mp_islower`, `mp_isupper`, `mp_isdigit` | transport, by `misc/`'s theorem | 51 to 163 of 1M | 2.3 to 2.9 s each |

The transported ones are `misc/` theorems of functions `stream/` now
emits itself. `mp_is_url`, `mp_charset_is_utf8` and `ms_bom_guess` read
the static objects, so their `misc/` theorems assume `misc/`'s
`StaticsReady`, which no `stream/` theorem can give, and the search
proves the copies itself. `bstr_xappend` reads an assertion's text the
same way. Its copy is stated as the growth round states `misc/`'s: it
assumes `TaFits` and gives back `TaFits` and `TaFresh` of the buffer
after the call, and its `NotStatic` is of `stream/`'s own static
objects. Before the merge of the growth round, the copy was proved with
the statement before it (1,780,445 heartbeats, 121.4 s).

**The rows of the static objects of `misc/`.** The round of results
that are NULL or related refused 21 rows of `stream/` because the
`misc/` definition they would link reads `misc/`'s static objects. Each
now gives its own blocker:

| Rows | Now |
| --- | --- |
| `normalize_url`, `mp_file_get_path`, `mp_file_url_to_filename` | Generated, and open at the allocation tier, as before that round: `simp` passes its step cap (about 53,000 of 4M heartbeats, 8 to 12 s). No loop template of the allocation tier fits: the C side calls `mp_split_proto`, which loops through its callees |
| `match_proto` | No template: its result is a `char *` into `url`, or NULL, against the port's `Option<usize>` (below) |
| `header_to_utf8` | No template: the parameter lists differ (below) |
| `stream_memory.c`'s `open2` | No template: output through a pointer, `StreamOpenArgs` (the section "Other shapes") |
| `stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_concat_open`, `stream_memory_open`, `load_cookies_from` | Not generated: they reach the backends' `open2` through `sinfo->open`, and the first, `stream_aes_ctr.c`'s, has no template (output through a pointer), so no contract states it |
| `cookies_lavf` | Not generated: `ta_talloc_asprintf_append_buffer` has neither a definition nor a contract |
| `mp_icy_add_header`, `mp_icy_process` | Not generated: they call `bstr_xappend_asprintf`, whose `vsnprintf` has a contract that names `rmpv_misc`'s `cprintf::vsnprintf`, which `stream/`'s translation does not have |
| `mp_icy_get_metadata`, `mp_parse_icy_metadata` | Not generated: `mp_tags_set_bstr` has neither a definition nor a contract |
| `open_cb` | Not generated: `mp_cancel_new` has no contract, and its emitted definition (`misc/thread_tools.c`) calls 8 `pthread_*` functions that have none either |

`mp_cancel_new` is not emitted beside `stream/`. Tried, it brought most
of `misc/thread_tools.c` with it and `osdep/`'s thread helpers, and
`mp_cancel_test` among them: as a function of `stream/`'s own, it would
be called directly where many `stream/` theorems now take the world's
contract of it (`cancelTest`). It would not help `open_cb` either: the
port replaces `mp_cancel_new`, `mp_cancel_set_parent` and
`mp_cancel_set_cb` with one call of the world, `h.mp_cancel_new_child`,
and `open_cb` also calls `mp_streamcb_lookup`, which has neither a
definition nor a contract.

**Open, and why.**

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `stream/` `mp_split_proto` | Tier 2, the only tier tried, at an `alloca` of the C side (551,072 of 4M heartbeats, 44.9 s) | As `misc/`'s own row ("Status after the callers round"): two callees with a loop, `mp_is_url` and `bstr_split_tok`, which no tier takes in one run |
| `stream/` `bstr_sanitize_utf8_latin1` | The allocation tier, at a `Mem.storeBytes` on the C side (110,360 of 4M heartbeats, 10.4 s) | As `misc/`'s own row ("Status after the results that are NULL or related round") |
| `stream/` `mp_append_utf8_bstr` | The allocation tier: `simp` made no progress (114 of 4M heartbeats, 2.6 s) | As `misc/`'s own row ("Status after the growth round") |
| `stream/` `bstr_decode_hex` | The allocation tier, at `UInt.div` (`hex.len / 2`) on the C side, before the loop (95,220 of 4M heartbeats, 6.2 s) | As `misc/`'s own row ("Status after the outputs round"): a loop template of the allocation tier for a loop that stores into an allocation made before it |
| `stream/` `stream_read_complete` | The struct tier, where a `simp` passes its cap of steps (3,614,414 of 4M heartbeats, 229.1 s), as on main | As in "Status after the outputs round". Its key holds what `Stream.Statics.init` builds, so the search here tried it again |
| `stream/` `normalize_url`, `mp_file_get_path`, `mp_file_url_to_filename` | The allocation tier: `simp` passes its step cap (above) | A loop template of the allocation tier that takes a callee with a loop: `mp_split_proto`, itself open |
| `stream/` `match_proto` | No template | Below |
| The 23 open `stream/` theorems that read the static objects: `stream_read`, `stream_read_partial`, `stream_read_unbuffered`, `stream_read_more`, `stream_read_char_fallback`, `stream_peek`, `stream_read_peek`, `stream_skip_read`, `stream_seek`, `stream_seek_unbuffered`, `stream_seek_skip`, `stream_skip_bom`, `stream_write_buffer`, `stream_resize_buffer`, `stream_drop_buffers`, `stream_rebase_position`, `ring_copy`, the `seek` of `stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c`, and the `fill_buffer` of `stream_concat.c`, `stream_slice.c` and `stream_file.c` | Where each stopped before. Their keys hold what `Stream.Statics.init` builds, so the search tried each again: each stops at the same tier with the same error, within 160 heartbeats of before, and the watchdog stops `stream_concat.c`'s `fill_buffer` and `ring_copy` at 3 GB, as on main | As before: the sections of the read and seek round and the ring round, and "Why each open theorem is open" |

**`match_proto`.** Its blocker now is its own template. What it needs,
read from the two sources (not run as compiled C):

* A result kind: C returns `url + l + 3`, `url`, or NULL; the port
  returns `Some(l + 3)`, `Some(0)`, or `None`. `Equiv.OrNull IsNull
  (MovedBy url)` (`equiv/Equiv/OrNull.lean`) states it, but the
  generator has no kind for `char *` against `Option<usize>`
  (`res`, `src/equiv/shape.rs`). Its C string results take one C string
  argument (`cstr_views::one_string`), and `match_proto` has two:
  the kind must say which one the result points into.
* A hypothesis that `url` is shorter than 2^31 bytes. The port adds
  `l + 3` as an `i32`, which fails from `l = 2^31 - 3` on, where C's
  `url + l + 3` does not. A match needs `url` to have `l + 3` bytes, so
  only a `url` of 2^31 bytes or more reaches that. The rule of
  `src/equiv/short.rs` does not see it: it looks for a pointer measured
  from an argument, not one moved by an `int`.
* A step for the model's `strncmp` over 3 bytes against the port's
  `strncmp(&[b':', b'/', b'/'], cstr_from(url, l), 3)`. The C side reads
  `url + l`, and that lies in `url`'s string only because `strncasecmp`
  returned 0 over `l` bytes of a `proto` with no NUL in them. That is a
  fact of the port's `clib::strncasecmp` loop that no lemma states. The
  contract of `strncasecmp` gives its value, not this.
* `mp_is_url`'s theorem as a step, on `bstr0(url)`: proved now, at the
  loop tier, over `stream/`'s own `"://"` (it assumes `stream/`'s
  `StaticsReady`).

**Rows that are not matched** (no Rust function of that name in the
port's translation):

| Row | Why |
| --- | --- |
| `av_bswap32`, `av_bswap64` | FFmpeg's `static inline` functions of the system header `libavutil/bswap.h` (lines 68 and 75). The C side reaches them only through the macros `AV_RB64` and `AV_WB64` (`libavutil/intreadwrite.h`) in `stream_aes_ctr.c`'s `apply_keystream`, as calls of the emitted header functions. The port writes those macros as the byte loops `rb64` and `wb64` (`crates/stream/src/stream_aes_ctr.rs`). A Rust `av_bswap64` written only so that the rows pair would be dead code in the port. Their one caller, `apply_keystream`, stops at `av_aes_crypt` (below) |
| `ta_oom_p`, `ta_oom_s` | `ta/ta.h`'s wrappers (lines 161 and 174) that abort where an allocation returned NULL, behind the `ta_x*` macros. In Rust an allocation that fails aborts in the allocator, so the port has no such step. The model's allocations succeed, so in a caller the C side runs their emitted definitions and the `abort` branch is never taken |
| `stream_aes_ctr.c`'s `priv_destructor` | The talloc destructor that `open2` sets (`stream_aes_ctr.c:144`): `av_free(p->aes)`. In the port, `Priv.aes` is an `Option<AvAes>`, dropped with the record, and nothing runs. The model never runs a destructor: freeing an allocation that has one fails as unsupported (the assumption `talloc-model`, `pilot/stream/summary.txt`). (Since the handles round the emitted `free_stream` and closing functions run it, `ta_free_run` of `lean/Achates/Destructor.lean`, and the contract `Host.avFree` says what its call of `av_free` does: "Status after the tree3 round".) |
| `bstr_xappend_asprintf`, `bstr_xappend_vasprintf` (the copies beside `stream/`) | `rmpv_stream`'s translation has no copy of them: the port's `stream/` formats with its own `printf.rs` and never calls them, so Aeneas leaves them out. In `misc/` they have no template (the parameter lists differ, and a `va_list` against `cprintf::PrintfArg`) |

**Callees with neither a definition nor a contract.** The linker names
the first such callee of a row (the binders are in the order of their
names). Where a row has others after it, a contract for the one named
would not, alone, generate the row. The last column says which rows
have none:

| Callee | Rows | Why it has no contract |
| --- | --- | --- |
| `av_free` | `stream_lavf.c`'s `control` and `read_icy`; `stream_cb.c`'s `s_close` | It frees FFmpeg's memory: the strings `av_opt_get` allocates (`stream_lavf.c:426`, `432`, `480`, `481`), and, in `s_close`, `p->aes` through the call by C type of `close_fn` to `stream_aes_ctr.c`'s `priv_destructor`. The model's memory does not hold FFmpeg's allocations, and the port has values there (`av_opt_get` returns `Option<Vec<u8>>`, `Priv.aes` is an `Option<AvAes>`), so the contract has no pointer to relate. `control` and `read_icy` also call `av_opt_get`, `av_opt_set` and `mp_tags_set_bstr`, and `control` calls `avio_seek_time`, none of which has a contract. `s_close` has no other |
| `av_aes_alloc` | `stream_aes_ctr.c`'s `parse_url` and `open2` | It returns FFmpeg's `AVAES`, a heap object with round keys and a pointer to its `crypt` function, which the model's memory does not hold. The port computes AES on values (`aes.rs`, `AvAes`, made by `av_aes_init`). `av_aes_init`, called next, has no contract either, and `parse_url`'s parameter lists differ |
| `av_aes_crypt` | `stream_aes_ctr.c`'s `apply_keystream` and `fill_buffer` | It reads that `AVAES` object, which the model's memory does not hold, through `p->aes`. Neither row has another |
| `av_dict_set`, `av_dict_free` | `stream_lavf.c`'s `mp_setup_av_network_options` and `open_f` | They take `AVDictionary **`, FFmpeg's dictionary, which `av_dict_set` allocates on the first set. The model's memory does not hold it, and the port's `AvDictionary` is its own value with a pure `av_dict_set` (`av_common.rs`), not a method of the world. Both rows also call `mp_set_avdict`, `mp_get_user_path`, `snprintf` and talloc's formatting, which have none, and `open_f` also `avio_open2` and `av_opt_get` |
| `avio_flush` | `stream_lavf.c`'s `write_buffer` | A contract like `avioSize`'s would fit the call. But `write_buffer` also calls `avio_write`, which has none, and then reads `avio->error` (`stream_lavf.c:69`), a member of FFmpeg's `AVIOContext`. The world names that object by a handle (`names`); the model's memory does not hold its bytes, so the C side's load has no value to compare with the port's `h.avio_error` |
| `m_option_parse` | `stream_slice.c`'s `parse_slice_range` and `open2` | As in "What blocks the rest" below: mpv's option parser, outside both selections, against the port's own `parse_byte_size`, which logs through the world. The linker has no contract that names a port function that takes the world (a libc contract names a pure model, a world contract a method of `Host`). Neither row has another |
| `mp_get_lavf_demuxers` | `stream_lavf.c`'s `get_safe_protocols` and `get_unsafe_protocols` | `common/av_common.c:253`, outside both selections: it walks FFmpeg's registry (`av_demuxer_iterate`) and returns a NULL-terminated talloc `char **`. The world gives `Vec<Vec<u8>>`, and no relation covers `char **` against a vector of vectors. `mp_get_lavf_protocols`, called next, has the same shape |
| `__errno_location` | `stream_file.c`'s `open_f` | As in "Why errno has no contract" below. It is the first of many: `open`, `fcntl`, `strtol`, `strstr`, `mp_strerror_buf` and `mp_cancel_new` follow |

**No template yet.** Each row and its exact reason, as the outputs give
it:

| Row | Reason |
| --- | --- |
| `header_to_utf8` (`network.c`) | The parameter lists differ: C takes `tmp`, `s`, `text` and `cp`; the port takes the world, `s`, `text` and `cp`. C's `tmp` is the talloc parent that `talloc_steal(tmp, conv.start)` moves the result under; the port returns `Option<Vec<u8>>` and has no parent. A template would drop a parent that is not the last argument and relate a `bstr` that may be the input itself (`conv.start == text.start`) to `None`. Its callees `mp_charset_guess` (not generated) and `mp_iconv_to_utf8` (no template) come next |
| `match_proto` (`stream.c`) | Above |
| `resize_append` (the copy of `misc/bstr.c`'s) | As in `misc/`: `size_t` against `usize`, which no template relates (the section "Allocation and growth") |
| `mp_iconv_to_utf8` (the copy) | As in `misc/`: it takes a `struct mp_log`, which the port drops |
| `parse_line`, `interrupt_cb`, `free_stream`, `stream_bstr_open2`, the `open2` of `stream_concat.c`, `stream_env.c` and `stream_memory.c`, `mp_url_escape` | As before, and `stream_memory.c`'s `open2` as its siblings' (before this round it was refused for `misc/`'s static objects): the sections "Cursors and lists of strings", "Other shapes" and "Allocation and growth" give each one's reason |

The copy of `mp_charset_guess` is not generated, as in `misc/`: the
port logs through the world, which its Rust side does not take.

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms), by `lake
build` of every module of both selections, one at a time, and of
`pilot/stream` and `pilot/stream-checks` with `--wfail`, by the check
at the end of each new proof module that its axioms are `propext`,
`Classical.choice` and `Quot.sound`, by emitting `stream/` again
without `--with` (every Lean file, `status.json` and `summary.txt` as
the round before committed them, byte for byte), by unit tests of the
generator (`src/emit/tests.rs`: a file given beside numbers its objects
after the selection's; `src/equiv/links_tests.rs`: a definition that is
not usable names its callee before its static objects;
`src/equiv/project.rs`: a file whose directory has no crate is ported
where its module is; `src/equiv/sides/linked.rs` and
`src/equiv/blocks.rs`: another selection's theorem stated again keeps
the transport's rewrites and takes that selection's script;
`src/equiv/cache.rs`: the cache written as a search goes on, with no
part file left), by a search of `bstr_strip_linebreaks` alone, where
the `apply` of `bstr_splice`'s `misc/` theorem as a step had failed,
by the pilot tests,
which write every statement again from the committed caches and compare
it with the committed outputs, and by the gates. What this section says
of the C side was read from mpv's sources; no row of this round needed
compiled C.

**Costs.** The tries of the 56 theorems the round's first search of
`stream/` had to search took 132 minutes at `--jobs 1`: 124.5 for the
30 that read the static objects, most of it in the struct tier's
failures, and 7.7 for the 25 new ones. The machine restarted twice
during that search. The first restart lost an hour of tries, as the
cache was then written only at the end of a run; the second lost only
the try it stopped, as each theorem's entry is now written as its
search ends ("The cache"). After the merge of the growth round, the 4
tries took about 9 minutes, and building the modules the merge changed
or left out of date, one at a time, 31. After the merge of the outputs
round, the 4 tries took about 10 minutes, and building the 2 modules it
changed (`Equiv.Outs`, new, and `Equiv`), 9 seconds. In every search
the watchdog stopped `stream_concat.c`'s `fill_buffer` and `ring_copy`
at 3 GB, as on main; no other try reached 3 GB. From an empty cache,
the tries of all 99 would take about 175 minutes, by the times the
cache keeps.

**`SEARCH_VERSION`** is unchanged. Every change of this round shows in
the keys of the theorems it touches. The first search of `stream/` in
this round found 56 keys changed and took the other 41 from the cache:
the 25 new theorems; the 30 theorems that read the static objects,
whose keys hold what `Stream.Statics.init` builds, which now builds 20
more objects; and `bstr_eatstart0`, which `misc/`'s theorem proves again
(this round did not trace which part of its key changed). After the
merge of the growth round, the `stream/` search took 93 from the cache
and tried 4: the copies of `bstr_xappend` and `mp_append_utf8_bstr`,
whose statements now take the growth round's hypotheses, and
`stream_concat.c`'s `fill_buffer` and `ring_copy`, whose entries are
stopped tries, which every search runs again. The `misc/` search took
all 84 from the cache; its outputs are left as the growth round wrote
them, as they would differ only in which theorems the run took from the
cache. After the merge of the outputs round, the `stream/` search took
95 from the cache and tried 4: the copy of `bstr_decode_hex`, which the
outputs round's template states; `stream_read_complete`, which that
round states too, and whose key holds what `Stream.Statics.init`
builds, so that main's entry is not this branch's; and again
`stream_concat.c`'s `fill_buffer` and `ring_copy`. The `misc/` search
took all 87 from the cache, and its outputs are left as the outputs
round wrote them. A bump would have searched all 186 again.

## Status after the reads round: 71 of 87 proved

This round, the reads round, worked on the `stream/` theorems that
reach `stream_resize_buffer`: the three the ring round made true
(`stream_drop_buffers`, `stream_rebase_position`,
`stream_resize_buffer`), `ring_copy`, the read and seek family,
`stream_seek_unbuffered` and `stream_read_unbuffered`. No new theorem
is proved. `misc/` is at 71 of 87 and `stream/` at 39 of 73, as after
the outputs round. This round merged that round (main 6aa3337), and
before it the growth round (main 1fd6533), the callers round (main
f06344a) and the results that are NULL or related round (main
7d6277f). No theorem proved before is lost. The port is unchanged.

The three were false as stated, for a reason no round had seen: the C
side reads the stream's `log`, which the relation leaves out (below).
23 statements now take a hypothesis that it holds a pointer. With that,
a budget for the closer at each split and the steps below,
`stream_drop_buffers` gets past `ta_alloc_size` and the world's
`mp_msg`, and stops at the C side's first read after that call. The
read and seek family stays false for reasons 3 and 8 of the read and
seek round: reason 3 now has the world's contracts it needs, checked by
a program, and reason 8 has no change.

**What changed.**

* **A budget for the arithmetic at a split**
  (`equiv/Equiv/CachedSimp.lean`). `hb_guard n t` runs `t` under `n`
  heartbeats of its own and fails where `t` runs out of them, so that
  `first` tries the next closer. It never gives `t` more than the
  declaration has left. `split_refute` runs its `bv_close` under
  150,000, in the struct tier and in `Equiv/RingSteps.lean`. Before,
  `bv_close` on a branch it did not refute spent up to 550,000
  heartbeats on `stream_drop_buffers` and 911,155 on
  `stream_resize_buffer`.
* **What a refutation keeps** (`Equiv/RingSteps.lean`). `clear_lets`
  clears the join points (the local definitions of `c_jp_hide`) where
  the goal is `False`, and so the facts only they named. `clear_far` now
  takes a field of the port's stream as a value of its own (`v_s.pos` is
  not `v_s.buf_end`): Aeneas writes `Stream` as an inductive with
  functions for its fields, and `clear_far` took the whole stream as one
  value, so every fact about any field was near. `revert_last` first
  refutes a branch by `simp` on its condition alone, under 20,000
  heartbeats: on `stream_drop_buffers`, `simp_all` on the near facts
  failed on another of them at the check for a failed allocation.
* **`mp_round_next_power_of_2` as one value** (`equiv/Equiv/Round.lean`,
  `src/equiv/round.rs`). Unfolded, each side split a theorem three ways,
  and on the last the size was `1 << l` for an `l` that `omega` cannot
  bound. Now both sides' calls are `round v`, the least power of 2 at or
  above `v` (0 above 2^31), by one equation for each side, which a
  theorem that unfolds both definitions unfolds in their place.
  `round_bound` tells `omega` that a value from 1 to 2^31 rounds to at
  most twice itself, so a length of at most 16 MiB (`h_s_ask`) rounds to
  at most 32 MiB, below the 64 MiB the C model allocates. `round_zero`
  gives the value on 0, which `stream_drop_buffers` asks for. This is
  the read and seek round's design, through `Nat.nextPowerOfTwo` rather
  than `Nat.log2`. No new hypothesis.
* **`bv_close` reads more** (`Equiv/Ring.lean`, `Equiv/Round.lean`,
  `Equiv/Struct.lean`). The bound of a ring's ask (`RingAsk`,
  `ringAsk_val`) and the width of an I32 member (`I32_numBits_eq`) are
  `bitvec_to_nat` rules. A goal with no `usize` is put in the port's
  canonical forms first (`rust_canon`), so that a member read through
  `I32.bv` and through `IScalar.bv` is one atom for `omega`.
* **`MP_DBG` reaches the world** (`Equiv/RingSteps.lean`,
  `Equiv/Host.lean`). `stream_drop_buffers` drops the result of
  `stream_resize_buffer`, so the C side's call of `mp_msg` sits under a
  `Functor.map`, and the port's under nested binds. `map_call` moves the
  map inside the binds and reassociates the port's, so that `host_call`
  finds the call at the head of both sides. `args_are` reads the port's
  arguments as an array's (`Array.make`, `to_slice`), and runs its
  arithmetic under 150,000 heartbeats; on every fact it had spent 6.9M
  on one call. `ta_alloc_step` refutes the case of 64 MiB or more with
  the size's `UInt.toNat` unfolded.
* **The stream's logger** (`src/equiv/handles.rs`). `Rel_stream` leaves
  the member `log` out, and the model refuses to read a pointer from
  the parts of different pointers (`Ptr.decode` is `unsupported`), which
  agrees with nothing. So each theorem whose C side reads `s->log` for
  `mp_msg` was false of a memory with such bytes there: `MP_DBG` in
  `stream_resize_buffer`, `MP_ERR` in `stream_seek` and others. Each
  statement that reaches `mp_msg` now takes `h_s_log : Handle_stream_log
  m s v_s`. In plain words: the stream's member `log` (byte 152) holds
  the bytes of one pointer, whatever it points to.
  `stream_create_instance` stores the result of `mp_log_new` there, so
  every stream mpv makes has one. The world's `mp_msg` takes any logger,
  so the predicate takes no `names`. 23 statements take it, none of
  them proved: 17 of `stream.c` (`stream_resize_buffer`,
  `stream_drop_buffers`, `stream_rebase_position`, the 10 of the read
  and seek family, `stream_seek_unbuffered`, `stream_read_unbuffered`,
  `stream_write_buffer` and the outputs round's
  `stream_read_complete`), the `seek` of `stream_aes_ctr.c`,
  `stream_concat.c` and `stream_slice.c`, and the `fill_buffer` of
  `stream_concat.c`, `stream_file.c` and `stream_slice.c`. Each
  statement whose callee's theorem takes it takes it too. The
  hypothesis says nothing of a wrapped stream's `log`, as for
  `cancel`.
* **Reason 3's contracts** (`Equiv/Host.lean`, `src/equiv/links.rs`).
  `Host.read` and `Host.avioReadPartial` now take `len` writable bytes
  at `buf` (`Writable`), `0 ≤ len`, and `len` at most the length of the
  port's buffer, in place of `Region m buf s`. They give `ReadInto`: the
  result `r` is at most `len`; no byte of the model's memory changed but
  the first `r` at `buf`; those hold the first `r` of the buffer the
  world gives back; and that buffer past them is the one it was handed.
  `docs/research/contract-check/read_prefix_check.c` runs `read` on a
  file, at its end, on a pipe and on a closed descriptor, and
  `avio_read_partial` on a context over bytes in memory, each over a
  buffer filled with a mark, and checks the count and the mark past it.
  A planted bug, a call that writes one byte past its count
  (`-DPLANTED_BUG`), makes it fail.
* **A search that stops keeps what it found** (`src/equiv/mod.rs`,
  `src/equiv/cache.rs`). The search wrote `tiers.json` only at its end,
  and the machine restarted twice during this round's `stream/` search,
  each time losing every try made so far. This round takes the statics
  round's change unchanged (ca11dab on `equiv-statics`): each theorem's
  entry goes into the cache file as its search ends, written beside it
  and renamed over it, so the next run takes the finished theorems from
  the cache. A run that is not stopped writes the same outputs as
  before.
* **Closers of a path that replaced the ring** (`Equiv/Rebuffer.lean`).
  `rebuffered_replace` closes `Rebuffered` through the push of the new
  ring, the stores after it, the call's `Unchanged` and the kill of the
  old ring (`rebuffered_push`, `rebuffered_wr_after`,
  `rebuffered_wr_in`, `rebuffered_wr_new`, `rebuffered_kill`,
  `rebuffered_unchanged`), and `ring_new` gives the new ring's `RingAt`
  after the push (`ringAt_push_new`). No path reaches them yet, so no
  theorem has run them.

**Open, and why.**

Each try below is this round's, from the search that wrote the outputs,
with main 6aa3337's try of the same theorem in brackets. A try's
heartbeats are summed over the theorems its file proves: a file proves
each callee's theorem again before its own, each under a budget of its
own, so a sum can pass 4M.

| Target | This round's try (main's) | Where it stops, and what blocks it |
| --- | --- | --- |
| A budget for `bv_close` at a split | Made: `hb_guard`, and `split_refute` under 150,000 heartbeats | Done |
| The rounding of `mp_round_next_power_of_2` | Made: one value on both sides (`Equiv/Round.lean`) | Done |
| `stream_drop_buffers` | Out of heartbeats: 4,040,163, 278 s (the same: 4,013,955, 348 s) | The path that replaces the ring, at the C side's read of `s->buffer` after the world's `mp_msg` (below). No step reads a block of the memory before the call through `Unchanged` and a push |
| `stream_rebase_position` | Out of heartbeats: 4,052,565, 254 s (the same: 4,011,889, 319 s) | It calls `stream_drop_buffers` first, so it waits on the same step |
| `stream_resize_buffer` | Out of heartbeats: 4,006,233, 246 s (the same: 4,010,533, 307 s) | The same step, and the step for `__assert_fail` of the read and seek round, as it takes any keep and length. Neither is made |
| `ring_copy` | Stopped at 3 GB after 186 s (the same, after 116 s) | Inside one `bv_close`, on a false branch where the lengths of the second `copy_from_slice` differ (below) |
| `stream_read`, `stream_read_more`, `stream_read_char_fallback`, `stream_peek`, `stream_read_peek` | Goals left: 4.70M to 6.77M heartbeats, 363 s to 489 s (the same) | False as stated, for reasons 3 and 8 of the read and seek round (below) |
| `stream_skip_read`, `stream_seek` | Out of heartbeats: 7,577,329 and 7,878,488, 452 s and 323 s (the same) | The same |
| `stream_seek_skip`, `stream_skip_bom` | `simp` passes its cap of steps: 251 s and 235 s (the same) | The same |
| `stream_read_partial` | `simp` passes its cap of steps: 5,246,545, 328 s (out of heartbeats: 7,560,625, 529 s) | The same |
| `stream_seek_unbuffered`, `stream_read_unbuffered` | Stopped at 3 GB after 415 s and 428 s (out of heartbeats: 7,561,589 and 7,562,009, 580 s and 583 s) | Their files prove the theorems of 9 callees again before their own (below) |
| `stream_lavf.c`'s `fill_buffer`, not a target | Goals left at its call of `avio_read_partial`: 69,446 heartbeats, 8 s (out of heartbeats: 4,023,179, 337 s) | The contract of reason 3 takes the bytes at the pointer writable, and no hypothesis says so (below) |

**`stream_drop_buffers`, where it stops.** In the search, its try runs
out of its 4M heartbeats (4,040,163, 278 s), as on main. A scratch run
alone, with the struct tier's script and a line after each step, shows
where. The steps of this round each apply once: the rounding, `map_call`
and `host_call` for `mp_msg`, `ta_alloc_step` and `ta_dbg_step`. The
tier's loop ends at 1,922,643 heartbeats, with two goals left: the end
of the path that keeps the ring, and the path that replaces it. Its
splits tried 30 refutations: 14 refuted (6 by `simp` on the condition
alone, 8 by `bv_close`), and 16 refuted nothing, at up to 61,033
heartbeats each (284,073 in all). Before `revert_last`, a third goal was
left, the check for a failed allocation. Given 8M, the closers then run
out of heartbeats without closing the path that keeps the ring (679 s,
2.17 GB, a run with that third goal).

The path that replaces the ring stops at the C side's read of
`s->buffer`, in the memory after the call of `mp_msg` with the new
block pushed. The facts the tier has are about the memory before the
call, and `Unchanged` relates the two. No step reads a block of the
older memory through `Unchanged` and a push. The design: `run_load_local`
(`Equiv/Copy.lean`) with the block's equality from `Unchanged`, as a
case of `struct_case` whose side condition, that the block was there
before the call, comes from `addOk_lt` or `accessOk_lt`. Then, in
order: `ring_copy`'s body, which the C side runs inline with a keep of
0, and whose splits cost what they cost in `ring_copy`'s own theorem
(below); `ta_free_step`, with the old ring's `RingAt` carried through
the call and the push; the stores of the new ring's members; and the
closers above. `stream_rebase_position` calls `stream_drop_buffers`
first, and `stream_resize_buffer` takes any keep and length, so it also
needs the step for `__assert_fail` of the read and seek round, which is
not made.

**`stream_read_unbuffered` and `stream_seek_unbuffered`, why their tries
pass 3 GB.** In the search, the watchdog stopped both tries at 3 GB,
after 428 s and 415 s. The file of each try first proves again, as
steps, the theorems of the 9 backend functions their callees reach:
`bs_fill_buffer`, `bs_get_size` and `bs_seek`, the `get_size` of
`stream_concat.c`, `stream_file.c` and `stream_lavf.c`, the `seek` of
`stream_file.c` and `stream_lavf.c`, and `stream_file.c`'s
`write_buffer`. A scratch run of `stream_read_unbuffered`'s file, with a
line before each declaration and at each split, shows the cost. Before
the first of the 9, the run holds 0.18 GB. The 9 take 3.78M heartbeats
and 273 s, and leave 1.6 GB in use; the first, `bs_fill_buffer`'s, takes
1.89M of them and leaves 1.59 GB. The theorem's own script starts from
there. Its splits tried 96 refutations: 16 refuted by `simp` on the
condition alone, 1 by `bv_close`, and 79 refuted nothing, at up to
8,833 heartbeats each (545,564 in all). Each branch a refutation leaves
is a goal the script goes on with, and the memory grows with them: 2.11
GB at 1.77M heartbeats into the theorem, 2.93 GB at 3.15M. The watchdog
stopped the run at 3.0 GB after 592 s. Main's tries of the two ran out
of their 4M heartbeats instead (`out of heartbeats at whnf`). This
round's closers give up sooner on a branch they cannot refute, so the
script likely reaches more branches, and more goals, within the same
budget. The cache keeps a budget's failure but not a stopped run, so
each search tries them again, about 7 minutes each. Where a callee's
theorem is the one its own module proves, importing it in place of
proving it again would save those heartbeats and most of that memory.

**`ring_copy`, why its try passes 3 GB.** In the search, the watchdog
stopped its try at 3 GB after 186 s, as on main. Its statement does not
take `Rebuffered`, so it does not import `Equiv/RingSteps.lean`,
and its closer at a split is the struct tier's: `simp_all`, then
`bv_close` under 150,000 heartbeats, on every fact but the layout and
the reads. A scratch run alone with 4M, the struct tier's script, a line
after each step, and the ring theorems' closer in its place (the facts
near the condition, `clear_far`), also passes 3 GB: the watchdog stops
it at 3.13 GB after 244 s, at about 3.12M heartbeats. Up to 3.08M that
run stays under 0.9 GB. Its splits
tried 58 refutations: 11 refuted (one by `simp_all`, ten by `bv_close`),
46 refuted nothing, at up to 160,454 heartbeats each (2.26M in all),
and the watchdog stopped the 58th. Most of the 46 are branches that can
hold: both sides of `pos < buf_start`, of `len` against what the ring
holds, and of each overflow check of the port. A refutation cannot
close those, so the closer pays its budget on each. The memory passes
3 GB inside one `bv_close`, on the branch where the lengths that the
second `copy_from_slice` compares differ:

```lean
¬(Slice.from (List.slice 0 (signExtend numBits (buf_end - pos)).toNat s_dst) ⋯).len.bv =
  (Slice.from (List.slice (signExtend numBits pos).toNat
    (signExtend numBits pos + signExtend numBits (buf_end - pos)).toNat v_s.buffer.slice) ⋯).len.bv
```

That branch is false: the facts near it say that the first length is at
most `s_dst`'s, and that `pos + (buf_end - pos)` neither overflows nor
passes the ring's length, so both lengths are `buf_end - pos`.
`simp_all` has no rule for the length of a `List.slice`. `bv_close`
has one (`List.slice_length`), and then splits on the width of `usize`
(32 and 64) and on the sign bit of each sign-extended value
(`bvk_msb`). A heartbeat counts allocations, so a budget of 150,000
does not bound the memory either. To close `ring_copy`: a closer that
tries only the branch where a side fails (the port's `fail`, the C
side's undefined behaviour), and a refutation of the slice lengths in
`Nat` (`List.slice_length`, and `¬ uaddOverflow` as `pos + n <
2^w`), before `bv_close`. Then the copies themselves: two `memcpy`s of
the ring against two `copy_from_slice`s (`region_copy`).

**Reason 3: the contracts, not the template.** The world's `read` and
`avio_read_partial` now take writable bytes and give `ReadInto`, but no
theorem can use them yet. `host_call` finds a contract's premises among
the hypotheses, or proves a literal's bytes or the variadic arguments
at the call (`premiseAt?`). No hypothesis gives `Writable` of the bytes
at `buf`: each backend's `fill_buffer` statement takes `Region m buf s`,
the buffer holding the port's bytes, which says that the bytes are live,
not that they may be written. And a new ring's undefined bytes break
`Region`. So `stream_lavf.c`'s `fill_buffer` now stops at its call of
`avio_read_partial`, with both sides' calls left (69,446 heartbeats,
8 s). Main's try, whose contract took the `Region`, ran out of its 4M
heartbeats. A scratch copy of its statement with a hypothesis that the
`max_len` bytes at `buffer` are writable goes past the call and runs
out of a budget of 1M heartbeats. Next: each backend's `fill_buffer`
statement takes the bytes at `buf` writable, as the port takes them as
`&mut [u8]`, in place of their values; a premise prover for `Writable`
from that hypothesis or from the ring's `RingAt` (a live talloc block of
`buffer_mask + 1` bytes), and the bounds on `len` by `bv_close` at the
call; then the template of each backend's `fill_buffer` giving
`ReadInto`, and `bs_fill_buffer`'s proof again.

**Reason 8: no change.** The read and seek round's design stands: a
relation of the stream without its ring for each backend's
`fill_buffer`, and a step from `Rel_stream` to it before the call and
back after. The relation would leave out `buffer`, `buffer_mask` and
the ring's `RingApart`. The places in the generator are the relation of
the struct (`src/equiv/ring.rs`, which writes the ring's member), the
predicates of the backends (`Backends_stream_fill_buffer`,
`src/equiv/sides/pointers.rs`), and the contracts of the wrapping
backends' `fill_buffer`, which the read family takes. It changes the
statement of `bs_fill_buffer`, which is proved.

**Checked.** The outputs come from one search of each selection, as
`make equiv` and `make equiv-stream` run it but with `--jobs 1`, on this
branch with main 6aa3337 merged, under the 3 GB watchdog. Before it,
each proof module was rebuilt alone, with no failure. Nothing came from
the cache, as this round changed the library. `misc/`: 87 tries, 71
proved, each theorem with the same outcome and tier as in main's
outputs. `stream/`: 73 tries, 39 proved, the same 39 at the same tiers
as main's. Four open theorems end otherwise than in main's outputs, each
in the table above: `stream_read_partial`, `stream_seek_unbuffered`,
`stream_read_unbuffered` and `stream_lavf.c`'s `fill_buffer`. Every
proved module then built again, with its check of axioms, and so did the
whole project (`lake build`). A script over the 34 open statements of
`stream/` finds the 23 that take `h_s_log`, and none that names
`Handle_stream_log` without taking it. The library's new examples build
with it: 3 of `hb_guard`, 1 of `args_are` on `MP_DBG`'s arguments, 2 of
`ta_alloc_step` and `split_refute` at a failed allocation, and 4 of the
rounding. `read_prefix_check.c` passes, and fails with `-DPLANTED_BUG`
("a byte past the count changed"). `./gates code` and `./gates hygiene`
pass, but for the link check, which github.com refuses from this
machine.

## Status after the outputs round: 71 of 87 proved

This round, outputs, adds a template for a C function that returns a
truth value and gives back a `struct bstr` through a pointer, against
the port's `Option` or pair. It adds frames for an allocation beside
other writes. `misc/` now states three more theorems,
`bstr_decode_hex`, `mp_parse_escape` and `mp_append_escaped_string`,
and proves none of them: it is at 71 of 87 (71 of 84 after the growth
round). `stream/` now states `stream_read_complete`, open: it is at 39
of 73 (39 of 72). No theorem of this round's targets closes. Where each
one stops is in the table at the end of this section. The port is
unchanged, and no contract is added. One theorem has a new hypothesis,
`h_dst_held` (below).

**A truth value and a `struct bstr` through a pointer**
(`src/equiv/truthout.rs`). The C function returns `bool`, and one of
its parameters is a `struct bstr *`. The port does not take that
`bstr` as `&mut`. It gives the `bstr` back together with the truth
value. The template takes three cases:

* The port returns a pair `(bool, &[u8])`, and the C side reads the
  `struct bstr` and moves it (`mp_parse_escape`'s `code`). The relation
  says that C's result is the port's truth value, and that the 16 bytes
  hold the port's slice after the call (`BstrIn`), on both paths.
  mpv's comment says that `code` is unchanged where the function
  returns false. That is not true for the first half of a UTF-16
  surrogate pair with a bad second half: mpv moves `code` past the
  first half and then returns false. The port does the same.
* The port returns `Option<&[u8]>`, and the C side reads and moves the
  `struct bstr` (`mp_append_escaped_string`'s `src`). Where the port
  returns `None`, C returns false and the 16 bytes hold the slice they
  held before. Where the port returns `Some(rest)`, C returns true and
  the 16 bytes hold `rest`.
* The port returns `Option<Vec<u8>>`, and the C side only writes the
  `struct bstr` (`bstr_decode_hex`'s `out`). Where the port returns
  `None`, C returns false and changes nothing but what it allocated
  (`Grown`). Where the port returns `Some(v)`, C returns true. It then
  changes only the 16 bytes at `out` besides what it allocated
  (`GrownIn`), and those bytes hold a view of the bytes of `v`. The
  generator states this case only where each store to the output comes
  right before a `return true`, and each `return true` comes right
  after such a store (`check_on_true`). Otherwise the function gets no
  statement, as before.

**Frames for an allocation beside other writes**
(`equiv/Equiv/Outs.lean`). Before this round, `check_alloc`
(`src/equiv/shape.rs`) refused a C function that allocates under a
talloc parent and also writes through a pointer or uses the outside
world. No frame said both. Two frames now do:

* `GrownIn m m' ctx rs` is `Grown`, except that the bytes of the
  regions `rs` may change.
* `TaGrownIn m m' p q rs` is `TaGrown`, except that the bytes of the
  regions `rs` may change too.

`grownIn_of_grown` and `taGrownIn_of_taGrown` prove each one from the
frame without the regions. A theorem with a talloc buffer and a
`struct bstr` that it moves also assumes `TaApartRef m dst q_dst code`.
This says three things: the 16 bytes at `code` are apart from the 16
bytes at `dst`; they are in another block than the buffer `q_dst`; and
the bytes that `code` views are in another block than both. So when the
buffer grows, the `struct bstr` at `code` and the bytes it views do not
change. Rust's borrow rules give the port the same: a `&mut Vec<u8>`
and a `&[u8]` do not overlap. A function that allocates and may also
give the stream a new buffer has `Rebuffered` in place of `GrownIn`
(`src/equiv/rebuffer.rs`). `Rebuffered` already allows new live talloc
blocks with no destructor, so it also covers what the function
allocates.

The theorem of `mp_parse_escape`, with the two contracts shortened:

```lean
theorem mp_parse_escape (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (talloc_ctx : Achates.Ptr) (h_talloc_ctx : Equiv.TallocParent m talloc_ctx)
    (dst : Achates.Ptr) (q_dst : Achates.Ptr) (v_dst : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (h_dst : Equiv.TaBstr m dst q_dst v_dst.val)
    (code : Achates.Ptr) (s_code : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_code : Equiv.BstrIn m code s_code) (h_dst_code : Equiv.TaApartRef m dst q_dst code)
    (h_dst_fits : Equiv.TaFits m q_dst v_dst.val.length) (h_dst_short : Equiv.TaRoom v_dst.val)
    (h_dst_room : ∃ y, (rmpv_misc.common.mp_parse_escape v_dst s_code) = .ok y ∧
      Equiv.TaRoom y.2.val)
    (h_dst_heap : Equiv.NotStatic Misc.Statics.init dst)
    [Misc.Ext.av_log2] (contract_av_log2 : ..) [Misc.Ext.strtoll] (contract_strtoll : ..) :
    Equiv.Equal (fun r m' y => Equiv.TaGrownIn m m' dst q_dst [(code, 16)] ∧ y.1.1 = r ∧
        Equiv.BstrIn m' code y.1.2 ∧ ∃ q', Equiv.TaBstr m' dst q' y.2.val ∧
        Equiv.TaFits m' q' y.2.val.length ∧ Equiv.TaFresh m q_dst q')
      (fun fuel => Misc.Common.Common_c.mp_parse_escape fuel talloc_ctx dst code) m
      (rmpv_misc.common.mp_parse_escape v_dst s_code)
```

In words: `dst` points to a `struct bstr` whose talloc buffer holds the
bytes of `v_dst`. `code` points to a `struct bstr` that views the bytes
of `s_code`. The two are apart as `TaApartRef` says. The buffer has the
hypotheses of a talloc buffer that grows ("Status after the growth
round"). Then the C side returns where the port does. C's result is the
port's truth value. `code` views the port's slice. `dst` holds the
port's vector, in a buffer that fits its length and that is the old
buffer or a block the call made. Nothing else changed but the buffer,
the 16 bytes at `dst` and at `code`, and new talloc blocks.

`mp_append_escaped_string` has the same shape, with the `Option` case
for `src`. It also takes `[Achates.Adjacency]`: its "guarantee copy"
compares `dst->start` with `src->start`, two pointers that the layout
may make equal.

**The new hypothesis**, of `mp_append_escaped_string` only:
`h_dst_held : q_dst ≠ Achates.Ptr.null`. In words: `dst` holds a
talloc allocation already. Where `dst` holds none, and `src` has no
escape before its end or its first `"`, mpv leaves `dst` a view into
the bytes of `src`, not a copy, while the port returns a vector. mpv's
comment says the function guarantees a copy, but the test compares
`dst->start` with `src->start` after `src` has moved past the bytes it
copied. So the two pointers are equal only where no bytes were copied.
The hypothesis has a cost: json's `read_str` calls the function with
`unescaped = {0}`, so the theorem of `read_str` could not take this
theorem as a step as it is stated now. `read_str` calls it only for a
string with an escape, and there C allocates. A statement for a `dst`
that holds none, on that path, is a next step.

**Checked against mpv's code.** `docs/research/outs-check/outs_check.c`
compiles mpv's own `ta/`, `misc/bstr.c` and `common/common.c` and runs
27 cases: 9 of `bstr_decode_hex`, 10 of `mp_parse_escape` and 8 of
`mp_append_escaped_string`. For each case it checks each claim of the
theorem's relation against the port's result for the same arguments.
The port's result is written into each case from the port's code. With
gcc 13.3 and glibc 2.39 on x86-64, it prints "27 cases, 3 outside the
hypothesis, 0 differ" and exits with 0. The 3 are the cases where
`dst` holds no allocation and `src` has no escape: there mpv leaves a
view (above). With `-DPLANT`, the program makes three claims wrong on
purpose: `bstr_decode_hex` writes its output when it returns false too;
`code` is unchanged wherever `mp_parse_escape` returns false (mpv's
comment); and there is no `h_dst_held`. Then 8 cases differ, and it
exits with 1.

**Where each new theorem stops.** Alone (`--only`, `--jobs 1`):

* `bstr_decode_hex`: the allocation tier's script stops at
  `UInt.div` on the C side, `hex.len / 2`, the size of the array it
  allocates before its loop (95,101 of 4M heartbeats, 7.4 s, a peak of
  0.18 GB). No loop script is tried (the table below).
* `mp_parse_escape`: the allocation tier's script stops at its first C
  step, the `alloca` of its seven locals (2,075,806 of 4M heartbeats,
  94 s, 0.25 GB).
* `mp_append_escaped_string`: the allocation tier's script stops where
  a `simp` makes no progress, near the end of its budget (3,971,840 of
  4M heartbeats, 150 s, 0.54 GB).
* `stream_read_complete`: the struct tier's script stops where a `simp`
  passes its cap of steps (3,614,415 of 4M heartbeats, 247 s,
  1.93 GB). The search gives the reason "struct: what the members'
  reads leave is not closed by tier 1's steps".

A peak is the largest anonymous memory of one process of the search,
which the 3 GB watchdog samples each second. The statements of these
searches are the ones in the outputs.

**`SEARCH_VERSION`** is unchanged. Every change of this round shows in
the keys of the theorems it touches: their statements, and the text of
`Equiv/Outs.lean`, which only they import. In the run that wrote the
outputs, the `misc/` search took 84 theorems from the cache and
searched the 3 new ones, which stopped as above: `bstr_decode_hex` at
95,101 heartbeats in 8.0 s, `mp_parse_escape` at 2,075,798 in 98 s,
and `mp_append_escaped_string` at 3,971,836 in 147 s. The `stream/`
search took 70 from the cache and tried 3: `stream_read_complete`, new,
which stopped as above (3,614,412 heartbeats in 259 s), and the two
whose entries are stopped tries, which every search runs again, as on
main. The watchdog stopped `stream_concat.c`'s `fill_buffer` after
246 s, at 1,880,737 heartbeats (3.12 GB), and `ring_copy` after 116 s
(3.06 GB). A bump would have searched all 160 again.

**Open, and why.** The targets of this round, each with the place it
stops:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `bstr_decode_hex` | The allocation tier, at `UInt.div` (`hex.len / 2`), before the loop: 95,101 of 4M heartbeats, 7 s | A loop template of the allocation tier for a loop that stores into an allocation made before the loop: `arr[len++] = (a << 4) \| b`, into `talloc_array(talloc_ctx, char, hex.len / 2)`, against the port's vector that it pushes to. Its invariant: the bytes stored so far are the port's vector, the cursor `hex` is the port's slice, and the array is a live talloc block under the parent. Where C returns false, it frees the array, which `Grown` allows. A theorem with a `struct bstr *` parameter tries only the slot loop template (`Equiv/SlotLoop.lean`), which allocates nothing, and the allocation tier's one loop template (`loops::alloc_count`) counts the bytes of a C string before an allocation. So the search's reason ends at "no loop template of the allocation tier fits", with no reason of a template |
| `misc/` `mp_parse_escape` | The allocation tier, at its first C step, the `alloca` of its seven locals: 2,075,806 of 4M heartbeats, 94 s | It has no loop of its own: the loops are in its callees `bstr_xappend`, `bstrtoll` and `mp_append_utf8_bstr`. It takes two contracts (`av_log2`, `strtoll`), and for a theorem with contracts the generator tries only the contract steps, which take libc contracts alone; the allocation tier's script unfolds every callee. What it needs is each callee's theorem as the step at its call, as the growth round's template does with `bstr_xappend`'s (`known_call_step`), and each call passes the address of a local. `bstr_xappend` gets a view of `replace` or `c`, one stack byte, which needs `TaApart` of a block of the frame and the buffer (`taApart_static` takes only a string literal's block). `bstrtoll` gets `&num` for the rest it gives back, a call step at a caller's own local, as `mp_strip_ext` needs. And two of the callees' theorems are open: `bstrtoll`'s (the loop tier's invariant does not close it, "Status after the chain round") and `mp_append_utf8_bstr`'s |
| `misc/` `mp_append_escaped_string` | The allocation tier, where a `simp` makes no progress: 3,971,840 of 4M heartbeats, 150 s | `mp_parse_escape`'s theorem as a step, inside the loop of `mp_append_escaped_string_noalloc`, which has no Rust counterpart: the port has one function, whose loop only finds where to stop, as Aeneas does not translate a loop that returns a borrowed value. So a loop template must relate C's loop and its returns from inside to the port's loop and the code after it. It must also take callees that grow the buffer and have loops of their own; the template of `src/equiv/taloop.rs` takes none |
| `stream/` `stream_read_complete` | The struct tier, where a `simp` passes its cap of steps: 3,614,415 of 4M heartbeats, 247 s, 1.93 GB at the peak | A loop template at the struct tier that also allocates: the loop grows `buf` with `talloc_realloc_size` and calls `stream_read` on the rest of it. Its invariant would carry `Rel_stream` of the stream with `Rebuffered` from the start, the bytes read so far against the port's vector, and the size of the buffer against the port's `bufsize`. And `stream_read`'s theorem as the step of each pass; it is open (the read and seek family). The statement does not say that the result's bytes are in a block under `talloc_ctx`; it says what they hold (`IsBstrOrNull`) |
| `misc/` `mp_strip_ext` | As in "Status after the callers round" (cached): tier 2 stops at `Mem.zero` of its local `root = {0}` | As there, and in this order. (1) A statement of `split_ext` for a `root` whose 16 bytes hold `(bstr){0}` against the port's empty slice; `split_ext`'s theorem takes `BstrIn` of a view. (2) A call step at `&root`, a local of the caller: its 16 bytes may be written (`AccessOk` of a new stack block) and lie apart from what `path` views (`OtherView`). (3) Then `ev_run` takes the call, as `split_ext` is the only callee with a loop. (4) The leaf, `root.len ? root : path`. Why the callers round's try passed 3 GB: no fact of `&root` fits `split_ext`'s theorem, so `ev_run` did not take the call, and `call_step` took it. `call_step` proves the callee the same at every fuel with `equal_any_fuel (by intros; rfl)`. For a callee with a loop (`Fuel.mk fuel`), that equation is false, and `rfl` unfolds the loops of `split_ext` and its callees while it tries. A check in `call_step` that refuses a callee whose C side has a loop would make the try fail at once; it is a change of `Equiv/LoopTactic.lean`, a library module, which every theorem's key holds, so every theorem would be searched again. This round did not make it |
| `misc/` `mp_split_proto` | As in "Status after the callers round" (cached): tier 2 stops at an `alloca` of the C side | As there. It calls two callees with a loop, `mp_is_url` and `bstr_split_tok` (through `bstr_find`). `ev_run` fixes the fuel bound at the first such call. To keep the bound open across the first call, the library needs a lemma that a C run that returns at one fuel returns the same at every larger fuel. That lemma depends on each function's definition: it needs a proof for each fuelled definition, which a tactic could generate, and the library has neither. Then the call steps at `&r` and `out_url`, and `r`'s view must outlive the pop of four locals |
| `misc/` `mp_dirname` | As in "Status after the splits round" (cached) | As there: a step for the call that only the port makes (`bstr0(path)` before `mp_basename`), then `mp_basename`'s theorem on the port's slice. Not worked on this round |
| `misc/` `bstr_split` | As in "Status after the splits round" (cached) | As there: a template for its own counting loop (`bstrspn`'s). Not worked on this round |
| `misc/` `write_json_str` | As in "Status after the growth round" (cached) | As there. It calls `bstr_xappend_asprintf`, which has no theorem (below), so no loop template could take it before that one has. Then two loops, and a lemma that keeps `str` apart from the buffer after each growth, from `TaApartPtr` at the start and `TaFresh` of each call; this round did not write that lemma, as the theorem would still stop at `bstr_xappend_asprintf` |
| `misc/` `mp_append_utf8_bstr` | As in "Status after the growth round" (cached) | As there: a loop of the allocation tier for `PUT_UTF8`, which stores into the local `data[8]`, with `av_log2`'s contract; then `bstr_xappend`'s theorem on a view of that local, which needs `TaApart` of a block of the frame and the buffer, the step `mp_parse_escape` needs too. Not worked on this round |
| `misc/` `json_write`, `json_write_pretty`, `json_append_str` | No statement, as before | A template for `char **dst`, a talloc C string that grows, against the port's `Vec<u8>`, whose length the port finds with `strlen`. `json_write` and `json_write_pretty` also need `json_append`'s theorem, and `json_append` takes an `mpv_node` tree, which only the comparison template takes. Not worked on this round |
| `misc/` `bstr_sanitize_utf8_latin1`, `bstr_validate_utf8` | As in "Status after the growth round" (cached) | As there. Not worked on this round |
| `misc/` `bstr_xappend_asprintf`, `bstr_xappend_vasprintf` | No statement, as before: "parameter lists differ" and a `va_list` argument against a slice | The relation exists: `Equiv.Contract.ArgsAre` relates the C model's variadic arguments (`List VArg`) to the port's `&[CArg]` one by one, and `VaHolds` says what a `va_list` holds. `vsnprintf`'s contract uses both, and `docs/research/contract-check/vsnprintf_check.rs` checks it. What is missing: (1) an argument template that binds `ArgsAre` for C's `...` and `VaHolds` with `ArgsAre` for a `va_list`; (2) a result template for the port's `Result<i32, PrintfError>` against C's `int`: the length where the port gives the text, -1 and the length of `s` unchanged where it gives `Failed`, and no claim for the port's other errors, which are what it does not model; (3) steps for the model's `VaList.enter`, `call`, `start`, `copy`, `passing`, `end`, `checkEnded` and `leave`, which no tier has; (4) the two calls of `vsnprintf` in `bstr_xappend_vasprintf`, once into the free space and once after `resize_append`, each through the contract, which gives the same text both times. Not worked on this round |

The other open theorems of `misc/`, `canonicalize`, `mp_path_exists`,
`mp_path_isdir` and `mp_mkdirp`, were not targets of this round. Their
reasons are as in "Status after the chain round" and "Status after the
tables round".

**Checked** by the searches of the four new theorems alone, by the run that
wrote the outputs, by `outs_check.c` with and without its planted
bugs, by unit tests of the generator (`src/equiv/truthout_tests.rs`:
the statement of each case, the hypothesis `h_dst_held` for an
`Option` beside a talloc buffer and not for a pair, no statement for
an output the C side writes other than right before it returns true,
and what the template does not take; `src/equiv/rebuffer_tests.rs`:
`Rebuffered` in place of `GrownIn` for a function that also allocates;
`src/equiv/shape_tests.rs`: an allocation beside a C string given
back), by `lake build` of `Equiv.Outs` and of every module of both
selections, one at a time, by the pilot tests, which write every
statement again from the committed caches and compare it with the
committed outputs, and by the gates. No proof module changed, so there
is no new `#print axioms` to read. A first set of the single searches
ran with a binary built before the last change of the generator (the
trap in `docs/equiv-handoff.md`): it said that `stream_read_complete`
had no theorem. The searches above are from the rebuilt binary; the
three `misc/` statements are the same from both.

## Status after the growth round: 71 of 84 proved

This round, growth, makes the theorem of `bstr_xappend` chain, so that a
caller may call it again on what the last call gave back, and adds a
loop template whose pass is that theorem. `misc/` is at 71 of 84 (70 of
84 after the callers round): `add_indent` is proved at the loop tier.
`stream/` is at 39 of 72, as before. The port is unchanged, and no
contract is added. The four theorems of a talloc buffer that grows have
new hypotheses (below).

**A bound a call gives back** (`equiv/Equiv/TaBuf.lean`,
`equiv/Equiv/TaGrow.lean`, `src/equiv/tabuf.rs`). `bstr_xappend`'s
theorem assumed `TaSmall`, an allocation under 2^20 bytes, and its
result said nothing of the allocation after the call, so a second call
had no hypothesis. It now assumes `TaFits`: the allocation holds at
most 2^20 bytes or twice the bytes the buffer holds and one more,
whichever is more. Its result says `TaFits` again of the buffer after
the call, with the new length, and `TaFresh`: the buffer after the call
is the one before, or a block the call made, as `taGrown_trans` needs
to chain two calls' frames. The leaf of `Equiv/TaGrow.lean` proves
both.

`resize_append` keeps the bound: it grows only when the bytes do not
fit, to `size + max(append.len + 1, size)`, which is at most twice the
new length and one more (the one more where the buffer held nothing).
`docs/research/tabuf-check/bound_check.c` runs mpv's own `misc/bstr.c`
and `ta/` on 9,193 cases: NULL and every buffer of at most 24 bytes,
with every count it can hold and up to 24 bytes appended, and buffers
near 2^19, 2^20 and 2^21 bytes. The bound held before the call in
9,018 of them, and after the call in all 9,018. The bound the appends
round proposed, `max(2^20, 2 * len)`, is one byte short: in 3 cases, a
buffer that holds nothing and gets as many bytes as it has grows to
twice that and one more. With `-DPLANT`, where `talloc_realloc_size`
asks for half as much again, 356 cases break the bound and the program
exits with 1.

The hypotheses of the four theorems (`bstr_xappend`, `add_indent`,
`write_json_str`, `mp_append_utf8_bstr`), in words, for a buffer
parameter `s`:

* `h_s_fits : Equiv.TaFits m q_s v_s.val.length`, in place of
  `TaSmall`: the allocation at `q_s` holds at most 1 MiB or twice the
  length of `v_s` and one byte, whichever is more.
* `h_s_short : Equiv.TaRoom v_s.val`, new: `v_s` holds fewer than
  2 MiB. The next one gives it, as the port only appends, but a loop
  needs it of each vector on the way.
* `h_s_room : ∃ y, <the port's call> = .ok y ∧ Equiv.TaRoom y.val`, in
  place of `∀ y, <the port's call> = .ok y → Equiv.TaRoom y.val`: the
  port's call returns, and the vector it gives back holds fewer than
  2 MiB. A loop's invariant takes the port's result from it. In the
  two proved theorems it leaves out no input that the other hypotheses
  allow. `bstr_xappend`'s port fails only where `append.len() + 1`
  reaches `usize::MAX / 2` (the `assert` of `resize_append`;
  `h_append_small` keeps it below 2^20) or where the vector's length
  overflows a `usize` (`TaRoom`). `add_indent`'s port adds 1 only to a
  count below `indent`, an `i32`, and calls `bstr_xappend` with one
  byte at a time. In `mp_append_utf8_bstr`, open, it leaves out the
  code points from 2^31 on: there the port shifts a `u32` by 36, which
  fails in Aeneas's model (a shift by 32 or more), and C's `PUT_UTF8`
  shifts a `uint32_t` by 36, which is undefined. All of this is read
  from the sources, and not run. This round did not look at where
  `write_json_str`'s port fails.
* `h_s_heap : Equiv.NotStatic Statics.init s`, new, where the C side
  reads static objects (all four: the `assert` in `resize_append` reads
  its message): `s` points to a local or an allocation, not to a
  variable at file scope or a string literal. The growth writes the 16
  bytes of the `struct bstr`, and the caller's later steps read the
  static objects as `Statics.init` left them.

No program checks the last three: they are about the arguments and the
port's result, not contracts.

The theorem of `add_indent`:

```lean
theorem add_indent (m : Achates.Mem) (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (b : Achates.Ptr) (q_b : Achates.Ptr) (v_b : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)
    (h_b : Equiv.TaBstr m b q_b v_b.val) (indent : Achates.I32)
    (h_b_fits : Equiv.TaFits m q_b v_b.val.length) (h_b_short : Equiv.TaRoom v_b.val)
    (h_b_room : ∃ y, (rmpv_misc.json.add_indent v_b (Equiv.i32 indent)) = .ok y ∧
      Equiv.TaRoom y.val)
    (h_b_heap : Equiv.NotStatic Misc.Statics.init b) :
    Equiv.Equal (fun r m' y => Equiv.TaGrown m m' b q_b ∧ ∃ q', Equiv.TaBstr m' b q' y.val ∧
        Equiv.TaFits m' q' y.val.length ∧ Equiv.TaFresh m q_b q')
      (fun fuel => Misc.Misc.Json_c.add_indent fuel b indent) m
      (rmpv_misc.json.add_indent v_b (Equiv.i32 indent))
```

In words: the static objects are as `Statics.init` leaves them; `b`
points to a `struct bstr` whose buffer holds the bytes of `v_b`, in an
allocation that fits their number; `v_b` holds fewer than 2 MiB, and so
does the vector the port's call returns; `b` is no static object. Then
the C side returns where the port does. The C side changed only the
buffer and the 16 bytes of the `struct bstr` (`TaGrown`), which holds
the port's vector, in a buffer that fits its length and is the old
buffer or a block the call made.

**A loop whose pass grows the buffer** (`src/equiv/taloop.rs`,
`equiv/Equiv/TaLoop.lean`). The template takes a pair by its shape. The
C function takes one talloc buffer and otherwise scalars. Its loop
counts from 0 by 1 below an `int` argument, and the count is the only
variable the loop sets. Every function it calls has a theorem, at least
one of them grows the buffer, and none of them loops (a callee's
theorem is a step at any fuel only then). The port calls
`<name>_loop` from 0, and that loop takes the vector, the bound and the
count, tests `n < x`, adds `1#i32`, and returns the vector at the end.
The script:

* takes the port's result `z` from `h_b_room` and follows the port's
  body on `hz` (`ta_replay`), so that the port's side is `z` at every
  step;
* runs the C side alone, with each callee's theorem as the step at its
  call (`known_call_step`, which finds the theorem in the context by
  the callee's name and proves its hypotheses with `ta_arg`);
* carries the buffer's facts from call to call in `Equiv.TaChain`: the
  static objects as `Statics.init` left them, `TaGrown` from the memory
  at the start, `TaBstr` of the vector so far, `TaFits` and `TaFresh`.
  The static objects survive a growth (`staticsReady_taGrown`): the
  initialiser makes only static blocks, none with a parent (`Keeps`,
  shown by `keeps_run`), so none is the buffer or moves with it, and
  `NotStatic` puts the struct in another block;
* at the loop, takes the loop rule (`ta_count`), with the invariant
  that the C count is the port's, the chain holds, and the port's loop
  returns `z` from the state;
* proves `TaApart` of a string literal and the buffer
  (`taApart_static`): the static initialiser leaves the literal's block
  read-only, and the struct and its buffer are blocks the C side may
  write;
* proves `TaRoom` of each vector on the way, as the port's functions
  only append (`ta_grows_fn`, `ta_grows_loop`) and the last vector is
  short.

**Costs.** Alone (`--only`, `--jobs 1`), `add_indent` took 2,215,376 of
its 3M heartbeats, in 195 s, at a peak of 1.9 GB. In the run that wrote
the outputs, 2,215,375 in 197 s; the peak of that `misc/` search was
1.85 GB. `bstr_xappend` took 1,894,137 of its 4M in that run, in 300 s
(1,775,030 in 136 s after the appends round, which proved less of the
buffer after the call). A theorem's count is the sum over its file:
`add_indent`'s file proves `bstr0` and `bstr_xappend` again as steps.

**`SEARCH_VERSION`** is unchanged. Every change of this round shows in
the keys of the theorems it touches: their statements, scripts and
imports, and the text of the modules they import. In the run that
wrote the outputs, the `misc/` search found 4 keys changed, those of the
four theorems of a talloc buffer (their statements, the text of
`Equiv/TaBuf.lean` and `Equiv/TaGrow.lean`, which they import, and for
`add_indent` its script and `Equiv/TaLoop.lean`), and took the 80
others from the cache. The `stream/` search took 70 from the cache and
tried the two whose entries are stopped tries, which every search runs
again, as on main: the watchdog stopped `stream_concat.c`'s
`fill_buffer` after 228 s, at 1,880,743 heartbeats, and `ring_copy`
after 107 s. A bump would have searched all 156 again.

**Open, and why.**

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `write_json_str` | No loop script is tried: the loop templates take no callee given its emitted definition or a contract, and it takes `vsnprintf`'s contract, so this round's template is not offered either. Its one try, the allocation tier's straight script, stops where a `simp` makes no progress (1,547,660 of 4M heartbeats, 98 s) | Two loops: a scan for the next byte to escape, inside the loop over the string; the template takes one loop that counts. Each pass appends a view into `str`, which needs `TaApart` of `str`'s block and the buffer after each growth: `TaApartPtr` holds at the start, and no lemma carries it past a growth yet (`TaFresh` would give it: the new buffer is a block the call made). The literals it appends are apart by `taApart_static`. And `bstr_xappend_asprintf`, for `"\\%c"` and `"\\u%04x"`, has no theorem: the C function is variadic, and the port takes the arguments as a slice ("Allocation and growth") |
| `misc/` `mp_append_utf8_bstr` | No loop script is tried, as it takes `av_log2`'s contract. Its one try, the allocation tier's straight script, stops at once where a `simp` makes no progress (112 heartbeats, 2 s) | A loop of the allocation tier for `PUT_UTF8`, which stores each byte into the local `data[8]` (a step for those stores, as `bstr_sanitize_utf8_latin1` needs), with `av_log2` as a contract. Then `bstr_xappend`'s theorem as the step on a view of that local, which needs `TaApart` of a block of the frame |
| `misc/` `bstr_decode_hex` | No statement: no result kind for a C truth value against `Option<Vec<u8>>`. Not worked on this round | As in "Status after the results that are NULL or related round": a result kind (`false` and `*out` as it was against `None`, `true` and `*out` holding the port's bytes against `Some`), then a frame for an allocation under a parent together with a write through `out`, which `check_alloc` (`src/equiv/shape.rs`) refuses |
| `misc/` `mp_parse_escape`, `mp_append_escaped_string` | No statement: no result kind for a C truth value against `(bool, &[u8])` or `Option<&[u8]>`. Not worked on this round | As there: a result kind for a truth value and a `struct bstr` moved through a pointer (`code`, `src`), then the same frame, as both grow `dst`, a talloc buffer |
| `stream/` `stream_read_complete` | No statement: the C side allocates under a talloc parent and also uses the outside world (`check_alloc`). Not worked on this round | As there: a frame for an allocation together with the outside world. It grows its buffer with `talloc_realloc_size` in a loop around `stream_read` |
| `misc/` `bstr_sanitize_utf8_latin1` | As in "Status after the results that are NULL or related round" (its key did not change): its one try stops before the loop, at a `Mem.storeBytes` into one of its stack slots (110,260 of 4M heartbeats). Not worked on this round | As there: a step of the allocation tier for that store, then a loop template that takes `PUT_UTF8`'s loop with `av_log2` as a contract |
| `misc/` `bstr_validate_utf8` | As before (cached): no loop template fits, as it has two loops; tier 2 stops at the C side's `forIn` (12,131 heartbeats). Not worked on this round | A template for two loops, where the inner one is `bstr_decode_utf8`'s step, which writes its local `s` |
| `misc/` `json_write`, `json_write_pretty`, `json_append_str` | No statement: no template for `char **` against `Vec<u8>`. Not worked on this round | A relation of `char **dst`, a talloc C string that grows, with the port's vector, whose length the port finds with `strlen` ("Allocation and growth"). Then `json_append`'s theorem, over an `mpv_node` tree |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms), by `#print
axioms` at the end of the proof modules of `add_indent` and
`bstr_xappend` (`propext`, `Classical.choice`, `Quot.sound`), by `lake
build` of every module of both selections, one at a time,
`Equiv.TaLoop` among them, by searches of `add_indent` and
`bstr_xappend` alone, by `bound_check.c` with and without its planted
bug, by unit tests of the generator (`src/equiv/taloop.rs`: the script
of `add_indent`, compared with one that Lean proved with the theorems
of `bstr0` and `bstr_xappend` given, and no script for a callee without
a theorem, for calls that only read the buffer, for a count that goes
down, for a second buffer or a slice argument, or for a callee with a
loop of its own; `src/equiv/tabuf_tests.rs`: `NotStatic` only where
the C side reads static objects), by the pilot tests, which write every
statement again from the committed caches and compare it with the
committed outputs, and by the gates. A restart of the machine stopped
the first run that was to write the outputs, during the `misc/`
search; the numbers here are from the second, started after every
module was built. The other proof modules of both selections did not
change; `misc/` has one new one.

## Status after the callers round: 70 of 84 proved

This round, callers, lets more callers take their callees' theorems as
steps. `misc/` is at 70 of 84 (69 of 84 after the results that are
NULL or related round): `mp_get_ext` is proved at the loop tier.
`stream/` is at 39 of 72 (38 of 72 before): `bstr_getline` is proved at
the loop tier, with the theorem of `misc/`'s `bstr_splitchar` as its
step. The port is unchanged, and no contract is added. Three statements
have a new hypothesis (below).

**A callee that reads the static objects** (`Sides::summary`,
`src/equiv/sides.rs`). A callee's theorem that assumes `StaticsReady` is
now a step of a caller that assumes it too. At the call, the caller's
memory has its locals on top of the memory it started with.
`StaticsReady.frame` (`equiv/Equiv/SlotView.lean`) carries the fact
there: it holds in every memory that has each block of the memory at
the start as it was, and the caller's pushes and its stores into its
own locals leave those blocks so. A rule of `contract_arg` applies it
at the call. `split_ext` reads the `"."` it passes `bstrspn`, and
`mp_is_url` reads `"://"`.

**A callee's bound, given to its caller** (`src/equiv/carry.rs`).
`split_ext` and `bstr_split_tok` hold for a `struct bstr` argument
shorter than 2^31 bytes (`src/equiv/short.rs` says why). A caller that
passes its own `struct bstr` parameter to such a callee, itself or a
load of the local copy it makes, now has the same bound on that
parameter. That is the new hypothesis, `h_path_short : s_path.length <
2 ^ 31`, in `mp_get_ext`, `mp_strip_ext` and `mp_split_proto`. In words:
`path` is shorter than 2^31 bytes, as the theorem of `split_ext` (in
`mp_split_proto`, `bstr_split_tok`), which it is passed to, needs. It is
a hypothesis about the argument, not a contract, so no program checks
it. Without it `mp_strip_ext` would be false: for a path of 2^31 + 5
bytes, `docs/research/views-check` shows C's `split_ext` give `*root` a
length of 1 where the port's root has 2147483644 bytes, and both sides
of `mp_strip_ext` return that root (read from the two sources, and not
run as compiled C).

**Where a callee's views lie** (`src/equiv/blocks.rs`,
`equiv/Equiv/SlotView.lean`). A caller that pops its locals after a call
must know that the callee's views are not in them. A callee's theorem,
stated again as a step, now says where its views lie: `Equiv.SameBlock
[str] r` (the result points into the block that `str` points into),
and, for a `bstr` it writes into 16 bytes it was given, `Equiv.SlotView
m' rest [str]` (the 16 bytes hold a view into that block). The callee's
own script proves the theorem stated again, so the main statements do
not change. The caller's leaves pop its
locals (`view_pop_leaf`, `view_store_leaf`), and the views survive by
`IsBstr.keep` and `BstrIn.keep`.

**A callee given NULL for the `bstr` it may write** (`blocks::at_null`,
`equiv/Equiv/NullView.lean`). `mp_get_ext` is `return split_ext(path,
NULL);`, and `split_ext` writes `*root` only where `root` is not NULL.
Where every call passes NULL, the step is `split_ext`'s theorem without
`root`: its binders and facts go, the memory is `Unchanged`, and the
proof is `split_ext`'s script without the step that takes `root`'s fact
apart. Its result may be `(bstr){0}` (`IsBstrOrNull`), and
`Equiv.SameBlockOrNull [path] r` says that it is, or that it is a view
into `path`'s block. The caller's leaf pops its local by
`IsBstrOrNull.move`. The port takes `&path[..0]` before the call:
`ev_run` steps it first (`index_to_zero`), so that the call is the
port's next step.

**A `misc/` callee in a `stream/` theorem** (`src/equiv/sides/linked.rs`).
`stream/`'s `bstr_getline` is `bstr_splitchar(str, rest, '\n')`, and
`bstr_splitchar` is a `misc/` function that the linker gives `stream/`
as a definition. The step is `misc/`'s theorem, stated again over
`stream/`'s copy of the Rust function
(`rmpv_stream.rmpv_misc.bstr.bstr_splitchar`) and with where its views
lie. Its proof rewrites to `misc/`'s copy (`with_unfolding_all rfl`:
both are Aeneas's translations of the same Rust function) and runs
`misc/`'s script. The linker does not link a definition that reads
`misc/`'s static objects (the round before), so no such step reads
them.

**No step for a call that passes a caller's own local**
(`blocks::at_calls`). A callee's theorem whose parameter holds a `bstr`
the callee may write (`BstrIn`, `BstrSlot`) is no step of a caller that
passes there a local of its own, other than its copy of a parameter:
`mp_strip_ext`'s `&root`, which holds `(bstr){0}`, and
`mp_split_proto`'s `&r`, left undefined. No step takes such a call yet.
With the step offered, `mp_strip_ext`'s try at the loop tier passed
3 GB after 303 s, and the watchdog stopped it. `ev_run` takes a call of
a callee with a loop, but not this one, as no fact of `&root` fits
`split_ext`'s theorem. `call_step` took the call, and the `rfl` in its
`equal_any_fuel (by intros; rfl)` unfolded `split_ext`'s loops. A
stopped try's entry is never taken from the cache, so every search
would have run it again. Without the step, both theorems go back to
tier 2, as before the round.

**Costs.** Alone (`--only`, `--jobs 1`), `mp_get_ext` took 1,183,170 of
its 3M heartbeats, in 127 s, and `bstr_getline` 1,067,310, in 92 s. In
the run that wrote the outputs: 1,183,168 in 127 s, and 1,067,310 in
99 s. A theorem's count is the sum over its file: `mp_get_ext`'s file
proves `split_ext` and its four callees again as steps, and
`bstr_getline`'s proves `bstr_splitchar` and its three.

**`SEARCH_VERSION`** is unchanged. Every change of this round shows in
the keys of the theorems it touches: their statements, scripts and
imports, and the text of the modules they import. A probe that computed
each theorem's key with this round's generator and compared it with the
committed caches found 7 that differ: `misc/`'s `mp_get_ext`,
`mp_strip_ext` and `mp_split_proto` (the new hypothesis, and the step),
and `stream/`'s `bstr_getline`, `bstr_eatstart0` (its file now proves
its callees' theorems as steps and imports their modules), and
`ring_copy` and `stream_concat.c`'s `fill_buffer`, whose entries are
stopped tries and so are searched again every time. A bump would have
searched all 156 again. The cache's own rule (`src/equiv/cache.rs`) is
to bump it for a change of the search that the hashed files do not
show.

**Open, and why.**

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `mp_strip_ext` | Tier 2, the only tier tried, as before the round. It stops at `Mem.zero`, which clears the length of its local `root = {0}` on the C side (295,492 of 4M heartbeats, 24 s) | First, a statement of `split_ext` for a `root` whose 16 bytes hold `(bstr){0}` against the port's empty `&path[..0]`: after the call they hold a view into `path`'s block, or still `(bstr){0}` where the path has no extension, and then the port's root is the empty slice it was given. Then the call step at `&root`, a local of the caller: its 16 bytes, which the caller sets to NULL and 0 (`Mem.store`, `Mem.zero`), may be written (`AccessOk` of a new stack block), and they lie apart from the view `path` (`OtherView`: a new block against a view in the old memory). `ev_run` then takes the call, as `split_ext` is the only callee with a loop. Then the leaf, `root.len ? root : path` against `if root.is_empty() { path } else { root }`: both sides test the root's length, and the view either side returns outlives the pop of the two locals |
| `misc/` `mp_split_proto` | Tier 2, the only tier tried, as before the round. It stops at an `alloca` of the C side (559,434 of 4M heartbeats, 51 s), and the search names the static object it reads as the reason ("memory: static tables against Aeneas constants") | It calls two functions with a loop, `mp_is_url` and `bstr_split_tok` (through `bstr_find`). `ev_run` fixes the fuel bound at the first such call, and `call_step` takes no callee with a loop: `equal_any_fuel` needs the callee's C side to be the same at every fuel, and its `rfl` unfolds the callee. A try with the other steps written by hand timed out there, at `isDefEq` (800K heartbeats). One way to keep the bound open across the first call: the C side's runs are monotone in the fuel, so that a run that returns at one fuel returns the same at every larger one. The library has no such lemma. Past that, the call step at `&r` (a new stack block, left undefined: `BstrSlot`) and `out_url`, with the two apart (`ApartAt`), each apart from `path` (`OtherView`) and each in another block than the static `"://"` (`OtherBlock`; `Statics.init` makes that block read-only, and the slots are written). Then `r`'s view must outlive the pop of four locals, and where `path` is no URL, C's `(bstr){0}`, built in a compound literal, stands against the port's `&path[..0]` (`IsBstrOrNull`) |
| `misc/` `mp_dirname` | As in "Status after the splits round": its key did not change, and the search took its outcome from the cache | As there: a step for the call the port makes alone (`bstr0(path)` before `mp_basename`), then `mp_basename`'s theorem on the port's slice, the pointer difference from `CTail`, and a `TailFrom` that bounds `k` by the content's length. Not worked on this round |
| `misc/` `bstr_split` | As in "Status after the splits round" (cached) | A template for its own counting loop (`bstrspn`'s), then the steps `bstr_split_tok` has. Not worked on this round |
| `misc/` `add_indent`, `write_json_str`, `mp_append_utf8_bstr` | Not worked on this round: their keys did not change, and the search took their outcomes from the cache | As in "Status after the appends round" |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms), by `#print
axioms` at the end of the two new proof modules (`propext`,
`Classical.choice`, `Quot.sound`), by `lake build` of every module of
both selections, one at a time, `Equiv.SlotView` and `Equiv.NullView`
among them, by searches of `mp_get_ext` and `bstr_getline` alone, and
of `mp_strip_ext` alone with the step still offered (the try the
watchdog stopped), by unit tests of the generator
(`src/equiv/blocks.rs`: where views lie, the step at NULL only where
every call passes NULL, no step where a call passes a local of the
caller, and which scripts import the modules; `src/equiv/carry.rs`: the
bound carried only where the parameter is passed unchanged to a
bounded argument; `src/equiv/sides/linked.rs`: the proof of the theorem
stated again, `misc/`'s script after the rewrite to its copy), by the
pilot tests, which write every statement again from the committed
caches and compare it with the committed outputs, and by the gates. In
the run that wrote the outputs, the `misc/` search tried the three
theorems whose keys changed and took the 81 others from the cache. The
`stream/` search took 68 from the cache and tried four: `bstr_getline`;
`bstr_eatstart0`, proved again by transport (103 heartbeats, 3 s),
whose module now also imports `misc/`'s proofs of `bstr0` and
`bstr_eatstart`; and the two tries that pass 3 GB, as on main: the
watchdog stopped `ring_copy` after 134 s, and `stream_concat.c`'s
`fill_buffer` after 308 s, at 1,880,736 heartbeats. The other proof
modules of both selections did not change; each selection has one new
one.

## Status after the results that are NULL or related round: 69 of 84 proved

This round, results that are NULL or related, adds a relation for a C
result that is NULL, or a value related to the port's, against the
port's `Option` (`equiv/Equiv/OrNull.lean`). It adds a template for a
lookup in a tagged tree's keyed list, a result kind for a `struct bstr`
against an `Option` of a vector, and a check in the linker. `misc/` is
at 69 of 84 (67 of 81 after the splits round and after the read and
seek round): `node_map_bget` and `node_map_get` are proved at the loop
tier, and `bstr_sanitize_utf8_latin1` now has a statement, which stays
open. `stream/` is at 38 of 72 (38 of 75 before): three open theorems
are no longer generated, as their C side would take `misc/`'s
`mp_split_proto`, which reads misc's static objects (below). The port
is unchanged, and no contract is added.

**The relation.** `Equiv.OrNull onNone onSome r y` is `onNone r` where
the port's `y` is `none`, and `onSome r v` where it is `some v`. With it
come `Equiv.IsNull p` (`p` is NULL), `Equiv.IsNullBstr v` (`v` is a
`struct bstr` of NULL and 0) and `Equiv.MovedBy p r k` (`r` is `p` moved
`k` bytes in its block, for `match_proto`; no statement uses it yet).

**The lookups** (`src/equiv/tree_get.rs`, `src/equiv/sides/trees.rs`).
The theorem of `node_map_bget`:

```lean
theorem node_map_bget [Achates.Adjacency] (m : Achates.Mem)
    (P : rmpv_misc.node.MpvNode → Prop) (src : Achates.Ptr) (v_src : rmpv_misc.node.MpvNode)
    (h_src : Equiv.Tree.Holds (Equiv.Gen.Rel_mpv_node P) m src v_src)
    (key : Achates.Agg) (s_key : Aeneas.Std.Slice Aeneas.Std.U8) (h_key : Equiv.IsBstr m key s_key) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧
        Equiv.OrNull Equiv.IsNull (Equiv.Tree.Holds (Equiv.Gen.Rel_mpv_node P) m') r y)
      (fun fuel => Misc.Misc.Node_c.node_map_bget fuel src key) m
      (rmpv_misc.node.node_map_bget v_src s_key)
```

In words: the tree at `src` is related to `v_src` to some depth, and
every node has a property `P`; `key` is a view of `s_key`. Then the C
side changes no byte that the memory had. It returns NULL where the
port returns `none`. Where the port returns a node, the C side returns
a pointer to a node related to it, with the same property. The theorem
of `node_map_get` is the same, with a C string for the key.

The template takes a pair by its shape. The port's function takes a
tree and a slice and returns an `Option` of the tree. One arm of its
`match` starts the loop `<name>_loop` from 0 on a list constructor with
keys, and every other arm returns `none`. The C side calls one function,
whose theorem compares a `struct bstr` with a C string
(`bstr_equals0`). One lemma (`<theorem>.lookup`) proves the lookup at
every fuel from `2 ^ 32` on: the loop runs at most `2 ^ 31` times, as
the count is an `int`. The lemma takes the theorem of the comparison as
a hypothesis, so a script can give it the callee's theorem whatever the
order of that theorem's binders. The steps:

* The C side copies the key into a stack slot. The lemma works in the
  memory with that block, and the tree relation holds there:
  `Rel_mpv_node.kept`, now generated into `equiv/Equiv/Trees.lean` for
  each tree, says that the relation holds in a memory that keeps every
  block of the old one. Its lemmas (`kept_fieldIs`, `kept_cStrField`,
  `kept_bstrField`, `kept_arrayAt` and others) are in
  `equiv/Equiv/Tree.lean`.
* The loop goes by `forIn_agree`. The invariant: the memory is
  `Unchanged` from the one with the slot, there is no result yet, the C
  index is the port's, and the index is at most the count. The measure
  is the count plus one, less the index.
* Each pass loads the key from its slot and the key pointer from the
  keys' array, and calls `bstr_equals0` by its theorem. On a match, the
  result is the pointer to `values[i]`, and `ArrayAt` relates that
  element to the port's. Otherwise the next index: C's `i + 1` does not
  overflow, as the index is below the count.
* After the loop, `popFrame` kills the slot (`unchanged_pop1`), and the
  node found is related in the final memory by `kept`.
* The lookup by a C string calls `bstr0` by its theorem, and then the
  same lemma in the memory that `bstr0` leaves.

`bstr_equals0` takes the layout's answers (`[Achates.Adjacency]`). A
callee like that now gives its theorem as a step where the caller takes
them too (`Sides::summary`, `src/equiv/sides.rs`).

**Costs.** Alone (`--only`, `--jobs 1`), `node_map_bget` took
1,182,398 of its 3M heartbeats, in 93 s, and `node_map_get` 1,189,335,
in 93 s. In the run that wrote the outputs: 1,182,399 in 87 s, and
1,189,338 in 90 s. A theorem's count is the sum over its file: the
lookup lemma, the theorem, and the theorems of its callees, which the
file proves again as steps (`bstr_equals0`, and `bstr0` for
`node_map_get`). `bstr_equals0`'s own search took 1,154,721 heartbeats
(tier 2, 63 s), and `bstr0`'s 6,470. `equal_mpv_value` and
`equal_mpv_node` were searched again, as their keys hold
`equiv/Equiv/Trees.lean`, which now has `kept`. They are proved as
before, in 9 s each: `equal_mpv_value` with the same 63,048
heartbeats, and `equal_mpv_node` with 61,677, one more than before,
within what two runs of one try differ by ("The cache").

**A `struct bstr` against an `Option` of a vector**
(`src/equiv/shape.rs`). Where the port returns `None`, the C side
returns a `struct bstr` of NULL and 0 (`IsNullBstr`), or the `struct
bstr` argument it was given, which it stores at most once and returns
unchanged (`returned_argument`). Where the port returns `Some v`, the C
result is a view of `v`'s bytes in the final memory. The statement of
`bstr_sanitize_utf8_latin1` (with `[Achates.Adjacency]`, the static
objects' hypothesis and the contract of `av_log2`):

```lean
theorem bstr_sanitize_utf8_latin1 [Achates.Adjacency] (m : Achates.Mem)
    (h_statics : Equiv.StaticsReady Misc.Statics.init m)
    (talloc_ctx : Achates.Ptr) (h_talloc_ctx : Equiv.TallocParent m talloc_ctx)
    (s : Achates.Agg) (s_s : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_s : Equiv.IsBstr m s s_s)
    (h_s_small : s_s.length < Equiv.allocBound) [Misc.Ext.av_log2]
    (contract_av_log2 : Equiv.Contract.avLog2 Misc.Ext.av_log2.call rmpv_misc.common.mp_log2) :
    Equiv.Equal (fun r m' y => Equiv.Grown m m' talloc_ctx ∧
        Equiv.OrNull (· = s) (fun r v => Equiv.IsBstr m' r v.slice) r y)
      (fun fuel => Misc.Misc.Bstr_c.bstr_sanitize_utf8_latin1 fuel talloc_ctx s) m
      (rmpv_misc.bstr.bstr_sanitize_utf8_latin1 s_s)
```

In words: the memory holds the static objects as `Misc.Statics.init`
leaves them, `talloc_ctx` is NULL or a live talloc allocation, and `s`
is a view of `s_s`, shorter than 1 MiB. Then the C side changes no
block the memory had, and every block it adds is allocated under
`talloc_ctx` (`Grown`). It returns `s` itself where the port returns
`None`, and a view of the port's bytes where it returns `Some`.

**Static objects of another selection** (`src/equiv/links.rs`). Each
selection numbers the blocks of its own static objects. `stream/`'s
`match_proto` took the emitted `mp_is_url` of `misc/`, which reads
misc's `"://"` at block 142. In stream's memory, block 142 holds
`"Icy-MetaInt"`, and stream's own `"://"` is at block 156. So the C side
of that theorem would have searched for the wrong string. The linker
now refuses a definition of another selection when it reads that
selection's static objects, itself or through a function it calls, and
the row names the object. A function that the definition takes as a
binder gets its value, and this check, in turn. The rows that changed:

| Object of `misc/` (block) | Read by | Rows of `stream/` |
| --- | --- | --- |
| `"://"` (142) | `mp_is_url`, `mp_split_proto` | `match_proto`; `normalize_url`, `mp_file_get_path` and `mp_file_url_to_filename`, by `mp_split_proto`; and 8 that reach `mp_is_url`: `stream_create`, `stream_create_instance`, `stream_create_with_args`, `open_output_stream`, `stream_read_file`, `stream_read_file2`, `stream_concat_open`, `stream_memory_open` |
| `"s->len <= size"` (21), an assertion's text | `bstr_xappend`, `bstr_xappend_asprintf` | `load_cookies_from`, `cookies_lavf`, `mp_icy_add_header`, `mp_icy_process` |
| `"\r\n"` (19) | `bstr_strip_linebreaks` | `mp_icy_get_metadata`, `mp_parse_icy_metadata` |
| `utf_bom` (0), a table | `mp_charset_guess` | `header_to_utf8` |
| `"../.mpv/misc/bstr.c:444"` (25), talloc's record of where it allocates | `bstr_decode_hex` | `stream_memory.c`'s `open2` |
| `"../.mpv/misc/thread_pool.c"` (148), an assertion's file | `mp_cancel_new`, through a call by a function pointer | `open_cb` |

Before, three of these rows were open at the allocation tier
(`normalize_url`, `mp_file_get_path`, `mp_file_url_to_filename`), and
three had no template (`match_proto`, `header_to_utf8` and that
`open2`). The 15 others were not generated already, for a callee with
neither a definition nor a contract, or a callee's parameter with no
contract; they now name the object.

No proved theorem linked such a definition: every proved row of both
selections has the same statement as before. The blocks were compared
in `pilot/misc/Misc/Statics.lean` and `pilot/stream/Stream/Statics.lean`:
each of the six holds something else in `stream/`.

**Open, and why.**

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `stream/` `match_proto` | Not generated: `mp_is_url`, as `misc/` emits it, reads misc's `"://"` | `mp_is_url` must read stream's own `"://"`. Either `stream/` emits its own copy of `misc/path_utils.c`'s `mp_is_url` (a change to the selection or to the emitter), or the binder takes a contract: misc's theorem of `mp_is_url` without its `StaticsReady` hypothesis, which needs a checker program under `docs/research/` that catches a planted bug. Then: a result kind for a `char *` into the C string argument, or NULL, against `Option<usize>` (`OrNull IsNull (MovedBy url)`); a step for the model's `strncmp` over `n` bytes, like `Equiv/Tree.lean`'s `strcmp_eq`; and `strncasecmp`'s contract, which exists. And a hypothesis that `url` is shorter than 2^31 bytes: the port adds `l + 3` as an `i32`, which fails where C's `url + l + 3` does not. A match needs `url` at least `l + 3` bytes long, so only a string of 2^31 bytes or more reaches that. This is read from the two sources, and not run as compiled C |
| `stream/` `normalize_url`, `mp_file_get_path`, `mp_file_url_to_filename` | Not generated: `mp_split_proto` reads misc's `"://"` | The same as `match_proto`'s first step. They were open before, at the allocation tier: no loop template of that tier fits |
| `misc/` `bstr_sanitize_utf8_latin1` | Open at the allocation tier. Its one try stops before the loop, at a `Mem.storeBytes` on the C side, one of the stores into its stack slots: no rule applies to it, or its side condition is not shown (110,260 of 4M heartbeats, 11 s). No loop script is tried: the loop templates take no callee given its definition or a contract | First, a step of the allocation tier for that store. Then the loop: it calls `bstr_decode_utf8`, `bstr_xappend` and `mp_append_utf8_bstr` on a `struct bstr` whose talloc buffer grows, and it reads static objects (assertions' texts). No loop template of the allocation tier takes callees like that ("Status after the appends round", `add_indent`), and `mp_append_utf8_bstr` is open itself |
| `stream/` `stream_read_complete` | No statement: the C side allocates under a talloc parent and also uses the outside world, which no frame states with what it allocates (`check_alloc`, `src/equiv/shape.rs`) | A frame for an allocation together with the outside world. The result itself now has a relation: `(bstr){NULL, 0}` against `None` |
| `misc/` `bstr_decode_hex` | No statement: no result kind for a C truth value against `Option<Vec<u8>>` | A result kind: `false` and `*out` as it was against `None`, `true` and `*out` holding the port's bytes against `Some`. Then the frame: the C side allocates under a parent and also writes through `out`, which `check_alloc` refuses as for `stream_read_complete` |
| `misc/` `mp_parse_escape`, `mp_append_escaped_string` | No statement: no result kind for a C truth value against `(bool, &[u8])` or `Option<&[u8]>` | A result kind for a truth value and a `struct bstr` moved through a pointer (`code`, `src`). Then the same frame: both grow `dst`, a talloc buffer, and also move the other `struct bstr` through its pointer |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms), by `lake
build` of every module, by the unit tests of the template, the
statements, the linker and the result kind, by the pilot tests, which
write every statement again from the committed caches and compare it
with the committed outputs, and by the gates. The two new theorems'
`#guard_msgs` hold Lean's three axioms only (`propext`,
`Classical.choice`, `Quot.sound`). In the run that wrote the outputs,
the `misc/` search tried the five theorems whose keys changed (the two
lookups, `equal_mpv_value`, `equal_mpv_node` and
`bstr_sanitize_utf8_latin1`) and took the 79 others from the cache. The
`stream/` search took 70 from the cache and ran the two tries that pass
3 GB again, as on main ("Status after the read and seek round"): the
watchdog stopped `ring_copy` after 137 s, and `stream_concat.c`'s
`fill_buffer` after 337 s, at 1,880,736 heartbeats. No proof module of
either selection changed; `misc/` has the two new ones.

## Status after the read and seek round: 67 of 81 proved

This round, the read and seek round, worked on the `stream/` theorems
that reach `stream_resize_buffer`: the three the ring round made true,
and the 11 of the read and seek family that were false as stated. No new
theorem is proved. `misc/` is at 67 of 81 and `stream/` at 38 of 75, as
after the splits round, which this round merged with the appends round
(below). No theorem proved before is lost. The port is unchanged.

The read and seek family was false for four reasons. This round removes
three of them: the cancel handle, the backend's `fill_buffer`, and a
ring longer than 512 MiB. The fourth, undefined bytes, has a design
below and no change. A fifth reason is new: the port takes the ring out
of the stream while the backend fills it. `stream_seek_unbuffered` was
false for the cancel handle alone, so it is no longer known to be false.

**What changed.**

* **The struct tier keeps `simp`'s cache** (`equiv/Equiv/CachedSimp.lean`,
  used by `equiv/Equiv/Struct.lean`). `simp` with a tactic discharger,
  and the `simp` inside Lean's `split`, drop their cache at each binder
  of the C side. The C side of a struct theorem is one long chain of
  binders, so each step simplified the same terms again.
  `cached_simp` and `cached_split` keep one cache for the whole step.
  `rec_guard` turns a `simp_all` that passes Lean's recursion depth into
  a plain failure, so that the next closer is tried. `split_refute`, the
  closer each split tries on its branches, is now a tactic a module can
  extend. Measured alone, before and after (heartbeats):

  | Theorem | Before | After |
  | --- | ---: | ---: |
  | `stream_tell` | 18,847 | 18,557 |
  | `bs_fill_buffer` | 1,911,052 | 1,701,889 |
  | `stream_file.c`'s `get_size` | 1,564,685 | 1,370,850 |

  Every attempt imports `Struct.lean`, so the search tried all 81
  `misc/` and all 75 `stream/` theorems again. None was lost or
  gained. The 64 `misc/` proofs of the loops round took 25,614,234
  heartbeats in all (25,616,270 before): `eat_c` 15,923 (17,217) and
  `splitmix64` 10,277 (11,074). The 38 `stream/` proofs took 15,095,128
  (17,131,925 before, 12% fewer): `stream_get_size` 3,137,895
  (3,615,485), and the `get_size` of `stream_slice.c` 3,649,209
  (4,279,201) and of `stream_aes_ctr.c` 3,297,672 (3,777,314). At
  `--jobs 1`, with other rounds' Lean processes on the machine, the
  searches took 3,605 s and 11,340 s. Most of the second went to the 15
  open theorems below, which now run to their budget or near it, where
  before most stopped early.

  Two open tries now pass 3 GB, and the watchdog stops them: `ring_copy`
  after 143 s, and `stream_concat.c`'s `fill_buffer` after 299 s (1.88M
  heartbeats). Before, `ring_copy` ended with goals left at 3.95M
  heartbeats, and that `fill_buffer` at `simp`'s step cap (208,968
  heartbeats, 33 s). Both are open before and after; the second is false
  as stated. Lean exits with status 137 and gives no report. Such a try
  says nothing about the theorem, and the search left no cache entry for
  it. But the pilot tests write the outputs again from the committed
  cache and need an entry for each theorem, so they failed. Now the
  entry is kept, and the search never takes it as the outcome: each
  search still runs both again (`src/equiv/cache.rs`, `Entry::stopped`
  and `Entry::holds_for`; two unit tests, each of which fails on a
  planted bug: an entry taken whatever its last try, and a stopped try
  recorded under another word). The cache `cached_simp` keeps has no
  bound on its size; a bound is the next step there.
* **The cancel handle** (`src/equiv/handles.rs`,
  `src/equiv/sides/handles.rs`). A statement takes a new hypothesis for
  each stream argument `s` where its C side, or a callee it unfolds in
  the same file, calls `mp_cancel_test`, `mp_cancel_get_fd` or
  `mp_cancel_wait`: `h_s_cancel : Handle_stream_cancel names m s v_s`.
  In plain words: the pointer at byte 168 of the stream (its member
  `cancel`) and the port's handle `v_s.cancel.ptr` name the same object
  of the world (`Named names`): both are NULL, or `names` relates them.
  `Rel_stream` still leaves `cancel` out, because no other theorem needs
  it. `docs/research/struct-check/cancel_check.c` runs mpv's
  `stream_create_instance` with mpv's talloc and checks three claims:
  `cancel` is at byte 168; the stream keeps the `cancel` its arguments
  give (the port's `instance_new` keeps `args.cancel` the same way); and
  reading and seeking hand that member to `mp_cancel_test`. Each of two
  planted bugs makes it fail: a stream that drops its arguments'
  `cancel`, and a call that passes NULL.
* **The backends of a callee** (`src/equiv/sides/pointers.rs`). A
  statement takes `Backends_<record>_<member>` where its own body, or a
  callee it unfolds in the same file, calls through the member. Before,
  only its own body counted. So the 10 theorems that reach
  `stream_read_unbuffered` through `stream_read_more` now take
  `h_s_backends_fill_buffer`. It rules out `stream_cb.c`'s
  `fill_buffer`, which the C model cannot run, and gives the contracts
  of the wrapping backends' `fill_buffer` the predicates they need.
* **A ring is at most 512 MiB** (`equiv/Equiv/Ring.lean`). `RingAt`
  now says that the ring's length is at most `ringMax`: 2^29 bytes,
  mpv's `STREAM_MAX_BUFFER_SIZE`. `stream_resize_buffer` caps every
  length at 512 MiB before it rounds it up to a power of 2, and 512 MiB
  is a power of 2. `ring_frame_check.c` now checks the bound after
  every call, and asks `stream_resize_buffer` for 600 MiB: it makes a
  ring of 536,870,912 bytes. A fifth planted bug, a resize that does not
  cap the length, makes it fail. With the bound, `stream_read_more`
  never replaces a ring longer than 512 MiB with one the C model
  refuses.
* **Steps for the talloc calls of a path that replaces a ring**
  (`equiv/Equiv/RingSteps.lean`, new). The theorems stated with
  `Rebuffered` import it (through `Equiv.Rebuffer`), and no other does.
  * `ta_alloc_step`: `ta_alloc_size` under a parent that talloc accepts
    pushes a block (`run_ta_alloc_size`). Under any other parent it is
    undefined, which agrees with anything. An ask of 64 MiB or more,
    which the C model refuses, is left as a goal for the arithmetic to
    refute.
  * `ta_dbg_step`: `ta_dbg_set_loc` of the block just pushed returns it.
  * `ta_free_step`: `ta_free` of a ring frees that block alone
    (`run_ta_free_ring`): `RingAt` says it has no destructor and no
    talloc block under it (`TaLeaf`). `ring_frame` carries `RingAt` to
    the memory of the call.
  * `split_refute`, the closer each split tries on its new branches,
    tries `simp_all`, then `bv_close`, each on only the facts that share
    a value with the split's condition, or with a fact that does
    (`clear_far`). Where both fail it leaves the branch to the closers
    at its end. The struct tier's own closer, `bv_close` on every fact,
    is not tried there: on `stream_drop_buffers`, a split with it cost
    up to 1.6M heartbeats.

  The module, with its examples, builds in about 6 s (191 MB). Its
  lemmas use only Lean's three axioms. The examples at its end run each
  step on a small goal, so the build fails where one does not hold: `ta_alloc_step` under a
  parent (where a bound on the size refutes the case of 64 MiB or more)
  and under any other, also inside `first`; `ta_dbg_step`;
  `ta_free_step`; `clear_far`. A first version of `ta_alloc_step` split
  its cases with bullets, and a bullet that leaves its goal open fails
  inside `first`, so in the struct tier's loop the step never applied;
  these examples found it.
* **A literal's bytes at a call of the world** (`equiv/Equiv/Host.lean`).
  A contract's premise that no hypothesis gives is now proved at the
  call, where it is a string literal's bytes (`IsCStr` of a static
  object, as for the format `mp_msg` takes, through the writes since,
  `static_close`) or the variadic arguments (`ArgsAre`, `args_are`).
  Before, `host_call` took premises from hypotheses only, so the struct tier
  stopped at every call of `mp_msg`. `stream_resize_buffer` logs with
  `MP_DBG`.

**Open, and why.** The three the ring round made true:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `stream_drop_buffers` | Out of heartbeats at the struct tier's 4M, in 348 s. Before this round: one goal left at 876,453 heartbeats, at the first C step, `stream_tell`'s check. Alone with 8M (659 s, 2.67 GB), it gets past that check, splits 41 times, and 3 paths that keep the ring reach the end of both sides. No path reaches `ta_alloc_size` before the 8M run out | The closer at each split. On 49 of the 82 branches it tried, `split_refute` refuted nothing, and its `bv_close` on the near facts spent up to 550,000 heartbeats there (1.17M on a branch it did refute; `simp_all` on the same facts costs at most about 7,400). Then the four steps below |
| `stream_rebase_position` | Out of heartbeats at 4M, in 319 s. Before this round: one goal left at 877,674 heartbeats, at `stream_tell`'s check | The same: it calls `stream_drop_buffers` first |
| `stream_resize_buffer` | Out of heartbeats at 4M, in 307 s (also out of heartbeats before this round, in 248 s). Alone with 12M (1,023 s, 2.81 GB), it splits 53 times on the checks of both sides, and no step of a talloc call and no call of the world applies before the 12M run out | The same closer. `split_refute` took 10.75M of the 12M: on 75 of the 104 branches it tried it refuted nothing, and its `bv_close` on the near facts spent up to 911,155 heartbeats there (994,122 on a branch it did refute; `simp_all` at most 10,561). Then the four steps below; its `mp_assert`s need the step for `__assert_fail` |

To close them, the closer at each split must first cost less where it
refutes nothing: a refutation with a heartbeat budget of its own. Then
the struct tier still needs, in order:

* **The bound on the rounded size.** `ta_alloc_step` leaves the case
  where `ta_alloc_size` is asked for 64 MiB or more as a goal. There the
  size is `mp_round_next_power_of_2` of a length of at most 16 MiB
  (`h_s_ask`, `h_<n>_ask`). The C model computes it as `1 << l` with
  `l = (31 - (31 - Nat.log2 v)) + 1` in 32-bit arithmetic, and
  `bv_close` cannot bound a shift by an amount it does not know. The
  design: a lemma of `mp_round_next_power_of_2`'s C model, that for `1 ≤
  v ≤ 2^30` its result is at most `2v` (from `Nat.log2_self_le`: `2 ^
  Nat.log2 v ≤ v`), used as the step of that call where it comes before
  `ta_alloc_size`, in place of its body. Then `omega` bounds the size by
  32 MiB, below the model's limit. No new hypothesis.
* **A step for `__assert_fail`.** The model's `__assert_fail` reads its
  three static strings (the expression, the file, the function) before
  it stops, so `Agree` cannot be shown without their bytes. The design:
  a lemma `run_assert_fail`, from `Region m p (s ++ [0])` for the three
  pointers (`Equiv.Loop.run_cstr` reads each), that the call stops with
  `assertFail`, which agrees with a Rust `fail`. Each region comes from
  the static block's bytes (`Region.of_block` and a `decide` on the
  block's data, as `static_region` does), carried through the writes
  since (`static_close`).
* **`RingAt` of the new ring after `ring_copy`.** `ring_copy` is itself
  open (its first `simp` passes the cap of 100,000 steps, and its try
  now passes 3 GB, above; "Why each open theorem is open"). The step needs `ring_copy`'s own theorem,
  stated with what it writes (the `len` bytes at the new ring, the
  ring's bytes from `buf_start + skip` in order), and the new ring's
  `RingAt` from that and the old ring's.
* **A closer of `Rebuffered` for a path that replaced the ring.**
  `rebuffered_frame` closes only a path that kept the ring. On the
  other path the closer must show that the blocks before the call are
  live as before but the old ring, now dead, and that the one block
  after them is a talloc allocation with no destructor
  (`run_ta_alloc_size` pushes it, `run_ta_free_ring` kills the old one).

**The read and seek family.** Each of these 10 reaches
`stream_read_more`, so each is false for reasons 3 and 8 below. Where
each try ends now (a 4M budget; the search's counts, which can pass
it, as `stream_read_unbuffered`'s 6,007,457 did before this round):

| Theorem | Now | Before this round |
| --- | --- | --- |
| `stream_read_more` | goals left, 6,400,232 heartbeats, 485 s | goals left, 1,926,379, 167 s |
| `stream_peek` | goals left, 5,118,343, 411 s | goals left, 1,111,764, 93 s |
| `stream_read_peek` | goals left, 4,684,630, 383 s | goals left, 1,201,864, 100 s |
| `stream_skip_read` | out of heartbeats, 7,559,607, 549 s | goals left, 1,120,384, 92 s |
| `stream_read_partial` | out of heartbeats, 7,560,625, 529 s | goals left, 2,587,178, 233 s |
| `stream_read` | goals left, 4,893,370, 385 s | goals left, 1,306,803, 111 s |
| `stream_read_char_fallback` | goals left, 6,743,977, 533 s | goals left, 1,163,946, 116 s |
| `stream_skip_bom` | `simp` passes its step cap, 3,704,285, 304 s | the same, 132,406, 22 s |
| `stream_seek` | out of heartbeats, 7,860,398, 445 s | `simp` passes its step cap, 320,471, 41 s |
| `stream_seek_skip` | `simp` passes its step cap, 3,707,684, 308 s | the same, 135,520, 23 s |

`stream_seek_unbuffered` runs out of heartbeats (7,561,589, 580 s;
goals left at 3,453,486 before). On success it calls
`stream_drop_buffers`, so it waits on that theorem's steps.
`stream_read_unbuffered` runs out of heartbeats as before (7,562,009,
583 s; 6,007,457 and 507 s before).

**Reason 3, undefined bytes: a design, not made.** `stream_read_more` hands the
backend `&s->buffer[pos]` with `read` bytes. In C some of them can be
undefined: a new ring's bytes past `buf_end` are (`RingAt` says nothing
of them). The port's are 0, or old bytes. The contracts of the world's
`read` and `avio_read_partial`, and the theorems of each backend's
`fill_buffer` (`bs_fill_buffer`'s among them, proved), take `Region m
buf s`: the buffer holds the port's bytes. So none applies to this
call, and a world whose `read` writes elsewhere then meets every
contract. The change:

* `Host.read` and `Host.avioReadPartial` take `Writable m buf len 1`
  (the `len` bytes are in a live block the callee may write) in place
  of `Region m buf s`. They still take the port's buffer `s`, with
  `len` at most its length.
* They give, for a result `r`: no byte of the model's memory changed but
  the first `r` bytes at `buf` (none for a negative `r`); there, the
  first `r` bytes of the buffer the world gives back; and that buffer
  past its first `r` bytes is the one it was handed. In plain words:
  the call writes the bytes it says it read, and no other.
* Each backend's `fill_buffer` template takes and gives the same. So
  `bs_fill_buffer`'s statement changes, and its proof must be found
  again.
* `docs/research/contract-check/` gets a program that fills a buffer
  with a mark, runs `read` on a pipe and a file and `avio_read_partial`
  on a memory context, and checks that each byte past the count still
  holds the mark. A planted bug, a call that writes one byte more than
  it reports, must make it fail.

Then `RingAt` holds after the call: the bytes before the old `buf_end`
that the call did not write are unchanged on both sides, and the `r`
new ones are the same on both.

**Reason 8, the taken-out ring (new): a design, not made.** The C side hands the backend `s` and
`&s->buffer[pos]`: during the call, `s->buffer` still points to the
ring, and the buffer is inside it. Rust cannot lend `s` and a slice of
`s.buffer` at once. So the port's `stream_read_more` takes the vector
out (`core::mem::replace(&mut s.buffer, Vec::new())`), hands the
backend a slice of it, and puts it back after. During the call the
port's stream has an empty `buffer`, where `Rel_stream` needs a ring of
`buffer_mask + 1` bytes (`RingAt`). So no `fill_buffer` contract can
apply there: each takes `Rel_stream` of the stream it is handed. For
the three wrapping backends (`stream_slice.c`, `stream_aes_ctr.c`,
`stream_concat.c`) the theorem takes only that contract, so the theorem
is false as stated, as with undefined bytes. For `bs_fill_buffer`,
`stream_file.c` and `stream_lavf.c`, whose C the theorem unfolds, this
reason alone does not make it false, but their own theorems cannot be
used there. The change: state each
backend's `fill_buffer` for a stream without its ring (a relation that
leaves out `buffer` on both sides, with the frame keeping the ring's
bytes outside the buffer), and give the read family the step from
`Rel_stream` to that relation before the call and back after. No
backend reads `s->buffer`, so each backend's theorem holds in that form.
`stream_read_partial`'s direct read into the caller's buffer does not
take the ring out, and there the contracts apply as they are; with the
new form, its step only drops the ring's part of `Rel_stream`.

**The appends and splits rounds, merged.** The appends round's four
theorems of a talloc buffer import `Equiv/TaGrow.lean`, and the splits
round's `split_ext` and `bstr_split_tok` import `Equiv/Measure.lean`, so
their keys changed, and the search tried them again under this round's
`Struct.lean`. The other 75 `misc/` theorems came from the cache, and so
did the 73 `stream/` theorems whose last try ended; the two stopped
tries ran again and passed 3 GB again. `bstr_xappend` is proved at the
allocation tier again, in 1,775,030 heartbeats and 136 s, as in the
appends round. `split_ext` and `bstr_split_tok` are proved at the loop
tier again, in 1,417,493 and 1,326,181 heartbeats (164 s and 124 s;
1,417,488 and 1,326,173 in the splits round). `add_indent`,
`write_json_str` and `mp_append_utf8_bstr` stop where they did (77,
1,536,872 and 85 heartbeats). `Equiv/RingSteps.lean` extends the struct
tier's `struct_case` and `split_refute`, `Equiv/TaGrow.lean` the
allocation tier's `alloc_step` and `alloc_leaf`, and
`Equiv/Measure.lean` steps of the loop tier's run (`sym_step_loop`,
`call_facts`, `joint_split`, `slot_leaf` and others), which neither of
the other two tiers uses. So none changes another's tier, and no theorem
imports two of them. A file that imports `Equiv.Rebuffer` and
`Equiv.TaGrow`, with `bstr_xappend`'s proof and the step examples of
`Equiv/RingSteps.lean`, checks without an error (138 s, 822 MB).

**Checked.** By the searches (`achates equiv --prove`, both selections,
one Lean process, under the 3 GB watchdog), which elaborate each proof
and check its axioms. By `#print axioms` of each new lemma of
`Equiv/RingSteps.lean`: Lean's three axioms only. By the step examples
at that module's end, which its build runs. By the file that imports
`Equiv.Rebuffer` and `Equiv.TaGrow` together (above). By the build of
the root module `Equiv`, one module at a time, which imports every
module of the library, those two among them, and every `misc/` proof, so
`Equiv.Measure` too (the proofs of `bstr_xappend`, `split_ext` and
`bstr_split_tok` in 146 s, 130 s and 66 s). By the two unit tests of a
stopped try's cache entry (above). By `cancel_check.c` and
`ring_frame_check.c`, each of whose planted bugs makes it fail. And by
`./gates code` and `./gates hygiene`.

## Status after the splits round: 67 of 81 proved

This round, the split family, lets the loop tier's run store into
memory a callee left before a callee with a loop fixes the fuel bound,
and adds the steps of two `bstr` functions of `path_utils.c` and
`bstr.c`. `misc/` is at 67 of 81 (65 after the appends round):
`split_ext` and `bstr_split_tok` are proved at the loop tier. `stream/`
is at 38 of 75, as before. The port is unchanged. One hypothesis is
added, in plain words below: `bstr_split_tok`'s string is shorter than
2^31 bytes. No contract is added.

| Theorem | Tier | Heartbeats | Budget | Seconds | Peak |
| --- | --- | ---: | ---: | ---: | ---: |
| `misc/` `split_ext` | loop | 1,417,488 | 3M | 154 | 1.6 GB |
| `misc/` `bstr_split_tok` | loop | 1,326,173 | 3M | 121 | 709 MB |

The heartbeats and seconds are those of the search that wrote the
outputs (`equiv/tiers.json`, `--jobs 1`), for the whole file, the
callees' theorems first. The peak is Lean's anonymous memory
(`RssAnon`) in a search of the theorem alone (`--only`), which the
3 GB watchdog samples each second. The whole `misc/` search took 298
seconds: it searched these two and took the other 79 outcomes from the
cache. The committed outputs come from a second run, which took all 81
from the cache, as `make equiv` does now. The `stream/` search took
all 75 from the cache, and its outputs did not change.

**`split_ext`** (`equiv/Equiv/Measure.lean`). The loops round left it
at the call of `bstrspn`: `call_step` takes no callee with a loop, and
the fuel-bound run `ev_run`, which takes such a call, stopped short of
it at the store into `basename`, in memory `mp_basename_bstr` left.
What is new, in the order the run meets it:

* `ev_run_store`: `ev_run` with that store made under the fuel bound
  (`store_under`), so that the run reaches `bstrspn` and fixes the bound
  there. `ev_run` is a `macro_rules`, so the module extends it, and
  `Equiv/LoopTactic.lean`, which every theorem imports, is unchanged.
  The generator writes it where a function measures a view a callee
  returned (`src/equiv/views.rs`).
* Where the views lie: `tail_open` opens the `TailFrom` of a view a
  callee returned into its start, its offset and its bytes, and
  `rrchr_fact` gives the port's `bstrrchr` result below the length it
  searched (`bstrrchr_lt`). That comes from the port's count-down
  search: `memrchr_loop` finds a position below the count it starts
  from (`memrchr_loop_lt`).
* The tests. C's `dot_pos < 0 || dot_pos == basename.len - 1` and the
  port's `dot_pos < 0 || dot_pos as usize == basename.len().wrapping_sub(1)`
  are written differently, so `joint_split` did not take them as one
  test. `measure_split` rewrites C's form into the port's
  (`c_nonneg_test`, `c_len_sub_one_test`) and splits once. A path on
  which the C side is undefined agrees with any port result
  (`c_ub_leaf`). `ext.start - 1 - path.start` is a pointer subtraction
  inside the region of `path` (`s_sub_in`, `run_diff_in`).
* The leaves (`measure_leaf`): the result is `(bstr){0}` (`nullBstr_mk`)
  or a view through a chain of views back to `path` (`view_isbstr`),
  and `*root` holds the compound literal
  `(bstr){path.start, ext.start - 1 - path.start}` after its store
  (`BstrIn.store_lit`).

**`bstr_split_tok`.** The loops round's run stopped where a `simp` made
no progress. Printed whole, the goal showed where the run stopped. Five
things stopped it, one after the other:

* The theorems of callees, moved out of a script (`hoist`,
  `src/equiv/prove.rs`), were kept once per callee, with the first
  statement met. `bstr_split_tok` needs `bstr_splice` twice: plain,
  under `bstr_find`, and with the block of its result (`SameBlock`),
  for the store into `*out_left`. The plain one was kept, and the store
  had no fact of what it stores. Each statement now gets its own
  theorem, the second named with a prime
  (`bstr_split_tok.callee_bstr_splice'`; `mp_dirname` gets
  `callee_bstr0'` the same way).
* `bstr_split_tok` stores `bstr0(tok)` in a local before it calls
  `bstr_find`, which has a loop. The run stopped at that store, short of
  the call that fixes the fuel bound. The generator now writes
  `ev_run_store` also where a function stores a callee's result and then
  calls a callee with a loop (`stores_before_loop`,
  `src/equiv/views.rs`).
* The port computes `pos + bsep.len` and `(int)str.len` through `usize`
  (`wrapping_add`, `hcast`), where C widens the `int`. Five lemmas
  rewrite the port's form into C's (`hcast_add_len`,
  `hcast_add_len_nonneg`, `bne_nonneg_len`, `hcast_hcast_len`,
  `toU_toS_len`), and `measure_casts` runs them as a step of the run.
  It passes each lemma the hypothesis it needs by name. A `simp` whose
  discharger searched the context (`disch := assumption`) ran for
  minutes on this goal.
* The store into `*out_right` is made in memory where `*out_left` was
  stored, maybe in the same block. `store_under`'s side goal, the
  access, then holds a test of whether the two blocks are the same,
  which `omega` does not split. That `by` block logged its error, closed
  the goal with `sorry` and went on, so the run looked whole and the
  theorem failed only at its end. The module's `store_under` proves the
  access on both sides of the test (`split_ifs`), and fails where it
  cannot.
* The leaf: `BstrIn` of each slot in the memory after both stores.
  `BstrIn.store_first` keeps `*out_left` through the store into
  `*out_right`, 16 bytes apart (`h_out_left_out_right`), and
  `BstrIn.store_second` gives `*out_right`. `slot_bstr`'s
  `BstrIn.store` spent 1.5M heartbeats in `whnf` on that memory, to
  unfold `Array.modify`, before it failed. The new alternatives run
  under `with_reducible` and fail at once where they do not apply.

**The new hypothesis** (`src/equiv/short.rs`). `bstr_split_tok`'s
theorem assumes `s_str is shorter than 2^31 bytes, so that C's int
positions in it are exact` (`h_str_short`), the words the other short
arguments use. Where `bstr_split_tok` finds no token, it keeps
`str.len` in the `int` `pos`, and returns `pos != str.len`, with `pos`
widened back to `size_t`. From 2^31 bytes the `int` wraps (gcc does so;
C leaves the conversion to the implementation), and C's test, with the
model's 64-bit `size_t`, is true. The port's `pos as usize != s.len()`
is true too where `usize` has 64 bits. Where it has 32, the cast back
undoes the wrap and the test is false. The theorems hold for both
widths of `usize`, so without the hypothesis this one is false. A real
Rust slice of bytes cannot have 2^31 bytes where `usize` has 32 bits
(no allocation passes `isize::MAX`), so the hypothesis leaves out only
lengths that Aeneas's model allows and a Rust program cannot make. The
rule adds it where a function keeps a `bstr` argument's length in an
`int` and tests an `int` for equality with that length
(`int_length_compared`).

**The cache.** `SEARCH_VERSION` is unchanged. A theorem imports
`Equiv/Measure.lean` where its script uses `ev_run_store`, or takes as
a step the theorem of a callee whose script does, and the module's text
enters only those theorems' cache keys. Here these are `split_ext` and
`bstr_split_tok`, the two theorems searched. `mp_get_ext`,
`mp_strip_ext` and `mp_split_proto` have no script of steps (below), so
their keys did not change. A callee's theorem kept per statement
changes the file Lean checks, not the key. So `mp_dirname`'s outcome
came from the cache, from a try with one `bstr0` theorem for both uses.
A search of it alone (`--only`) with this round's generator fails at
the same step (738,164 heartbeats, against 731,370 in the cache).

**Open, and why.** The round's other targets:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `mp_get_ext`, `mp_strip_ext` | Tier 2, the only tier tried. `mp_get_ext` stops inside the body of `split_ext`, which tier 2 unfolds, at the C side's call of `memrchr` (564K heartbeats, 38 s). `mp_strip_ext` stops before its call, at `Mem.zero`, which clears the length of its local `root = {0}` on the C side (290K heartbeats, 16 s) | `split_ext` is proved now, but its theorem is not offered as a step. The generator offers a callee's theorem only where it takes no more than its arguments (`summary` in `src/equiv/sides.rs`), and `split_ext` reads a static object: the `"."` it passes `bstrspn` (`h_statics`). So the loop tier is not tried. The statement does not fit the calls either. It takes `*root` as a `bstr` that holds a slice (`BstrIn m root s_root`): where there is no extension, the port returns the `root` it was given, so the 16 bytes must hold that slice before the call. `mp_get_ext` passes NULL. `mp_strip_ext` passes its local `root = {0}`, whose start is NULL, which no `Region` holds. And it assumes the path shorter than 2^31 bytes (`h_path_short`), which the callers' statements do not: the rule (`src/equiv/short.rs`) reads only the function's own code. Missing: steps for callee theorems that read static objects (`StaticsReady` kept through the caller's stores), statements of `split_ext` for a `root` that is NULL and for one that holds `(bstr){0}`, the hypothesis given to a function that passes its argument to such a callee, a call step for a pointer to a local of the caller (as `BstrIn.push` is for `bstr_decode_utf8`), and `mp_strip_ext`'s leaf `root.len ? root : path` against `if root.is_empty() { path } else { root }` |
| `misc/` `mp_dirname` | The loop tier. Its run stops at the first call (`calls_run`): the C side calls `mp_basename(path)` where the port calls `bstr0(path)`, and the next step, `contract_fuel`, fails (738K heartbeats, 73 s) | This round added one fact it lacks: `bstrrchr`'s result is below the length it searched, from the port's count-down `memrchr_loop` (`memrchr_loop_lt`, `bstrrchr_lt`, given as `rrchr_fact` in the files that import `Equiv/Measure.lean`). Still missing, in the order the run meets them ("Status after the C strings round"): a step for the port's `bstr0(path)`, a call that C does not make; `mp_basename`'s theorem on the port's slice of the content; and that `CTail`'s offset `k` is at most the content's length. For that last one, `TailFrom` must say `k <= s.length`: a change to `Equiv/Views.lean`, which every theorem of a view imports |
| `misc/` `bstr_split` | Tier 2, the only tier tried. It stops at the C side's own loop (`forIn`, 183K heartbeats, 13 s) | Its statement has a `bstr` slot (`rest`), and for such a statement the generator tries only callee steps and the slot loop template (`Equiv/SlotLoop.lean`; `script_of` in `src/equiv/sides.rs`). Neither takes a loop of the function's own. The loop is `bstrspn`'s (count while `strchr(sep, ..)` finds the byte), which the general template proves (`loop_rule`), but no template goes on after such a loop with callee steps: `bstr_cut`, `bstrcspn`, `bstr_cut` stored into `*rest`, and `bstr_splice`, steps that `bstr_split_tok` now has. Missing: that template. The statement takes `rest` non-NULL, so C's `if (rest)` is one branch |
| `misc/` `mp_split_proto` | Tier 2, the only tier tried. It stops at an `alloca` of the C side (550K heartbeats, 47 s). The search names the static object it reads as the reason ("memory: static tables against Aeneas constants") | Both callees are proved, but `mp_is_url`'s theorem is not offered as a step: it reads a static object (`"://"`), as `split_ext` does. So there is no script of steps, and tier 2 unfolds both callees and their loops. With that step, the call of `bstr_split_tok` remains. Its theorem assumes its string, here `path`, shorter than 2^31 bytes (`h_str_short`), which `mp_split_proto`'s statement does not. Its `tok` is the static `"://"`, against the port's constant. Its slots are `&r`, a local of the caller, and `out_url` (the statement takes `out_url` non-NULL, so `&(bstr){0}` is not met). No call step takes a callee whose `BstrSlot` arguments point to the caller's frame: it needs `BstrSlot` of a new stack block, `ApartAt` of the two slots, `OtherView` of each against `path`, and `OtherBlock` of each against the static string. Then the leaf: where `path` is not a URL, C's `(bstr){0}` against the port's `&path[..0]` (`IsBstrOrNull`) |
| `stream/` `bstr_getline` | Tier 2, the only tier tried. It stops inside the body of `bstr_splitchar`, which tier 2 unfolds, at the C side's `memchr` (392K heartbeats, 23 s) | It is `bstr_splitchar(str, rest, '\n')`. `misc/` proves `bstr_splitchar` at the loop tier, but `stream/` states no theorem of it (it is defined in `bstr.c`, which only `misc/` selects), so in `stream/` it is a callee given its emitted definition. A step that takes the first selection's theorem would close the call. Two things stand in the way: the generator takes callee theorems only from the statements it writes in the same selection (`summary` in `src/equiv/sides.rs`), and the `stream/` port calls its own copy of the function (`rmpv_stream.rmpv_misc.bstr.bstr_splitchar`, against `misc/`'s `rmpv_misc.bstr.bstr_splitchar`), so the theorem must be stated again over that copy, as the transport tier does for a function both selections state (`transport_script`) |
| `misc/` `bstr_validate_utf8`, `stream/` `mp_url_unescape_inplace`, `mp_url_unescape` and its callers | Not worked on this round. Their cache keys did not change, and the search took their outcomes from the cache | As in "Status after the loops round" |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each new proof module and checks its axioms: Lean's
three only), by `#print axioms` at the end of the two new proof modules
(`propext`, `Classical.choice`, `Quot.sound`), by `lake build` of every
module of both selections, one at a time, `Equiv.Measure` among them,
by a search of `mp_dirname` alone with this round's generator, by unit
tests of the generator (`src/equiv/prove.rs`: a callee with two
statements gets two theorems; `src/equiv/views.rs`: `ev_run_store`
where a callee's result is stored before a callee with a loop, and not
otherwise; `src/equiv/short.rs`: the hypothesis where an `int` copy of
the length is tested for equality, and not where it is compared with
`>`, not tested, or of another `bstr`), by the pilot tests, and by the
gates.

## Status after the appends round: 65 of 81 proved

This round, talloc appends and pointer-or-NULL results, adds the steps
and the leaf of a talloc buffer that grows. `misc/` is at 65 of 81 (64
after the loops round): `bstr_xappend` is proved at the allocation
tier. `stream/` is at 38 of 75, as before. The port is unchanged. One
relation says one thing more (the buffer is writable, below), and no
contract is added. The round's other targets stay open; the table below
says where each stops and why.

**Where `bstr_xappend` stopped.** The allocation tier stopped at the
first load from the `struct bstr` (`Achates.Mem.load`, 75,398
heartbeats, 10 s). No step took `TaBstr` apart into the facts a load
needs: the block, the offset, its alignment and the bytes there.

**The steps** (`equiv/Equiv/TaGrow.lean`, with their lemmas in
`equiv/Equiv/TaBuf.lean`). The theorems of a talloc buffer import the
module (`src/equiv/sides/modules.rs`). There the allocation tier tries
its steps before tier 2's, and its leaf before `Grown`'s (`macro_rules`
of `alloc_step` and `alloc_leaf`). No other theorem imports it, so no
other cached outcome changed.

* The first step, once: each `TaBstr` hypothesis taken apart
  (`TaBstr.elim`) into the struct's block and offset, its two members as
  the bytes they decode from, and its buffer: NULL with no bytes, or a
  live, writable talloc allocation (two cases). Then the facts of each
  region's block, and one name for a block that two hypotheses name.
* Steps for `talloc_get_size`, `talloc_realloc_size` of NULL and of an
  allocation, `ta_dbg_set_loc`, `memmove`, the stores into the struct,
  C's and the port's unsigned division, and the port's `usize`
  addition, `extend_from_slice` and `assert`.
* The leaf: `TaGrown` in one pass over the final memory, one lemma for
  each push, store, move and `kill` (`TaFr`), as `FrA` gives `Grown`.
  Then the struct in the final memory holds the port's vector: the
  `start` the C side stored, the length, and the buffer (`taBstr_ex`,
  `taBuf_block`).

All six paths close: an empty append, a NULL buffer, a buffer with
room, and two growths that move the buffer (the bytes needed below the
old size, and not). The path that fails `resize_append`'s `assert` is
refuted.

**The relation.** `TaBuf` now also says that the allocation is not
read-only. A buffer with room takes the bytes in place, by `memmove`
into the old allocation, and the C model stores only into a writable
block. The model makes only string literals read-only (`allocString`
calls `setReadonly`), so a live talloc allocation is always writable.
The words of the hypothesis say so (`src/equiv/tabuf.rs`).

**Costs.** Alone (`--only`, `--jobs 1`), `bstr_xappend` took 1,775,029
of its 4M heartbeats, in 140 s. In the run that wrote the outputs: 1,775,030 heartbeats, in 149 s, under the 3 GB watchdog. That run searched the four theorems of a talloc buffer again, as their keys now hold the new module, and took the other 77 of `misc/` from the cache. `Equiv/TaBuf.lean` builds in
6 s and `Equiv/TaGrow.lean` in 8 s.

**Two traps** (also in `docs/equiv-handoff.md`). Every attempt imports
both `sym_step_mem` macros, and there the name runs `LoopTactic`'s,
which does not split; a script names `alloc_step`. And a simplifier's
discharger runs with error recovery on: there `all_goals omega` logs
omega's failure, closes the goal with `sorry` and reports success, so
a rewrite goes ahead on a false condition. The module's dischargers end
in `first | done | omega`.

**Open, and why.**

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `add_indent` | No loop template of the allocation tier fits, so no loop script is tried: the C side reads static objects (the literals), a scan below a search's result takes one `bstr`, and a loop over static tables takes only `bstr` arguments. Its one try, the tier's straight script, stops at once ("`simp` made no progress", 77 heartbeats) | Two things. A loop template of the allocation tier whose pass is `bstr_xappend`'s theorem: the invariant says that the struct holds the port's vector so far, and `TaGrown` from the caller's memory (which needs a lemma that chains two `TaGrown`). And that theorem must chain: it assumes `TaSmall`, an allocation under 2^20 bytes, and its result says nothing of the new allocation's size, so the next call has no `TaSmall`. A bound to use instead, in the hypothesis and in the result: the allocation holds at most `max(2^20, 2 * len)` bytes. `resize_append` keeps it: it grows only when the bytes do not fit, to `size + max(append_min, size)`, which is at most twice the new length. With `TaRoom`, every size then stays below 2^22 bytes, under the model's limit of 2^26 |
| `misc/` `write_json_str` | No loop template fits: the templates take no callee given its emitted definition or by a contract (`vsnprintf`). Its one try, the allocation tier with this round's steps, runs 1,536,872 heartbeats (109 s) and stops where a `simp` makes no progress | The same, over two loops (a scan for the next byte to escape inside a loop over the string), each pass appending a view into the C string argument or a literal. And it calls `bstr_xappend_asprintf` for `"\\%c"` and `"\\u%04x"`, which has no theorem: the C function is variadic, and the port takes the arguments as a slice ("Allocation and growth") |
| `misc/` `mp_append_utf8_bstr` | No loop template fits: the templates take no callee given by a contract (`av_log2`). Its one try stops at once ("`simp` made no progress", 85 heartbeats) | Its loop is `PUT_UTF8`, which writes the UTF-8 bytes into a local `char data[8]` and calls `av_log2`, a contract; the loop templates take no callee given by a contract. After the loop it calls `bstr_xappend` once, on a `bstr` over that local: that needs a step that takes a callee's theorem whose argument points into the caller's frame, as `mp_split_proto` does, and `TaApart` for the frame's block |
| `stream/` `match_proto` | No statement: no template for the result `const char *` against `Option<usize>` | Three things. A result relation for a pointer or NULL against an `Option`: NULL against `None`, and a pointer `k` bytes into `url` against `Some k`. The same relation, with a tree in place of the offset, serves `node_map_get`, and with a `bstr` of NULL and 0 in place of NULL, `stream_read_complete` and `bstr_sanitize_utf8_latin1`. Steps for the model's `strncmp` over `n` bytes (a lemma like `Equiv/Tree.lean`'s `strcmp_eq`) and for `strncasecmp` (its contract exists). And its `else` branch calls `mp_is_url`, a `misc/` function with a loop. In `stream/` it is a callee given its emitted definition, which tier 2 unfolds and cannot step through; `misc/` proves it at the loop tier, and no step takes the first selection's theorem for such a callee (as for `bstr_getline`, "Status after the loops round") |
| `misc/` `node_map_get`, `node_map_bget` | No statement: a tagged tree argument (`Rel_mpv_node`), which only the comparison template takes | The same result relation, with a pointer to `values[i]` against `Some` of the i-th value (`Rel_mpv_node` in the memory after the call). A loop template over a map's entries that returns from inside its loop, with `bstr_equals0`'s theorem (tier 2) as the step of each pass. And, as `node_map_bget` makes a stack block, a frame lemma: `Rel_mpv_node` holds in the memory with one more block |
| `stream/` `stream_read_complete`, `misc/` `bstr_sanitize_utf8_latin1` | No statement: no template for the result `struct bstr` against `Option<Vec<u8>>` | Not tried this round. They need the same relation, with `(bstr){NULL, 0}` against `None`; `stream_read_complete` also grows its buffer with `talloc_realloc_size` in a loop around `stream_read` |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms), by
elaborating `equiv/Equiv/Proved/bstr_xappend.lean` again, whose
`#guard_msgs` holds Lean's three axioms only (`propext`,
`Classical.choice`, `Quot.sound`), by `lake build` of every module,
`Equiv.TaBuf` and `Equiv.TaGrow` among them, and by the gates. A
second search of `misc/` took all 81 theorems from the cache, so the
callers' statements are the same with `bstr_xappend` proved, and the
search of `stream/` took all 75 from the cache.

## Status after the loops round: 64 of 81 proved

This round adds a loop template for a `struct bstr` that the C side
moves through a pointer and returns from inside its loop, and a step
for a caller that passes its local copy of a `bstr` to such a function
and copies the copy back. `misc/` is at 64 of 81 (62 after the C
strings round): `bstr_decode_partial_utf8` and `bstr_decode_utf8` are
proved. `stream/` is at 38 of 75, as before. The port is unchanged. No
statement is new, and no hypothesis or contract is added.

**The template** (`src/equiv/sides/slotloop.rs`,
`equiv/Equiv/SlotLoop.lean`). `bstr_decode_partial_utf8(struct bstr *s)`
reads the byte at `s->start` and moves the `bstr` one byte on
(`s->start++; s->len--`) in each pass of its loop. It returns
`BSTR_DECODE_TRUNCATED_SEQUENCE` (-2) from inside the loop where the
sequence ends early: the string ends, or a byte is not a continuation
byte. The port's loop is a recursive function,
`decode_utf8_sequence_loop`, over an offset `pos` into the slice. Where
the sequence ends early, it sets a flag (`truncated`) and returns at
its next call. The template relates the two:

* The C loop's state, as the emitter writes it, is the value to return
  (an `Option`) and the locals the loop sets (`codepoint`, `n`). The
  port's state is the parameters its recursive calls change
  (`codepoint`, `pos`, `n`, `truncated`). The generator matches each C
  local to the port's parameter of the same name, the offset to `pos`,
  and the C side's return to the flag. It refuses the loop when a part
  has no match, when the C loop returns more than one constant, or when
  a local is not a scalar.
* The invariant: the memory is the caller's with the 16 bytes of the
  `bstr` written by the two stores, with the start at `start + pos` and
  the length `len - pos` (`Equiv.setBstr`); the C locals hold the
  port's values; the C side has not returned and the flag is clear.
* Where the port's loop ends: the same, with the C side returned
  exactly where the flag is set.

The leaves then give what the theorem says: the caller's memory changed
in the 16 bytes alone, and they hold the rest of the slice from the
offset.

**The caller.** `bstr_decode_utf8(struct bstr s, struct bstr *out_next)`
calls `bstr_decode_partial_utf8(&s)` on its local copy of `s`. Where the
result is not negative and `out_next` is not NULL (the statement takes
it to point to 16 writable bytes), it copies the copy to `*out_next`.
Its proof takes the callee's theorem as a step. Two things were
missing:

* a step that passes the caller's local copy as the callee's `bstr`
  through a pointer (`BstrIn.push`);
* where the copy's view points after the call. The statement says that
  `out_next` is not in the block that `s` points into
  (`h_out_next_s`). The callee's theorem said only that the copy holds
  a view of the rest of the slice, in some block. In a caller whose
  script takes a theorem of the template, that theorem now also says
  that the view points into the block it pointed into before
  (`Equiv.ViewStays`; `slotloop::restated` adds it to the callee's
  `have`). The template's leaves prove it: each pass stores a start in
  the same block. It is a conclusion that the callee's proof shows, not
  an assumption.

Then `slot_copy_back` runs the rest of the caller: the test of the
result on both sides, the read of the copy, the store through
`out_next`, the end of the copy, and the leaves (`bstrIn_copy_back`,
`unchangedIn_copy_back`, `unchanged_drop_local`). `slot_leaf` tries it
in the files that import the module.

**Costs.** Each search ran alone (`--only`, `--jobs 1`):

| Theorem | Tier | Heartbeats | Budget | Seconds | Peak |
| --- | --- | ---: | ---: | ---: | ---: |
| `bstr_decode_partial_utf8` | loop | 2,122,025 | 3M | 172 | 681 MB |
| `bstr_decode_utf8` | loop | 2,178,372 | 3M | 180 | 697 MB |

In the run that wrote the outputs, the search tried only these two
theorems and took the other 79 of `misc/` and all 75 of `stream/` from
the cache. There the two took 2,122,023 and 2,178,376 heartbeats, in
214 and 224 s, and the whole run's peak was 702 MB.

Of `bstr_decode_utf8`'s heartbeats, 9,198 are its own proof. Most of
the rest is the callee's theorem, proved again in its file with
`ViewStays` (2,088,103 heartbeats, under a budget of its own of 3M), and
`bstr_parse_utf8_code_length`'s (68,034). `Equiv/SlotLoop.lean`
elaborates in 8 s at a peak of 250 MB. Its 38 theorems take 12,301
heartbeats in all, at most 1,845 each, under the default budget of
200,000. Only the theorems of the template and their callers import
it, so no other theorem's cached outcome changed.

**Open, and why.** The other targets of this round:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `bstr_validate_utf8` | Tier 2 stops at `forIn` (12,131 heartbeats, 2.7 s). No loop template fits: the function has two loops, and a template takes one | Its step, `bstr_decode_utf8(s, &s)`, has a theorem now, and the call fits it: the out pointer is the loop's own local `s`, which is not in the block the view points into. What is missing is a template whose state is that local in memory, which the step writes through `&s`, and which runs the second loop (over the bytes after a cut, `for (n = 1; n < bytes; n++)`) on its way out of the first |
| `stream/` `mp_url_unescape_inplace` | Tier 2 stops at `forIn` (4,975 heartbeats, 3.1 s). No loop template fits: the counting scan takes a `bstr`, the walk two C strings, and the search by calls `bstr` arguments | A template for a C string rewritten in place. The C loop reads at `i` and writes at `o`, with `o <= i`, and decodes `%XX` with `hex2dec` (proved, a step). The invariant must say that bytes `0..o` hold the port's output so far, that bytes `i..len` are still the input, and that `i` and `o` are the port's two indices. `Equiv/CStrBack.lean` has the store into the caller's string and the leaves that template would use |
| `stream/` `check_stream_network` | Tier 1 leaves goals (42,394 heartbeats, 6.1 s). No loop template is tried: the templates take no callee given by a contract (`fstatfs`) | A template that takes the contract's step before the loop. Its table is not static: the C side fills a local array of 25 `uint32_t` (`Mem.storeList`) on each call, and `IsTable` holds for static objects only, so the loop needs the same fact for a table in a local. And the C side's `return true` from inside the loop against the port's `found` flag, which this round's template has for a `bstr` loop |
| `stream/` `mp_url_unescape`, `mp_file_url_to_filename`, `mp_file_get_path`, `normalize_url` | The allocation tier stops at `ta_xstrdup` (`mp_url_unescape`, 5,660 heartbeats, 2.6 s); for the other three a `simp` passes its cap of steps (about 52,500 heartbeats, 7.5 s each). No loop template of that tier fits: the loops are in their callees, which have no theorem | They call `mp_url_unescape_inplace` (above), or `mp_split_proto` (below), or both, and unfold them. `mp_url_unescape` also needs a step for `ta_xstrdup`, and `normalize_url` calls `mp_url_escape`, which has no statement (a `const char *` against an `Option`) |
| `misc/` `bstr_split` | Tier 2 stops at `forIn` (183,234 heartbeats, 13 s): its own loop, which skips the bytes of `sep` with `strchr`. No loop template is tried | A `bstr` through a pointer has two scripts. The callee steps refuse a function with a loop of its own. This round's template takes a `bstr` that the function reads and moves through the pointer, and `bstr_split` only writes `*rest`, after its loop, which moves a local index over its argument. It needs a counting scan (as `bstrspn` is proved) followed by the steps of its callees (`bstr_cut`, `bstrcspn`, `bstr_splice`) and the store through `rest` where it is not NULL |
| `misc/` `bstr_split_tok` | The loop tier's callee steps leave a goal where a `simp` makes no progress (2,333,137 of 3M heartbeats, 225 s). `equiv/open/Open.lean` keeps only the start of that goal | It has no loop of its own. Its callee `bstr_find` loops, and `ev_run` takes that call. After it, the C side stores through both out pointers, each into the memory a callee left (`bstr_splice`, then `bstr_cut`), and computes `pos + bsep.len` and `(int)str.len` where the port uses `wrapping_add` and `hcast`. Which of these the `simp` stops at needs a run that prints the whole goal; this round made none |
| `stream/` `bstr_getline` | Tier 2 stops at the C side's `memchr` (391,643 heartbeats, 22.5 s) | It is `bstr_splitchar(str, rest, '\n')`. `bstr_splitchar` is a `misc/` function, so in `stream/` it is a callee given its emitted definition, and tier 2 unfolds it down to `bstrchr`'s `memchr`. `misc/` proves `bstr_splitchar` at the loop tier. A step that takes the first selection's theorem for such a callee would close the call; there is none: a callee given its definition is unfolded |
| `misc/` `mp_split_proto` | Tier 2 stops at `Mem.alloca` (549,774 heartbeats, 47 s) | It passes pointers to two locals (`bstr r` and the compound literal `(bstr){0}`) to `bstr_split_tok`, which is open (above). It needs that theorem, and a step that takes a callee's theorem whose arguments point to the caller's locals |
| `misc/` `split_ext` | The loop tier runs out of heartbeats at the call of `bstrspn` (3,809,433 of 3M, 317 s), as after the views round | `call_step` takes no callee with a loop: `equal_any_fuel`'s `rfl` unfolds `bstrspn`'s loop until the budget runs out. The fuel-bound run (`ev_run`), which takes such a call, cannot reach it: `split_ext` stores into `basename` in the memory `mp_basename_bstr` left, and `ev_steps` makes no store there (`store_under` makes a new memory inside the step's subproof). Both are in `Equiv/LoopTactic.lean` and `Equiv/OffsetsCalls.lean`, which every theorem imports, so a change makes the search try every theorem of both selections again; and `call_step` is an `elab`, which a module that only some theorems import cannot change. `ev_run` is a `macro_rules`, so such a module can extend it with a store step of its own. Past the call, three more steps are needed ("Status after the views round") |
| `misc/` `mp_get_ext`, `mp_strip_ext` | Tier 2 stops at the call of `memrchr` (`mp_get_ext`, 564,054 heartbeats, 38 s) and at `Mem.zero` (`mp_strip_ext`, 289,832 heartbeats, 16 s) | They need `split_ext`'s theorem as a step |

**Checked** by the search (`achates equiv --prove`, both selections,
which elaborates each proof module and checks its axioms: Lean's three
only), by `#print axioms` of the two theorems and of the restated
callee (`propext`, `Classical.choice`, `Quot.sound`), by `lake build`
of every module, `Equiv.SlotLoop` among them, by unit tests of the
generator (`src/equiv/sides/slotloop.rs`: the script of the template
against a copy of the two sides, each refusal, and the restated
callee), and by the gates.

## Status after the C strings round: 62 of 81 proved

This round gave the loop tier a template for a loop that moves a cursor
forward, and stated a `char *` result that points into the one C string
argument. `json.c`'s `eat_ws` and `json_skip_whitespace` and
`path_utils.c`'s `mp_basename` are proved, at the loop tier. `misc/` is
at 62 of 81 (59 of 80 after the ring round; `mp_basename` was not
generated before). `stream/` is unchanged (38 of 75). No theorem proved
before is lost. The new proofs have Lean's three axioms only:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `misc/` `eat_ws` | loop | 178,267 of 3M | 17 | 235 MB |
| `misc/` `json_skip_whitespace` | loop | 178,267 of 3M | 17 | 235 MB |
| `misc/` `mp_basename` | loop | 685,896 of 3M | 58 | 740 MB |

The heartbeats and seconds are the search's, for the whole file: for
`mp_basename` its four callees' theorems come first. The peak memory is
Lean's anonymous memory (`RssAnon`, what the 3 GB limit watches),
sampled each second while the proof module is built alone (19, 19 and
45 s).

* **A loop that moves a cursor** (`Equiv/CursorLoop.lean`,
  `src/equiv/sides/cursor_loop.rs`). `eat_ws` takes a `char **` and
  moves it past spaces, tabs and line ends. The port takes the string
  and a position, and returns the new position from a loop of its own
  (`eat_ws_loop`). The struct tier read the cursor's members and stopped
  there. The template's invariant, `Cursor.At m m' src b o s pos`, says
  four things. Only the cursor's 8 bytes changed since the loop began.
  They hold the pointer `pos` bytes into the string. The string is still
  there. `pos` is at most its length. Each pass reads the byte at the
  cursor on both sides. Where the loop goes on, the C side stores the
  cursor one byte on and the port adds one (`At.next`). The measure is
  the bytes left after `pos`. At the exit, the C cursor points `pos`
  bytes into the string, which is what the theorem says. The generator
  takes the template where the statement has one cursor, the C code it
  reaches has one loop and no recursion, the port returns a `usize`, and
  the port's code has one recursive function of a slice and a position.
  `json_skip_whitespace` only calls `eat_ws`, and proves with both C
  functions unfolded. `predict` starts such a theorem at the loop tier,
  not the struct tier.
* **A `char *` into the C string argument** (`Equiv/CStrViews.lean`,
  `src/equiv/cstr_views.rs`). `mp_basename` returns
  `mp_basename_bstr(bstr0(path)).start`, and the port returns a slice.
  The relation is `CTail path s_path r y`. If `s_path` is shorter than
  2^31 bytes, `r` points `k` bytes after `path`, in its block, and `y` is
  the string's content (its bytes before the first NUL) without its
  first `k` bytes. The generator states it for a `char *` result against
  a slice where exactly one argument is a C string. In such a file,
  `bstr0`'s theorem also says that its view starts at the pointer
  (`StartsAt`), and `mp_basename_bstr`'s says where its view lies
  (`Tail`, from the views round). At the leaf, `ctail_of_tail` composes
  the two, with the port's `bstr0` taking the bytes before the first NUL
  (`bstr0_cnt`). `bstr_start` steps the C side's read of the start of a
  `bstr` a callee returned. A caller whose callee's script uses the
  module imports it (`mp_dirname`). The module does not import
  `Equiv/CStrBack.lean`. That module's steps take part in every run of a
  file that imports it, and they break `bstrrchr`'s, so the one lemma
  needed from it is stated again (`strlen_cnt`).
* **For 2^31 bytes or more, `CTail` says nothing.** There C's `int`
  positions wrap. `docs/research/views-check/dirname_big.c` (mpv's
  functions, copied) builds C strings of up to 2^32 bytes from one 1 MiB
  block mapped again and again. For 2^31 + 5 bytes, C's `mp_basename`
  points 2 bytes in, and the string from there has 2147483651 bytes. The
  port's slice has 8. For 100 and for 2^31 - 1 bytes the two agree. For
  2^31 and for 2^32 + 3 they differ.
* **The `short` rule for a C string** (`src/equiv/short.rs`).
  `mp_dirname` returns `{path, mp_basename(path) - path}`. Its theorem
  now assumes that `s_path` is shorter than 2^31 bytes (`h_path_short`),
  in the same words as `split_ext`'s. Without it the theorem is false. For
  2^31 + 5 bytes, C's length is 2 and the port's 2147483645
  (`dirname_big.c`). The rule adds it for a C string argument from which
  a function measures a pointer a callee returned.
* **The port stays as it is.** C measures a view from the start of its
  argument: `split_ext`'s `ext.start - 1 - path.start`, `mp_dirname`'s
  `mp_basename(path) - path`, and `mp_basename`'s pointer itself. The
  port measures from the end: `path.len() - ext.len() - 1`,
  `path.len() - mp_basename(path).len()`, and a slice. The two agree
  where the view is an end of the argument. C's views are ends only
  where C's `int` positions are exact, below 2^31 bytes. Above that, gcc
  wraps `(int)len`, which C leaves to the implementation (it is not
  undefined), and C takes views that are not ends (`split_ext_big.c`,
  `dirname_big.c`). To compute what C computes, the port needs each
  view's position in its argument. A slice does not carry it. Safe Rust
  can get it only from addresses (`as_ptr() as usize`), which Aeneas
  does not translate. So `bstr_splice` and `mp_basename_bstr` would have
  to return their positions too, and every caller would change with
  them. Their theorems, proved now, would change as well, and C has no
  function that the new ones pair with call by call. That cost buys
  agreement on strings of 2 GiB or more. The port keeps the difference,
  the theorems keep `h_path_short` in plain words, and the difference is
  recorded here as a real one between mpv and the port.
* **`strncmp` needs no contract.** `match_proto` calls `strncmp`, which
  the C model has as part of libc (`lean/Achates/Libc.lean`): the
  emitter writes `Libc.strncmp`, not a call to the outside world. Its
  result, the difference of the first bytes that differ, is the
  emitter's assumption `cmp-byte-difference`, which
  `docs/check-report.md` confirms for glibc. Contracts and their
  checkers are for callees of the outside world (`Ext`), such as
  `strncasecmp`. What `match_proto` needs is a lemma, `Tree.lean`'s
  `strcmp_eq` for `n` bytes: the model's `strncmp` on two C strings
  against the port's `clib::strncmp` on their slices.

**Open, and why.** The targets of this round that are still open:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `mp_dirname` | The loop tier's run stops at its first call (731,370 heartbeats with its callees' theorems, 66 s). The port calls `bstr0(path)` and then `mp_basename` on that slice. C calls `mp_basename(path)` directly | No step takes a call the port makes alone. After it, three facts: `mp_basename`'s theorem on the port's slice (`IsCStr` of the content), the pointer difference from `CTail`, and that `k` is at most the content's length. That last one needs `bstrrchr`'s result below its argument's length, a fact of the port's count-down `memrchr_loop`, which `split_ext`'s root needs too. Then the `bstr` the C side builds in its local `ret`. The `"."` branch has its step (`lit_call_step`, with the fact `h_static_0` of the tables round) |
| `stream/` `match_proto` | Not generated: no template relates a `char *` into the argument, or NULL, to the port's `Option<usize>` | A relation for that result: NULL against `None`, and `url + k`, in `url`'s block, against `Some(k)`. A leaf that builds `url + l + 3` from the port's `l + 3`. The `strncmp` lemma above. Its callees have what they need: `strncasecmp` has a contract, and `bstr0` and `mp_is_url` have theorems in `misc/` |

* **Checked** by the search (`achates equiv --prove`, both selections),
  by `lake build` of every module, `Equiv.CursorLoop` (3 s, 207 MB)
  and `Equiv.CStrViews` (3 s, 181 MB) among them, and by the check of
  the axioms at the end of each new proof module. In `misc/` the search
  tried only the four theorems above; the other 77 outcomes, and
  all 75 of `stream/`, came from the cache. Unit tests in
  `src/equiv/sides/cursor_loop.rs`, `src/equiv/cstr_views.rs`,
  `src/equiv/short.rs` and `src/equiv/search.rs` check where the
  template, the relation and the hypothesis are added, and where they
  are not.

## Status after the ring round: 59 of 80 proved

This round lets a struct theorem's statement say that the C call
allocates and frees memory. Before it, every struct template claimed
that the call makes and frees no block (`UnchangedIn`), and 22
`stream/` theorems were false as stated: the C call can give the
stream a new buffer and free the old one, or free a stream. The
statements of `stream_resize_buffer`, `stream_drop_buffers` and
`stream_rebase_position` now claim of mpv's C only what it does on
every case the C check below runs. All three are still open (the
second table below). The other 19 are still false as stated, each for
a reason this round does not remove (the last table below). No proof
is lost: `misc/` is at 59 of 80 and `stream/` at 38 of 75, as after
the views round. The port is unchanged.

**What changed in the statements.**

* **The ring** (`src/equiv/ring.rs`, `equiv/Equiv/Ring.lean`).
  `Rel_stream` relates the member `buffer` as a ring
  (`Equiv.RingField`), no longer with `BytesField`. `BytesField` said
  that every byte of the block holds the port's vector. mpv allocates
  a new ring with `ta_alloc_size`, whose bytes are undefined, and
  writes only the bytes it keeps, at the front. The port allocates
  `vec![0; new]`. So after a resize, the C bytes past `buf_end` can be
  undefined where the port's are 0, and `BytesField` was false.
  `RingAt m b s n mask` says this of the block `b` that `buffer`
  points to:
  * its bytes before `buf_end` (`n`) are those of the port's vector
    `s`, or all its bytes are when `buf_end` is past its end;
  * the block is as long as `s`, and that length is `buffer_mask + 1`
    and a power of 2;
  * the block is a talloc allocation with no destructor, and no live
    talloc allocation has it as its parent (`TaLeaf`). So `ta_free`
    of the old ring frees that one block and runs no destructor.

  mpv reads the ring only there: at `i & buffer_mask` for an `i`
  below `buf_end`, and `i & buffer_mask` is at most `i`.
* **The other members** (`Own_stream`). It adds that no string another
  member points to shares a byte with the ring (`RingApart`, for `url`,
  `path`, `effective_url`, `mime_type`, `server_filename`, `demuxer`
  and `lavf_type`). mpv allocates each of them on its own, so freeing
  the old ring ends none of them.
* **The frame** (`src/equiv/rebuffer.rs`; `Rebuffered` is in
  `Equiv/Ring.lean`, its closer in `equiv/Equiv/Rebuffer.lean`). A
  theorem whose C side reaches `stream_resize_buffer`, directly or
  through its callees, states the memory after the call with
  `Equiv.Rebuffered m m' ds rs`, not with `UnchangedIn`. It says that
  every block of the memory before, except the rings that the members
  `ds` point to, is there after the call with the same size, kind,
  liveness, parent and destructor, and the same bytes outside the
  regions `rs`. Every block after them that is live is a talloc
  allocation with no destructor (the new ring). Of the old ring it
  says nothing. The relation after the call follows `buffer` to the
  new ring.
* **The size of a ring.** The C model refuses an allocation of 64 MiB
  or more (`unsupported`, which agrees with no Rust result), and mpv
  asks for up to 512 MiB. So each theorem with the new frame takes two
  new kinds of hypothesis:
  * `h_s_ask`: the stream's `requested_buffer_size` is at least 0 and
    at most 16 MiB (`RingAsk`);
  * `h_<n>_ask`, for each `int` argument `n`: `n` is at most 16 MiB.

  With them, `stream_resize_buffer` makes a ring of at most 16 MiB: it
  takes the larger of the length it is given and
  `requested_buffer_size`, at most 512 MiB, rounded up to a power of 2.
  `stream_read_more` never shrinks the ring: it asks for the larger of
  the ring's length and at most 24 MiB. So it makes a ring of at most
  32 MiB, and keeps a ring of 64 MiB up to 512 MiB. It would replace a
  ring longer than 512 MiB with one of 512 MiB, which the model
  refuses. mpv never makes such a ring, but `RingAt` does not say so.

**Checked against mpv's C.**
`docs/research/struct-check/ring_frame_check.c` runs mpv's
`stream_resize_buffer`, `stream_drop_buffers`, `stream_rebase_position`,
`stream_read_partial`, `stream_read`, `stream_peek`, `stream_seek` and
`stream_read_more`, as `stream.c` has them, with mpv's talloc
(`ta/ta.c`). Every block talloc allocates is filled with 0xA5 first,
and recorded. After each of 20,040 calls, the program checks the claims
above: the ring's length is `buffer_mask + 1` and a power of 2; no byte
of the ring before `buf_end` still holds 0xA5; the ring has no
destructor and no children, and its parent is the stream; every other
block is still live, with the same bytes; every new live block has no
destructor; the strings of `url` and `path` are not in the ring; and
the ring holds the backend's bytes where the stream says. All of them hold.
In 8,972 of the calls, a new ring had bytes past `buf_end` that nothing
wrote: that is why `BytesField` was false. Each of four planted bugs
makes the program fail: a mask one too large, a size not rounded to a
power of 2, a copy one byte short, and a free of another member.

**Proofs kept.** The relations in `StreamEquiv.Structs` changed, so the
search tried again every theorem that imports them: 53 of the 75, the
other 22 from the cache. The 23 of them proved before are proved again,
at the same tier, with these costs (before this round, then now). The
other 30 end as before, with the same result and reason.

| Theorem | Tier | Heartbeats before | Heartbeats now | Budget | Seconds before | Seconds now |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `mp_icy_active` | struct | 5,735 | 5,749 | 4M | 3 | 3 |
| `mp_icy_new` | alloc | 3,465 | 3,465 | 4M | 3 | 3 |
| `mp_icy_reset` | struct | 55,438 | 55,490 | 4M | 6 | 7 |
| `stream_get_size` | chain | 3,635,711 | 3,615,485 | 8M | 300 | 294 |
| `stream_tell` | struct | 18,903 | 18,847 | 4M | 4 | 5 |
| `stream_aes_ctr.c`'s `get_size` | chain | 3,794,289 | 3,777,314 | 8M | 319 | 331 |
| `stream_avdevice.c`'s `open_f` | struct | 251,320 | 249,943 | 4M | 22 | 24 |
| `bs_fill_buffer` | struct | 1,976,237 | 1,911,052 | 4M | 145 | 150 |
| `bs_get_size` | struct | 37,106 | 37,305 | 4M | 6 | 6 |
| `bs_seek` | struct | 30,508 | 30,695 | 4M | 4 | 6 |
| `stream_concat.c`'s `get_size` | struct | 36,626 | 36,842 | 4M | 5 | 6 |
| `s_open` | struct | 251,104 | 249,739 | 4M | 22 | 26 |
| `stream_file.c`'s `get_size` | struct | 1,612,373 | 1,564,685 | 4M | 110 | 116 |
| `stream_file.c`'s `s_close` | struct | 57,451 | 62,066 | 4M | 8 | 9 |
| `stream_file.c`'s `seek` | struct | 58,570 | 60,523 | 4M | 7 | 8 |
| `stream_file.c`'s `write_buffer` | struct | 42,369 | 43,394 | 4M | 6 | 8 |
| `close_f` | struct | 39,927 | 43,838 | 4M | 6 | 8 |
| `stream_lavf.c`'s `get_size` | struct | 40,801 | 41,717 | 4M | 6 | 8 |
| `stream_lavf.c`'s `seek` | struct | 63,293 | 65,086 | 4M | 8 | 9 |
| `mf_stream_open` | struct | 250,747 | 249,376 | 4M | 23 | 25 |
| `open_mpv` | struct | 251,110 | 249,758 | 4M | 22 | 26 |
| `open_s` | struct | 30,480 | 30,670 | 4M | 5 | 6 |
| `stream_slice.c`'s `get_size` | chain | 4,288,367 | 4,279,201 | 8M | 342 | 368 |

The search tried the 53 one at a time in 92 minutes, and its Lean
processes peaked at 2.1 GB. The new modules are cheap.
`Equiv/Ring.lean` elaborates in 5 s at a peak of 179 MB, and its 15
theorems take 3,088 heartbeats in all, at most 909 each, under the
default budget of 200,000. `Equiv/Rebuffer.lean`, a closer with no
theorem, takes 3 s and 137 MB, and `StreamEquiv.Structs` 148 MB.

**Open, and why.** The three this round made true:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `stream_drop_buffers` | The struct tier leaves one goal (876,453 of 4M heartbeats, 73 s), at the first C step: `stream_tell`'s check that `pos + buf_cur - buf_end` does not overflow. There both the tier's main `simp` and `split_c` (Lean's `split`, which simplifies the whole goal) pass `simp`'s cap of 100,000 steps, and no other step applies | The goal is large: the relation after the call, and the C side with `stream_resize_buffer`, `ring_copy` and `mp_round_next_power_of_2` inlined. The main `simp`'s discharger `wr_disch` makes most of its steps: without it the same `simp` ends within 200,000 steps (21 s), and with it the `simp` passes even 3,000,000 (133 s). Past that step, all the steps below |
| `stream_rebase_position` | The same goal at the same step (877,674 heartbeats, 73 s): it calls `stream_drop_buffers` first | The same |
| `stream_resize_buffer` | Out of heartbeats at `whnf` (4,003,514 of 4M, 248 s). Given 12M, the tier ends at 4,572,355 heartbeats (302 s, 367 MB) with six goals left. On the path where the C side's first two `mp_assert`s hold, the C side stays at its read of `requested_buffer_size`. On the five paths where one fails, the C side stops at `__assert_fail`. In four of them the port fails too. In the fifth the port's own first check passed, which contradicts the C side's failed one, and the tier's closers do not refute it | A budget above 4.6M. A step for `__assert_fail`: `Agree` holds where the C side stops at a failed assert and the port fails, but the model's `__assert_fail` first reads three static C strings, and no step takes them. A closer that finds two contrary conditions in this context. Then the main path: its read of `requested_buffer_size`, and all the steps below |

To close them, the struct tier needs, in order:

* a main step and a split that stay under `simp`'s cap on such a goal.
  They are in `equiv/Equiv/Struct.lean`, which every attempt imports, so
  a change to them makes the search try both selections again;
* steps for `ta_alloc_size` and `ta_free` (`equiv/Equiv/Alloc.lean` has
  their lemmas for the allocation tier);
* the bound on the rounded size (`mp_log2`, `Nat.log2`);
* `RingAt` of the new ring after `ring_copy`, which is itself open: the
  tier's first `simp` passes the same cap on its goal ("Why each open
  theorem is open");
* a closer of `Rebuffered` for a path that replaced the ring
  (`rebuffered_frame` closes only a path that did not).

**The 19 still false as stated.** Each has a reason to be false that
this round does not remove. Each reason is enough on its own:

1. **The cancel handle.** `stream_read_unbuffered` calls
   `mp_cancel_test(s->cancel)`. Its contract needs `names` for
   `s->cancel`, and no relation gives it: `Rel_stream` leaves `cancel`
   out.
2. **The backend's `fill_buffer`.** `stream_read_unbuffered` calls
   `s->fill_buffer`. The statement neither rules out `stream_cb.c`'s,
   which the C model cannot run, nor gives the predicates
   (`Backend_<file>`) that the contracts of the wrapping backends'
   `fill_buffer` need. The generator adds `Backends_stream_fill_buffer`
   only where the function's own body calls through the member
   (`require_backends`, `src/equiv/sides/pointers.rs`).
3. **Undefined bytes.** The backend fills the ring at `buf_end`. In C
   those bytes may be undefined (a new ring's are, and `RingAt` says
   nothing of them), where the port's are 0. The world's `read` and
   `avio_read_partial` contracts (`Equiv.Host.read`,
   `Equiv.Host.avioReadPartial`) and the backends' `fill_buffer`
   contracts take `Region m buf s`: the buffer holds the port's bytes.
   No contract applies to a call into undefined bytes, so a world whose
   `read` then writes elsewhere meets every contract. The fix is a
   contract that takes writable bytes (`Writable`) and relates only the
   bytes the call gives back. It changes the template of every
   `fill_buffer`.
4. **A ring longer than 512 MiB** (above). A bound on the ring's length
   in `RingAt` would remove this one.
5. **The inner stream.** Nothing in the statement relates it:
   `Rel_priv_stream_slice` leaves `inner` out, and `stream_aes_ctr.c`'s
   record has no relation. Only the chain relates it, for `get_size`.
   The inner `stream_seek` or `stream_read_partial` reads and writes
   memory the statement says nothing of.
6. **`stream_concat.c`'s streams.** The same, for its `streams` array
   (`struct stream **` against `Vec Stream`), which has no relation.
7. **A freed stream.** `s_close` does not reach `stream_resize_buffer`,
   so it keeps `UnchangedIn`. `free_stream` frees the inner streams and
   every block under them, so the frame must let a stream's block and
   the blocks under it die. For `stream_aes_ctr.c`, the free reaches the
   record's destructor, which the C model does not run (`unsupported`).

Where the search stops on these is not what blocks them: no proof
closes a statement that is false. The first ten reach
`stream_read_more`, and through it `stream_read_unbuffered`.
`stream_seek_unbuffered` reaches `mp_cancel_test` only when the
backend's seek fails.

| Theorem | Where the search stops | False by |
| --- | --- | --- |
| `stream_read_more` | The struct tier leaves goals (1,926,379 of 4M heartbeats, 167 s) | 1, 2, 3, 4 |
| `stream_peek` | The struct tier leaves goals (1,111,764 of 4M heartbeats, 93 s) | 1, 2, 3, 4 |
| `stream_read_peek` | The struct tier leaves goals (1,201,864 of 4M heartbeats, 100 s) | 1, 2, 3, 4 |
| `stream_skip_read` | The struct tier leaves goals (1,120,384 of 4M heartbeats, 92 s) | 1, 2, 3, 4 |
| `stream_read_partial` | The struct tier leaves goals (2,587,178 of 4M heartbeats, 233 s) | 1, 2, 3, 4 |
| `stream_read` | The struct tier leaves goals (1,306,803 of 4M heartbeats, 111 s) | 1, 2, 3, 4 |
| `stream_read_char_fallback` | The struct tier leaves goals (1,163,946 of 4M heartbeats, 116 s) | 1, 2, 3, 4 |
| `stream_skip_bom` | A `simp` of the struct tier passes its cap of 100,000 steps (132,406 of 4M heartbeats, 22 s) | 1, 2, 3, 4 |
| `stream_seek` | A `simp` of the struct tier passes its cap of 100,000 steps (320,471 of 4M heartbeats, 41 s) | 1, 2, 3, 4 |
| `stream_seek_skip` | A `simp` of the struct tier passes its cap of 100,000 steps (135,520 of 4M heartbeats, 23 s) | 1, 2, 3, 4 |
| `stream_seek_unbuffered` | The struct tier leaves goals (3,453,486 of 4M heartbeats, 171 s) | 1 |
| `stream_slice.c`'s `seek` | The struct tier leaves goals (1,720,583 of 4M heartbeats, 151 s) | 5 |
| `stream_aes_ctr.c`'s `seek` | The struct tier leaves goals (1,613,954 of 4M heartbeats, 150 s) | 5 |
| `stream_slice.c`'s `fill_buffer` | The struct tier leaves goals (2,510,542 of 4M heartbeats, 220 s) | 5 |
| `stream_concat.c`'s `fill_buffer` | A `simp` of the struct tier passes its cap of 100,000 steps (208,968 of 4M heartbeats, 33 s) | 6 |
| `stream_concat.c`'s `seek` | The struct tier leaves goals (1,661,994 of 4M heartbeats, 162 s) | 6 |
| `stream_slice.c`'s `s_close` | The struct tier leaves goals (308,190 of 4M heartbeats, 35 s) | 7 |
| `stream_aes_ctr.c`'s `s_close` | The struct tier leaves goals (306,237 of 4M heartbeats, 36 s) | 7 |
| `stream_concat.c`'s `s_close` | The struct tier leaves goals (365,149 of 4M heartbeats, 41 s) | 7 |

`free_stream` still has no template: the port takes an `Option<Stream>`.

**The library and the generator.** `Equiv/Ring.lean` has the
predicates and their frame lemmas (a write, a new block, a freed block,
and the frames the tier keeps), and a closer, `ring_frame`, that the
struct tier tries on a `RingAt` goal. `Equiv/Rebuffer.lean` has the
closer of `Rebuffered`. `Equiv/Chain.lean` carries `RingField` past a
call (`ringField_past`), and `Equiv/Dispatch.lean` opens it. The chain
tier's steps unfold it (`Host.unfold`, `src/equiv/chain.rs`). The
generator writes `RingField` for a member that `ring.rs` names
(`stream.buffer`, with `buf_end`, `buffer_mask` and
`requested_buffer_size`), and the frame and the hypotheses for a theorem
whose C side reaches the ring's replacer. Nothing is written for one
function.

**Checked** by the search (`achates equiv --prove`), by `lake build` of
the proof modules and of `Equiv.Ring` and `Equiv.Rebuffer`, by each
proof's `#print axioms` (Lean's three only), by unit tests
(`src/equiv/ring.rs`, `src/equiv/rebuffer_tests.rs`), and by
`ring_frame_check.c` above.

## Status after the views round: 59 of 80 proved

This round made callee theorems say where a returned view lies, and
gave a step to a `bstr` through a pointer whose `len` member alone is
written. `misc/` is at 59 of 80 (58 of 80 after the tables round), and
`stream/` is unchanged (38 of 75). No theorem proved before is
lost. The new proof has Lean's three axioms only:

| Theorem | Tier | Heartbeats | Seconds | Peak memory |
| --- | --- | ---: | ---: | ---: |
| `misc/` `bstr_eatend` | loop | 169,990 of 3M | 17 | 265 MB |

* **A length stored alone** (`Equiv/Views.lean`, `src/equiv/views.rs`).
  `bstr_eatend` writes `s->len -= prefix.len` and leaves `s->start`.
  `BstrIn.store_len_sub` says that the 16 bytes then hold the first
  `len - k` bytes of the view they held, at the same start. The port
  computes `s.len() - prefix.len()`, which fails when the suffix is the
  longer. The C side only gets there after `bstr_endswith` was true, so
  `rust_guard` takes the test from the port's call. A hypothesis
  `bstr_endswith s p = ok true` unfolds, and the branch whose result
  cannot be `true` closes. That leaves `p.len() <= s.len()`. The
  generator takes this run (`views_slot_run`) where a function stores to
  the `len` member of a `struct bstr` it was given through a pointer.
* **Where a returned view lies** (`TailFrom`, `Tail`, `TailAt`).
  `TailFrom a s r y j` says that the `bstr` value `r` (the port's `y`) is
  the end of the argument `a` (the port's `s`) from byte `k` on. `r`'s
  start is `k` bytes after `a`'s, in `a`'s block, and `y` is `s` without
  its first `k` bytes. Where `j` is a position in `s`, `k` is `j`. All of
  it holds only where `s` is shorter than 2^31 bytes (below). `Tail`
  gives no position. `TailAt .. j e` is `TailFrom .. j` for a call whose
  end argument `e` is the length (`bstr_splice(x, a, x.len)`).
* **Who states it.** The generator adds the relation to a callee's
  theorem as a caller states it, in a caller that measures a callee's
  view from the start of a `bstr` argument (`split_ext`'s
  `ext.start - 1 - path.start`, `views::measures_view`). The relation
  follows the callee's arguments. With no `int` argument it is `Tail`
  (`mp_basename_bstr`). With one it is `TailAt` from that argument to
  the length (`bstr_cut`). With two or more it is `TailAt` from the
  first to the last (`bstr_splice`). Only `split_ext` measures a
  callee's view now. `bstrchr` and `bstrrchr` measure libc's pointer,
  and get nothing. Each callee's own theorem keeps its statement.
  Stating the relation there would make every caller prove it. Not
  every view is an end of its argument (`bstr_strip`'s is not), so a
  measuring caller of such a callee would get a `Tail` that is false.
  None calls one now.
* **Proved for the callees.** In `split_ext`'s file, the two callees
  prove with the relation. `bstr_splice` takes `TailAt` (484,140
  heartbeats, about 316,000 without it), and `mp_basename_bstr` takes
  `Tail` (107,026). A file with both peaked at 581 MB. At a leaf of the callee's own run,
  `tail_close` takes an argument returned as it came (`tailFrom_same`),
  or a `bstr` value the C side built `X` bytes into the argument whose
  port counterpart is the argument from an offset the run's arithmetic
  shows to be `X` (`tailFrom_lit`). At a caller's call, `tail_split`
  takes the relation apart from the rest of the result, and takes
  `TailAt`'s premise where the end passed is the length as written. At
  the caller's leaf, `tail_leaf` takes the argument as it came, a
  callee's relation, or the two composed (`TailFrom.trans`).
* **A new hypothesis** (`src/equiv/short.rs`). For a function that
  measures a callee's view from the start of a `bstr` argument `x`, the
  theorem assumes that `s_x` is shorter than 2^31 bytes, so that C's
  `int` positions in it are exact (`h_x_short`). Only `split_ext` has
  it. Without it the theorem is false. C passes `basename.len` to
  `bstr_splice` as an `int`. For a path of 2^31 + 5 bytes, `x.y` and
  then NUL bytes, that `int` is negative, so `bstr_splice` counts it
  from the end, and `ext` is `y` and the next 7 bytes, not an end of the
  path. C then gives `*root` the length 1 (`ext.start - 1 -
  path.start`). The port's `&path[..path.len() - ext.len() - 1]` gives it
  2147483644. `docs/research/views-check/split_ext_big.c` (mpv's
  functions, copied) prints both and exits 1 when they differ. It does
  for 2^31 + 5 bytes. For 2^31 - 1 bytes and for 100 both give 1. This
  is a real difference between mpv and the port. To agree for every
  length, the port would have to measure from the start, as C does.

**Open, and why.** The targets of this round that are still open:

| Theorem | Where it stops | What blocks it |
| --- | --- | --- |
| `misc/` `split_ext` | The loop tier's run takes the five locals and the call of `mp_basename_bstr`, then runs out of heartbeats at the call of `bstrspn` (3,809,433 of 3M, 317 s, 815 MB). Before this round it stopped at the leaf of `mp_basename_bstr`'s theorem | `bstrspn` has a loop. The fuel-bound run (`ev_run`) fixes the bound at the first call of a function with a loop, but cannot get there. Its steps (`ev_steps`) take no store into the memory a callee left (`store_under` makes a new memory, which cannot leave the step's subproof), and `split_ext` stores `basename` first. The loop tier's `call_step` takes callees without a loop only. `equal_any_fuel` needs the callee's C side to be the same at every fuel, and its `rfl` unfolds `bstrspn` until the budget runs out. Past that call the root leaf needs three more things. `bstrrchr`'s result must be below its argument's length, a fact of the port's count-down loop (`memrchr_loop`), as `below` gives for count-up searches. The C side's `ext.start - 1` and pointer difference must come from the composed `Tail` (`run_diff_rg` has the difference). And the root the C side builds needs its `BstrIn` |
| `misc/` `mp_get_ext`, `mp_strip_ext` | Tier 2 stops at the call of `memrchr` (`mp_get_ext`, 564,054 heartbeats, 38 s) and at `Mem.zero` (`mp_strip_ext`, 289,832 heartbeats, 16 s). No loop template takes them | They call `split_ext`, and need its theorem as a step. At the call they need its new hypothesis, so each needs the same hypothesis of its own `path` |
| `misc/` `mp_basename` | Not generated | Its result is a `const char *` into the argument, and the port's a slice. No template relates the two. It needs a C string version of `TailFrom` |
| `misc/` `mp_dirname` | Tier 2 stops at `Agg.get` on the C side (375,800 heartbeats, 19 s) | Not worked on this round. Its length is `mp_basename(path) - path`, a pointer difference with a callee's `const char *` result, so it needs what `mp_basename` needs. Its other result is the literal `"."`, against the port's constant `DOT` |
| `stream/` `match_proto` | Not generated | Not worked on this round. Its result is a `const char *` into the argument, or NULL, and the port's an `Option<usize>`. It also calls `strncmp`, which needs a contract and a checker program |
| `misc/` `eat_ws`, `json_skip_whitespace` | The struct tier leaves a goal after the reads of the cursor's members (6,938 and 7,126 heartbeats, 3 s each) | Not worked on this round |

* **Checked** by the search (`achates equiv --prove`, both
  selections, after the tables round was merged), by `lake build` of
  every module, `Equiv.Views` among them (4 s, 199 MB), and by files
  that state the callee theorems as `split_ext`'s file does and prove
  them. The search tried only `bstr_eatend` and `split_ext` again in
  `misc/`; the other 78 outcomes, and all 75 of `stream/`, came from
  the cache. Unit tests in `src/equiv/views.rs` and
  `src/equiv/short.rs` check where the run, the relation and the
  hypothesis are added, and where they are not.

## Status after the tables round: 58 of 80 proved

This round related the static tables the C side reads to the port's
constants, and gave a loop over tables of strings a template.
`charset_conv.c`'s `ms_bom_guess` is proved, at the loop tier. It also
gave the loop tier the steps of a C string the function writes in place
and gives back, and `path_utils.c`'s `mp_path_strip_trailing_separator`
is proved, at tier 3. The round also states `bstr_decode_utf8`, whose
output the C side writes only where its result is not negative; it is
open. `misc/` is at 58 of 80 (56 of 79 after the trees round), and
`stream/` is unchanged (38 of 75). No theorem proved before is lost.
The new proofs have Lean's three axioms only:

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `misc/` `ms_bom_guess` | loop | 375,270 of 3M | 52 |
| `misc/` `mp_path_strip_trailing_separator` | tier 3 | 96,760 of 1M | 26 |

The heartbeats of `ms_bom_guess` are those of the whole file: the
theorem, and before it the theorems of its callee (`bstr_startswith0`)
and of its two tables, each under the tier's budget. Lean's peak memory
was 1.07 GB in the search, and 1.29 GB when the proof module is checked
alone. For `mp_path_strip_trailing_separator` it was 0.54 GB in both.

* **The facts** (`src/equiv/sides/globals.rs`, `Equiv/Global.lean`).
  The generator now records the C type of each object a C file defines
  at file scope, and pairs each static object a theorem's C side reads
  with the port's item of the same name (without case and `_`), in the
  Rust function's module. The two types choose the fact:
  * an array of `char` and a byte-slice constant (or a byte array):
    `IsCStr`, the slice's bytes and then a NUL;
  * an array of integers and an array constant of the same width and
    length: `IsTable` (`Equiv/Tables.lean`);
  * an array of `char *` and a function from an index to a byte slice:
    `StrTable` (new). `StrTable m p n f` says that `p` is the start of a
    live block of `n` pointers, and that for each `i` below `n` the
    port's `f i` returns a slice whose bytes and a NUL are where the
    `i`th pointer points.

  `static_global` proves the fact from `StaticsReady`: it follows
  `Statics.init` on the object's block (`eff_run`), and the kernel
  computes each entry, the port's slice, the pointer `init` stored and
  the bytes there. Nothing is written for one table. A pair whose types
  no fact relates gets none, and the reason (`langmap`, below).
* **Each fact is a theorem of its own.** The script states each fact for
  every memory that holds the static objects, and `prove::hoist` moves
  its proof before the main theorem, as it does for callees. With the
  two table facts proved inside `ms_bom_guess`'s proof, Lean passed
  3 GB and the watchdog stopped it (3.06 GB); apart, the search's peak
  is 1.07 GB.
* **The template** (`src/equiv/tabloop.rs`). It takes a C loop that
  counts an `int` from 0 by 1 below a constant, reads tables of strings
  at the count, calls functions that have theorems, and returns an entry
  of a table, or NULL after the loop. The port must count a `usize` from
  0 below the same constant, read each table through a function of the
  count, and return the entry as `some`, or `none` after its loop. The
  invariant says that the memory is unchanged from the loop's start (the
  calls leave dead blocks behind), that the locals hold the copies of
  the `bstr` arguments, that the C count is the port's (`cI32u i`, the
  `usize` as an `int`), and that it is at most the bound. The template
  checks each of these on both sides before it writes a script.
* **The steps** (`Equiv/Global.lean`). `table_step` is a rule of the
  loop tier's `sym_step_loop` that only theorems importing the module
  have. Where the port reads a table at a count, it takes the entry from
  the fact (`StrTable.at`); where the C side adds the count to the
  table's address or loads the pointer there, it rewrites with
  `tab_add` or `tab_load`. It also steps the count's test, value and
  increment on both sides (`cI32u_lt`, `sadd_cI32u`), where the count is
  below 2^31. `optcstr_leaf` closes a leaf whose result is an optional C
  string: the result's string is in the caller's memory, which the
  function's frame leaves unchanged.
* **An output written only where the result is not negative**
  (`src/equiv/bstrref.rs`). `bstr_decode_utf8` writes `*out_next`
  only when its result is 0 or more. The shape now takes such an output
  when each store into it is under a test of the result's sign (and of
  the pointer), and every `return` returns that result. The statement
  says: where the result is not negative, the 16 bytes hold a view of
  the port's rest; where it is negative, the memory is unchanged, and
  the port gave back the slice it took. The port's comment says why it
  returns its input there: mpv's callers pass their own string as
  `out_next`, or do not read it after an error.
* **A C string given back** (`Equiv/CStrBack.lean`). A theorem whose
  relation gives a C string argument back (`IsCStr m'`) imports the
  module (`src/equiv/sides/modules.rs`), so its rules enter only the
  cache keys of those theorems: `mp_path_strip_trailing_separator` and
  `stream/`'s `mp_url_unescape_inplace`. It adds steps to the loop
  tier's `sym_step_loop`. `strlen` on both sides gives the length of the
  bytes before the first NUL, `cnt s`, also where the slice holds a NUL
  before its end (`run_strlen_rg`, `strlen_loop_cnt`). The port's read
  of a byte becomes `cat`, as the C side's `walk_load` gives it
  (`index_cat`), and a `char` passed to `strchr` as an `int` becomes the
  port's byte (`c8_cI8`). The C store into the caller's string takes its
  `_if` form (`run_storeBytes_if`): it is undefined where the block is
  not writable (a string literal), and otherwise meets the port's
  `Slice.update` (`update_set`). `cstr_back_leaf` closes the leaves:
  the string as the caller gave it, or with the byte stored
  (`cstr_back_wr`: the memory is unchanged outside the string's bytes
  and its NUL). Tier 3 already proved the static region of
  `mp_path_separators` and the port's `strchr` over `MP_PATH_SEPARATORS`
  (`cIn`).
* **What the two theorems assume**, in words: the memory holds the
  static objects as `Misc.Statics.init` leaves them; for `ms_bom_guess`,
  `buf` is a view of `s_buf`; for `mp_path_strip_trailing_separator`,
  `path` points to live memory holding the bytes of `s_path` and then a
  NUL. The second does not assume the memory is writable: where it is
  not, the C store is undefined, and the theorem says nothing there.
* **Checked** by the search (`achates equiv --prove`), by `lake build`
  of the two proof modules, of `Equiv.Global` and of `Equiv.CStrBack`,
  and by each proof's `#print axioms`. Unit tests check the pairing of
  objects and facts (`sides/globals.rs`), the template's bound
  (`tabloop.rs`), the outputs written where the result is not negative,
  with the shapes it still refuses (`bstrref_tests.rs`), and which
  statements give a C string back (`shape_tests.rs`).

**Open, and why.** Each target of this round that is still open:

| Theorem | Last tier tried | Where it stops, and why |
| --- | --- | --- |
| `misc/` `mp_split_proto` | tier 2 | Tier 2 stops at `Mem.alloca` (549,774 heartbeats, 47 s). It reads no table: its only static object is the literal `"://"`. It makes two locals, `bstr r` and the compound literal `(bstr){0}`, and passes pointers to them to `bstr_split_tok`, which is open (its loop script leaves "`simp` made no progress" after 2.33M heartbeats, 225 s). It needs that theorem, and a step that takes a callee's theorem where the arguments point to the caller's locals |
| `misc/` `mp_charset_guess` | none | Not generated: the C side logs with `mp_verbose` (`mp_msg`, the outside world) and takes a `struct mp_log *`; the port drops the messages and takes no world, so the generator has no statement for the pair. It also calls `bstr_validate_utf8`, which is open. `ms_bom_guess`, which it calls, is now proved |
| `misc/` `canonicalize` | tier 2 | Tier 2 stops at `UInt.div` (75,945 heartbeats, 5.2 s), in the C side's `bsearch`. That `bsearch` needs no contract: the model holds its code, glibc's inline `bsearch` from `<bits/stdlib-bsearch.h>` (`Sys.Stdlib_bsearch_h.bsearch`), a loop over `l`, `u` and `idx` in stack locals that calls the comparator through a function pointer. The port's loop probes the same index, `(l + u) / 2`. Three things are missing. `langmap` is an array of 206 `struct lang` of 8 bytes (two `{char s[3]; uint8_t l;}`), against the port's `LANGMAP`, an array of Rust structs: no fact relates an array of structs to an array constant, so the pair has none. No loop template takes a loop that calls a function through a pointer. `lang_compare` has no theorem: it takes `const void *` where the port takes an index |
| `misc/` `mp_guess_lang_from_filename` | none | Not generated: the C side takes `int *lang_start` and `enum track_flags *flags` and writes them (each tested for NULL), and the port returns the two with its result, so the parameter lists differ (3 against 1). No template takes an integer output the C side only writes. Its loop over `suffixes` (`{"sdh", "hi", "cc"}`) is the shape `StrTable` and `table_step` serve, but it sits inside a `while (true)` loop with two more loops, and the function calls `mp_strip_ext`, which is open |
| `misc/` `bstr_decode_partial_utf8` | tier 3 | Tier 1 leaves goals (230,973 heartbeats, 24 s); tier 3 reaches Lean's maximum recursion depth (15,895 heartbeats, 3.8 s). The C loop moves the `bstr` through the pointer (`s->start++; s->len--`) and returns -2 from inside the loop. The port's loop is in its callee `decode_utf8_sequence_loop`, over an offset `pos` into the slice; a truncated sequence sets a flag, and the loop returns at the next call. A theorem whose `bstr` comes through a pointer gets only the script for a function without a loop (`calls::steps`), so no loop template is tried, and the search runs tiers 1 and 3, which take no C loop. It needs a loop template whose invariant says that `s` holds a view of the slice from `pos`, that `codepoint` and `n` are the port's, and that a C `return` inside the loop meets the port's pass that sets the flag |
| `misc/` `bstr_decode_utf8` | tier 2 | Stated this round (above). Tier 2 unfolds `bstr_decode_partial_utf8`, which has no theorem to take as a step, and stops at a store (`Mem.storeBytes`) on the C side (110,725 heartbeats, 10.8 s). Its proof needs that theorem as a step: the C side calls it on a pointer to its copy of `s` |
| `misc/` `bstr_split_utf8` | none | Not generated: the C side returns `(bstr){0}` before it writes `*out_next` when the code is negative, so which path it took is not in its result. The port returns an empty slice and its input there. A statement would have to tell the paths apart by the port's result (an empty first part exactly on a failure, since a success consumes a byte), which is a fact about the decoder, not about the shape. It also calls `bstr_decode_utf8` |
| `misc/` `bstr_validate_utf8` | tier 2 | Tier 2 stops at `forIn` (12,131 heartbeats, 2.7 s). It has two loops in sequence on a failure (the loop over the string, then the loop over the bytes after a cut), and a template takes one loop. Its step, `bstr_decode_utf8(s, &s)`, now has a statement that fits it: the output is the loop's own `s`, written where the result is not negative and left as it was otherwise, as the port's `next` is. That theorem is open |
| `misc/` `bstr_sanitize_utf8_latin1` | none | Not generated: the C side returns its input when it is valid UTF-8 and a new talloc buffer otherwise; the port returns `None` or the new `Vec`. No result relation takes "the input itself, or an allocation" against an `Option`. Its loop also appends to a talloc buffer (`bstr_xappend`, `mp_append_utf8_bstr`, both open) and calls `bstr_decode_utf8` |
| `stream/` `mp_url_unescape_inplace` | tier 2 | Tier 2 stops at `forIn` (4,975 heartbeats, 3.1 s): no loop template takes a loop that rewrites a C string in place, reading ahead of where it writes. It now imports `Equiv/CStrBack.lean`, whose store step and leaves a template for that loop would use; it needs the template, whose invariant says that bytes `0..o` hold the port's output so far and bytes `i..` are still the input |
| `stream/` `check_stream_network` | tier 1 | Not attempted this round. Tier 1 leaves goals (42,394 heartbeats, 6.1 s), and no loop template is tried: the templates take no callee given by a contract (`fstatfs`). Its table is not static: the C side fills a local array of 25 `uint32_t` (`Mem.storeList`, 24 types and a 0 that ends the loop) on each call. The port loops over the constant `STYPES` (24 entries) with a `found` flag. It needs a loop template that takes the contract's step before the loop, a fact for a table the C side fills in a local (`IsTable` holds for static objects only), and the C side's `return true` inside the loop against the port's flag |

## Status after the trees round: 56 of 79 proved

This round related `struct mpv_node` to the port's `MpvNode`, and gave
the comparison of two trees a template. It makes 2 more `misc/`
theorems (79): `node.c`'s `equal_mpv_node` and `equal_mpv_value`. Both
are proved, at the loop tier, which runs the template's script. `misc/`
is at 56 of 79 (54 of 77 after the buffers round), and `stream/` is
unchanged (38 of 75). No theorem proved before is lost. The new
proofs have Lean's three axioms only:

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `misc/` `equal_mpv_node` | loop | 61,676 of 3M | 10 |
| `misc/` `equal_mpv_value` | loop | 63,048 of 3M | 10 |

The heartbeats are those of the whole file: the theorem and the steps
it states before it, each under the tier's budget. The loop over a
map's keys and elements takes about half (32,695); the loop over an
array's elements 17,071, the value step 9,713 and the node step 1,199.
The peak memory of the search's Lean process was 230 MB.

* **The relation** (`src/equiv/tree.rs`, written to
  `Equiv/Trees.lean`). A C struct with one enum member and one union
  member is a tagged tree. `Rel_mpv_node P d m p v` says that the node
  at `p` holds `v` to depth `d`: `v` is one `P` admits; `format`
  (offset 8) holds the tag of `v`'s constructor (`Tag_mpv_node`); and
  the union (offset 0) holds the payload. That is the bytes of a C
  string and its NUL for `String`, the `int` for `Flag`, the
  `int64_t` for `Int64`, the bits of the `double` for `Double`, a
  pointer to a `struct mpv_node_list` for `NodeArray` and `NodeMap`,
  and a pointer to a `struct mpv_byte_array` for `ByteArray`. The list
  relation (`Rel_mpv_node_list`) says that `num` is the number of
  elements, below 2^31, that `values` points to that many nodes, each
  related at depth `d - 1`, and that `keys` points to that many C
  strings; an empty array may be a null pointer. `Equiv.Tree.Holds`
  says that the relation holds at some depth. The generator pairs each
  constructor with the enum constant of the same name (with the
  constants' common prefix cut, ignoring case and `_`), and with the
  member of the union that its payload's type fits. Where two fit
  (`String` and `ByteArray` both hold `Vec<u8>`), it takes the one of
  the same name, or whose struct's tag ends in it (the member that
  points to a `struct mpv_byte_array`). The relation of the list
  follows the fields of the Rust struct by name. Nothing of it is
  written for one function.
* **No ownership in the relation.** It says nothing of which blocks a
  tree owns, or that two trees are apart. A comparison only reads, so
  it needs neither, and two trees may share memory or be the same. A
  template that builds a node needs both (the table below).
* **The template** (`src/equiv/tree_eq.rs`). The two C functions call
  each other: `equal_mpv_node` compares the tags and calls
  `equal_mpv_value` on the unions, which compares the payloads of one
  tag and, for a list, loops over its elements with `equal_mpv_node`.
  The port's two do the same. One induction over the depth proves both:
  the value comparison at depth `d + 1` uses the node comparison at
  depth `d`, and the node comparison at `d + 1` uses the value
  comparison at `d + 1`. Each constructor's step follows its payload:
  nothing to compare, a C string (`strcmp`), an integer, or a list. The
  list step is a loop invariant (`forIn_agree`); a list with keys
  compares them with `strcmp` first where the port compares keys (the
  generator reads that from the port's arm of that tag). The fuel the C
  side needs grows with the depth (2^32 + 2d), since a list holds fewer
  than 2^31 elements.
* **What the theorems assume**, in words:
  * Both pointers point to trees that the relation relates to the
    port's two values, to some depth (`h_a`, `h_b`).
  * Neither tree holds a `double` or a byte array (`Cmp_mpv_node`). The
    C model compares doubles as Lean `Float`s (`Float.beq`), which no
    proof can evaluate. For a byte array, `equal_mpv_value` reads
    `size` and `data` of a `struct mpv_byte_array` at the address it is
    given, `&a->u` (node.c, lines 139 to 143). There `u` holds a pointer
    to that struct, not the struct, so C reads the node's `format` and
    padding as the size and the pointer as the data. That is mpv's bug.
    The port compares the bytes, and the rmpv difference tests leave this
    case out too.
  * For `equal_mpv_value`, `format` is the tag that names a whole node
    (`MPV_FORMAT_NODE`), or the tag that both trees have (`h_format`).
    The theorem is of a call that gives it two nodes, as
    `equal_mpv_node` does. Callers elsewhere in mpv pass a pointer to a
    bare value (a `char *`, an `int64_t`); the statement does not cover
    them.
* **The library** (`Equiv/Tree.lean`): `strcmp_eq` (the C model's
  `strcmp` and the port's agree on the bytes of two C strings, and the
  C result is the port's as an `int`), `ArrayAt`, `Holds`, and steps
  for the integer conversions of a count and an index.
* **Checked** by the search (`achates equiv --prove`), by `lake build`
  of the two proof modules and of `Equiv.Tree` and `Equiv.Trees`, and by
  each proof's `#print axioms`. The same proof was first written and
  checked by hand outside the generator, then made a template. Unit
  tests (`src/equiv/tree_tests.rs`) check the pairing of constructors,
  tags and members, the relation's text, the reasons a tree is refused,
  a list without keys, and the template's steps.

**Open, and why.** The other 11 functions of `node.c`, and `read_id`,
which builds a node:

| Theorem | Last tier tried | What blocks it |
| --- | --- | --- |
| `misc/` `node_init` | none | Not generated: it writes a whole node through `dst` and, for a list or a byte array, allocates one under `parent->u.list` (`talloc_zero`). The port returns the new node. No template writes a tree through a pointer, and the relation has no ownership part to say what the call allocates, and under which parent. An empty byte array has a null `data`, which `BstrField` (a live region) does not admit |
| `misc/` `node_array_add`, `node_map_badd`, `node_map_add` | none | Not generated: `MP_TARRAY_GROW` grows the array of elements (and of keys) under the list as the talloc parent, and the C side returns `&list->values[num]`. The port pushes onto its `Vec`s and returns the index and the new tree. They need the growth of a talloc array against a `Vec`, a tree written through a pointer, and a result relation of a pointer into the elements against an index. `node_map_badd` also copies the key (`bstrdup0`) |
| `misc/` `node_map_add_string`, `node_map_add_bstr`, `node_map_add_int64`, `node_map_add_double`, `node_map_add_flag` | none | Not generated: each calls `node_map_add` (above) and writes the new node's value through the pointer it returns. The string ones copy the value under `dst->u.list` (`talloc_strdup`, `bstrto0`). `node_map_add_double` takes a C `double` where the port takes its bits (`u64`), so its statement needs the hypothesis that `v`'s bits are the port's `u64` |
| `misc/` `node_map_get`, `node_map_bget` | none | Not generated: they return a pointer into the map's array of elements, or NULL. The port returns a copy of the element, or `None`. No result relation relates a pointer into a tree argument to an `Option` of a tree. `node_map_bget` also copies its `bstr` key to a stack slot first (`Mem.alloca`), so the tree's relation must hold after a new block is made: that needs a frame lemma for `Rel_mpv_node`, by induction over the depth, which the comparisons did not need (they make no block). Their loop is the comparison's loop over a list, with `bstr_equals0` (proved) in place of `strcmp`, so the list step of the template would carry over. `node_map_get` is `node_map_bget` after `bstr0` (proved) |
| `misc/` `read_id` | none | Not generated: it writes a string node through a pointer, which no template does (as `node_init`), and a NUL into the string |

## Status after the buffers round: 54 of 77 proved

The buffers round gave two templates ("Allocation under a talloc
parent"). The first is a struct the C side allocates under a talloc
parent and returns, where the port returns the struct by value: with it
`stream/`'s `mp_icy_new` is proved at the allocation tier (3,465 of 4M
heartbeats, 3.3 seconds), so `stream/` is at 38 of 75. The second
is a talloc buffer the C side grows, where the port pushes onto a
`Vec<u8>`. It gives `misc/` 4 more theorems, all open, so `misc/` is
at 54 of 77: `bstr_xappend`, and `add_indent`, `write_json_str` and
`mp_append_utf8_bstr`, which call it and loop ("Allocation and
growth"). `docs/research/tabuf-check/xappend_check.c` checks what
`bstr_xappend`'s statement claims against mpv's code. A third template,
a struct given back unchanged through a `const` pointer (the `open2` of
three backends), was taken back: each statement it made was false
("Other shapes"). The port is unchanged. `mp_icy_new`'s proof has
Lean's three axioms only. After the merge of the pointers round, with
one Lean process, 73 of the 77 `misc/` theorems and all 75 `stream/`
ones came from the cache, and each search took about a minute.

This round did not change the struct templates' frame. It still claims
that a call makes and frees no block, so 22 `stream/` theorems stay
false as stated ("Why each open theorem is open"). A frame that allows
both is a round of its own. `stream_resize_buffer` makes a buffer under
the stream and frees the old one: its frame would be one like `TaGrown`,
over the stream's bytes and its member `buffer`, and the relation after
the call must follow `buffer` into the new block. `free_stream` needs a
frame in which the stream's block and every block under it die. Both
need the runtime's `ta_alloc_size` and `ta_free` as steps of the struct
tier, and `stream_resize_buffer` already runs out of heartbeats there.

## Status after the pointers round: 54 of 73 proved

The pointers round gave a template to a cursor into a C string
(`char **`), and a result relation that admits `(bstr){0}`. The cursor template makes 3
more `misc/` theorems (73): `json.c`'s `eat_c`, `eat_ws` and
`json_skip_whitespace`. It proves `eat_c`, at the struct tier. `misc/`
is at 54 of 73 (53 of 70 before), and `stream/` is unchanged (37 of
74). No theorem proved before is lost. The new proof has Lean's three
axioms only:

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `misc/` `eat_c` | struct | 17,217 of 4M | 4 |

With one Lean process, 67 of the 73 `misc/` theorems and all
74 `stream/` ones came from the cache. The `misc/` search took
3 minutes and the `stream/` one 1 minute.

* **A cursor into a C string** (`src/equiv/cursor.rs`,
  `Equiv/Cursor.lean`). The C side takes `char **s`, reads `**s` and
  moves `*s`. The port takes the string as a slice and the position as a
  `usize`, and gives the position back. The statement relates `*s` to
  the string's start plus the position. That pointer is a member at
  offset 0 of the `char **` (`FieldIs`), which the struct tier reads and
  writes as it does an integer through a pointer. The hypotheses, for
  each cursor `s`: `s` points to a pointer `pos_s` bytes into live
  memory that holds the bytes of `s_s` and then a NUL (`h_s_str`,
  `h_s`); `pos_s` is at most at the NUL (`h_s_pos`); and `s_s` and its
  NUL are at most `Usize.max` bytes, so the port's `pos_s + 1` is a
  `usize` (`h_s_fits`). The conclusion adds that after the call, `*s`
  points into the string at the position the port gives back. The steps
  relate the byte at the cursor on the two sides (`cstr_at_eq`,
  `walk_load`), the C side's sign extension of it (`sext_cI8_eq`), and
  the port's checked `+ 1` (`overflow_le`, `add_one_toNat`). A `char **`
  is a cursor only where the port takes the bytes and a position for it:
  a string the C side appends to, or a list of strings, keeps its own
  reason.
* **A `bstr` result that may be `(bstr){0}`** (`src/equiv/nullbstr.rs`,
  `Equiv/NullBstr.lean`). `split_ext` returns `(bstr){0}` where the name
  has no extension, `mp_split_proto` where the path is no URL, and
  `mp_get_ext` returns what `split_ext` does. Its `start` is NULL.
  `IsBstr` needs a pointer into a live block, so the three statements
  were false. A function whose C side can return that literal, itself or
  through a callee, now states its result with `IsBstrOrNull`: a view of
  live bytes, or the 16 bytes of `(bstr){0}` against an empty slice.
  This corrects the statements. It weakens no proved theorem, as no
  proved function returns the literal. The three stay open (below).
* **NULL in the argument relations.** `IsBstr` and `BstrIn`, the
  relations of a `bstr` argument and of a `bstr *`, need a pointer into
  a live block even where the length is 0 (`Region`). Only a struct
  member's `BstrAt` admits a NULL `start`. So a caller that passes
  `(bstr){0}` on has no use of its callee's theorem.
* **`joint_split` in `calls_run`.** Splitting the two sides' tests
  jointly in `calls_run` changed the heartbeats of the 12 proved
  theorems that run it by -2.5% to +0.6%. It was not adopted.

**Open, and why.** The targets of the pointers round that are still open:

| Theorem | Last tier tried | What blocks it |
| --- | --- | --- |
| `misc/` `eat_ws`, `json_skip_whitespace` | struct | `eat_ws` loops over the cursor, and `json_skip_whitespace` calls it. The struct tier has no loop rule, and no loop template takes a cursor |
| `misc/` `read_id` | none | Not generated: it writes an `mpv_node`, which has no relation, and a NUL into the string |
| `misc/` `split_ext` | loop | The loop tier's script does not close it (922K of 3M heartbeats). C computes the root's length as a pointer difference (`ext.start - 1 - path.start`), the port as `path.len() - ext.len() - 1`. The two agree only if `ext` ends where `path` ends: the results of `mp_basename_bstr` and of `bstr_splice` to the end must be suffixes of their arguments. Their theorems say only that the result points into the same block (`SameBlock`) |
| `misc/` `mp_get_ext`, `mp_strip_ext` | tier 2 | `split_ext` has no theorem |
| `misc/` `mp_split_proto` | tier 2 | The statement now admits `(bstr){0}`. Tier 2 stops at an `alloca` on the C side (static tables against Aeneas constants) |
| `misc/` `mp_basename` | none | Not generated: no template relates a `char *` result to the port's slice. A relation needs the NUL after the bytes, so `mp_basename_bstr`'s result must be a suffix of the argument, which its theorem does not say |
| `misc/` `mp_dirname` | tier 2 | `mp_basename` has no theorem, and the length `mp_basename(path) - path` needs where that pointer points |
| `misc/` `mp_guess_lang_from_filename` | none | Not generated: C has 3 parameters, the port 1, which returns the other two with its result. C tests `lang_start` and `flags` for NULL before it writes them. It also loops over a static table, and calls `mp_strip_ext` (above) |
| `stream/` `match_proto` | none | Not generated: C returns a pointer into `url` (`url + l + 3`, or `url` itself) or NULL, the port `Option<usize>`. No template relates a `char *` result to an offset into an argument. Its C side also calls `strncmp`, which has no contract |
| `misc/` `term_disp_width` | none | Not generated: `*cut_pos` points into a `bstr` argument, not a C string, and the port takes and returns it as an offset alone. It loops, and calls `bstr_eatstart0` and `bstr_decode_partial_utf8` |
| `misc/` `bstr_decode_utf8`, `bstr_split_utf8` | none | Not generated: they write `*out_next` only on some paths, and no template takes an output written on some paths. Their callee `bstr_decode_partial_utf8` is open (tier 3 reaches Lean's maximum recursion depth). `bstr_split_utf8` also needs that the rest is no longer than the string |
| `misc/` `bstr_validate_utf8` | tier 2 | It has two loops and calls `bstr_decode_utf8` (above) |
| `misc/` `bstr_eatend` | loop | The invariant's script stops ("simp made no progress", 143K heartbeats). It needs that a `bstr_endswith` that holds bounds the suffix's length by the string's, and a step for a store of the length alone |

## Status after the chain round: 53 of 70 proved

The chain round closed the cycle of `stream_get_size` in `stream/` through
the backends that wrap another stream. The `get_size` of
`stream_slice.c` and `stream_aes_ctr.c` are proved by induction over the
chain of streams that wrap one another, at a new tier, `chain`, and
`stream_get_size` no longer assumes their contracts ("A stream that
wraps another"). With it, `stream/` is at 37 of 74 (35 before). Each of
the 37 open `stream/` theorems has its reason written down ("Why each
open theorem is open"). 22 of them are false as stated: the C call can
resize the stream's buffer or free a stream, and every struct template
claims that the call makes and frees no block. `misc/` is unchanged by
this round (53 of 70). The three proofs have Lean's three axioms only:

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `stream/` `stream_get_size` | chain | 3,635,711 of 8M | 301 |
| `stream/` `stream_aes_ctr.c`'s `get_size` | chain | 3,794,289 of 8M | 319 |
| `stream/` `stream_slice.c`'s `get_size` | chain | 4,288,367 of 8M | 342 |

With one Lean process and an empty cache, the search of all 72
`stream/` theorems took 93 minutes and of all 60 `misc/` ones 22
minutes. The `stream/` search took 64 minutes before; this time Lean
processes of another worktree shared the machine's 4 cores. After the
merge of the bstr-pointer round, 60 of the 70 `misc/` theorems and 72
of the 74 `stream/` ones came from the cache.

The bstr-pointer round beside this one gave a template to a
`struct bstr` the C side reads and writes through a pointer, or only
writes (`equiv/Equiv/BstrRef.lean`, checked by
`docs/research/bstrref-check/bstrref_check.c`). It made 10 more `misc/`
theorems (70) and 2 more `stream/` ones (74). It proved `bstr_eatstart`,
`bstr_eatstart0` and `bstr_splitchar` in `misc/` at the loop tier, and
`stream/`'s `bstr_eatstart0` by `misc/`'s theorem. Its 7 other `misc/`
theorems are open where their search stops: the loop tier's invariant
does not close `bstr_eatend`, `bstr_split_tok`, `bstrtoll` and
`split_ext`; tier 2 stops at a `forIn` on the C side of `bstr_split` and
at an `alloca` on that of `mp_split_proto` (static tables against Aeneas
constants); and tier 3 reaches Lean's maximum recursion depth on
`bstr_decode_partial_utf8`. `stream/`'s `bstr_getline` is open too: tier
2 stops at the C side's `memchr`. The sections "A `bstr` through a
pointer" and "A `bstr` the C side only writes" below describe the state
before that round.

In the round before, callees outside the selections got contracts:
`mp_get_config_group` (three, one for each option group and method the
port reads),
`mp_log_new` and `mp_msg_set_max_level` with the world, and libc's
`vsnprintf` against the port's `cprintf`, each checked against compiled
mpv or glibc 2.39 by a program that also catches a planted bug ("mpv's
options and loggers", "The contract of `vsnprintf`"). They add no proved
theorem: the 12 `stream/` functions that stopped at
`mp_get_config_group` and the 7 `misc/` ones that stopped at
`vsnprintf` are past them, and each stops next at a template or a
stated callee with no template. `errno`, `ta_asprintf`, `av_aes_*`,
`m_option_parse`, `mp_tags_set_bstr` and `vsnprintf` in `stream/` keep
no contract, each for the reason written below. Counts stay 50 of 60
and 34 of 72; the search ran in 23 minutes (`misc/`) and 64 minutes
(`stream/`) with one Lean process and an empty cache.

The loops round gave the loop tier callee steps for a function with any
number of locals, a step for a `bstr` a callee made from a C string, and
a loop rule in the allocation tier. `misc/` proves 4 more (50 of 60):
`bstr_case_startswith`, `bstr_case_endswith`, `mp_basename_bstr` and
`mp_charset_is_utf16`, all at the loop tier through their callees'
theorems. `stream/` proves 2 more (34 of 72): `cookies.c`'s `col_dup`,
by the loop rule and then the allocation tier's steps, and `bstrto0`, at
the allocation tier. No hypothesis or contract was added. No theorem
proved before is lost. With one Lean process and an empty cache, the
search of all 60 `misc/` theorems ran in 26 minutes and of all 72
`stream/` theorems in 64 minutes.

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `misc/` `bstr_case_startswith` | loop | 1,179,918 of 3M | 73 |
| `misc/` `bstr_case_endswith` | loop | 1,088,015 of 3M | 66 |
| `misc/` `mp_basename_bstr` | loop | 494,475 of 3M | 37 |
| `misc/` `mp_charset_is_utf16` | loop | 1,384,305 of 3M | 132 |
| `stream/` `col_dup` | loop | 63,103 of 3M | 6 |
| `stream/` `bstrto0` | alloc | 14,773 of 4M | 3 |

* **Locals.** `pop_frame` (`Equiv/CallSteps.lean`) shows the
  `Unchanged` at a function's end whatever number of locals
  `Mem.popFrame` kills. The memory before the pop is `Unchanged` from a
  normal form: the caller's blocks, the locals pushed after them, and the
  stores into the locals. The proof takes off one kill, push or store at
  a time (`UnchangedBut` holds the locals still live). Before, the steps
  stopped at a third local, which `bstr_case_startswith` and
  `bstr_case_endswith` have. Two more steps: C's `x + 1` on an `int` a
  callee returned (`sadd_one`; `mp_basename_bstr` adds 1 to
  `bstrrchr`'s result), and C's `-len` in `size_t` passed as an `int`
  (`hcast_zero_sub_len`; `bstr_case_endswith`).
* **A `bstr` made from a C string.** The theorem of a callee that
  returns a view of one of its C string arguments (`bstr0`) states it
  as a step for its callers (`PtrBlock`), as `SameBlock` does for `bstr`
  arguments. Its caller can then keep the result in a local past its own
  stores (`IsBstr.move_ptr`). `mp_charset_is_utf16` stores
  `bstr0(user_cp)` in a local and passes it to `bstr_case_startswith`
  twice. Its C side also calls `bstr0("utf16")`, where the port passes
  the literal `b"utf16"` itself: `lit_call_step` steps the C side alone,
  through `bstr0`'s theorem on the literal's slice, which the port's
  `bstr0` returns unchanged since it holds no NUL (`bstr0_lit`). And
  `calls_run` reads C's `b != 0` on an `int` made from a callee's `bool`
  as `b` (`sofBool_bne0`), so the two sides' `||` split on one test.
* **A loop before an allocation** (`alloc_count` in
  `src/equiv/loops.rs`, `Equiv/AllocLoop.lean`). The C side counts the
  bytes of a C string argument with an `int` while a test on the byte
  holds, then allocates the counted prefix (`ta_xstrndup`). The port
  counts with a `rust_loop` over the slice (`clib::cstr_at`), then calls
  `clib::strndup`. The loop rule runs the count with the invariant "the
  memory is unchanged, the count is the index, and the index is at most
  the string's length", on fuel of the length plus one. The allocation
  tier's steps then run the allocation (`alloc_rest`). The template sends
  the theorem to the loop tier. Another loop before an allocation gets
  its reason in `open_reason` ("no loop template of the allocation tier
  fits: ...").
* **The port's copies of the `misc/` library.** The `stream/` port holds
  the `misc/` crate inside its own, so Aeneas translates `clib::strndup`
  twice. `miscCopy` (`Equiv/MiscCopy.lean`) puts the original in the
  place of the copy, and the allocation tier's lemmas name the original.
  The two are equal by unfolding, which the kernel checks.

**Open, and why.** The 10 open theorems of `misc/` from before the
bstr-pointer round (its 7 are above), and the `stream/` theorems this
round was asked to close that are still open:

| Theorem | Last tier tried | What blocks it |
| --- | --- | --- |
| `misc/` `mp_get_ext` | tier 2 | The statement was false. Where the name has no extension, C returns `split_ext`'s `(bstr){0}`, whose `start` is NULL; `IsBstr` needs a pointer into a live block. The pointers round states it with `IsBstrOrNull`, which admits that value. It is still open: `split_ext` has no theorem ("Status after the pointers round") |
| `misc/` `mp_strip_ext` | tier 2 | `split_ext` has no theorem: it gives `root` back through a `bstr *`, which has no template. Unfolded, its callees loop (`bstrspn`), and no loop template takes a callee given its definition. Tier 2 stops at `Mem.zero` (`bstr root = {0}`) |
| `misc/` `mp_dirname` | tier 2 | `mp_basename` has no theorem: a `char *` result into the argument, against the port's slice, has no template. The length `mp_basename(path) - path` also needs where in `path` that pointer points. Tier 2, which unfolds the callee, stops at `Agg.get` (376K heartbeats) |
| `misc/` `bstr_validate_utf8` | tier 2 | Its loop's step is `bstr_decode_utf8(s, &s)`, which has no theorem (C has 2 parameters, the port 1: the rest comes back through the pointer), and its failure branch has a second loop. A template takes one loop |
| `misc/` `ms_bom_guess` | tier 2 | It loops over static tables of pointers to static strings (`utf_bom`, `utf_enc`). No loop invariant relates a static table of pointers to the port's constant array of slices |
| `misc/` `canonicalize` | tier 2 | `bsearch` over the static table `langmap`, with `lang_compare` as its callback. No loop template takes a bisection (the tier stops at its `UInt.div`), and no relation covers a static table of structs |
| `misc/` `mp_path_exists`, `mp_path_isdir` | tier 2 | Tier 2 has no step for a call of the outside world (`stat`); the struct tier's `host_call` is not in tier 2 |
| `misc/` `mp_mkdirp` | tier 2 | Its loop writes into a copy it allocated (`talloc_strdup` with no parent), and calls `strchr` and the world's `mkdir` on each turn. No loop template writes, allocates or calls the world. It then calls `mp_path_isdir` (above) |
| `misc/` `mp_path_strip_trailing_separator` | tier 3 | It writes into the C string it takes. Only the struct tier follows stores |
| `stream/` `mp_url_unescape_inplace` | tier 2 | It rewrites the string it reads, with two counters (`i` reads, `o` writes, `o <= i`) and hex decoding. The invariant must say that bytes `0..o` hold the port's output so far and bytes `i..len` the input. No loop template writes |
| `stream/` `mp_url_unescape` | alloc | The tier has no step for `ta_xstrdup` (`talloc_strdup`), and its callee `mp_url_unescape_inplace` is open (above) |
| `stream/` `mp_file_url_to_filename` | alloc | Its callees `mp_split_proto` (it gives the rest back through a `bstr *`) and `mp_url_unescape_inplace` have no theorem. The tier unfolds them, and `simp` runs out of steps |
| `stream/` `mp_file_get_path` | alloc | It calls `mp_split_proto` and `mp_file_url_to_filename` (above) |
| `stream/` `normalize_url` | alloc | It loops over the static table `http_like` with `bstr_equals0` as the step, and calls `mp_split_proto` and `mp_url_escape`, which have no theorem (a `bstr *` argument; `ok` may be NULL). The tier unfolds them, and `simp` runs out of steps |
| `stream/` `check_stream_network` | tier 1 | It fills a local array of 25 filesystem magic numbers and loops over it after `fstatfs`. The port loops over a static array with a flag. No loop template takes a call of the world before the loop or a table the C side fills |
| `stream/` `stream_write_buffer` | struct | It calls `s->write_buffer` in a loop until the backend has taken all of `len`. The struct tier has no loop rule. A rule needs an invariant over the stream's `pos` and the bytes left, with the dispatcher's callees' theorems as the step of each turn |
| `stream/` `stream_file.c`'s `fill_buffer` | struct | It loops: when `read` returns nothing and the file is being appended to, it calls `get_size` and `mp_cancel_wait` and reads again, up to `MAX_RETRIES` times. The struct tier has no loop rule, and its run ends with goals left (1.25M heartbeats). A contract also holds for every state of the world, as the C model keeps none, so the model cannot say that a later `read` sees new bytes |

The allocation, `stream/` and outside-world sections below have the
detail of each tier.

## Status before this round: 46 of 60 proved

This round gave the `misc/` port an outside world: rmpv's port takes a
`Host` trait for its system calls and `errno`, and its translation has
no axiom (108 before). With contracts for `stat` and `mkdir`, checked
against glibc 2.39 by `docs/research/contract-check/path_check.c`,
`mp_path_exists`, `mp_path_isdir` and `mp_mkdirp` are generated (57 to
60 theorems); all three are open ("What still blocks `misc/`"). `stream/`
is regenerated against the new translation and stays at 32 of 72.

Beside it, the emitter learned three constructs (`docs/pilot-stream.md`,
"What the emitter learned"): an object defined outside the selection is
a block of known size whose bytes the model does not know, `offsetof` is
the constant clang computes, and a constant condition in a static
initialiser is decided at compile time. `stream_create_instance`,
`mp_parse_icy_metadata`, `mp_setup_av_network_options` and
`parse_slice_range` are now emitted and checked against compiled C. No
more theorems are generated: of the 12 functions that stopped at
`stream_create_instance` or `mp_parse_icy_metadata`, 10 now stop at
`mp_get_config_group`, an mpv function outside both selections, and
`stream/` stays at 32 of 72 ("What blocks the rest").

This round gave values to callees that had none: contracts for
`memrchr`, `strtoll`, FFmpeg's `av_log2` and the outside world's
`getenv`, each checked against glibc 2.39 or libavutil 58.29.100 by a
program that also catches a planted bug, and the emitted definitions of
`mp_append_utf8_bstr` and `mp_append_escaped_string` ("The contract of
`memrchr`" and after, in the `stream/` section). In `misc/`, 12 functions
got past "not generated" (32 to 20). 5 became theorems: `bstrrchr` is
proved at the loop tier, assuming `memrchr`'s contract; `mp_basename_bstr`,
`mp_dirname`, `mp_strip_ext` and `mp_get_ext` are open. The other 7
stop at a shape with no template, as do 3 of the 4 new C functions; the
fourth, `mp_append_escaped_string_noalloc`, has no Rust function. In
`stream/`, 2
got past it (28 to 26), `header_to_utf8` and `stream_env.c`'s `open2`;
both stop at a template, so `stream/` is still 30 of 72. What still
blocks the rest is written down per callee ("What still blocks `misc/`",
and "What blocks the rest" for `stream/`).

In `stream/`, a round beside it gave the struct tier calls through a
function pointer and locals handed to the outside world. It proves 2
more, so `stream/` is at 32 of 72: the dispatcher `stream_get_size`,
through the theorems of the backends' `get_size` ("Calls through a
function pointer"), and `stream_file.c`'s `get_size`, which hands a
local `struct stat` to `fstat` ("Locals handed to the world").

The round before added a template for an integer through a pointer, which
proves `splitmix64`, and wrote down why each other function with no
template has none ("Shapes with no template, and why", below).

The round before that added a template and a tier for a C function that
takes a talloc parent ("Allocation under a talloc parent", below). That made 3
more theorems. `bstrdup0` and `bstrto0` are proved at the new tier.
`ms_bom_guess` is generated because its result, a pointer to a static
string against the port's `Option` of a slice, is now the optional C
string relation; it is open, as its C loop reads static tables, which no
loop template takes. The other functions with a parent now stop at the
next difference of shape: the C side writes through a pointer what the
port takes as `&mut` or returns (`bstr_decode_hex`, `bstr_xappend`,
`read_id`), and `resize_append` is an `assert` in the port. The search
of all 51 ran from an empty cache in 19 minutes with one Lean process.
In `stream/` the tier made 8 more theorems and proved 2 more: 30 of 72
now (the `stream/` section).

The sections after this one describe the first run (13 of 36) and are kept
as the record of how the search, budgets and cache were set. What changed
since:

**The first 36 generated theorems are proved without a person**, each on
its first try, from an empty cache, with `propext`, `Classical.choice`
and `Quot.sound` only. Seven came later (the `stream/` section):
`mp_path_strip_trailing_separator`, and six that take `strncasecmp` as a
parameter and assume its contract, of which `bstrcasecmp` and
`bstrcasecmp0` are proved. `equiv/open/Open.lean` holds the other five.
The last search of all 43 ran from an empty cache against rmpv 20f5e7b,
whose `RmpvMisc.lean` has 108 axioms (110 before: `resize_append` no
longer calls `Vec::capacity` and `Vec::reserve_exact`, so it and its
callers `bstr_xappend` and `add_indent` are free of axioms; they still
have no template: allocation). It proved the same 38, each on its first
try, in 17 minutes with one Lean process.

`mp_log2` and `mp_round_next_power_of_2` of `common/common.c` are now
emitted beside `misc/` (`--select common/common.c:mp_round_next_power_of_2`),
so their callers get the emitted definition. That made 4 more theorems
(47) and proved one more, `bstr_parse_utf8_code_length` (enum tier). The
two functions' own theorems were open: `mp_log2` is `31 - Nat.log2 v` in
the C model (`__builtin_clz`) and `31 - U32.leading_zeros v` in the port.

Both are now proved at tier 1. `Equiv/Log2.lean` adds to `bvk`'s
`bitvec_to_nat` set the port's `leading_zeros` as the C model's
`31 - Nat.log2 v` (32 at 0), and `Nat.log2` of a `w`-bit value as
`min (log2Of x) (w - 1)`, which gives `omega` the bound `log2 < w`.
`mp_round_next_power_of_2` also needs `shift_congr` in tier 1: its leaf
`1 <<< a = 1 <<< b` has amounts equal only by arithmetic, and `omega`
takes `2 ^ a` and `2 ^ b` for two unknowns. The third new one is
`mp_charset_is_utf8`, generated now that `strcasecmp` has a contract
(the `stream/` section, "Callees taken as parameters"). The last search
of all 48 ran from an empty cache in 22 minutes with one Lean process.

With `Equiv/StructFrame.lean` in the library and the port's one-line
constants in the unfold lists (the `stream/` section), `misc/` proves the
same 42: each proof's module only imports the new file.

| Tier | Script | Budget | Proved |
| --- | --- | ---: | --- |
| 0 | `equiv_tier0` | 4M | `ucdGraphemeDone` |
| 1 | `equiv_tier1` | 8M | `h_to_i`, `mp_isalnum`, `mp_isalpha`, `mp_isdigit`, `mp_islower`, `mp_isspace`, `mp_isupper`, `mp_log2`, `mp_round_next_power_of_2`, `mp_tolower`, `rotl_u64`, `ucdToCharacterWidth` |
| 2 | `equiv_tier2` (one step list, `Equiv/Tier2.lean`) | 4M | `bstr0`, `bstr_cut`, `bstr_endswith`, `bstr_endswith0`, `bstr_equals`, `bstr_equals0`, `bstr_startswith`, `bstr_startswith0`, `bstrcmp`, `bstrcmp0`, `is_valid_partial_sequence` |
| 2m | `equiv_tier2m`: tier 2 with the branches of an `if` that only assigns merged | 4M | `bstr_splice` |
| 3 | `equiv_tier3`: C calls `memchr`/`strchr`, no C loop | 1M | `bstrchr`, `mp_path_is_absolute` |
| tables | `equiv_tables_auto`: static integer tables, one `decide +kernel` per table | 8M | `ucdLookup`, `ucdGraphemeJoins` |
| loop | the theorem's own script: the loop rule with a generated invariant, and callee theorems as steps | 3M | `bstrspn`, `bstrcspn`, `bstr_lstrip`, `bstr_strip`, `bstr_find`, `bstr_find0`, `bstr_strip_linebreaks`, `mp_is_url`, `mp_natural_sort_cmp` |
| alloc | `equiv_alloc`: tier 2 with talloc's allocations, for a C side that takes a talloc parent ("Allocation under a talloc parent") | 4M | `bstrdup0`, `bstrto0` |

What made the difference, in the order it was added:

* **Undefined C agrees with anything.** `Agree` has a third case: where the
  C side is `ub`, the Rust side may return anything (`Undefined` in
  `Equiv/Basic.lean`). `assertFail` and `abort` must still meet a Rust
  failure; `unsupported` and `outOfFuel` agree with nothing. This is a
  change of what "equal" means and was the user's decision. It is what
  makes `bstr_splice` true (start past the length).
* **C strings, byte reads, offsets** (`CStr.lean`, `Budget.lean`,
  `Offsets*.lean`): tier 2 steps, each tried only at its own C operation.
* **Static tables and strings** (`Tables.lean`, `static_region`,
  `static_strings`).
* **The loop rule** (`Loop.lean`, `forIn_agree`): one induction on a
  measure, with an invariant from a template in `src/equiv/loops.rs`
  (`walks.rs` for C-string walks). Nested loops use the rule inside a pass.
* **Callee theorems as steps** (`call_step`, `calls_run`,
  `src/equiv/calls.rs`): a caller does not unfold a proved callee. Each
  callee theorem is written before the main one as
  `<main>.callee_<callee>`, so the 36 modules of `Equiv/Proved/` hold 53
  theorems: 36 main ones, each with an axiom check, and 17 callee copies.
  A theorem's
  reported heartbeats are the sum over these, checked against the tier's
  budget.
* **The C model:** `Ptr.diff` is `ub` when the difference does not fit
  `ptrdiff_t` (it wrapped; `mp_natural_sort_cmp` was false in the model).

Two theorems were reported false by agents and were not:
`bstr_strip_linebreaks`, twice, from not reading the C call
(`docs/research/splice-check/t.c` is the compiled check). No port bug was
found.

Not covered: the paired functions with no theorem template. 41 of them
call a callee that has neither a definition nor a contract (`memrchr`,
`mp_log2` and `vsnprintf` 7 or 8 each); `equiv/summary.txt` names it for
each. 36 is the number generated in that run, not the number of
functions in `misc/` (43 now: the `stream/` section). Notes for whoever
continues are in `docs/equiv-handoff.md`.

## Shapes with no template, and why

This round took each function of `misc/` and `stream/` whose status was
"no template yet" (40 in `misc/`, 12 in `stream/`). One template is new:
an integer through a pointer. It makes `splitmix64` a theorem, proved at
the struct tier in 2.6 seconds, so `misc/` has 45 of 52 proved. Every
other function of these groups still has no theorem. The reasons below
come from the C source and the port, read for this section.

### An integer through a pointer

`uint64_t *x`, where the port takes the `u64` and returns it with its
result (`src/equiv/byref.rs`). Before the call `x` points to the integer
(`FieldIs m x 0 U64 ⟨v_x.bv⟩`). After it, the call wrote nothing but
those 8 bytes, and they hold what the port returns
(`UnchangedIn m m' [(x, 8)]`, `FieldIs m' x 0 U64 ⟨y.2.bv⟩`). The struct
tier proves it as it proves a struct given back: the integer is a member
at offset 0. What the pointer points to must not be `const`, and its
width must be the port's. If the port does not return the integer, the
generator stops with "output through a pointer: the port does not give
`x` back": a statement would then lose the C side's write.

### A `bstr` through a pointer

`bstr_eatstart`, `bstr_eatend`, `bstr_eatstart0` (in `misc/` and in
`stream/`), `bstr_decode_partial_utf8` and `mp_split_proto` change a
`struct bstr` in place. The port takes the slice and returns the new one.
The statement can be written: `s` holds a view of `s_s` before the call
(`BstrField m s 0 s_s.val`), and of what the port returns after it, and
the bytes are apart from the `bstr` itself and from any `bstr` passed by
value. That template was written and run (bstr_eatend: unsolved goals
after 16.9 seconds; bstr_eatstart: unsolved goals after 3.06M heartbeats,
177 seconds). No tier proves these theorems:

* `bstr_eatstart`, `bstr_eatend` and `bstr_eatstart0` call a `bstr`
  function by value (`bstr_startswith`, `bstr_endswith`, `bstr_cut`,
  `bstr0`). The struct tier unfolds the callee, which copies its
  arguments into locals. The tier then needs a step for a copy of a copy,
  `memcmp` at an offset into the bytes, and closers that do not unfold a
  memory where the callee ends two locals in one step. With the step for
  the copy, the closers ran out of heartbeats there.
* `bstr_decode_partial_utf8` loops over the bytes of a sequence.
  `mp_split_proto` calls `mp_is_url` and `bstr_split_tok`, which loop.
  The struct tier takes no loop.

So the template is not in the generator: each open theorem would cost
up to three minutes per search and prove nothing. What would close the
first three is the struct tier taking a proved callee's theorem as a step
instead of unfolding the callee (`bstr_endswith` and the others are
proved).

### A `bstr` the C side only writes

`bstr_split`, `bstr_splitchar`, `bstr_split_tok`, `bstr_split_utf8`,
`bstr_decode_utf8` and `stream/`'s `bstr_getline` take `struct bstr *rest`
(or two of them) and only write it. The port returns the rest as one more
slice, so the parameter lists differ. A template would take the pointer
as 16 writable bytes and relate the slice returned to what they hold
after the call. It does not fit all six:

* `bstr_decode_utf8` writes `*out_next` only when its result is not
  negative, and `bstr_split_utf8` only when the code is not negative. The
  port returns a slice on every path. On a failure the C side leaves the
  16 bytes as they were, so "they hold the slice returned" is false. The
  tables round gave the first a statement that says where the C side
  writes ("Status after the tables round"). The second returns before its store, so its
  result does not show which path it took.
* The others call `bstrcspn`, `bstrchr` or `bstr_find`, which loop. The
  struct tier cannot unfold them; the same callee step as above would
  serve.
* The C side tests `rest` for NULL. A theorem that takes 16 writable
  bytes says nothing of a NULL `rest`.

### Cursors and lists of strings

* `eat_c`, `eat_ws`, `json_skip_whitespace` and `read_id` take
  `char **src`, a cursor into a C string. The port takes the whole
  string and an offset (`src: &[u8], pos: &mut usize`), so the parameter
  lists differ. The C side has no pointer to the start, so a relation
  would say "`*src` points `pos` bytes into the string". Only `eat_c` has
  no loop; `read_id` also builds an `mpv_node`. The pointers round gave
  the cursor a template, and `eat_c` is proved ("Status after the pointers
  round").
* `stream/`'s `parse_line` takes such a cursor and `char *cols[7]`,
  pointers into the line, which the port has as seven offsets. It has
  nested loops.
* `bstr_find_in_list0`, `bstr_in_list0` and `mp_match_lang` take
  `char **list`, an array of C strings that ends with NULL, against
  `&[Vec<u8>]`. No relation takes an array of pointers, and each
  function loops over it. `mp_match_lang` also allocates (`talloc_new`,
  `MP_TARRAY_APPEND`).
* `term_disp_width` writes `*cut_pos`, a pointer into the bytes, which
  the port returns as an offset. It loops, and calls `bstr_eatstart0` and
  `bstr_decode_partial_utf8` through pointers to its `bstr`.

### `mpv_node` (13 functions of `node.c`)

`node.MpvNode` is a Rust enum, one constructor per format, and the C
`struct mpv_node` a tagged union: `format` says which member of `u`
holds the value. Lists are `struct mpv_node_list` (a count, an array of
nodes, an array of keys) behind a pointer, and a list holds nodes, so
the type is recursive. The struct relations (`src/equiv/structs.rs`)
relate a C struct to a Lean `structure`, member by member, so they did
not fit. A relation of its own (`src/equiv/tree.rs`) now follows the tag
and recurses through the lists, and the two comparisons, which call
each other, have a template and are proved ("Status after the trees
round"). So do the two lookups, `node_map_get` and `node_map_bget`
("Status after the results that are NULL or related round"), and
`node_init`, which makes one node ("Status after the tree round"). The
other builders are not generated; "Status after the tree round" says
where each stops. A port change would not have removed the work: the members
of a C union share one offset, so they cannot be related member by
member, and the lists would still hold nodes.

### `mp_rand_state`

Since the nostate round the struct has a relation, and `mp_rand_next`
and `mp_rand_in_range32` are proved ("Status after the nostate round"). What follows is the
state before it.

`mp_rand_next` has no loop: it reads and writes `s->v[0..3]` and calls
`rotl_u64`, which is proved. Its theorem needs a struct relation for an
array member: `uint64_t v[4]` against `Array U64 4`, four `FieldIs` at
offsets 0, 8, 16 and 24. `structs.rs` relates no array member yet
("no member relates: `v`"), and the struct tier has no steps for the
port's `Array.index_usize` and `Array.update`. `mp_rand_in_range32` also
loops (`do ... while`) around `mp_rand_next`.

### Allocation and growth

* `bstr_xappend` is proved ("A talloc buffer that grows", below, and
  "Status after the appends round").
* `add_indent` is proved at the loop tier, with `bstr_xappend`'s
  theorem as the step of each pass (`src/equiv/taloop.rs`, "Status
  after the growth round"). `write_json_str` and `mp_append_utf8_bstr`
  have theorems, open. `write_json_str` appends in a loop with a scan
  inside it, and calls `bstr_xappend_asprintf`; `mp_append_utf8_bstr`
  loops in `PUT_UTF8` and then appends once. No loop template takes a callee
  given its definition or a contract. Each assumes `TaRoom`: without
  it, `add_indent`'s statement was false for an `indent` of 2^25 or
  more, as the C model refuses the allocation the loop then needs.
* `resize_append` grows the buffer and is an `assert` in the port: it
  takes only the count. A theorem would relate the C's `bstr` to a
  vector the port does not take, which the generator, pairing the
  parameters one to one, does not make. Its `size_t` against the port's
  `usize` has no conversion either.
* `bstr_xappend_asprintf` takes C's `...`, and the port a `&[CArg]`
  ("C has 2, Rust has 3"). The port is right: Rust has no C variadic
  functions, and the port passes printf's arguments as a slice
  everywhere. A template would relate the C model's variadic arguments
  to the slice. `bstr_xappend_vasprintf` takes a `va_list` against the
  same slice, and formats twice through `vsnprintf`.
* `mp_append_escaped_string` returns a `bool` where the port returns
  `Option<&[u8]>`. `mp_parse_escape`, which it calls, returns a `bool`
  and moves `*code` past the escape, where the port returns the two as a
  pair (`(bool, &[u8])`). The outputs round gives both a statement
  (`src/equiv/truthout.rs`, "Status after the outputs round"); both are
  open.
* `json_append` takes an `mpv_node` (above). `json_append_str`,
  `json_write` and `json_write_pretty` take `char **dst`, a talloc C
  string that grows, which the port has as a `Vec<u8>` whose length it
  finds with `strlen`. No template relates such a string.
* `bstr_decode_hex` allocates its output, writes it through
  `struct bstr *out` only on success, and loops. The port returns
  `Option<Vec<u8>>`. The outputs round gives it a statement ("Status
  after the outputs round"); it is open, as no loop template of the
  allocation tier takes its loop.
* `stream/`'s `mp_icy_new` is proved ("A struct allocated under the
  parent", below). `mp_url_escape` allocates its result, loops, and
  takes `ok`, which may be NULL (`Option<&[u8]>`).
  `stream_read_complete` grows a buffer with `talloc_realloc_size` in a
  loop around `stream_read`, and returns `(bstr){NULL, 0}` on failure,
  where the port returns `None`. That result has a relation
  (`IsNullBstr`, "Status after the results that are NULL or related
  round"), and since the outputs round a frame states the allocation
  together with the outside world (`Rebuffered`, "Status after the
  outputs round"): the theorem is stated, and open.
  `mp_icy_add_header` and `mp_icy_process` reach
  `bstr_xappend_asprintf`, which has no theorem or contract (above).

### Other shapes

* `bstr_lower` takes its `bstr` by value and writes the bytes it points
  to. The port takes `&mut [u8]`. The generator sees no writable
  pointer, so the slice the port returns has no parameter to go back to.
  It loops, and the loop templates do not write.
* `lang_compare` is a `bsearch` comparator: `const void *lang` points
  into the static table `langmap`, which the port passes as an index.
  `stream/`'s `interrupt_cb` takes `void *ctx`, a `struct stream *`, and
  calls `mp_cancel_test` through the outside world. No template casts a
  `void *`.
* `stream/`'s `match_proto` returns a pointer into `url`, or NULL. The
  port returns `Option<usize>`, the offset. `Equiv.OrNull` with
  `MovedBy` states that result, but no result kind uses it yet, and the
  linker refuses the `mp_is_url` it calls ("Status after the results
  that are NULL or related round").
* `stream/`'s `free_stream` takes a stream that may be NULL, which the
  port has as `Option<Stream>`. It calls `s->close` through a pointer and
  `talloc_free`. It frees the stream and every block under it
  (`docs/research/struct-check/resize_check.c` prints it), so its
  theorem needs a frame in which those blocks die. The frame of a struct
  argument says that the call frees no block, and would make the
  statement false.
* The `open2` of `stream_concat.c`, `stream_env.c` and `stream_memory.c`
  take `const struct stream_open_args *`. The port takes
  `&mut StreamOpenArgs` for every backend's `open2`, so it returns the
  arguments, and the C side cannot write them. The port keeps `&mut`.
  The dispatcher `call_open2` passes the same arguments to all six
  backends, and three of them change them: `stream_concat.c` takes the
  sub-streams out of `special_arg` (the C's `const` does not reach what
  `special_arg` points to, and the concat stream takes over the
  sub-streams), and `stream_aes_ctr.c` and `stream_slice.c` pass them on
  to `stream_create_with_args` with another `url` (the C copies the
  struct, `args2 = *args`; the port cannot copy the sub-streams, so it
  swaps `url` in and back). A `&StreamOpenArgs` for the other three
  would only move them to the next blocker, the apartness of two struct
  pointers (as `stream_bstr_open2` below), and then to the frame below.
  A template that brought the struct back through the `const` pointer
  unchanged was tried and taken back (commit 605aac4): each statement it
  made was false. Each C side keeps blocks it allocates under the stream
  (its `priv` with `talloc_zero`, and copies of the data with
  `bstrdup`), and the frame of a struct given back says the call keeps
  no new block. `Rel_stream_open_args` also leaves out `special_arg`,
  which the memory and concat backends read, so the two sides may read
  different data under the same hypotheses. These need a relation for
  `special_arg` (a `bstr` for the memory backend, the list of
  sub-streams for concat) and a frame with the talloc allocations kept
  under the stream beside the struct's writes.
* `stream_bstr_open2` stops at apartness: no predicate says that two
  struct pointers, `s` given back and `args` read, are apart. After that
  it allocates `priv` under the stream (`talloc_zero`) and keeps it, so
  it needs the same frame with allocations, and it calls
  `ta_set_parent`, which has no contract.

## Allocation under a talloc parent

A C function that takes a talloc parent and returns what it allocates
under it now has a template and a tier. The port takes no parent: it
returns an owned value.

**What the theorem takes.** The generator knows the parent by its name,
`talloc_ctx` or `ta_parent`. The theorem binds it with no Rust argument,
and takes two hypotheses that other theorems do not:

* `TallocParent m p`: the parent is NULL or the start of a live talloc
  allocation. talloc accepts no other parent. The C model's
  `Talloc.block` makes any other pointer undefined, which agrees with
  anything anyway.
* Each byte argument is shorter than `allocBound`, 2^20 bytes (1 MiB).
  This is a limit of the C model, not of mpv: `Mem.alloc` refuses 2^26
  bytes or more as `unsupported`, which agrees with nothing. The
  functions proved allocate at most one byte more than an argument.

**What it claims.** The result relation, and `Grown m m' p` for the
memory after the call: every block that was there before is unchanged,
and every block the call added that is still live is a talloc allocation
whose parent is `p`'s block (no parent for NULL). So the call writes
nothing the caller had, frees its own locals, and freeing the parent
frees what it returned.

| C result | Rust result | Relation |
| --- | --- | --- |
| `char *` | `Vec<u8>` | `IsCStr`: the vector's bytes, then a NUL |
| `char *` | `Option<Vec<u8>>`, `Option<&[u8]>` | `OptCStr`: NULL for `None`, else the bytes and a NUL |
| `struct bstr` | `Vec<u8>` | `IsBstr`: `start` points to the vector's bytes, and `len` is its length |
| `struct s *` | the struct `S` | the struct's relation and its `Own`, as a struct argument has them |

**What it refuses.** A `struct mp_log *` parameter: the port drops the
logger, so nothing relates it. A C side that takes a parent and also
writes through a pointer or uses the outside world: no frame yet states
both what it writes and what it allocates, but for one talloc buffer
that grows (`TaGrown`, below).

**The tier.** `alloc` (`equiv_alloc` in `Equiv/Alloc.lean`, budget 4M
heartbeats) runs on these theorems only. It is tier 2 with one more step,
`sym_step_talloc`, for the runtime's `talloc_strndup`, `talloc_memdup`
and `ta_dbg_set_loc` (`lean/Achates/Talloc.lean`), and with the port's
`strndup` (`strndup_ok`) and `<[u8]>::to_vec` (`to_vec_u8`) as lemmas. At
each leaf it shows `Grown` in one pass over the pushes, writes and frees
that made the memory (`FrA`), then reads the result's block. It stops
stepping a leaf whose two sides have returned: a step tried there only
unfolds the result, and on `bstrdup` that used up the budget.

**In `stream/`.** The tier proves the port's copy of `bstrdup`, and
`misc/`'s theorem proves `bstrdup0` (transport). `bstrto0` is proved at
this tier too (15K heartbeats). `misc/`'s theorem takes `misc/`'s
statics (the empty string that the C side copies when `start` is NULL),
so the transport tier does not use it, and `stream/` calls its own copy
of `strndup`, `rmpv_stream.rmpv_misc.clib.strndup`, where `strndup_ok`
names `misc/`'s. `miscCopy` (`Equiv/MiscCopy.lean`) rewrites the copy to
the original, so the step applies.

`col_dup` (a `while` loop that counts the bytes above 31, then
`ta_xstrndup`) is proved at the loop tier (63K heartbeats): the loop
rule runs the count, then the allocation tier's steps run the rest
(`alloc_count` in `src/equiv/loops.rs`, `alloc_rest` in
`Equiv/AllocLoop.lean`). Its invariant: the memory is unchanged, the C
count is the port's index, and the index is at most the string's
length. The template takes one loop that counts a C string argument
from 0 by 1 with an `int`, reads one byte a turn and stores nothing, and
a port whose loop walks the slice with `clib::cstr_at`; it tells why it
does not take another loop. Four more stop for other reasons:
`mp_url_unescape` (`talloc_strdup` has no step yet, and its callee
`mp_url_unescape_inplace` has no theorem), and `normalize_url`,
`mp_file_url_to_filename` and `mp_file_get_path` (`simp` runs out of
steps on their unfolded callees, among them `mp_split_proto` and the
loops of `mp_url_escape` and `mp_url_unescape_inplace`, which have no
theorem).

**A struct allocated under the parent** (`Equiv/AllocStruct.lean`).
`stream/`'s `mp_icy_new` returns `talloc_zero(ta_parent, struct mp_icy)`,
and the port returns an `MpIcy` by value. The result relates by the
struct's relation and its `Own` in the memory after the call, beside
`Grown`. The tier steps `talloc_zero` (`run_ta_zalloc_size`) and reads
each member of the zeroed block (`zero_member`). A NULL pointer member
is apart from anything (`fieldApart_null`), and an empty vector is a
NULL `bstr`. `mp_icy_new` is proved at the allocation tier (3,465
heartbeats of 4M, 3.3 seconds). A struct the C side returns but does
not allocate under a parent has no template.

**A talloc buffer that grows** (`src/equiv/tabuf.rs`,
`Equiv/TaBuf.lean`). `bstr_xappend(talloc_ctx, bstr *s, bstr append)`
grows `s->start` with `talloc_realloc_size` when the bytes do not fit.
The port pushes onto a `Vec<u8>`. The theorem relates the struct to the
vector's bytes only (`TaBstr`):

* `start` is NULL with no bytes, or the start of a live talloc
  allocation that the C side may write, whose first bytes are the
  vector's;
* `len` is the number of bytes;
* the struct is in another block than the buffer.

The allocation's size is the C buffer's capacity. The port has no value
for it, so the relation does not name it. After the call, `TaGrown m m'
s q` holds. Every block but the buffer's is as it was, except for the
struct's 16 bytes and, where the buffer was a block's parent, that
parent: talloc moves the children with the allocation. What the call
added and kept is talloc's. The buffer after the call holds the port's
vector, fits its length as below (`TaFits`), and is the buffer before
or a block the call made (`TaFresh`): what a next call on the same
struct assumes. The hypotheses:

* `TaFits`: the buffer's allocation holds at most 2^20 bytes or twice
  the vector's length and one byte, whichever is more. `resize_append`
  keeps that bound, so the result says it again of the buffer after
  the call ("Status after the growth round": it replaced `TaSmall`, an
  allocation under 2^20 bytes, which no result gave back).
* `TaApart`: the bytes appended are in another block than the struct
  and its buffer, as Rust's borrow rules make a `&mut Vec<u8>` and a
  `&[u8]`.
* `TaRoom` of the vector given, and of the vector the port gives back,
  with the port's call returning: each holds fewer than 2^21 bytes. A C
  loop may append any number of times; with this and `TaFits`, every
  size the buffer grows to is below 2^22 bytes, under the C model's
  limit of 2^26. Without it, `add_indent`'s statement was false: with
  an `indent` of 2^25 or more the C model must allocate 2^26 bytes,
  which it refuses, while the port returns the vector.
* `NotStatic`, where the C side reads static objects: the `struct bstr`
  is not one of them. The growth writes its 16 bytes, and a caller's
  later steps read the static objects as `Statics.init` left them.

The runtime's models give `talloc_get_size` and `talloc_realloc_size`
as lemmas (`run_ta_get_size_null`, `run_ta_get_size_obj`,
`run_ta_realloc_null`, `run_ta_realloc_obj`), so no contract is needed.
A moved allocation is `regrown`: the old block dead, its children
reparented, and a new block with its bytes, parent and destructor.

`docs/research/tabuf-check/xappend_check.c` runs mpv's `bstr_xappend`
with mpv's talloc on 11 cases: a NULL buffer, buffers with room, and
five that grow, three of which move. In each, `TaBstr` and `TaGrown`
hold. Every other allocation keeps its liveness, size, parent and
bytes, and a child of the buffer follows it. The allocator is called at
most once (a malloc for NULL, a realloc to grow) and never frees. A
buffer that grows keeps its parent, whatever `talloc_ctx` is, as the
model's `ta_realloc_size` does. With the struct templates' frame planted
(`UnchangedIn`: no block the call makes stays live), the 7 cases that
allocate differ. `TaGrown` is the kind of claim that the 22 `stream/`
theorems false as stated need ("Why each open theorem is open"): the
call may make talloc blocks and kill the one it replaces. For
`stream_resize_buffer` the struct is the stream, not a 16-byte `bstr`,
and the buffer is its member `buffer`.

No contract was added. `TallocParent`, `allocBound`, `TaFits`,
`TaApart` and `NotStatic` are about the arguments, `TaRoom` about the
vector given and what the port returns for it, and the talloc functions
are the runtime's own models.
`bstr_xappend` is proved at the allocation tier, with the steps of
`Equiv/TaGrow.lean` ("Status after the appends round").

## stream/, and theorems about a struct in memory

`make equiv-stream` runs the same generator on mpv's `stream/`
(`pilot/stream`) and its port (`rmpv_stream`) in the same bridge project.
The names it needs (roots, libraries, namespace) come from the selection.
A `stream/` theorem about a function `misc/` already proved (the port's
copy of `bstr_cut`) is proved by that theorem (the transport tier).

| `stream/` | Functions |
| --- | ---: |
| C functions (selection, the functions beside it and header helpers) | 154 |
| paired with a Rust function | 147 |
| theorems generated | 102 |
| proved | 63 |
| open: the struct tier does not close it (below) | 1 |
| open: it takes the outside world, and the struct tier does not close it ("The outside world"): 18 are false as stated ("Why each open theorem is open"), `stream_lavf.c`'s `fill_buffer` stops at its call of the world since the reads round ("Status after the reads round"), and `check_stream_network` reaches a loop, which no template is tried on when a callee has a contract. `stream_drop_buffers` and `stream_rebase_position`, which stopped at the struct tier since the ring round, are proved since the second ring round ("Status after the second ring round") | 26 |
| open: out of heartbeats at the struct tier (`stream_resize_buffer`), or past 3 GB there since the reads round (`stream_read_unbuffered`) | 2 |
| open: an allocation beside the outside world, and a `simp` of the struct tier passes its cap of steps (`stream_read_complete`, "Status after the outputs round") | 1 |
| open: a C loop no template fits (`mp_url_unescape_inplace`) | 1 |
| open: allocation, and the C side or a callee loops, and no loop template of the allocation tier fits (`mp_url_unescape`, and the copy of `bstr_decode_hex`, stated since the outputs round, as `misc/`'s own; "Status after the statics round") | 2 |
| open: allocation, and the C side loops, and the loop templates take no callee given its emitted definition or a contract (`normalize_url`, `mp_file_get_path` and `mp_file_url_to_filename`, which call `mp_split_proto`; the copies of `bstr_sanitize_utf8_latin1` and `mp_append_utf8_bstr`, which take `av_log2`'s contract; "Status after the statics round") | 5 |
| open: tier 2 stops at an `alloca`, and no loop template is tried, as its callees `mp_is_url` and `bstr_split_tok` loop (the copy of `mp_split_proto`; "Status after the statics round") | 1 |
| no template yet: another shape (`cookies.c`'s `parse_line`, the `open2` of `stream_concat.c`, `stream_env.c` and `stream_memory.c`, `free_stream`, `mp_url_escape`, `header_to_utf8`, and the copies of `resize_append` and `mp_iconv_to_utf8`; "Status after the opens round"; `stream_bstr_open2` has a template since the open2 round) | 9 |
| not generated: the C side is not emitted | 1 |
| not generated: a callee has neither a definition nor a contract | 19 |
| not generated: a callee left a parameter has no contract (the theorem that would state it has no template) | 13 |
| not generated: `vsnprintf`'s contract names the port's `cprintf::vsnprintf`, which `stream/`'s translation does not have (`mp_icy_add_header`, `mp_icy_process`) | 2 |
| not generated: the port logs through the world, which the Rust side does not take (the copy of `mp_charset_guess`) | 1 |
| not matched: no function of that name in the Aeneas output | 7 |

The locals round proves none more. Its search, after the merges of
main at the opens round and of the reads round, tried all 101 theorems
again: the 60 proved before are proved again, and each open one stops
where the last search that tried it stopped it, the reads round's or,
for the theorems that round did not state, main's. The copy of
`mp_append_utf8_bstr` stops at its first store, as `misc/`'s did then
("Status after the locals round").

The opens round states and proves 2 more (58 of 99 before):
`match_proto`, a pointer moved from a C string argument or NULL, at the
loop tier, and `interrupt_cb`, a `void *` the port types as `&Stream`,
at the struct tier ("Status after the opens round").

The statics round emits the `misc/` functions that `stream/` calls and
that read `misc/`'s static objects beside `stream/` ("Status after the
statics round"). It
made 26 more theorems, one of them, the copy of `bstr_decode_hex`, by
the outputs round's template, and proved 19 more (39 of 73 after the
outputs round, 39 of 72 before it): 14 copies by `misc/`'s theorems
(transport), 4 at the loop tier, and `bstr_xappend` at the allocation
tier. The 21 rows refused before for `misc/`'s static objects each give
their own blocker now.

The reads round proved none more. The outputs round made one more
theorem (72 before), `stream_read_complete`, and proved none more.

The callers round proved 1 more (38 before): `bstr_getline`, at the
loop tier, with `misc/`'s theorem of `bstr_splitchar` as its step
("Status after the callers round").

The round of results that are NULL or related made 3 fewer theorems
(75 before), and proved none more: `normalize_url`, `mp_file_get_path`
and `mp_file_url_to_filename` are no longer generated, as the `misc/`
definition they would link reads misc's static objects ("Status after
the results that are NULL or related round").

The buffers round made one more theorem and proved it (37 of 74
before): `mp_icy_new`, at the allocation tier ("A struct allocated
under the parent"). The chain round proved 2 more (35 before): the
`get_size` of `stream_slice.c` and `stream_aes_ctr.c`, by induction
over the chain of streams that wrap one another, which also frees
`stream_get_size` of their contracts ("A stream that wraps another").
Every other theorem ends as before, and each of the 37 open ones has
its reason below. The
search of the 72 theorems before the bstr-pointer merge took 93 minutes
from an empty cache with one Lean process, on a machine shared with
another worktree's Lean processes; after the merge, 72 of the 74 came
from the cache.

The bstr-pointer round beside it made 2 more theorems (72 before) and
proved 1 more (34 before): `bstr_eatstart0`, by `misc/`'s theorem.
`bstr_getline` stops at tier 2, at the C side's `memchr`.

The loops round proved 2 more (32 before): `col_dup` at the loop tier and
`bstrto0` at the allocation tier ("Allocation under a talloc parent").
The search of 72 took 64 minutes from an empty cache with one Lean
process.

The round before proved 2 more (30 before): `stream_get_size` and
`stream_file.c`'s `get_size` ("Calls through a function pointer",
"Locals handed to the world"). The search of 72 took 59 minutes from an
empty cache with one Lean process.

Before that, the allocation tier made 8 more theorems (64 before) and proved 2 more
(28 before): `bstrdup` at that tier, and `bstrdup0` by `misc/`'s
theorem. Of the 11 functions that had no template for allocation, 3
still have none, for another reason: `mp_icy_new` gives back a struct
that the port returns by value, `mp_url_escape` takes a C string that
may be NULL (`ok`), which the port takes as an `Option<&[u8]>`, and
`stream_read_complete` gives back a `struct bstr` that the port returns
as an `Option<Vec<u8>>`. The other 64 theorems end as they did before.
The search of 72 took 57 minutes from an empty cache with one Lean
process, most of it in the struct tier's failures.

Earlier these were 40 theorems generated, 52 functions
with a callee that has neither a definition nor a contract, and 8 with a
callee in a cycle without a contract. Three changes made 24 more
theorems. `mp_round_next_power_of_2` is emitted: of the 20 functions it
blocked, 19 get a theorem and `stream_read_complete` has no template
(allocation). A call through a pointer now reaches
only functions of a compatible C type, so `priv_destructor` of
`stream_aes_ctr.c` (a talloc destructor) is no longer a candidate of the
`close` callbacks, and three `s_close` get a theorem (`free_stream`
gets no template: the port takes an `Option<Stream>`). And the outside world has contracts for
`fstatfs`, `poll`, `mp_cancel_get_fd` and `mp_cancel_wait`
(`check_stream_network`, `stream_file.c`'s `fill_buffer`). None of the 24
is proved: 22 stop at the struct tier, which has no step yet for what
they do with `struct stream` and the world. The empty reason "no
invariant template fits the C loop: " is gone: a struct theorem whose C
side reaches a loop now reports the struct tier's own failure, and one
the loop templates cannot take says why.

The last two "not generated" rows were 85 functions whose C side takes
callees as parameters, before the generator gave such callees values
("Callees taken as parameters", below). The port now reaches the world
outside `stream/` through a trait, and the C side's callees of that world
get contracts ("The outside world"): that made 8 more theorems (32
before), and the Rust side of every paired function free of axioms.

Proved: `hex2dec` (enum tier), `check_origin` and `combine_origin` (tier
1), `bstr0`, `bstr_cut`, `bstr_startswith`, `bstr_startswith0`,
`bstr_equals`, `bstr_equals0`, `bstrcasecmp0`, `bstrdup0` and
`bstr_eatstart0` (transport), `bstrdup` and `bstrto0` (allocation
tier), `col_dup` (loop tier, a loop before an allocation), and
`stream_tell`, `bs_seek`, `open_s`, `mp_icy_active`, `mp_icy_reset`,
`bs_get_size`, `stream_concat.c`'s `get_size`, `bs_fill_buffer` (a copy
into the caller's buffer, "Copies"), and the four functions that
set a member of the struct they give back, `s_open` (edl),
`stream_avdevice.c`'s `open_f`, `mf_stream_open` and `open_mpv` (struct
tier), and, with
a contract with the outside world each, the `seek`, `write_buffer`,
`s_close` and `get_size` of `stream_file.c` and the `seek`, `get_size`
and `close_f` of `stream_lavf.c` (struct tier), and the dispatcher
`stream_get_size` and the `get_size` of `stream_slice.c` and
`stream_aes_ctr.c`, by induction over the chain of streams that wrap one
another, through the theorems of the `get_size` the other backends run
(chain tier, "Calls through a function pointer", "A stream that wraps
another"). Every proof has only Lean's three axioms.

**Why each open theorem is open.** Each of the 38 open theorems is in
one row below, but the three the args round stated
(`stream_memory_open2`, `stream_env_open2`, `parse_slice_range`), which
are in "Status after the args round". 18 of them are false as stated. Before the ring round
("Status after the ring round") 22 were: the C call can make a block
or free one, and every struct template
claimed that it does not (`UnchangedIn`: each
block of the memory before the call keeps its liveness, and each block
the call makes is dead again).
`docs/research/struct-check/resize_check.c` runs mpv's code for this:
`stream_drop_buffers` and `stream_read_partial` on a stream whose 16-byte
buffer is smaller than its `requested_buffer_size` (4096) give the stream
a new buffer of 4096 bytes under it and free the old one, and
`free_stream` frees the stream it is given. No relation ties
`requested_buffer_size` to the buffer's size, so the hypotheses admit
such streams. mpv makes the other kind itself: a peek of 10,000 bytes
grows a 4096-byte buffer to 16,384, and `stream_drop_buffers` then
shrinks it into a new block.

| Theorems | Why open |
| --- | --- |
| `stream_resize_buffer` | It allocates the new buffer under the stream and frees the old one. Since the ring round it is stated with `Rebuffered` and `RingField`, and it holds on every case `ring_frame_check.c` runs. Until the reads round it was false as stated: `MP_DBG` reads `s->log`, which nothing related; it takes `h_s_log` now. The struct tier does not close it yet: its paths that fail an `assert` need a step for `__assert_fail`, and past the asserts it runs `ring_copy` inline with any keep ("Status after the second ring round"). `stream_drop_buffers` and `stream_rebase_position`, stated the same way, are proved since the second ring round |
| `stream_read_more`, `stream_peek`, `stream_read_peek`, `stream_skip_read`, `stream_read_partial`, `stream_read`, `stream_read_char_fallback`, `stream_skip_bom`, `stream_seek`, `stream_seek_skip` | False as stated: each reaches `stream_read_more`, which hands the backend's `fill_buffer` ring bytes that are undefined in C after a resize, where each backend's contract takes defined bytes (the world's `read` and `avio_read_partial` no longer do, since the reads round), and a stream whose ring the port has taken out, where each backend's contract takes `Rel_stream`. Since the read and seek round they take `names` for `s->cancel` and `Backends_stream_fill_buffer`, and since the reads round `h_s_log` ("Status after the read and seek round", reasons 3 and 8; "Status after the reads round") |
| `stream_seek_unbuffered` | Until the read and seek round false as stated: on a failed seek it calls `mp_cancel_test(s->cancel)`, and nothing gave `names` for `s->cancel`. It takes `h_s_cancel` now. Until the reads round also false for `MP_ERR`'s read of `s->log`; it takes `h_s_log` now. On success it calls `stream_drop_buffers`, so it waits on that theorem's steps. In the reads round's search its try passes 3 GB and is stopped (415 s): its file proves 9 callee theorems again before its own ("Status after the reads round") |
| the `seek` of `stream_slice.c` and `stream_aes_ctr.c`, `stream_slice.c`'s `fill_buffer` | False as stated: they call `stream_seek` or `stream_read_partial` on the inner stream, and nothing in their statements relates the inner stream (only the chain does, for `get_size`, "A stream that wraps another") |
| the `s_close` of `stream_slice.c`, `stream_aes_ctr.c` and `stream_concat.c` | False as stated: `free_stream` frees the inner streams. For an inner stream of `stream_aes_ctr.c`, the free reaches the record's destructor, which the C model does not run (`unsupported`) |
| `stream_concat.c`'s `fill_buffer` and `seek` | False as stated: the same, on its sub-streams, and its `streams` array (`struct stream **` against `Vec Stream`) has no relation. Since the read and seek round the try of its `fill_buffer` passes 3 GB (299 s) and is stopped ("Status after the read and seek round") |
| `stream_read_unbuffered` | It takes the `fill_buffer` of the three wrapping backends as their own theorems state, and those are false (above). The `fill_buffer` of `stream_file.c` and `stream_lavf.c` are open, so it unfolds them. It ran out of heartbeats (583 s in the read and seek round's search, 507 s before). Since that round it takes `names` for `s->cancel` (`h_s_cancel`), and since the reads round `h_s_log`, as `stream_file.c`'s `fill_buffer` logs. In the reads round's search its try passes 3 GB and is stopped (428 s), as `stream_seek_unbuffered`'s does ("Status after the reads round") |
| `stream_write_buffer` | It calls `s->write_buffer` in a loop until the backend has taken all of `len`, and the struct tier has no loop rule. It also takes `stream_lavf.c`'s `write_buffer` as that function's own theorem would state, and that theorem cannot be generated: `avio_write` and `avio_flush` have no contract |
| `stream_cb.c`'s `fill_buffer` | The client's `read_fn` writes the caller's buffer: the carry `stream_lavf.c`'s needs, and premises for the prefix of the buffer the port hands the world ("Status after the indirect round"). Its `seek`, `get_size` and `s_close` are proved: a call through a pointer the selection does not know calls a class of its C type, and the theorem takes the client's callbacks' contracts |
| `ring_copy` | True on the rings `ring_copy_check.c` runs. The tier's first `simp` passes `simp`'s cap of 100,000 steps on its goal, so the C side never reads a member (goals left at 3.95M heartbeats). With every join point kept, or the cap raised, the C side's steps reach both copies and bound them, but the port's side then passes 2.9 GB before the second copy: refuting the branches of the port's checks, and the port's terms after its first `copy_from_slice` (`docs/equiv-handoff.md`). In the read and seek round's search its try passed 3 GB after 143 s and was stopped. In the reads round it passes 3 GB inside one `bv_close`, on the false branch where the lengths of the second `copy_from_slice` differ, after 46 of its 58 refutations of a split's branch refuted nothing ("Status after the reads round") |
| `stream_lavf.c`'s `fill_buffer` | `avio_read_partial` writes into the caller's buffer. Since the reads round its contract takes the `size` bytes at the pointer writable (`Writable`), and the statement gives the buffer only as a `Region`, which says that the bytes are live and hold the port's, not that they may be written. So the tier stops at the call (goals left at 69,446 heartbeats, 8 s; "Status after the reads round"). Past the call, the facts about the stream must be carried across it, from `Apart_stream`, one lemma for each form the tier keeps; without them the tier ran out of heartbeats before the reads round (4M, 290 s) |
| `stream_file.c`'s `fill_buffer` | A retry loop around `read`, which writes into the caller's buffer: the struct tier has no loop rule, and the call needs the same carry as `stream_lavf.c`'s. Since the reads round `read`'s contract also takes the bytes writable, as `avio_read_partial`'s does |
| `stream_read_complete` | Stated since the outputs round. Its loop grows `buf` with `talloc_realloc_size` and calls `stream_read` on the rest of it, and no loop template of the struct tier also allocates. `stream_read`'s theorem, its step, is open (the read and seek family, above). The struct tier's script stops where a `simp` passes its cap of steps ("Status after the outputs round") |
| `check_stream_network` | After `fstatfs`, a loop over a table of file system types; the loop templates take no callee with a contract |
| `mp_url_unescape_inplace` | A C loop that writes the string in place, which no loop template takes |
| `mp_url_unescape` | Allocation under a talloc parent, and the C side or a callee loops in a way no loop template of the allocation tier takes, or a callee has no theorem ("Open, and why", above). `normalize_url`, `mp_file_url_to_filename` and `mp_file_get_path` were in this row until they were no longer generated ("Status after the results that are NULL or related round"); the statics round made them again (next row) |
| `normalize_url`, `mp_file_get_path`, `mp_file_url_to_filename`, and the copies of `bstr_sanitize_utf8_latin1` and `mp_split_proto` | Stated since the statics round, which emits beside `stream/` the `misc/` functions it calls that read `misc/`'s static objects ("Status after the statics round"). The first three call `mp_split_proto`. Its copy takes `misc/`'s `bstr_split_tok` as linked; since the misc3 round the linked path takes it, and it stops at the call of `bstr_split_tok`, a callee with a loop that the linked leaf's `call_step` refuses ("Status after the misc3 round"). The copy of `bstr_sanitize_utf8_latin1` stops where `misc/`'s own theorem stops ("Status after the misc3 round", "Open, and why"). The copies of `bstr_decode_hex` and `mp_append_utf8_bstr` are proved since the misc3 round |

The four that set a member (`s_open` sets `s->demuxer = "edl"`) are
proved with four additions. The members' strings and buffers lie outside
the struct (`Own_stream`, "What the members point to" below), so the
writes leave them as they were. The literal a member now points to is in
a block `Statics.init` makes read-only, so no write reaches it, and its
bytes are what `init` stores; `eff_run` follows `stream_h.c`'s
initialiser through the integer operation it lifts into `M`
(`Eff.lift`). The port's copy of a literal, `<[u8]>::to_vec`, is the same
bytes (`to_vec_u8`). And the port's constants on one line
(`@[global_simps, irreducible] def stream_h.STREAM_OK : Std.I32 :=
1#i32`) are now in the unfold list, so `STREAM_OK` is 1 there as in C.
With that, the `avio_seek` contract names `SEEK_SET` by its value, 0, as
the port's call reaches it unfolded; `mp_cancel_wait`'s already gave
`RETRY_TIMEOUT` as 200.

`misc/` now has 43 theorems, 38 proved. `mp_path_strip_trailing_separator`
(a C string changed in place, from the full port) is open for the same
reason as `mp_url_unescape_inplace`: no tier writes yet. The other 6 new
ones take `strncasecmp` as a parameter and assume its contract
("Callees taken as parameters"); `bstrcasecmp` and `bstrcasecmp0` are
proved. `mp_rand_next` takes a `struct mp_rand_state` whose
only member is an array, which the relations do not cover, so it gets no
theorem.

**The relation.** For each struct a paired function takes by pointer, the
generator writes `Rel_<tag>` (`equiv/stream/StreamEquiv/Structs.lean`)
from clang's layout of the C struct and the Aeneas definition of the Rust
struct, with nothing written by hand. It is a conjunction of one fact per
member, each saying what the C side reads at the member's place (the
predicates are in `equiv/Equiv/Struct.lean`):

| C member | Rust field | Fact |
| --- | --- | --- |
| integer | the same `Std` integer | `FieldIs`: the load at the member's offset gives the field's bits |
| `_Bool` bit-field | `Bool` | `BitsAre`: the bits clang gives it hold 0 or 1 |
| `char *` | `Vec U8`, `Option (Vec U8)` | `CStrField`, `OptCStrField`: a C string of the vector's bytes, or NULL for `none` |
| `unsigned char *` | `Vec U8` | `BytesField`: the pointer is to the first byte of a block that holds the vector's bytes, all written, and nothing else |
| `unsigned char *` that `src/equiv/ring.rs` names a ring (`stream.buffer`) | `Vec U8` | `RingField`: the pointer is to the first byte of a talloc block with no destructor and no children. The block is as long as the vector, which is `buffer_mask + 1` bytes long, a power of 2 and at most 512 MiB, and its bytes before `buf_end` are the vector's ("Status after the ring round", "Status after the read and seek round") |
| `struct bstr` | `Vec U8` | `BstrField`: `len` is the vector's length and `start` points to its bytes (`Region`), or is NULL when the vector is empty, as `talloc_zero` leaves a struct's `bstr` members (`BstrAt`) |
| function pointer | a `*Fn` enum of the port | `FieldIs` of the C function the variant stands for: the C function paired with the Rust function the port's dispatcher calls for it, NULL for `Null` |

`BytesField` takes the whole block because the port holds the buffer as a
vector of its length: an index past it panics in Rust, and the same access
is out of the block, so undefined, in C.

`Rel_stream` relates 35 of `struct stream`'s 40 members. It leaves out
`info`, `priv` (`void *` against the port's `Priv` enum of backend
states), and `log`, `global` and `cancel`. Its doc lists them; a theorem
holds whatever the C side keeps there.

**Backends.** `priv` is related for one backend at a time, outside
`Rel_stream`. Each backend's file defines its own `struct priv`, and the
port keeps that state as the argument of one variant of `backend.Priv`: a
struct named after the file (`stream_bstr.Priv` for `stream_bstr.c`). For
each such pair the generator writes `Rel_priv_<file>`, member by member as
above, and `Backend_<file> m s v`: the stream's `priv` (byte 80) points to
a record that `Rel_priv_<file>` relates to some `w`, and the port's
`priv_` is that variant holding `w`. A theorem takes `Backend_<file>` as a
hypothesis when its Rust function is in that file's module and matches on
`priv_`. It then claims nothing for a stream that another backend runs.
That is the only way mpv calls these functions: the file's open function
installs them in the stream together with its own `priv`.
`Rel_priv_stream_bstr` relates `data`; `Rel_priv_stream_concat` relates
`size` and `cur`, and leaves out `streams` (an array of pointers to
streams against `Vec Stream`) and `num_streams` (the port uses the
vector's length). `stream_cb.c`'s record holds an `mpv_stream_cb_info`
and a cancel handle: `Backend_stream_cb cbs m s v` relates the info to
the client's callbacks the theorem takes (`cbs`, "Status after the
indirect round"), and leaves the cancel handle out.

**Handles.** In the port, `log` is a structure and `global`, `cancel`
(and, inside `priv`, `StreamCbInfo` and `AvioContext`) are handles, a
structure with an `id` where the C has a pointer. The relation leaves them
out: an `id` has no meaning as a C address. Where a contract with the
outside world needs one, the world's `names` relate the pointer and the
handle ("The outside world"): `Backend_stream_lavf` does so for
`stream_lavf.c`'s `priv`. Nothing relates `cancel` yet, which the
contract of `stream_read_unbuffered`'s `mp_cancel_test` call needs.

**What the members point to.** Beside `Apart_<tag>`, the generator
writes `Own_<tag> m p v` for a struct whose members point to memory: no
string or buffer a member points to shares a byte with the struct's own
bytes (a `FieldApart` fact for each such member, against the struct at
`p`). A theorem whose Rust function gives the struct back takes it as a
hypothesis (`h_<arg>_own`), as Rust keeps a member's bytes in an
allocation of their own. With it, after the C side writes a member
(`s->demuxer = "edl"`), the struct tier shows that the other members'
strings and buffers are unchanged (`own_close`, `equiv/Equiv/StructFrame.lean`).
A string literal that the written member now points to still holds its
bytes: `Statics.init` leaves a literal's block read-only, and a write
the C side completes never reaches a read-only block (`static_close`).
A contract that a callee's theorem gives inherits the hypothesis.

**The templates.** `UnchangedIn m m' rs` says what the C call may change:
every block keeps its size, liveness and kind, every byte outside the
regions `rs` (a pointer and a length each) is unchanged, and the blocks the
call made are dead again.

| Shape | Theorem |
| --- | --- |
| The function only reads the struct (`stream_tell`) | If the struct at `s` is related to `v` and the other arguments are equal, the C result `r` and the Rust result `y` agree (`y = i64 r`), and the memory is unchanged |
| The Rust side returns the struct with its result (`bs_seek`, `open_s`) | The same, except that the memory may differ in the struct's bytes (`UnchangedIn m m' [(s, 224)]`), and the struct the port returns is related to the C struct after the call. Hypothesis: no string or buffer a member points to shares a byte with the struct (`Own_<tag>`, below) |
| A buffer: `void *dst` against `&mut [u8]` (`ring_copy`, the `fill_buffer` backends) | Hypotheses: `dst` holds the slice's bytes (`Region m dst s_dst`), the C length argument is at least 0 and at most the slice's length (`h_dst_room`; a negative `int` length becomes a huge `size_t` count on the C side, so `bs_fill_buffer` would copy past the slice, see `docs/research/struct-check/bs_fill_buffer_check.c`), and the buffer shares no byte with the struct or any region its members point to (`Apart_<tag>`, what Rust's `&mut` gives). Claims: the C call writes nowhere but the slice's bytes (`UnchangedIn m m' [(dst, s_dst.length)]`), the results agree, and `dst` then holds the bytes of the slice Rust gives back |
| A C string changed in place (`mp_url_unescape_inplace`, `mp_path_strip_trailing_separator`) | The C call writes nowhere but the string and its NUL, and the string then holds the bytes Rust gives back, with a NUL |

What they do not claim: anything about a member the relation leaves out
(the C function may read or write it); anything about a struct whose
buffer has bytes never written (`BytesField` needs every byte written, so
the hypothesis is false there); anything for a C length argument longer
than the slice (the hypothesis excludes it: C could then write past the
slice inside the same block, where Rust panics); anything about a
client's callbacks but what their contracts say (`readFn`, `seekFn`,
`sizeFn`, `closeFn`, "Status after the
indirect round"). A function that takes
the outside world has the same shapes; its theorem holds for every world,
and takes a contract for each callee of the world it reaches ("The
outside world").

**Writes.** The struct tier follows the C side's stores. A store, an
addition to a pointer, a read and a `memcpy` each become an `if`: defined,
with the memory after it, or undefined (`Equiv/Write.lean`). A read after
a write gives the written value at the same place and the old value
elsewhere. At the end the tier shows that each write falls inside a region
the claim lets the call change (`UnchangedIn`), and proves the relation of
the struct after the call from the values written. `mp_icy_reset` is
proved this way. Its theorem says: if `i` points to an `mp_icy` related to
`v_i`, the C call writes only the struct's 4168 bytes, and the struct is
then related to what the port gives back (`metaint` and `data_read` 0,
`headers` and `packet` empty, `dirty` false). An emptied `bstr` keeps its
`start`, NULL or not, and `len` becomes 0 (`bstr_nil`). It says nothing
about the members `Rel_mp_icy` leaves out: `state`, `meta_pending` and
`meta_pos` (both sides reset them, but the relation does not compare
them) and `meta_buf` (an array; neither side touches it).

**Copies.** A local the C side makes is a block pushed at the end of the
caller's memory and ended at the return (`Equiv/Copy.lean`). A step on one
of the caller's blocks gives what it gave before the push or the end
(`run_load_push`, `run_add_kill`, ...), so the member reads the relation
gives keep serving. A `struct` copied whole into the local (`loadAgg`,
then `storeAgg`) is read back as its source. A `memcpy` is defined or
`ub`; where it is defined, its count is bounded by the regions the claim
names (`write_bounds`). The port's `index_mut` and `copy_from_slice` come
apart into their bounds checks, and the buffer then holds the copied bytes
(`region_wr_copy`). At the end, `UnchangedIn` holds through the blocks
made and ended (`UnchangedExcept`). Arithmetic between the C side's `int`
or `size_t` and the port's `usize` is decided at both widths a `usize` can
have (`width_cases`: `numBits` is 32 or 64, and each slice is shorter than
`2 ^ numBits`); no theorem fixes the width. `NULL + i` is undefined in C17
even for `i = 0`, so where a `bstr` has no bytes and a NULL `start`,
`bs_fill_buffer`'s `data.start + s->pos` is undefined and its theorem says
nothing there. `bs_fill_buffer` is proved with these steps (1,975,227 of 4M
heartbeats, 107 s). `ring_copy` is not: the tier's first `simp` stops at
its step cap, and past it the port side runs out of memory after the
first of its two `copy_from_slice` calls.
`docs/equiv-handoff.md` says where they go and what is next.

**Join points.** A C function that assigns a variable under an `if` and
goes on after it is, in the C model, a `do` block with a join point: `let
jp := fun x => <the rest>`, called at the end of each branch. `simp` would
copy the rest into both branches, 2^n copies for n such `if`s in a row,
before the first one is split. The struct tier keeps each join point
whose code branches as `JP v k`, makes it a local definition once the C
side reaches it, and runs its code in each branch that calls it
(`c_jp_hide`, `c_jp_open`, `c_jp_close`). A join point whose code does
not branch is copied, which costs less, but makes `ring_copy`'s goal too
big for `simp`'s step cap.

**Checked against the compiled C.** `docs/research/struct-check/stream_layout.c`,
built with mpv's flags, prints the offset of 26 members and the bit of
each of the 10 bit-fields: they are the places `Rel_stream` reads (23 of
the offsets and all 10 bits), and the size is 224. `stream_tell` on two concrete structs
gives 993 (`pos` 1000, `buf_cur` 3, `buf_end` 10) and -3999999995 (`pos`
5, `buf_end` 4000000000) in the compiled C and in the C model run on the
same bytes. `bs_seek` and `open_s` are `return 1` in both languages.
`docs/research/struct-check/mp_icy_reset_check.c` runs mpv's
`mp_icy_reset` on a struct of set bytes between canaries: it writes inside
the struct only, and the members `Rel_mp_icy` relates (at bytes 0, 8,
4128, 4144 and 4160 of 4168) then hold 0, 0, two empty `bstr`s with their
`start` kept, and false, as the port gives back. On a zeroed struct, as
`mp_icy_new` leaves it, both `start`s stay NULL.
`docs/research/struct-check/backend_check.c` runs mpv's `bs_get_size` and
`stream_concat.c`'s `get_size` on concrete streams: they read `priv` at
byte 80, `data.len` at byte 8 of the bstr backend's record and `size` at
byte 16 of the concat backend's (the places the two relations read), and
give 5 for the data `hello` and 4000000000 for that `size`, as the port
does.
`docs/research/struct-check/ring_copy_check.c` runs mpv's `ring_copy` on
five rings (a wrap-around, a clip to the buffered bytes, a position before
`buf_start`, an empty request, a position at `buf_end`), with canaries
around a 10-byte `dst`: it writes only inside `dst`, leaves the struct and
the ring as they were, and gives the results and bytes rmpv's `ring_copy`
gives on the same rings.

### Callees taken as parameters

Achates emits each C file as a Lean module. A call is a direct call when
the caller's module can import the callee's. Otherwise the callee is an
instance binder `[Ext.<name>]`, a class of `<Root>/Externals.lean` with
one method `call`, and every caller of the caller takes the binder too.
This happens for four reasons in `stream/`:

| Reason | Example |
| --- | --- |
| A struct's function pointer: each function the pointer may hold is a binder | `stream_read_unbuffered` takes the 7 `fill_buffer` and `write_buffer` functions of the backends |
| A function of a later file, or a recursion across files | the `get_size` of `stream_aes_ctr.c` and of `stream_slice.c` call `stream_get_size`, which calls them back through `s->get_size` |
| A function of `misc/`, which `pilot/misc` emits | `bstr_equals` calls `bstrcmp` |
| A function of libc or FFmpeg, or of mpv outside both selections | `fstat`, `avio_read_partial`, `mp_msg` |

A fifth: a call through a pointer to a function the selection does not
define, a client's callback, calls a class named after the pointer's C
type (`[Ext.«long(*)(void*,long)»]`, "Status after the
indirect round"). Its value is a
variable: with the contract of the client's function where the theorem
takes the client's callbacks (`cbs`), and with none where the theorem's
hypotheses rule the call out (a dispatcher, whose backends' maps name
only the selection's functions). A class that only the arm for one of
the selection's functions needs (`av_free`, through `priv_destructor`)
is a variable with no contract where the pointer is the client's.

The generator (`src/equiv/links.rs`) gives each binder a value in the
theorem:

* **The callee's emitted definition**, at the caller's fuel:
  `@F _ ⟨G fuel⟩ fuel args`. `_` stands for a binder the theorem keeps
  (`Adjacency`, or the variable of a contract). The callee's own binders
  get values in turn. Nothing is assumed about such a callee. A callee
  that takes itself as a parameter (through the binders of its own
  callees) gets no definition: the value would never end.
* **A variable with a contract**: a hypothesis `contract_<name>` of the
  theorem that relates the variable to the callee's Rust counterpart. For
  a libc function the port models, the contract is written by hand in
  `equiv/Equiv/Contracts.lean`. For a function of the selection, the
  contract is the statement of the callee's own theorem, with the call of
  the variable as its C side.
* **Neither**: no theorem. The row names the callee.

Each theorem's documentation lists the callees given their definitions
and every contract it assumes, in words. `results.json` has them per row
(`linked`, `contracts`), and `summary.txt` ends each such row with
`assumes …`.

**Proofs.** A theorem whose callees get their definitions, about a
function that the first selection proved (the port's copy of a `misc/`
function), is proved by that theorem (`Equiv.equal_c_congr`): the two C
sides are equal by unfolding, and a contract's Rust function is the first
selection's. A theorem that assumes a libc contract is proved like one that
calls a function with a theorem: the contract, unfolded, is the hypothesis
that `call_step` takes, and the contract's conditions on the arguments are
goals of their own (`contract_arg`). A callee's theorem that assumes
contracts is a step of its caller's proof like any other.

**The contract of `strncasecmp`** (`Equiv.Contract.strncasecmp`). From a
memory where `p` and `q` hold the slices `s` and `t` (each a C string, or
a region at least as long as the count `n`), `strncasecmp (p, q, n)` returns
what the port's `clib::strncasecmp (s, t, n)` returns, and writes nothing.
C fixes only the sign of the result. The contract claims more: the result
is the difference of the first two bytes that differ after `tolower`, and
`tolower` changes only `A` to `Z`.
`docs/research/contract-check/strncasecmp_check.c` compares glibc 2.39's
`strncasecmp` (x86-64) with a copy of the port's model, on every pair of
bytes, and on 12 words against each other at every count from 0 to 8:
66322 cases, none differs, in the C locale and in `C.UTF-8`. An 8-bit
locale such as ISO-8859-1 also maps letters from 0xC0 on, and there the
contract does not hold (not run: no such locale is installed on this
machine). mpv never calls `setlocale`,
so the `mpv` program runs in the C locale, the one every C program starts
in. A program that embeds libmpv may set `LC_CTYPE`: mpv checks only
`LC_NUMERIC` (`check_locale` in `player/main.c`).

**The contract of `strcasecmp`** (`Equiv.Contract.strcasecmp`). From a
memory where `p` and `q` hold the C strings `s` and `t` (`IsCStr`),
`strcasecmp (p, q)` returns what the port's `clib::strcasecmp (s, t)`
(its `strncasecmp` with the count `usize::MAX`) returns, and writes
nothing. It claims the value as `strncasecmp`'s does, in the same
locales. `docs/research/contract-check/strcasecmp_check.c` compares glibc
2.39's `strcasecmp` (x86-64, where glibc picks an AVX2 or EVEX version
that reads 32 bytes at a time) with a copy of the port's model: every
pair of one-byte strings, 14 words against each other, strings of 1 to
300 bytes in mixed case that differ at their last byte or in length, and
strings of 0 to 80 bytes that end where an unmapped page begins. 73883
cases, none differs, in the C locale and in `C.UTF-8`; a planted change
(the model returning only the sign) differs on 513. A theorem that
assumes it relates the literals it passes to the port's
(`static_strings`), as the callee-step script does. `mp_charset_is_utf8`
is proved with it. `mp_charset_guess` still has no theorem: its C side
takes a talloc parent and a log and calls `mp_msg`, and the port's
function takes neither. In `stream/`, `header_to_utf8` now stops at
`mp_iconv_to_utf8` instead (its port calls `mp_append_utf8_bstr`, which
allocates).

**The contract of `memrchr`** (`Equiv.Contract.memrchr`). From a memory
where `p` holds the slice `s` and the count `n` is at most its length
(`Within`; `memrchr` does not stop at a NUL), `memrchr (p, c, n)` returns
`p` moved by `i` bytes where the port's `clib::memrchr (s, b, n)` returns
`Some(i)`, NULL where it returns `None`, and writes nothing. `b` is the
port's byte, `c as u8`: the low 8 bits of the `int`, which is what C's
conversion to `unsigned char` keeps. This is what glibc's manual says of
`memrchr`, a GNU extension, so the contract claims nothing that C leaves
open. `docs/research/contract-check/memrchr_check.c` compares glibc
2.39's `memrchr` (x86-64, an SSE2, AVX2 or EVEX version that reads up to
64 bytes at a time backwards) with a copy of the port's model: every
count up to 300 at 64 alignments, 13 values of `c` (some outside 0 to
255), and buffers next to an unmapped page. 2700802 cases, none differs,
and glibc changed no byte; a planted change (the model finds the first
match, not the last) differs on 1507315. `bstrrchr` is proved with it
(the callee-step script). Its 7 callers in `misc/` now get a theorem
or reach the next difference of shape: `mp_basename_bstr`, `mp_dirname`,
`mp_strip_ext` and `mp_get_ext` are generated, and `mp_basename` (a
`const char *` result against a slice), `split_ext` (`struct bstr *`
outputs) and `mp_guess_lang_from_filename` (3 parameters against 1) have
no template.

**The contract of `strtoll`** (`Equiv.Contract.strtoll`). From a memory
where `p` holds the C string `s` and `e` is 8 writable bytes,
`strtoll (p, e, base)` returns the value of the port's
`clib::strtoll (s, base)`, writes no byte but the 8 at `e`, and for a
base of 0 or 2 to 36 leaves there `p` moved by the bytes the number took
(the port's `consumed`). mpv's build calls glibc's `__isoc23_strtoll`
(`nm` on `misc/bstr.c`'s object), C23's `strtoll`, which also takes a
`0b` prefix; the port models that one. C11 leaves open what `*endptr`
holds for a base it does not take. glibc returns before it writes it,
and the contract says so: for such a base the call writes no byte at
all (`Unchanged`). The `errno` set on overflow or for such a base is not
in the model's memory. The port's `Strtoll` is a struct of each selection's copy
of the port, so the contract takes its two fields as arguments
(`Libc::args` in `links.rs`, with `{misc}` for the crate).
`docs/research/contract-check/strtoll_check.c` calls `__isoc23_strtoll`
on every string of one and two bytes, 27 words (prefixes, signs, the
limits of `long long` and one past them) and 60000 random strings of
digits, letters, signs and prefixes, each with 13 bases (some invalid):
1635647 cases (3,271,294 with `strtol`, since the opens round), none differs in the value, the end pointer or the bytes
around it, in the C locale and in `C.UTF-8`. A planted change (no `0b`
prefix, as before C23) differs on 42, and a planted libc that stores
`p` at `e` for a base it does not take differs on 503276, in each
locale. `bstrtoll` now gets past it and
stops at a difference of shape: C writes the rest through
`struct bstr *rest`, the port returns it (3 parameters against 2).

**`mp_append_utf8_bstr` and `mp_append_escaped_string` are emitted.**
They are mpv's own C, in `common/common.c`, so they get their
definitions, not contracts: `MISC_SELECT` in the `Makefile` selects them
(with `mp_parse_escape` and `mp_append_escaped_string_noalloc`, which
they call) beside `mp_round_next_power_of_2`. They had no definition
only because that file was not selected. Their own callees then needed
values: `bstrtoll` (the `strtoll` contract above) and FFmpeg's `av_log2`,
which libavutil's `PUT_UTF8` calls.

**The contract of `av_log2`** (`Equiv.Contract.avLog2`). `av_log2 (v)`
returns what the port's `mp_log2 (w)` returns for any `w` with the same
floor of the base-2 logarithm, and writes nothing. FFmpeg documents it
as the integer base-2 logarithm, and returns 0 for 0, as `mp_log2` does.
The port calls `mp_log2 (codepoint | 1)` where the C passes the code
point, which is why the contract takes any `w` with the same floor.
`docs/research/contract-check/av_log2_check.c` runs every 32-bit value
against libavutil 58.29.100 (FFmpeg 6.1, the one mpv's build links): none
differs; a planted change (rounding up) differs on all but 33.

**The contract of `vsnprintf`** (`Equiv.Contract.vsnprintf`). The C side
calls `vsnprintf (buf, size, fmt, ap)` with a `va_list`, which the C
model keeps as a list of argument values (`Achates.Vararg`); the port
formats with `cprintf::vsnprintf (fmt, args)` on a slice of `CArg`. The
contract relates the two by what the list still holds: `VaHolds m ap
args` says the `va_list` at `ap` is open, not handed to a callee yet, and
its unread arguments are `args`; `ArgsAre` says each is the port's
argument at the same place (a 32-bit integer as `Int` or `UInt`, a 64-bit
one as `Long` or `ULong`, with the same value; a `double` as `Double`
with the same bits; a pointer as `Str` of the C string's bytes, or `Str
none` for NULL). It is the relation `mpMsg` uses for `mp_msg`'s
arguments, made a definition with the port's constructors as parameters
(`ArgCtors`), since each crate has its own copy of the type. Given a
format C string, those arguments and `size` writable bytes (or a `size`
of 0), the call does what `Printed` says of the port's result: where the
port gives the text, it returns its length and writes only its first
`size - 1` bytes at most and a NUL (nothing for a `size` of 0); where the
port fails as glibc does (`Failed`: a format that ends inside a
conversion, a width or a length past `INT_MAX`), it returns -1 and writes
nothing past the `size` bytes; where the port refuses the call
(`Unsupported`, `BadArgument`), nothing is claimed. `%p` has no
constructor: the port prints an address the C model does not have.
`docs/research/contract-check/vsnprintf_check.rs` runs 400000 generated
calls (every flag, widths and precisions inline and with `*`, the length
modifiers, integers of either signedness at their limits, doubles,
strings and NULL, buffer sizes around the text's length) through a real
`va_list` (`vsnprintf_check.c`) against glibc 2.39 and the port's
`cprintf`: none differs in the result, the text, the NUL or the 64
canary bytes past the buffer (8039 fail in both; the port refuses 27556,
`%c` with a length modifier). A planted change (a truncated text fills
all `size` bytes, with no NUL) differs on 224939.

A libc contract is offered only where its model is in the selection's
translation (`Linker::with_rust`): `stream/`'s translation holds
`cprintf`'s types but not `vsnprintf`, which only `misc/` calls, so a
`stream/` function that reaches `vsnprintf` stops there with that reason,
not at a statement that does not elaborate.

What it changed: `read_str`, `mp_iconv_to_utf8` and
`bstr_sanitize_utf8_latin1` in `misc/`, and `header_to_utf8` in
`stream/`, get past "not generated". Each stops at a difference of shape:
a `struct bstr *` output against the port's `&mut Vec<u8>` or result, or
`mp_iconv_to_utf8`'s `struct mp_log`, which the port drops. The four new
C functions are paired too, and stop at the same `struct bstr *` against
`Vec<u8>`.

**The contract of `getenv`** (`Equiv.Host.getenv`, a contract with the
outside world, since the port asks its world, `Host::getenv`). Given a
name at `p` with no NUL byte, `getenv (p)` returns NULL exactly where the
world's `getenv` finds no variable, and otherwise a pointer to the
world's bytes followed by a NUL. It changes no block of the model's
memory; the string may be in a block the model did not hold before,
since the environment is not one of the program's objects. POSIX fixes
this. A name with a NUL is left out: C would stop at the NUL and look up
a shorter name, while the world is asked about every byte. rmpv's world
(`crates/stream/src/real/os.rs`) searches the environment as glibc does;
`docs/research/contract-check/getenv_check.c` sets `environ` to entries
for each of its rules (a `=` in the value, an entry that starts with `=`,
one with no `=`, a name twice, a name that is a prefix of another) and
asks 40 names: none differs and glibc writes nothing; a planted change
(an entry that only starts with the name) differs on 13. `stream_env.c`'s
`open2` gets past "not generated" and stops at the output template: the
port returns the `StreamOpenArgs` it changes.

**The contracts of `stat` and `mkdir`** (`Equiv.Host.stat` and
`Equiv.Host.mkdir`, contracts with the outside world of the `misc/`
port, `Host::stat` and `Host::mkdir` in rmpv's `crates/misc/src/host.rs`).
Both take a path at `p` with no NUL byte, as `getenv` does. `stat (p, st)`,
given 144 writable bytes at `st`, returns 0 exactly where the world's
`stat` says it succeeded. It writes no byte of the model's memory but
those 144. On success it leaves there `st_dev` (64 bits at byte 0),
`st_ino` (64 bits at byte 8) and `st_mode` (32 bits at byte 24) as the
world's `stat` gives them back. On failure the contract says nothing of
those bytes. `mkdir (p, mode)` returns what the world's `mkdir` returns
for the same mode (0, or -1 on failure), and writes no byte of the
model's memory: the directory it makes is the world's. rmpv's world
(`crates/misc/src/real/os.rs`) calls both through the `nix` crate, which
passes only the mode's low 12 bits; the kernel keeps no others.
`docs/research/contract-check/path_check.c` checks both against glibc
2.39 on x86-64. It prints the layout of `struct stat`, then calls `stat`
on 11 paths (a file, a directory, `/`, `.`, a missing path, the empty
string, a link to the directory, a dangling link, a path through a file,
a file with a trailing `/`, a name of 5000 bytes) into a buffer of 0xAA.
None differs: each result is 0 or -1, `stat` writes only the 144 bytes,
and on the 5 that succeed the three members the contract reads are the
ones the world reads. It then runs glibc's `mkdir` and the world's on 7
cases in two fresh directories under `umask (0)`. None differs: the
results and the modes made are the same, and the path is not written.
Built with `-DPLANT`, the contract reads `st_mode` at byte 16
(`st_nlink`) and the world keeps only the low 9 bits of the mode, two
planted bugs: the 5 `stat` cases that succeed and the 2 `mkdir` cases
with bits above 0777 differ.

**What still blocks `misc/`.** The `misc/` port now has an outside
world, as `stream/`'s has: rmpv's `crates/misc/src/host.rs` is a trait
`Host` that the functions reaching the system take, and Aeneas
translates the whole crate with no axiom (108 before), `cfloat` and
`cprintf` included (rmpv `pilot/misc-lean/MiscChecks.lean` keeps it so).
With the contracts of `stat` and `mkdir` above, 3 more functions are
generated: 60 theorems, 46 proved. `mp_path_exists` and `mp_path_isdir`
are open: tier 2, the tier their shape gets, has no step for a call of
the outside world (`host_call` is a step of the struct tier), so its
symbolic execution stops at `stat`. `mp_mkdirp` is open at its loop,
whose body calls `strchr` and `mkdir`: no loop template takes a callee
with a contract of the world. `vsnprintf` has a contract now ("The
contract of `vsnprintf`" above), so the 7 functions that stopped at it
are past it; each stops at a template instead (`bstr_xappend_asprintf`
at its parameter lists, 2 against 3; `bstr_xappend_vasprintf`,
`write_json_str` and `json_append` at `struct bstr *` against `Vec<u8>`;
`json_append_str`, `json_write` and `json_write_pretty` at `char **`
against `Vec<u8>`), so the count stays 60 theorems, 50 proved. 10
functions are still not generated because a callee has neither a
definition nor a contract (17 before the contract of `vsnprintf`):

| First callee named | Functions | Why it has no value |
| --- | ---: | --- |
| `errno` (`__errno_location`) | 6 | `mp_mkostemps`, `mp_save_to_file`, `mp_getcwd`, `mp_normalize_path`, `read_sub`, `json_parse`. See "Why `errno` has no contract" below |
| `ta_asprintf` | 2 | `mp_path_join`, `mp_path_join_bstr`: the C formats `"%.*s%s%.*s"` into a new talloc allocation; the port does not format, it concatenates the two paths and the separator. A contract in `vsnprintf`'s form would relate `ta_asprintf` to the port's `cprintf`, which the port does not call here, so the proof would have to show that `cprintf` on that format is the concatenation, a fact about the printf model that no tier derives. A contract that states the concatenation itself would hold for this one format only |
| `av_hash_alloc` | 1 | `mp_hash_to_bstr` calls five `av_hash_*` functions over FFmpeg's `AVHashContext`, which the model's memory does not hold, and then `bstr_xappend_asprintf` (`vsnprintf`) for each byte |
| `av_random_bytes` | 1 | `mp_rand_seed`: it returns a `mp_rand_state`, whose array member no template relates to the port's `Array U64 4` (as for `mp_rand_next`). Where `av_random_bytes` fails, the C also mixes the addresses of `mp_rand_seed` and of a local into the clock's value, which the port cannot see: the two are equal only where the random bytes come |

**Why `errno` has no contract.** (It has one since the nostate round,
of another design than the one below, and `mp_getcwd` is proved with
it: "Status after the nostate round", "`errno`".) The report said a contract "would have
to relate a word of the model's memory to the world's state `h` across
calls". That is true of the contracts' present form, not of every form,
so here is what it would take. The C side reaches `errno` through
`int *__errno_location (void)`, then loads and stores the word there. A
contract of the present form (`∀ m h, Equal R (f args) m (g h args')`,
the frozen world) for a call with no arguments says the C callee is a
function of the memory alone, so it can name the word but not its value.
The value is the issue: the port keeps `errno` in the world, read with
`h.errno ()` and written with `h.set_errno (v)` (`mp_getcwd`,
`mp_mkostemps`), while the C side writes it with a store and the failing
callee (`getcwd`, `open`, `strtod`) writes it as a side effect. The
struct tier pairs a world call with a C call; `h.errno ()` has no C call
to pair with, and a frozen-world contract cannot say that the word in
`m` is the `errno` of `h`. A sound design needs three things: (1) a
binder for `errno`'s word in each theorem that reaches it, with
`__errno_location`'s contract returning that pointer and writing
nothing, and the word apart from every object the theorem relates; (2)
in the contract of each callee that can fail, what it leaves in that
word (`getcwd`'s `ERANGE`, `strtod`'s `ERANGE`), with the port's world
method returning the same value in its result, as `stream/`'s `open`
already returns `(fd, errno)`; (3) the port reading that result instead
of `h.errno ()`, or a tier step that pairs `h.errno ()` with the load
under an invariant that every contract keeps, which a frozen world does
not have. (2) is a change of the contracts of `getcwd`, `open`,
`strtoll` and `strtod`; (3) a change of rmpv's `misc/` port or of the
struct tier; (1) a change of the templates. None of the six would be
proved by it alone: `read_sub` and `json_parse` stop next at `struct
mpv_node *` against `MpvNode` (no template), `mp_getcwd` at `getcwd`'s
contract, and `mp_mkostemps` and `mp_save_to_file` at a dozen callees
with no value.

**What it changed.** Before, 85 paired functions of `stream/` got no
theorem because their C side takes callees as parameters. Then, with the
callees' values, then with the contracts of the outside world as well
("The outside world"), and now with `mp_round_next_power_of_2` emitted,
calls through a pointer resolved by C type, four more contracts of the
world, and since then the contracts of `getenv` and `av_log2` and calls
through a function pointer:

| The 85 | Then | With the world | Now |
| --- | ---: | ---: | ---: |
| theorem generated and proved (then `bstr_equals`, `bstr_equals0`, `bstrcasecmp0`, by transport; with the world also the `seek`, `write_buffer` and `s_close` of `stream_file.c` and the `seek`, `get_size` and `close_f` of `stream_lavf.c`; now also `stream_file.c`'s `get_size` and `stream_get_size`) | 3 | 9 | 11 |
| theorem generated, open (then: the Rust side reaches an Aeneas axiom; later: no step yet, "The outside world") | 6 | 8 | 30 |
| no template yet for the function's own shape | 7 | 8 | 14 |
| not generated: a callee in a cycle has no contract | 7 | 8 | 4 |
| not generated: a callee has neither a definition nor a contract | 62 | 52 | 26 |

`misc/` has 6 more theorems (43) and 2 more proved (38): `bstrcasecmp`
and `bstrcasecmp0`, which assume the contract of `strncasecmp`.

The ten functions the work started with:

| Function | Now | What stops it |
| --- | --- | --- |
| `bstrcasecmp0` | proved | Nothing; it assumes `strncasecmp`'s contract |
| `bstr_eatstart0` | no template | `bstr_eatstart` (`misc/`) gets its definition; the function changes `*s`, a `struct bstr *`, and no template covers that |
| `bstr_getline` | no template | `bstr_splitchar` gets its definition; C gives the rest back through `struct bstr *rest`, the port returns it: C has 2 parameters, Rust 1 |
| `match_proto` | no template | `strncasecmp` has its contract and `mp_is_url` its definition; C returns a pointer into `url` or NULL, the port an `Option<usize>` offset |
| `mp_file_url_to_filename`, `mp_file_get_path` | no template | Allocation: they return a string allocated under a talloc parent |
| `stream_get_size` | proved | Nothing left. It takes `Chain_stream_get_size`: the stream and each one it wraps, down to one that runs on its own backend (`Backends_stream_get_size`; `stream_cb.c`'s variant ruled out). It is proved by induction over that chain, through the theorems of the `get_size` its other variants stand for ("Calls through a function pointer", "A stream that wraps another"). It assumes the contracts of `fstat` and `avio_size`, and nothing of the `get_size` of `stream_aes_ctr.c` and `stream_slice.c`, which are proved the same way |
| `stream_drop_buffers`, `stream_rebase_position`, `stream_resize_buffer` | open | `mp_msg` has a contract, and `mp_round_next_power_of_2` (`common/common.c`) is emitted beside `misc/`. The struct tier stops on what the members' reads leave (`stream_resize_buffer` also allocates) |

**Contracts each theorem assumes.** Each is a hypothesis of the theorem
and is named in its documentation, in `results.json` (`contracts`) and in
`summary.txt`.

| Theorem | Outcome | Callees given their definitions | Assumed |
| --- | --- | --- | --- |
| `misc/` `bstrcasecmp`, `bstrcasecmp0` | proved | none | `strncasecmp`: libc's returns what the port's `clib::strncasecmp` returns on the bytes it reads, and writes nothing (`contract_strncasecmp`) |
| `misc/` `bstr_case_startswith`, `bstr_case_endswith`, `mp_charset_is_utf16` | proved, at the loop tier through their callees' theorems ("Status after the chain round") | none | the same |
| `misc/` `canonicalize` | open: no loop template fits | `lang_compare` | the same |
| `stream/` `bstrcasecmp0` | proved, by `misc/`'s theorem | `bstrcasecmp` of `misc/` | the same, for the `strncasecmp` `misc/`'s `bstrcasecmp` calls (`contract_strncasecmp_misc`) |
| `stream/` `bstr_equals`, `bstr_equals0` | proved, by `misc/`'s theorems | `bstrcmp` of `misc/` | nothing |
| `stream/` `stream_get_size` | proved | the `get_size` of `stream_aes_ctr.c` and `stream_slice.c`, through the closure of the cycle (`stream_get_size.cyc`); `bs_get_size` and the `get_size` of `stream_concat.c`, `stream_file.c` and `stream_lavf.c` by their own theorems, proved in the same file; `stream_cb.c`'s is ruled out (`Backends_stream_get_size`) | the outside world's `fstat` and `avio_size` (`contract_fstat`, `contract_avio_size`, "The outside world"), for the callees' theorems (`stream_cb.c`'s `get_size` no longer calls the selection's `get_size` functions, so it left the cycle) |
| `stream/` the `get_size` of `stream_aes_ctr.c` and `stream_slice.c` | proved, by induction over the chain ("A stream that wraps another") | as `stream_get_size` | as `stream_get_size` |
| `stream/` `stream_read_unbuffered` | open: `mp_cancel_test` needs `names` for `stream->cancel`, and the tier runs out of heartbeats | `bs_fill_buffer`, the `fill_buffer` of `stream_cb.c`, `stream_file.c` and `stream_lavf.c`, `stream_file.c`'s `write_buffer` | the outside world's `write`, `avio_read_partial`, `mp_cancel_test`, and through `stream_file.c`'s `fill_buffer` `fstat`, `read`, `poll`, `mp_cancel_get_fd`, `mp_cancel_wait` and `mp_msg`; the `fill_buffer` of `stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c`, and `stream_lavf.c`'s `write_buffer`, each agree with their Rust function as their own theorem states |
| `stream/` `stream_write_buffer` | open: it calls `s->write_buffer` in a loop, and the struct tier has no loop rule | the same | the same but `mp_cancel_test` |
| `stream/` the 8 functions of `stream_file.c` and `stream_lavf.c` that take the world | "The outside world" | none | one contract each with the outside world |
| `stream/` `check_stream_network` | open: it reaches a loop that no template is tried on | none | `fstatfs` (`contract_fstatfs`, `Equiv.Host.fstatfs`): returns 0 exactly where the world's `fstatfs_type` succeeds, writes no byte but the 120 of the `struct statfs`, and there leaves `f_type` (byte 0, 64 bits) as the world returns it |
| `stream/` `stream_file.c`'s `fill_buffer` | open: struct tier | none | `fstat`, `read`, `mp_msg`, and: `poll` (`Equiv.Host.poll`): given the two `struct pollfd` the function fills (the file's fd and the cancel fd, each with `POLLIN`), with 2 entries when the cancel fd is at least 0, else 1, and timeout -1, it writes only those 16 bytes, and `revents` of the second has `POLLIN` exactly where the world's `poll_in` says the cancel fd is readable; `mp_cancel_get_fd` (`Equiv.Host.cancelGetFd`): returns the world's fd of that `mp_cancel` and writes nothing; `mp_cancel_wait` (`Equiv.Host.cancelWait`): with 0.2 seconds, returns what the world's wait with 200 ms returns and writes nothing |
| `stream/` `stream_drop_buffers`, `stream_rebase_position`, `stream_resize_buffer` | open: struct tier | `mp_round_next_power_of_2` | `mp_msg` |
| `stream/` the `s_close` of `stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c` | open: struct tier; false as stated, the inner stream's block is freed ("A stream that wraps another") | `stream_file.c`'s `s_close`, `stream_lavf.c`'s `close_f` | `close`, `avio_close`; the `s_close` of `stream_aes_ctr.c`, `stream_cb.c`, `stream_concat.c` and `stream_slice.c` each agree with their Rust function as their own theorem states |
| `stream/` `stream_read`, `stream_read_more`, `stream_read_partial`, `stream_read_char_fallback`, `stream_peek`, `stream_read_peek`, `stream_skip_read`, `stream_slice.c`'s `fill_buffer` | open: struct tier | as `stream_read_unbuffered`, and `mp_round_next_power_of_2` | as `stream_read_unbuffered`, and `fstat`, `read`, `poll`, `mp_cancel_get_fd`, `mp_cancel_wait`, `mp_msg` through `stream_file.c`'s `fill_buffer` |
| `stream/` `stream_seek`, `stream_seek_skip`, `stream_skip_bom`, `stream_seek_unbuffered` (only the `seek` and `get_size` of these, with their contracts), the `seek` of `stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c`, `stream_concat.c`'s `fill_buffer` | open: struct tier, or budget (`stream_seek_unbuffered`) | the backends' `seek`, `get_size` and `fill_buffer` that are in no cycle | the world's contracts above, and `lseek`, `avio_seek`, `avio_size`; the `fill_buffer`, `get_size` and `seek` of the wrapping backends as their own theorems state |

The contracts of the `stream/` rows are about callees that cannot get
their definitions, for one of two reasons:

* The callee is in a cycle with the function. `stream_get_size` calls
  `s->get_size`; the `get_size` of `stream_aes_ctr.c` and
  `stream_slice.c` call `stream_get_size` on their inner stream; the
  emitted `get_size` of `stream_cb.c` dispatches its call of the
  client's `size_fn` over the selection's `get_size` functions. The
  `fill_buffer` of the three wrapping backends read their inner stream
  the same way. The callee's own theorem assumes the others in turn. For
  `get_size` the generator now closes the cycle with one induction over
  the chain of streams ("A stream that wraps another", below), and those
  three theorems assume no contract of the cycle. The other cycles keep
  their contracts: their theorems are false as stated (the table there).
* A callee of the callee has no value: `stream_lavf.c`'s `write_buffer`
  calls `avio_write` and `avio_flush`, which have no contract
  (`stream_file.c`'s `fill_buffer` was the other, until `poll`,
  `mp_cancel_get_fd` and `mp_cancel_wait` got contracts). They get
  no theorem, and the contract is the statement their theorem would
  have. The functions of these two files that call only the world's
  methods with contracts get their definitions.

`Rel_stream` relates `get_size` and `close`. `dispatched`
(`src/equiv/structs.rs`) pairs a variant of the port's `GetSizeFn` with
the one function that every match arm on it calls, and skips a callee
that itself matches on the enum. Aeneas writes `stream_get_size`'s
`_ => call_get_size(s)` as one arm per variant, so before that skip
`BsGetSize` had two callees, `stream_bstr.bs_get_size` and
`backend.call_get_size`, and got none.

**Calls through a function pointer.** `stream_get_size` calls
`s->get_size(s)`, and the port matches on `v.get_size`. Each case that
gets its callee's definition reads the backend's state through `priv`,
and a function's theorem relates `priv` for its own backend only
(`Backend_<file>`). So where the C side calls through a member this way,
the generator now writes `Backends_stream_<member>` beside the relations
(`src/equiv/dispatch.rs`), and the theorem takes it as a hypothesis
(`h_<arg>_backends_<member>`), unless it takes one backend's predicate
already. For each variant whose C function runs on a backend with a
predicate, that predicate holds (`v.get_size = .BsGetSize →
Backend_stream_bstr m s v`). The variant of `stream_cb.c` is ruled out
(`v.get_size = .CbGetSize → False`): its functions call the client's
callbacks through pointers the C model does not know, which agree with
nothing (`unsupported`), so no theorem can cover a stream that
`stream_cb.c` runs. The proof (`equiv/Equiv/Dispatch.lean`) splits the
member into its variants before anything else (`fn_cases`), so both
sides' dispatch reduces at once. At each call it takes the callee's own
theorem as the step (`callee_call`), not the callee's body: the theorems
of the callees the last search proved are stated and proved in the same
file first (the prover moves each to a theorem of its own), and the
premises come from the relations, kept whole for that (`keep_rels`). The
port's recursive definitions that the theorem reaches before any callee
(`stream_get_size`, `backend.call_get_size`: Aeneas's
`partial_fixpoint`s, which no unfold list holds) are unfolded once. A
callee proved in the same search is used from the next one on: its proof
is known only from the last search's `tiers.json`.

`stream_get_size` is proved this way, at the struct tier, in 152 s (2.7M
heartbeats), with Lean's three axioms only. It is now proved at the
chain tier instead, without the wrappers' contracts ("A stream that
wraps another"). Its four callees' theorems
are proved in the same file, each by its own tier's script, so the proof
costs their time too (`stream_file.c`'s `get_size` alone takes 84 s). The other four
that call through a member in their own body stay open for reasons of
their own: `stream_write_buffer` calls `s->write_buffer` in a loop until
the backend has taken all of `len`, which the struct tier has no rule
for; `stream_read_unbuffered` calls `mp_cancel_test`, which needs `names`
for `stream->cancel` (no relation gives it), and runs out of heartbeats
first (372 s); `stream_seek_unbuffered` calls the same `mp_cancel_test`
when the backend's seek fails, and ends with goals left (121 s);
`stream_seek` stops at `simp`'s step cap (27 s).

Only such a function takes the hypotheses and the callees' theorems. A
function that reaches a call through a member only through a callee
(the other `stream.c` functions that reach `s->fill_buffer` or
`s->seek`, and the wrapping backends, through their inner stream) took
them too at first. Those stop before their first call, so the callees'
theorems only cost them time: they took up to twice as long (122
minutes for the search of 72, against 59 without them), and `stream_concat.c`'s
`fill_buffer` passed the 3 GB memory cap, which left it without a
result.

**A stream that wraps another.** `stream_slice.c` and `stream_aes_ctr.c`
open an inner stream and keep it in their record (`p->inner`). Their
`get_size` calls `stream_get_size` on it, and `stream_get_size` calls
`s->get_size`, which can be a wrapper's again. The three functions are
one cycle. Before, each of them assumed the other two "as their own
theorems state": `stream_get_size` was proved, but on two theorems that
were open. The generator now closes such a cycle itself
(`src/equiv/chain.rs`, `src/equiv/sides/chains.rs`). It does so where a
dispatcher calls through a member, and some variants of that member are
C functions that call the dispatcher again on a stream their record
point to. There are six parts:

* **The chain.** `Chain_stream_get_size names m p v rs` (`Structs.lean`)
  is an inductive predicate. A stream whose `get_size` is not a
  wrapper's is a leaf: it runs on its own backend
  (`Backends_stream_get_size`). A stream whose `get_size` is
  `stream_slice.c`'s has the port's `Priv.Slicing w`, its record at
  `priv` related to `w` (`Rel_priv_stream_slice`), and at byte 16 of the
  record the C pointer `inner` to a stream related to the port's
  `w.inner` (`Rel_stream`, `Own_stream`), with a chain of its own.
  `stream_aes_ctr.c`'s is the same with `inner` at byte 0. Its record has
  no relation (`aes` is FFmpeg's object, `iv` an array), so the chain
  reads only `inner`. The inner stream, and what its members point to,
  share no byte with the outer stream, with what the outer stream's
  members point to, or with the slice's record (`Apart_stream`,
  `Apart_priv_stream_slice`). `rs` lists the 224 bytes of each stream in
  the chain. The port's value is finite, so each chain has an end.
* **A stream that holds an `AVIOContext`** (since the opens round) ends a
  chain in a constructor of its own (`src/equiv/chain/held.rs`), and is no
  leaf. libavformat may change the context's 208 bytes
  (`Host.avioSizeof`), so `rs` lists these too, and they are apart from
  the stream and from what its members point to. Its step
  (`chain_stream_lavf`) takes the contract of `avio_size` where a
  wrapper's step takes the inner call.
* **The closure of the cycle.** Achates emits one Lean definition for
  each C function, and gives each callee in a cycle as a parameter.
  `stream_get_size.cyc n` gives the functions of the cycle to each other
  at fuel `n`: this is the C program's own recursion, `n` calls deep. So
  the statement is about the emitted C, and assumes nothing about the
  cycle. The callees outside the cycle get their definitions as before.
* **The steps.** `chain_leaf` is the dispatcher on a leaf. It is proved
  as `stream_get_size` was proved before, through the theorems of the
  backends' `get_size` (`callee_call`). `chain_stream_slice` and
  `chain_stream_aes_ctr` are the dispatcher on a wrapper, given the
  dispatcher on the inner stream as a hypothesis. The struct tier steps
  through the wrapper's body and takes that hypothesis as the step of
  the inner call. The call writes only the regions of `rs`, and the outer
  stream's bytes are apart from them, so its relation holds after the
  call (`chain_carry`, `equiv/Equiv/Chain.lean`).
* **The induction.** `stream_get_size.chain` proves the dispatcher on
  every chain, at any fuel no less than the chain's length, by induction
  on the chain. The case of each constructor is its step, with the
  induction hypothesis as the inner call.
* **The theorems.** The theorem of `stream_get_size` is the induction at
  the chain's length. The theorem of each wrapper takes the chain, and
  that `v.get_size` is its own variant. Its proof takes the chain apart
  once, and gives the induction on the inner stream as the inner call.
  Each of the three theorem files states the steps and the induction for
  itself, under its own name, so that each module builds alone.

The claims have the same parts as before: the results agree, the stream
the port gives back is related to the C struct after the call, and the
call writes no byte outside the regions given. The regions are now `rs`,
the bytes of each stream in the chain, not only those of `s`. The
hypotheses change. `stream_get_size` took `Backends_stream_get_size` and
the contracts of the two wrappers. It now takes `rs` and
`Chain_stream_get_size names m s v_s rs`. In words:
`s` and each `struct stream` it wraps (the inner one of a backend of
`stream_slice.c` or `stream_aes_ctr.c`) are as `Chain_stream_get_size`
says: one that wraps none runs on its own backend, and each inner one,
its struct and what its members point to share no byte with the outer
one, what that one's members point to, or the backend's own record; the
call may write the bytes of each of them. One of a backend of
`stream_lavf.c` holds a context, whose bytes share none with the stream
or what its members point to, and the call may write them too. The
theorem of each wrapper
also takes this: the function `get_size` of `s` is that file's. The
contracts of `fstat` and `avio_size` stay, as the backends of a leaf
call the outside world.

The three are proved at a new tier, `chain`, whose script is the
theorem's own (`SCRIPT`): `stream_get_size` in 3.64 million heartbeats
(301 s), `stream_aes_ctr.c`'s `get_size` in 3.79 million (319 s) and
`stream_slice.c`'s in 4.29 million (342 s), each with Lean's three axioms
only. Each step and the induction are stated under the tier's budget
line (8 million), and a try's heartbeats are the sum over its file. The
steps use the struct tier's tactic; only these three theorems run at
this tier. `stream_get_size` took 2.71 million at the struct tier,
where it assumed the wrappers' contracts; its file now also proves the
steps and the induction.

The other functions of the wrapping backends keep their contracts. None
of them is true as stated:

| Theorems | Why not |
| --- | --- |
| the `seek` of `stream_slice.c` and `stream_aes_ctr.c` | They call `stream_seek` on the inner stream. It can read ahead (`stream_skip_read`, then `stream_read_more`) or seek and drop the buffer (`stream_seek_unbuffered`, then `stream_drop_buffers`). Both can call `stream_resize_buffer`, which allocates a new buffer (`ta_alloc_size`) and frees the old one (`ta_free`). `UnchangedIn` says that each block of the memory before the call keeps its liveness, and that each block the call makes is dead again. No relation ties `requested_buffer_size` to the size of the buffer. So for a stream as mpv makes it (a talloc allocation with a talloc buffer), there are related inputs where the C call resizes the buffer, and there the claim is false |
| `stream_slice.c`'s `fill_buffer` | It calls `stream_read_partial` on the inner stream, which can resize the buffer the same way (`stream_read_more`, `stream_drop_buffers`) |
| the `s_close` of `stream_slice.c` and `stream_aes_ctr.c` | They call `free_stream` on the inner stream. It calls the inner stream's `close`, and then frees its block (`talloc_free`), which was live before the call. If the inner stream is `stream_aes_ctr.c`'s, its record has a destructor (`priv_destructor`), and the C model makes a free that reaches it `unsupported`. Also, `free_stream` has no template (the port takes an `Option<Stream>`), so the cycle of `close` has no dispatcher theorem to close it |
| the `fill_buffer`, `seek` and `s_close` of `stream_concat.c` | Its record holds `struct stream **streams`, and the port a `Vec Stream`. No relation covers them (`Rel_priv_stream_concat` leaves `streams` out), so the C side reads streams the hypotheses say nothing of. Each of them also loops over the sub-streams, and reaches `stream_read_partial`, `stream_seek` or `free_stream` on them, as above |

A template whose claim lets the call allocate under the stream and free
what the stream held (as `Grown` does at the allocation tier,
"Allocation under a talloc parent") would make the first three rows
true. The chain would then close their cycles the same way: `seek`'s
runs through `stream_seek` and `stream_seek_unbuffered`, `fill_buffer`'s
through `stream_read_partial` and `stream_read_unbuffered`.

*(Since the net round, "Status after the net round": `mp_tags_set_bstr` is emitted and
proved, FFmpeg's AES, options, dictionary and `avio_flush` have contracts,
as have `ta_talloc_asprintf_append_buffer` and `vsnprintf` for a port that
does not model it, and the functions that stopped at these are proved. The
table and the list below are from before.)*

**What blocks the rest.** The first callee each row names, for the 19
with neither a definition nor a contract (21 before the statics round,
whose copy of `bstr_xappend_asprintf` gives `mp_icy_add_header` and
`mp_icy_process` a row of their own: `vsnprintf`'s contract names a
function `stream/`'s translation does not have; 30 before the contracts of
`mp_get_config_group`, `mp_log_new` and `mp_msg_set_max_level`, 26 before
`stream_create_instance`, `mp_parse_icy_metadata`,
`mp_setup_av_network_options` and `parse_slice_range` were emitted, 28
before the contracts of
`getenv` and `av_log2`, 52 before
`mp_round_next_power_of_2` was emitted and the four contracts below were
added, 30 before `ta_xmemdup` became a runtime model):

| Callee | Functions |
| --- | ---: |
| mpv's option system, outside both selections: `m_option_parse` (2: `parse_slice_range` and `stream_slice.c`'s `open2`) | 2 |
| mpv's tags and talloc formatting, outside both selections: `mp_tags_set_bstr` (2: `mp_parse_icy_metadata`, `mp_icy_get_metadata`), `ta_talloc_asprintf_append_buffer` (`cookies_lavf`) | 3 |
| FFmpeg: `av_free` (3), `av_aes_crypt` (2), `av_aes_alloc` (2), `avio_flush`, `av_dict_free`, `av_dict_set` | 10 |
| libc: `errno` (`__errno_location`) | 1 |
| other mpv functions: outside both selections (`mp_get_lavf_demuxers` (2)), or of `misc/` with callees of their own that have no contract (`mp_cancel_new`: 8 `pthread_*` functions) | 3 |

`fstatfs`, `poll`, `mp_cancel_get_fd` and `mp_cancel_wait` got contracts
(`equiv/Equiv/Host.lean`); `host_check.c`
(`docs/research/contract-check/`) checks what they say of glibc's ABI.
The rest were left:

* `mp_get_config_group`, `mp_log_new` and `mp_msg_set_max_level` have
  contracts of the world now ("mpv's options and loggers"), so the 12
  functions that stopped at `mp_get_config_group` are past it. None is
  generated yet. 9 (`stream_create_instance`, `stream_create_with_args`,
  `stream_create`, `open_output_stream`, `stream_read_file`,
  `stream_read_file2`, `stream_concat_open`, `stream_memory_open` and
  `load_cookies_from`) stop at the
  backends' `open2`, which `stream_create_instance` calls through
  `sinfo->open` and so takes as stated callees: `stream_aes_ctr.c`'s, the
  first, has no template (output through a pointer: the port returns
  `StreamOpenArgs`; the "Other shapes" section says why a template for
  it needs a relation for `special_arg` and a frame with allocations
  first), and it calls `av_aes_alloc`, and `stream_slice.c`'s calls
  `m_option_parse`, neither of which has a contract (below);
  `get_safe_protocols` and `get_unsafe_protocols`
  follow (`char **` against `Vec<Vec<u8>>`). Their theorems would also
  need `names` to relate the stream's `global` to the port's
  `MpvGlobal`, and the stream relation leaves `global` unrelated, as it
  leaves `cancel`. `mp_parse_icy_metadata` and `mp_icy_get_metadata` stop
  at `mp_tags_set_bstr`, `cookies_lavf` at
  `ta_talloc_asprintf_append_buffer`.
* `mp_tags_set_bstr` is mpv's (`common/tags.c`, outside both
  selections), and the port's is a pure function on `MpTags` (two vectors
  of byte vectors). A contract would relate C's `struct mp_tags` (two
  `char **` arrays and a count) in the model's memory to an `MpTags`
  value, a relation no template has; and its two callers return a
  `struct mp_tags *` against an `Option<MpTags>`, which has no template
  either. Emitting `common/tags.c` would give it a definition and leave
  the same missing relation.
* `m_option_parse` (`stream_slice.c`'s `parse_slice_range` and `open2`)
  is mpv's option parser. The port calls its own `parse_byte_size`,
  which logs through the world. A contract would relate a C callee
  outside the selection to one of the port's own functions that takes
  the world: neither kind the linker has (a libc contract names a pure
  model, a world contract a method of `Host`). It would also have to be
  checked against `options/m_option.c`'s byte-size parser; and `open2`
  then needs 20 stated callees, several with no template.
* FFmpeg's `av_free`, `av_aes_*` and `av_dict_free` have no method in the
  port's world. `avio_flush` has one, but `write_buffer` then reads
  `avio->error`, an object of FFmpeg's that the C model's memory does not
  hold, so what the contract should say of it is not clear.
* `errno` is the first of many callees of `stream_file.c`'s `open_f`
  (`open`, `fcntl`, `strtol`, `strstr`, the `pthread_*` functions), none
  of which the port's world has a method for. `getenv` has a contract
  now, and its caller, `stream_env.c`'s `open2`, stops at a template.
* `av_aes_*`: a contract would relate FFmpeg's `AVAES` object, which the
  model's memory does not hold, to the port's `AvAes` value, and
  `stream_aes_ctr.c`'s `priv` is not related yet. The port computes AES
  on values (`aes.rs`); FFmpeg's `AVAES` is a heap object with round keys
  and a pointer to its `crypt` function, which no relation covers, and
  `parse_url`'s parameter lists differ besides. `av_free` is reached in
  `stream_cb.c`'s `s_close` only through the call by C type to
  `stream_aes_ctr.c`'s `priv_destructor`.
* `vsnprintf`, through `bstr_xappend_asprintf` (`mp_icy_add_header`,
  `mp_icy_process`): it has a contract now ("The contract of
  `vsnprintf`"), but the contract names the port's `cprintf::vsnprintf`,
  which `stream/`'s translation does not have (the port of `stream/`
  formats with its own `printf.rs`), so the linker does not offer it
  there. The port's `stream/` functions do not call `cprintf` at all: a
  theorem would have to show that `bstr_xappend_asprintf`'s format and
  `printf.rs`'s pieces give the same bytes, which no tier derives.
* `ta_xmemdup` is now a runtime model, as `ta_xstrdup` is
  (`lean/Achates/Talloc.lean`; `check-stream-fast` checks it through
  `bstrdup`). Its callers stop at templates instead: `bstrdup` at
  allocation, `stream_memory.c`'s `open2` at output through a pointer.

Besides those 9, the 4 with a callee in a cycle and no contract (8 before: `free_stream`
and the `s_close` of `stream_aes_ctr.c`, `stream_concat.c` and
`stream_slice.c` listed `stream_aes_ctr.c`'s `priv_destructor`, a talloc
destructor of another C type, as a `close` callback, and it has no Rust
function of that name): `stream_get_proto_list`, `stream_print_proto_list` and
`stream_has_proto` (`get_safe_protocols` returns a `char **`, the port a
vector of vectors: no template), and `stream_control` (`stream_lavf.c`'s
`control` takes a `void *` argument, the port a `ControlArg`). The
generator states a callee in a cycle as its own theorem would state it,
and these two callees have no theorem to state, so they stay without a
contract until a template takes their shape.

The Rust side of every paired function is free of axioms now ("The
outside world").

### The outside world

rmpv 20f5e7b made the change this section proposed before. The port now
reaches everything outside `stream/` through one trait, `Host`
(`crates/stream/src/host.rs` in rmpv): the logger, `mp_cancel`, the
global context, the client's callbacks, the system calls, libavformat,
`cdouble`, and the freeing of a stream. Aeneas translates the trait as
`structure rmpv_stream.host.Host (Self : Type _)`, with one field per
method. A function that reaches the world takes `{H : Type _}
(hostHostInst : host.Host H) (h : H)` first, then its C parameters in C
order. A function that changes the world returns the new `H` right after
its C result. `RmpvStream.lean` has no axiom now (it had 111).
`RmpvMisc.lean` has 108 (110 before: `resize_append` changed).

**Pairing.** `host_params` (`src/equiv/world.rs`) drops the instance and
the state from the Rust parameters, and the generator drops the new
state from the Rust result, before it compares arities and shapes. A
theorem binds the world as `(H : Type) (inst : rmpv_stream.host.Host H)
(h : H)`, so it holds for every type of state, every instance and every
state. Its shape then says "and the outside world". 16 of the 40
`stream/` theorems take the world.

**Contracts.** The C side calls the same functions as parameters
(`[Ext.<name>]`, "Callees taken as parameters"). For each such callee
that the Rust side reaches as a method of the world, the theorem takes a
contract: a hypothesis that relates the C callee to the method of
`inst`. The contracts are in `equiv/Equiv/Host.lean`. `HOST` in
`src/equiv/links.rs` names them, with the words that each theorem's
documentation, `results.json` and `summary.txt` give. A theorem takes
only the contracts of the methods its Rust side reaches. `lseek` has two
contracts, `lseekSet` and `lseekEnd`, one for each way the C calls it.

Each contract has the form `∀ m h args, premises → Equal R (fun _ => f
args) m (g h args')`, where `f` is the C callee and `g` is the method.
Where the C callee returns, the method returns, and `R` relates the two
answers. Where the C callee is undefined, nothing is claimed. Where it
stops (`abort`), the method fails.

What a contract claims of memory: the C callee writes no byte of the
model's memory except in the buffer it is given. Each callee's
documentation guarantees this of the program's objects. Achates does not
model `errno` in these contracts (a theorem whose C side reaches
`__errno_location` takes contracts that do, since the nostate round:
"Status after the nostate round"). The world's own state (the kernel's, the logger's,
FFmpeg's) is not in the model's memory: the port keeps it in `h`, not in
its values, so a write there is no write of the model's memory. A C
function that reads `errno` after a call needs `__errno_location`, which
has no contract, so it gets no theorem (`stream_file.c`'s `open_f`).

| Contract | The C call | The method | Premises | Claims |
| --- | --- | --- | --- | --- |
| `mpMsg` | `mp_msg (log, lev, fmt, ...)` | `mp_msg` | `fmt` is a C string of the port's format bytes; the variadic arguments are the port's `CArg`s, one by one (`ArgsAre`) | returns where the method returns; writes no byte. The loggers are not related |
| `cancelTest` | `mp_cancel_test (c)` | `mp_cancel_test` | `c` and the port's handle name the same object, or both are NULL (`Named`) | the same answer; writes no byte |
| `fstat` | `fstat (fd, st)` | `fstat` | 144 writable bytes at `st` | returns 0 exactly where the method says it succeeded; writes only those 144 bytes; on success, `st_mode` (32 bits at byte 24) and `st_size` (64 bits at byte 48) hold what the method returns. On failure it says nothing of them |
| `read` | `read (fd, buf, len)` | `read` | the `len` bytes at `buf` are writable (`Writable`); `len` is from 0 to the length of the port's buffer | the same result `r` (the C `ssize_t` as the `int` the C side keeps), at most `len`; writes only the first `r` bytes at `buf`, and leaves there the first `r` bytes of the buffer the method gives back, which past them is the port's buffer as handed (`ReadInto`; `read_prefix_check.c`) |
| `write` | `write (fd, buf, len)` | `write` | `buf` holds the port's buffer; `len` is from 0 to its length | the same result; writes no byte |
| `lseekSet` | `lseek (fd, off, SEEK_SET)` | `lseek_set` | none | the same result; writes no byte |
| `lseekEnd` | `lseek (fd, 0, SEEK_END)` | `lseek_end` | none | the same result; writes no byte |
| `close` | `close (fd)` | `close` | none | returns where the method returns; writes no byte. The result is not compared: the C side does not read it |
| `avioSize` | `avio_size (c)` | `avio_size` | `names c k.id` | the same result; writes no byte but the context's own 208 (`avioSizeof`, since the opens round) |
| `avioSeek` | `avio_seek (c, off, SEEK_SET)` | `avio_seek` | `names c k.id` | the same result; writes no byte but the context's own 208 |
| `avioClose` | `avio_close (c)` | `avio_close` | `names c k.id` | the same result; writes no byte (the context it frees is FFmpeg's, not the model's) |
| `avioReadPartial` | `avio_read_partial (c, buf, size)` | `avio_read_partial` | `names c k.id`, and as `read`; `buf` lies in another block than the context | as `read`, and it may write the context's own 208 bytes |
| `configStream` | `mp_get_config_group (tp, global, &stream_conf)` | `get_stream_opts` | `tp` is NULL or a live talloc allocation (`TallocParent`); `names global gl.id` | keeps every block of the model's memory; returns a new talloc allocation under `tp`, with no destructor and no child the caller sees (`NewCopy`), whose `buffer_size` (64 bits at byte 0) and `load_unsafe_playlists` (a `bool` at byte 8) are the method's |
| `configAccessReferences` | `mp_get_config_group (tp, global, &demux_conf)` | `get_access_references` | as `configStream` | as `configStream`, with `access_references` (a `bool` at byte 72) |
| `configMetaCp` | `mp_get_config_group (tp, global, &demux_conf)` | `get_meta_cp` | as `configStream` | as `configStream`, with `meta_cp` (a `char *` at byte 152) pointing to the method's bytes and a NUL, in a new block that ends when the copy does (`NewTree`, since the net round) |
| `logNew` | `mp_log_new (tp, parent, name)` | `mp_log_new` | `name` is a C string of the port's bytes | returns where the method returns; writes no byte. The loggers are not related |
| `msgSetMaxLevel` | `mp_msg_set_max_level (log, lev)` | `mp_msg_set_max_level` | the same level | returns where the method returns; writes no byte |

The contracts of the calls that change FFmpeg's context, dictionary or
options are in modules of their own (`Equiv/Avio.lean`, `AvOpt.lean`,
`AvioSeek.lean`, `AvioOpen.lean`, `NetHost.lean`): "Status after the net round", the table
of the net round.

**mpv's options and loggers.** mpv's option system and its loggers are
the world's, as the kernel is. `mp_get_config_group (ta_parent, global,
group)` returns a copy of an option group, which the C side then reads as
memory; the port asks its world for the values (`get_stream_opts`,
`get_access_references`, `get_meta_cp`). So `mp_get_config_group` has
one contract for each group and method, and each contract takes the
group's static object of the emitted C (`Statics.g_stream_conf`,
`Statics.x_demux_conf`; `HostContract::args` in `links.rs`, with
`{c_root}` for the C namespace). A contract for every group at once would
claim two different copies for one call. The copy is new: every block of
the memory before the call is as it was, and the copy is a live talloc
block made by the call, under `ta_parent`, with no destructor and no live
block under it. In mpv the copy's child is the `m_config_cache`, whose
destructor unregisters it; that is the world's, so freeing the copy in
the model frees the block alone. The C `global` and the port's
`MpvGlobal` name the same global (`names`), whose options both read.
`mp_log_new` and `mp_msg_set_max_level` write no byte of the model's
memory: the log is the world's, as for `mp_msg`.
`docs/research/contract-check/config_check.c` links mpv's `libmpv.a`
(the build the emitted C is checked against) and, on two handles (one
with the four options set, one with the defaults), checks each member at
the offsets the contracts name, the copy's talloc parent (`ta_parent` and
NULL), that a canary under the same parent is unchanged after all five
calls, that the block of `meta_cp` ends when the copy does (net
round), and what the option's table takes and which blocks are new (opens
round): 62 checks, none differs. Planted offsets (byte 9 for
`load_unsafe_playlists`, 73 for `access_references`), the free of another
copy and a wrong parent differ on 6.

The choices behind them:

* **Both sides talk to the same world.** The port's world is abstract
  (every `H` and every instance), so a contract is a hypothesis about the
  world a theorem is applied to. It is not a claim about libc alone. Of
  the C callee alone, a contract says only where it may write. The rest
  of it couples the two sides: the same answer and, for `read`, the same
  bytes in the buffer, as when both make the same call on the same file.
  rmpv's one implementation (`crates/stream/src/real/`) makes that call
  (`nix::unistd::read` on `buffer[..len]`). An earlier version related
  only the first `n` bytes that `read` returned. That made the buffer
  template's claim false for a world that gives back other bytes after
  them.
* **A frozen world.** A contract holds for every state `h`. The C model
  keeps no state of the world, so a C callee answers as a function of its
  arguments and the memory. A theorem therefore covers every world that
  answers each call as a function of the call's arguments. Any one answer
  to one call comes from such a world, so a function that never calls the
  world twice with the same arguments loses nothing. A function that
  calls `read` twice with the same arguments would lose something: in the
  real world the second call can answer differently. No theorem proved
  here calls the world more than once.
* **Handles.** The C side's pointer to an object of the world (an
  `AVIOContext *`, a `struct mp_cancel *`) and the port's handle (a
  structure with an `id`) are related by `names`. A theorem takes `names`
  for every naming. `names p n` says that `p` and `n` name the same
  object. The C logger (`struct mp_log *`) and the port's (`MpLog`, a
  value) are not related: `mp_msg` answers nothing.
* **The handle a backend keeps.** `stream_lavf.c` keeps its
  `AVIOContext *` in `stream->priv`, and the port keeps the world's
  `AvioContext` in `Priv::Lavf`. `Backend_stream_lavf names m s v` says
  that the member points to an object, not NULL, that `names` relates to
  the port's handle. `world::HANDLES` names this backend, from the C:
  `open_f` sets `priv` only after `avio_open2` succeeded, and after it has
  read `avio->av_class`, so `priv` is not NULL there. A theorem about a
  function of that backend takes the predicate, and its contracts share
  its `names`. A Rust function that takes the state out with
  `core.mem.replace` (`close_f`) reaches the backend as one that matches
  on it does.
* **`mp_msg`'s variadic arguments** are related one by one, not through
  the text they print. The C side passes the format and its arguments.
  The port passes the same format's bytes and a slice of `CArg`. The same
  format with the same arguments prints the same text, so the contract
  claims nothing about `printf`'s formatting. `ArgIs` relates an integer
  of the same width and value, the same bits of a `double`, a string's
  bytes (NUL-terminated at the C pointer) or NULL, or a pointer of any
  value (`%p` prints an address the port does not have).
* **A length from 0.** `read`, `write` and `avio_read_partial` take the
  length as an `int` on both sides. On the C side, a negative `int`
  becomes a huge `size_t` (`read`, `write`), so the C callee could write
  past the buffer. The port's `buffer[..len as usize]` panics. The
  contracts leave a negative length out. The buffer template asks the
  same of the function's own length (`h_<buffer>_room`).

**Checked against the compiled C.**
`docs/research/contract-check/host_check.c` checks, against glibc 2.39 on
x86-64, what the contracts assume of the C ABI and of each call.
`struct stat` is 144 bytes, `st_mode` is a 32-bit member at byte 24, and
`st_size` is a 64-bit member at byte 48. `SEEK_SET` is 0 and `SEEK_END`
is 2, the values the emitted `seek` and `open_f` pass. On a file and a
pipe: `fstat` writes only the struct; `read` of 3 bytes writes only
those 3; `write` leaves its buffer as it was; `lseek` gives the offset
asked for, and -1 on a pipe. For the later contracts: `struct statfs` is
120 bytes with `f_type` a 64-bit member at byte 0, and `fstatfs` writes
only the struct and gives -1 on a closed descriptor; `struct pollfd` is 8
bytes with `revents` 16 bits at byte 6, `POLLIN` is 1, `poll` with one
entry leaves the second as it was, with two it writes only the
`revents` members, and it sets `POLLIN` on a pipe that holds a byte; 0.2
as a `double` is `0x3fc999999999999a`, the bits `cancelWait` passes.
`mp_cancel_get_fd` and `mp_cancel_wait` are mpv's (`misc/thread_tools.c`):
they read and write only the `mp_cancel` object, which the world holds,
not the model's memory.
`docs/research/contract-check/read_prefix_check.c` checks `ReadInto`, the
claim of `read` and `avio_read_partial` since the reads round: over a
buffer filled with a mark, `read` on a file, at its end, on a pipe and
on a closed descriptor, and `avio_read_partial` on a context over bytes
in memory, each return at most the length asked for, and leave the mark
in every byte past their count. A planted
bug, a call that writes one byte past its count (`-DPLANTED_BUG`), makes
it fail.

**The step.** `host_call` (`Equiv/Host.lean`) is a step of the struct
tier: the tier's loop tries `struct_step` last, and `Equiv.Host` extends
it. The step applies where the C side's next step calls a callee that the
theorem has a contract for, at a known memory, and the Rust side's next
step calls the world. It applies the contract (`host_step`, or
`host_step_last` where the C side returns the call's answer, as
`stream_lavf.c`'s `get_size` does). The C side's `ub` agrees with
anything, and its stop agrees with the world's failure.
Otherwise both sides go on from answers the contract relates. The step
finds the contract's premises among the hypotheses. It names the answers
and takes them apart (the world's tuple, through `Aeneas.Std.uncurry`).
Where the contract says that the call wrote nothing, it carries every
fact the C side read before the call to the memory after it: a read, a
region, an optional C string, a `bstr`, a defined access.

**Locals handed to the world.** `stream_file.c`'s `get_size` makes a
`struct stat` on its stack, leaves it undefined, and hands it to `fstat`,
which writes only there (`UnchangedIn` of its 144 bytes). The steps for
this are in `equiv/Equiv/Locals.lean`, and a theorem imports them where a
body its C side reaches hands a local to a callee left a parameter
(`hands_local`, `src/equiv/world.rs`):

* The new block is undefined already, so `Mem.undefine` leaves the
  memory as it is (`run_undefine_new`), and the contract's room
  (`Writable`) follows from the block's size (`local_room`).
* The call sits inside the block of the function's locals (its body, then
  `Mem.popFrame`); `local_assoc` brings it to the front, where `host_call`
  takes it.
* The world's answer `(ok, st_mode, st_size)` is taken apart
  (`local_pairs`), and `fstat`'s facts about the struct are taken once the
  C side has tested the result for 0 (`local_post`).
* The call writes only in a block made after the caller's blocks, so it
  keeps them (`Kept`, `CStr.Kept` of the two memories' blocks).
  `local_carry` carries every fact about them past the call and to the
  memory where the function ends its locals, and drops the old ones,
  which no later step reads. Without that, the closers proved each member
  of `Rel_stream` again through the call and the end of the locals, and
  the proof ran out of its 4M heartbeats.
* At the end, the memory is the caller's but for the regions the
  statement names, through the block made, the call and the block's end
  (`local_frame`).

With these, `stream_file.c`'s `get_size` is proved at the struct tier in
84 s (1.6M heartbeats), with Lean's three axioms only. Two more C functions hand a
local to the world, `stream_file.c`'s `fill_buffer` (its `struct pollfd`
to `poll`) and `check_stream_network` (its `struct statfs` to
`fstatfs`), so their theorems, and those that reach them, import the
steps too. Both stay open: each has a loop after the call (`read`
retried, the table of network file systems walked), which these steps
do not reach.

**Results.** Of the 40 theorems that take the world (16 before
`mp_round_next_power_of_2` was emitted and `fstatfs`, `poll`,
`mp_cancel_get_fd` and `mp_cancel_wait` got contracts), 8 are proved (6
before `Equiv/Locals.lean` and `Equiv/Dispatch.lean`), each on its first
try at the struct tier, with Lean's three axioms only:

| Theorem | Outcome | Contracts it assumes |
| --- | --- | --- |
| `stream_file.c`'s `seek` | proved (59k heartbeats) | `lseekSet` |
| `stream_file.c`'s `write_buffer` | proved (42k) | `write` |
| `stream_file.c`'s `s_close` | proved (57k) | `close` |
| `stream_lavf.c`'s `seek` | proved (63k) | `avioSeek` |
| `stream_lavf.c`'s `get_size` | proved (41k) | `avioSize` |
| `stream_lavf.c`'s `close_f` | proved (40k) | `avioClose` |
| `stream_file.c`'s `get_size` | proved (1.6M) | `fstat` |
| `stream_get_size` | proved (3.6M at the chain tier, "A stream that wraps another"; 2.7M at the struct tier before, with the wrappers' contracts) | `fstat` and `avioSize` |
| `stream_lavf.c`'s `fill_buffer` | open | `avioReadPartial` |
| the `get_size` of `stream_aes_ctr.c` and `stream_slice.c` | proved now, at the chain tier | `fstat` and `avioSize` |
| `check_stream_network` | open | `fstatfs` |
| `stream_file.c`'s `fill_buffer` | open | `fstat`, `read`, `poll`, `cancelGetFd`, `cancelWait`, `msg` |
| 22 more of `stream.c` and the wrapping backends (the table "Contracts each theorem assumes" above) | open | those of the callees they reach |
| `stream_read_unbuffered` | open | `write`, `avioReadPartial` and `cancelTest`; the `fill_buffer` of `stream_aes_ctr.c`, `stream_concat.c`, `stream_file.c` and `stream_slice.c`, and `stream_lavf.c`'s `write_buffer`, as their own theorems state |
| `stream_write_buffer` | open | the same but `cancelTest` |
| `stream_cb.c`'s `fill_buffer`, `seek` and `get_size` | open | none |

What a proved theorem says, for `stream_lavf.c`'s `seek`: for every type
of world state, every instance of `Host`, every state and every naming
`names`, and every memory where `s` points to a `struct stream` related to
the port's `v` (`Rel_stream`) whose `priv` points to the context that
`names` relates to the port's `AvioContext` in `Priv::Lavf`
(`Backend_stream_lavf`): if mpv's `avio_seek` agrees with the world's on
every context both name (`contract_avio_seek`), then `seek (s, newpos)`
and the port's `seek` agree. Where the C returns `r`, the port returns `r`
too, with a new world and a stream that the C struct is related to in the
memory after the call, and the C call wrote no byte outside the struct's
224. Where the C is undefined, nothing is claimed; where it stops, the
port fails.

What stopped the 10 open before the last change, by what they need. Four
are proved now (`stream_file.c`'s `get_size`, `stream_get_size`, and the
`get_size` of `stream_aes_ctr.c` and `stream_slice.c`):

| Theorems | What stops them |
| --- | --- |
| `stream_file.c`'s `get_size` | Proved now. It was a call that writes into a local: the C side's `struct stat` is a local (`Mem.alloca`, then `Mem.undefine`), and `fstat` writes into it. `Equiv/Locals.lean` has the steps ("Locals handed to the world") |
| `stream_lavf.c`'s `fill_buffer` | A call that writes into the caller's buffer: `avio_read_partial` writes into `buffer`, so the stream's reads must be carried across `UnchangedIn`, with the buffer apart from the stream (`Apart_stream`). `local_carry` takes only a call that writes in blocks made after the caller's. Without that carry the tier runs out of heartbeats (4M, 290 s) |
| `stream_get_size`, `stream_read_unbuffered`, `stream_write_buffer` | Calls through a function pointer. The cases that get their definitions read the backend's state through `priv`, and these theorems took no backend predicate, and the struct tier had no step for a callee's theorem. Both are in now (`Backends_stream_<member>`, `callee_call`: "Calls through a function pointer"), and `stream_get_size` is proved. `stream_write_buffer` calls `s->write_buffer` in a loop, which the struct tier has no rule for (goals left, 212 s). `stream_read_unbuffered`'s `mp_cancel_test` needs `names` for `stream->cancel`, which no relation gives; it runs out of heartbeats first (372 s) |
| the `get_size` of `stream_aes_ctr.c` and `stream_slice.c` | Proved now. They read their inner stream from their record (`p->inner`), which no relation covered (`Rel_priv_stream_slice` leaves `inner` out; `stream_aes_ctr.c`'s record has no relation), and call `stream_get_size` on it, in a cycle with the dispatcher. The chain relates the inner stream, and one induction over it closes the cycle ("A stream that wraps another") |
| `stream_cb.c`'s `fill_buffer`, `seek` and `get_size` | They call the client's callbacks through pointers the C model does not know: `unsupported`, which agrees with nothing. Achates now resolves such a call only over functions of a compatible C type, and `size_fn` has none, so the call is `unsupported` at once. A contract cannot help: the call is not a call of an external callee |

Of the 24 new ones, `check_stream_network` reaches its loop,
`stream_resize_buffer` runs out of heartbeats, and `stream_skip_bom`,
`stream_seek_skip`, `stream_concat.c`'s `fill_buffer` and `stream_seek`
stop at "`simp` failed: maximum number of steps exceeded" in the struct
tier's first steps (`stream_seek` since it takes its backends' theorems,
"Calls through a function pointer"). The tier ends the rest with goals
left after its loop (0.3M to 2.5M heartbeats, 3.4M for
`stream_seek_unbuffered`, which takes them too). Before it kept the join points that branch, the
other `stream.c` functions except `stream_seek_unbuffered` (out of
heartbeats), `stream_slice.c`'s `fill_buffer` and the `seek` of
`stream_aes_ctr.c`, `stream_concat.c` and `stream_slice.c` stopped at
that `simp` too. The dispatchers' needs above apply to every one of them that calls
through `s->fill_buffer` or `s->seek`.

## Result in one paragraph (first run)

Of the 174 C functions of the emitted project (141 of `misc/`, 33 header
helpers), **120 pair** by the naming rule with a function that has a body in
the Aeneas output (in the first run; 122 now that all of `misc/` is
emitted), with no mismatch of the rule. **36 theorems are
generated**, in four shapes; 84 paired functions are not, each with its
reason (57 because the C side takes an external function as a parameter,
24 because no template covers their shape, 3 because the C side is not
emitted). **13 of the 36 are proved without a person**: 1 at tier 0, 9 at
tier 1, 3 at tier 2 (`bstrcmp`, `bstr_startswith` and `bstr_equals`, by
general memory, pointer-equality and `memcmp` lemmas), none by hand. Every
proof is kernel-checked: `#print axioms` gives `propext`,
`Classical.choice` and `Quot.sound` only. `h_to_i` needs 4.2 million
heartbeats and came with the larger tier 1 budget. **23 are open**: 10 for
a loop (8 C loops, 2 Rust recursions), 3 for static tables, 3 for a C
string argument, 2 for memory forms tier 2 does not cover, 4 for the tier 2
budget, 1 for arithmetic. Each theorem is tried at the tier predicted from
its shape, at most twice, in a pool of four Lean processes, and the outcome
is cached: a run from an empty cache takes 916 s (1,173 s before the
pointer-equality rule, 2,550 s before the search), and with nothing
changed about 20 s. **No port bug was found.** `bstr_equals` compares two
`start` pointers, which C lets the memory layout decide when one is one
past the end of its object; the C model now leaves that answer to a type
class, `Adjacency`, and the theorem is proved for every answer (it was
false while the model called the case `unsupported`). The rate is 13 of 36
generated (36%), 13 of 122 paired (11%); the proved functions are the
character tests, `h_to_i`, two Unicode table helpers that compute without
the table, and the three `memcmp`-based comparisons.

## What "proved equal" means

Every generated theorem has the same form:

```lean
theorem f (m : Achates.Mem) <arguments and their hypotheses> :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ <r and y correspond>)
      (fun fuel => <C f> fuel <C arguments>) m
      (<Rust f> <Rust arguments>)
```

`Equal R c m r` (in `equiv/Equiv/Basic.lean`) says: there is a fuel bound
`n` such that for every fuel `≥ n`, running the C side from memory `m`
*agrees* with the Rust result. Agreement is one of three things:

* the C side returns a value `a` and memory `m'`, the Rust side returns
  `ok b`, and `R a m' b`; or
* the C side reaches undefined behaviour (`Equiv.Undefined`); then nothing
  is asked of the Rust side, which may return a value or fail; or
* the C side stops at a failed `assert` or `abort`, and the Rust side fails
  (`fail e`, any `e`).

Nothing else agrees. In particular a C run that reaches `unsupported` (the
model does not know what the C does there) or runs out of fuel never agrees
with anything. So the theorem says: on every input where the C is defined,
the C returns exactly when the Rust returns `ok`, with corresponding
results, and the C asserts or aborts exactly when the Rust panics. Where the
C is undefined the theorem says nothing about the Rust: the C standard puts
no requirement on such a run, and a safe port often defines it (for example
`bstr_splice` with `start > len` returns an empty slice where the C forms a
pointer past its object). Until this rule was loosened, undefined C had to
be matched by a Rust failure, and `bstr_splice` was false for that reason.

The conventions, one by one:

* **Integers.** A C integer and an Aeneas integer correspond when they have
  the same bits (`Equiv.i32` and friends are `⟨x.bv⟩`). A C `char` passed
  where the port takes `u8` is the same byte (`Equiv.charU8`). A C `int`
  truth value corresponds to a Rust `bool` only when it is exactly 0 or 1
  (`r = Equiv.ofBool y`), not merely nonzero.
* **Failure.** A C assertion failure and `abort` correspond to any Rust
  failure; the kinds are not matched. C undefined behaviour corresponds to
  anything. C `unsupported` and out-of-fuel agree with nothing.
* **Fuel.** The bound is existential and must hold for all larger fuel, so a
  result that appears only for some fuels does not count. Every proof so far
  takes the bound 0: no proved function has a loop on the C side.
* **Memory, unchanged.** `Unchanged m m'`: every block that existed before
  the call is identical after it, and every block the call added is dead
  (its locals were freed and it kept no allocation). This is the frame
  condition for functions with no output through memory, which are all the
  generated ones.
* **A byte slice and memory.** `Region m p bs`: `p` is an object pointer
  (never NULL, never an integer cast to a pointer) into a live block of `m`
  that holds the bytes `bs` from `p` on.
* **A `bstr` argument.** `IsBstr m v s`: the 16-byte aggregate `v` (`struct
  bstr { unsigned char *start; size_t len; }`), read as the C model reads
  its members, has `start = p`, `len = |s|`, and `Region m p s`. This
  excludes a `bstr` with a NULL start. The port maps a NULL `bstr` to the
  empty slice, but in the C model `NULL + 0` is undefined (C17), so for
  every function that computes `start + i` the theorem would be false on a
  NULL empty `bstr`; such a `bstr` is outside every generated theorem.
* **A `const char *` argument.** `IsCStr m p s`: `Region m p (s ++ [0])`.
  The slice may itself contain a NUL; both sides then stop at the first one,
  which is the port's documented convention ("content ends at the first NUL
  or the end").
* **A `bstr` result** (a view into an argument): `IsBstr m' r y`, the C
  view denotes the bytes of the Rust slice. Aeneas slices have no position,
  so the position of the view inside its argument is not compared, although
  the differential tests compare it.
* **Static objects.** A C function that reads string literals or tables gets
  the hypothesis `StaticsReady init m`: the memory starts with the blocks
  `init`, the selection's own `Statics.init`, builds.

What "proved equal" does **not** cover:

* **The memory layout.** Where C leaves the answer to the layout (whether
  a pointer one past the end of one object equals a pointer into another,
  C11 6.5.9p6), the C side takes `[Adjacency]` (`backend-report.md`,
  "Pointer equality and the layout"), and so does the theorem: `theorem
  bstr_equals [Achates.Adjacency] (m : Achates.Mem) …` holds for every
  `Adjacency`, so for every layout. Two generated theorems take it,
  `bstr_equals` and `bstr_equals0`.
* **Externals.** In the first run no generated theorem had an external C
  function (one the emitted code takes as a type-class parameter): 57
  functions were not generated for that reason. Now a theorem gives each
  such callee its emitted definition where one exists, and otherwise
  assumes a contract, a hypothesis that relates the callee to the port's
  version of it. The theorem's documentation lists each contract, and so
  does the `stream/` section ("Callees taken as parameters"). What a
  proved theorem with a contract says holds only where the callee does
  what its contract says.
* **The C model's named assumptions.** `bstrcmp` and `bstr_startswith`
  call the runtime's `memcmp`, which returns the difference of the first
  differing bytes (`cmp-byte-difference` in `pilot/misc/status.json`).
  The port's `clib::memcmp` returns the same difference, so the theorems
  compare the exact value. Against real glibc, whose magnitude varies, only
  the sign is meaningful, and the theorem is about the model.
* **Aeneas's library and axioms.** The Rust side is Aeneas's Lean, trusted
  as a model of the Rust. No proved theorem reaches an Aeneas axiom.
* **Everything the backend report lists under trust** (clang's reading of
  the source, the ABI facts, the runtime's semantics, sequential
  execution) holds for the C side here too.
* **`usize` width.** The theorems never fix `System.Platform.numBits`; they
  use only that a slice is shorter than 2^64.

Preconditions are all of the three kinds above (`IsBstr`, `IsCStr`,
`StaticsReady`), generated from the C prototype. None is hand-written, and
no theorem excludes an input value (a range of an integer, say): C's
undefined behaviour on values is related to Rust failure instead of being
assumed away.

## The bridge project

`equiv/lakefile.toml` requires the runtime (`../lean`) and the Aeneas
library, and builds both generated sides as libraries of its own:
`pilot/misc` as `Misc` and `rmpv/pilot/misc-lean/MiscRec` as `MiscRec`.
Both of their Lake packages are named `misc`, which Lake cannot require
twice; building them as libraries of the bridge solves that without editing
either. No other clash came up: neither side's namespace is opened in the
bridge, and every name is written qualified (both have `U8`, `I32` and a
`Result`-like monad). The runtime still uses no Mathlib; only the bridge
does.

From clean, with the rmpv pilot's Mathlib reused through a symlink (see
`equiv/README.md`), `lake build` takes about 4 minutes on 4 cores, 3.5 of
them for `MiscRec.RmpvMisc`.

## The generator

`achates equiv --compile-commands … --select misc/ --c-project pilot/misc
--rust-lean …/MiscRec/RmpvMisc.lean --lake-dir equiv [--prove]` (`make
equiv` now adds `--select common/common.c:mp_round_next_power_of_2`).

**Name mapping.** For each function in `pilot/misc/status.json` (141 of
`misc/` and 33 header helpers), the Rust name is
`rmpv_misc.<file stem>.<snake case of the C name>`: `misc/bstr.c` and
`misc/bstr.h` give module `bstr`, `ucdLookup` gives `ucd_lookup`. If that
name is missing, the generator looks for the snake-case name in any module
and reports it as a mismatch of the naming rule. The rule finds all 120 pairs it can: every C function that has a Rust
function with a body in the Aeneas output is found under the predicted
name, and the fuzzy search finds no Rust function under another module.
The 54 not paired are: the 33 threaded functions of `dispatch.c`,
`thread_pool.c`, `thread_tools.c` and `rendezvous.c` and the 9 inline
helpers of `threads-posix.h` (not ported, or `Mutex`/`Condvar` rejected by
Aeneas); `bstr_sscanf`, `bstr_xappend_asprintf`, `bstr_xappend_vasprintf`
(variadic, not ported); `bstrtod` and `mp_rand_next_double` (an `f64`, left
out of Aeneas); `ta_oom_p`, `ta_oom_s` and glibc's `bsearch` (header
helpers the port has no counterpart for). The port's `-loops-to-rec`
output has no axiom for a function of `misc/`, so "an Aeneas declaration
without a body" never occurs.

**Templates.** The C side's Lean signature says `Agg` or `Ptr` but not what
they are, so the generator also reads the C prototype through the front end
(`frontend::load`). An argument pair is one of: an integer or `_Bool` with
the same width (and the `char`/`u8` case); a `struct bstr` and a `&[u8]`; a
`char *` and a `&[u8]`. A result pair is: integers of the same width; an
`int` and a `bool`; a `struct bstr` and a `&[u8]`. Anything else, and any
pair whose parameter lists differ in length, is reported as "no template
yet" with the pair that failed. A Rust tuple result (the port returns
updated `&mut` values in a tuple) is the shape "output through a pointer",
for which no template is written yet. A C function that takes a talloc
parent or a logger was "allocation", also not covered; a parent now has a
template ("Allocation under a talloc parent").

Generated, by shape (an argument kind appears once however many arguments
have it):

| Shape | Theorems |
| --- | ---: |
| bstr arguments, scalar result | 8 |
| C string and bstr arguments, scalar result | 7 |
| scalar arguments, scalar result | 7 |
| scalar arguments, truth value result | 6 |
| bstr arguments, bstr view result | 3 |
| bstr and scalar arguments, bstr view result | 2 |
| bstr and scalar arguments, scalar result | 1 |
| C string arguments, scalar result | 1 |
| C string arguments, bstr view result | 1 |
| **Generated** | **36** |

Not generated, by reason:

| Reason | Functions |
| --- | ---: |
| The C side takes external functions as parameters | 57 |
| No template: output through a pointer (`bstr *` in/out, a `void` C function that writes its argument, a pointer to `uint64_t` or `mp_rand_state`, the JSON writer's output `bstr`; the Rust side returns the new value) | 9 |
| No template: `mpv_node` trees (`node_init`, `node_map_get`, `node_map_bget`, `equal_mpv_value`, `equal_mpv_node`) | 5 |
| No template: parameter lists differ (the JSON reader's `char **` cursor is a slice and an offset in Rust, so 1 C parameter is 2 Rust ones; `bstr_split*` return the rest through a pointer) | 6 |
| No template: allocation (a talloc parent: `resize_append`, `bstr_xappend`, `bstr_decode_hex`) | 3 |
| No template: `ms_bom_guess` returns a pointer to a static string, Rust an `Option` of a slice | 1 |
| The C side is not emitted (`mp_match_lang`, `node_array_add`, `node_map_badd`) | 3 |
| **Paired, not generated** | **84** |

These counts are of the first run (commit 2c72b0d). Since then the three
functions are emitted, and `ta_xstrndup` and `ta_xstrdup` are runtime
models instead of parameters (`docs/backend-report.md`): the run recorded in
`equiv/results.json` pairs 122 functions and does not generate 86, with
their reasons in `equiv/summary.txt`. The 36 generated theorems are the
same.

Of the 57 with externals, 25 need only one of six pure functions the port
has its own version of: `strncasecmp` (9), `memrchr` (8, one with
`strncasecmp` too), `mp_log2` (6), `strtoll`, `strcasecmp`,
`mp_round_next_power_of_2`. The rest need talloc string functions
(`ta_xstrndup`, `ta_xstrdup`, `ta_asprintf`), `errno`, the file system, the
clock or the random source.

## The proof tiers

Each tier is one fixed script, written by the generator as the proof of a
theorem, with the list of definitions to unfold (both functions and every
non-recursive definition they reach), and a heartbeat budget of its own
(see "Budgets"). A theorem counts as proved only when Lean reports no
error inside it **and** `#print axioms` for it lists only `propext`,
`Classical.choice` and `Quot.sound`.

* **Tier 0** (`equiv_tier0`): unfold, simplify with the rewriting lemmas,
  one closer.
* **Tier 1** (`equiv_tier1`): the same rewriting (`equiv/Equiv/Simp.lean`)
  turns every primitive of both sides into an `if` over bit-vectors (a C
  signed overflow check and an Aeneas `tryMk` both become
  `BitVec.saddOverflow`, C and Rust comparisons both become `BitVec.sle` or
  `≤`), then `split`s every `if` on either side, drops each branch whose
  path condition is contradictory, and closes each leaf. The closer `bvk`
  turns bit-vectors into natural numbers and calls `omega`.
* **Tier 2** (`equiv_tier2`): takes the representation hypotheses apart and
  symbolically executes the C side's memory on the caller's memory extended
  by the call's locals: `s_alloca`, `s_storeBytes`, `s_load`, `s_add` (each
  with a side condition the simplifier computes from the block the pointer
  designates), `write_fresh'` (a struct stored into a fresh local reads
  back as itself), `region_frame` (a caller's region survives the call's
  pushes and stores), `s_popFrame` and the `unchanged` script for the frame
  condition, all in `equiv/Equiv/Mem.lean`; and `memcmp` on both sides:
  `run_memcmp` (the runtime's `memcmp` over two regions of `n` bytes
  returns the first byte difference of the two prefixes; proved with
  `run_bytesAt` and `run_checkRange` in `equiv/Equiv/Libc.lean`) and
  `memcmp_ok` (the port's `clib.memcmp_loop`, an Aeneas `partial_fixpoint`
  recursion, returns the same value; proved by induction in
  `equiv/Equiv/Port.lean`); and pointer equality (`sym_step_eq`, see
  "Pointer equality: `s_eq`"), with `s_loadAgg` for a struct read back from
  a local.

  Tier 2 used to have a first entry with the memory lemmas only
  (`equiv_tier2_mem`), so that the report could say which lemmas closed
  what. On the measured run it proved nothing (the memory-and-`memcmp`
  entry closes everything it could) and took 717 s of wall time, five of
  its tries running out of budget; it is gone.
* **Tier 3** (hand-written per theorem): none. Nothing in the counts below
  was written for one function.

## The search

A run used to try every tier in turn on every theorem still open, all of
a tier's theorems in four files, each tier waiting for its slowest file
before the next began. The measured run (before this change) took 2,550 s:
the four tiers took 631, 453, 717 and 705 s of wall time, the four cores
were busy only 50–64% of each, and 73% of the 5,829 Lean-seconds went to
14 tries that used their whole budget on 8 theorems. The first tier-2
entry (memory lemmas only) proved nothing.

Now each theorem gets at most two **tries**. A try is one theorem, one
tier's script and that tier's budget, in a Lean file of its own
(`equiv/attempts/<theorem>_T<tier>.lean`, about 2–5 s of import before the
proof). A pool of `--jobs` workers (4) takes tries from one queue, so no
try waits for another: a theorem's second try is queued, at the front, as
soon as its first ends. The first tries are queued longest first by the
time the cache last recorded for each theorem; a theorem the cache has
never seen goes first, as possibly the longest.

### Which tier first

The generator knows, before any Lean runs, how the statement passes memory
and what both sides reach. The first try's tier:

| What the generator knows | First tier | Why |
| --- | --- | --- |
| A `bstr` argument | 2 | The only script that takes `IsBstr` apart and executes the C side's memory |
| Scalars only, and no `if`, `match` or bind (`←`) in any definition either side reaches | 0 | Nothing to split |
| Anything else: scalars with a branch or a step that can fail; C strings without a `bstr` | 1 | Tier 1 splits; tier 2's script cannot start without a `bstr` hypothesis, and tier 1 gets furthest on the rest |

A bind counts as a branch because the rewriting turns every step that can
fail (a C shift's undefined case, an Aeneas `tryMk`) into an `if`:
`ucdToCharacterWidth` has no `if` in its source, but its shift has one
after rewriting, and tier 0 fails on it.

Against the measured run, the rule picks the tier that proved each of the
11: `ucdGraphemeDone` (one comparison, no bind) at tier 0; the seven
`ctype.h` tests and `ucdToCharacterWidth` at tier 1; `bstrcmp` and
`bstr_startswith` at tier 2. It also moves `mp_isalnum` straight to tier
1, where the old run reached it only after 303 s out of budget at tier 0,
and keeps `ucdLookup` (out of budget at tier 0 in 213 s, an unsolved
static-table goal at tier 1 in 24 s) off tier 0.

Loops, static tables and Aeneas axioms do not change the first tier: the
first try is what tells whether a tier gets anywhere, and it costs at most
the tier's budget.

### What a failure says about the second

The runner reads the theorem's errors from `lean --json`: whether one is
out of heartbeats, whether the first is `unsolved goals`, and what the goals
left mention. Then (`src/equiv/search.rs`, `decide`):

First, what no tier has, whatever the failure — no second try:

| Found | Reason recorded |
| --- | --- |
| The Rust side reaches an Aeneas axiom | Aeneas axiom reached |
| The C side reaches a loop (a recursive or fuelled definition) | loop: a C loop needs a fuel bound and an invariant |
| The goals name a Rust recursion other than `clib.memcmp_loop` (tier 2's lemma) and `clib.strlen_loop` (counted as a C string) | loop: a Rust recursion needs an induction |
| The C side reads static objects, or the goals name `Statics.` | memory: static tables against Aeneas constants |

Then the failure itself:

| Failure | At | Second try |
| --- | --- | --- |
| Out of heartbeats | tier 0 | tier 1 (tier 2 with a `bstr` argument): tier 0 does not split, tier 1's leaves are smaller |
| Out of heartbeats | tier 1, `bstr` argument | tier 2 |
| Out of heartbeats | tier 1 without a `bstr`, or tier 2 | none: budget at the top tier for its shape |
| Goals left mention memory (`StateT.run`, `Mem.`, `Region`, `IsBstr`, `memcmp`) or a C string (`IsCStr`, `strlen`) | tier 0 or 1, `bstr` argument | tier 2 |
| The same | tier 2, or no `bstr` argument | none: a C string, or a memory form tier 2 does not cover |
| Goals left with an `if` or `match` | tier 0 | tier 1 |
| A script step fails before the end (`unfold`, `casesm`) | below tier 2, `bstr` argument | tier 2 |
| Anything else | | none: arithmetic or unfolding the closer does not finish, or a script that does not apply |

A tier is never repeated and never lower than the one that failed, and no
theorem gets a third try: if the second try's failure points to a tier not
yet tried, the theorem stays open with "2 tries made; tier N would be
next". A genuinely false statement cannot be told from a closer that gives
up (no tier uses `bv_decide`, whose counterexamples said so), so it falls
under the last row. The unit tests check this mapping on twelve first
errors of the measured run (`src/equiv/testdata/failures.json`).

## Budgets

Each tier has its own `maxHeartbeats`, set per theorem (`equiv_budget N
in`, in `Equiv/Tactic.lean`, which also logs the heartbeats the theorem
used; `Proved.lean` has `set_option maxHeartbeats N in`). The numbers come
from two measurements.

**What the proofs use.** The 11 proofs of the measured run, each under
Mathlib's `#count_heartbeats` (four Lean processes at once on 4 cores):

| Theorem | Tier | Heartbeats | Seconds |
| --- | --- | ---: | ---: |
| `ucdGraphemeDone` | 0 | 316 | 0.0 |
| `ucdToCharacterWidth` | 1 | 1,529 | 0.3 |
| `mp_isspace` | 1 | 24,314 | 2.2 |
| `mp_isupper` | 1 | 28,618 | 3.7 |
| `mp_isdigit` | 1 | 29,324 | 2.5 |
| `mp_islower` | 1 | 29,327 | 3.3 |
| `mp_tolower` | 1 | 263,432 | 25.4 |
| `mp_isalpha` | 1 | 406,258 | 57.9 |
| `mp_isalnum` | 1 | 3,069,294 | 251.9 |
| `bstr_startswith` | 2 | 34,944 | 3.0 |
| `bstrcmp` | 2 | 261,936 | (first in its file, with the import) |

**What more budget buys.** The 8 theorems that ran out of the old 4
million, each once in its own file with no heartbeat limit
(`#count_heartbeats` sets none), four at a time, stopped by wall time:

| Theorem | Tier | Result | At |
| --- | --- | --- | --- |
| `h_to_i` | 1 | **proved**, 4,184,577 heartbeats | 384 s, 2.0 GB |
| `is_valid_partial_sequence` | 2 | ran to its end, **unsolved goals** (a memory goal), 9,077,521 heartbeats | 677 s |
| `bstr_splice` | 2 | not finished | stopped at 1,800 s (about 22 million), 3.2 GB |
| `bstrcmp0` | 2 | not finished | stopped by hand at 672 s with 8.9 GB, growing |
| `bstr_equals` | 2 | not finished (before the pointer-equality rule; with it, proved in 1.81 million) | killed by the kernel for memory at 721 s (about 6 GB) |
| `bstr_equals0` | 2 | not finished | killed by the kernel for memory at 501 s |
| `mp_isalnum` | 0 | not finished | stopped at 1,206 s (about 14 million), 2.5 GB |
| `ucdLookup` | 0 | not finished | stopped at 1,205 s (about 14 million), 2.8 GB |

**The rate.** Heartbeats per second per Lean process, four processes on
the 4 cores: 12,200 (`mp_isalnum`, 3.07 million in 252 s), 13,400
(`is_valid_partial_sequence`, 9.08 million in 677 s), 10,900 (`h_to_i`,
under memory pressure); the old run's budget-outs, 4 million in 210–345
s, give 11,600–19,000. The cold run below logs both for every try; over
its 17 tries of 20 s or more, less 3 s of import each, the rate is 9,300 to
15,200 and 12,000 on average, the figure the budgets are converted with.

**The budgets**, the most a try at each tier is allowed:

| Tier | Old | New | About | Basis |
| --- | ---: | ---: | ---: | --- |
| 0 | 4,000,000 | 400,000 | 30 s | Its one proof uses 316. A theorem it runs out on goes to tier 1, which splits and is cheaper on it: `mp_isalnum` is proved at tier 1 with 3.07 million, while at tier 0 it had not closed after 1,206 s (about 14 million), and `ucdLookup` had not either (tier 1 fails on it at once, on its static tables). |
| 1 | 4,000,000 | 8,000,000 | 11 min | The largest proof, `h_to_i`, needs 4.18 million (about 5.5 min); 8 million admits proofs up to about twice that, and 11 minutes is the most one try may take in a run that should end in about a quarter of an hour. `h_to_i` uses 2.0 GB, so four such tries fit. |
| 2 | 4,000,000 | 4,000,000 | 5 min | Its proofs use at most 262 thousand. Of the five that ran out, none closed with 1.5 to 5 times more; `is_valid_partial_sequence` reached the end of the script and left a goal, and three grew past 5 GB within about twice the budget's time, which four tries at once on 16 GB do not survive. Raising it buys nothing measured and risks the run; 4 million is the most four tries at once can afford. |

No tier uses `bv_decide` or `native_decide`; the kernel-only rule is
unchanged.

## The cache

`equiv/tiers.json` (committed) holds, per theorem, what its last search
found: the key, the tier that proved it or the reason it is open, every
try (tier, budget, heartbeats used, seconds, result, first error) and, for
a proof, its `#print axioms` message. The run reads it at the start and
writes it at the end; `--no-cache` skips the reading, so every theorem is
searched, and the file is still written. The run also writes it each
time a theorem's last try ends, with that theorem's new entry and every
other entry as it was, so a run cut short (the machine restarted) keeps
what it searched, and the next run takes those theorems from the cache.
Each write goes to a file beside it, renamed over `tiers.json`, so a run
stopped while it writes leaves the cache it wrote before.

**The key** is a SHA-256 (`src/equiv/sha256.rs`; no crate in the lock file
has one, and the function is short and fixed, checked against the FIPS
180-4 examples) over:

* the search's version (a constant bumped when the prediction, the
  failure mapping or the try limit changes), the attempt header, and every
  tier's label, script and budget;
* `lake env lean --version`, and the Lake project's `lean-toolchain`,
  `lakefile.toml` and `lake-manifest.json` (which pins Mathlib);
* every Lean file of the path packages the manifest names (the Achates
  runtime in `lean/`, the Aeneas library) and of `equiv/Equiv/` except the
  generated `Proved.lean`;
* the theorem's statement, its unfold list, and the text (header and body)
  of every C and Rust definition it reaches, transitively, as the
  generator's `reach` finds them; for a theorem that assumes
  `StaticsReady`, also everything the selection's `Statics.init` reaches.

So a change to a callee's body, even a comment, changes the key of every
theorem that reaches it and of no other; a change to a tier script, a
budget, the runtime or the toolchain changes every key. The two generated
sides enter only through the definitions reached, so an unrelated change
to `pilot/misc` or to the Aeneas output searches nothing again. Before the
search the run builds the modules the attempts import (`lake build
Equiv.Tactic Equiv.Lemmas Misc MiscRec`): `lake env lean` loads whatever
`.olean` files exist, and the key hashes sources, so the two must agree.

**On a hit** (the entry's key is the theorem's key now):

* **Open**: the theorem is not run; it is reported open with the cached
  reason and tries, marked "cached". An open entry always means that two
  tries were spent or no tier would help, and the search does not depend
  on wall time: budgets are in heartbeats, which vary by a few in a million
  between runs of the same try (`h_to_i`: 4,185,098 and 4,185,101), so a
  rerun with the same key gives the same result unless a theorem needs
  within that margin of its budget. A try whose Lean process stopped
  without a report (killed, out of memory) says nothing about the
  theorem. Its entry is kept, so that the outputs can be written from
  the cache again (the pilot tests do), but it is never taken as the
  outcome: the next search runs the theorem again
  (`cache::Entry::stopped`).
* **Proved**: the theorem is not run either. Its proof is written into
  `Proved.lean` with the cached tier's script and budget, followed by

  ```lean
  /-- info: 'Equiv.Gen.bstrcmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
  #guard_msgs (whitespace := lax) in
  #print axioms Equiv.Gen.bstrcmp
  ```

  with the message the run accepted, and `make equiv` always ends with
  `make equiv-build`, which builds `Proved.lean`. A proof that no longer
  checks is an error there, and so is a change of its axioms. So the build
  checks every cached proof with the same two conditions the run applies
  (no error, only Lean's own axioms), and running it again in the search
  would only check it twice. `achates equiv --prove` alone, without the
  build, does not check cached proofs.

On a miss the theorem is searched from its predicted tier; the stale
entry's time still orders the queue.

## Timings

All on the same 4 cores, `make equiv` with `--jobs 4`, timed through a
`lake` wrapper that stamps every message of every Lean run:

| Run | Total | Search | Build of `Proved.lean` | Tries | Lean-seconds | Workers busy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Before (four tiers in turn, four files each) | 2,550 s | 2,520 s | not rebuilt | 125 | 5,829 | 50–64% per tier |
| Cold: empty cache, before the pointer-equality rule | 1,173 s | 814 s | 357 s | 36 | 2,696 | 85% |
| Cold: empty cache, with it | 916 s | about 640 s | 273 s | 36 | 2,004 | |
| Cold again, after a change to the runtime package only (recorded in `equiv/results.json`) | 618 s | 618 s | not rebuilt | 36 | 1,936 | |
| Warm: cache present, nothing changed | 19 s | no try | not rebuilt | 0 | 0 | |
| One reached definition changed (search only) | 285 s | 285 s | see below | 6 | 381 | |

**Cold, with the pointer-equality rule.** Every theorem took one try at its
predicted tier; 13 are proved, the 12 of before and `bstr_equals` (tier 2,
117 s, 1.81 million heartbeats, where it ran out of 4 million in 358 s
before). `bstr_equals0` still runs out (273 s): its C side stops in
`bstr0` before it reaches the comparison (see "Results"). Lean-seconds fell
from 2,696 to 2,004, most of it `bstr_equals` (358 s to 117 s) and tries
that ran faster on this run's machine load (`h_to_i` 347 s to 272 s,
`mp_isalnum` 253 s to 194 s, with the same heartbeats to within a few
hundred). Three runs from an empty cache gave the same outcomes and the
same heartbeats to within 60: one before an unused lemma was
removed from `Equiv/Mem.lean` (939 s), the one in the table (916 s), and
one after the check harness in the runtime package gained its two
`Adjacency` instances (618 s: every key depends on every Lean file of the
runtime package, so all 36 were searched again, but `Proved.lean` came out
the same and was not rebuilt). `equiv/results.json` and `tiers.json` are
from the last; its per-theorem times are those of the table in "Results".

**Cold, before.** Every theorem took one try at its predicted tier, and the
prediction was the tier that proved it for all 12. The longest tries are
the five tier-2 budget-outs (`bstr_splice`, `bstrcmp0`,
`is_valid_partial_sequence`, `bstr_equals`, `bstr_equals0`, 278–365 s each),
`h_to_i` (347 s) and `mp_isalnum` (253 s): together 2,300 of the 2,696
Lean-seconds. With no cache there is no cost estimate, so tries start in the
generator's order; `bstr_equals0` and `bstr_equals` start last, at 436 and
456 s, and end the search at 814 s. The 12 proofs pass the same axiom check
as before. Two runs from an empty cache gave the same outcomes and keys;
the heartbeats of a try differ by a few in a million between them
(`h_to_i`: 4,185,098 and 4,185,101).

`Proved.lean` now takes 357 s to build, most of it `h_to_i` (the theorems of
the file are checked in parallel, the longest sets the time). The axiom
checks are at the end of the file: placed after each theorem, `#print
axioms` waited for each proof in turn and the build took 722 s. `make
equiv-build` rebuilds it only when it or an import changed.

**Warm.** All 36 entries hold. The run parses the C, computes the keys,
runs no Lean on a theorem, writes the same `Proved.lean` (so the build has
nothing to do) and leaves `tiers.json` unchanged.

**One definition changed.** A comment added to the body of the C side's
`mp_isupper` (in `pilot/misc/Misc/Misc/Ctype_h.lean`) changed the keys of
the six theorems that reach it: `mp_isupper`, and through it `mp_tolower`,
`mp_isalpha`, `mp_isalnum` (via `mp_isalpha`), `mp_natural_sort_cmp` and
`mp_is_url`. Only those were searched, `mp_isalnum` first (its cached 253
s, the longest), with the same outcomes as before; the search took 285 s,
`mp_isalnum` alone 260 of them. The comment was then reverted (and the
cache with it). In a real change the build afterwards also rebuilds the
changed module and `Proved.lean`, about 6 more minutes.

## Results

| | Count |
| --- | ---: |
| C functions (141 of `misc/` and 33 header helpers) | 174 |
| Paired with a Rust function with a body | 122 |
| Theorems generated | 36 |
| Proved at tier 0 | 1 |
| Proved at tier 1 | 9 |
| Proved at tier 2 | 3 |
| Proved at tier 3 (by hand) | 0 |
| **Proved** | **13** |
| Open | 23 |

Compared with the run before `Adjacency`, `bstr_equals` is proved (tier 2,
127 s and 1.81 million heartbeats in the recorded run)
and nothing proved before is lost; the twelve others are proved at the
tier they were proved at before, with the same heartbeats to within a few
hundred (`bstrcmp` 263,294 then 251,299: the leaf closer's `rfl` is now
reducible, see "Pointer equality: `s_eq`"). No other theorem changed
outcome or open reason. Compared with the run before this search,
`h_to_i` is proved (tier 1, with the larger budget).

Open, by what blocks them (the reason the search recorded, from the first
try's error and what both sides reach; checked by reading each first
error):

| Category | Count | Functions |
| --- | ---: | --- |
| Loop: a C loop needs a fuel bound and an invariant | 8 | `bstrcspn`, `bstrspn`, `bstr_find`, `bstr_lstrip`, `bstr_strip`, `mp_natural_sort_cmp`, `mp_is_url`, `bstr_find0` |
| Loop: a Rust recursion needs an induction (`memchr_loop`, `strchr_loop`; the C side calls a model) | 2 | `bstrchr`, `mp_path_is_absolute` |
| Memory: static tables against Aeneas array constants | 3 | `bstr_strip_linebreaks`, `ucdLookup`, `ucdGraphemeJoins` |
| Memory: a C string argument (`strlen` has no lemma; no script takes `IsCStr` apart) | 3 | `bstr0`, `bstr_endswith0`, `bstr_startswith0` |
| Memory: a form tier 2 does not cover (`bstr_cut`: a `bstr` result built in a local and read back, which needs `decode ∘ encode` for pointers and `size_t`; `bstr_endswith`: pointer arithmetic on a caller's region) | 2 | `bstr_cut`, `bstr_endswith` |
| Budget: out of tier 2's 4 million heartbeats (with more, `is_valid_partial_sequence` leaves a memory goal; the others do not finish or exhaust memory, see "Budgets"). `bstr_equals0` stops before its comparison, in `bstr0`: the compound literal's `Mem.undefine`, the store of the `char *` and `strlen` have no rule, as for the C string theorems below | 4 | `bstr_splice`, `bstrcmp0`, `is_valid_partial_sequence`, `bstr_equals0` |
| Arithmetic: a shift by a variable amount (the bind over the C shift's `if` is not lifted) | 1 | `rotl_u64` |

`bstr_endswith0` and `bstr_startswith0` were sorted under Rust recursions
before: their goals name `clib.strlen_loop`, which is the C string's
`strlen`, and `bstr_endswith`'s only loop is `clib.memcmp_loop`, which tier
2 has a lemma for.

Time: see "Timings". The 13 proofs check in 273 s (`Equiv.Proved`), most of
it `h_to_i`, once the project is built.

Per function (the generated 36), from the recorded run:

| C | Rust | Shape | Result |
| --- | --- | --- | --- |
| `bstrcmp` | `bstr.bstrcmp` | bstr arguments, scalar result | tier 2 (1 try, 20 s) |
| `bstrchr` | `bstr.bstrchr` | bstr and scalar arguments, scalar result | open after tier 2 (1 try, 4 s): loop: a Rust recursion needs an induction |
| `bstrcspn` | `bstr.bstrcspn` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 5 s): loop: a C loop needs a fuel bound and an invariant |
| `bstrspn` | `bstr.bstrspn` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 4 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_find` | `bstr.bstr_find` | bstr arguments, scalar result | open after tier 2 (1 try, 16 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_lstrip` | `bstr.bstr_lstrip` | bstr arguments, bstr view result | open after tier 2 (1 try, 3 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_strip` | `bstr.bstr_strip` | bstr arguments, bstr view result | open after tier 2 (1 try, 4 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_splice` | `bstr.bstr_splice` | bstr and scalar arguments, bstr view result | open after tier 2 (1 try, 290 s): budget: out of heartbeats at the top tier for its shape |
| `bstr_strip_linebreaks` | `bstr.bstr_strip_linebreaks` | bstr arguments, bstr view result | open after tier 2 (1 try, 23 s): memory: static tables against Aeneas constants |
| `h_to_i` | `bstr.h_to_i` | scalar arguments, scalar result | tier 1 (1 try, 252 s) |
| `bstr0` | `bstr.bstr0` | C string arguments, bstr view result | open after tier 1 (1 try, 3 s): memory: a C string argument (no script takes `IsCStr` apart; `strlen` has no lemma) |
| `bstr_cut` | `bstr.bstr_cut` | bstr and scalar arguments, bstr view result | open after tier 2 (1 try, 22 s): memory correspondence |
| `bstr_endswith` | `bstr.bstr_endswith` | bstr arguments, scalar result | open after tier 2 (1 try, 5 s): memory correspondence |
| `bstr_endswith0` | `bstr.bstr_endswith0` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 15 s): memory: a C string argument (no script takes `IsCStr` apart; `strlen` has no lemma) |
| `bstr_startswith` | `bstr.bstr_startswith` | bstr arguments, scalar result | tier 2 (1 try, 5 s) |
| `bstrcmp0` | `bstr.bstrcmp0` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 278 s): budget: out of heartbeats at the top tier for its shape |
| `mp_isspace` | `ctype.mp_isspace` | scalar arguments, truth value result | tier 1 (1 try, 4 s) |
| `mp_tolower` | `ctype.mp_tolower` | scalar arguments, scalar result | tier 1 (1 try, 18 s) |
| `mp_isupper` | `ctype.mp_isupper` | scalar arguments, truth value result | tier 1 (1 try, 5 s) |
| `bstr_startswith0` | `bstr.bstr_startswith0` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 12 s): memory: a C string argument (no script takes `IsCStr` apart; `strlen` has no lemma) |
| `ucdLookup` | `codepoint_width.ucd_lookup` | scalar arguments, scalar result | open after tier 1 (1 try, 16 s): memory: static tables against Aeneas constants |
| `ucdGraphemeJoins` | `codepoint_width.ucd_grapheme_joins` | scalar arguments, scalar result | open after tier 1 (1 try, 7 s): memory: static tables against Aeneas constants |
| `ucdGraphemeDone` | `codepoint_width.ucd_grapheme_done` | scalar arguments, scalar result | tier 0 (1 try, 2 s) |
| `ucdToCharacterWidth` | `codepoint_width.ucd_to_character_width` | scalar arguments, scalar result | tier 1 (1 try, 3 s) |
| `is_valid_partial_sequence` | `codepoint_width.is_valid_partial_sequence` | bstr arguments, scalar result | open after tier 2 (1 try, 201 s): budget: out of heartbeats at the top tier for its shape |
| `mp_isalnum` | `ctype.mp_isalnum` | scalar arguments, truth value result | tier 1 (1 try, 196 s) |
| `mp_isalpha` | `ctype.mp_isalpha` | scalar arguments, truth value result | tier 1 (1 try, 30 s) |
| `mp_isdigit` | `ctype.mp_isdigit` | scalar arguments, truth value result | tier 1 (1 try, 4 s) |
| `mp_islower` | `ctype.mp_islower` | scalar arguments, truth value result | tier 1 (1 try, 4 s) |
| `mp_natural_sort_cmp` | `natural_sort.mp_natural_sort_cmp` | C string arguments, scalar result | open after tier 1 (1 try, 19 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_equals0` | `bstr.bstr_equals0` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 275 s): budget: out of heartbeats at the top tier for its shape (for every `Adjacency`) |
| `bstr_equals` | `bstr.bstr_equals` | bstr arguments, scalar result | tier 2 (1 try, 127 s) (for every `Adjacency`) |
| `mp_path_is_absolute` | `path_utils.mp_path_is_absolute` | bstr arguments, scalar result | open after tier 2 (1 try, 4 s): loop: a Rust recursion needs an induction |
| `mp_is_url` | `path_utils.mp_is_url` | bstr arguments, scalar result | open after tier 2 (1 try, 21 s): loop: a C loop needs a fuel bound and an invariant |
| `bstr_find0` | `bstr.bstr_find0` | C string and bstr arguments, scalar result | open after tier 2 (1 try, 30 s): loop: a C loop needs a fuel bound and an invariant |
| `rotl_u64` | `random.rotl_u64` | scalar arguments, scalar result | open after tier 1 (1 try, 9 s): arithmetic or unfolding |

## Worked example: `bstrcmp`

The statement, as generated (`equiv/Equiv/Proved.lean`):

```lean
set_option maxHeartbeats 4000000 in
theorem bstrcmp (m : Achates.Mem) (str1 : Achates.Agg) (s_str1 : Aeneas.Std.Slice Aeneas.Std.U8)
    (h_str1 : Equiv.IsBstr m str1 s_str1) (str2 : Achates.Agg)
    (s_str2 : Aeneas.Std.Slice Aeneas.Std.U8) (h_str2 : Equiv.IsBstr m str2 s_str2) :
    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = (Equiv.i32 r))
      (fun fuel => Misc.Misc.Bstr_c.bstrcmp fuel str1 str2) m
      (rmpv_misc.bstr.bstrcmp s_str1 s_str2) := by
  equiv_tier2 [Misc.Misc.Bstr_c.bstrcmp, rmpv_misc.bstr.bstrcmp, rmpv_misc.clib.memcmp]
```

In words: for any memory and any two `bstr` values that are views of two
byte slices (non-NULL starts, live memory holding the bytes), mpv's
`bstrcmp` as Achates emits it returns exactly the `i32` the port's
`bstrcmp` returns, never stops, and leaves the caller's memory as it was.
`#print axioms` gives `propext, Classical.choice, Quot.sound`.

What the script does, on this function:

1. Takes `IsBstr` apart: each `bstr` gives its start pointer `p`, the fact
   that its `len` member reads as the slice length, and `Region m p s`;
   adds `|s| < 2^64` for each slice.
2. Unfolds both functions and the port's `clib.memcmp` (which is the loop
   applied to 0).
3. Executes the C side: two 16-byte locals are allocated at block numbers
   `|m|` and `|m|+1`; `str1` and `str2` are stored into them
   (`s_storeBytes`, `write_fresh'`); each `str.len` load reads the length
   back (`s_load` and `decode_bstr_len`); each `if` on lengths is split, on
   both sides, and a branch whose conditions contradict (the C side says
   `len1 ≠ 0`, the Rust side says `str1.is_empty()`) is dropped by `omega`.
4. At the C `memcmp` call, `run_memcmp` applies: the two regions are still
   there in the memory with the locals (`region_frame`, by the `frame`
   script), and the count is `min(len1, len2)`, at most each length. On the
   Rust side `memcmp_ok` applies with the `min` the port computes. Both
   give `firstDiff` of the same two prefixes; this is where the loop is,
   inside `memcmp`, on both sides.
5. The remaining `if`s compare the `memcmp` result with 0 and the lengths;
   each leaf is `Unchanged m m'` (the two locals are dead after
   `popFrame`; the `unchanged` script) and an equality of two `i32`s that
   simplification closes.

The general lemmas, proved once: `run_bytesAt` (induction over the byte
indices: each `p + i` stays in the block and each byte read is the slice's
byte), `run_checkRange`, `run_memcmp`, `memcmp_loop_ok` (induction on the
bytes left: equal bytes step to `i + 1`, the first different pair returns
`a - b`, which cannot overflow `i32` for two bytes), and the memory lemmas
above. The same script, unchanged, proves `bstr_startswith`.

## Pointer equality: `s_eq`

Before this rule, tier 2 had no step for `Ptr.eq`, so symbolic execution of
`bstr_equals` stopped at `str1.start == str2.start`, and the closing
`simp` tried to evaluate the comparison on unknown pointers by unfolding
the memory arrays (in the diagnostics: 221,000 unfoldings of `Bool.rec`,
335,000 of `Bool.casesOn`, 96,000 of `Array.toList`); the try ran out of 4
million heartbeats, and without a limit it passed 7 GB. The rule, proved
once in `equiv/Equiv/Mem.lean`:

```lean
theorem s_eq [Adjacency] {m : Mem} {b b' : Nat} {o o' : Int}
    (h : LiveOk m b) (h' : LiveOk m b') :
    (Ptr.eq (.obj b o) (.obj b' o')).run m =
      .ok (if b = b' then o == o' else
        if o = (blockOf m b).data.size ∨ o' = (blockOf m b').data.size
        then Adjacency.meets b o b' o' else false, m)

theorem s_eq_frame [Adjacency] {m m' : Mem} {b b' : Nat} {o o' : Int}
    {bs cs : List Aeneas.Std.U8} (hp : Region m (.obj b o) bs) (hq : Region m (.obj b' o') cs)
    (hf : ∀ i, i < m.blocks.size → m'.blocks[i]? = m.blocks[i]?) :
    (Ptr.eq (.obj b o) (.obj b' o')).run m' =
      .ok (if b = b' then o == o' else
        if o = ((m.blocks[b]?).getD default).data.size ∨ o' = ((m.blocks[b']?).getD default).data.size
        then Adjacency.meets b o b' o' else false, m')
```

`s_eq` is for two pointers into live blocks of the current memory, the
call's own locals included (`LiveOk` is computed by the simplifier, as
`AccessOk` is for loads). `s_eq_frame` is for the pointers of two regions
of the caller's memory, which is what `IsBstr` and `IsCStr` give, in a
memory that keeps the caller's blocks (the same `frame` condition
`run_memcmp` uses); the sizes are the caller's blocks', written out rather
than through `blockOf`, because a condition the simplifier rewrites inside
an `if` is one `split` then fails on. Neither unfolds the memory: both
come from `run_live` on each pointer.

The tier 2 step `sym_step_eq` (`equiv/Equiv/Lemmas.lean`) applies them.
For regions it first names each region pointer's block and offset
(`obj_region`: `Region m p bs` with `p` a variable becomes `Region m (.obj
b o) bs` everywhere, by `region_obj`). After the rewrite, `eq_cases` turns
the result into an `if` of constant results:

```lean
if b = b' then (if o = o' then .ok (true, m) else .ok (false, m))
else if o = s ∨ o' = s' then
  (if Adjacency.meets b o b' o' = true then .ok (true, m) else .ok (false, m))
else .ok (false, m)
```

so that the script's `split` takes the comparison apart where the next
statement binds it, before the statements after it are executed on both
branches (executing them first made the goal too large for `split`'s own
simplification). Each `if` is split like any other, `Adjacency.meets` too;
a split's `b = b'` is substituted, so that the two regions are seen to be
at the same place. In each case the C code then tests a constant
(`!true`, `!false`), which the simplifier evaluates.

The leaves need two facts, proved once as general lemmas and added to every
leaf by `region_facts` (which tries them on each pair of regions):

* `region_same'`: two regions of the same memory, at the same block and
  offset, of the same length, hold the same bytes. With `firstDiff_self`
  (`memcmp` of a list with itself is 0), this closes the leaf where the C
  returns `true` because the starts are equal and the port compares the
  bytes.
* `region_end_or`: of two regions of the same length, one starting at the
  end of its block, both are empty. This closes the leaf where the C
  returns `true` because the layout says the starts meet, and the port
  compares two empty slices.

Where `meets` is `false`, or neither start is at an end, the C compares the
bytes with `bstrcmp` as the port does, and the leaves are those of the
`bstrcmp` proof.

The new leaves needed four smaller changes to the script, each general:
`s_loadAgg` (a struct read back from a local, here the `bstr`s passed on
to `bstrcmp`) with `extract_all`; `frame` and `unchanged` for locals pushed
after others were written (`Array.getElem_modify`, `Array.size_modify`);
`Bool.not_true`, `Bool.not_false` and their kin in the simplifier's set;
and `rfl` at reducible transparency in the leaf closer, because at default
transparency it began to evaluate the `memcmp` results of leaves that
`region_facts` and `simp_all` close. None changed the outcome of another
theorem.

`bstr_equals` (the statement takes `[Achates.Adjacency]`) is proved at tier
2 by the unchanged generated script `equiv_tier2 [...]` in 117 to 129 s
over three runs, with 1.81 million heartbeats (4 million allowed): 0.73 million for symbolic
execution, which ends in 16 leaves, and 1.07 million to close them (each
with its frame condition over up to four locals: the two of `bstr_equals`
and the two of the `bstrcmp` it calls); measured in a copy of the theorem
with marks between the steps. `#print axioms`:
`propext`, `Classical.choice`, `Quot.sound`.

`bstr_equals0` takes a C string; its C side calls `bstr0`, whose
compound literal is a local declared without initialiser (`Mem.undefine`),
then stores the `char *` into it and calls `strlen`. Tier 2 has no rule for
any of the three, so it stops there, before the comparison, and the leaf
closer runs the budget out on the unexecuted goal. It needs the C string
lemmas of "What blocked the open theorems", item 2, not more for pointer
equality.

## Mismatches

None of the 23 open theorems has a counterexample, and the tiers found
none of them false.

Until this revision one was false for a reason that was not a difference
between the programs: **`bstr_equals`, two empty views whose starts are the
ends of two different blocks.** mpv's

```c
static inline bool bstr_equals(struct bstr str1, struct bstr str2)
{
    if (str1.len != str2.len)
        return false;
    return str1.start == str2.start || bstrcmp(str1, str2) == 0;
}
```

compares the two start pointers. When one points one past the end of its
object and the other into a different object, C11 6.5.9p6 lets the result
depend on the layout, and the C model stopped with `unsupported "comparison
of a one-past-the-end pointer with a pointer to another object"`, which
agrees with nothing; real C and the port both return `true` there (two
empty strings compare equal either way). The model now returns the
layout's answer, `Adjacency.meets`, and the theorem takes `[Adjacency]`, so
it says: for every layout, `bstr_equals` and the port agree. It is proved
(next section). `bstr_equals0`, which calls `bstr_equals`, takes
`Adjacency` too and is open for its C string argument, not for this.

Real counterexamples could not have been produced the other way, by
evaluating both sides: the Aeneas output is `noncomputable` (its loops are
`partial_fixpoint`s over an interaction tree), so `#eval` runs only the C
side. The differential tests of the port (12.8 M inputs) remain the
evidence for the 24 open ones.

## What blocked the open theorems

Each category with what would unblock it, and the estimated share of
`misc/` it would add (counts of generated theorems, then of paired
functions it would make generatable):

1. **Loops, 10 of the 24 open** (and the C-string ones of item 2 also need
   the Rust `strlen_loop`). The missing lemma is a simulation rule
   between the runtime's `Fuel.loop` and an Aeneas recursion: given a
   relation between the two loop states, an invariant and a measure that
   decreases, the loops agree with fuel at least the measure. It has to be
   proved once (by induction on the measure) and then instantiated; the
   invariant is the part a tier cannot guess. For the `bstr` loops here the
   invariant is "the index is the same on both sides and at most the
   length", which a template per loop shape (index walk over a slice,
   `while (*p)` over a string) could state mechanically. The Rust-only
   recursions (`memchr`, `strchr`) need a lemma per library function, like
   `memcmp_ok`. Estimate: 8 to 10 more theorems.
2. **Memory forms, 5** (3 C strings, `bstr_cut`, `bstr_endswith`), and
   behind the budget, `bstr_splice` and the `0` variants. A lemma that `decode` inverts `encode` for pointers
   and `size_t` (for `bstr` results built in locals: `bstr_cut`, and
   through it `bstr_splice`, `bstr_lstrip`, `bstr_strip`); `run_strlen`
   with a Rust `strlen_loop` lemma for C string arguments (`bstr0`,
   `bstr_equals0`, `bstrcmp0`, `bstr_startswith0`, `bstr_endswith0`,
   `bstr_find0`); pointer arithmetic on a caller's region with
   `region_drop` (for `bstr_endswith`). Estimate: 6 to 9.
3. **Static tables, 3.** The C tables are blocks that `Statics.init`
   fills; the Rust tables are Aeneas `Array` constants. One lemma per
   table, proved by evaluation (`decide` over a few thousand entries),
   would relate them. Estimate: 3.
4. **Budget, 4, all at tier 2.** `bvk` (natural numbers and `omega`) is
   much slower than `bv_decide`: `h_to_i` was proved in 30 seconds with
   `bv_decide`, and now takes 4.2 million heartbeats (347 s) with `bvk`
   under tier 1's larger budget. The four tier-2 ones do not close with
   more budget ("Budgets"): `is_valid_partial_sequence` then reaches the end
   of the script with a memory goal, and the others grow in memory faster
   than they progress. They need the memory lemmas of item 2 (`bstrcmp0`,
   `bstr_equals0`: `strlen`; `bstr_splice`: `decode ∘ encode`) or a
   smaller symbolic state, not heartbeats. Estimate: 0 to 3 by budget
   alone, none measured.
5. **Not generated, 84 paired functions.** Templates for output through a
   pointer (9, and 3 more with `bstr_split*`) and correspondence assumptions for six pure externals (25)
   are the two largest; both are mechanical. With them, about 70 of the
   120 paired functions would be stated instead of 36.

## Can these proofs be generated rather than written?

**Statements: yes, mechanically, for the shapes covered.** The 36
statements come from the C prototype, the two Lean signatures and a fixed
template per argument and result kind; nothing in them was written for one
function, and they elaborate against both sides without change. The
conventions they encode (bit-for-bit integers, UB ↔ panic, unchanged
caller memory, `bstr`/C string as regions) were enough for every
`misc/` function whose arguments are scalars, `bstr`s and C strings. The
limits are the shapes, not the method: output through pointers, trees of
`mpv_node`, allocation and externals need templates or assumptions that
are just as mechanical but not written yet.

**Proofs: at a low rate today, 13 of 36 (36%), and only for loop-free
functions.** Scalar functions with branches and arithmetic go through a
fixed script (tier 1, 9 of the 13 scalar ones; tier 0 the tenth). Loop-free functions over
`bstr`s go through once the memory lemmas exist (tier 2), and those lemmas
are general: the same script proved `bstrcmp`, `bstr_startswith` and
`bstr_equals`, and it would prove any function whose C side only stores
its arguments, loads members, compares pointers and calls `memcmp`. Nothing with a C loop is proved.

**What would raise the rate**, in order of yield: (1) a loop simulation
lemma and invariant templates for the two loop shapes of `misc/` (index
walk, NUL walk), the largest single gain; (2) the three memory lemmas
named above; (3) a kernel-checked bit-vector decision procedure, since the
fastest one (`bv_decide`) is not kernel-checked and was not counted; (4)
the output-through-pointer template and external correspondences, which
add statements rather than proofs. With (1) and (2) the generated rate
would plausibly reach 25 to 30 of 36; a person would still be needed for
the invariants of the irregular loops (`mp_natural_sort_cmp`,
`bstr_decode_partial_utf8`).

The cost of the attempt is worth stating: about 15 minutes of machine
time for a run from an empty cache (20 before the pointer-equality rule,
42 before the search was changed), most of it six tries that use or
nearly use their whole budget and the build of `h_to_i`; a run with
nothing changed takes about 20 seconds. The tier 2 lemmas took the largest part of the work (the symbolic
memory steps, the frame conditions and the `memcmp` inductions on both
sides).

## Problems met on the way, for whoever continues

* **`bv_decide` is not a kernel proof.** Tier 1 first used `bv_decide` and
  closed 10 of the 13 scalar theorems. `#print axioms` then showed
  `….bv_decide.ax_…` axioms on every one: `bv_decide` checks its LRAT
  certificate with compiled code, which is the trust `native_decide` asks
  for. Those proofs are not counted; the closer is now `bvk`
  (bit-vectors to naturals, then `omega`), which is kernel-checked and much
  slower.
* **A Lean run stops at 100 errors.** Lean's `maxErrors` default ends the
  elaboration of a file after the 100th error and reports nothing about
  the theorems after it. An early version of the runner counted those
  theorems as proved (no error in their span); seven false "proofs" came
  from it before the per-theorem `#print axioms` check was added. Every
  attempt file now raises `maxErrors` and the runner requires the axiom
  report.
* **Error recovery hides failures.** A failing `by` block inside a `rw`
  argument is logged and replaced by `sorry`, so `first | rw [h (by tac)] |
  …` takes the first branch even when `tac` fails. The tier scripts state
  side conditions as goals of the rewrite and close them with `case`,
  which fails properly.
* **The merge of the main branch** (runtime `ff754db`: `Mem.alloc` takes
  the block number before the push and refuses allocations of 2^26 bytes
  or more) changed one lemma, `run_alloc`, whose hypothesis is now
  `size < Mem.allocLimit`, and the `s_alloca` step of tier 2. No generated proof needed a change: the
proved set before the merge, counting only kernel-checked proofs, was
`bstrcmp`, `bstr_startswith`, `ucdGraphemeDone` and `ucdToCharacterWidth`,
and all four are proved after it. The run after the merge, with the
kernel-only closer, adds the seven `ctype.h` functions.
* **More budget can cost memory before it buys time.** Run without a
  heartbeat limit, three tier-2 theorems grew past 5 GB (one to 8.9 GB) in
  about twice the old budget's time, and the kernel killed two of them
  while four ran at once on 16 GB. A budget is also a memory bound.
* **`#print axioms` serialises a file.** Lean checks the theorems of a file
  in parallel, but `#print axioms` waits for the proof it names; one after
  each theorem made `Proved.lean` build in 722 s instead of 357 s. The
  axiom checks are at the end of the file.
* **No Achates bug was found.** No change to the emitter or the runtime was
  made in this worktree.
