# Equiv: notes for whoever continues

State: `misc/` 127 of 127 generated theorems proved, one for each of
the 127 C functions paired with a Rust function, three of them at the
allocation tier (a talloc parent, `docs/equiv-report.md`, "Allocation
under a talloc parent"), `eat_c` through a cursor into a C string
(`char **`, "Status after the pointers round"), `node.c`'s two
comparisons of `mpv_node` trees (`equal_mpv_node`, `equal_mpv_value`,
"Status after the trees round"), through a relation of tagged trees and
an induction over their depth, `ms_bom_guess`, a loop over static
tables of strings, and `mp_path_strip_trailing_separator`, a C string
written in place and given back ("Status after the tables round"), and
`bstr_eatend`, which writes the `len` of a `bstr` through a pointer
alone ("Status after the views round"), `eat_ws` and
`json_skip_whitespace`, loops that move a cursor, and `mp_basename`, a
`char *` into its C string argument ("Status after the C strings
round"), and `bstr_decode_partial_utf8`, a loop that moves a `bstr`
through a pointer and returns from inside it, with `bstr_decode_utf8`,
which takes it as a step on its local copy of a `bstr` and copies the
copy back ("Status after the loops round"), `bstr_xappend`, a
`struct bstr` whose talloc buffer grows ("Status after the appends
round"), `split_ext`, which measures a view from the start of its
argument, with `bstr_split_tok`, which stores into two `bstr`s through
pointers ("Status after the splits round"), `node_map_get` and
`node_map_bget`, lookups in a tree's keyed list that give a node or
NULL against the port's `Option` ("Status after the results that are
NULL or related round"), `mp_get_ext`, which takes `split_ext`'s
theorem as a step at NULL ("Status after the callers round"),
`add_indent`, a loop that grows a talloc buffer with `bstr_xappend`'s
theorem as the step of each pass ("Status after the growth round"), and
`mp_strip_ext` and `mp_split_proto`, which hand a callee a local of
their own, `mp_split_proto` between two callees with a loop ("Status
after the locals round"), and `bstr_decode_hex`, a loop that fills a
talloc array it allocated before, and `mp_append_utf8_bstr`, libavutil's
`PUT_UTF8` into a local array that a callee appends to a talloc `bstr`,
with their copies in `stream/`, and `mp_path_exists` and
`mp_path_isdir`, which hand a C string to the world's `stat` with a
local `struct stat`, at the struct tier ("Status after the misc3 round"),
and `bstrtoll`, which hands `strtoll` a C string it copied into a local
array, and `bstr_split`, a count of its own before callees with a loop
("Status after the misc4 round"), and `bstr_find_in_list0`, a walk of a
list of C strings that returns where a callee first accepts one, with
`bstr_in_list0`, which takes it as a step ("Status after the lists2
round"), and `mp_rand_next`, a struct whose member is an array of
integers, `mp_rand_in_range32`, a loop that draws until a number is in
range, `bstr_lower`, a `bstr` written in place, `resize_append`, room
made in a talloc buffer the port does not take, `mp_getcwd`, with
`errno` as a word of the model's memory and a buffer that grows until
the world's answer fits, and `mp_path_join_bstr` and `mp_path_join`,
two paths joined with `ta_asprintf` ("Status after the nostate round"),
and `node_init`, the maker of one node of a tagged tree, written through
a pointer with its list or byte array allocated under the parent node's
pointer ("Status after the tree round"), and `node_array_add`, which
grows the array of a tree's list with talloc, has `node_init` write the
next element and returns its address against the port's index, through
a relation that says where a list's array lies and a library theorem
for the whole function ("Status after the tree2 round"), and
`mp_parse_escape`, an escape taken off a `bstr` through a pointer and
appended to a talloc buffer, in a world where the caller's memory
changes, by following the port's equation beside the C side's steps
("Status after the escape round"), and `node_map_badd`, which grows the
two arrays of a map's list, copies the key under the list and has
`node_init` write the element, `node_map_add`, which calls it with a C
string key, and `node_map_add_int64`, `node_map_add_double`,
`node_map_add_flag`, `node_map_add_string` and `node_map_add_bstr`,
which call that and store a value through the address it returns, the
last with its value in a local that lives across the call ("Status
after the tree3 round"),
and `mp_dirname`, `bstr_validate_utf8`, `lang_compare` with
`canonicalize`, `mp_mkdirp` and `bstr_sanitize_utf8_latin1`, each proved
a step of the C side and of the port at a time (`Equiv/Sim.lean` and
the templates of `src/equiv/sides/sims.rs`, "Status after the strings round"),
and, by four more templates of that kind, `mp_iconv_to_utf8`, which
hands on what a callee allocated, `bstr_split_utf8`, which stores
through a pointer of its caller's, `mp_append_escaped_string`, whose
loop is in a C function without a port, and `mp_match_lang`, which keeps
the parts of a string in a talloc array of its own and has a loop in a
loop ("Status after the escape2 round"), and `json.c`'s five writers
and its reader (the json round, "Status after the json round"): `write_json_str`,
`json_append`, a function that calls itself on a tree, and
`json_append_str`, `json_write` and `json_write_pretty`, which append to
a C string behind a `char **`; and `read_id`, `read_str`, and `read_sub`
with `json_parse`, two functions that call each other, proved together
by induction on the depth they are given.
The last round proves the rest of `misc/`: `mp_rand_seed`,
`mp_guess_lang_from_filename`, `term_disp_width`, `mp_mkostemps`,
`mp_hash_to_bstr`, `mp_save_to_file`, `mp_normalize_path` and
`mp_charset_guess` (report, "Status after the last round of `misc/`").
The outputs round states `bstr_decode_hex`, `mp_parse_escape` and
`mp_append_escaped_string`, a truth value with a `struct bstr` given
back through a pointer (`src/equiv/truthout.rs`), and `stream/`'s
`stream_read_complete`, an allocation beside the outside world
("Status after the outputs round"); `bstr_decode_hex` and `stream/`'s
copy of it are proved since the misc3 round, `mp_parse_escape` since the
escape round, `mp_append_escaped_string` since the escape2 round, and
the fourth is open. The lists round states three more, which take a list of C strings
(`bstr_find_in_list0`, `bstr_in_list0`, `mp_match_lang`); the lists2
round proves the first two, and the escape2 round `mp_match_lang`.
The misc5 round states and proves `bstr_xappend_vasprintf`, which
takes a `va_list`, and `bstr_xappend_asprintf`, a variadic function,
against the port's slice of printf arguments (report, "Status after the
misc5 round", and "Printf" under "Open" below). Each open one has its
blocker in the report: the nostate
round's in "Status after the nostate round", the lists2
round's in "Status after the lists2 round", the misc5
round's in "Status after the misc5 round", the lists round's in "Status after the lists round", and the
others in the tables "Open, and why" of "Status after the misc4 round",
"Status after the integ2 round", "Status after the misc3 round", "Status
after the third ring round", "Status after the args round", "Status
after the indirect round", "Status after the second ring round",
"Status after the open2 round", "Status after the locals round",
"Status after the opens round", "Status after the statics round",
"Status after the reads round", "Status after the outputs round",
"Status after the growth round", "Status after the callers round",
"Status after the results that are NULL or related round", "Status
after the read and seek round", "Status after the splits round",
"Status after the appends round", "Status after the loops round",
"Status after the C strings round", "Status after the views round",
"Status after the tables round", "Status after the trees round",
"Status after the pointers round" and "Status after the chain round",
for the 7 the bstr-pointer round added,
in the text of the last, and for the 2 left with a talloc buffer that
grows, in "Status after the growth round" and "Allocation and growth".
A `bstr` result the C side may build as `(bstr){0}` is stated with
`IsBstrOrNull`. `stream/` (`make equiv-stream`, outputs in
`equiv/stream/`) 151 of 151 (report, "Status now": the close round proves 35 of
them again without assumptions about mpv's own functions, "The closed
theorems" below; "Status after the second opens round": that round proves the
functions that make a stream, by goals written out whole; "Status after the
net round": the net round proves the ICY and `Content-Disposition` functions, the cookies, the five
functions of `stream_lavf.c` that talk to FFmpeg and the AES helpers, by
goals written out whole; "Status after the fourth ring round": the ring
round proves
the ring buffer and the reads and seeks built on it, 24 functions, by the
blocks a stream owns; "Status after the urls round": the
urls round proves the functions about strings, URLs and lists of names
but `mp_parse_content_disposition` (the net round proves that), by
templates of the step logic;
"Status after the escape2 round": the escape2 round
proves its copy of `mp_iconv_to_utf8`; "Status after the handles round": the handles round
proves `free_stream` and the three closing functions that call it back,
and makes the emitted C run a stream's destructor; "Status after the
strings round": the strings
round's search; "Status after the nostate round": the nostate round
adds its copy of `resize_append`; "Status after the lists2 round": the
lists2 round's
search, the first after the misc4 and misc5 rounds both, and where its
targets stop; "Status after the lists round": the lists round states
five more, all open; "Status after the misc5 round":
`stream/`'s copies of the printf pair have no Rust function to pair
with; "Status after the misc4 round": the misc4 round's search after the
merge of the integ2 round; "Status after the integ2 round": the one
search after the merge of the args, misc3 and third ring rounds), among
them the copy of `mp_split_proto` ("Status after the misc4 round"), the
copies of `bstr_decode_hex` and `mp_append_utf8_bstr` ("Status after the
misc3 round"), `stream_cb.c`'s `seek`, `get_size` and
`s_close`, which call a libmpv client's callbacks through pointers the
client set (report, "Status after the indirect round"),
`stream_bstr_open2`, which opens a stream on a `bstr`: its frame
`Opened` keeps the `priv` it allocates under the stream and the data's
allocation it moves under `priv`, and its claim says the stream then
runs on that backend (`src/equiv/opened.rs`, `Equiv/Open2.lean`, report
"Status after the open2 round"), `match_proto`, a pointer moved
from one of its two C string arguments, or NULL, against the port's
`Option<usize>` (`Equiv/CStrMoved.lean`), and `interrupt_cb`, a
`void *` the port types as `&Stream` ("Status after the opens round"),
its own copies of the `misc/`
functions it calls that read `misc/`'s static objects, emitted beside it
with their objects numbered after its own (`emit --with`, the
Makefile's `STREAM_WITH`, "Status after the statics round"),
`bstr_getline`, which takes
`misc/`'s theorem of `bstr_splitchar` as a step ("Status after the
callers round"),
`mp_icy_new`, a struct allocated under a parent and returned by value,
`col_dup`, a loop before an allocation, the dispatcher `stream_get_size`
and the `get_size` of the two backends that wrap another stream
(`stream_slice.c`, `stream_aes_ctr.c`), proved by induction over the
chain of wrapping streams (the `chain` tier), and `stream_file.c`'s
`get_size` (a local handed to `fstat`). A call that may give the
stream a new buffer is stated with `Rebuffered`, and the buffer is
related as a ring (`RingField`; report, "Status after the ring
round"). A statement whose C side logs through a stream takes that
the stream's `log` holds a pointer (`Handle_stream_log`; report,
"Status after the reads round"); without it the statements of
`stream_resize_buffer`, `stream_drop_buffers` and
`stream_rebase_position` were false. All three are proved by the ring
round's templates. Callees a C function
takes as parameters get their emitted definitions or a contract
("Callees taken as parameters" there). The port reaches the world outside
`stream/` through the trait `Host` (rmpv 20f5e7b); a theorem that takes
the world holds for every world, and assumes a contract for each of the
world's methods its Rust side reaches ("The outside world" there). Branch
`phillip/happy-ptolemy-n7uzzt`.

## The closed theorems

35 theorems of `stream/` are about functions that call through a stream's
pointers, or open a stream. Each has two theorems. The open one takes that the
functions behind the pointers do what the port's do (`AllFill`, `AllSeek`,
`AllSize`, `AllStill`, `AllWrite`, `AllOpen`). The closed one,
`Proved/<name>_closed.lean`, is about mpv's own functions and takes none of
this. It is the one that counts (report, "Status now").

- *Fuel.* `FuelMono` says that more fuel changes no run. `fuel_mono` and
  `tree_fuel` prove it of an emitted definition.
- *Reads, seeks, sizes, writes.* `io n` (`StreamEquiv/Io.lean`) is mpv's
  functions with fuel for `n` calls inside one another; `ioFill`, `ioSeek`,
  `ioSize`, `ioWrite` are its families. `io_all` (`IoAll.lean`) gives the
  `All` facts of them from `IoHost`, by the depth of the stream.
- *Opens.* `opAt n` (`Op.lean`), `mpvOpens`, `mpvOpens2`, `mpvCloses`.
  `op_ends` (`OpAll.lean`): a run of `opAt n` that does not run out of fuel
  agrees with the port. It goes by `n`, not by a depth, because one
  setting of mpv's opens streams without end. `ending x` is `x` with
  undefined behaviour in the place of running out, so `ending (opAt n)`
  meets `AllOpen` as it stands. `op_closed` makes a theorem of it for
  each C run that ends (`RunEnds`).
- *The generator* (`src/equiv/closed.rs`) writes a closed theorem from
  the open statement: it finds the families by the types of the binders, the
  contracts by the fields of `IoHost` or `OpHost`, and writes a one-line
  proof. One alone: `--only <name>_closed --prove --keep`, once the open one is
  on disk. Where it can write none it says why, for example that `OpHost` has no
  such contract: add the field there and to `WorldHolds.lean`.
- *One world* (`World.lean`, `WorldHolds.lean`, `WorldRun.lean`): the proof
  that the contracts hold together, and runs. A new contract needs its
  function there. The part that runs has twins that compute, in the namespace
  `Run`, attached by `@[implemented_by]`. A module that imports `OpAll` has `byte`,
  `parent` and `content` as keywords, so `World.lean` imports `Tree` alone.

Left by the close round, in the order it pays:

- The frozen world, for the opens, the closes of a whole stream and `control` (next section).
- `WorldRun.lean` covers a network stream, `memory://` and `hex://`. For
  `slice://` the world needs `m_option_parse`, `strtol` and `snprintf`, for
  `aes-ctr://` the cipher too, and for a local file the system's calls.
  `Host.fcntlSetfl` and its like are easy; `m_option_parse` needs a parser of
  sizes that is proved to do what the port's does.
- The AES contracts name one key for one pointer. They need the key in the
  memory, as the 208 bytes of an `AVIOContext` are.
- `NULL + 0`: `Ptr.add` can give NULL, as C2y does. The library's
  `run_add_ok_obj` (a defined `p + i` starts at an object) then needs
  `p` not NULL, and 36 files use it. After it, `mp_parse_content_disposition`
  can lose its hypothesis on `filename*`.

## Lifting the frozen world (47 theorems and 20 closed ones; the opens are left)

What is wrong: a contract of `Equiv/Host.lean` holds for every state `h`, so a C callee answers by its arguments alone, whatever
happened before. `read` of 131,072 bytes from descriptor 3 gives the same count and the same bytes each time. A theorem of a
function that reads in a loop says nothing of a run in which that call is answered in another way, as in a file of 1,000,003 bytes
(8 reads, 1 repeated with other bytes), at the end of any file whose last two reads ask for the same length, or when a cancel comes
in the middle. `docs/research/contract-check/repeat_calls.py` lists the theorems whose C function can do so and that have no second
theorem for it, 19 of 151 and 15 of the 35 closed ones, and those that have one, 28 and 20.

**What is done.** Every function from the C library up to `stream_read`, `stream_seek`, `stream_write_buffer`,
`stream_read_complete` and `stream_get_size` has a second theorem, `<name>_seen`, and the 20 closed theorems of them that are on a
stream have one too, `<name>_seen_closed`. `StreamEquiv/WorldGoesOn.lean` states them over a file of any bytes that gives at most
`piece` of them at a call: `stream_read_of_a_file` for one `stream_read`, `stream_reads_of_a_file` for a caller that reads again and
again, `stream_seek_of_a_file` for `stream_seek`.

**How it is lifted.**

- *The state* is `Mem.world : Nat`, beside `vaCalls`. It is the state of the outside as a number, not a count of calls: a count is
  the same for two histories of one length, so it could not tell whether the cancel came. The frames speak of `blocks` only, so
  the field is out of their way.
- *The contracts* (`Equiv/HostSeen.lean`) take `sees : Nat -> H -> Prop`, any relation. `read_still` and its like say that with the
  relation that always holds each is the contract of `Equiv/Host.lean`.
- *`Held` and its lemmas did not change.* The fact `h_sees : sees M.world h` stands beside them in the context. The trick that keeps
  it over a step is `Sim.carry` (`Equiv/SimSeen.lean`): it puts a test of the fact after the step, which the C side has only in the
  proof. The step's own rule is used as it is, and after it the test gives the fact in the new memory. If the test failed, the C side
  would be undefined, and nothing would be asked. So no rule for a store, an allocation or a free has a twin.
- *The steps* (`treeStep`, `tree_call`, `tree_msg`, `file_run1` and the rest) look for `h_sees`. Without it they do what they did.
  With it they carry it over each step, and take a callee's `_seen` theorem where it has one. A callee that calls nothing outside
  needs none.
- *A function that calls nothing outside* leaves the number: `Inward` (`Equiv/Inward.lean`), which the tactic `inward` proves from
  the function's body. `Equal.goes_on` then gives its theorem in a world that goes on, so the theorems of `misc/` keep their
  statements and proofs. `Equiv/InwardMisc.lean` has ten of them, `json_parse` and `json_append` among them: 18 s and 1.3 GB for the
  file. Give a function that others call its theorem by its own name (`bstr_xappend.inward`): without that, `json_parse` opened
  each callee again at each call and passed 3 GB.
- *The generator* (`src/equiv/seen.rs`, `src/equiv/sides/seen.rs`) writes the `_seen` theorem beside a function's own. A template
  marks with `⟪` and `⟫` what only that proof has: names of the new conjuncts, one more argument, `carry` before a step that the
  script applies itself. A function of a tree of blocks (`owned.rs`) has one where its template has marks, each contract is in
  `HostSeen.lean` or `HostSeenMore.lean`, and its callees that take the world have one. Of any other function `seen::lift` makes the
  goal from the function's own, by text: the binders, the contracts, and one more conjunct. It does so where the proof has marks,
  or is the struct tier's alone, or is one of the tactics `TACTICS` names, which go by what is in the context. A callee that calls
  nothing outside is taken by `goes_on_callee` (`Equiv/CalleeSeen.lean`).
- *Loops.* `Equiv/SeenNames.lean` has the loop rules with one more part in the invariant, how the world is seen as the port's state
  of the turn (`Sim.loop_bind_seen` and two made from it). `seen_loop` picks the rule by the context, and
  `seen_yield`, `seen_done` and `seen_leaf` end a path in both proofs. After the last call outside `seen_rest` leaves the fact to
  the end of the path.
- *Names are found by place.* A callee is proved before its caller: `--only stream_read_more_seen --prove --keep` looks for the
  module of `stream_resize_buffer_seen`.

**What the rest needs.** 40 open theorems of `stream/` that take the world have no such theorem, and 15 closed ones. By cause:

| What is missing | Theorems | Lean time of their own proofs |
| --- | --- | --- |
| Some 30 contracts of the open (`OpHost`, `Callbacks`), and the frames of what an open makes (`Created`) with the fact beside them | 39: the opens, the cookies, the network options, the ICY headers | 2,059 s |
| `control` of `stream_lavf.c`: it calls `read_icy`, one of the 39. And `avio_has_read_seek`, a method of the port's world that answers what C reads in the context, gives a new state of the world, where C asks nothing. So the theorem needs one more hypothesis, that the number is seen as that state too | 1 | with the opens |
| `OpHost` and `OpAll.lean` for a world that goes on, as `IoHostSeen` and `IoAllSeen.lean` are for the reads | 15 closed ones: the opens and what calls them | with the opens |

The Lean times are the last tries in `equiv/stream/tiers.json`. Some of the 39 take the world for a message only. In `misc/` the
ones that ask the outside (`mp_path_exists`, `mp_mkdirp` and their like, 9 by the count of the plan) need the contract of `stat`; the
others need `Inward` alone.

The opens can wait, since an open asks most things once.

**Checks.** `contract-check/world_goes_on_check.c` has the contracts of the reads, `backends_go_on_check.c` those of the other calls.
Each contract also holds in a world that is written down: `Equiv/HostSeenWorld.lean` and `HostSeenWorldMore.lean` (a file, with seeks)
and `StreamEquiv/WorldSeenHolds.lean` (the calls that make or free blocks). `StreamEquiv/FromSeen.lean` and `WorldGoesOn.lean` get
the old theorem from the new one for one of each shape of proof.

**Two names, one word.** A template's script runs in `Equiv.StreamGen`. A lemma of `Equiv` that it names without its namespace is
another one where a module in reach has the same name there: `ex_i64` and `i64_max` were those of `RangeSteps.lean` once a proof
imported `stream_get_size_seen`. Many names exist in both. Write `Equiv.` before such a one.

**Costs.** A new field in `Mem` makes every module stale once: 792 modules, 19,314 s of Lean in one process, on a machine shared with other work, and no proof had to change. Six leaves of the tactics rebuilt a memory from its first four fields by number; `bstr_split_tok` stayed open until they took all fields. Every key in the two `tiers.json` is stale too, so the next full search runs every theorem again. The 47 `_seen`
proofs take 1,196 s, their own theorems 1,167 s; the 20 closed ones take 40 s, as their own do (the last tries in
`equiv/stream/tiers.json`).

## The theorems of `common/` (first round done)

Results, hypotheses and the plan: [equiv-common.md](equiv-common.md). Its
tables come from `docs/research/common-plan/common_plan.py`; run it with
`--write` after each `make equiv-common`.

The lemmas written by hand are in `equiv/common/CommonEquiv/`:

| Files | Content |
| --- | --- |
| `Tags.lean`, `TagsRemove.lean`, `TagsClear.lean`, `TagsDup.lean`, `TagsReplace.lean` | `struct mp_tags` against `MpTags` (`Tags.Holds`), and its changes one step at a time. `Equiv/SimTags.lean` has the part shared with `stream/`. |
| `Codecs.lean`, `CodecsRoom.lean`, `CodecsAdd.lean`, `CodecsPort.lean` | `struct mp_decoder_list` against `MpDecoderList`: an array of structs that grows (`MP_TARRAY_GROW`) |
| `StrArray.lean` | An array of strings that grows, with a NULL at its end. `strs_grow` runs `MP_TARRAY_GROW` in a proof. |
| `Rect.lean`, `RectSteps.lean`, `RectCut.lean`, `RectTurn.lean` | The rectangles of `common.c` |
| `Gcd.lean` | `mp_gcd` and `mp_lcm` on the contract of `av_gcd` |
| `SamePort.lean` | `same_port`: a function of the port's `misc` crate is the same in `common/`'s translation |

The statements and scripts are in `src/equiv/sides/whole/` (`tags.rs`,
`codecs.rs`, `strs.rs`, `rect.rs`, `gcd.rs`) and match by the C operations
and the types, not by a name.

Traps met:

- `rmpv_common.rmpv_misc` is another translation of the same crate. Its
  structs are other types (`CommonCArg`, `CommonMpvNode`), so a `rfl` between
  the two that unfolds everything passes 3 GB. `same_port` goes by lemmas.
- The transport tier does not take a `misc/` theorem that assumes
  `StaticsReady`, as the two selections have other static objects. 7 helpers
  stay open for this.
- `src/equiv/testdata/common_*.json` hold what the generator reads from
  mpv's build. When `pilot/common` changes, they must be written again.

## Run it

- `export PATH=$PATH:$HOME/.local/lean/bin` with Lean LAST. Its bundled
  clang breaks the C builds if found first.
- `make equiv` needs `../rmpv` as a sibling and Aeneas at
  `/home/user/spike-aeneas/dist/backends/lean` (absolute in
  `equiv/lakefile.toml`). Worktrees must be siblings of the checkout.
- One theorem: `achates equiv ... --only name --prove` (no cache, no
  output files; without `--prove` it prints the predicted tier).
- `make equiv-common` after `make equiv`, for the same reason as `stream/`, next.
- `make equiv-stream` after `make equiv`: a `stream/` theorem about a
  `misc/` function is proved by the `misc/` theorem (transport tier), and
  its cache key holds that proof.
- A cold full search takes about 30 min at `--jobs 2`; building
  `Equiv.Proved` takes about 10 min and more than 4.6 GB.
- A search with `--prove`, `--only` too, first runs `lake build` on every
  goal's imports (`prove::build_imports`), and Lake builds what is out of
  date in parallel, one Lean process per module. Where memory is short,
  build the imports one module at a time first (`lake build <module>` in
  turn), then search with `--jobs 1`.
- `achates check` builds its driver with `lake build check`, which also
  runs one Lean process per module at once. It runs the `lake` that
  `ACHATES_LAKE` names: a wrapper that first builds the driver's modules
  one at a time, in the order of their imports, keeps it to one. With
  `--jobs 1` it checks one function at a time.
- A whole `make check-stream` holds more than 3 GB in the one `achates
  check` process, and its work directory grows by GBs (one run of 11
  names, `stream_read`'s family, passed 3.5 GB). Where memory or disk is
  shared, check in parts of some 30 names (`--function`), and delete
  each part's work directory when it ends.
- `./gates hygiene`'s markdown-lint follows `equiv/.lake/packages`, the
  link to the Mathlib checkout, into the vendored READMEs: move the link
  out of the worktree while it runs (moved beside it, it is still
  followed), and back after.
- The new Rust Lean of a worktree of rmpv: `lakefile.toml` reads
  `../../rmpv/pilot/*-lean`. To build against another checkout without
  editing it, bind-mount that checkout's `pilot/stream-lean` and
  `pilot/misc-lean` over those paths in a private mount namespace
  (`unshare --mount`).

## Rebuild the toolchain in an empty container

The container was replaced once (2026-12-24) and took everything not
pushed with it. These commands, run as root, brought the toolchain back
in about 3.5 hours, 3 of them the Lean build. Versions and where they
come from: `docs/research/aeneas.md`.

mpv and its compile database (installs its own apt packages, 1 min):

```bash
cd /home/user/rmpv && make mpv-build
```

Lean, Aeneas and Charon's Rust:

```bash
mkdir -p /home/user/spike-aeneas/{dl,dist,lean} ~/.local/lean
cd /home/user/spike-aeneas
L=https://github.com/leanprover/lean4/releases/download/v4.36.0
U=https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.11.21-2e3d448
curl -sSfL -o dl/lean.tar.zst $L/lean-4.36.0-linux.tar.zst
curl -sSfL -o dl/aeneas.tar.gz $U/aeneas-linux-x86_64.tar.gz
curl -sSfL -o dl/aeneas-lean.tar.gz $U/lean-build-aeneas-x86_64-unknown-linux-gnu.tar.gz
apt-get install -y --no-install-recommends zstd
tar --zstd -xf dl/lean.tar.zst -C ~/.local/lean --strip-components=1
export PATH=$PATH:$HOME/.local/lean/bin
tar xzf dl/aeneas.tar.gz -C dist
mkdir -p dist/backends/lean/.lake/build
tar xzf dl/aeneas-lean.tar.gz -C dist/backends/lean/.lake/build
rustup toolchain install nightly-2026-09-17 --profile minimal \
  -c rustc-dev,llvm-tools,rust-src,miri
```

The release's prebuilt Aeneas library is accepted by Lake as it is: it
compiles nothing of it.

The Lean packages, shared by every worktree. Put three files in
`/home/user/spike-aeneas/lean`: `lean-toolchain`, copied from
`dist/backends/lean`; `lakefile.toml` with `name = "probes"`,
`defaultTargets = []` and a `[[require]]` of `aeneas` at path
`../dist/backends/lean`; and `lake-manifest.json`, a copy of
`equiv/lake-manifest.json` with the name `probes` and without its
`achates` entry. Then:

```bash
G=/home/user/achates/docs/research/toolchain/guarded
cd /home/user/spike-aeneas/lean
$G lake env true      # clones at the manifest's revisions
$G lake exe cache get # Mathlib's prebuilt files
mkdir -p /home/user/achates/equiv/.lake
ln -s /home/user/spike-aeneas/lean/.lake/packages \
  /home/user/achates/equiv/.lake/packages
```

achates and the built Lean libraries (2.3 GB, about 3 hours; a worktree
copies `equiv/.lake/build` from here and builds only what it changes):

```bash
cd /home/user/achates && cargo build --locked
cd equiv && $G lake build Misc MiscRec Stream StreamRec Equiv StreamEquiv
```

- `guarded CMD` (`docs/research/toolchain`) runs CMD where `lean` is
  `lean-guarded`: Lake then starts one Lean process at a time, and one
  that passes 3 GB of RssAnon is killed. It works in a private mount
  namespace, so the installed toolchain is not changed. `GUARD_DIR`
  (default `/tmp/lean-guard`) holds its lock and its log of time and peak
  memory per module. Commands that share a `GUARD_DIR` take turns: give
  each agent its own to run them side by side.
- No module was killed in the clean build, but three came close:
  `Equiv.Proved.mp_split_proto` (2.91 GB),
  `StreamEquiv.Proved.stream_rebase_position` (2.89 GB) and
  `StreamEquiv.Proved.stream_drop_buffers` (2.81 GB).
- The shell tool stops a background job after 2 hours. The build was cut
  once that way: started again, it went on from where it was.
- To check the result: `lean --version`; `RUST_TEST_THREADS=1 cargo test
  --locked pilot_tests`; `achates equiv ... --only bstrcmp --prove
  --jobs 1` (tier 2, 30 s); `lake build --no-build` on the six libraries
  says all is up to date.
- Push every round's branch after each commit (`git push -f origin
  HEAD:refs/heads/phillip/equiv-wip-<round>`): local branches and
  worktrees do not survive a replaced container. Delete the pushed copy
  once the round is merged.

## Machine

- 4 cores, 15 GB. The container restarted three times under load. Run one
  Lean process per agent, under a watchdog on RssAnon (3 GB), not
  `ulimit -v` (it breaks Mathlib's mmaps). Commit after every step.
- It restarted twice more during the statics round's searches of
  `stream/`. The first time, an hour into the search, which then wrote
  its cache only at the end, and the hour was lost. The search now
  writes `tiers.json` as each theorem's last try ends (`cache::Running`,
  through a file renamed over it): the second restart cost only the try
  it stopped, and the same command, run again, went on from there. The
  31 `stream/` theorems that read the static objects (with
  `stream_read_complete`, since the outputs round) take 128 minutes of
  tries at `--jobs 1`, most of it in the struct tier's failures, and
  every change to `Stream.Statics.init` (`STREAM_WITH`) searches them
  all again. Main's cache entries of these are not this branch's: the
  keys differ.
- Agents work in sibling worktrees on local branches and are merged
  here. Each pushes its branch as a backup after every commit (see
  "Rebuild the toolchain in an empty container").

## What counts

- No errors, and `#print axioms` = `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `axiom`, `native_decide`, `bv_decide`.
  Statements and generated Lean are never edited.
- Before believing "this theorem is false": read the C source line and run
  compiled C. Agents were wrong twice on `bstr_strip_linebreaks`, and right
  once about the model (`Ptr.diff` wrapping).

## Traps met

- In the tier 2 step list, `sym_stuck_abort` must stay last.
- A new step must be guarded by a syntactic check for its C operation.
  Unguarded offset steps cost up to 12x heartbeats on unrelated theorems.
- `equiv_nat` must not unfold literals such as `0#i32` early (omega then
  sees an atom). Loop-only facts go in `equiv_loop_nat`.
- Callee theorems proved inline as `have` took Lean past 3 GB. They are
  hoisted to top level.
- Proving a scalar callee from its own callees' theorems loses facts
  (`mp_tolower` needs `mp_isupper` unfolded). The callee-step script is
  tried first; the tiers are the fallback.
- A `do` block that assigns under `if` doubles the paths each time. Tier 2m
  merges them; it is predicted at 4 or more such merges (`MERGES`).
- A theorem's cache key holds its statement, its script, its imports and
  the text of the modules added for it, so a change to any of them
  makes the search try it again. Bump `SEARCH_VERSION` in
  `src/equiv/cache.rs` only for a change of the search that those do
  not show (a tactic's library file that every attempt imports is in the
  global key already). To see which theorems a change will search
  again, compute each key (`cache::key`, after `Sides::load` as the
  pilot tests do) and compare it with the committed `tiers.json`.
- A merge of rounds takes one side's `tiers.json`, and so drops the
  other rounds' entries. Merge the caches entry by entry before the
  search: for each theorem, take the entry of the round whose key
  differs from the others' (it changed the statement), else any. The
  search takes an entry only where its key is the merged statement's,
  so a wrong pick costs a try, not a result. The integ2 round took 85
  of `misc/`'s 87 and 76 of `stream/`'s 106 from the cache that way.
- A tactic declared with `macro` or `syntax` takes more alternatives with
  `macro_rules` in a later file (`leaf_any`, `bstr_arg` in
  `Equiv/CallSteps.lean`). Lean tries the newest first and goes on to the
  next when one fails, so a new alternative must fail fast where it does
  not apply (`ptr_block_leaf` checks the goal first).
- An alternative meant for one kind of theorem starts with `goal_has`
  of a name only that kind's goal has (`Equiv/CStrMoved.lean`:
  `goal_has Equiv.MovedBy`), so every other theorem falls through to
  the alternatives it ran before, and its proof and key are unchanged.
- A named hole such as `?f`, typed at the top level of a proof, takes a
  hole of the same name that an earlier tactic of the script left
  assigned (in `match_proto`'s, to `Achates.Mem.setReadonly 314`): the
  rewrite fails with a type mismatch. Inside a macro, hygiene renames
  it.
- `simp only [..] at *` may close the goal, and an `omega` after it then
  fails with "no goals". Inside `first`, that failure hides the whole
  step. End such a step with `try omega` where `simp` can close it.
- `Aeneas.Std.Slice.len_val` gives `Slice.length s`, which `omega` takes
  as an atom apart from `s.val.length`; `Equiv.Loop.slice_len_val` gives
  `s.val.length`.
- `tier2_intro` (`Equiv/Lemmas.lean`) runs `simp only
  [Aeneas.Std.Slice.length, ..] at *` with no `try`, so it fails on a
  theorem with no slice (`mp_icy_new` takes only the parent).
  `Equiv/AllocStruct.lean` gives it an alternative with `try`, which only
  its theorems import: a `try` in `Lemmas.lean` would change a library
  file and so every cached proof's key. Put the `try` there at the next
  change of the library, and drop the alternative.
- A library file's change rebuilds every module of `Equiv.Proved`, which
  also checks that the proved theorems still hold. Build one module at a
  time under the watchdog; that takes about 15 minutes.
- `typos` runs in `make ci` over Lean files too; short hypothesis names failed it.
- The Rust library a theorem imports is the directory the Aeneas file is
  in (`MiscRec/RmpvMisc.lean`); the pilot tests keep that layout under
  `src/equiv/testdata/`.
- A later selection's library needs `globs = ["<Root>Equiv.+"]` in
  `lakefile.toml`, or `lake build <Root>Equiv.Structs` is an unknown target.
- A Rust struct with an opaque member (Aeneas's `axiom msg.MpLog : Type`)
  brings that axiom into every theorem that names the struct, before any
  proof. rmpv now defines those types (handles with an `id`), and its
  `StreamChecks.lean` fails the build if `Stream` depends on an axiom again.
- A member read at offset 0 has no `Ptr.add` on the C side: the relation's
  `FieldIs m p 0` is rewritten to a read at `p` itself (`fieldIs_zero`).
- The struct tier must solve each member's existential as soon as the C
  read is rewritten (`exists_eq_left`); left as hypotheses, the enum
  matches split exponentially (`bs_seek` ran out of heartbeats).
- A Rust branch moved into a helper (rmpv's complexity splits) changes the
  Aeneas side only: the walk template follows loop-free helpers to the loops
  they start (`inner` in `walks.rs`), `let (a, b) ← f ..` is
  `Aeneas.Std.uncurry` (`sym_step_loop` applies `uncurry_apply_pair`), and
  `head_split` finds the Rust side's test under the binds of the rest.
- There are two `sym_step_mem` macros, one in `Equiv/Lemmas.lean` (it
  splits) and one in `Equiv/LoopTactic.lean` (it does not). A file that
  imports both gets an ambiguous `sym_step_mem`, so tier 2
  (`Equiv/Tier2.lean`) cannot import `LoopTactic`. Every attempt imports
  both, and there `sym_step_mem` runs `LoopTactic`'s, which never
  splits: a script or a probe that steps the allocation tier names
  `alloc_step`, which `Equiv/Alloc.lean` parsed before the clash.
- A simplifier's discharger runs with error recovery on. There
  `all_goals omega` and `t <;> omega` log omega's failure, close the
  goal with `sorry` and report success, so the rewrite goes ahead on a
  condition nobody proved, and the proof fails far from the cause (a
  trace shows the discharge as a success). End a discharger with
  `first | done | omega`, which fails instead (`Equiv/TaGrow.lean`).
- `rw [lemma ?h]` rewrites the first match anywhere in the goal, inside
  an `if` branch the run has not reached as well, where the side
  goals miss the branch's condition. Guard a probe by the head
  operation (`c_at`), or let the step fail there and the split come
  first. A theorem that assumes a
  contract is therefore proved by the callee-step script (`ev_run`,
  `calls_run`), never by tier 2.
- A libc contract's C side takes no fuel, so `call_step` leaves the
  callee's fuel as a goal of type `Nat`. `contract_fuel` closes it with 0
  (`Equiv/Contracts.lean`).
- A callee theorem's instance binders are explicit in its `have`
  (`(inst_<name> : C)`, `explicit_instances` in `src/equiv/calls.rs`):
  `call_step` gives a callee's theorem one argument per binder, in order.
- The port's `let (a, h1) ← inst.m h ..` is `Aeneas.Std.uncurry` applied to
  a pair: `uncurry_apply_pair` is in `equiv_unfold` (`Equiv/Host.lean`),
  or the Rust side stops at the first call of the world.
- `host_call` carries the struct tier's own forms of what the C side read
  (`Known` reads, `OptRegion`, `BstrAt`, regions, defined accesses) across
  a call that writes nothing (`carried?`). A form the tier starts to keep
  needs a carry there too: before the copy round's forms were carried,
  `s_close` split the facts left behind and ran out of heartbeats.
- `applyContract` finds a contract's premises among the hypotheses by
  `isDefEq` at reducible transparency, so a premise must have a
  hypothesis's exact form. The buffer template's `h_<buf>_room` is
  `0 ≤ len ∧ len ≤ length`, which `casesm*` splits into the contracts' two
  premises.
- A C function that returns the world's answer (`let r ← f ..; return r`)
  is the call alone once `simp` has removed the bind, so `host_step`
  (`act.run m >>= K`) does not apply; `host_call` then tries
  `host_step_last`.
- `Equiv.Host` imports `StreamRec`, so `Equiv` does not import it; it is a
  root of its own in `lakefile.toml`. Its text enters the cache key of the
  theorems that take the world only.
- `Equiv/Cursor.lean` and `Equiv/NullBstr.lean` are imported only by the
  theorems of their shape, and their text enters only those theorems'
  cache keys (`src/equiv/sides/modules.rs`). No proof imports
  `Equiv.NullBstr` yet, so `make equiv-build` does not build it, but
  `lake build Equiv.NullBstr` does. A root in `lakefile.toml` would
  change the global cache key: add it in a round that starts from an
  empty cache.
- `bstr_case_startswith`, `bstr_case_endswith` and `mp_charset_is_utf16`
  stopped at their third local: `equiv_mem` did not simplify
  `m.blocks.size = m.blocks.size + 1 + 1`. `Equiv/CallSteps.lean` has
  those sizes compared (`eq_add_one_add_one`, ...), `pop_frame` for the
  end of a function with any number of locals, `PtrBlock` for `bstr0`'s
  result kept in a local, and `lit_call_step` for `bstr0` on a literal
  the port passes as it is. All three are proved at the loop tier.
- A `bitvec_to_nat` lemma about an Aeneas scalar must say `UScalar.bv x`,
  not `x.bv` (the abbreviation `U32.bv`, which `simp` does not reduce on
  `UScalar.mk v`), and the width as a literal (`@BitVec.toNat 32 ..`), not
  `UScalarTy.U32.numBits`, or `omega` sees two atoms for one value
  (`Equiv/Log2.lean`).
- `omega` cannot compare `2 ^ a` with `2 ^ b`: a leaf `x <<< a = y <<< b`
  whose amounts are equal by arithmetic needs `shift_congr` (tier 1).
- A theorem with libc contracts relates the literals it passes to the
  port's with `static_strings`, as the callee-step script does; without
  it `call_step` cannot prove the contract's `IsCStr` of a literal.
- `region_copy` tries the copy rule (`region_wr_copy`) only on a write of
  `bytesAt`. Unifying `bytesAt` with another write's bytes (a pointer
  member's `CVal.encode`) unfolds both and ran for 181 s in `s_open`.
- `Own_<tag>` stays folded in the struct tier's loop and is not in the
  unfold list. Unfolded, its `FieldApart` facts reach every `omega` call
  as disjunctions, which `omega` splits one by one. `own_close`
  (`Equiv/StructFrame.lean`) unfolds it in the closer only, and only at
  the pointer each member holds (`field_aparts`).
- A tactic macro that names the statement's `h_statics` must build the
  name with `mkIdent`; a name written in the quotation gets the macro's
  scope and is unknown at the call (`static_close`).
- `apart_within` checks that the one goal it was given is closed
  (`focus`): after `refine region_wr_apart ?_ ?_; rotate_left` the region
  goal is still there, so "no goals left" never holds.
- Aeneas writes a short constant on one line with its attributes
  (`@[global_simps, irreducible] def stream_h.STREAM_OK : Std.I32 :=
  1#i32`) and a long one with the attribute on a line of its own. The
  generator reads both as definitions (`after_attrs` in
  `src/equiv/lean.rs`); before, a constant of the first kind was never
  in an unfold list, and a goal such as `STREAM_OK.bv = 1#32` stayed
  open.
- `stream_h.c`'s `Statics.init` computes a constant with `SInt.shl`,
  which the C model runs as `liftM` of an `Except`: `eff_run` needs
  `Eff.lift` for it, or no theorem reads a `stream/` literal from
  `h_statics`.
- Tier 2's `sym_step_mem` closes `extract_all`'s side condition with
  `assumption` at default transparency. Tried on a leaf whose result is
  a `write` of a pointer's bytes, it unfolds the write and used up 4M
  heartbeats on `stream/`'s `bstrdup`. The allocation tier stops stepping
  a leaf whose two sides have returned (`sym_running`); tier 2 itself is
  unchanged.
- `to_vec_u8` must not be in a theorem's unfold set beside
  `strndup_body_ok`: `simp` rewrites the `to_vec` inside the unfolded
  `strndup` first, and the body lemma then matches nothing.
  `equiv_alloc` rewrites `to_vec` after the unfolding.
- A `first` whose alternatives go on over several lines needs each `|`
  at or right of the column of `first`; `(a\n b)` needs `b` at `a`'s
  column. `repeat' (sym_running; alloc_step)` keeps the list in a macro
  of its own for that reason.
- `simp` inlines a `do` block's join point (`let __do_jp := fun ..`) by
  default (`zeta`), and so copies the code after an `if` into both of its
  branches: n such `if`s in a row make 2^n copies before the first one is
  split. The struct tier unfolds with `simp -zeta` and keeps each join
  point whose code branches as `JP v k` until the C side reaches it
  (`c_jp_hide`, `c_jp_open`, `c_jp_close` in `Equiv/Struct.lean`). Kept,
  a join point that does not branch (`pure ()` after an `if`) cost
  `close_f` 7K heartbeats more than its two copies. Copied, such join
  points make `ring_copy`'s goal too big for `simp`'s step cap (Open).
- A step in the struct tier's loop that comes right after its `simp` is
  tried whenever that `simp` makes no progress. A traversal of the goal
  that finds nothing to do then costs every proof: `rust_canon` cost 0.4K
  to 1.7K heartbeats on each one, and is gone from the loop.
- When the goal does not follow, `omega` splits every disjunction among
  the hypotheses, so a refutation that fails pays for all of them. Clear
  the facts the goal's numbers do not reach first (`omega_near`,
  `clear_layout`). `clear_layout` finds the layout's numbers in the
  `Ptr.obj` facts that `clear_reads` removes, so it must run first.
- `first | a | b` and `try` do not catch running out of heartbeats: `b`
  is never tried and the whole step fails. Put the cheap alternatives
  first.
- `simp only [.., -foo]` erases `foo` only from the lemmas listed in that
  call (with a warning), not from a simp set it names: `bitvec_to_nat`
  keeps `msb_eq_decide`.
- A step that must see the goal before the tier splits on a test goes in
  `struct_case`, which the loop tries before `split_c`: a contract's fact
  that holds under a condition (`local_post`), the variants of the member
  a call dispatches on (`fn_cases`). `struct_step` comes after every
  split.
- `local_carry` states what a call keeps of the caller's memory as
  `Kept m K`, of the two memories. Stated of their blocks
  (`CStr.Kept m.blocks K.blocks`, a projection of a structure instance),
  the same carried facts sent `stream_file.c`'s `get_size` past 4M
  heartbeats (a timeout in `whnf`); with `Kept` it takes 1.6M.
- A dispatcher's proof takes the theorems of the callees that the last
  search proved (`tiers.json`): a callee proved in the same search is used
  from the next run on, so a run that proves a new callee needs a second
  run for its dispatchers. The committed outputs must be that second
  run's: the pilot test writes every statement again from the committed
  `tiers.json`, and fails on a dispatcher written from another.
- A Lean run that is stopped (here by the 3 GB memory watchdog) says
  nothing about its theorem. Its entry stays in `tiers.json`, so that the
  pilot test can write the outputs again, but no search takes it as the
  outcome (`Entry::stopped`): each search runs that theorem again.
- Every attempt imports the modules of `LIBRARY` (`src/equiv/project.rs`)
  and the ones its theorem needs (`Equiv.Host`, `Equiv.Dispatch`,
  `Equiv.Locals`). A lemma stated in two of them stops every attempt that
  imports both (`push_modify_size` was in `Equiv/Alloc.lean` and
  `Equiv/Locals.lean`): state it once, and import that module.
- A Rust string literal whose line ends in `\` drops the leading
  spaces of the next line. Each block of `src/equiv/tree_eq.rs` that
  starts indented begins on the line of its opening quote.
- `cI32` is a name in `Equiv.Loop` and in `Equiv.Tree`, and the steps of
  the tree template open both: the template writes `Equiv.Tree.cI32`.
- A theorem's own steps (`aux`) are named `<theorem>.<step>`. The two
  comparisons each carry a copy of the induction: they are searched
  apart, and neither can import the other's module before it is proved.
- A module's `macro_rules` on `sym_step_loop`, `loop_leaf` or
  `call_facts` take part in the runs of every theorem in a file that
  imports it, callees' theorems included. `Equiv/CStrBack.lean`'s steps
  break `bstrrchr`'s run, so `Equiv/CStrViews.lean` restates the one
  lemma it needs (`strlen_cnt`) and does not import it. Guard each new
  rule by a check that fails at once where it does not apply.
- Every attempt imports `Equiv/Struct.lean`, so a change to it makes the
  search try all 81 `misc/` and 75 `stream/` theorems again (about 1 h
  and 2 h at `--jobs 1` on this machine). Put a step only some theorems
  need in a module only they import, as `Equiv/RingSteps.lean` is, and
  add that module to their keys (`Sides::add_module`): a theorem's key
  holds the text of each module added for it, not the modules those
  import.
- `simp` with a tactic discharger (`disch := wr_disch`), and the `simp`
  inside Lean's `split`, drop `simp`'s cache at each binder of the C
  side, which is one long chain of binders. The struct tier's
  `cached_simp` and `cached_split` (`Equiv/CachedSimp.lean`) keep it.
  Use them for a new step of that shape. The cache has no bound: on
  `ring_copy` and `stream_concat.c`'s `fill_buffer` the try passes 3 GB
  (143 s, 299 s) and the watchdog stops it. A stopped try's cache entry
  is kept but never taken (`Entry::stopped`), so every search runs both
  again.
- `macro_rules` for a tactic are tried newest first, and an older rule
  only where the newer ones fail. `Equiv/RingSteps.lean`'s rule for
  `split_refute` never fails (its last case is `skip`), so in a theorem
  that imports it the struct tier's own closer, `bv_close` on every
  fact, is not tried at a split.
- `Equiv.lean` does not import the stream port's translation
  (`StreamRec`), so `Equiv.Host`, which does, is a root of its own
  (`lakefile.toml`). `Equiv.lean` imports `Equiv.RingSteps`, so no module
  `Equiv.RingSteps` imports may import `Equiv.Host`. That is why the
  literal premises of a world's call are proved in `Equiv.Host` itself
  (`premiseAt?`), not in `Equiv/RingSteps.lean`. Since the second ring
  round `Equiv/Rebuffer.lean` imports `Equiv.Host` (`region_carry`) and
  `Equiv.Round` (`Round.round`), so `Equiv.lean` no longer imports it:
  the stream proofs and attempt files that import it build it. Making it
  a root would change the Lake configuration, which every cache key
  hashes, and so start every theorem's search again.
- A `by` block inside a term (`(by omega)` as an argument of
  `refine` or `obtain .. := f ..`), and the last alternative of a
  `first`, run with error recovery on, as a discharger does: a failure
  there is logged, the goal is closed with `sorry`, and the step
  succeeds. `store_under` did so on `bstr_split_tok`'s second store,
  and the theorem failed only at its end. Run such a step under
  `Term.withoutErrToSorry <| withoutRecover` (`Equiv/Measure.lean`'s
  `store_under`), so that it fails where it fails.
- `simp (disch := assumption)` over a run's context, which holds dozens
  of `Unchanged` and memory facts, ran for minutes on one goal. Pass a
  lemma the hypothesis it needs by name (`measure_casts`).
- A `refine` whose lemma does not fit can be costly in its failure:
  `BstrIn.store` against memory with two stores spent 1.5M heartbeats
  in `whnf` unfolding `Array.modify` before it failed. Run alternatives
  that match on the shape of memory under `with_reducible`.
- A name in a quotation (`` `(tactic| refine Equiv.BstrIn.store_first ..) ``)
  is resolved where the macro is defined. If the lemma comes later in
  the file, `Equiv.BstrIn` resolves and `.store_first` is read as a
  field of it: "Unknown constant `BstrIn.store_first`". In a scratch
  file, state the lemmas before the macros.
- A callee needed with two statements gets two theorems
  (`<main>.callee_<name>` and `<main>.callee_<name>'`, `hoist` in
  `src/equiv/prove.rs`); before, the first statement met was kept for
  both uses. The cache key holds the script before `hoist` moves the
  callee theorems out, so a change to `hoist` changes no key: search
  the theorems it touches with `--only`, or raise `SEARCH_VERSION`.
- Under `open Achates Equiv ...`, a bare `Holds` is not
  `Equiv.Tree.Holds`: the templates write it in full.
- `Equiv.equal_any_fuel (by intros; rfl) h fuel` fails when the C
  function is not yet known as the tactic runs. Name the callee's
  `Equal` first, with its type written out (`have h_mk :
  Equiv.Equal (fun r m' y => ...) (fun fuel => f fuel k) m (g s) := by
  apply h_f; all_goals assumption`), then pass `h_mk`.
- A callee's theorem takes its hypotheses in its own order: `apply` it
  and close the rest with `all_goals assumption`. `<;> assumption`
  after a tactic that leaves one goal makes Lean's linter warn.
- `once_forIn` is `Equiv.once_forIn`: `section C` of `Equiv/Simp.lean`
  opens no namespace.
- `Sides::summary(name, false)` refuses a callee whose theorem takes
  `[Achates.Adjacency]`. Where the caller takes it too,
  `summary(name, true)` gives the callee's theorem as a step.
- Each selection numbers its own static objects' blocks: misc's `"://"`
  is block 142, and in `stream/`'s memory block 142 holds
  `"Icy-MetaInt"`. The linker refuses a definition of another selection
  that reads that selection's static objects (`foreign_statics`,
  `src/equiv/links.rs`). Such a `misc/` function is emitted again beside
  `stream/` instead (`emit --with`, the Makefile's `STREAM_WITH`): its
  objects are numbered after `stream/`'s own (blocks 313 to 332), so no
  block of `stream/` moves. After a change to `STREAM_WITH`, check that
  `pilot/stream/Stream/Statics.lean` only gains blocks at its end, and
  record the pilot test's C side again (`src/equiv/testdata/stream_protos.json`
  and `stream_objects.json`, with `super::c_side` and the same
  selectors) and its count of theorems.
- A function beside the selection brings the functions of its file that
  it calls. `mp_cancel_new` brought most of `misc/thread_tools.c`,
  `mp_cancel_test` among them, which `stream/`'s theorems take as a
  contract of the world: as a function of the selection, it would be
  called directly. It is left out.
- A callee that the loop templates need from the caller's own selection
  must be beside too: `mp_is_url`'s loop takes `bstr_find` only so, and
  `bstr_find` reads no static object.
- A `stream/` theorem proved by `misc/`'s (transport) is restated as a
  step with where its views lie (`blocks::with_block`). The `apply` of
  `misc/`'s theorem cannot prove that, so the step keeps the transport's
  rewrites and runs `misc/`'s own script (`restated`,
  `src/equiv/sides/linked.rs`). A step's `merged` comes from the proof
  that proves it, `misc/`'s for a transported one.
- `call_step`, `lit_call_step` and `known_call_step` refuse a callee
  with a loop at once, and say why (`Equiv.Loop.fuelFree`). Their
  `equal_any_fuel (by intros; rfl)` needs the callee's C side to be the
  same at every fuel, and the `rfl` unfolded the callee's loops until
  the try passed 3 GB (`mp_strip_ext` at `split_ext`, 303 s). `ev_call`
  takes such a callee under the fuel bound.
- `ev_run` is `focus (ev_intro; repeat' (ev_steps; first | ev_call n |
  ev_split); all_goals try refine ⟨n, ..⟩)`: after `ev_split` each
  branch runs on by itself. A module that defines `ev_run` again
  (`Equiv/NullView.lean`) or a run of its own (`ev_run_store`,
  `Equiv/Measure.lean`) keeps that form.
- A shape module that an attempt imports for the caller also runs in
  the proofs of the callees that the attempt proves again: a
  `call_facts` or `slot_leaf` rule added for the caller is tried in
  them too. A callee stated again (`blocks::with_block`'s `SlotView`
  after each `BstrIn`) is proved by the callee's own script, which the
  callee's own module never ran on that statement. So test a caller's
  attempt with its callees' real proofs, not with `sorry` for them:
  `bstr_split_tok`'s statement with `SlotView` did not close until the
  locals round, and `mp_split_proto` failed on it.
- State a static block's fields as a pattern
  (`m0.blocks[b']? = some ⟨d, al, lv, true, kd, par, dt⟩`) and prove it
  by `eff_run` on a goal with nothing else in it (`clear * - h0`, as
  `static_region` does). `rfl` on `blk.readonly = true`, with the block
  a metavariable that `eff_run` was to fill, unfolded the static
  objects until the try passed 3 GB (`OtherBlock.static`,
  `Equiv/LocalSlot.lean`).
- A `stream/` search imports `misc/`'s `Equiv.Proved.*` modules (the
  transport tier), and `prove::build_imports` runs `lake build` on what
  the attempts import before the first try. After a `misc/` search,
  build those modules one at a time before a `stream/` search, `--only`
  included, or `lake` builds the stale ones four at a time.
- A proved module's build is not its try. The try elaborates each
  theorem of its file before the next (`equiv_budget`); a module
  elaborates them side by side unless it sets `Elab.async false`, which
  `with_budget` (`src/equiv/outputs.rs`) now does for every module with
  more than one theorem. Before that, `mp_split_proto`'s module passed
  3 GB when it built, while its try stayed at 2.81 GB; now it builds at
  2.90 GB. Build a new proved module under the watchdog before the
  outputs commit, not only its try.
- Lean keeps the info trees of a file's proofs until the file ends, each
  tactic's with its whole goal, and nothing here reads them. A static
  object's fact (`static_region`) held 90 MB that way, and the file of
  `mp_normalize_path`, whose callees state eight of them, passed 3 GB with
  no single proof over 1.4 GB. `equiv_quiet` (`Equiv/Tactic.lean`), which
  `equiv_budget` and `with_budget` use, elaborates without them: that file
  now stays under 1.4 GB. It does not help a single proof that is too
  large.
- `goal_has C` and `goal_lacks C` in a macro of the library: `C` must be
  a constant that the macro's own module imports. If it is not, the macro
  compiles, and the step fails in every theorem without a word. The last
  round lost `mp_path_strip_trailing_separator` that way for a time.
- A guard on a step can cost a theorem elsewhere, so search a selection
  whole after a change to a step, not only the theorems it was meant
  for. The cache keeps what does not import the changed module.
- A name that two library modules define builds in every proof module,
  as each imports one of them, and fails in `Equiv.Proved`, which
  imports them all ("environment already contains ..."). `LocalSlot`'s
  tactic `slot_facts` clashed with `SlotLoop`'s until it became
  `written_slot_facts`. Check a new library module with a scratch file
  that imports every module of the library.
  Do it when you add the module, not at the end: the root
  modules build last, after every proof. A file that imports only its own
  round's modules does not find a clash with another round's.
- A new implicit parameter of a shared definition (the argument type of
  `Equiv.Host.ArgsAre`) can turn a proof that took 0.6 GB into one that
  passes 3 GB: a step left the type open, and the `first` it stood in
  went on to its costly alternative. Name the type in the step.
- In a scratch file, `refine' .. ?hk ..` can fill the hole with a case
  of the same name that an earlier tactic made (`hk.isFalse` from a
  split): give a scratch hole a name no tactic uses (`?zhk`).
- A theorem of another selection, stated again over this selection's
  copy of the Rust function, is proved by `rw [show @<ours> = @<theirs>
  by with_unfolding_all rfl]` and the other selection's script. That
  script names its hoisted callee theorems `@<name>.callee_<f>`, which
  are in the other selection's namespace: `transported_tactic`
  (`src/equiv/sides/linked.rs`) writes them in full.
- The port's `&s[..0]` before a call (`core.slice.index.Slice.index ..
  { «end» := 0#usize }`) is a step of its own, and `ev_call` needs the
  call to be the port's next step: `ev_run`'s rule in
  `Equiv/NullView.lean` takes it first (`index_to_zero`).
- `eff_run`, which runs the static initialiser, passed 3 GB in a
  caller's whole context (`ta_apart` in `add_indent`'s script) and
  takes seconds alone. Clear the context first (`clear * - h0`), as
  `ta_apart` and `ta_strings` do.
- `sym_step_loop` steps into a C loop and unrolls it under the fuel.
  A script that runs the C side up to its loop stops there: `ta_run`
  steps only where `at_loop` fails.
- `rename_i` in a tactic's syntax quotation also names the caller's
  hypotheses that are not accessible. `Equiv.nameSplit` renames by the
  hypothesis itself.
- `split at h` gives the `if`'s equation back last, without the name
  `h`, and the test with a name of its own making (macro scopes).
  `Equiv.nameSplit` names them `h` and `hsplit`, as `split_contra`
  needs.
- The goals `refine'` makes for `?x` holes are synthetic opaque: a
  tactic run on them through `case x => ..` must run under
  `withAssignableSyntheticOpaque`, as `known_call_step` does.
- `evalTactic` of a tactic that fails can recover: it logs the error
  and closes the goal with `sorry`, so `try`, `first` and a `catch` see
  no failure. Run such a tactic under `withoutRecover`, and a `have ..
  := by` under `Term.withoutErrToSorry` too.
- A named hole (`?hy`) in a quotation takes the goal of that name if
  one is left from an earlier step. Give each hole a fresh name
  (`mkFreshUserName`).
- Lean holds what a tactic prints while it runs (`IO.eprintln`,
  `dbg_trace`) and prints it later, so it is lost when the watchdog
  stops the process. To find where a try passes 3 GB, append marks to
  a file (`IO.FS.Handle.mk path .append`, then `flush`).
- `exact Equiv.pass_yield s ⟨..⟩` cannot infer the next state from the
  anonymous constructor. `refine Equiv.pass_yield_of s hloop ?_ ?_`
  names it and the port's equation.
- `rw [← hloop]`, to put the port's call back on the Rust side, also
  rewrites it inside the invariant. `Equiv.agree_rust_eq` and
  `Equiv.pass_rust_eq` change the Rust side alone.
- A search first runs `lake build` of every module its attempt files
  import, with Lake's own parallelism: in a new worktree that is several
  Lean processes of up to 3 GB each, the proof modules of `misc/`
  among them. Build them first, one `lake build <module>` at a time in
  the order of their imports, before any search.
- `simp only [..]` runs only the simprocs it names. A step that leaves
  `(0 - 0).toNat` or `0 + 8` needs `Int.reduceSub`, `Int.reduceToNat`
  and `Nat.reduceAdd` in the list, or the C side splits on a decode
  that cannot fail (`src/equiv/opened.rs`, `UNFOLD`).
- `assumption` unfolds definitions to match, and a memory built by a
  long chain of writes made it take up to 17 s per goal before
  failing. A new operation on memory that closers meet often should be
  `@[irreducible]` with lemmas through it (`reparentMem` in
  `Equiv/Open2.lean`).
- In a tactic run with error recovery (the struct tier's closers), a
  `first` alternative whose nested tactic fails after `all_goals` logs
  the error and admits the goal instead of failing over to the next
  alternative. Run such an alternative under `strict`
  (`Equiv/Open2.lean`), which turns recovery off.
- Two library modules may declare the same name, and each still
  builds, as does every proof that imports one of them. Only a module
  that imports both fails ("environment already contains"), and the
  aggregators (`Equiv.Proved`, `StreamEquiv.Proved`, built by `make
  equiv-build`) import them all. `Equiv.reparent` was in both
  `Equiv/TaBuf.lean` and `Equiv/Open2.lean` (now `reparentMem`). Build
  the aggregators before the last commit of a round. A merge can bring
  such a pair with no textual conflict: the open2 round's `Open2` and the
  second ring round's `RingSteps` both declared `Equiv.obj_bne_null`, and
  `Open2`, which imports `RingSteps`, did not build until it took
  `RingSteps`' lemma. After a merge, build every library module.
- With `CARGO_TARGET_DIR` outside the checkout, the coverage gate of
  `./gates code` runs every test and then fails to write
  `target/lcov.info`, as there is no `target/`. Make the directory
  first (git ignores it).
- A search runs `achates` as it was last built, and `cargo test --bin
  achates` and `cargo clippy` do not build it. A binary older than the
  sources states the old theorems, and `--only` then says "no theorem
  of that name is generated" of a new one. Run `cargo build` after each
  change of the generator, before a search.
- A heartbeat counts allocations, not memory: `ring_copy` passes 3 GB
  inside one `bv_close` that `hb_guard` gives 150,000 heartbeats. Only
  the watchdog bounds the memory. That branch, where the port's
  `copy_from_slice` finds two slice lengths that differ, costs about
  20,000 heartbeats at the level of numbers: `simp` with the `Slice`
  and `usize` lemmas, then `omega` (report, "Status after the third ring round").
- A callee the search proves is a step of its callers only in the next
  search: the statements are written from the cache before the search
  runs. `stream_drop_buffers` under `stream_seek_unbuffered` needs a
  second search after the one that proves it.
- A step can make a try heavier. With `stream_drop_buffers` unfolded,
  `stream_seek_unbuffered` ran out of heartbeats. With it as a step,
  the try passed 3 GB. Measure a try with a new step before you count
  on it.
- The heartbeats the search records for a try are the sum over the
  theorems of its file (`equiv_budget` logs each). A file that proves
  its callees again shows more than its budget (7.56M of 4M). Compare
  counts only between files with the same callee theorems.
- `stream_drop_buffers` and `stream_rebase_position` build at 2.81 and
  2.89 GB, close to the watchdog's 3 GB. Build their modules alone.
- The statements depend on the `Proved/` modules on disk: a caller
  imports a callee's module where it states the callee alike. A run
  that writes the outputs without the selection's proofs states the
  callee theorems again, and its files differ. The pilot tests copy the
  committed proofs into their bridge first.
- A split's refutation pays its budget on each branch that can hold,
  where nothing refutes it: 46 of the 58 tries in a scratch run of
  `ring_copy`. Count the branches that can hold before raising a
  closer's budget.
- `simp_all` fails where it fails on any fact in the context, even with
  the split's condition false alone (`stream_drop_buffers`'s check for
  a failed allocation). `revert_last` puts the condition back in the
  goal for `simp` on it alone.
- `achates equiv` without `--prove` writes `open/Open.lean` with each
  theorem's first-tier script (`equiv_tier0 [..]`), not the struct
  tier's. A script that takes a theorem's unfold list from the first
  `equiv_struct [` after it takes the next theorem's.
- Aeneas writes the port's recursive structs (`stream_h.Stream`) as an
  inductive type of one constructor with a function for each field, not
  as a Lean structure: `isStructure` is false of it, and `v_s.pos` is
  `Stream.pos v_s`, an application. `recordFields?`
  (`Equiv/RingSteps.lean`) reads such a type's fields.
- The file of a `stream/` try whose callees reach the backends proved
  the theorems of 9 backend functions again, as steps, before its own
  (`stream_read_unbuffered`, `stream_seek_unbuffered`,
  `stream_skip_read`). They took 3.78M heartbeats and left 1.6 GB in
  use, so the theorem's own proof started there. Now the file imports
  each callee's module where the last search proved its theorem as the
  caller states it (report, "Status after the third ring round"); a callee the chain tier
  proved (`stream_get_size`) is still unfolded, since its module states
  the chain's goal. A probe of such a
  theorem logs a line before each declaration (`#eval` of an `IO`
  action), to tell their cost from its own.
- A statement that is generated may not elaborate in 3 GB:
  `stream_slice_open2`'s binders alone do not (report, "Where
  `stream_slice_open2` stops"). Check each new statement with `sorry`
  in a scratch file under the watchdog before a search.
- A contract's Lean definition can say less than its plain words and
  its checker: until late in the lists round, `Host.strList` let the
  call leave other blocks live, so no caller with the frame `Unchanged`
  could hold. Read each conjunct of the definition against the checks.
- An edit of a library module that proof modules import (`Fill.lean`,
  `Parents.lean`) leaves those modules out of date, and the search's
  `lake build` of every goal's imports (`prove::build_imports`) then
  builds them several at a time, near 3 GB each. Before any search,
  even `--only`, build every proof module one at a time. The lists2
  round met it again: after an edit of `Equiv/Lemmas.lean`, which every
  module imports, one `--only` run started four Lean processes at once
  for ten minutes. Since the misc4 round, `--only` builds only what the
  named theorems import, but Lake still builds those several at a
  time. Build in dependency order with one `lake build M` for each
  module (a topological sort of the imports), then search.
- In a Lean `do` block, `if a && (← b) then` runs `b` before `a` is
  tested: the `←` is lifted out of the whole `if`. `add_len_bounds`
  called `appArg!` that way on every hypothesis, and Lean panicked on
  the first that was not an application. Nest the two `if`s.
- Inside a macro's quotation, `rfl` as an `rcases` or `obtain` pattern
  is renamed by hygiene and becomes a plain name. Name the equation and
  `subst` it (`strlist_cases` in `Equiv/StrListLoop.lean`).
- A `macro_rules` alternative reaches every module that imports its
  file, however indirectly. `Equiv/StrListLoop.lean` first imported
  `Equiv/FrameSteps.lean`, and with it that file's alternatives for
  other loops; it now restates the one lemma it needed
  (`strList_fieldIs_on`).
- A theorem whose statement states callees' theorems as contracts
  imports `StreamEquiv.Stated.<theorem>` (`src/equiv/stated.rs`), and
  each tier's tactic first unfolds its binders
  (`unfold <theorem>.contract_X at contract_X`). A chain's steps
  (`Equiv/Chain.lean`) restate the dispatcher's statement as written
  and replay its prelude, so the split runs on the final goals
  (`Sides::state_contracts`), after the chains have taken a goal's
  prelude. Run on the goals before that, it left `unfold` lines for
  binders that a chain's step does not have.
- `achates equiv --only` writes `StreamEquiv/Stated/` as a full run
  does (`Sides::write_stated`), for every goal, not only the one named.
- The modules every attempt imports (`project::LIBRARY`: `Contracts`,
  `Lemmas`, `Tactic` and the rest) and all they import are in every
  theorem's cache key (`cache::global_key`). A definition added to one,
  even one no proof uses, searches every theorem of both selections
  again. The misc5 round added `vsnprintf`'s clause on the `va_list`s
  to `Equiv/Contracts.lean` first, then moved it to `Equiv/Printf.lean`
  and let a statement whose binders name it import that module
  (`sides/modules.rs`, `NAMED_MODULES`).
- The port does not call every function C calls: the printf pair is
  proved, but its callers in `misc/` and `stream/` (`json.c`,
  `hash.c`, `network.c`) format with the port's own code
  (`format_d`, `format_f`, the escapes, `conv_s`), so a C call of the
  pair has no port call to pair with in them.
- Two rounds that each keep a file under the file-length gate's 1000
  effective lines can merge past it: after the merges of the misc4 and
  misc5 rounds, `src/equiv/calls.rs` and `src/equiv/sides.rs` had 1003
  and 1008, and the lists2 round moved code to `calls/count.rs` and
  `sides/strlist.rs`. Run `./gates code` after a merge, before the
  search, so that such a move is checked by the pilot tests with the
  rest.
- Other rounds run scripts of the same names in their own scratch
  directories (`regen.sh`, `w.sh`, `lean1.sh`). Record a process id
  where you start the process (`$!`), and check a process's command
  path before you act on it; `pgrep -f regen.sh` finds theirs too.
- Under `Sim` (the strings round), what costs millions of heartbeats is
  a failed match of two runtime operations: the unifier unfolds the
  byte encodings. Choose each rule by syntax (the operation's name, the
  local's slot, the value's type), and never try alternatives in a row.
  `sim_lines` still runs out of heartbeats at `Ptr.diff` and at
  `Ptr.add` or a load on a pointer that was moved (`o + ↑n`) where
  several `Region` facts are in the context: give those steps by name
  (`St.diff_in`, `St.add_view0`, `St.load_byte0`, `St.add_view`), as
  `sim_fill` does.
- Lean 4.36 gives `Decidable` one constructor, so `whnfD` of an
  instance never ends in `isTrue`: evaluate `Decidable.decide`. In a
  tactic, `cond && !(← f x)` runs `f x` before it tests `cond`.
- `Aeneas.Std.Result` is no plain inductive: `injection`, and `cases`
  on an equation of two `ok`s, fail. Use `simp only
  [Aeneas.Std.Result.ok.injEq]` (`ok_same`, `Equiv/SimFill.lean`). The
  port's `let x ← e` is `Aeneas.Std.bind`, not `>>=`.
- `omega` takes `s.length` and `s.val.length`, `i.val` and
  `i.bv.toNat`, and a projection of a tuple before and after reduction,
  for different numbers. State the facts a script hands it with `.val`,
  and `dsimp only` what a `rintro` left first.
- A new module costs less than an edit of one that every proof
  imports: `SimFrame` and `SimView` must not import `BstrRef` or
  `SlotView`. A stronger fact in a callee's theorem (`SlotView`,
  `SlotEnds`) is added where a template asks for it, so the other
  callers' statements, and their heartbeats, stay as they were.
- A function of `stream/` that is a copy of one `misc/` proved, and
  whose theorem assumes the static objects, is not proved by transport.
  A step-logic template takes it (report, "Status after the strings round", "`stream/`'s
  copy"); a tier that unfolds the C side does not get this for free.
- The search's line "N of 3000000 heartbeats" sums the theorem's file,
  callees' theorems included; the budget is each theorem's. The
  sanitizer's file takes 4,376,737.
- A search of several names with `--only` does not fit a 10-minute
  foreground limit, and writes no outputs: run it in the background,
  and read `equiv/attempts/<name>_T<tier>.lean` for the file it tried.
- `src/equiv/testdata/misc_protos.json` and `misc_records.json` are
  what `c_side` (`src/equiv/mod.rs`) reads from mpv's build. The
  strings round wrote them by hand for `lang_compare`, then dumped
  `c_side`'s result with a temporary hook and compared: the same bytes.
- A rewrite lemma with a bound as a hypothesis (`k < n`) is never used
  by `simp only`: nothing discharges the bound. State it as an instance,
  `[NeZero (n - k)]`, which Lean finds for numerals by computing
  (`Equiv/ArrayMember.lean`'s `index_usize_lit`). It does not compute a
  power: write `4294967296`, not `2 ^ 32` (`usize_lit_succ`,
  `Equiv/Passes.lean`).
- `equiv_unfold` rewrites a literal `k#usize` to its bit-vector form, so
  a lemma about `UScalar.ofNatCore k hk` must be a pre-lemma (`↓`), or
  be used in a `simp` without `equiv_unfold`.
- In this Aeneas version a `do` block of type `Result` is
  `Aeneas.Std.bind` (and `Aeneas.Std.uncurry`), not `>>=`. Rewrite with
  `Aeneas.Std.bind_ok` and `uncurry_apply_pair`; `bind_tc_ok` is for
  `>>=` alone. `mp_rand_in_range32`'s loop equation failed at `rfl`
  until its `simp` had `bind_ok`.
- `name` is a token in every file that imports Aeneas
  (`step_array_spec (name := ..)`), so no binder or variable can be
  called that. A statement whose C parameter is called `name` writes
  `«name»` (`src/equiv/sides/tokens.rs`); in a library module, pick
  another name.
- `fun h => by cases h, fun ..` reads as `cases` with two targets. Put
  parentheses around the `by`; the same for `nomatch`. `by decide`
  fails where the goal has free variables. A memory variable called `M`
  hides the monad: write `Achates.M`.
- `casesm* _ ∧ _, ∃ _, _`, the struct tier's second step, fails with
  "no match" where no hypothesis is a conjunction or an existential. A
  script for a function with no such hypothesis adds one first
  (`have h_some : True ∧ True`, `src/equiv/sides/passes.rs`).
- `Def::recursive` (`src/equiv/lean.rs`) takes a function whose body
  names itself as recursive, and leaves it out of the unfold set. A C
  function that takes its own address does (`Ptr.fn "mp_rand_seed"`),
  so its script names the function itself.
- `call_step` refuses a callee with a loop ("its C side is not the same
  at every fuel"). `ev_call n` inside `ev_run [..] n` takes such a
  call; its premises are tried with `assumption`, `bstr_arg`,
  `cstr_arg`, `contract_arg` and `strlist_arg`, and where none fits the
  error names the last: "Tactic `tacticStrlist_arg` has not been
  implemented" means a premise no alternative shows, not a missing
  tactic.
- The error recovery of a `first`'s last alternative (above) also
  reaches a `case tag => ..` inside it. `access_among`
  (`Equiv/Several.lean`) and `random_call` (`Equiv/Entropy.lean`)
  admitted goals that way; each now ends with `| fail ".."`, and uses
  `case'` for a case that need not close its goal.
- A Lean process the watchdog or a time limit kills prints nothing, its
  `trace` output included. To read traces of a try that does not end,
  keep the budget of the tier: the heartbeat error then prints them.
- A fact about a string literal's bytes that a script proves inside its
  theorem (`Region m Statics.str_N ..`) took `mp_getcwd` and the two
  joins past 3 GB. `prove::hoist` moves such a fact into a theorem of
  its own, as it does a callee's.
- A member that is an array of bytes stays out of its struct's relation
  on purpose (`src/equiv/arrays.rs`): with it, the key of every struct
  theorem of `stream/` moved. A frame for a NULL talloc parent moved an
  `OptCStr` statement that existed, so it is limited to where it is
  needed (`owned`).
- A module of `src/equiv/sides/modules.rs` whose file is missing counts
  as empty text, with no error. A new world contract's module also goes
  in `HOST_MODULES` and in `MODULES` of the test
  `every_contract_with_the_world_is_defined`
  (`src/equiv/links_tests.rs`).
- `src/equiv/sides.rs` is within ten lines of the file-length gate's
  limit of 1000 counted lines: put a new method of `Sides` in a module
  under `src/equiv/sides/`. `calls.rs` and `links.rs` are above 940. The
  merge of the nostate and strings rounds took `structs.rs` past the
  limit; its tests are now in `structs_tests.rs`.
- Met in the handles round. In a file that imports Aeneas, a `do` of
  type `Result` elaborates to `Aeneas.Std.bind` and
  `Aeneas.Std.uncurry`, not `>>=`: `Equiv.result_bind_ok` does not
  fire on it; use `Aeneas.Std.bind_ok`, then `rfl`. `simp only` with
  no lemmas does not reduce a `match` on a projection of
  `Stream.mk ..` ("made no progress"): `change` to the callee, `rw`,
  `rfl` (the `port_*` templates of `closing_proof.rs`). Where a
  variable `M : Mem` is bound, write the monad as `Achates.M`. Give
  binder types in `∀ (i : Nat) (blk : Block), M.blocks[i]? = ..`, or
  Lean reports "Invalid field notation". `omega` takes an abbreviation
  and its unfolding for different atoms: `change` first. An invariant
  "an open stores no pointer to an old block" is false: opens store
  string literals (`stream->demuxer = "mf"`), so `NoNewAlias` excepts
  static memory.
- `achates equiv --only NAME --prove` writes no summary and no
  `Proved/` module, but it does write `Structs.lean`, `Closing.lean`
  and `Stated/`. A proved callee becomes a step only in the next
  search, so run each search twice. `lean/Achates/` is in every key of
  the cache: a new runtime file means a full search of both
  selections.
- `cargo test` filters such as `emit::` and `stream` also match tests
  that run `lake build` (the emitter's fidelity test,
  `check::stream_tests`): run every `cargo test` under the same guard
  as Lean.
- A statement that names a backend's predicate must bind what the
  predicate takes: `Backend_stream_cb` takes the registrations'
  callbacks, which the statement of an open does not bind
  (`src/equiv/opened.rs` skips the claim). Compile a regenerated
  `Stated/` module before the commit that holds it.
- `make -n equiv` and `make -n equiv-stream` are no dry runs: the
  recipe names `$(MAKE)`, so make runs the whole line, the search
  included, and the redirect empties the summary first. Read the
  Makefile for the command.
- A goal's text ends in `:= by` and a line `TACTIC` (`prove::proof`
  puts the tier's script there). A statement without them fails at the
  `#print axioms` line with "unexpected token".
- `equiv_struct` runs `casesm*` over the conjunctions and existentials
  among the hypotheses, which fails with "no match" where there is
  none. A script that calls it on a case with only plain hypotheses
  adds one (`tree_make.rs`: `h_and`).
- In a `first` whose alternatives try lemmas of the same conclusion,
  `refine` unifies the lemma's bytes with the goal's by unfolding:
  `CVal.encode ?v` against `bytesAt ..` ran for minutes. Pick the
  lemma by the head of the term first (`wr_of`, `Equiv/TreeBuild.lean`).
  `assumption` on an `AccessOk` goal unfolds sizes the same way: use
  `with_reducible assumption`.
- A named hole (`?a`) in `refine` can be an existing metavariable's
  name and then takes its type. Use `?_`.
- `achates equiv` without `--prove` writes `results.json` and
  `open/Open.lean` as if nothing were proved. To see a statement
  without a search, run it and then `git checkout` those two files.
- Aeneas writes a Rust struct as an inductive type with one
  constructor: `{ x with f := v }` fails ("is not a structure"). Let
  the port's evaluation give the value (`refine ⟨_, by add_rust [..],
  ..⟩`, `tree_add.rs`), or name the constructor.
- `decide` refuses a goal that mentions a variable of the case
  ("Expected type must not contain free variables"), as in
  `Tag_mpv_node (.String x) ≠ 7`: unfold the function first.
- `slot_ok` does not look under the end of a local (`kill`): a proof
  about the memory after a function returned needs
  `accessOk_kill_ne` (`Equiv/TreeApart.lean`).
- `ta_get_parent` answers only for the child made last: ta keeps the
  parent in the first of the list of children. A check that asks for
  an allocation's parent walks `prev` to that child
  (`docs/research/tree-check/node_add_check.c`, `parent_of`).

- Two C functions that call each other are a `mutual` block in the
  emitted Lean. The parser of definitions leaves the line `mutual` in
  the body of the function before the block, and `end` in the last
  one's; `sims::ops` skips both. A template that seems not to take its
  function: print `ops` and compare.
- `blocks::at_calls` gives no step for a callee that the caller hands a
  local of its own (`read_str`'s two `struct bstr`s). A template whose
  tactic reads and ends the locals itself takes the callee's theorem as
  it is (`Sides::ended`, `src/equiv/sides/tree_reads.rs`).
- A theorem said again with one fact more (`src/equiv/ended.rs`,
  `blocks::with_block`) is proved by the old script, so the tier's
  closer must know the fact. To see which case of a closer fails, put a
  copy of its macro in a scratch file with a `trace` in the last
  alternative of each case; the tier itself reports only "`grind`
  failed".
- `by a; b` in a term cannot break after the `;`: the next line is read
  as the enclosing term.
- A theorem's key in `tiers.json` holds the text of the modules its
  template names (`add_module`), and of those the attempt header
  imports, but not of the modules that a template's module imports. So
  an edit of `Equiv/ReadStr.lean`, which `read_str`'s template imports
  through `Equiv/ReadEscape.lean`, leaves `read_str` in the cache. The
  committed proof is still checked: `lake build Equiv StreamEquiv`
  builds it against the new text. Build after every edit of the
  library, before you take a cached result as proved. To hash the
  imports too would start every search over.

## Open

- Freeing streams (report, "Status after the handles round"): `src/equiv/closing.rs` finds
  the function that frees a struct and the closing functions that call
  it back, `closing_proof.rs` holds the proof templates, and
  `sides/closings.rs` joins them to the pairing. The generated
  `StreamEquiv/Closings.lean` holds `Closes_stream`, `Kept_stream` and
  `Chain_free_stream`. Library: `Equiv/Dtor.lean` (the contract of
  `av_free`, `OpenedInner`), `Freed.lean` (the frame `Freed m m' rs`),
  `Wraps.lean` (a stream and those it keeps, by induction),
  `Keeps.lean` (what a close leaves of the outer stream),
  `Closing.lean` (the calls and the loop). The callers of `free_stream`
  (`stream_slice.c`'s `open2`, `stream_create_instance`) are proved since
  the opens round: they tie the three closing functions by fuel
  (`StreamEquiv/CloseFuel.lean`). The port leaked what a wrapped stream
  held in the world (report, "A finding in the port"); it frees it now.
- A tool for straight-line functions with locals and calls
  (`stream_memory.c`'s and `stream_env.c`'s `open2`,
  `parse_slice_range`; most wrappers around `stream_create` look the
  same). Not needed for those three any more: the opens round proved them
  with whole goals over `Tree` (`src/equiv/sides/whole/open.rs`). It would
  let one template take several such functions. Designed in the handles
  round, not written, and nothing of it was compiled. With each callee's theorem given by hand as a kept
  step, the struct tier stops at the first call inside a local's block
  (11 to 14 s), so one big `simp` is the wrong shape. The design:
  - Keep the goal as `Equal R (fun fuel => body fuel) M r` with `M` a
    variable. Normalise only the head of both sides (beta, `let`,
    matcher, projection, as `Equiv.fuelZeta` does; zeta of the whole
    body doubles each join point per `if`), then apply one lemma: for a
    call, `Equal Q c M r'` and a continuation for every result give
    `Equal R (c >>= f) M (r' >>= g)` (from `ev_bind_mono`,
    `Equiv/FuelMono.lean`); for a step that runs, its result; for
    `Ptr.add` and a member's load, the value from a `FieldIs`. Also:
    reassociation, `pure`, undefined steps, `if` (cases on the port's
    `Bool`, `Option` or `special_arg` first), `Locals.splitProd` for
    pairs, head lemmas for the port side, a leaf, and a step that moves
    the final `Mem.popFrame` into the postcondition.
    `Dispatch.applyCallee` is the model for matching a callee.
  - Keep each fact at the memory where it was made, and derive it at
    the current memory backwards through the frames, with one general
    frame that `Unchanged`, `UnchangedIn`, `Grown`, `GrownIn`, `Opened`
    and `OpenedInner` all give (sizes grow; each old block keeps its
    kind and size, and its bytes outside a list of written regions), so
    that each kind of fact needs one lemma.
  - Every `Mem.alloca` comes first, so the locals are the blocks from
    `m.blocks.size` on: state facts with "not one of the locals" built
    in, and writes to locals need no side condition. The invariant of
    the whole run is `OpenedExcept` with the locals hidden. After the
    pop, `Rel_stream` follows member by member, because `NoNewAlias`
    says no member points at a local.
  - Library changes it needs first: (1) `Grown` and `GrownIn` say that
    a new block has no destructor (followers in `Alloc.lean`,
    `Fill.lean`, `Outs.lean`, `AllocStruct.lean`; `misc/`'s
    `bstr_decode_hex`, `bstrdup0`, `bstrto0` and `stream/`'s
    `bstr_decode_hex`, `bstrdup`, `bstrdup0`, `bstrto0`, `col_dup`,
    `mp_icy_new` must prove again; every module imports `Alloc.lean`,
    so every key changes); (2) a `ParentsIn` for live blocks only,
    because no frame speaks of a dead block's parent (done in the urls
    round); (3) the results
    of `bstrdup`, `bstrdup0` and `bstrto0` stated as new blocks at
    offset 0 in the caller's file (`blocks::with_block`), and
    `bstr_decode_hex`'s in its own statement (its proof is near 3 GB
    and must not run again in a caller's module); (4) `bstr0` with the
    block of its view, and `bstr_eatstart0` with where its view lies
    after; (5) `special_arg`'s `Bstr` case with a view that is not NULL
    (`BstrField` allows a NULL start for an empty string, and `bstrdup`
    and `stream_bstr_open2` take `IsBstr`), with a checker over mpv's
    callers of `stream_memory_open` (`demux_lavf.c:451`,
    `demux_playlist.c:663`, `demux_libarchive.c:58`, `demux.c:3744`;
    the last was not checked).
  - Statement changes: the stream as a talloc parent
    (`TallocParent m stream`); the URL, the special `bstr` and, for
    `stream_env.c`, the world's `getenv` answer shorter than the
    model's allocation bound, each a checked hypothesis (the model
    refuses 2^26 bytes or more as `unsupported`, so the statements are
    false without them); and `Sides::plan`
    (`src/equiv/sides/pointers.rs`) must give a proved callee as a step
    where no relation names a function pointer (the gate
    `if used.is_empty() { return None; }`).
- One step of both sides at a time (report, "Status after the strings round"): the program
  logic `Sim` and what holds of the memory between two steps
  (`Equiv/Sim.lean`, `Equiv/SimFrame.lean`, `Equiv/SimView.lean`,
  `Equiv/SimPort.lean`, `Equiv/SimOut.lean`), the step tactics
  (`Equiv/SimTactic.lean`: `sim_begin`, `sim_step`, `sim_lines`,
  `sim_if`, `sim_port`, `sim_call`), the parent of each allocation a C
  function makes (`Equiv/Kin.lean`, `kin_run`), the world of a function
  that fills a buffer of its own (`Equiv/SimGrow.lean`), and the scripts
  (`Equiv/SimCStr.lean`, `Equiv/SimUtf8.lean`, `Equiv/SimRows.lean`,
  `Equiv/SimCopy.lean`, `Equiv/SimFill.lean`). The generator's side is
  `src/equiv/sides/sims.rs` (`TEMPLATES`): a template takes a function
  by how its arguments pass and by the exact list of its C side's
  operations (`ops`), and writes the callees' theorems and one tactic
  call. `Template.layout` says that the C side compares pointers and
  the script shows they are in one block; `Template.ends` asks for
  `SlotEnds` in the callees' theorems (`blocks::with_end`). Next, in
  the order it pays:
  - `mp_parse_escape` is proved (report, "Status after the escape round"): the world
    `Regrow` (`Equiv/SimRegrow.lean`), in which the caller's memory
    changes and stays `Quiet` at its current blocks, and the script
    `sim_escape` (`Equiv/SimEscape.lean`,
    `src/equiv/sides/sims_escape.rs`), which follows the port's
    equation `port = .ok y0` (from the room hypothesis) beside the C
    side's steps: `sim_escape_if` rewrites the equation at each test,
    `Sim.call_ok` takes a callee whose port result the equation gives.
    Use this for any function whose statement has a room hypothesis.
  - `bstr_split_utf8`, `mp_iconv_to_utf8`, `mp_append_escaped_string`
    and `mp_match_lang` are proved ("Status after the escape2 round"). What to use
    again: `Wrote` (`Equiv/SimSplit.lean`) for a store through a
    caller's pointer; `Pristine` and `Making` (`Equiv/SimHandOn.lean`)
    for a function that calls one that allocates; `Parts`
    (`Equiv/SimParts.lean`) for a talloc array in a context of the
    function's own; `Sides::work` (`sims_unescape.rs`) for a C function
    without a port whose loop the port writes inline; `Sim.loop_one`
    (`SimParts`) for a `do { .. } while (0)`; `Sim.loop_both` inside
    `Sim.loop_both` for nested loops (`Equiv/SimMatch.lean`).
  - From the urls round, to use again: `Equiv/SimText.lean` for a string
    rewritten in place, in the caller's memory or in a copy
    (`SimTextCopy`); `Filled` (`Equiv/SimFilled.lean`) for a new
    allocation filled from its start; `NamesHeld` (`Equiv/HeldNames.lean`,
    `Equiv/SimNames.lean`) for arrays of names; `Equiv/StaticRows.lean`
    and `Equiv/StaticMembers.lean` for static tables of pointers, read
    from the snapshot of the static objects (`Equiv/Snapshot.lean`);
    `sim_msg` and `names_msg` (`Equiv/SimLog.lean`,
    `Equiv/SimShown.lean`) for a call that logs, with the literals'
    facts as theorems of their own (`Site::text_facts`); `Handed`
    (`Equiv/SimStolen.lean`) for an allocation a callee returned that
    the function moves; `sim_split_null` (`Equiv/SimNull.lean`) for a
    callee's theorem at a NULL out-pointer, which its own script proves
    again.
  - A port function of `stream/` that wraps one of `misc/` and logs is
    paired with the C function it stands for by `src/equiv/logged.rs`.
  - `read_str` (`json.c`) takes `mp_append_escaped_string` as a step:
    its `h_dst_copied` holds of a buffer that starts as `{0}` where the
    string has an escape before its closing quote, which is when
    `read_str` calls it. `sims::unescape::copied_to` makes that form of
    the callee's theorem, without the case where `dst` is left a view.
  - `Template.facts` is a callee's theorem as the script takes it, most
    often `with_block` and what the script needs besides; a callee that
    may return a view of a static object must not go through
    `with_block` (`parts::as_stated`). `Template.unfolded` names the
    callees without a theorem that the script unfolds.
  - Two library files may not define the same name, though every search
    passes if no attempt file imports both. Build the root
    (`lake build Equiv StreamEquiv`) after a new library file.
  - A callee's proof depends on what its caller's file imports. Two
    traps met here: the steps of `Equiv/SlotLoop.lean` extend the loop
    tier's tactics and break a callee's loop of another shape (the
    step logic imports `Equiv/SlotFacts.lean` alone for that reason, and
    `Equiv/SimScan.lean` does without `Equiv/SimText.lean`: with it, the
    steps of `Equiv/CStrBack.lean` broke the loop tier's script of
    `mp_split_proto`, which has `mp_is_url`'s proof in its file);
    and `macro_rules` alternatives are tried newest first, in the
    order the modules load, so a module whose leaf must come first
    imports the modules it must precede (`Equiv/LocalCStrView.lean`).
    The alternative of `slot_bstr` in `Equiv/Views.lean` has no
    `with_reducible` and can use a whole budget before it fails; it
    is not changed, because every theorem with a view imports it.
  - `Template.tails` (`sims.rs`): whether the callees' theorems say
    where in the argument a view starts (`TailAt`). `bstr_cut` has no
    such theorem.
  - A template that misses after `pilot/` is regenerated: compare the
    C side's operations (`sims::ops`) with the template's `ops` string.
    The match is exact on purpose: a script has one step for each
    operation.
- The adders of `node.c` and `json.c` (report, "Status after the tree3 round" and
  "Status after the tree2 round", which have
  each one's stop in a table). `node_array_add` is proved by the
  template of `src/equiv/tree_add.rs` (`add_goal` in
  `src/equiv/sides/tree_adds.rs`) over `Equiv/TreeGrow.lean`:
  - `Apart R n al X m p v` and `MadeAt` (`Equiv/TreeApart.lean`): a
    node related wherever its bytes are while the blocks outside `X`
    are kept. `Apart.move` carries it to another address and memory.
    `node_init`'s theorem gives `MadeAt` (`tree_made_at`).
  - `OwnArr`, and the generated `Own_<tag>` (`src/equiv/tree_own.rs`,
    in `Equiv/Trees.lean`): a list with no keys owns its array. The
    library is written for the layout of `struct mpv_node` (16-byte
    nodes, the list's members at 0, 8 and 16); `tree_own::fits` says
    whether a tree has it.
  - `addC` is the C side with the maker left open; the emitted function
    equals it by unfolding. `equal_arrayAdd` and `equal_addReject` are
    the two cases of the script; `grow_run` is the growth
    (`MP_TARRAY_GROW`), `tail_done` the call of the maker and the
    count.
  - The node `node_init` makes is owned (`Own_<tag>`, for any set of
    blocks) since the tree3 round: `tree_made_own`
    (`Equiv/TreeMade.lean`) reads it off the steps of the call. A
    caller that makes an array or a map and adds to it (`read_sub`)
    gets the adder's hypothesis from the maker's theorem.
  - The map's adders are proved since the tree3 round (report,
    "Status after the tree3 round"). `OwnMap`
    (`Equiv/TreeMap.lean`) is a node whose list owns two arrays, and
    the generated `Own_<tag>` holds it beside `OwnArr`.
    `Equiv/TreeGrowAt.lean` has the growth of one member of a list for
    any offset and element size (`growAt_run`), as a statement about
    the memory alone. `mapAddC` and `equal_mapAdd` are the adder with
    its two callees left open; `equiv_alloc_new` (`Equiv/TreeKey.lean`)
    proves a copier's theorem with the block of its result (`NewBlk`).
    The adders' theorems also say which node the new element is
    (`last` in `src/equiv/tree_map_add.rs`): the setters read the tag
    from it.
  - The callers: `equal_keyAdd` (`Equiv/TreeCall.lean`) for a C string
    key; `equal_setScalar` (`Equiv/TreeSet.lean`) for an adder and a
    store of a tag and a scalar; `equal_setStr`
    (`Equiv/TreeSetStr.lean`) for an adder and a copy of a C string.
    `SetAt` is a memory that differs in one element and in new blocks;
    `ownMap_setAt` gives the node owned with that element replaced. A
    `double` parameter is related by its bits (`BitsOf`, no NaN: the C
    model does not store one), for every scalar setter.
  - A caller with a local across an adder's call: the adders' theorems
    take a set `Z` of blocks the elements and keys do not depend on
    and give the node owned with the same `Z`. The caller puts the
    local's block in the adder's `Z` and ends the local with
    `ownMap_drop` and `mapGrown_drop` (`Equiv/TreeSetBstr.lean`, for
    `node_map_add_bstr`). `node_array_add`'s theorem has no `Z` yet:
    `OwnArr` leaves out the set, so a caller of the array's adder with
    a local first needs the same parameter there.
  - A search prints the sum of the heartbeats of a theorem's file. The
    setters' files prove four callees first, and print a sum past
    3,000,000 with each proof under its own budget.
- `json.c` is proved (report, "Status after the json round"). What to use again:
  - For a function that writes a tree: `Equiv.memWithout`
    (`Equiv/TreeOutside.lean`), the tree is in no block that the call
    writes, and `Equiv/SimWriteTree.lean`, the induction over its depth
    with the callee's theorem at a smaller tree. For a `char **` to a
    talloc string: `Equiv.TaStr` (`Equiv/TaStr.lean`).
  - For a function that reads a value off a text it changes:
    `Equiv.Read.Gives` is the claim, `Stays` the value that the caller
    may move and read later, `At` the state of the cursor and the text,
    `ListAt` the list under way (`Equiv/Read.lean`,
    `Equiv/ReadList.lean`).
  - For two functions that call each other: a specification of each at
    a depth, a step for each from the other's, and the induction
    (`Equiv.Read.ValueSpec.all`); `read_fuel_mono` shows that more fuel
    changes neither. The steps go before the theorem (`Goal::aux`).
  - For `errno` after a libc call: `Equiv/NumberErrno.lean`. That such
    contracts can be met at the same time is a theorem to write with
    them (`Equiv/NumberErrnoModel.lean`).
  - To prove that a port function returns, and a bound on what it gives,
    use Aeneas's `step*` with a `_spec` lemma for each callee, marked
    `local step`: `Equiv/EscapeTotal.lean` does so for the whole call
    tree of the port's `mp_append_escaped_string`, `strtoll` in it, and
    took less than an hour. A recursive call goes through
    `termination_by` on the function itself, with the decrease as a
    `have` before the call.
  - Not done: that a NUL follows the text the writers
    append, which `ended::with_nul` can say of `bstr_xappend` and no
    writer's theorem says yet; and whose child each allocation of the
    readers is, which `Equiv.Read.GrownBy` leaves out.
- `misc/` has no function left without a statement, and the last
  round's targets are proved (report, "Status after the last round of `misc/`"). What to use again:
  - Contracts of the outside world that share `errno`:
    `Equiv/Files.lean` (streams, `rename`, `unlink`, `realpath`), and
    `Equiv/Hash.lean` for a library's object that several calls work on
    (`hashes` says which bytes a context stands for).
  - A local array of integers filled in a loop: `Equiv/SimSeed.lean`.
    Several locals, some of them handed to callees, and out-pointers
    that may be NULL: `Equiv/SimOuts.lean`, `SimCallIn.lean`,
    `SimSplit.lean` (`Wrote`, the world of a function that writes the
    caller's regions).
  - A string changed in place at a place counted from its end:
    `Equiv/SimTempName.lean`. Printed text with a known width of hex
    digits: `Equiv/PrintfHex.lean`, `HexName.lean`.
  - A function that frees a talloc context of its own at the end: the
    parents of all blocks are then a fact to carry (`Equiv/Kin*.lean`),
    and each callee's contract gets a clause on the objects it leaves
    (`src/equiv/links_clause.rs`).
  - A caller's buffer that a callee may leave a view:
    `Equiv/SimFirstView.lean`, with the statement's two cases in
    `src/equiv/truthout.rs` (`OrView`).
- Where a returned view lies (report, "Status after the views round"):
  `Equiv/Views.lean` (`TailFrom`, `Tail`, `TailAt`, `tail_split`,
  `tail_leaf`, `tail_close`), `src/equiv/views.rs` (which callee
  theorems get the relation) and `src/equiv/short.rs` (the hypothesis
  that the `bstr` is shorter than 2^31 bytes). `split_ext` and
  `bstr_split_tok` are proved with `Equiv/Measure.lean`: the run that
  stores under the fuel bound (`ev_run_store`), the facts and tests of
  a measured view, the port's casts of an `int` position, and two
  `bstr`s stored through pointers (report, "Status after the splits
  round"). The callers round (report, "Status after the callers
  round") made a callee that reads the static objects a step
  (`StaticsReady.frame`), gave a callee's 2^31 bound to its caller
  (`src/equiv/carry.rs`), stated a callee given NULL for the `bstr` it
  may write (`blocks::at_null`, `Equiv/NullView.lean`) and where a
  callee's views lie (`SameBlock`, `SlotView`: `src/equiv/blocks.rs`,
  `Equiv/SlotView.lean`), and took a `misc/` callee's theorem into
  `stream/` (`src/equiv/sides/linked.rs`).
  `mp_get_ext` and `stream/`'s `bstr_getline` are proved. The locals
  round (report, "Status after the locals round") proved `mp_strip_ext`, which hands
  `split_ext` a local set to `(bstr){0}` (`blocks::at_local`,
  `Equiv/LocalSlot.lean`), and `mp_split_proto`, which hands
  `bstr_split_tok` a local it never set (`blocks::at_calls`) after
  `mp_is_url`'s loop: the C side's runs are monotone in the fuel
  (`Equiv/FuelMono.lean`), so `ev_call` binds a callee with a loop at
  its own bound when another follows (`ev_bind_mono`). Next:
  - `bstr_split` is proved (report, "Status after the misc4 round"): `scan_steps`
    (`src/equiv/calls.rs`) runs its own counting loop by `ev_loop`,
    which leaves the fuel bound open for `bstrcspn` after it, then the
    call steps and the slot leaves. The invariant names the bytes of
    the copy of `str` as `str.bytes`, so the views made of the copy lie
    in the block of `str`. Do not import `Equiv/Measure.lean` into such
    a file: its leaf cases made the leaf run out of 4M heartbeats.
  - `stream/`'s copy of `mp_split_proto` is proved (report, "Status
    after the misc4 round"): the linked path (`linked_script`,
    `src/equiv/sides/linked.rs`) states `misc/`'s `bstr_split_tok` for
    the local it is handed (`blocks::at_linked_calls`), the statement
    takes that theorem's bound on `path` (`carry::carry_linked`), and
    `ev_call` keeps the fuel bound open where a callee of the first
    selection with a loop follows (`isCFun`). `normalize_url`,
    `mp_file_get_path` and `mp_file_url_to_filename` call it.
  - A function's locals (report, "Status after the misc3 round"): `Equiv/Framed.lean`,
    `Equiv/FrameSteps.lean` and `Equiv/FrameTactic.lean` give the
    memory of a body as the caller's with the locals' blocks after it
    (`framed m fr`), and one step for each load, store, pointer move,
    pointer difference and `int` operation. Only the template of
    `mp_append_utf8_bstr` (`src/equiv/sides/utf8.rs`, `Equiv/Utf8.lean`)
    uses them so far. `bstrtoll` is proved with the steps of
    `Equiv/LocalCStr.lean` for a C string in a local array (report,
    "Status after the misc4 round"). `bstr_sanitize_utf8_latin1`, which
    grows a local talloc `bstr` through callees, is proved (the strings
    round: `Equiv/SimGrow.lean`, `Equiv/SimFill.lean`).
    `mp_path_exists` and `mp_path_isdir` are proved at the struct tier, which a statement
    with a C string handed to the world now starts at
    (`src/equiv/sides/cstr_world.rs`), with the steps of
    `Equiv/CStrWorld.lean` (`local_cstr`, `local_map`, `local_iff`,
    `local_unchanged`). `mp_mkdirp` is proved (the strings round:
    `Equiv/SimCopy.lean`, with `mp_path_exists`'s theorem as a step).
- A pointer into the C string argument, and a loop that moves a cursor
  (report, "Status after the C strings round"):
  `Equiv/CStrViews.lean` (`CTail`, `StartsAt`,
  `ctail_of_tail`, `bstr_start`) and `src/equiv/cstr_views.rs` (the
  statement, and the callee theorems that get `StartsAt` and `Tail`);
  `Equiv/CursorLoop.lean` (`Cursor.At`, `cursor_loop`) and
  `src/equiv/sides/cursor_loop.rs` (where the template applies).
  `src/equiv/short.rs` now also takes a C string argument from which a
  callee's pointer is measured (`mp_dirname`). The port keeps measuring
  views from the end; the report says why. Next, in the order it pays:
  - `mp_dirname`: proved (the strings round, `Equiv/SimCStr.lean`).
    That `k` is at most the content's length is in `CTail` and in
    `TailIn`, the relation of `mp_basename_bstr`'s view
    (`Equiv/CStrViews.lean`), and not in `TailFrom`: `bstr_splice` does
    not clamp its start (report, "Status after the strings round").
  - `stream/`'s `match_proto`: a result relation for a pointer into the
    argument, or NULL, against `Option<usize>`, its leaf (`url + l + 3`),
    and a lemma for `n` bytes of `strncmp` like `Tree.lean`'s
    `strcmp_eq`. `strncmp` is part of the C model (`Libc.strncmp`), so
    it takes no contract and no checker.
- Static tables (report, "Status after the tables round"): the C side's
  file-scope objects and their types (`src/equiv/sides/globals.rs`), one
  fact per pair of a static object and the port's item of the same name
  (`IsCStr`, `IsTable`, `StrTable` in `Equiv/Global.lean`), each proved
  by `static_global` in a theorem of its own, and the template of a loop
  over tables of strings (`src/equiv/tabloop.rs`, `table_step`).
  `bstr_decode_utf8` has a statement for an output written only where
  the result is not negative (`src/equiv/bstrref.rs`). Next, in the
  order it pays:
  - `bstr_validate_utf8`: proved (the strings round,
    `Equiv/SimUtf8.lean`), with `bstr_decode_utf8`'s theorem as the step
    of each round, stated with where the view it leaves points
    (`SlotView`).
  - `stream/`'s `mp_url_unescape_inplace`: proved (the urls round,
    `Equiv/SimText.lean`, `src/equiv/sides/sims_text.rs`).
  - `canonicalize`: proved with `lang_compare` (the strings round,
    `Equiv/SimRows.lean`, `src/equiv/entry.rs`): `IsRows` relates the
    static array of structs to the port's array, `Entry` a pointer to a
    record to the port's index, and glibc's `bsearch` has a theorem as
    its caller calls it.
  - `check_stream_network`: proved (the urls round,
    `Equiv/SimKnown.lean`, `src/equiv/sides/sims_known.rs`).
- Tagged trees (report, "Status after the trees round"): the relation `Rel_<tag>`
  (`src/equiv/tree.rs`, written to `Equiv/Trees.lean`), the template of
  the two comparisons (`src/equiv/tree_eq.rs`) and the glue
  (`src/equiv/sides/trees.rs`). Next, in the order it pays:
  - `node_map_get`, `node_map_bget`: a result relation for a pointer
    into a tree argument, or NULL, against an `Option` of a tree, and a
    frame lemma for `Rel_<tag>` (by induction over the depth): the C
    side copies its `bstr` key to a stack slot before the loop, so the
    relation must survive a new block. Their loop is the comparison's
    loop over a list, with `bstr_equals0` in place of `strcmp`. They
    take the relation with `P := fun _ => True`: only the comparisons
    leave out doubles and byte arrays.
  - The builders: `node_init` is proved (report, "Status after the tree
    round"), by the
    template for the maker of one node (`src/equiv/tree_make.rs`,
    `Equiv/TreeBuild.lean`): `Building` is the frame of a call under
    way, with one lemma for each step the struct tier leaves in the
    final memory; `field_made` reads a member of the node made back
    through those steps; `tree_made` closes the node's relation. Its
    statement assumes room for the node at `dst`
    (`Equiv.Host.Writable`): without it the statement is false in the
    model, where `dst` may be the block the call's own local gets. The
    adders of `node.c` and the functions of `json.c` are proved since.
- Shapes with no template (report, "Shapes with no template, and why"):
  each function of those groups has its reason there. An integer through
  a pointer has a template (`src/equiv/byref.rs`; `splitmix64` is
  proved). Next, in the order it pays:
  - A `bstr` through a pointer, changed in place: `bstr_eatstart`,
    `bstr_eatstart0` and `bstr_eatend` are proved (`bstr_eatend` with
    `Equiv/Views.lean`'s `BstrIn.store_len_sub` and `rust_guard`).
  - A `bstr` the C side only writes (`bstr_split`, proved, and the
    like): the same callee step, for their loop callees.
    `bstr_decode_utf8` writes only where its result is not negative,
    and has a statement that says so (report, "Status after the tables round"). `bstr_split_utf8`
    returns before its store: stated with `SplitOrNull` since the
    nostate round and proved since the escape2 round.
  - `mp_rand_next`: a struct relation for an array member (`uint64_t
    v[4]`) and struct-tier steps for `Array.index_usize` and
    `Array.update`. It has no loop.
  - A pointer or NULL against an `Option` (`Equiv/OrNull.lean`; report,
    "Status after the results that are NULL or related round").
    `node_map_get` and `node_map_bget` are proved, by the template of a
    lookup in a tree's keyed list (`src/equiv/tree_get.rs`).
    What is left:
    - `match_proto` is proved (report, "Status after the opens round"):
      the result kind `OrNull IsNull (MovedBy url)` (`Res::OptMoved`),
      the hypothesis that `url` is shorter than 2^31 bytes
      (`short::moved`), and the steps of `Equiv/CStrMoved.lean`, with
      `mp_is_url`'s theorem as a step. `normalize_url`, `mp_file_get_path` and
      `mp_file_url_to_filename` are proved (the urls round:
      `Equiv/SimListed.lean`, `Equiv/SimTextCopy.lean`).
    - `bstr_sanitize_utf8_latin1` is proved, in `misc/` and in
      `stream/` (the strings round): the C side returns its input where
      the port returns `None`, and a new `struct bstr` of the port's
      bytes where it returns `Some`. `stream/`'s is no transport: the
      theorem assumes the selection's static objects, which
      `Project::counterpart` leaves out. The template proves it where it
      is, after rewrites to `misc/`'s copies of the port's functions
      (`Site::placed`, `src/equiv/sides/sims.rs`), with `misc/`'s
      theorem of `bstr_decode_utf8` as a step
      (`Sides::linked_summary_of`).
    - `stream_read_complete` is stated (report, "Status after the
      outputs round"): its
      result is `IsNullBstr` against `None`, and its frame `Rebuffered`,
      which allows what it allocates. Open: a loop that grows the
      buffer around `stream_read`, which is open too.
    - `bstr_decode_hex`, `mp_parse_escape`, `mp_append_escaped_string`
      are stated, with a result kind for a truth value and a `struct
      bstr` given back through a pointer (`src/equiv/truthout.rs`) and
      the frames `GrownIn` and `TaGrownIn` (`Equiv/Outs.lean`).
      `bstr_decode_hex` is proved (the misc3 round), `mp_parse_escape`
      since the escape round and `mp_append_escaped_string` since the
      escape2 round.
- Allocation under a talloc parent (report, the section of that name):
  the template, the `alloc` tier and `Equiv/Alloc.lean`. What is left:
  - A parent and an output through a pointer. `bstr_xappend` is proved
    (a talloc buffer that grows: `TaBstr`, `TaGrown`,
    `src/equiv/tabuf.rs`, `Equiv/TaBuf.lean`; report, "Status after the
    appends round"). Its steps and leaf are in
    `Equiv/TaGrow.lean`, which only the theorems of a talloc buffer
    import: `tabuf_open` takes `TaBstr` apart once, `sym_step_tabuf`
    steps the talloc calls, `memmove` and the port's vector, and
    `tabuf_leaf` closes `TaGrown` (one lemma per push, store, move and
    `kill`: `TaFr`) and the final `TaBstr`. They hook into the tier as
    `macro_rules` of `alloc_step` and `alloc_leaf`.
    `docs/research/tabuf-check/xappend_check.c` runs mpv's code against
    what the statement claims, a buffer that moves among the cases.
    Its theorem chains: it assumes and gives back `TaFits`, an
    allocation of at most `max(2^20, 2 * len + 1)` bytes, which
    `docs/research/tabuf-check/bound_check.c` checks on mpv's code (the
    `2 * len` the appends round proposed is one byte short). `add_indent`
    is proved with it as the step of each pass, by the loop template of
    `src/equiv/taloop.rs` and the chain and tactics of
    `Equiv/TaLoop.lean` (report, "Status after the growth round").
    `write_json_str` and `mp_append_utf8_bstr` are proved since: the
    first scans inside its loop and calls `bstr_xappend_asprintf`, which
    has no port call to pair with (the port appends the escapes itself:
    `Equiv/PrintfRun.lean` runs its printf engine on the two formats);
    the second loops in `PUT_UTF8` into a local array and takes a
    contract (`av_log2`), then appends a view of that local, which needs
    `TaApart` for a block of the caller's frame (`taApart_static` takes
    a string literal's). `mp_append_escaped_string` returns a `bool`
    against the port's `Option<&[u8]>`. `mp_parse_escape`, which it
    calls, returns a `bool` and moves `*code`, where the port returns
    the two as a pair. Both have theorems since the outputs round
    (`src/equiv/truthout.rs`; report, "Status after the outputs
    round"), as does `bstr_decode_hex`; all three are proved now. A call that reaches
    `stream_resize_buffer` has a frame of `TaGrown`'s shape now,
    `Rebuffered` (the ring, below): the call may make talloc blocks and
    kill the ring it replaces.
    `free_stream` needs one in which the stream's block and the blocks
    under it die. `read_id` writes a node or a cursor through a
    pointer, which the port takes as `&mut` or returns, so it stops at
    a difference of shape (the parameter counts).
    `resize_append` is an `assert` in the port: it takes only the count.
    Its theorem, proved since the nostate round, says what the C side
    leaves in the buffer the port does not take (`src/equiv/taroom.rs`,
    `Equiv/TaSpace.lean`; report, "Status after the nostate round").
  - A logger: the port drops `struct mp_log`. Where the C side never
    reads it, the statement leaves it out and holds for every pointer
    (`src/equiv/dropped.rs`: `mp_iconv_to_utf8`, whose C logs nothing in
    a build without iconv). Where the C side writes through it, mpv
    prints lines, and the port must print them too: `mp_charset_guess`
    writes five, and has a theorem since the port writes them.
  - `stream/`'s `bstrto0` is proved: `miscCopy` (`Equiv/MiscCopy.lean`)
    rewrites the port's copies of `misc/`'s `clib` functions to the
    originals, which the lemmas name. It is a `dsimproc` in
    `equiv_alloc`'s simp set; the kernel checks the copy and the original
    equal by unfolding.
  - A loop under a parent (`stream/`): `col_dup` is proved by the loop
    rule, then the allocation tier's steps (`alloc_count` in
    `src/equiv/loops.rs`, `alloc_rest` in `Equiv/AllocLoop.lean`). The
    loop does not need `Grown`: it allocates nothing and its invariant
    says the memory is unchanged. The template takes one counting loop
    over a C string argument; a loop that allocates or stores needs an
    invariant with `Grown` in it. The functions of `stream/` that copy a URL and
    rewrite it are proved by the step logic instead (the urls round).
  - A struct allocated under the parent and returned by value
    (`Equiv/AllocStruct.lean`): `mp_icy_new` is proved.
  - Other shapes (`stream/`): a C string that may be NULL against
    `Option<&[u8]>` has a relation (`src/equiv/optstr.rs`,
    `Equiv.OptCStr`; `mp_url_escape`, proved). `stream_read_complete` is proved since the ring
    round (`StreamEquiv/TreeGather.lean`).
- Writes through a pointer: the struct tier has steps for stores
  (`mp_icy_reset` is proved) and for copies (`Equiv/Copy.lean`,
  `bs_fill_buffer` is proved); the two in-place C string functions need
  a loop that writes. The four `open` functions (`s_open`, `open_mpv`,
  `mf_stream_open`, `stream_avdevice_open_f`) are proved: they take
  `Own_stream`, and the closers of `Equiv/StructFrame.lean` keep the
  members' strings and the literal `s->demuxer` now points to apart from
  the writes.
- `priv`: related per backend (`Backend_<file>`, `Rel_priv_<file>`);
  `bs_get_size` and `stream_concat.c`'s `get_size` are proved with it.
- The struct tier's tries at `ring_copy`, for whoever tunes that tier
  again; the function is proved without it (report, "Status after the last round of `misc/`").
  The read and seek round
  measured the rest of this item. With `simp`'s cache kept, its try
  passed 3 GB after 143 s and the watchdog stopped it ("Traps met");
  before, it ended with goals left at 3.95M heartbeats (195 s). The
  loop's first `simp` passes
  `simp`'s cap of 100,000 steps on its goal and fails, so the C side never
  reads a member: the loop splits the port's checks instead, and each of
  the six goals left starts at the read of `s->buf_start`. Putting
  `rust_canon` back in the loop does not change that. With every join
  point kept as `JP` (the rule before the ones that do not branch were
  copied), or with `(config := { maxSteps := 1000000 })` on that `simp`,
  the same `simp` takes the members' reads, and the run then grows past
  2.9 GB (killed after 130 s with the cap raised). Once the C side steps,
  its join points are taken up once each, and `write_bounds` closes the
  bounds of both copies in under 50K heartbeats each (1.76M and 4.8M
  before). A run with marks between the steps (every join point kept and
  `rust_canon` in the loop; a scratch copy of the tier, not committed)
  reaches the port's first check at 1.74M heartbeats and shows where the
  rest goes:
  - The `simp` after the second `memcpy`'s `mem_if` takes 316K.
  - Each `split` of a port check (`uaddOverflow`, the range checks of
    `index_mut`, the length check of `copy_from_slice`) tries to refute
    both branches (`clear_layout; clear_reads`, `simp_all`, then
    `bv_close`). Six attempts that fail cost 0.7M before the second copy,
    100K to 140K each. Refuting only the branch where the port fails
    would save most of it.
  - Refuting the failing branch of the length check takes `bv_close`
    290K heartbeats and 0.8 GB.
  - After the first `copy_from_slice` the port's side is a tree of
    256,675 terms. The `simp` that makes it takes 11K heartbeats, so the
    terms must share most of their parts (`List.setSlice!` 104 times,
    `BitVec.signExtend` 2,424 times). The next refutation passed 2.9 GB
    at 2.97M heartbeats, before the second copy and before `region_copy`
    meets the two copies.
- The ring (report, "Status after the ring round", "Status after the
  read and seek round" and "Status after the second ring round"):
  `RingField` and `RingAt` (`equiv/Equiv/Ring.lean`, written by
  `src/equiv/ring.rs`) relate `stream.buffer`, and `Rebuffered` (also in `Ring.lean`, written by
  `src/equiv/rebuffer.rs`, closed by `equiv/Equiv/Rebuffer.lean`) is
  the frame of a call that reaches `stream_resize_buffer`.
  `equiv/Equiv/RingSteps.lean` steps the talloc calls of a path that
  replaces the ring and the call of the world that `MP_DBG` makes
  (`map_call`), reads after that call through its `Unchanged`
  (`unchangedRun`, `access_call`), and refutes a split's branch by
  `simp` on its condition alone (`revert_last`) or on the facts near it,
  with `bv_close` under a budget of its own (`hb_guard`,
  `Equiv/CachedSimp.lean`). `Equiv/Rebuffer.lean` closes the new ring
  (`ring_new`), the stream's regions through the call and the old ring's
  end (`region_call_frame`), a ring kept with fewer bytes
  (`ring_shrink`) and the frame (`rebuffered_replace`,
  `rebuffered_frame`). `equiv/Equiv/Round.lean` gives
  `mp_round_next_power_of_2` as one value on both sides
  (`src/equiv/round.rs`). `docs/research/struct-check/ring_frame_check.c`
  checks the relation and the frame against mpv's C.
  `stream_drop_buffers` and `stream_rebase_position` are proved with
  them, at 2.54M and 2.61M heartbeats; scratch runs of each reach 2.8 to
  2.9 GB, close to the watchdog's 3 GB (report, "Status after the second ring round"). Next, in the order it pays:
  - The step for `__assert_fail` is made (report, "Status after the third ring round"):
    `Equiv/Assert.lean` (`StaticAt`, `run_assert_fail`, `assert_step`
    as a case of `struct_case`) and the selection's strings module, one
    `StaticStr` theorem for each literal an `assert` passes, proved once
    by `eff_run` (`src/equiv/asserts.rs`, `StreamEquiv/Strings.lean`), in
    parts of at most 8 (`Strings/Part<k>.lean`): each proof keeps its run
    of `init` in memory until its module is written, and one module of
    `misc/`'s 79 passes 3 GB.
  - The ring, the reads and the seeks are proved by the blocks a stream
    owns (`src/equiv/owned.rs`, `src/equiv/sides/owned.rs`,
    `StreamEquiv/Tree*.lean`; report,
    "Status after the fourth ring round"). What is left there,
    in the order it pays:
    - One theorem that closes the contracts of the backends' functions
      (`AllFill`, `AllSeek`, `AllSize`, `AllWrite`) by induction over the
      depth of a stream. The wrapping backends' theorems have the form
      it needs. The backends that wrap none need theirs by blocks:
      `stream_bstr.c`'s three functions, the `seek` and `get_size` of
      `stream_file.c`, `stream_lavf.c` and `stream_cb.c`, `get_size` of
      the three wrappers, and `write_buffer` of `stream_file.c` and
      `stream_lavf.c`. `Shape::Steps` and `Shape::Leaf` should take most
      of them once `find_shape` lets them.
    - `stream_aes_ctr.c`'s `fill_buffer`: a contract for libavutil's AES.
    - The calls the theorems leave out: `stream_peek` for more than 2^24
      bytes (`demux_lavf.c`'s read ahead), and `stream_read_complete` of
      64 MiB or more. Both are the C model's limit on one allocation
      (`Mem.allocLimit`).
  - Two library modules that no proof imports together may declare the
    same name, and each theorem still checks. Only `lake build Equiv
    StreamEquiv` finds it, at the module that imports every proof
    (`StreamEquiv/Proved.lean`). This round had four such names. After
    each merge, build the library's modules and run
    `docs/research/toolchain/duplicate_names.lean`, before the full search:
    it lists every such name in two seconds.
  - For a function that takes a `struct stream` and is no read or seek:
    take `Tree` (or `Bare`) and `KeptIn`. The members `open` and
    `control` write are in `FixedAt`, for which there is no step yet. A
    backend's `priv` is opened by `Loose.file`, `Loose.cb`,
    `Loose.lavf`, `Loose.slice` and `Loose.aes`.
  - The closing functions of the wrapping backends (`s_close`) are proved
    since the handles round.
- A goal written out whole (net round; `src/equiv/sides/whole.rs`). For a
  function that no template takes and that is too large to inline: the
  statement, the script and the list of the C side's operations go into
  `src/equiv/sides/whole/<file>.rs`, with marks for the names, contracts,
  callees and literals that the generator fills in. Such an entry takes one
  function, and `docs/equiv-report.md` must say so. How to write one:
  - Look for a world in the library first (report, "Status after the net round", the table
    under "How"), and add one if none fits. A world is a structure on two
    memories with one lemma for each kind of step.
  - Put a placeholder script in, search with `--only`, and work on the
    attempt's file by hand. Then put the marks back into the script.
  - `simp` and `sim_head` inline a join point (`__do_jp`) where the goal
    has one. Use `Sim.step_all`, `Sim.port` or `beta_reduce` before it, or
    the proof's size doubles at each `if`.
  - Many string literals: `snapshot` the memory of the static objects and use
    `static_text` or `static_strings_once`. One walk of `init` for each
    literal passed 3 GB.
  - Give a callee with many callees its fuel lemma once (`FuelShared`).
  - `--only NAME --keep` writes the module of what it proves, so a caller
    can be tried next without a full search.
- Left by the net round:
  - A contract needs its checker in the same commit. `Contract.readFile`
    stood without one, and was false for a `max_size` below 999.
    `read_file_check.rs`, `lavf_state_check.c` and `icy_state_check.c`
    (`docs/research/contract-check/`) check it, and the state in which
    mpv calls the functions of this round.
  - `Ptr.add` of NULL and 0 is undefined in the model, as in C17. That
    leaves every plain `filename=` header out of
    `mp_parse_content_disposition`'s theorem. To define it, as C2y does,
    changes the runtime under every proof.
- Left by the second opens round (the close round did the rest, "The closed
  theorems" above):
  - `RingOption` holds the option `stream-buffer-size` at 16 MiB, where
    mpv allows 512 MiB. It is the limit of the ring round (`RingAsk`).
  - `stream_create_with_args` takes `special_arg` by the backend
    (`SpecialOk`). `stream_curl.c` is not in the port.
- How the opens round's goals are built:
  - A stream just made is `Newborn` (`StreamEquiv/Opening.lean`), a made
    one `Tree`, and what a call that makes one leaves is `Created`. A
    caller that hands arguments of its own uses `CallArgs.lean`, one that
    frees the stream again `FreeMade.lean`.
  - The `AVIOContext` is one of the stream's own blocks (`CtxAt`,
    `StreamEquiv/TreeContext.lean`). `Loose.context` gives it for a step,
    and `Loose.ctx_wrote` takes a call that wrote it.
  - An `open` that calls `stream_create_with_args` again takes `AllOpen`, and
    its closes tied by fuel (`CloseFuel.lean`), so its statement does not
    grow with the backends. Its closed theorem comes from it.
  - `stream_get_size` and the two that wrap it: a chain ends in a leaf or
    in a stream that holds a context (`src/equiv/chain/held.rs`), whose
    bytes the call may change. Another object of the outside world is one
    more row of `world::HANDLES`.
  - Many literals: `StaticWalk.lean` walks `init` once.
  - A module of `StreamEquiv/Proved/` that is older than a merge can name
    literals by numbers that moved. `--only NAME --keep` builds the
    modules under `NAME` first and stops at such a one: keep that one first.

- Callees taken as parameters (`src/equiv/links.rs`) get their emitted
  definitions or a contract. What is left, in the order it pays:
  - 22 new `stream/` theorems stop at the struct tier
    (`equiv/stream/open/Open.lean` has each first error). They are the
    dispatchers' callers, so the dispatchers' needs below come first. Of
    the 18 `stream/` theorems that stopped at "`simp` failed: maximum
    number of steps exceeded" in the tier's first steps, 14 now get
    through them, since the tier keeps the join points that branch, and
    end with goals the loop leaves (0.87M to 2.5M heartbeats);
    `stream_resize_buffer` runs out of heartbeats; `stream_skip_bom`,
    `stream_seek_skip` and `stream_concat.c`'s `fill_buffer` still stop
    there.
  - Libc contracts the port models: `memrchr`, `strtoll`, FFmpeg's
    `av_log2` and the world's `getenv` have contracts now (report,
    "The contract of `memrchr`" and after). Their callers mostly stop at
    templates: `struct bstr *` outputs (`header_to_utf8`; `split_ext` and `bstrtoll` are proved, the second
    with `Equiv/LocalCStr.lean`, report "Status after the misc4 round";
    `mp_get_ext` and `mp_strip_ext`, which take `split_ext`, and since
    the strings round `mp_dirname` and `bstr_sanitize_utf8_latin1`, are
    proved).
    `strcasecmp` has one (`mp_charset_is_utf8` is proved);
    `mp_charset_guess` has a theorem since the port logs what mpv's
    code logs (rmpv b89ac5a).
  - `misc/`'s port has an outside world now (rmpv `crates/misc/src/host.rs`)
    and its translation no axiom. The world's `stat` and `mkdir` have
    contracts (`Equiv.Host.stat`, `Equiv.Host.mkdir`, checked by
    `docs/research/contract-check/path_check.c`), so `mp_path_exists`,
    `mp_path_isdir` and `mp_mkdirp` are generated, and proved: the first
    two at the struct tier, `mp_mkdirp` by the strings round's template
    for a copy cut in place. A theorem that takes `misc/`'s
    world imports `Equiv.Host`, so `StreamRec` and `MiscRec` meet in one
    environment; rmpv renames `misc/`'s `CArg` to `PrintfArg` for that
    (Aeneas names an enum's discriminant instance after its last name).
  - `ta_xmemdup` is a runtime model and a step of the allocation tier
    (`stream/`'s `bstrdup` is proved with it). `stream_memory.c`'s
    `open2` stops at output through a pointer, and so does
    `stream_env.c`'s `open2` now that `getenv` has a contract.
  - `stream_create_instance` and `mp_parse_icy_metadata` are emitted
    (outside objects are blocks of unknown bytes, `offsetof` is clang's
    constant). `mp_get_config_group`, `mp_log_new` and
    `mp_msg_set_max_level` have contracts of the world
    (`Equiv.Host.configStream` and the rest; `HostContract::args` passes
    the option group's static object), checked by
    `docs/research/contract-check/config_check.c`. 9 of their callers
    now stop at the backends' `open2` through `sinfo->open` (the first,
    `stream_aes_ctr.c`'s, has no template). The net round proves the two
    ICY functions and `load_cookies_from`, the last with
    `stream_read_file2`'s statement as a hypothesis. To use the option contracts a theorem also needs
    the stream's `global` related to the port's `MpvGlobal` (`names`),
    which the stream relation does not do yet, as for `cancel` (report,
    "What blocks the rest").
  - `vsnprintf` has a libc contract (`Equiv.Contract.vsnprintf`,
    `ArgsAre` and `VaHolds` relate a `va_list` to the port's argument
    slice), checked by `docs/research/contract-check/vsnprintf_check.rs`,
    and a clause on the `va_list`s (`Equiv.Contract.vaKept`, in
    `Equiv/Printf.lean`, a binder of its own: `src/equiv/links_clause.rs`), checked
    by `docs/research/contract-check/vsnprintf_va_check.c`.
    A libc contract is offered only where its model is in the
    translation (`Linker::with_rust`), so `stream/` does not get it. It has a second contract since the net round,
    for `%s` and `%.*s` with no model (`Equiv.Printf.Contract.vsnprintfText`).
    `errno` still has none: the report's "Why `errno` has no contract"
    lists what one would take (a binder for its word, failing callees'
    contracts that write it, and the port reading it from results instead
    of `h.errno ()`).
  - Callees in a cycle through a function pointer: the cycle of
    `get_size` is closed by one induction over the chain of streams
    (`src/equiv/chain.rs`; report, "A stream that wraps another"). The
    cycle of `close` is closed too (the handles round). The cycles of
    `fill_buffer` and `seek` keep their contracts: their functions are
    proved by blocks, and one induction over the depth would close them
    (above).
- The outside world (report, "The outside world"). What is left:
  - `stream_file.c`'s `get_size` is proved with the steps of
    `Equiv/Locals.lean` (report, "Locals handed to the world").
    `stream_lavf.c`'s `fill_buffer` is proved since the ring round.
  - The dispatchers take `Backends_stream_<member>` and are proved
    through their callees' theorems (`Equiv/Dispatch.lean`, report "Calls
    through a function pointer"). `stream_get_size` is proved that way:
    it takes the theorems of `bs_get_size` and of the `get_size` of
    `stream_concat.c`, `stream_file.c` and `stream_lavf.c` for a stream
    that wraps none, and goes through the `get_size` of
    `stream_aes_ctr.c` and `stream_slice.c` by induction over the chain
    (`Chain_stream_get_size`), which proves those two as well.
    The callers of the other three members are proved by blocks (the ring,
    above).
  - Only a function that calls through the member in its own body takes
    the backends and the callees' theorems (`require_backends`,
    `src/equiv/sides/pointers.rs`). Given them, the functions that reach
    such a call only through a callee took up to twice as long, and still
    stopped before it. Once a dispatcher is proved, they should take its
    theorem as their callee's step, not the backends'.
  - Each caller proves its callees' theorems again in its own file (the
    prover hoists them to theorems of their own there):
    `stream_read_unbuffered` spends most of its time on them. Importing
    the callee's own module (`StreamEquiv.Proved.<callee>`) instead needs
    that module built before the search's attempts, and its statement
    equal to the caller's copy (the cache key would have to hold it, as
    the transport tier's does).
  - The wrapping backends (`stream_aes_ctr.c`, `stream_concat.c`,
    `stream_slice.c`) read their inner stream through `p->inner`
    (`streams` in `stream_concat.c`) and call the dispatchers on it. The
    chain relates the inner stream of `stream_aes_ctr.c` and
    `stream_slice.c`: an inductive predicate whose constructors are the
    wrappers (`Chain_<dispatcher>`, written beside the relations), with
    the closure of the cycle's fuel parameters (`<thm>.cyc`), one step
    per constructor proved at the struct tier's tactic, and the induction
    (`<thm>.chain`), all written into each theorem's own file. The
    generator finds such a cycle itself (`Sides::cycles`): a member whose
    variants call the dispatcher on a `struct stream *` their record
    holds. Only `get_size` fits so far. `stream_concat.c` holds a
    `struct stream **` against a `Vec Stream`, a tree rather than a
    chain, with a loop over it: it needs a relation of the array and a
    loop rule first.
  - A search after adding a tier, or a root of the bridge's Lake package,
    starts from an empty cache: the global cache key holds the tiers and
    the `lean_lib` blocks. Plan a full search of both selections.
  - A call through a pointer to a function the selection does not
    define calls a class named after the pointer's C type
    (`[Ext.«long(*)(void*,long)»]`; `indirect` in
    `src/emit/expr/call.rs`). A theorem whose C side calls a client's
    callback takes `cbs`, the client's callbacks per registration, and
    the contracts `readFn`, `seekFn`, `sizeFn`, `closeFn`
    (`src/equiv/callbacks.rs`, `Equiv/Host.lean`; report, "Status
    after the indirect round"). `stream_cb.c`'s `seek`, `get_size` and
    `s_close` are proved.
    A second client registry would go in `CLIENTS` and `POINTER`.
  - The third kind of contract: a C function outside both selections
    against a function of the port that takes the world (`WORLD_FNS`,
    `src/equiv/worldfn.rs`). `m_option_parse` against
    `parse_byte_size` is the first; its check is
    `docs/research/contract-check/option_parse_check.rs`.
  - A frozen world: a contract holds for every state of the world, as the
    C model keeps none. A function that calls the world twice with the
    same arguments (a `read` loop) needs a C model with a world state.
- The arguments of an open (report, "Status after the args round"). A struct the C side
  takes through a `const` pointer and the port gives back is "given
  back read-only" (`read_only` in `src/equiv/shape.rs`). The `void *`
  `special_arg` has a predicate of its own, `Special_stream_open_args`
  (`src/equiv/special.rs`; the list of streams of `stream_concat.c` is
  an `Equiv.PtrArray`, `Equiv/PtrArray.lean`): a theorem whose C side
  reads the member takes it and, where the port panics on a variant,
  that the field is not that variant
  (`docs/research/special-check/special_check.py`). `Opened` now also
  follows a callee that allocates under the stream (`allocates_under`
  in `src/equiv/opened.rs`). Values the port returns with its status
  that C writes into its backend's record are claimed where the status
  is `STREAM_OK` (`src/equiv/privout.rs`, `parse_slice_range`). Next,
  in the order it pays:
  - `stream_memory_open2` stops at its local `data`, which it hands to
    `bstr_eatstart0` before the call of `bstr_decode_hex`, as
    `stream_env_open2` does (below), and needs the same steps. Past
    them, `bstr_decode_hex` (proved in `stream/` since the misc3 round)
    takes `BstrSlot` of the local, `OtherView`, the length of
    `bstrdup`'s result below `allocBound`, and `ParentsIn`, which the
    statement assumes since the lists round.
    `parse_slice_range` waited for the `stream/` copy of
    `mp_split_proto`, which the misc4 round proves (report, "Status
    after the misc4 round"). The lists2 round's search, after both
    rounds, tried it, and the struct tier inlined `mp_split_proto`:
    `plan` (`src/equiv/sides/pointers.rs`) gives callees' theorems as
    steps only to a theorem whose relations name one of the stream's
    function pointers. It needs that for direct calls too, with the
    local handed by address (`&proto_with_range`), as the env and memory
    opens do.
  - `stream_env_open2`: since the lists round `getenv`'s string is the
    world's (`Host.getenvWorld`, `WorldBlock`, `Equiv/Env.lean`), which
    `Opened` allows, and the statement assumes `ParentsIn`, so it says
    what is true. The struct tier inlines `bstr_eatstart0`,
    `bstr_eatstart`, `bstr_startswith`, `bstr_cut`, `bstrdup0`,
    `bstrdup` and `stream_bstr_open2` into one goal, which does not fit
    its budget even with the four steps of
    `docs/research/open2-locals/Steps.lean`. It needs the callees'
    theorems as steps (`callee_call`), and the `stream/` copies of all
    its callees are proved. Tried by hand in the lists2 round (report,
    "Status after the lists2 round", "Where `stream_env_open2` and `stream_memory_open2`
    stop"), that stops at the first call, `bstr0(stream->url)`, inside
    the block of its local `data`: `local_assoc` (`Equiv/Locals.lean`)
    brings only the world's calls to the front of a local's block.
    Next, in order: bring a call of the selection out of a local's block
    as it does the world's; premises that the tier could derive but does
    not hold as hypotheses (`IsCStr` of the URL after the push, `BstrIn`
    of `data` after the store, from `BstrIn.store`, and `OtherBlock` of
    the local and a literal); facts across the frames `UnchangedIn` and
    `Grown` (`carry` takes `Unchanged` only); a bound on the length of
    `getenv`'s string, for `bstrdup`; and, where `getenv` returns NULL,
    `IsCStr` at `data.start` for the `%.*s` of `mp_msg`, which
    `bstr_eatstart0`'s theorem would give if it said where its view
    lies (`Equiv/ViewBlock.lean`).
  - `stream_concat.c`'s `open2` and `free_stream` need a relation of a
    stream of any backend (each backend's `Backend_*` under the
    pointers it names), so that a call through a stream's pointer has
    a theorem. The dispatchers stop, since the lists round, at the
    shapes in the report's table after the lists ("Status after the
    lists round"):
    `get_safe_protocols` is stated with `StrList`, and
    `mp_tags_set_bstr` needs a counted sibling of it, not this one.
  - The contracts of `av_aes_alloc`, `av_aes_init` and `av_aes_crypt`
    (`docs/research/contract-check/aes_check.rs`) are taken since the net
    round (`Equiv/Aes.lean`), and `parse_url` and `apply_keystream` are
    proved with them. `stream_aes_ctr.c`'s `open2`
    needs a frame that allows the destructor it sets on its `priv`
    (since the handles round there is one, `OpenedInner` of
    `Equiv/Dtor.lean`, and a contract with no port function,
    `src/equiv/calleefn.rs`, which `av_free` uses).
  - `free_stream`: in the model, only an `aes_ctr` stream has a block
    with a destructor (`docs/research/destructor-check/destructor_check.py`).
    Proved in the handles round: the emitted C runs that destructor,
    and the theorem takes `Equiv.TaTree` (at most that one under each
    stream), not that no block has one.
- Lists of C strings (report, "Status after the lists round" and
  "Status after the lists2 round"): `Equiv/StrList.lean` (`StrList`, `NewStrList`, `Made`,
  `ListOnly`, and the contract `Host.strList` of the FFmpeg lists, which
  `docs/research/contract-check/lavf_list_check.c` checks) and
  `src/equiv/strlist.rs` (a list the C side reads against the port's
  `&[Vec<u8>]`; a NULL list is not covered). `ParentsIn`
  (`Equiv/Parents.lean`, `src/equiv/parents.rs`) speaks of every live
  block (the urls round), and a theorem assumes it where its function frees,
  calls by name one that frees a local it made, or returns a list
  (`NewNames k`, which says `Made`, `NewStrList` and that the list has
  fewer than `2 ^ k` names). The rules miss a caller that makes a block and frees it
  through a callee that reads it from memory (a ring replaced twice in
  one call). Since the lists2 round a walk of such a list that returns
  at the first string a callee accepts has a template
  (`src/equiv/strloop.rs`, `Equiv/StrListLoop.lean`), and
  `add_len_bounds` (`Equiv/Lemmas.lean`) passes by a slice whose
  elements are not bytes: `bstr_find_in_list0` and `bstr_in_list0` are
  proved. Next:
  - `get_safe_protocols`, `get_unsafe_protocols`,
    `stream_get_proto_list`, `stream_has_proto` and
    `stream_print_proto_list` are proved (the urls round). `NamesHeld`
    (`Equiv/HeldNames.lean`) is the memory of a function that holds such
    lists, `Equiv/SimNames.lean` the rules on it, and
    `src/equiv/sides/sims_lists.rs` the five templates, one for each
    function. Another function that builds a list takes the rules as they
    are and needs a script of its own.
  - `mp_parse_content_disposition` is proved since the net round, over
    `Equiv/SimScratch.lean` and with `GrownOrLoose` as its frame. It says
    nothing of a header without `filename*` (report, "Status after the net round").
  - `mp_match_lang` is proved since the escape2 round (report, "Status
    after the escape2 round"): a step logic template (`src/equiv/sides/sims_match.rs`), not
    a loop template.
  - `stream_slice_open2`: its statement elaborates since the lists2
    round, its 18 stated contracts being definitions
    (`StreamEquiv/Stated/stream_slice_open2.lean`, `src/equiv/stated.rs`).
    Its try stops at the struct tier's first `simp`, which unfolds the
    615 definitions it reaches and passes its cap of steps: the inner
    stream's `stream_create_with_args` and `free_stream` have no theorem
    (their shapes are not built), and `parse_slice_range` is open
    (report, "Status after the lists2 round").
  - `mp_tags_set_bstr` is emitted beside `stream/` and proved since the
    net round (`Equiv/Tags.lean`: a map by the role of each of its
    blocks).
- `stream/`'s rows with no theorem (report, "Status after the args round": where the
  `open2` family, `parse_slice_range`, `free_stream`, `open_cb` and the
  dispatchers stop after the args round; "Status after the indirect
  round": where `stream_cb.c`'s `fill_buffer`, `open_cb`, `free_stream`,
  `parse_slice_range` and the `open2` rows stop; "Status after the open2
  round" and "Status after the opens round": the open2 family, the
  callees with neither a definition nor a contract, the rows with no
  template; "Status after the statics round": the tables of
  rows not matched, of callees with neither a definition nor a
  contract, and of rows with no template). `av_bswap32` and
  `av_bswap64` are FFmpeg's header functions, which the port writes as
  the byte loops `rb64` and `wb64`; `ta_oom_p` and `ta_oom_s` have no
  counterpart, as a Rust allocation that fails aborts in the allocator;
  `stream_aes_ctr.c`'s `priv_destructor` is a talloc destructor, which
  the model's `ta_free` never runs (since the handles round the emitted
  C that frees a stream runs it, `lean/Achates/Destructor.lean`). Most callees with neither take or return
  FFmpeg's objects (`AVAES`, `AVDictionary`, `AVIOContext`'s `error`,
  the strings `av_opt_get` allocates), which the model's memory did
  not hold and the port has as values. The net round's contracts relate
  them: by a predicate on the pointer (`ciphers`, `dicts`, `names`), and
  the context by its 208 bytes, which the contracts may change. Most such rows have other callees with neither
  after the one they name. `m_option_parse` has its contract now (the
  third kind, above), and `parse_slice_range` its statement (the args
  round, above).
- Printf (report, "Status after the misc5 round"): `src/equiv/printf.rs` (a `va_list`
  or `...` against the port's `&[PrintfArg]`, with `VaHolds` and
  `ArgsAre`; the C `int` against `Result<i32, PrintfError>`,
  `PrintfRes`; the hypothesis `h_<args>_modelled`), the template
  theorems of `Equiv/Printf.lean` and the script of
  `src/equiv/sides/printf.rs`. The hypothesis is checked at every call
  of the pair by `docs/research/contract-check/vsnprintf_modelled_check.rs`,
  which lists the calls: a new call fails it until it is listed and
  passes. `json.c`'s writers are proved on it (report, "Status after the json
  round").
- `mp_isalnum` (3.07M of 8M) and `h_to_i` (4.19M of 8M) are the closest to
  their budgets. `mp_isalnum` takes 59k through its callees' theorems.
- `make ci` was run with Lean last in PATH only.
- The sections of `docs/equiv-report.md` after the first describe the
  first run and were not rewritten.
- `equiv/wip/` holds the agents' standalone proofs; `Proved.lean`
  supersedes them.
- The brief the agents worked from: `docs/research/equiv-agent-brief.md`.
