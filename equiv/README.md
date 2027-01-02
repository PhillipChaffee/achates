# equiv: C and Rust sides of each selection in one Lean project

This Lake project builds both halves of the equality theorems, for every
selection:

| Library | Source | What |
| --- | --- | --- |
| `Misc` | `../pilot/misc` | mpv's `misc/` as Achates emits it, on the runtime in `../lean` |
| `MiscRec` | `../../rmpv/pilot/misc-lean` | the rmpv port as Aeneas translates it (`-loops-to-rec`) |
| `Stream` | `../pilot/stream` | mpv's `stream/` as Achates emits it |
| `StreamRec` | `../../rmpv/pilot/stream-lean` | the port of `stream/`, which holds its own translation of `misc` (`rmpv_stream.rmpv_misc`) |
| `Common` | `../pilot/common` | mpv's `common/` as Achates emits it |
| `CommonRec` | `../../rmpv/pilot/common-lean` | the port of `common/`, which holds its own translation of `misc` too (`rmpv_common.rmpv_misc`) |
| `Equiv` | here | the correspondence, the proof tiers, the general lemmas, and the proved theorems of `misc/` |
| `StreamEquiv` | `stream/` | the proved theorems of `stream/` |
| `CommonEquiv` | `common/` | the proved theorems of `common/` |

The generated sides are libraries of this package, not required packages,
because their Lake packages share names (both of `misc`'s are called
`misc`). None is edited.

| File | Content |
| --- | --- |
| `Equiv/Basic.lean` | The correspondence: integers, outcomes (`Agree`, `Equal`), memory (`Region`, `IsBstr`, `IsCStr`, `Unchanged`) |
| `Equiv/Simp.lean` | Tier 1's rewriting of both sides' primitive operations into bit-vector `if`s |
| `Equiv/Tactic.lean` | The tier 0 and tier 1 scripts, and `equiv_budget` (a theorem's heartbeat budget, and a report of what it used) |
| `Equiv/Mem.lean` | Tier 2: the C memory operations on a caller's memory extended by a call's locals, pointer equality (`s_eq`, `s_eq_frame`) and what two regions say about each other |
| `Equiv/Libc.lean` | Tier 2: `bytesAt`, `checkRange`, `memcmp` of the C model over regions |
| `Equiv/Port.lean` | Tier 2: the port's `memcmp` loop, by induction |
| `Equiv/Budget.lean` | Tier 2: one byte of a caller's region read on both sides (`s_add_frame`, `s_load_u8_frame`), and the integer facts for its bounds |
| `Equiv/CStr.lean` | Tier 2: C strings (`strlen` of the C model, the port's `strlen` loop and `cstr`, what `IsCStr` gives a script), a local built member by member (a compound literal), and a call's blocks kept and dead in one pass (`Kept`, `Fr`) |
| `Equiv/Lemmas.lean` | The steps of the tier 2 script (`sym_step_mem`, `sym_step_eq`, `sym_step_cstr`, `sym_step_byte`, `region_facts`, and `sym_stuck_abort`, which stops a run at an operation no rule covers), its leaf closer, `StaticsReady` |
| `Equiv/Offsets.lean` | Tier 2: pointer arithmetic inside a region and past it (undefined), part of a region as the port's sub-slice, signed subtraction that can overflow, a `bstr` built over part of a region, join points of a `do` block (`JP`) |
| `Equiv/OffsetsTactic.lean` | Tier 2: the offset steps (`sym_step_off`, `sym_step_slice`, `sym_step_ub`, `sym_step_prune`), the arithmetic closer `off_arith`, the `bstr` leaf closers, and the steps that merge branches (`sym_step_merge`, `sym_step_split`) |
| `Equiv/OffsetsCalls.lean` | A function without a loop whose callees stay folded (`calls_run`): the callee theorems as steps, the string literals it passes (`static_strings`), a store into a local after a call (`store_under`), and a `bstr` a callee returned moved to the caller's last memory (`SameBlock`, `IsBstr.move` in `Offsets.lean`) |
| `Equiv/Tier2.lean` | The tier 2 script `equiv_tier2`, one list of steps from the files above, and `equiv_tier2m`, the same with branches merged: the code after an `if` that only assigns a variable runs once |
| `Equiv/Attr.lean`, `Equiv/LoopAttr.lean` | The simp sets, declared apart from their lemmas |
| `Equiv/Rotl.lean` | The simproc that repairs the `Decidable` instance of an `if` whose condition was rewritten |
| `Equiv/Tables.lean` | The tables tier: a C `static const` integer array against the Aeneas constant array, and `static_region` for string literals |
| `Equiv/Global.lean` | Static objects against the port's constants: `StrTable` (an array of `char *` against a function from an index to a byte slice), `static_global` (any of `StrTable`, `IsTable` and `IsCStr`, from `StaticsReady`), the loop tier's step at a table and at a C `int` count held as a `usize` (`table_step`, `cI32u`), and the leaf closer of an optional C string (`optcstr_leaf`) |
| `Equiv/CStrBack.lean` | A C string the function writes in place and gives back: `strlen` on both sides at a string whose slice may hold a NUL before its end, the port's read and write of a byte against the C side's load and store (the store undefined where the block is not writable), and the leaves (`cstr_back_step`, `cstr_back_leaf`) |
| `Equiv/TaBuf.lean` | A talloc buffer that grows, against the port's `Vec<u8>`: the relation (`TaBuf`, `TaBstr`), the hypotheses (`TaFits`, `TaApart`, `TaRoom`, `NotStatic`), the frame of the call (`TaGrown`, built one push, store, move and `kill` at a time by `TaFr`), the buffer after it (`TaFresh`), and the runtime's `talloc_get_size`, `talloc_realloc_size` and `memmove` as lemmas |
| `Equiv/TaGrow.lean` | The allocation tier's steps and leaf for such a buffer, tried first in the theorems that import it: `TaBstr` taken apart once (`tabuf_open`), the talloc calls and the port's vector (`sym_step_tabuf`), and the leaf (`tabuf_leaf`), which also shows that the allocation after the call fits its length (`TaFits`) |
| `Equiv/TaLoop.lean` | Calls in a row on one talloc buffer: the buffer's facts from call to call (`TaChain`), the static objects past a growth (`staticsReady_taGrown`, `Keeps`), a literal apart from the buffer (`taApart_static`), and the tactics of the loop template for a caller that grows its buffer by calls (`src/equiv/taloop.rs`: `ta_replay`, `ta_run`, `known_call_step`, `ta_count`) |
| `Equiv/Measure.lean` | The loop tier's run that stores into memory a callee left under the fuel bound (`ev_run_store`), and the steps of the two functions that need it: `split_ext` (a view measured from the start of its argument, the tests of the measure, and the leaf with `(bstr){0}` and the compound literal stored into `*root`) and `bstr_split_tok` (the port's casts of an `int` position as C's, and two `bstr`s stored through pointers) |
| `Equiv/Loop.lean` | The loop rule `forIn_agree`: a fuel-bounded C loop against the Aeneas recursive function, by one induction on a measure |
| `Equiv/LoopStore.lean`, `LoopRegion.lean`, `LoopFrame.lean` | Loop tier memory: locals stored more than once, a pointer walking a caller's region, bodies whose callees have frames |
| `Equiv/LoopCStr.lean`, `LoopLibc.lean`, `LoopWalk.lean` | Loop tier: `strchr`, `memchr` and pointer difference, walks over C strings |
| `Equiv/LoopTactic.lean` | The loop tier's script (`loop_rule`, `call_step`, `split_contra`) and `equiv_tier3` |
| `Equiv/Enum.lean` | The enumeration tier `equiv_enum`: a function of one 8-bit argument, on each of its 256 values |
| `Equiv/Write.lean` | Writes the C side completes: the memory after a write (`wr`), each store, addition, read and `memcpy` as defined or undefined (`run_storeBytes_if`, `run_add_if`, `run_loadBytes_if`, `run_memcpy_if`), reads after writes (`run_load_wr_apart`, `run_load_wr_encode`), what a write leaves in a region (`region_wr_in`, `region_wr_apart`, `region_nil_wr`), `ApartAt` and `UnchangedIn` (memory unchanged but for the bytes of some regions, kept by writes inside them: `unchangedIn_wr_of`, `Covers`) |
| `Equiv/Struct.lean` | A C struct in memory against a Rust struct, member by member (`FieldIs`, `BitsAre`, `CStrField`, `OptCStrField`, `BytesField`, `BstrField`, `BstrAt`), the apartness of a buffer from a struct (`FieldApart`), and the struct tier `equiv_struct` with its steps for writes (`struct_objs`, `mem_if`, `unchanged_wr`, `bstr_nil`), for a backend's state (`fields_back`, `proj_mk`), and `struct_step`, the step a later module gives it (`host_call` in `Equiv/Host.lean`) |
| `Equiv/Copy.lean` | The struct tier's locals and copies: a block pushed and ended (`s_alloca_lt`, `s_popFrame`), a `struct` copied whole and read back, `memcpy` bounded by the regions a claim names (`write_bounds`) against the port's `copy_from_slice` (`region_wr_copy`) |
| `Equiv/Contracts.lean` | Callees taken as parameters: a theorem of another selection moved to a C side whose binders have values (`equal_c_congr`), and the contracts of the libc functions the port models (`strncasecmp`) |
| `Equiv/HostSeen.lean`, `Equiv/HostSeenWorld.lean` | The contracts of `Equiv/Host.lean` that `stream_file.c`'s read takes, for a world that goes on between calls: each call is answered by the state the last one left. The second is such a world, a file read in pieces |
| `Equiv/HostSeenMore.lean`, `HostWriteSeen.lean`, `HostSeenWorldMore.lean` | The same for what the other functions of the backends call: seeks, writes, sizes, closes, options, lists of names. The last has them in the file |
| `Equiv/SeenSteps.lean`, `SeenNames.lean`, `CalleeSeen.lean`, `KeepsSeen.lean` | The steps of the tactics that carry how the world is seen, where the context says it: to the end of a path, through a loop, over a callee's theorem, and over calls that keep it |
| `Equiv/Inward.lean`, `Equiv/SimSeen.lean`, `Equiv/InwardMisc.lean` | That a program's own steps leave the world outside (`Inward`, `inward`), the rule that keeps what is known of the world over such a step (`Sim.carry`), and ten functions of `misc/` that call nothing outside |
| `Equiv/Host.lean` | The contracts between the C callees of the outside world (`mp_msg`, `fstat`, `read`, `avio_size`, ...) and the methods of the port's `Host` (`rmpv_stream.host.Host`), and `host_call`, the struct tier's step that applies one. It imports `StreamRec`, so it is a root of its own, which `Equiv` does not import |
| `Equiv/Ring.lean` | A ring buffer a struct points to (`RingField`, `RingAt`: its bytes before `buf_end`, a length of `buffer_mask + 1` that is a power of 2, a talloc block with no destructor and nothing under it), its apartness from the other members' strings (`RingApart`), the frame of a call that may replace it (`Rebuffered`), and the struct tier's closer of `RingAt` (`ring_frame`) |
| `Equiv/Rebuffer.lean` | The struct tier's closer of `Rebuffered` (`rebuffered_frame`), imported by the theorems whose C side reaches `stream_resize_buffer` |
| `Equiv/Structs.lean` | Generated when some theorem takes a struct by pointer (only `stream/` has one now): the relation (`Rel_<tag>`) of each such C struct to its Rust struct, and the maps from the port's `*Fn` enums to C function pointers |
| `Equiv/Proved/` | Generated: one module for each theorem some tier proved, with that tier's script and budget, and a check of its axioms |
| `Equiv/Proved.lean` | Generated: imports every module of `Equiv/Proved/` |
| `open/Open.lean` | Generated, not built: the theorems no tier proved, each with its first error |
| `results.json`, `summary.txt` | Generated: per function, what happened, with each theorem's tries |
| `tiers.json` | Generated: the search cache, per theorem its outcome, tries, budgets and times, under a key of everything the outcome depends on |
| `attempts/` | Generated, not committed: one Lean file per try |
| `stream/` | The same generated files for `stream/`, with its proofs in `stream/StreamEquiv/Proved/` and its relations in `stream/StreamEquiv/Structs.lean` |
| `common/` | The same generated files for `common/`, with its proofs in `common/CommonEquiv/Proved/` |
| `stream/StreamEquiv/Io.lean`, `IoAll.lean`, `Op.lean`, `OpAll.lean` | mpv's own functions behind a stream's pointers, and the induction that they do what the port's do. The closed theorems (`stream/StreamEquiv/Proved/<name>_closed.lean`) stand on it |
| `stream/StreamEquiv/StillSeen.lean`, `IoAllSeen.lean` | The same for a world that goes on between calls: each backend's functions, and the induction. The `_seen_closed` theorems stand on it |
| `stream/StreamEquiv/WorldGoesOn.lean`, `FromSeen.lean`, `WorldSeenHolds.lean` | What these theorems say: `stream_read` over a file that comes in pieces, the old theorems from them, and a world for the contracts of calls that make or free blocks |
| `stream/StreamEquiv/World.lean`, `WorldHolds.lean`, `WorldRun.lean` | One world in which every contract of the closed theorems holds, and runs of mpv's C in it |

`make equiv` (in the repository root) regenerates the generated files of
`misc/` and builds the project, `make equiv-stream` those of `stream/`, and
`make equiv-common` those of `common/` (the port is found at
`RMPV_COMMON_LEAN`, by default in the checkout of rmpv beside this one);
`make equiv-build` only builds it, which checks the committed proofs and
their axioms. A theorem whose `tiers.json` entry still holds is not run
again; `achates equiv --prove --no-cache` searches every theorem. The report
is `../docs/equiv-report.md`.

`achates equiv --out DIR` writes a selection's files into `DIR`, which must
be the source directory of a library `<Root>Equiv` of this project (`Root`
being the C side's root namespace). Without it the files go here, and the
proofs into `Equiv`. A theorem of such a selection about a function the
first selection proved too (`stream/`'s copy of `bstr_cut`) is proved by
that theorem, imported from `Equiv/Proved/` (the transport tier), and a
caller uses it as a step the same way.

A function that takes a struct by pointer gets a theorem when the generator
can relate the struct: from clang's layout of the C struct and the Aeneas
definition of the Rust struct, it writes `Rel_<tag>`, one fact for each
member whose C type and Rust field type it knows (integers, `_Bool`
bit-fields, `char *` as a byte vector or an optional one, `unsigned char *`
as a byte vector, and function pointers as the port's `*Fn` enums). The
relation's doc names the members it leaves out; a theorem holds whatever
the C side keeps there. A function that only reads the struct is stated
with the memory unchanged; one whose Rust side returns the struct with its
result, with the memory unchanged but for the struct's bytes and the struct
still related afterwards. A `void *` buffer against a `&mut [u8]` is a
region holding the slice's bytes, at least as long as the C length
argument and apart from the struct; the theorem says the C side writes
nowhere else and leaves there the bytes of the slice Rust gives back.

## Setting up

The project needs Lean 4.36.0, Mathlib `v4.36.0` and the Aeneas Lean library
at `/home/user/spike-aeneas/dist/backends/lean` (the copy the rmpv pilot
used; `lakefile.toml` names it). To reuse the Mathlib that is already built
for that copy instead of downloading and building it again:

```sh
mkdir -p equiv/.lake
ln -s /home/user/spike-aeneas/lean/.lake/packages equiv/.lake/packages
```

`lake build` from clean then takes about 4 minutes on 4 cores for `misc/`,
most of it the Aeneas output (`MiscRec.RmpvMisc`, 3.5 minutes), and as much
again for `StreamRec.RmpvStream`.
