# Equiv: notes for whoever continues

State: `misc/` 38 of 43 generated theorems proved; `stream/`
(`make equiv-stream`, outputs in `equiv/stream/`) 17 of 32, the open
ones mostly copies into a buffer, writes through a pointer, and Rust
sides that reach an Aeneas axiom (`docs/equiv-report.md`, the `stream/`
section). Callees a C function takes as parameters get their emitted
definitions or a contract ("Callees taken as parameters" there). Branch
`phillip/happy-ptolemy-n7uzzt`.

## Run it

- `export PATH=$PATH:$HOME/.local/lean/bin` with Lean LAST. Its bundled
  clang breaks the C builds if found first.
- `make equiv` needs `../rmpv` as a sibling and Aeneas at
  `/home/user/spike-aeneas/dist/backends/lean` (absolute in
  `equiv/lakefile.toml`). Worktrees must be siblings of the checkout.
- One theorem: `achates equiv ... --only name --prove` (no cache, no
  output files; without `--prove` it prints the predicted tier).
- `make equiv-stream` after `make equiv`: a `stream/` theorem about a
  `misc/` function is proved by the `misc/` theorem (transport tier), and
  its cache key holds that proof.
- A cold full search takes about 30 min at `--jobs 2`; building
  `Equiv.Proved` takes about 10 min and more than 4.6 GB.

## Machine

- 4 cores, 15 GB. The container restarted three times under load. Run one
  Lean process per agent, under a watchdog on RssAnon (3 GB), not
  `ulimit -v` (it breaks Mathlib's mmaps). Commit after every step.
- Only the designated branch can be pushed. Agents work in sibling
  worktrees on local branches and are merged here.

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
- Bump `SEARCH_VERSION` in `src/equiv/cache.rs` when a script changes, or
  the cache hides the change.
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
  (`Equiv/Tier2.lean`) cannot import `LoopTactic`. A theorem that assumes a
  contract is therefore proved by the callee-step script (`ev_run`,
  `calls_run`), never by tier 2.
- A libc contract's C side takes no fuel, so `call_step` leaves the
  callee's fuel as a goal of type `Nat`. `contract_fuel` closes it with 0
  (`Equiv/Contracts.lean`).
- A callee theorem's instance binders are explicit in its `have`
  (`(inst_<name> : C)`, `explicit_instances` in `src/equiv/calls.rs`):
  `call_step` gives a callee's theorem one argument per binder, in order.
- `bstr_case_startswith`, `bstr_case_endswith` and `mp_charset_is_utf16`
  stop at their third local: `equiv_mem` does not simplify
  `m.blocks.size = m.blocks.size + 1 + 1`. With a lemma for it (tried, not
  committed) they stop later, at the `bstrcasecmp` call whose `bstr` is
  read from the local that `bstr_splice`'s result was stored in.

## Open

- Writes through a pointer: the struct tier has steps for stores
  (`mp_icy_reset` is proved) and for copies (`Equiv/Copy.lean`, none
  proved with them yet). `ring_copy` needs them with two copies, the
  strings of its `assert`, and `unsigned` against `u32`; the four
  `open` functions need the regions their members point to kept apart;
  the two in-place C string functions need a loop that writes.
- `priv`: related per backend (`Backend_<file>`, `Rel_priv_<file>`);
  `bs_get_size` and `stream_concat.c`'s `get_size` are proved with it.
- `bs_fill_buffer`: the struct tier now has steps for its local copy of
  `p->data` (`Mem.alloca`, `loadAgg`, `storeAgg`, reads from the copy,
  `popFrame`), for `memcpy` (`run_memcpy_if`, `write_bounds`), for a NULL
  `start` (`run_add_null`) and for `int` and `size_t` against `usize`
  (`width_cases`, `bv_close`). It is still open, for time and memory:
  the main loop takes about 150 s and 2.9 GB, and stops where the port
  binds the pair `index_mut` gives (`let (s1, index_mut_back) ← ..` is
  `Std.uncurry`). With `Aeneas.Std.uncurry_apply_pair` in the loop the
  port's side goes on, and the loop passes 3 GB (killed after 500 to
  600 s). Next: smaller memories (after a local ends, the memory is
  `{ blocks := (wr ..).blocks.modify k kill, vaArgs := (wr ..).vaArgs, .. }`,
  each write four times; `(wr m b o bs).vaArgs = m.vaArgs` and the frame
  lemmas restated for that form would cut it), and the C side's steps
  done once, before the port's branches split the goal. `ring_copy` was
  not reached.
- Callees taken as parameters (`src/equiv/links.rs`) get their emitted
  definitions or a contract. What is left, in the order it pays:
  - The port proposal (report, "A proposal for the port"): 74 of the 85
    `stream/` functions this work was about reach an opaque module or a
    `Vec` function Aeneas has no model of, on the Rust side.
  - `mp_msg` has no contract and blocks 23 `stream/` functions on the C
    side.
  - More libc contracts the port models: `memrchr` (8 in `misc/`),
    `strcasecmp`, `strtoll`. `mp_log2` (7) and `mp_round_next_power_of_2`
    are defined in `common/common.c`, outside both selections: emit
    them, or check a contract against the compiled function on all 2^32
    inputs.
  - `structs.rs`'s `dispatched`: skip a callee that itself matches on
    the enum, so that `Rel_stream` relates `get_size`
    (`stream_get_size`'s `_ =>` arm is one arm per variant after
    Aeneas).
  - Contracts of callees in a cycle through a function pointer
    (`get_size`, `fill_buffer`) are assumed, not discharged: that needs
    one induction on the fuel over the whole cycle.
- `mp_isalnum` (3.07M of 8M) and `h_to_i` (4.19M of 8M) are the closest to
  their budgets. `mp_isalnum` takes 59k through its callees' theorems.
- `make ci` was run with Lean last in PATH only.
- The sections of `docs/equiv-report.md` after the first describe the
  first run and were not rewritten.
- `equiv/wip/` holds the agents' standalone proofs; `Proved.lean`
  supersedes them.
- The brief the agents worked from: `docs/research/equiv-agent-brief.md`.
