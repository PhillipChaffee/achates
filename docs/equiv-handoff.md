# Equiv: notes for whoever continues

State: `misc/` 36 of 36 generated theorems proved; `stream/` (`make
equiv-stream`, outputs in `equiv/stream/`) 7 of 13, the other 6 being the
first theorems about a `struct stream` in memory (`docs/equiv-report.md`,
first section). Branch `phillip/happy-ptolemy-n7uzzt`.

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
  proof: `#print axioms rmpv_stream.stream_h.Stream` lists the four.
- A Rust branch moved into a helper (rmpv's complexity splits) changes the
  Aeneas side only: the walk template follows loop-free helpers to the loops
  they start (`inner` in `walks.rs`), `let (a, b) ← f ..` is
  `Aeneas.Std.uncurry` (`sym_step_loop` applies `uncurry_apply_pair`), and
  `head_split` finds the Rust side's test under the binds of the rest.

## Open

- The `struct stream` theorems `stream_tell`, `bs_seek` and `open_s`
  check with no error, but their axioms include the four opaque Rust types
  of `stream_h.Stream`, so they do not count. Either rmpv defines those
  types, or "proved" is widened to the axioms the Rust definitions already
  depend on (never `sorryAx`). That is the user's decision.
- Paired functions with no theorem template; most take an external
  function as a parameter (an indirect call through a struct's function
  pointer counts as one). This is the next real work.
- `mp_isalnum` (3.07M of 8M) and `h_to_i` (4.19M of 8M) are the closest to
  their budgets. `mp_isalnum` takes 59k through its callees' theorems.
- `make ci` was run with Lean last in PATH only.
- The sections of `docs/equiv-report.md` after the first describe the
  first run and were not rewritten.
- `equiv/wip/` holds the agents' standalone proofs; `Proved.lean`
  supersedes them.
- The brief the agents worked from: `docs/research/equiv-agent-brief.md`.
