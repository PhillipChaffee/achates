# Equiv: notes for whoever continues

State: 36 of 36 generated theorems proved (`docs/equiv-report.md`, first
section). Branch `phillip/happy-ptolemy-n7uzzt`.

## Run it

- `export PATH=$PATH:$HOME/.local/lean/bin` with Lean LAST. Its bundled
  clang breaks the C builds if found first.
- `make equiv` needs `../rmpv` as a sibling and Aeneas at
  `/home/user/spike-aeneas/dist/backends/lean` (absolute in
  `equiv/lakefile.toml`). Worktrees must be siblings of the checkout.
- One theorem: `achates equiv ... --only name --prove` (no cache, no
  output files; without `--prove` it prints the predicted tier).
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
- A Rust branch moved into a helper (rmpv's complexity splits) changes the
  Aeneas side only: the walk template follows loop-free helpers to the loops
  they start (`inner` in `walks.rs`), `let (a, b) ← f ..` is
  `Aeneas.Std.uncurry` (`sym_step_loop` applies `uncurry_apply_pair`), and
  `head_split` finds the Rust side's test under the binds of the rest.

## Open

- Paired functions with no theorem template; 52 take an external function
  as a parameter. This is the next real work.
- `mp_isalnum` (3.07M of 8M) and `h_to_i` (4.19M of 8M) are the closest to
  their budgets. `mp_isalnum` takes 59k through its callees' theorems.
- `make ci` was run with Lean last in PATH only.
- The sections of `docs/equiv-report.md` after the first describe the
  first run and were not rewritten.
- `equiv/wip/` holds the agents' standalone proofs; `Proved.lean`
  supersedes them.
- The brief the agents worked from: `docs/research/equiv-agent-brief.md`.
