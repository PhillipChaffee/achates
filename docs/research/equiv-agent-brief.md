# Shared brief: closing open equivalence theorems in Achates

You are one of six agents working in parallel, each on one group of open
"Rust port equals C" theorems. Read this whole file, then your own goal.

## Background

- `/home/user/achates` (Rust tool + Lean runtime) translates mpv's C `misc/`
  to Lean. Aeneas translates the Rust port (`/home/user/rmpv`) to Lean.
  `achates equiv` generates one theorem per paired function and tries fixed
  proof scripts (tiers 0, 1, 2). 13 of 36 are proved; 23 are open.
- Read first: `equiv/README.md`, `docs/equiv-report.md`, `equiv/Equiv/*.lean`
  (Basic, Mem, Libc, Port, Lemmas, Tactic), `equiv/open/Open.lean` (open
  theorems with first error), `equiv/summary.txt`, `src/equiv/*.rs`.
- Each open theorem's last attempt is a standalone file in
  `/home/user/achates/equiv/attempts/<name>_T<tier>.lean` (not committed;
  copy the ones you need into your worktree).

## Your workspace: a private worktree

Five other agents are editing the same repository. Never edit, build in, or
commit in `/home/user/achates` itself.

```bash
cd /home/user/achates
git worktree add /home/user/achates-wt-<group> -b equiv-wip/<group>
cd /home/user/achates-wt-<group>
cp -r /home/user/achates/equiv/.lake equiv/.lake
cp -r /home/user/achates/lean/.lake lean/.lake
cp -r /home/user/achates/pilot/misc/.lake pilot/misc/.lake
```

The worktree must be a sibling of `/home/user/achates` (the lakefile reaches
`../../rmpv`). For cargo, set `CARGO_TARGET_DIR` to a directory of your own
(copying `/home/user/achates/target` first saves a full rebuild) so you do not
fight over the lock.

Lean: always `export PATH=$PATH:$HOME/.local/lean/bin` (Lean LAST; its
bundled clang breaks C builds if found first).

## Machine limits (important)

4 cores and 15 GB RAM shared by six agents.

- Run at most ONE Lean process at a time yourself.
- Wrap every Lean run in a timeout and an RSS watchdog that kills it above
  2 GB (do not use `ulimit -v`; it breaks Mathlib's olean mmaps). A stuck
  proof can eat 7 GB+ and take everyone down.
- Do not run the full `make equiv`, `make check-misc`, or `--no-cache`.
  Prove your theorems as single files with `lake env lean <file>` in `equiv/`.
  I rerun the full search once after merging everyone.
- Modal is allowed if you need more compute: `MODAL_*` credentials are in the
  environment; `pip install modal`. Use it only if local runs are the
  bottleneck, do not put secrets or the user's name/email in anything sent
  there, and say in your report what ran there. Results that count must
  still be re-checked locally by `lake env lean`.

## What counts as proved

A theorem counts only if its file elaborates with no errors and
`#print axioms` lists only `[propext, Classical.choice, Quot.sound]`.
Forbidden everywhere: `sorry`, `axiom`, `native_decide`, `bv_decide`,
`partial`, `unsafe`, `implemented_by`, changing a theorem's statement to make
it easier, weakening `Agree`/`Equal`/`Region`/`IsBstr`/`IsCStr`, editing the
generated C-side or Rust-side Lean.

If a theorem is FALSE (C and Rust really differ, or the model differs from
real C), do not bend anything: stop on that theorem and report the exact
counterexample input and which side is wrong.

## How the work must be shaped

The goal is general machinery, not 23 one-off proofs: new general lemmas and
tactic rules, so that the generator's fixed scripts (or a new fixed tier /
script variant chosen by the theorem's shape) prove the theorem
automatically. A hand-written proof per theorem is acceptable only where
you show the general route is not feasible, and then say so.

To keep six branches mergeable:

- Put new lemmas in NEW files named for your group (e.g.
  `equiv/Equiv/CStr.lean`), imported where needed. Keep edits to shared
  files (`Lemmas.lean`, `Tactic.lean`, `Mem.lean`, `Libc.lean`,
  `src/equiv/*.rs`) small and local, appended rather than rewritten.
- Do NOT commit regenerated outputs: `equiv/Equiv/Proved.lean`,
  `equiv/open/Open.lean`, `equiv/results.json`, `equiv/summary.txt`,
  `equiv/tiers.json`, `docs/*`. Instead commit each theorem you prove as a
  standalone checked file under `equiv/wip/<group>/<name>.lean` containing
  the statement exactly as generated, the script, and `#print axioms`.
- No regression: the 13 proved theorems in `equiv/Equiv/Proved.lean` must
  still build with your changes (`cd equiv && lake build`, once, at the end,
  under the watchdog).
- `cargo fmt --check`, `cargo clippy` and `cargo test` must pass if you
  touched Rust.

## Git rules

- Commit in your worktree on `equiv-wip/<group>` only. Do NOT push. Do not
  create a PR.
- Author and committer must be `Phillip Chaffee
  <phillipdensmorechaffee@gmail.com>` (check `git config user.email`; set
  it locally if different). No `Co-Authored-By`, no "generated with", no
  session links, no model names in commits, code or comments.
- One commit per finished piece of work.

## Final report (plain English, short sentences)

- Per theorem in your group: proved (heartbeats, seconds) or open (the exact
  step where it stops and what is still missing) or false (counterexample).
- New lemmas/rules, one line each, and which shared files you touched.
- How the generator should pick your script (shape rule), and whether you
  wired that in.
- Anything another group will need from you, or you from them.
- Commits (hash + subject). What ran on Modal, if anything.
