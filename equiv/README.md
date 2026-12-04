# equiv: C and Rust sides of misc/ in one Lean project

This Lake project builds both halves of the equality theorems:

| Library | Source | What |
| --- | --- | --- |
| `Misc` | `../pilot/misc` | mpv's `misc/` as Achates emits it, on the runtime in `../lean` |
| `MiscRec` | `../../rmpv/pilot/misc-lean` | the rmpv port as Aeneas translates it (`-loops-to-rec`) |
| `Equiv` | here | the correspondence, the proof tiers, the general lemmas, and the proved theorems |

Both generated sides are libraries of this package, not required packages,
because both of their Lake packages are called `misc`. Neither is edited.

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
| `Equiv/Loop.lean` | The loop rule `forIn_agree`: a fuel-bounded C loop against the Aeneas recursive function, by one induction on a measure |
| `Equiv/LoopStore.lean`, `LoopRegion.lean`, `LoopFrame.lean` | Loop tier memory: locals stored more than once, a pointer walking a caller's region, bodies whose callees have frames |
| `Equiv/LoopCStr.lean`, `LoopLibc.lean`, `LoopWalk.lean` | Loop tier: `strchr`, `memchr` and pointer difference, walks over C strings |
| `Equiv/LoopTactic.lean` | The loop tier's script (`loop_rule`, `call_step`, `split_contra`) and `equiv_tier3` |
| `Equiv/Proved.lean` | Generated: the theorems some tier proved, each with that tier's script and budget, and a check of its axioms |
| `open/Open.lean` | Generated, not built: the theorems no tier proved, each with its first error |
| `results.json`, `summary.txt` | Generated: per function, what happened, with each theorem's tries |
| `tiers.json` | Generated: the search cache, per theorem its outcome, tries, budgets and times, under a key of everything the outcome depends on |
| `attempts/` | Generated, not committed: one Lean file per try |

`make equiv` (in the repository root) regenerates the generated files and
builds the project; `make equiv-build` only builds it, which checks the
committed proofs and their axioms. A theorem whose `tiers.json` entry still
holds is not run again; `achates equiv --prove --no-cache` searches every
theorem. The report is `../docs/equiv-report.md`.

## Setting up

The project needs Lean 4.36.0, Mathlib `v4.36.0` and the Aeneas Lean library
at `/home/user/spike-aeneas/dist/backends/lean` (the copy the rmpv pilot
used; `lakefile.toml` names it). To reuse the Mathlib that is already built
for that copy instead of downloading and building it again:

```sh
mkdir -p equiv/.lake
ln -s /home/user/spike-aeneas/lean/.lake/packages equiv/.lake/packages
```

`lake build` from clean then takes about 4 minutes on 4 cores, most of it
the Aeneas output (`MiscRec.RmpvMisc`, 3.5 minutes).
