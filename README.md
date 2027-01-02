# Achates

![coverage](https://coveralls.io/repos/github/PhillipChaffee/achates/badge.svg?branch=main)

Translates C into Lean 4, so that properties of C code can be proved and a
Rust port can be proved equal to the C it replaces.

[Aeneas](https://github.com/AeneasVerif/aeneas) translates Rust into Lean.
In the Aeneid, Achates is the companion who never leaves Aeneas's side.
Achates the tool does for C what Aeneas does for Rust, so the two outputs can
be compared inside one proof assistant.

Status: pilot. The first target is the `misc/` folder of
[mpv](https://mpv.io), for the [rmpv](https://github.com/PhillipChaffee/rmpv)
port. Achates emits all 141 of its functions and the 33 header functions
they reach; what it cannot translate faithfully it refuses, and there is
nothing left to refuse in `misc/`. See [docs/pilot.md](docs/pilot.md).

The front end, which reads C through clang into a typed intermediate
representation, is described in
[docs/frontend-report.md](docs/frontend-report.md).

The back end, which emits Lean definitions from that representation and
provides the Lean runtime they run on, is described in
[docs/backend-report.md](docs/backend-report.md).

```sh
achates emit --compile-commands PATH --select misc/ --out DIR --name Misc
```

writes a Lake project to `DIR` and prints, for every function, whether it was
emitted and why not. `--select` may be given more than once. A selector names
a folder (`misc/`), a file (`misc/bstr.c`), or single functions of a file
(`common/common.c:mp_log2,mp_round_next_power_of_2`): those functions and the
functions of the same file they call. `make pilot-emit` adds
`mp_round_next_power_of_2` of `common/common.c` to `misc/` this way.
`--with` takes selectors too, for files emitted beside the selection:
their functions come after the selection's own, and their static objects
are numbered after its own, so the selection's definitions stay as they
were. `make pilot-emit` emits the `misc/` functions that `stream/` calls
and that read `misc/`'s static objects beside `stream/` this way, so that
they read `stream/`'s copies of those objects. `lean/` holds the runtime; `pilot/misc/` holds the
output for mpv's `misc/`; `make ci` builds both.

```sh
achates check --compile-commands PATH --select misc/ --name Misc \
  --cflags-file harness.rsp --link-file harness-link.rsp --json check.json
```

runs every emitted definition against the compiled C it came from, on
generated inputs, plants bugs in the C to show the comparison notices them,
and says per function whether the two agree. How it works and what it found
on `misc/` is in [docs/check-report.md](docs/check-report.md); `make
check-misc` reruns it and writes `pilot/misc/check.json`.

The equality theorems between the emitted `misc/` and the rmpv port's Aeneas
output, their generator (`achates equiv`) and the measured proof rate are
described in [docs/equiv-report.md](docs/equiv-report.md); the bridge Lake
project is `equiv/`.

The second target is mpv's `stream/`: `pilot/stream/` holds the emitted
Lean, `make check-stream` checks it against the compiled C, and
`pilot/stream-checks/` drives a live `struct stream` on both sides. What
is emitted, what is not and why is in
[docs/pilot-stream.md](docs/pilot-stream.md).

The third is mpv's `common/`: `pilot/common/` holds the emitted Lean of all
197 functions, and `make check-common` checks it against the compiled C:
169 functions agree on every input compared and 28 cannot be checked, most
for want of a model of FFmpeg. The results are in
[docs/check-report.md](docs/check-report.md#results-on-common).

## License

MIT, see [LICENSE](LICENSE). The Lean under `pilot/` and `equiv/` that is
translated from mpv keeps mpv's license, which is LGPL 2.1 or later for most
of those files.
