#!/usr/bin/env python3
"""Check, on mpv's sources, what three theorems about misc/ assume of the
arguments, at every caller mpv has.

* `mp_guess_lang_from_filename (name, lang_start, flags)`: the pointers to
  the two integers it writes are NULL or point to no object of static
  storage duration (`h_lang_start_heap`, `h_flags_heap`,
  `src/equiv/intout.rs`). The function reads its table of flag words after
  it wrote through them. Each argument must be `NULL` or `&x`, where `x` is
  a variable the calling function (or the macro the call is in) declares,
  and not `static`.
* `mp_mkostemps (template, suffixlen, flags)`: the string is apart from
  `errno` and shorter than 2^31 bytes (`h_errno_template`,
  `h_template_short`). The argument must be a variable or member whose last
  assignment before the call is an allocation of talloc's (`mp_path_join`
  or `ta_asprintf`), which lies in a block of its own; its other bytes are a
  path the caller was handed, which no system call takes from `PATH_MAX`
  (4096) bytes on.
* `mp_hash_to_bstr (ctx, data, len, algorithm)`: the name of the algorithm
  is `MD5` or `SHA256`, the two the port has (`h_algorithm_known`,
  `src/equiv/sized.rs`). The argument must be one of the two literals.

The program finds the callers, and fails unless they are the ones listed
here, so that a new one is looked at.

Usage: callers_check.py <mpv tree>
       callers_check.py <mpv tree> --plant P
         checks a copy of the sources in memory with a planted bug P
         (`static`: a caller's `start` made `static`; `pointer`: a caller
         passes a pointer it was handed; `literal`: a file name that is not
         an allocation; `caller`: a new caller; `algorithm`: another
         algorithm of FFmpeg's) and exits 0 only if the check fails.

On mpv 0.41 it prints 3 calls of the first, 2 of the second and 4 of the
third, none outside the hypotheses.
"""

import pathlib
import re
import sys

GUESS = "mp_guess_lang_from_filename"
MAKE = "mp_mkostemps"
HASH = "mp_hash_to_bstr"
EXPECTED = {
    GUESS: ["player/command.c", "player/external_files.c", "test/language.c"],
    MAKE: ["demux/cache.c", "misc/io_utils.c"],
    HASH: [
        "player/configfiles.c",
        "video/out/gpu/lcms.c",
        "video/out/gpu/shader_cache.c",
        "video/out/wayland_common.c",
    ],
}
ALLOCATES = ("mp_path_join", "ta_asprintf", "talloc_asprintf")
PLANTS = {
    "static": ("player/external_files.c", "int start = 0;", "static int start = 0;"),
    "pointer": (
        "player/external_files.c",
        "(dename, &start, &flags)",
        "(dename, opts->start, &flags)",
    ),
    "literal": ("demux/cache.c", 'mp_path_join(cache, cache_dir, "', '("'),
    "caller": (
        "demux/cache.c",
        "static void cache_destroy",
        "static int planted(char *s)\n{\n    return mp_mkostemps(s, 0, 0);\n}\n\n"
        "static void cache_destroy",
    ),
    "algorithm": ("video/out/gpu/lcms.c", '"SHA256"', '"SHA512"'),
}


def arguments(text, at):
    """The arguments of the call whose `(` is at `at`, split at the commas
    outside parentheses."""
    out, depth, start = [], 0, at + 1
    for i in range(at, len(text)):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                out.append(text[start:i].strip())
                return out
        elif c == "," and depth == 1:
            out.append(text[start:i].strip())
            start = i + 1
    raise ValueError("a call without an end")


def body_before(text, at):
    """The text of the function around `at`, up to there: mpv starts and ends
    a function's body with a brace in the first column. A macro's own lines
    are in there too."""
    return text[text.rfind("\n{", 0, at) + 1 : at]


def is_local(body, name):
    """Whether the last declaration of `name` in `body` is there and not
    `static`."""
    found = re.findall(
        rf"^[ \t]*((?:static |const )*(?:enum |struct |unsigned )?\w+) {name}\b *(?:=[^;]*)?;",
        body,
        re.M,
    )
    return bool(found) and "static" not in found[-1].split()


def is_allocated(body, name):
    """Whether the last value `body` gives `name` is a new allocation."""
    found = re.findall(rf"(?<![\w.>]){re.escape(name)} = (\w+)?\(", body)
    return bool(found) and found[-1] in ALLOCATES


def check(sources):
    ok = True
    for function, files in EXPECTED.items():
        seen = []
        for name, text in sorted(sources.items()):
            comment = re.compile(r"/\*.*?\*/|//[^\n]*", re.S)
            text = comment.sub(lambda m: "\n" * m[0].count("\n"), text)
            for c in re.finditer(rf"\b{function}\s*\(", text):
                before = text[text.rfind("\n", 0, c.start()) + 1 : c.start()]
                if re.fullmatch(r"(?:\w+ )+\**", before):
                    continue  # The definition or a declaration.
                args = arguments(text, c.end() - 1)
                body = body_before(text, c.start())
                if function == GUESS:
                    held = all(
                        a == "NULL" or (a.startswith("&") and is_local(body, a[1:]))
                        for a in args[1:]
                    )
                elif function == MAKE:
                    held = is_allocated(body, args[0])
                else:
                    held = args[3] in ('"MD5"', '"SHA256"')
                seen.append(name)
                ok &= held
                line = text.count("\n", 0, c.start()) + 1
                print(f"{function} in {name}: {'held' if held else 'OUTSIDE'} (line {line})")
        if seen != files:
            print(f"{function}: the callers are {seen}, not {files}")
            ok = False
    return ok


def main(argv):
    plant = None
    if len(argv) == 4 and argv[2] == "--plant":
        plant = PLANTS[argv[3]]
    elif len(argv) != 2:
        sys.exit(__doc__)
    tree = pathlib.Path(argv[1])
    sources = {
        str(p.relative_to(tree)): p.read_text(errors="replace")
        for p in tree.rglob("*.[chm]")
    }
    if plant:
        name, old, new = plant
        assert old in sources[name], old
        sources[name] = sources[name].replace(old, new, 1)
    ok = check(sources)
    if plant:
        print("the check caught the planted bug" if not ok else "the planted bug passed")
        return 1 if ok else 0
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
