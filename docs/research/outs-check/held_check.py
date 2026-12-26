#!/usr/bin/env python3
"""Check, on mpv's sources, what the theorem of `mp_append_escaped_string`
assumes of the talloc buffer it appends to, at every caller mpv has.

The theorem has a hypothesis beside those on the sizes and the static
objects (`src/equiv/truthout.rs`), `h_dst_ctx`: the buffer is not the talloc
parent of the call itself. And it says what `dst` is after the call in two
cases:

* the buffer of `dst` held an allocation already, or the string has an
  escape (a backslash) before its closing quote: then it is an allocation
  that holds the port's bytes;
* neither: then the call returns true and `dst` is a view of the string's
  own bytes up to the quote (`Equiv.FirstView`), or where there are none,
  NULL with length 0.

This program finds the callers, and fails unless they are the two mpv has:
`read_str` of misc/json.c and `expand_escaped_string` of player/command.c.
It then compiles both as they are, with a check of each call around it
(held_check.c), and runs them on 200,000 random strings each.

`read_str` calls the function only for a string with an escape, and its
theorem rests on the first case: no call of its may leave a view.
`expand_escaped_string` starts with no buffer and takes any string, so its
first call is of the second case where the string has no escape before its
first quote or its end. The program prints how many such calls there were,
of each kind, and fails if one leaves something else, if a call of
`read_str` is of the second case, or if the buffer is the parent at either
caller.

Usage: held_check.py <mpv tree> <mpv build directory>
       held_check.py <mpv tree> <mpv build directory> --plant P
         checks with a planted bug P (`held`: `read_str` calls the
         function for every string; `copy`: the view is copied; `parent`:
         `expand_escaped_string` passes its buffer as the parent; `caller`:
         a third caller) and exits 0 only if the check fails.
       held_check.py <mpv tree> <mpv build directory> --view
         runs `expand_escaped_string` without the check on `a"b`, built
         with the address sanitizer: it appends to a view of its argument as
         if that were a talloc allocation, and this program exits 0 only if
         the run is stopped there.

With gcc 13.3 and glibc 2.39 on x86-64 it prints, for the two callers,
75,736 calls, all of the first case, and 193,177 calls of which 86,592 are of
the second: 68,227 leave a view and 18,365 no bytes. 0 differ. `--view` stops at an assertion of ta/ta.c: `h->canary ==
CANARY`, in the append of the quote.
"""

import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
CALL = re.compile(r"\bmp_append_escaped_string\s*\(")
DEF = re.compile(r"^[A-Za-z_][^;{}()=#]*?\b(\w+)\s*\(([^;{}]*)\)\s*\{", re.M)
EXPECTED = {("misc/json.c", "read_str"), ("player/command.c", "expand_escaped_string")}

PLANTS = {
    "held": ("json", "if (has_escapes) {", "if (true) {"),
    "parent": (
        "expand",
        "mp_append_escaped_string(tmp,",
        "mp_append_escaped_string(dst.start ? (void *)dst.start : tmp,",
    ),
    "copy": None,
    "caller": (
        "json",
        None,
        "\nbool planted(void *c, bstr *d, bstr *s)\n{\n"
        "    return mp_append_escaped_string(c, d, s);\n}\n",
    ),
}


def callers(sources):
    """The functions that call the function, each with its file."""
    found = set()
    for name, text in sources.items():
        text = re.sub(r"/\*.*?\*/|//[^\n]*", "", text, flags=re.S)
        defs = [(d.start(), d.group(1)) for d in DEF.finditer(text)]
        for c in CALL.finditer(text):
            inside = [n for at, n in defs if at < c.start()]
            if inside and inside[-1] != "mp_append_escaped_string":
                found.add((name, inside[-1]))
    return found


def function(text, name):
    """The definition of the function `name`, up to its closing brace."""
    m = re.search(r"^static [^\n;]*\b%s\(.*?^\}\n" % name, text, re.S | re.M)
    if not m:
        sys.exit(f"no definition of {name}")
    return m.group(0)


def build(tree, made, parts, work, flags, main):
    """`main` compiled with the callers' texts `parts`."""
    for name, text in parts.items():
        (work / f"{name}.inc").write_text(text)
    exe = work / "check"
    dirs = [work, made, tree, tree / "include", tree / "misc", made / "common"]
    subprocess.run(
        ["cc", "-std=c11", "-D_GNU_SOURCE", "-w", "-ffunction-sections", "-Wl,--gc-sections", *flags]
        + [f"-I{d}" for d in dirs]
        + ["-o", exe, main, tree / "ta/ta_talloc.c", tree / "ta/ta_utils.c", "-lavutil", "-lm"],
        check=True,
    )
    return exe


VIEW = """
int main(void)
{
    struct command_ctx cmd = {0};
    struct MPContext mpctx = {&cmd};
    char text[] = "a\\"b";
    expand_escaped_string(&mpctx, text, 0);
    return 0;
}
"""


def main():
    args = sys.argv[1:]
    plant = args[3] if len(args) == 4 and args[2] == "--plant" else None
    view = len(args) == 3 and args[2] == "--view"
    if not (len(args) == 2 or view or plant in PLANTS):
        sys.exit(__doc__)
    tree, made = (pathlib.Path(a).resolve() for a in args[:2])
    sources = {
        str(p.relative_to(tree)): p.read_text(errors="replace") for p in sorted(tree.rglob("*.c"))
    }
    files = {"json": "misc/json.c", "expand": "player/command.c"}
    if plant and PLANTS[plant]:
        part, old, new = PLANTS[plant]
        text = sources[files[part]]
        changed = text + new if old is None else text.replace(old, new, 1)
        if changed == text:
            sys.exit("the plant did not apply")
        sources[files[part]] = changed
    parts = {
        "json": sources["misc/json.c"],
        "expand": function(sources["player/command.c"], "expand_escaped_string"),
    }
    found = callers(sources)
    for file, name in sorted(found):
        print(f"caller: {name} in {file}")
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        source = HERE / "held_check.c"
        flags = ["-O2"] + (["-DPLANT_COPY"] if plant == "copy" else [])
        if view:
            text = source.read_text().replace("#define mp_append_escaped_string checked\n", "")
            source = work / "view.c"
            source.write_text(text[: text.index("int main(void)")] + VIEW)
            flags = ["-g", "-fsanitize=address"]
        exe = build(tree, made, parts, work, flags, source)
        run = subprocess.run([exe], capture_output=True, text=True)
    if view:
        first = next((x for x in run.stderr.splitlines() if x.strip("= ")), "")
        print(f"exit {run.returncode}: {first}")
        sys.exit(0 if run.returncode else 1)
    print(run.stdout, end="")
    good = run.returncode == 0 and found == EXPECTED
    if plant:
        print("the planted bug is caught" if not good else "the planted bug is NOT caught")
        sys.exit(1 if good else 0)
    print("the calls are as this program's text says" if good else "NOT as expected")
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
