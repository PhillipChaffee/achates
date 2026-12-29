#!/usr/bin/env python3
"""Check, on mpv's sources, that every caller of `mp_parse_escape` passes the
address of a local `struct bstr` as `code`, for the hypothesis the theorem
of `mp_parse_escape` takes of it.

The theorem assumes that `code` points to a local or an allocation, not to a
variable at file scope or a string literal (`h_code_heap : Equiv.NotStatic
Misc.Statics.init code`, `src/equiv/shape.rs`). The C side stores `*code`
before it appends: on the path of a UTF-16 surrogate pair it moves `*code`
past the first `\\uNNNN` and then calls `mp_append_utf8_bstr`, whose theorem
needs the static objects as the initialiser left them. A `code` that is
itself a static object would have been written by then.

This program finds each call of `mp_parse_escape` in the C files of the
tree and reads its third argument. A call passes when that argument is
`&NAME` and the function that makes the call declares `NAME` in its body as
a `bstr` or `struct bstr` without `static`. It fails unless every call
passes and the calls are exactly the one mpv has:
`mp_append_escaped_string_noalloc` in `common/common.c`, with its local `t`.

It does not check `dst`, the other pointer of the theorem
(`h_dst_heap`): that call passes its own parameter on, so what it points to
is decided by the callers of the callers.

Usage: code_local_check.py <mpv tree>
         prints each call and exits 0 when the calls are as above;
       code_local_check.py <mpv tree> --plant P
         checks a copy with a planted bug P (`static`: the caller's `t` is
         made `static`; `global`: a second caller passes the address of a
         variable at file scope) and exits 0 only if the check fails.
"""

import pathlib
import re
import shutil
import sys
import tempfile

CALL = re.compile(r"\bmp_parse_escape\s*\(")
DEF = re.compile(r"^[A-Za-z_][^;{}()=#]*?\b(\w+)\s*\(([^;{}]*)\)\s*\{", re.M)
EXPECTED = {("common/common.c", "mp_append_escaped_string_noalloc", "t")}


def closing(text, start, opened, closed):
    """The index of the `closed` that matches the `opened` before `start`."""
    depth, i = 1, start
    while i < len(text):
        c = text[i]
        if c in "\"'":
            i += 1
            while i < len(text) and text[i] != c:
                i += 2 if text[i] == "\\" else 1
        elif c == opened:
            depth += 1
        elif c == closed:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return len(text)


def arguments(text):
    """The arguments of a call, split at the commas outside brackets."""
    out, depth, last = [], 0, 0
    for i, c in enumerate(text):
        if c in "([":
            depth += 1
        elif c in ")]":
            depth -= 1
        elif c == "," and depth == 0:
            out.append(text[last:i].strip())
            last = i + 1
    out.append(text[last:].strip())
    return out


def calls(tree):
    """Each call of the function: its file, its caller, its third argument,
    and whether that is the address of a local `bstr` of the caller."""
    found = []
    for path in sorted(tree.rglob("*.c")):
        text = re.sub(r"/\*.*?\*/|//[^\n]*", "", path.read_text(errors="replace"), flags=re.S)
        for d in DEF.finditer(text):
            end = closing(text, d.end(), "{", "}")
            body = text[d.end():end]
            for c in CALL.finditer(body):
                stop = closing(body, c.end(), "(", ")")
                args = arguments(body[c.end():stop])
                code = args[2] if len(args) == 3 else "?"
                name = code[1:].strip() if code.startswith("&") else None
                local = name is not None and re.search(
                    r"(?<![\w.>])(static\s+)?(?:struct\s+)?bstr\s+%s\b" % re.escape(name),
                    body[:c.start()],
                )
                ok = bool(local) and local.group(1) is None
                found.append((str(path.relative_to(tree)), d.group(1), code, ok))
    return found


def check(tree):
    """Whether every call passes a local, and the calls are mpv's one."""
    found = calls(tree)
    for file, caller, code, ok in found:
        print(f"{file}: {caller}: code is {code}: {'a local' if ok else 'NOT a local'}")
    sites = {(f, c, a.lstrip("&").strip()) for f, c, a, _ in found}
    good = all(ok for *_, ok in found) and sites == EXPECTED
    print(f"{len(found)} calls, {sum(not ok for *_, ok in found)} not of a local, "
          f"{'as expected' if sites == EXPECTED else 'NOT the expected calls'}")
    return good


def plant(tree, kind, copy):
    """A copy of the two source directories with the bug `kind` planted."""
    for part in ("common", "misc"):
        shutil.copytree(tree / part, copy / part)
    path = copy / "common" / "common.c"
    text = path.read_text()
    if kind == "static":
        new = text.replace("    bstr t = *src;\n", "    static bstr t;\n    t = *src;\n", 1)
    elif kind == "global":
        new = text + (
            "\nstatic bstr planted_code;\n"
            "bool planted_caller(void *ctx, bstr *dst)\n{\n"
            "    return mp_parse_escape(ctx, dst, &planted_code);\n}\n"
        )
    else:
        sys.exit(f"unknown plant {kind}")
    if new == text:
        sys.exit("the plant did not apply")
    path.write_text(new)


def main():
    args = sys.argv[1:]
    if len(args) == 1:
        sys.exit(0 if check(pathlib.Path(args[0])) else 1)
    if len(args) == 3 and args[1] == "--plant":
        with tempfile.TemporaryDirectory() as tmp:
            copy = pathlib.Path(tmp)
            plant(pathlib.Path(args[0]), args[2], copy)
            caught = not check(copy)
        print("the planted bug is caught" if caught else "the planted bug is NOT caught")
        sys.exit(0 if caught else 1)
    sys.exit(__doc__)


if __name__ == "__main__":
    main()
