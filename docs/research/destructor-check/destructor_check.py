#!/usr/bin/env python3
"""Check, on mpv's sources, which talloc blocks under a stream can have a
destructor, for the hypothesis a theorem that frees a stream takes.

The model's `ta_free` fails as unsupported on a block that has a destructor
(`lean/Achates/Talloc.lean`), so a theorem about freeing a stream can hold
only for a stream whose blocks in the model's memory have none. In mpv a
stream's talloc tree can hold blocks with destructors. This program finds
each one:
  1. each `talloc_set_destructor` or `ta_set_destructor` call in the C files
     the build compiles under `stream/` (the stream selection), with the
     talloc parent of the block it is set on;
  2. each function those files call that another file of the build defines
     and that sets a destructor, itself or through the functions it calls
     (to a depth of 4), with each call site's first argument (the talloc
     parent it is given).
It fails unless the first is exactly `stream_aes_ctr.c`'s, on the `priv`
that `open2` allocates under the stream, and the second exactly
`mp_log_new`, `mp_get_config_group` and `mp_cancel_new`. The contracts of
the first two keep the blocks with destructors out of the model's memory
(`logNew`: "the log it makes is the world's"; `NewCopy`: "what talloc frees
with it is the world's"); `mp_cancel_new` has no contract yet.

Usage: destructor_check.py <mpv tree> <compile_commands.json>
         prints each site and exits 0 when the sets are as above;
       destructor_check.py <mpv tree> <compile_commands.json> --plant P
         checks a copy with a planted bug P (`direct`: stream_memory.c sets
         a destructor on its stream; `callee`: stream_memory.c calls
         `mp_dispatch_create`, which sets one) and exits 0 only if the check
         fails.
"""

import json
import pathlib
import re
import shutil
import sys
import tempfile

SET = re.compile(r"\b(?:talloc|ta)_set_destructor\s*\(\s*([^,]+?)\s*,\s*(\w+)\s*\)")
DEF = re.compile(r"^[A-Za-z_][^;{}()=#]*?\b(\w+)\s*\(([^;{}]*)\)\s*\{", re.M)
CALL = re.compile(r"(?<!->)(?<!\.)\b([A-Za-z_]\w*)\s*\(")
KEYWORDS = {"if", "for", "while", "switch", "return", "sizeof", "defined"}
DIRECT = {("stream/stream_aes_ctr.c", "priv_destructor", "stream")}
CALLEES = {"mp_log_new", "mp_get_config_group", "mp_cancel_new"}
DEPTH = 4


def body_end(text, start):
    """The index just past the brace that closes the one at `start - 1`."""
    depth, i = 1, start
    while depth and i < len(text):
        c = text[i]
        if c in "\"'":
            j = i + 1
            while j < len(text) and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            i = j
        elif text.startswith("/*", i):
            i = text.find("*/", i) + 1 or len(text)
        elif text.startswith("//", i):
            i = text.find("\n", i)
            i = len(text) if i < 0 else i
        elif c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        i += 1
    return i


def functions(text):
    """Each function defined in `text`: its name and body."""
    out = {}
    for m in DEF.finditer(text):
        name = m.group(1)
        if name in KEYWORDS:
            continue
        out[name] = text[m.end():body_end(text, m.end())]
    return out


def build(tree, commands):
    """The C files the build compiles, relative to `tree`."""
    out = set()
    for e in json.loads(commands.read_text()):
        path = (pathlib.Path(e["directory"]) / e["file"]).resolve()
        try:
            out.add(path.relative_to(tree.resolve()))
        except ValueError:
            continue
    return out


def parent_of(body, var):
    """The talloc parent of the allocation `var` holds, if `body` makes it."""
    m = re.search(re.escape(var) + r"\s*=\s*talloc\w*\s*\(\s*([^,)]+)", body)
    return m.group(1).strip() if m else "?"


def check(tree, built):
    """The failures of the check on `tree`, and the sites found. `built`
    is the files the build compiles; the selection is those under
    `stream/`. A call resolves to a function of the caller's own file
    first, else to a function another built file exports."""
    selected = {p for p in built if p.parts[0] == "stream"}
    texts = {p: (tree / p).read_text(errors="replace") for p in built}
    local = {p: functions(t) for p, t in texts.items()}
    exported = {}
    for path, fns in local.items():
        for name, body in fns.items():
            if not re.search(r"\bstatic\b[^;{}]*\b" + name + r"\s*\(", texts[path]):
                exported.setdefault(name, (path, body))
    def resolve(path, name):
        if name in local.get(path, {}):
            return path, local[path][name]
        return exported.get(name)
    setters = {}
    for path, fns in local.items():
        if path in selected:
            continue
        for name, body in fns.items():
            for s in SET.finditer(body):
                setters.setdefault((path, name), f"{s.group(2)} ({path})")
    for _ in range(DEPTH):
        for path, fns in local.items():
            if path in selected:
                continue
            for name, body in fns.items():
                if (path, name) in setters:
                    continue
                for c in CALL.findall(body):
                    hit = resolve(path, c)
                    if hit and (hit[0], c) in setters and c != name:
                        setters[(path, name)] = f"through {c} ({path})"
                        break
    errors, sites, direct, callees = [], [], set(), set()
    for path in sorted(selected):
        for fname, body in local[path].items():
            for s in SET.finditer(body):
                var, dtor, parent = s.group(1), s.group(2), parent_of(body, s.group(1))
                direct.add((str(path), dtor, parent))
                sites.append(f"{path}: {fname} sets {dtor} on `{var}`, allocated under `{parent}`")
            for c in CALL.finditer(body):
                name = c.group(1)
                hit = resolve(path, name)
                if not hit or hit[0] in selected or (hit[0], name) not in setters:
                    continue
                callees.add(name)
                arg = re.match(r"\s*([^,)]*)", body[c.end():]).group(1).strip()
                sites.append(f"{path}: {fname} calls {name} "
                             f"(sets {setters[(hit[0], name)]}) under `{arg}`")
    for d in sorted(direct - DIRECT):
        errors.append(f"{d[0]} sets the destructor {d[1]} on a block under `{d[2]}`")
    for d in sorted(DIRECT - direct):
        errors.append(f"{d[0]} no longer sets {d[1]} under `{d[2]}`: look at the hypothesis again")
    for c in sorted(callees - CALLEES):
        errors.append(f"the selection calls {c}, which sets a destructor")
    for c in sorted(CALLEES - callees):
        errors.append(f"the selection no longer calls {c}: look at the hypothesis again")
    return errors, sites


PLANTS = {
    "direct": ("    return stream_bstr_open2(",
               "    talloc_set_destructor(stream, NULL);\n    return stream_bstr_open2("),
    "callee": ("    return stream_bstr_open2(",
               "    mp_dispatch_create(stream);\n    return stream_bstr_open2("),
}


def main(argv):
    tree = pathlib.Path(argv[1])
    built = build(tree, pathlib.Path(argv[2]))
    plant = argv[4] if len(argv) > 4 and argv[3] == "--plant" else None
    if plant:
        with tempfile.TemporaryDirectory() as tmp:
            copy = pathlib.Path(tmp) / "mpv"
            for p in built:
                (copy / p).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(tree / p, copy / p)
            f = copy / "stream" / "stream_memory.c"
            old, new = PLANTS[plant]
            text = f.read_text()
            if old not in text:
                print(f"the plant {plant} finds no place in stream_memory.c")
                return 2
            f.write_text(text.replace(old, new, 1))
            errors, _ = check(copy, built)
        for e in errors:
            print("caught:", e)
        return 0 if errors else 1
    errors, sites = check(tree, built)
    for s in sites:
        print(s)
    for e in errors:
        print("FAIL:", e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
