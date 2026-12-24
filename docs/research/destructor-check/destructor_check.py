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

With `--model`, it checks the emitted C of `pilot/stream` against what
`equiv/Equiv/Dtor.lean` and `equiv/Equiv/Closing.lean` claim of it:
  3. the emitted C sets one destructor, `aesPrivDtor`'s, on a block the same
     function has just made with `talloc_zero`, large enough that its byte 8
     holds a whole pointer (`NewDtor`);
  4. byte 8 of that record is written only with what `av_aes_alloc`
     returned, so that it holds NULL or FFmpeg's pointer whenever the
     destructor runs (`AesHeld`: no pointer into the model's memory);
  5. the destructor reads that pointer, hands it to `av_free` and does
     nothing else; no other function of its file calls `av_free`, and the
     calls elsewhere are on what FFmpeg returned (`Host.avFree`).

Usage: destructor_check.py <mpv tree> <compile_commands.json>
         prints each site and exits 0 when the sets are as above;
       destructor_check.py <mpv tree> <compile_commands.json> --plant P
         checks a copy with a planted bug P (`direct`: stream_memory.c sets
         a destructor on its stream; `callee`: stream_memory.c calls
         `mp_dispatch_create`, which sets one) and exits 0 only if the check
         fails;
       destructor_check.py --model <achates tree> [--plant P]
         the same of the emitted C, with P one of `second`, `name`, `small`,
         `store`, `body` and `free`.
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


# The emitted C of the stream selection, and the files that state the claims.
EMITTED = pathlib.Path("pilot/stream/Stream")
FRAMES = pathlib.Path("equiv/Equiv/Dtor.lean")
AES = pathlib.Path("Stream/Stream_aes_ctr_c.lean")
LAVF = pathlib.Path("Stream/Stream_lavf_c.lean")
# What each call of `av_free` past the destructor frees: FFmpeg's strings.
FFMPEG_STRINGS = 4


def lean_functions(text):
    """Each `def` of the emitted module `text`: its name and its text."""
    parts = re.split(r"^def ", text, flags=re.M)[1:]
    return {re.match(r"[^\s\[(:]+", p).group(0): p.split("\n\n", 1)[0] for p in parts}


def bound(body, var):
    """What `body` binds the local `var` to first."""
    m = re.search(r"let (?:mut )?" + re.escape(var) + r" : \w+ (?:←|:=) (.*)", body)
    return m.group(1).strip() if m else ""


def allocation(body, var):
    """The call that made the block `var` holds, through the calls that give
    their argument back."""
    for _ in range(8):
        made = bound(body, var)
        through = re.match(r"(?:Ta\.Ta_h\.ta_oom_p fuel |Talloc\.ta_dbg_set_loc )?(\w+)", made)
        if made.startswith("Talloc.ta_zalloc_size") or not through:
            return made
        var = through.group(1)
    return ""


def check_model(tree):
    """The failures of the check of the emitted C under `tree`."""
    frames = (tree / FRAMES).read_text()
    name = re.search(r'def aesPrivDtor : Ptr := \.fn "([^"]+)"', frames).group(1)
    byte = re.search(r"FieldIs m \(\.obj i 0\) (\d+) Ptr x", frames).group(1)
    modules = {p.relative_to(tree / EMITTED): lean_functions(p.read_text())
               for p in sorted((tree / EMITTED).rglob("*.lean"))}
    errors, setters = [], []
    for path, fns in modules.items():
        for fname, body in fns.items():
            for m in re.finditer(r'Talloc\.ta_set_destructor (\S+) (.*)', body):
                setters.append((path, fname, body, m.group(1), m.group(2)))
    if len(setters) != 1:
        errors.append(f"{len(setters)} calls set a destructor, not one")
    for path, fname, body, var, dtor in setters:
        if dtor != f'(Ptr.fn "{name}")':
            errors.append(f"{path}: {fname} sets {dtor}, not {name}")
        made = re.match(r"Talloc\.ta_zalloc_size (\w+)_v \((\d+) : U64\)", allocation(body, var))
        if not made or int(made.group(2)) < int(byte) + 8:
            errors.append(f"{path}: {fname} sets it on a block with no pointer at byte {byte}")
    aes = modules.get(AES, {})
    for fname, body in aes.items():
        for at in re.findall(r"let (\w+) : Ptr ← Ptr\.add p_1 1 " + byte + r"\n", body):
            for value in re.findall(r"Mem\.store " + at + r" (\w+)", body):
                if bound(body, value) != "Ext.av_aes_alloc.call":
                    errors.append(f"{AES}: {fname} writes {bound(body, value)} at byte {byte}")
    steps = [l.strip() for l in aes.get(name.rsplit(".", 1)[1], "").splitlines()[1:]]
    if steps != ["let mut ptr_v : Ptr := ptr", "let mut p_1 : Ptr := ptr_v",
                 f"let t1 : Ptr ← Ptr.add p_1 1 {byte}", "let t2 : Ptr ← Mem.load Ptr t1",
                 "Ext.av_free.call t2", "pure ()"]:
        errors.append(f"{AES}: {name} does more than free the pointer at byte {byte}")
    frees = {}
    for path, fns in modules.items():
        for fname, body in fns.items():
            calls = len(re.findall(r"^\s*Ext\.av_free\.call ", body, flags=re.M))
            if calls:
                frees[(path, fname)] = calls
    frees.pop((AES, name.rsplit(".", 1)[1]), None)
    if any(path != LAVF for path, _ in frees) or sum(frees.values()) != FFMPEG_STRINGS:
        errors.append(f"other calls of av_free than stream_lavf.c's {FFMPEG_STRINGS}: {frees}")
    return errors


MODEL_PLANTS = {
    "second": (pathlib.Path("Stream/Stream_memory_c.lean"), "  let mut stream_v : Ptr := stream\n",
               '  let mut stream_v : Ptr := stream\n  Talloc.ta_set_destructor stream_v '
               '(Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor")\n'),
    "name": (AES, 'ta_set_destructor p_1 (Ptr.fn "Stream.Stream_aes_ctr_c.priv_destructor")',
             'ta_set_destructor p_1 (Ptr.fn "Stream.Stream_aes_ctr_c.s_close")'),
    "small": (AES, "Talloc.ta_zalloc_size stream_v (32 : U64)",
              "Talloc.ta_zalloc_size stream_v (8 : U64)"),
    "store": (AES, "Ext.av_aes_alloc.call\n", "Ptr.add p_1 1 16\n"),
    "body": (AES, "  Ext.av_free.call t2\n", "  Ext.av_free.call t2\n  Mem.store t1 Ptr.null\n"),
    "free": (AES, "  let mut p_1 : Ptr := t2\n", "  let mut p_1 : Ptr := t2\n  Ext.av_free.call p_1\n"),
}


def model(tree, plant):
    """`--model`: the check of the emitted C, or of a copy with a bug."""
    if not plant:
        errors = check_model(tree)
        for e in errors:
            print("FAIL:", e)
        return 1 if errors else 0
    with tempfile.TemporaryDirectory() as tmp:
        copy = pathlib.Path(tmp)
        shutil.copytree(tree / EMITTED, copy / EMITTED, ignore=shutil.ignore_patterns(".lake"))
        (copy / FRAMES).parent.mkdir(parents=True)
        shutil.copy(tree / FRAMES, copy / FRAMES)
        file, old, new = MODEL_PLANTS[plant]
        text = (copy / EMITTED / file).read_text()
        if old not in text:
            print(f"the plant {plant} finds no place in {file}")
            return 2
        (copy / EMITTED / file).write_text(text.replace(old, new, 1))
        errors = check_model(copy)
    for e in errors:
        print("caught:", e)
    return 0 if errors else 1


def main(argv):
    if argv[1] == "--model":
        return model(pathlib.Path(argv[2]), argv[4] if argv[3:4] == ["--plant"] else None)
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
