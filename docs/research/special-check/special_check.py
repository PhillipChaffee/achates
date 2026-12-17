#!/usr/bin/env python3
"""Check, on mpv's sources, the hypothesis the stream theorems take of
`struct stream_open_args`'s `void *special_arg`: a backend's `open2` sees
either NULL there or a pointer to the record its own file reads it as, so
`stream_memory.c`'s `open2` never sees `stream_concat.c`'s list of streams,
and `stream_concat.c`'s never sees a `struct bstr`.

It checks that, in every C file of the tree:
  1. each initializer that sets `.special_arg` also sets `.sinfo` to a
     backend's `stream_info_<name>`, and no statement sets `special_arg` or
     `sinfo` alone;
  2. a copy of an args struct (`args2 = *args`) changes only its `url`;
  3. `stream_create_with_args` opens only the backend `sinfo` names when it
     is set, and `stream_create_instance` gives the args only to `open2`
     (an old-style `open` runs only where `special_arg` is NULL);
  4. the backend each initializer names reads `args->special_arg` as the
     type the initializer points it to.

Usage: special_check.py <mpv tree>            prints each pairing, exits 0
       special_check.py <mpv tree> --plant P  checks a copy with a planted
         bug P (`swap`: stream_memory_open names stream_info_concat;
         `drop`: it names no backend) and exits 0 only if the check fails.
"""

import pathlib
import re
import shutil
import sys
import tempfile

INIT = re.compile(r"struct stream_open_args\s+(\w+)\s*=\s*\{(.*?)\};", re.S)
SINFO = re.compile(r"\.sinfo\s*=\s*&stream_info_(\w+)")
SPECIAL = re.compile(r"\.special_arg\s*=\s*([^,\n]+)")
LONE = re.compile(r"(?:->|\b\w+\.)(special_arg|sinfo)\s*=[^=]")
COPY = re.compile(r"struct stream_open_args\s+(\w+)\s*=\s*\*\s*\w+\s*;")
INFO = re.compile(r"stream_info_t\s+stream_info_(\w+)\s*=")
READS = [
    (re.compile(r"\*\s*\(\s*(\w+)\s*\*\s*\)\s*args->special_arg"), "{0}"),
    (re.compile(r"(?:const\s+)?struct\s+(\w+)\s*\*\s*\w+\s*=\s*args->special_arg"), "struct {0}"),
]
DISPATCH = re.compile(
    r"if\s*\(args->sinfo\)\s*\{\s*r\s*=\s*stream_create_instance\(args->sinfo,\s*args,\s*ret\);"
)
INSTANCE = re.compile(
    r"if\s*\(sinfo->open2\)\s*\{\s*r\s*=\s*sinfo->open2\(s,\s*args\);\s*\}\s*"
    r"else\s+if\s*\(!args->special_arg\)\s*\{\s*r\s*=\s*\(sinfo->open\)\(s\);"
)


def value_type(value, text, at):
    """The type a `special_arg` initializer's value points to."""
    m = re.match(r"&\s*\(\s*(\w+)\s*\)\s*\{", value)
    if m:
        return m.group(1)
    m = re.match(r"&\s*(\w+)$", value.strip())
    if m:
        decl = re.findall(r"(struct\s+\w+|\w+)\s+" + m.group(1) + r"\s*=", text[:at])
        if decl:
            return decl[-1]
    return None


def check(tree):
    """The failures of the four checks on `tree`, and the pairings found."""
    files = {p: p.read_text(errors="replace") for p in tree.rglob("*.c")}
    errors, pairs = [], []
    infos = {n: p for p, t in files.items() for n in INFO.findall(t)}
    for path, text in files.items():
        name = path.relative_to(tree)
        inits = [(m, m.group(2)) for m in INIT.finditer(text)]
        spans = [m.span() for m, _ in inits]
        for m in LONE.finditer(text):
            if not any(a <= m.start() < b for a, b in spans):
                errors.append(f"{name}: `{m.group(0).strip()}` sets `{m.group(1)}` alone")
        for c in COPY.finditer(text):
            body = text[c.end():text.find("\n}", c.end())]
            for f in re.findall(c.group(1) + r"\.(\w+)\s*=[^=]", body):
                if f != "url":
                    errors.append(f"{name}: the copy `{c.group(1)}` changes `{f}`")
        for m, body in inits:
            special = SPECIAL.search(body)
            if not special:
                continue
            sinfo = SINFO.search(body)
            if not sinfo:
                errors.append(f"{name}: `{m.group(1)}` sets `special_arg` and no backend")
                continue
            ty = value_type(special.group(1), text, m.start())
            backend = sinfo.group(1)
            src = infos.get(backend)
            if src is None:
                errors.append(f"{name}: no `stream_info_{backend}` in the tree")
                continue
            read = [fmt.format(r.group(1)) for rx, fmt in READS for r in rx.finditer(files[src])]
            if not read or any(r != ty for r in read):
                errors.append(
                    f"{name}: `{m.group(1)}` points `special_arg` to `{ty}`, and "
                    f"`stream_info_{backend}` ({src.relative_to(tree)}) reads it as {read}"
                )
            pairs.append(f"{name}: `{m.group(1)}` -> stream_info_{backend}: {ty}")
    stream_c = files.get(tree / "stream" / "stream.c", "")
    if not DISPATCH.search(stream_c):
        errors.append("stream/stream.c: `stream_create_with_args` may open another backend")
    if not INSTANCE.search(stream_c):
        errors.append("stream/stream.c: `stream_create_instance` may give the args to `open`")
    return errors, pairs


PLANTS = {
    "swap": (".sinfo = &stream_info_memory,", ".sinfo = &stream_info_concat,"),
    "drop": (".sinfo = &stream_info_memory,", ""),
}


def main(argv):
    tree = pathlib.Path(argv[1])
    plant = argv[3] if len(argv) > 3 and argv[2] == "--plant" else None
    if plant:
        with tempfile.TemporaryDirectory() as tmp:
            copy = pathlib.Path(tmp) / "mpv"
            shutil.copytree(tree / "stream", copy / "stream")
            f = copy / "stream" / "stream_memory.c"
            old, new = PLANTS[plant]
            f.write_text(f.read_text().replace(old, new))
            errors, _ = check(copy)
        for e in errors:
            print("caught:", e)
        return 0 if errors else 1
    errors, pairs = check(tree)
    for p in pairs:
        print(p)
    for e in errors:
        print("FAIL:", e)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
