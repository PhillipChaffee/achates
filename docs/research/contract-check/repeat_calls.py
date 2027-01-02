#!/usr/bin/env python3
"""Which proved functions of stream/ may ask the outside world the same thing more than once in a run.

A contract of `Equiv/Host.lean` holds for every state of the world, so in the theorems a call with the same arguments is
answered in the same way however often it is made. A function that makes one such call loses nothing. This lists the theorems
whose C function can call one function of the outside world more than once in a run: in a loop, at several places on one path, or
through the functions it calls. It reads the emitted C (`pilot/stream`) and `equiv/stream/results.json`.

A function with a proved theorem for a world that goes on between calls (`seen` in the results, `Equiv/HostSeen.lean`) is counted
apart: that theorem says what it does where the same call is answered in another way. So is a closed theorem that has such a
theorem beside it.

An upper bound: it takes the larger side of an `if`, and does not see that a branch returns early or that two calls have different
arguments. A pointer to a backend's function is every backend's function that fits.

    repeat_calls.py [repository]
"""
import json
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".")

# What answers from the state of the world. Not here: what answers from its arguments alone (strings, dictionaries, options'
# text).
WORLD = {
    "read", "write", "lseek", "fstat", "fstatfs", "fcntl", "poll", "open", "getenv", "__errno_location",
    "mp_cancel_test", "mp_cancel_wait", "mp_cancel_get_fd", "mp_cancel_new", "mp_log_new", "mp_streamcb_lookup",
    "mp_get_config_group", "mp_get_user_path", "mp_get_lavf_protocols", "mp_get_lavf_demuxers",
    "avio_open2", "avio_read_partial", "avio_write", "avio_seek", "avio_seek_time", "avio_size", "av_opt_get", "av_opt_set",
    "int(*)(void*,char*,struct_mpv_stream_cb_info*)", "long(*)(void*,char*,unsigned_long)", "long(*)(void*,long)", "long(*)(void*)",
}
# What answers nothing that the C side reads. Some have a body in misc/, but their contract speaks of the call.
SILENT = {
    "mp_msg", "mp_msg_set_max_level", "mp_cancel_set_parent", "mp_cancel_set_cb", "close", "avio_close", "avio_flush", "av_free",
}
# A pointer to a backend's function, by its type, and the names it may lead to.
POINTERS = {
    "int(*)(struct_stream*,void*,int)": ("fill_buffer", "bs_fill_buffer", "write_buffer"),
    "int(*)(struct_stream*,long)": ("seek", "bs_seek"),
    "long(*)(struct_stream*)": ("get_size", "bs_get_size"),
    "int(*)(struct_stream*)": ("open_s", "open_cb", "open_mpv", "open_f", "mf_stream_open", "s_open"),
    "int(*)(struct_stream*,const_struct_stream_open_args*)": ("open2", "open_f"),
    "void(*)(struct_stream*)": ("s_close", "close_f"),
}
MANY = 2

bodies, short = {}, {}
for lib in ("stream", "misc"):
    for p in sorted((root / "pilot" / lib).rglob("*_[ch].lean")):
        if ".lake" in p.parts:
            continue
        text = p.read_text()
        for m in re.finditer(r"^def (\S+)(.*?)(?=^(?:/--|def |end |mutual)|\Z)", text, re.S | re.M):
            key = f"{p.stem}.{m[1].strip('«»')}"
            bodies.setdefault(key, m[2].split(":= do\n", 1)[-1].splitlines())
            short.setdefault(m[1].strip("«»"), []).append(key)

CALL = re.compile(r"Ext\.(?:«([^»]*)»|(\w+))\.call")
OWN = re.compile(r"\b((?:\w+_[ch])\.(?:«[^»]+»|\w+)) fuel\b")
done = {}


def add(a, b):
    return {k: min(MANY, a.get(k, 0) + b.get(k, 0)) for k in {*a, *b}}


def larger(a, b):
    return {k: max(a.get(k, 0), b.get(k, 0)) for k in {*a, *b}}


def target(ext):
    """The emitted functions that the call `ext` leads to."""
    if ext in POINTERS:
        return [k for n in POINTERS[ext] for k in short.get(n, []) if k.startswith("Stream_")]
    m = re.fullmatch(r"Stream_(Stream_\w+?_c)_(\w+)", ext)
    if m:
        return [f"{m[1]}.{m[2]}"]
    return short.get(ext, [])


def line_count(own, line):
    out = {}
    for m in CALL.finditer(line):
        ext = m[1] or m[2]
        if ext in WORLD:
            out = add(out, {ext: 1})
        elif ext not in SILENT:
            each = {}
            for t in target(ext):
                each = larger(each, count(t))
            out = add(out, each)
    for m in OWN.finditer(CALL.sub("", line)):
        key = m[1].replace("«", "").replace("»", "")
        if key in bodies:
            out = add(out, count(key))
    file = own.split(".")[0]
    for m in re.finditer(r"(?<![\w.])(\w+) fuel\b", line):
        if f"{file}.{m[1]}" in bodies:
            out = add(out, count(f"{file}.{m[1]}"))
    return out


def block(own, lines):
    """The calls of a list of lines, by their indentation."""
    out, i = {}, 0
    while i < len(lines):
        line = lines[i]
        depth = len(line) - len(line.lstrip())
        j = i + 1
        while j < len(lines) and (not lines[j].strip() or len(lines[j]) - len(lines[j].lstrip()) > depth):
            j += 1
        here = add(line_count(own, line), block(own, lines[i + 1 : j]))
        if re.match(r"\s*for _ in", line):
            here = {k: MANY for k, v in here.items() if v}
        if re.match(r"\s*if .* then\s*$", line) and j < len(lines) and re.match(r"\s*else", lines[j]):
            k = j + 1
            while k < len(lines) and len(lines[k]) - len(lines[k].lstrip()) > depth:
                k += 1
            here = larger(here, block(own, lines[j + 1 : k]))
            j = k
        out = add(out, here)
        i = j
    return out


def count(key):
    return done.get(key, {})


# Functions reach themselves through the backends' pointers (a stream that wraps another), so the counts grow until none changes.
changed = True
while changed:
    changed = False
    for k, lines in bodies.items():
        new = block(k, lines)
        if new != done.get(k, {}):
            done[k], changed = new, True

rows = json.loads((root / "equiv/stream/results.json").read_text())
rows = rows["functions"] if isinstance(rows, dict) else rows
proved = [r for r in rows if (r.get("proved") or (r.get("found") or {}).get("proved"))]
asks, on, closed, both, lifted = [], [], 0, 0, 0
for r in proved:
    name, file = r["c"], r["file"] if "file" in r else ""
    stem = re.sub(r"\W", "_", pathlib.Path(file).name).capitalize()
    key = next((k for k in short.get(name, []) if k.startswith(stem)), None)
    if key is None:
        print(f"not found: {name} {file}", file=sys.stderr)
        continue
    many = sorted(k for k, v in count(key).items() if v >= MANY)
    if r.get("closed"):
        closed += 1
        goes_on = (r.get("seen") or {}).get("closed") or {}
        lifted += bool(many and goes_on.get("proved"))
        both += bool(many and not goes_on.get("proved"))
    if many:
        goes_on = r.get("seen") and r["seen"]["proved"]
        (on if goes_on else asks).append(f"{r.get('theorem', name)}: {', '.join(many)}")
print("\n".join(asks))
print(f"{len(asks)} of {len(proved)} theorems; {both} of the {closed} closed ones")
print(f"{len(on)} more have a theorem for a world that goes on between calls, and {lifted} closed ones:")
print("\n".join(on))
