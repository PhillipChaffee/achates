#!/usr/bin/env python3
"""Writes the tables of docs/equiv-common.md from the generator's output.

For each function of mpv's common/ that has no proof yet, the program lists
what its theorem lacks:

* the contracts: the C functions its emitted side takes as `[Ext.x]` for
  which `src/equiv/` has no contract and `pilot/misc` no definition;
* the relations: the Rust types its port takes or returns for which the
  generator has no relation to the C side's argument.

Both are read from committed files: `equiv/common/results.json`,
`pilot/common`, `pilot/misc`, and the Aeneas output and the C prototypes in
`src/equiv/testdata`. Both are what the signatures show. A proof can meet
more than that.

Usage: common_plan.py <root of this repository>           check the tables
       common_plan.py <root of this repository> --write   write them
"""

import collections
import json
import pathlib
import re
import sys

BEGIN = "<!-- written by docs/research/common-plan/common_plan.py -->"
END = "<!-- end of what common_plan.py wrote -->"

# What a theorem needs, each with the C callees (a pattern on the whole name)
# and the Rust types (a pattern) that show the need.
NEEDS = [
    ("logger", "`mp_msg` as the port's `Host` method", r"mp_msg", r""),
    ("locks", "a lock that hands over its state", r"pthread_mutex.*", r""),
    (
        "threads",
        "threads and condition variables",
        r"pthread_(cond|create|join|self|setname).*",
        r"",
    ),
    (
        "terminal",
        "the terminal and `FILE *`",
        r"terminal_.*|f(printf|flush|write|close)|vfprintf|isatty|mp_fopen",
        r"msg\.MpFile\b",
    ),
    (
        "clock",
        "the clocks",
        r"mp_time_(sec|ns)|clock_gettime|pthread_getcpuclockid",
        r"",
    ),
    (
        "log state",
        "the state of `msg.c` (`mp_log`, its root, its buffers) against `MpLogFields`, `MpLogRoot`, `MpLogBuffer`",
        r"",
        r"msg\.(MpLog(Fields|Root|Owner|Buffer\w*)|control\.EarlyBuffer|MsgOpts|WakeupCb)\b",
    ),
    (
        "playlist numbers",
        "numbers for playlists and their entries (`Playlists`)",
        r"",
        r"playlist\.(Playlists|PlaylistPtr|EntryPtr)\b",
    ),
    (
        "stats numbers",
        "numbers for the entries of `stats.c` (`StatsBase`)",
        r"",
        r"stats\.Stat(sBase|sCtxPtr|Entry|EntryPtr)\b",
    ),
    (
        "encoder structs",
        "the structs of `encode_lavc.c` and its encoder",
        r"",
        r"encode_lavc\.",
    ),
    (
        "recorder struct",
        "`struct mp_recorder` and its sinks",
        r"",
        r"recorder\.MpRecorder\b",
    ),
    (
        "demuxer structs",
        "the demuxer's structs (codec parameters, packets, streams)",
        r"demux_.*|mp_chmap_to_av_layout",
        r"demux\.",
    ),
    (
        "global",
        "`struct mpv_global` and its options",
        r"",
        r"global\.MpvGlobal\b",
    ),
    (
        "FFmpeg objects",
        "FFmpeg's objects as numbers (`ffmpeg.*`)",
        r"",
        r"ffmpeg\.",
    ),
    (
        "AVDictionary",
        "`AVDictionary **` against `AvDictionary` outside a struct",
        r"",
        r"avutil\.AvDictionary\b",
    ),
    (
        "AVRational",
        "`AVRational *`, NULL or not, against `Option AvRational`",
        r"",
        r"Option avutil\.AvRational\b",
    ),
    (
        "FFmpeg codecs",
        "contracts of FFmpeg's codec calls",
        r"avcodec_.*|av_codec_.*|av_get_profile_name|av_guess_codec|av_cpu_count",
        r"",
    ),
    (
        "FFmpeg files",
        "contracts of FFmpeg's muxer calls",
        r"avformat_.*|avio_.*|av_(write_trailer|interleaved_write_frame|guess_format|demuxer_iterate|muxer_iterate|strdup|mallocz)",
        r"",
    ),
    (
        "FFmpeg packets",
        "contracts of FFmpeg's packet calls",
        r"av_packet_.*",
        r"",
    ),
    (
        "FFmpeg log and options",
        "contracts of FFmpeg's log, option and version calls",
        r"av_(log_set_callback|default_item_name|opt_next|strerror|version_info)|avfilter_version|avutil_version|sw\w+_version",
        r"",
    ),
    (
        "doubles",
        "a C `double` against the port's 64 bits, with `fabs`, `lrint`, `llrint`, `av_d2q`, `av_reduce`",
        r"fabs|l?lrint|av_d2q|av_reduce",
        r"",
    ),
    (
        "calls by pointer",
        "what talloc's destructors and the callbacks do, called through a pointer",
        r"Common_.*|.*\(\*\).*",
        r"",
    ),
    (
        "C library",
        "contracts of more of the C library (`abs`, `strnlen`, `strncpy`, `qsort`, `exit`)",
        r"abs|strnlen|strncpy|qsort|exit",
        r"",
    ),
    (
        "mpv outside",
        "contracts of mpv's functions outside `common/`",
        r"stream_.*|open_output_stream|free_stream|format_file_size|mp_file_url_to_filename|Options_.*|ta_talloc_strdup_append",
        r"",
    ),
    (
        "string shapes",
        "text that may be a view of its source (`BstrDst`), and a C buffer with the formatter's result",
        r"",
        r"common\.BstrDst\b|core\.result\.Result \w+ rmpv_misc\.cprintf",
    ),
]

# What the signatures do not show, by the reason the generator gives.
REASONS = [
    ("a setter of a map's new element", "tags from AVDictionary"),
    ("parameter lists differ: C has 3, Rust has 2", "filtered list"),
    ("a talloc buffer and another output", "log state"),
    ("through its outside world, which the Rust side does not take", "world of msg.c"),
    ("parameter lists differ: C has 1, Rust has 2", "locks"),
    ("`unsigned long:u64` ↔ `Std.Usize`", "size result"),
    ("↔ `Std.U64`: no fields", "demuxer structs"),
]
MORE = {
    "tags from AVDictionary": "a map filled from an `AVDictionary` in a loop",
    "filtered list": "a template for `mp_tags_filtered`: a stack buffer written by `snprintf`, a new map, a list of patterns",
    "world of msg.c": "`MsgHost`, the world `msg.c` takes, read as `Host` is",
    "size result": "a C `size_t` result against `usize`, for a walk back over a string",
    "proof only": "nothing in the statement: a proof",
}


def defs(root):
    """The `[Ext.x]` binders of every emitted definition under `root`, by the
    C file's module and the function."""
    out = {}
    for path in sorted(root.rglob("*.lean")):
        unit = next((p for p in path.with_suffix("").parts if p.endswith(("_c", "_h"))), "")
        pattern = r"^\s*(?:partial |private )?def (\S+)((?: \[[^\]]+\])*)"
        for m in re.finditer(pattern, path.read_text(), re.M):
            name = m.group(1).split(".")[-1].strip("«»")
            callees = [c.strip("«»") for c in re.findall(r"\[Ext\.([^\]]+)\]", m.group(2))]
            out.setdefault((unit, name), callees)
    return out


def signatures(text):
    """The parameters and the result of every definition of the port."""
    pattern = r"^def (\S+)(.*?)(?=:=|\n  do\b|\ndef )"
    return {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(pattern, text, re.M | re.S)}


def with_contract(src):
    """The C functions a contract of the generator is about."""
    files = [p for p in src.rglob("*.rs") if not p.stem.endswith("tests")]
    return {c for p in files for c in re.findall(r'\bc: "(\w+)"', p.read_text())}


def needs(row, callees, signature, double):
    """What the theorem of `row` lacks, as names of `NEEDS` and `MORE`."""
    if state(row) == "open":
        return ["proof only"]
    found = []
    for name, _, calls, types in NEEDS:
        if (calls and any(re.fullmatch(calls, c) for c in callees)) or (types and re.search(types, signature)):
            found.append(name)
    if double and "doubles" not in found:
        found.append("doubles")
    for text, name in REASONS:
        if text in row["status"] and name not in found and not (name == "locks" and "playlist" in signature):
            found.append(name)
    return found or sys.exit(f"nothing names what {row['c']} lacks")


def read(root):
    """The rows of common/'s own functions, each with what it lacks."""
    emitted = defs(root / "pilot/common")
    misc = {name for _, name in defs(root / "pilot/misc")}
    port = signatures((root / "src/equiv/testdata/CommonRec/RmpvCommon.lean").read_text())
    known = with_contract(root / "src/equiv") | misc
    protos = {(p["file"], p["function"]): p for p in json.loads((root / "src/equiv/testdata/common_protos.json").read_text())}
    logger = set(emitted[("Msg_c", "mp_msg_va")])
    rows = []
    for row in json.loads((root / "equiv/common/results.json").read_text()):
        parts = row["file"].split("/")
        if "common" not in parts:
            continue
        unit = parts[-1]
        row["unit"] = unit
        module = (unit[0].upper() + unit[1:]).replace(".", "_")
        ext = set(emitted.get((module, row["c"]), []))
        if logger <= ext and unit != "msg.c":
            ext = (ext - logger) | {"mp_msg"}
            callees = {c for c in ext if c == "mp_msg" or c not in known}
        else:
            callees = ext - known
        proto = protos.get((unit, row["c"]), {"params": [], "ret": ""})
        double = any("f64" in t for t in [*proto["params"], proto["ret"]])
        signature = port.get(row["rust"].removeprefix("rmpv_common."), "")
        row["needs"] = [] if row["proved"] else needs(row, callees, signature, double)
        covered = [c for c in callees if any(n[2] and re.fullmatch(n[2], c) for n in NEEDS)]
        row["loose"] = [] if row["proved"] else sorted(callees - set(covered))
        rows.append(row)
    return rows


def state(row):
    if row["proved"]:
        return "proved"
    return "open" if row["status"].startswith("generated") else "not stated"


def reason(row):
    """The reason the generator gives, in one line that fits a table."""
    text = (row["open_reason"] + ": " + row["first_error"]) if state(row) == "open" else row["status"]
    text = " ".join(text.split())
    for start in ("not generated: ", "no template yet: "):
        text = text.removeprefix(start)
    text = re.split(r"(?<=[^ ]): no (?:member relates|fields of)", text)[0]
    if len(text) > 150:
        text = text[:147].rsplit(" ", 1)[0] + " ..."
    if text.count("`") % 2:
        text = text.replace("`", "'")
    return text.replace("|", "\\|")


def table(head, rows):
    lines = ["| " + " | ".join(head) + " |", "|" + " --- |" * len(head)]
    return lines + ["| " + " | ".join(str(c) or "-" for c in r) + " |" for r in rows]


def order(rows):
    """Greedy: the need whose work lets the most functions be stated next,
    counting a set of needs by functions opened for each need in it."""
    left = [set(r["needs"]) - {"proof only"} for r in rows if r["needs"]]
    left = [n for n in left if n]
    done, out = set(), []
    while left:
        best = max({frozenset(n - done) for n in left}, key=lambda s: (sum(n - done <= s for n in left) / len(s), -len(s), sorted(s)))
        opened = sum(n - done <= best for n in left)
        done |= best
        left = [n for n in left if not n <= done]
        out.append((", ".join(sorted(best)), opened, len(left)))
    return out


def render(rows):
    units = sorted({r["unit"] for r in rows})
    count = lambda u, s: sum(r["unit"] == u and state(r) == s for r in rows)
    states = ["proved", "open", "not stated"]
    body = [[f"`{u}`", sum(r["unit"] == u for r in rows), *(count(u, s) for s in states)] for u in units]
    body.append(["all", len(rows), *(sum(state(r) == s for r in rows) for s in states)])
    out = ["### Counts", "", *table(["File", "Functions, all paired", "Proved", "Stated and open", "Not stated"], body)]

    words = {n[0]: n[1] for n in NEEDS} | MORE
    used = collections.Counter(n for r in rows for n in r["needs"])
    alone = collections.Counter(r["needs"][0] for r in rows if len(r["needs"]) == 1)
    out += ["", "### What the others need", ""]
    out += table(
        ["Name", "What", "Functions that need it", "Need only it"],
        [[n, words[n], c, alone[n]] for n, c in sorted(used.items(), key=lambda x: (-x[1], x[0]))],
    )
    out += ["", "### An order that opens the most functions for each need", ""]
    out += table(["Step", "Needs", "Statements it opens", "Left"], [[i + 1, *s] for i, s in enumerate(order(rows))])
    for u in units:
        out += ["", f"### `{u}`", ""]
        out += table(
            ["Function", "State", "Needs", "What the generator says"],
            [
                [
                    f"`{r['c']}`",
                    state(r) + (f" ({r['proved']})" if r["proved"] else ""),
                    ", ".join(r["needs"]),
                    "" if r["proved"] else reason(r),
                ]
                for r in rows
                if r["unit"] == u
            ],
        )
    return "\n".join(out)


def main():
    root = pathlib.Path(sys.argv[1])
    rows = read(root)
    loose = {c: r["c"] for r in rows for c in r["loose"]}
    if loose:
        sys.exit(f"callees no need names: {loose}")
    doc = root / "docs/equiv-common.md"
    text = doc.read_text()
    before, _, rest = text.partition(BEGIN)
    _, _, after = rest.partition(END)
    new = f"{before}{BEGIN}\n\n{render(rows)}\n\n{END}{after}"
    if "--write" in sys.argv[2:]:
        doc.write_text(new)
    elif new != text:
        sys.exit("docs/equiv-common.md differs from what this program writes")


if __name__ == "__main__":
    main()
