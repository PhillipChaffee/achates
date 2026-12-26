#!/bin/sh
# Builds stream_calls_check.c, makes the media it plays, and runs it; with
# the argument `plant`, runs the build with the planted bugs, which must fail.
# From an empty directory. B is rmpv's build of mpv.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
B=${B:-/home/user/rmpv/formal/.mpv-build}
wrap=
for f in stream_read_partial stream_read stream_peek stream_read_peek stream_read_char_fallback \
    stream_write_buffer stream_skip_bom stream_seek stream_seek_skip stream_read_complete \
    stream_drop_buffers ta_xrealloc_size; do
    wrap="$wrap -Wl,--wrap=$f"
done
ff() { ffmpeg -v error -y "$@"; }
av="-f lavfi -i testsrc=d=3:s=160x120:r=10 -f lavfi -i sine=d=3"
[ -f a.mkv ] || {
    ff -f lavfi -i sine=d=3 a.wav
    ff -f lavfi -i sine=d=3 a.flac
    ff $av -c:v mpeg4 -c:a aac a.mkv
    ff $av -c:v mpeg4 -c:a aac a.mp4
    ff $av -c:v mpeg2video -c:a mp2 a.ts
    ff $av -c:v mpeg4 -c:a aac -f hls -hls_time 1 a.m3u8
    ff -f lavfi -i testsrc=d=1:s=64x64:r=5 f%02d.png
    printf '1\n00:00:00,000 --> 00:00:02,000\nx\n' >a.srt
    printf '\357\273\277#EXTM3U\na.wav\n' >b.m3u
    printf '\377\376#\000E\000X\000T\000M\0003\000U\000\n\000a\000.\000w\000a\000v\000\n\000' >c.m3u
    printf 'FILE "a.wav" WAVE\n  TRACK 01 AUDIO\n    INDEX 01 00:00:00\n' >a.cue
    printf '# mpv EDL v0\na.mkv,0,1\na.mp4,1,1\n' >a.edl
}
cc @"$B/harness.rsp" $wrap ${1:+-DPLANT} -o "calls${1:-}" "$here/stream_calls_check.c" \
    "$B/libmpv.a" @"$B/harness-link.rsp"
size=$(wc -c <a.wav)
hex=$(printf '%s%s' 0123 4567 89ab cdef | tr -d '\n')
"./calls${1:-}" a.wav a.flac a.mkv a.mp4 a.ts a.m3u8 b.m3u c.m3u a.cue a.edl \
    'mf://f*.png' "slice://0-$size@a.wav" "aes-ctr://$hex$hex:$hex$hex@a.wav" lavf://file:a.mkv
