//! The hypothesis `h_free` of `free_stream`'s theorem (`src/equiv/closing.rs`)
//! against the port's real outside world (rmpv
//! `crates/stream/src/real/mod.rs`, `RealHost`).
//!
//! The hypothesis, in words: no call of the world's `talloc_free` fails in
//! the port's run, for the stream or for one it wraps (the run is the same in
//! a world whose `talloc_free` always returns, `Equiv.frees`). The C's
//! `talloc_free` cannot fail. The port's drops the entries of its tables that
//! the stream's handles name (the `mp_cancel` a backend made, a client's
//! registration, an `AVIOContext`), and `Table::remove` panics on a handle
//! with no entry, one freed before. So the hypothesis holds where nothing but
//! `free_stream` frees what a stream owns.
//!
//! The check opens streams on every backend that keeps a handle or another
//! stream: `memory://`, `file://` (with a `mp_cancel` of its own), a
//! client's protocol with and without a `cancel_fn`, `lavf://` on a library
//! of its own, and `slice://`, `aes-ctr://` and concatenations over each of
//! them, two and three deep. For each it runs `free_stream`, which calls
//! `talloc_free` for the stream and for each one under it, on a fresh stream
//! and on one that was read from. None may panic.
//!
//! Build and run, from the achates repository, next to rmpv:
//!   T=$(mktemp -d)
//!   CARGO_TARGET_DIR=$T cargo build -p rmpv-stream --manifest-path ../rmpv/Cargo.toml
//!   rustc --edition 2024 -O -o $T/stream_free_check \
//!     --extern rmpv_stream=$T/debug/librmpv_stream.rlib \
//!     --extern rmpv_misc=$(ls $T/debug/deps/librmpv_misc-*.rlib) -L dependency=$T/debug/deps \
//!     docs/research/contract-check/stream_free_check.rs
//!   $T/stream_free_check 2> /dev/null
//! It prints
//!   streams freed: 112 on 14 kinds of stream, 0 calls of talloc_free failed
//! and exits 0. Built with `--cfg plant` (and `--check-cfg 'cfg(plant)'`),
//! something else frees the `mp_cancel` of a backend first (a planted bug),
//! that of the stream or of one it wraps. Then it prints
//!   streams freed: 112 on 14 kinds of stream, 80 calls of talloc_free failed
//! and exits 1: the ten kinds with an `mp_cancel` of a backend's own.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use rmpv_stream::av_common::AvDictionary;
use rmpv_stream::backend::Priv;
use rmpv_stream::cancel::Cancel;
use rmpv_stream::global::MpvGlobal;
use rmpv_stream::real::avlib::{self, AvFormat, Avio, InterruptCb};
use rmpv_stream::real::client::{self, Callbacks};
use rmpv_stream::real::{RealHost, cancel, global};
use rmpv_stream::stream::{
    STREAM_ORIGIN_DIRECT, STREAM_READ, Stream, free_stream, stream_create, stream_opts_default,
    stream_read,
};
use rmpv_stream::stream_concat::stream_concat_open;

/// An `AVIOContext` of 64 zero bytes.
struct Zeros(i64);

impl Avio for Zeros {
    fn read_partial(&mut self, buf: &mut [u8]) -> i32 {
        let n = buf.len().min(64 - self.0 as usize);
        buf[..n].fill(0);
        self.0 += n as i64;
        n as i32
    }
    fn write(&mut self, _: &[u8]) {}
    fn flush(&mut self) {}
    fn error(&self) -> i32 {
        0
    }
    fn seek(&mut self, offset: i64, _: i32) -> i64 {
        self.0 = offset.clamp(0, 64);
        self.0
    }
    fn size(&mut self) -> i64 {
        64
    }
    fn close(self: Box<Self>) -> i32 {
        0
    }
    fn seek_time(&mut self, _: i32, _: i64, _: i32) -> i64 {
        -1
    }
    fn has_av_class(&self) -> bool {
        false
    }
    fn opt_get(&mut self, _: &[u8]) -> (i32, Vec<u8>) {
        (-1, Vec::new())
    }
    fn opt_set(&mut self, _: &[u8], _: &[u8]) -> i32 {
        -1
    }
    fn seekable(&self) -> i32 {
        1
    }
    fn has_read_seek(&self) -> bool {
        false
    }
    fn protocol_name(&mut self) -> Option<Vec<u8>> {
        None
    }
}

struct Library;

impl AvFormat for Library {
    fn protocols(&self) -> Vec<Vec<u8>> {
        vec![b"zeros".to_vec()]
    }
    fn demuxers(&self) -> Vec<Vec<u8>> {
        Vec::new()
    }
    fn open2(
        &self,
        _: &[u8],
        _: i32,
        _: InterruptCb,
        _: &mut AvDictionary,
    ) -> Result<Box<dyn Avio>, i32> {
        Ok(Box::new(Zeros(0)))
    }
}

/// A client's registration that reads as an endless run of zeros.
fn callbacks(cancels: bool) -> Callbacks {
    Callbacks {
        read_fn: Some(Box::new(|buf| {
            buf.fill(0);
            buf.len() as i64
        })),
        seek_fn: Some(Box::new(|to| to)),
        close_fn: Some(Box::new(|| {})),
        cancel_fn: cancels.then(|| Arc::new(|| {}) as client::CancelFn),
        ..client::info_zero()
    }
}

fn open(g: &MpvGlobal, c: &Cancel, url: &str) -> Stream {
    stream_create(
        &mut RealHost,
        url.as_bytes(),
        STREAM_READ | STREAM_ORIGIN_DIRECT,
        c,
        g,
    )
    .unwrap_or_else(|| panic!("cannot open {url}"))
}

/// The planted bug: something else frees the `mp_cancel` of a backend first,
/// that of the stream or of one it wraps.
fn free_first(s: &Stream) {
    match &s.priv_ {
        Priv::Cb(p) => cancel::cancel_free(Cancel { ptr: p.cancel.ptr }),
        Priv::File(p) => cancel::cancel_free(Cancel { ptr: p.cancel.ptr }),
        Priv::Slicing(p) => p.inner.iter().for_each(|s| free_first(s)),
        Priv::AesCtr(p) => p.inner.iter().for_each(|s| free_first(s)),
        Priv::Concat(p) => p.streams.iter().for_each(free_first),
        _ => {}
    }
}

/// Whether the port's `free_stream` returns on `s`.
fn free(s: Stream) -> bool {
    if cfg!(plant) {
        free_first(&s);
    }
    catch_unwind(AssertUnwindSafe(|| free_stream(&mut RealHost, Some(s)))).is_ok()
}

fn main() {
    let dir = std::env::temp_dir().join(format!("stream-free-check-{}", std::process::id()));
    std::fs::write(&dir, [7_u8; 64]).expect("a file to open");
    let file = format!("file://{}", dir.display());
    avlib::install(Some(Arc::new(Library)));
    let g = global::mpv_global_new(stream_opts_default(), true, true);
    for (name, cancels) in [("mine", false), ("cancels", true)] {
        let open: client::OpenRoFn = Arc::new(move |_| (0, callbacks(cancels)));
        assert!(global::streamcb_register(&g, name.as_bytes(), open));
    }
    let c = cancel::mp_cancel_new();
    let digits = "5a".repeat(16);
    let kinds = [
        "memory://abcdefghijklmnopqrstuvwxyz".to_owned(),
        file.clone(),
        "mine://x".to_owned(),
        "cancels://x".to_owned(),
        "lavf://zeros://x".to_owned(),
        "slice://1-9@memory://abcdefghijklmnopqrstuvwxyz".to_owned(),
        format!("slice://1-9@{file}"),
        "slice://1-9@cancels://x".to_owned(),
        format!("aes-ctr://{digits}:{digits}@{file}"),
        format!("aes-ctr://{digits}:{digits}@cancels://x"),
        format!("slice://1-9@aes-ctr://{digits}:{digits}@{file}"),
        format!("aes-ctr://{digits}:{digits}@slice://1-9@slice://1-20@cancels://x"),
    ];
    let (mut freed, mut failed) = (0, 0);
    let mut run = |make: &dyn Fn() -> Stream| {
        for round in 0..8 {
            let mut s = make();
            if round % 2 == 1 {
                let mut buf = [0_u8; 4];
                let _ = stream_read(&mut RealHost, &mut s, &mut buf, 4);
            }
            freed += 1;
            failed += i32::from(!free(s));
        }
    };
    for url in &kinds {
        run(&|| open(&g, &c, url));
    }
    let concat = |urls: &[&String]| {
        let parts = urls.iter().map(|u| open(&g, &c, u)).collect();
        let (s, rest) = stream_concat_open(&mut RealHost, &g, &c, parts);
        assert!(rest.is_empty(), "the concatenation keeps its parts");
        s.expect("a concatenation opens")
    };
    run(&|| concat(&[&kinds[1], &kinds[3], &kinds[4]]));
    run(&|| concat(&[&kinds[8], &kinds[7], &kinds[0]]));
    let _ = std::fs::remove_file(&dir);
    println!(
        "streams freed: {freed} on {} kinds of stream, {failed} calls of talloc_free failed",
        kinds.len() + 2
    );
    std::process::exit(i32::from(failed != 0));
}
