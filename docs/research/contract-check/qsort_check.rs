//! The contract `Equiv.Contract.qsort` (equiv/common/CommonEquiv/Qsort.lean)
//! on the system's `qsort`, for arrays of pointers, against the port's own
//! (rmpv `crates/common/src/clib.rs`).
//!
//! What it checks, for a comparison that is an order and for ones that are
//! none (`cmp_unshuffle` of mpv's `common/playlist.c` where only some entries
//! have a place from before the shuffle, and one that says anything at all of
//! each pair):
//! 1. `qsort` leaves the pointers as the port's sort leaves its own.
//! 2. The comparison gets two different places of the array, and every place
//!    of the array then holds one of the pointers it was given.
//! 3. Every pointer takes part in a comparison where there are two or more.
//! 4. The bytes before and after the array stay as they were.
//!
//! The lengths are 0 to 40, and 100, 128, 129, 200 and 1000: above 1024 bytes
//! glibc 2.39 takes its buffer from `malloc`. The numbers compared are among
//! them 0, -1, `INT_MIN` and `INT_MAX`.
//!
//! Build and run, from this directory, in an achates checkout next to the
//! rmpv one (the port's `clib.rs` is named by a path relative to this file),
//! with R the rmpv checkout and T a target directory:
//!   (cd $R && CARGO_TARGET_DIR=$T cargo build --release --locked -p rmpv-misc)
//!   rustc --edition 2024 -O -L $T/release/deps \
//!     --extern rmpv_misc=$(ls $T/release/deps/librmpv_misc-*.rlib) qsort_check.rs
//!   ./qsort_check
//! It prints, with Ubuntu's glibc 2.39 on x86-64:
//!   all have a place: 41500 sorts, 0 differ, 0 wrong places, 0 with an idle element, 0 stray writes
//! and the same for `none has`, `some have`, `edge numbers` and `no order at
//! all`, and exits 0.
//! Built with `--cfg plant`, the port's sort is replaced by a merge sort that
//! starts from pairs and not from halves (a planted bug: both are stable
//! sorts, and give the same where the comparison is an order). Then the last
//! two lines read
//!   edge numbers: 41500 sorts, 26117 differ, 0 wrong places, 0 with an idle element, 0 stray writes
//!   no order at all: 41500 sorts, 31522 differ, 0 wrong places, 0 with an idle element, 0 stray writes
//! and it exits 1.

#![allow(dead_code)]

#[path = "../../../../rmpv/crates/common/src/clib.rs"]
mod clib;

use std::cell::RefCell;
use std::ffi::{c_int, c_void};

unsafe extern "C" {
    fn qsort(
        base: *mut c_void,
        nmemb: usize,
        size: usize,
        compar: extern "C" fn(*const c_void, *const c_void) -> c_int,
    );
}

/// A generator of random numbers (xorshift64*), seeded the same each run.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// What an element points to: an entry's two numbers, and its name.
#[derive(Clone, Copy)]
struct Entry {
    original_index: i32,
    pl_index: i32,
    name: u32,
}

/// What the comparison says of two entries.
#[derive(Clone, Copy, PartialEq)]
enum Rule {
    /// `cmp_unshuffle` of `common/playlist.c`.
    Unshuffle,
    /// A number that depends on the two names and on nothing else.
    Anything(u64),
}

fn compare(rule: Rule, a: Entry, b: Entry) -> i32 {
    match rule {
        Rule::Unshuffle => {
            if a.original_index >= 0 && a.original_index != b.original_index {
                return a.original_index.cmp(&b.original_index) as i32;
            }
            a.pl_index.cmp(&b.pl_index) as i32
        }
        Rule::Anything(seed) => {
            let mut r = Rng(seed ^ (u64::from(a.name) << 32 | u64::from(b.name)) | 1);
            r.next();
            [i32::MIN, -7, -1, 0, 1, 3, i32::MAX][r.below(7)]
        }
    }
}

/// The comparison as the port's sort takes it: an element is a number.
struct Table {
    entries: Vec<Entry>,
    rule: Rule,
}

impl clib::Compar<usize> for Table {
    fn compar(&self, a: usize, b: usize) -> i32 {
        compare(self.rule, self.entries[a], self.entries[b])
    }
}

/// What the comparison that C calls sees.
struct Seen {
    rule: Rule,
    first: *const *const Entry,
    len: usize,
    /// The pointers given, in order, where each call checks the whole array.
    given: Option<Vec<*const Entry>>,
    took_part: Vec<bool>,
    calls: usize,
    wrong: usize,
}

thread_local!(static SEEN: RefCell<Option<Seen>> = const { RefCell::new(None) });

extern "C" fn compar(a: *const c_void, b: *const c_void) -> c_int {
    SEEN.with_borrow_mut(|seen| {
        let s = seen.as_mut().expect("a sort runs");
        let (a, b) = (a.cast::<*const Entry>(), b.cast::<*const Entry>());
        let size = size_of::<*const Entry>();
        let place = |p: *const *const Entry| {
            let off = (p as usize).wrapping_sub(s.first as usize);
            (off % size == 0 && off / size < s.len).then_some(off / size)
        };
        s.calls += 1;
        if place(a).is_none() || place(b).is_none() || a == b {
            s.wrong += 1;
        }
        if let Some(given) = &s.given {
            // Safety: the array of `len` pointers lives through the sort.
            let now = unsafe { std::slice::from_raw_parts(s.first, s.len) };
            if now.iter().any(|p| given.binary_search(p).is_err()) {
                s.wrong += 1;
            }
        }
        // Safety: both are places of the array, which hold entries.
        let (x, y) = unsafe { (**a, **b) };
        s.took_part[x.name as usize] = true;
        s.took_part[y.name as usize] = true;
        compare(s.rule, x, y)
    })
}

/// A merge sort that starts from pairs: a planted bug.
fn from_pairs(places: &mut [usize], t: &Table) {
    let mut run = 1;
    while run < places.len() {
        let mut start = 0;
        while start + run < places.len() {
            let end = (start + 2 * run).min(places.len());
            let (left, right) = (
                places[start..start + run].to_vec(),
                places[start + run..end].to_vec(),
            );
            let (mut i, mut j) = (0, 0);
            for out in &mut places[start..end] {
                let from_left = j == right.len()
                    || i < left.len() && clib::Compar::compar(t, left[i], right[j]) <= 0;
                *out = if from_left { left[i] } else { right[j] };
                if from_left { i += 1 } else { j += 1 }
            }
            start += 2 * run;
        }
        run *= 2;
    }
}

/// What one sort got wrong: the order, the comparison's places, an element
/// that took no part, a byte outside the array.
fn check(entries: Vec<Entry>, rule: Rule) -> [usize; 4] {
    let n = entries.len();
    let guard = 0x5a5a_5a5a_usize as *const Entry;
    let pointers: Vec<*const Entry> = entries.iter().map(|e| e as *const Entry).collect();
    let mut array = vec![guard];
    array.extend(&pointers);
    array.push(guard);
    let first = array[1..].as_mut_ptr();
    SEEN.set(Some(Seen {
        rule,
        first: first.cast_const(),
        len: n,
        given: (n <= 40).then(|| pointers.clone()),
        took_part: vec![false; n],
        calls: 0,
        wrong: 0,
    }));
    // Safety: `first` has `n` pointers after it.
    unsafe { qsort(first.cast(), n, size_of::<*const Entry>(), compar) };
    let seen = SEEN.take().expect("a sort ran");

    let table = Table { entries, rule };
    let mut places: Vec<usize> = (0..n).collect();
    if cfg!(plant) {
        from_pairs(&mut places, &table);
    } else {
        clib::qsort(&mut places, &table);
    }
    let order = places
        .iter()
        .zip(&array[1..=n])
        .any(|(&p, &q)| pointers[p] != q);
    let idle = n >= 2 && seen.took_part.contains(&false);
    let stray = array[0] != guard || array[n + 1] != guard;
    [order as usize, seen.wrong, idle as usize, stray as usize]
}

fn main() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let edges = [0, -1, 1, i32::MIN, i32::MAX];
    // All of them have a place from before, none, some, or the numbers of `edges`.
    let kinds = [
        "all have a place",
        "none has",
        "some have",
        "edge numbers",
        "no order at all",
    ];
    let mut failed = false;
    for (kind, words) in kinds.iter().enumerate() {
        let (mut sorts, mut wrong) = (0, [0; 4]);
        let lengths = (0..=40)
            .cycle()
            .take(41 * 1000)
            .chain([100, 128, 129, 200, 1000].into_iter().cycle().take(500));
        for n in lengths {
            let mut before: Vec<i32> = (0..n as i32).collect();
            for i in (1..n).rev() {
                before.swap(i, rng.below(i + 1));
            }
            let entries = (0..n).map(|i| {
                let (original_index, pl_index) = match kind {
                    0 => (before[i], i as i32),
                    1 => (-1, i as i32),
                    2 => (if rng.below(2) == 0 { before[i] } else { -1 }, i as i32),
                    _ => (edges[rng.below(5)], edges[rng.below(5)]),
                };
                Entry {
                    original_index,
                    pl_index,
                    name: i as u32,
                }
            });
            let entries = entries.collect();
            let rule = if kind == 4 {
                Rule::Anything(rng.next())
            } else {
                Rule::Unshuffle
            };
            for (sum, one) in wrong.iter_mut().zip(check(entries, rule)) {
                *sum += one;
            }
            sorts += 1;
        }
        let [order, places, idle, stray] = wrong;
        println!(
            "{words}: {sorts} sorts, {order} differ, {places} wrong places, {idle} with an idle element, {stray} stray writes"
        );
        failed |= wrong != [0; 4];
    }
    std::process::exit(i32::from(failed));
}
