//! Graphs of records as inputs (`crate::check::heap`): a token stream that
//! both harnesses read into the same objects.
//!
//! mpv's records keep promises to each other: an entry of a playlist points
//! back to it and knows its place in it, and a log's buffers point to the
//! log's root. Random pointers would break them in nearly every input, and
//! the C would stop at its first `assert`. So a pointer back to a record
//! being made mostly leads there, and now and then does not.

use crate::check::heap::{Elem, Heap, Member, Role};
use crate::check::input::{Gen, hex};
use crate::types::FloatKind;

/// An object made for this call.
#[derive(Debug, Clone, Copy)]
struct Made {
    rec: usize,
    /// It is part of another object, and no argument itself.
    inner: bool,
}

/// What the generator has made for this call.
#[derive(Debug, Default)]
pub(super) struct Objects {
    made: Vec<Made>,
    /// The objects whose members are being made, outermost first.
    open: Vec<usize>,
}

/// The most objects of one call, and how deep they nest.
const MOST: usize = 14;
const DEEPEST: usize = 6;

/// Members that say how wide or how high a part of the terminal is, and so
/// how often a loop runs: one is no larger than a terminal is.
const SMALL: &[&str] = &["status_lines", "blank_lines", "module_indent"];

/// Members that are true in few runs of mpv, and then reach the terminal,
/// which the check has no model of.
const RARE: &[&str] = &["use_terminal"];

impl Objects {
    fn number(&self, rec: usize, inner: bool) -> Vec<usize> {
        let of = |m: &Made| m.rec == rec && m.inner == inner;
        self.made
            .iter()
            .enumerate()
            .filter(|(_, m)| of(m))
            .map(|(i, _)| i)
            .collect()
    }

    /// The innermost object being made that is of the record `rec`.
    fn around(&self, rec: usize) -> Option<usize> {
        self.open
            .iter()
            .rev()
            .copied()
            .find(|i| self.made.get(*i).is_some_and(|m| m.rec == rec))
    }

    fn has_room(&self) -> bool {
        self.made.len() < MOST && self.open.len() < DEEPEST
    }
}

/// The role of a list whose elements point to the record `rec`, or of the
/// head of a linked list of it.
fn holds(m: &Member, rec: usize) -> bool {
    match m.role {
        Role::List {
            elem: Elem::Obj(r), ..
        } => r == rec,
        Role::Obj(r) => r == rec && m.name.ends_with("head"),
        _ => false,
    }
}

/// The record that holds objects of the record `rec` in a list and that
/// they point back to.
fn host(heap: &Heap, rec: usize) -> Option<usize> {
    let back = heap.records.get(rec)?;
    heap.records.iter().enumerate().position(|(i, o)| {
        o.members.iter().any(|m| holds(m, rec))
            && back.members.iter().any(|m| m.role == Role::Obj(i))
    })
}

/// Whether the token of a floating-point number is a NaN's.
fn nan(kind: FloatKind, token: &str) -> bool {
    let bits = u64::from_str_radix(token, 16).unwrap_or(0);
    match kind {
        FloatKind::Double => f64::from_bits(bits).is_nan(),
        FloatKind::Float => f32::from_bits(u32::try_from(bits).unwrap_or(0)).is_nan(),
    }
}

/// What was last read of the record being made.
#[derive(Debug, Default)]
struct Last {
    /// The length of its last list, and whether that is a ring buffer.
    list: Option<(u64, bool)>,
}

impl Gen<'_> {
    /// Whether the call is given records of the heap.
    pub(super) const fn has_objects(&self) -> bool {
        !self.objects.made.is_empty()
    }

    /// A pointer to the record `rec` as an argument: mostly to an object
    /// that is part of one, where there are such.
    pub(super) fn object_argument(&mut self, rec: usize, out: &mut Vec<String>) {
        let Some(heap) = self.heap else { return };
        if self.rng.chance(1, 24) {
            out.push("N".into());
            return;
        }
        let inner = self.objects.number(rec, true);
        if !inner.is_empty() && self.rng.chance(7, 8) {
            self.one_of(&inner, out);
            return;
        }
        if inner.is_empty()
            && let Some(h) = host(heap, rec)
            && self.rng.chance(7, 8)
        {
            out.push(format!("V{h}"));
            self.new_object(h, false, None, out);
            let inner = self.objects.number(rec, true);
            if !inner.is_empty() {
                self.one_of(&inner, out);
                return;
            }
        }
        self.new_object(rec, false, None, out);
    }

    /// An array of up to three elements as an argument.
    pub(super) fn items_argument(&mut self, elem: Elem, out: &mut Vec<String>) -> u64 {
        let n = self.rng.below(4);
        out.push(format!("L{n}"));
        self.elements(elem, n, out);
        n
    }

    fn one_of(&mut self, numbers: &[usize], out: &mut Vec<String>) {
        let k = self.rng.pick(numbers).unwrap_or(0);
        out.push(format!("@{k}"));
    }

    fn new_object(
        &mut self,
        rec: usize,
        inner: bool,
        place: Option<u64>,
        out: &mut Vec<String>,
    ) {
        out.push("P".into());
        let k = self.objects.made.len();
        self.objects.made.push(Made { rec, inner });
        self.objects.open.push(k);
        self.record(rec, place, out);
        self.objects.open.pop();
    }

    /// The members of the record `rec`, which is element `place` of a list.
    fn record(&mut self, rec: usize, place: Option<u64>, out: &mut Vec<String>) {
        let Some(r) = self.heap.and_then(|h| h.records.get(rec)) else {
            return;
        };
        let mut last = Last::default();
        for m in &r.members {
            self.heap_member(rec, m, place, &mut last, out);
        }
    }

    fn heap_member(
        &mut self,
        rec: usize,
        m: &Member,
        place: Option<u64>,
        last: &mut Last,
        out: &mut Vec<String>,
    ) {
        match m.role {
            Role::Bool => {
                let rare = RARE.contains(&m.name.as_str());
                let on = self.rng.chance(1, if rare { 24 } else { 2 });
                out.push(u8::from(on).to_string());
            }
            Role::Int(_) if SMALL.contains(&m.name.as_str()) => {
                out.push(self.rng.below(12).to_string());
            }
            Role::Int(t) => {
                let v = self.place_of(rec, m, place, last);
                out.push(v.unwrap_or_else(|| self.int(t.bits, t.signed)));
            }
            Role::Float(k) => {
                // The model stores no NaN, whose sign it does not keep.
                let mut t = self.float(k);
                while nan(k, &t) {
                    t = self.float(k);
                }
                out.push(t);
            }
            Role::Bits { width, .. } => {
                out.push(self.rng.below(1 << width.min(63)).to_string());
            }
            Role::Bytes(n) => {
                let n = usize::try_from(n).unwrap_or(0);
                let mut b = self.bytes(false);
                b.truncate(n.saturating_sub(1));
                b.resize(n, 0);
                out.push(hex(&b));
            }
            Role::Bstr => {
                let t = self.buffer(8, true);
                out.push(t);
            }
            Role::Str => {
                let t = self.buffer(8, false);
                out.push(t);
            }
            Role::Words => self.words(out),
            Role::Obj(r) => self.object_member(rec, m, r, out),
            Role::List {
                elem, beside, ring, ..
            } => {
                let n = match last.list {
                    Some((n, _)) if beside => n,
                    _ => self.rng.below(if ring.is_some() { 4 } else { 5 }),
                };
                last.list = Some((n, ring.is_some()));
                out.push(format!("L{n}"));
                self.elements(elem, n, out);
            }
            // None takes a token.
            Role::Count(_) | Role::Lock | Role::Null => {}
        }
    }

    /// The value of an integer that says where something is: the place in
    /// the list the record is in (`pl_index` beside a pointer `pl` back to
    /// the list's record), or one in the record's own ring buffer.
    fn place_of(
        &mut self,
        rec: usize,
        m: &Member,
        place: Option<u64>,
        last: &Last,
    ) -> Option<String> {
        let r = self.heap?.records.get(rec)?;
        let back = m.name.strip_suffix("_index").is_some_and(|p| {
            r.members
                .iter()
                .any(|b| b.name == p && matches!(b.role, Role::Obj(_)))
        });
        let v = match (place, last.list) {
            (Some(i), _) if back && self.rng.chance(31, 32) => i,
            (_, Some((n, true))) if m.name == "entry0" => self.rng.below(n.max(1)),
            (_, Some((n, true))) if m.name.starts_with("num_") => self.rng.below(n + 1),
            (_, Some((n, _))) if self.rng.chance(1, 4) => self.rng.below(n + 1),
            _ => return None,
        };
        Some(v.to_string())
    }

    /// A null-terminated array of strings, mostly of an even length: mpv's
    /// own hold pairs of a name and a value.
    fn words(&mut self, out: &mut Vec<String>) {
        if self.rng.chance(1, 8) {
            out.push("N".into());
            return;
        }
        let n = if self.rng.chance(7, 8) {
            2 * self.rng.below(3)
        } else {
            self.rng.below(5)
        };
        out.push(format!("L{n}"));
        self.elements(Elem::Str, n, out);
    }

    fn elements(&mut self, elem: Elem, n: u64, out: &mut Vec<String>) {
        for i in 0..n {
            match elem {
                Elem::Obj(r) => self.new_object(r, true, Some(i), out),
                Elem::Value(r) => self.record(r, None, out),
                Elem::Str => {
                    let t = self.buffer(64, false);
                    out.push(t);
                }
                Elem::Byte => out.push(self.rng.below(256).to_string()),
            }
        }
    }

    /// A member `m` of the record `rec` that points to the record `to`.
    fn object_member(&mut self, rec: usize, m: &Member, to: usize, out: &mut Vec<String>) {
        let Some(heap) = self.heap else { return };
        let around = self.objects.around(to);
        // A link of a list: back to the record before, on to a new one.
        if rec == to {
            let before = self.objects.open.iter().rev().nth(1).copied();
            match before.filter(|i| self.objects.made.get(*i).is_some_and(|x| x.rec == to)) {
                Some(i) if m.name.ends_with("prev") => out.push(format!("@{i}")),
                _ if m.name.ends_with("next") && self.objects.has_room() && self.rng.chance(1, 2) => {
                    self.new_object(to, true, None, out);
                }
                _ => out.push("N".into()),
            }
            return;
        }
        if let Some(i) = around
            && self.rng.chance(31, 32)
        {
            out.push(format!("@{i}"));
            return;
        }
        let mut known = self.objects.number(to, true);
        known.extend(self.objects.number(to, false));
        if m.name.ends_with("tail") {
            let t = known.last().map_or_else(|| "N".into(), |k| format!("@{k}"));
            out.push(t);
            return;
        }
        let listed = host(heap, rec) == Some(to);
        if !known.is_empty() && self.rng.chance(3, 4) {
            self.one_of(&known, out);
        } else if !self.objects.has_room() || self.rng.chance(if listed { 7 } else { 1 }, 8) {
            out.push("N".into());
        } else {
            self.new_object(to, true, None, out);
        }
    }
}
