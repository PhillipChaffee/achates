//! The template for a function that appends the UTF-8 bytes of a code
//! point to a talloc `struct bstr` (`mp_append_utf8_bstr`): C writes them
//! into a local `char data[8]` with libavutil's `PUT_UTF8` (one byte below
//! 128; otherwise a first byte from `av_log2`, then a loop that writes the
//! rest six bits at a time) and appends `(bstr){data, p - data}` with
//! `bstr_xappend`. The port fills an array of eight bytes the same way, in
//! a recursive loop, and appends the slice of it it filled.
//!
//! The proof is the tactic `utf8_append` of `Equiv/Utf8.lean`, over the
//! steps of a frame of locals (`Equiv/FrameTactic.lean`,
//! `Equiv/FrameSteps.lean`); only the theorems of this template import
//! them. `av_log2` is a contract with the port's `mp_log2`, and
//! `bstr_xappend` a callee with a theorem.

use std::fmt::Write as _;

use super::{Scripted, Sides, loops};
use crate::equiv::blocks::with_block;
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;

/// The module of the template's tactic, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.Utf8", "Equiv/Utf8.lean");

/// The modules the tactic builds on, in the order they import each other.
pub(super) const LEMMAS: [(&str, &str); 3] = [
    ("Equiv.Framed", "Equiv/Framed.lean"),
    ("Equiv.FrameSteps", "Equiv/FrameSteps.lean"),
    ("Equiv.FrameTactic", "Equiv/FrameTactic.lean"),
];

/// The sizes and alignments of `PUT_UTF8`'s locals in the order C makes
/// them: `data[8]`, the byte `tmp`, `bytes` and `shift`, and the `bstr`
/// the bytes are appended as.
const LOCALS: [(u32, u32); 5] = [(8, 1), (1, 1), (4, 4), (4, 4), (16, 8)];

/// What the C side does before its loop: the length from `av_log2` and
/// the first byte, `256 - (256 >> bytes)`.
const BEFORE: [&str; 2] = ["Ext.av_log2.call", "SInt.shr (256 : I32)"];

/// What its loop does: six bits fewer, and `0x80 | ((in >> shift) & 0x3f)`.
const BODY: [&str; 3] = ["(6 : I32)", "(128 : I32)", "UInt.band"];

/// What it does after the loop: the count `p - data`, and the `bstr` of
/// the bytes, appended.
const AFTER: [&str; 3] = ["Ptr.diff", "Mem.loadAgg", ".bstr_xappend fuel"];

/// What the port's loop does: six bits fewer, and the same byte.
const PORT_LOOP: [&str; 3] = ["shift - 6#u32", "&&& 63#u32", "128#u32 |||"];

/// The callee that appends the bytes, whose theorem's arguments the tactic
/// gives in order.
const APPEND: &str = "bstr_xappend";

impl Sides {
    /// The script of the template, where it fits ([`script`]): it imports
    /// the tactic's module.
    pub(super) fn utf8_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, Passed)],
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if !reach.axioms.is_empty() || !linked.emitted.is_empty() {
            return None;
        }
        let summaries = self.summaries(c_def);
        let script = script(c_def, rust, passed, &linked.rust, &summaries, &self.r_defs).ok()?;
        let mut s = Scripted::of(script, &summaries);
        s.folded.extend(self.statics(c_def));
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The script of `c` against `rust`: the theorem of `bstr_xappend` among
/// `summaries`, then `utf8_append` with the names it needs. `contracts`
/// are the hypotheses of the contracts that name a Rust function, each
/// with the function. Fails, with the reason, where the template does not
/// fit.
fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    contracts: &[(String, String)],
    summaries: &[Summary],
    r_defs: &std::collections::BTreeMap<String, Def>,
) -> Result<String, String> {
    let [
        (ctx, Passed::Parent),
        (buf, Passed::TaBstr),
        (cp, Passed::Scalar),
    ] = passed
    else {
        return Err(
            "the template takes a talloc parent, a `bstr` whose buffer grows and a code point"
                .to_owned(),
        );
    };
    let cut = loops::cut(c)?;
    let locals: Vec<(u32, u32)> = cut.allocas.iter().map(|a| (a.size, a.align)).collect();
    if locals != LOCALS {
        return Err("the C function's locals are not those of `PUT_UTF8`".to_owned());
    }
    let after = c.body.lines().skip(cut.before.len() + cut.body.len() + 1);
    let after: Vec<&str> = after.collect();
    let fits = BEFORE.iter().all(|w| loops::has(&cut.before, w))
        && BODY.iter().all(|w| loops::has(&cut.body, w))
        && AFTER.iter().all(|w| loops::has(&after, w));
    if !fits {
        return Err("the C function is not `PUT_UTF8` into a local array, appended".to_owned());
    }
    let [h] = summaries else {
        return Err(format!(
            "the template takes one callee with a theorem, `{APPEND}`"
        ));
    };
    if h.name != APPEND {
        return Err(format!("the bytes are not appended by `{APPEND}`"));
    }
    let [(contract, log2)] = contracts else {
        return Err("no contract gives `av_log2` a function of the port".to_owned());
    };
    let r_loop = format!("{rust}_loop");
    let looped = r_defs
        .get(&r_loop)
        .is_some_and(|d| d.params.len() == 4 && PORT_LOOP.iter().all(|w| d.body.contains(w)));
    if !looped {
        return Err(format!(
            "the port's `{r_loop}` is not the loop of `PUT_UTF8`"
        ));
    }
    let mut s = with_block(h).have(passed);
    let _ = write!(
        s,
        "loop_intro [{c}, {rust}] 10\n\
         utf8_append {ctx} {buf} {cp} h_{APPEND} {contract} {rust} {r_loop} {log2}",
        c = c.name,
    );
    Ok(s)
}

#[cfg(test)]
#[path = "utf8_tests.rs"]
mod tests;
