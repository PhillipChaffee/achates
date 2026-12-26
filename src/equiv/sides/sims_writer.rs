//! The templates of functions that append to their caller's talloc buffer
//! many times, in a loop or in a call of themselves (`misc/json.c`'s
//! writers). The port appends to its vector the bytes that the C side
//! leaves to a `printf` format, so the two sides have no step in common.
//! The tactic runs the port first, on its own: its result is known from
//! the hypothesis that says it fits. The C side's steps then each add the
//! next piece of it (`Equiv/AppendCall.lean`).

use super::super::{Scripted, Sides, printf};
use super::{Site, ops};
use crate::equiv::blocks::with_block;
use crate::equiv::calls;
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;

/// The module of the template that writes a C string as a string literal
/// of JSON.
pub(crate) const STRING: &str = "Equiv.SimWriteStr";

/// A template: the functions it takes, and how its tactic is called with
/// the static objects of the C side, in the order it names them.
struct Writer {
    module: &'static str,
    passed: &'static [Passed],
    ops: &'static str,
    tactic: fn(&Site<'_>, &[&str], (&str, &str)) -> Option<String>,
}

const WRITERS: [Writer; 1] = [Writer {
    module: STRING,
    passed: &[Passed::TaBstr, Passed::CStr],
    ops: WRITE_STR,
    tactic: write_str,
}];

/// What the writer of a string does: a quote; then, for each byte that
/// needs an escape, the bytes before it and one of four escapes; and the
/// rest with a quote.
const WRITE_STR: &str = "Mem.alloca Mem.alloca Mem.alloca do let let let if!= set else Libc.«__assert_fail» set call \
    call loop break-if!= let loop Ptr.add Mem.load let if≥ Ptr.add Mem.load set!= let if Ptr.add \
    Mem.load set!= break-if let Ptr.add set Ptr.add Mem.load if!= break Mem.undefine Mem.store \
    Ptr.diff Ptr.add Mem.store Mem.loadAgg call Ptr.add Mem.load if== Mem.undefine Mem.store \
    Ptr.add Mem.store Mem.loadAgg call else Ptr.add Mem.load if== Mem.undefine Mem.store Ptr.add \
    Mem.store Mem.loadAgg call else Ptr.add Mem.load let if< Ptr.add Mem.load Ptr.add Mem.load \
    set!= if Ptr.add Mem.load Ptr.add Mem.load call pure else Ptr.add Mem.load call pure Ptr.add \
    set call call call call pure Mem.popFrame pure";

/// The static objects that `body` names, in the order of their first use,
/// without the texts of its asserts.
fn objects<'a>(body: &str, statics: &'a [String]) -> Vec<&'a str> {
    let steps: String = body
        .lines()
        .filter(|l| !l.contains("__assert_fail"))
        .collect();
    let mut at: Vec<(usize, &str)> = statics
        .iter()
        .filter_map(|n| Some((steps.find(short(n))?, n.as_str())))
        .collect();
    at.sort_unstable();
    at.into_iter().map(|(_, n)| n).collect()
}

fn short(name: &str) -> &str {
    name.rsplit('.').next().unwrap_or(name)
}

/// The call of `sim_write_str`: the callees are the view of a C string,
/// the append and the formatted append; the objects are the quote, the
/// escapes of the quote and of the backslash, the two formats, and the
/// table of letters, which is read before the formats are.
fn write_str(s: &Site<'_>, objects: &[&str], print: (&str, &str)) -> Option<String> {
    let (b, p) = (s.param(0)?, s.param(1)?);
    let (literals, tables): (Vec<&str>, Vec<&str>) =
        objects.iter().partition(|n| short(n).starts_with("str_"));
    let ([quote, quoted, slashed, letter, hex], [table]) = (&*literals, &*tables) else {
        return None;
    };
    let [whole, append, format] = s.callees else {
        return None;
    };
    Some(format!(
        "sim_write_str buf h_{b} h_{b}_fits str h_{p} s_{p} small h_{p}_small apart h_{b}_{p} \
         room h_{b}_room heap h_{b}_heap statics h_statics append h_{} whole h_{} print h_{} \
         by {} {} quote {quote} quoted {quoted} slashed {slashed} letter {letter} \
         hex {hex} table {table}",
        append.name, whole.name, format.name, print.0, print.1
    ))
}

impl Sides {
    /// The script of the first of these templates that takes `c_def`.
    pub(super) fn writer_script(
        &self,
        c_def: &Def,
        rust: &str,
        (passed, linked): (&[(String, Passed)], &Linked),
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
        let done = ops(&c_def.body);
        let t = WRITERS
            .iter()
            .find(|t| t.passed == kinds.as_slice() && t.ops.split_whitespace().eq(done.iter()))?;
        let callees = self.steps_of(c_def);
        calls::all_have_theorems(c_def, &callees, &self.c_defs, None).ok()?;
        let statics = self.statics(c_def);
        let site = Site {
            passed,
            callees: &callees,
            rust,
            r_defs: &self.r_defs,
            tables: &self.structs.tables,
            init: &self.project.statics_init(),
            host: &linked.host,
            contracts: &linked.rust,
            moved: false,
        };
        let (h, h_va) = printf::contract(linked).ok()?;
        let script = script(t, &site, &objects(&c_def.body, &statics), (h, &h_va))?;
        let mut s = Scripted::of(script, &callees);
        s.folded.extend(statics);
        s.imports.insert(t.module.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The callees' theorems and the tactic of `t`.
fn script(t: &Writer, site: &Site<'_>, objects: &[&str], print: (&str, &str)) -> Option<String> {
    let tactic = (t.tactic)(site, objects, print)?;
    let haves: String = site
        .callees
        .iter()
        .map(|h| with_block(h).have(site.passed))
        .collect();
    Some(haves + &tactic)
}

#[cfg(test)]
#[path = "sims_writer_tests.rs"]
mod tests;
