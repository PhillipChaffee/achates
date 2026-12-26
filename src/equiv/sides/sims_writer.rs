//! The templates of functions that append to their caller's talloc buffer
//! many times, in a loop or in a call of themselves (`misc/json.c`'s
//! writers). The port appends to its vector the bytes that the C side
//! leaves to a `printf` format, so the two sides have no step in common.
//! The tactic runs the port first, on its own: its result is known from
//! the hypothesis that says it fits. The C side's steps then each add the
//! next piece of it (`Equiv/AppendCall.lean`).

use std::collections::BTreeSet;
use std::fmt::Write as _;

use super::super::tree_args::theorem;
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

/// The module of the template that writes a tagged tree as JSON.
pub(crate) const TREE: &str = "Equiv.WriteTreeTactic";

/// A template: the functions it takes, and how its tactic is called with
/// the static objects of the C side, in the order it names them.
struct Writer {
    module: &'static str,
    passed: &'static [Passed],
    ops: &'static str,
    tactic: fn(&Site<'_>, &CSide<'_>) -> Option<String>,
}

/// What a tactic names of the C side.
struct CSide<'a> {
    /// The function.
    name: &'a str,
    /// The static objects its body names, in the order of their first use.
    objects: &'a [&'a str],
    /// The hypotheses of the two contracts of `vsnprintf`.
    print: (&'a str, &'a str),
}

const WRITERS: [Writer; 2] = [
    Writer {
        module: STRING,
        passed: &[Passed::TaBstr, Passed::CStr],
        ops: WRITE_STR,
        tactic: write_str,
    },
    Writer {
        module: TREE,
        passed: &[Passed::TaBstr, Passed::Tree, Passed::Scalar],
        ops: WRITE_TREE,
        tactic: write_tree,
    },
];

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

/// The literals of a tree's writer, in the order of their first use, as
/// `sim_write_tree` names them.
const LITERALS: [&str; 13] = [
    "none", "yes", "no", "long", "bare", "quote", "double", "open", "first", "comma", "colon",
    "close", "last",
];

/// What the writer of a tree does: a step for each kind of node; for a
/// list, an opening literal; for each element, a comma, an indent, the key
/// of a map with a colon, and a call of itself; an indent and a closing
/// literal.
const WRITE_TREE: &str = "call | call let let let Ptr.add Mem.load let let once if≤ call call return if≤ Mem.load \
    call call return if≤ Mem.load call return if≤ Mem.load let Mem.load call return if≤ if== \
    Mem.load call call else Mem.load call return if≤ Mem.load let Ptr.add Mem.load let call \
    call let if≥ SInt.add set else set let let loop Mem.load break-if< once if!= call call \
    call if Ptr.add Mem.load Ptr.add Mem.load call call call Ptr.add Mem.load Ptr.add call \
    pure let SInt.add set call call call return return call";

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
fn write_str(s: &Site<'_>, c: &CSide<'_>) -> Option<String> {
    let (b, p) = (s.param(0)?, s.param(1)?);
    let (literals, tables): (Vec<&str>, Vec<&str>) =
        c.objects.iter().partition(|n| short(n).starts_with("str_"));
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
        append.name, whole.name, format.name, c.print.0, c.print.1
    ))
}

/// The call of `sim_write_tree`, for the C function `c`: the callees are
/// the view of a C string, the append, the formatted append, the indent
/// and the writer of a string; the objects are the 13 literals, each by
/// its theorem.
fn write_tree(s: &Site<'_>, c: &CSide<'_>) -> Option<String> {
    let (b, p) = (s.param(0)?, s.param(1)?);
    let literals: Vec<String> = c
        .objects
        .iter()
        .map(|n| theorem(n))
        .collect::<Option<_>>()?;
    if literals.len() != LITERALS.len() {
        return None;
    }
    let [whole, append, format, quoted, indent] = s.callees else {
        return None;
    };
    let mut t = format!(
        "sim_write_tree buf h_{b} h_{b}_fits tree h_{p} room h_{b}_room small h_{p}_small \
         heap h_{b}_heap statics h_statics append h_{} whole h_{} print h_{} by {} {} \
         quoted h_{} indent h_{} in {}",
        append.name,
        whole.name,
        format.name,
        c.print.0,
        c.print.1,
        quoted.name,
        indent.name,
        c.name,
    );
    for (word, literal) in LITERALS.iter().zip(&literals) {
        let _ = write!(t, " {word} {literal}");
    }
    Some(t)
}

impl Sides {
    /// The string literals that the C side's writers of trees name.
    pub(in crate::equiv::sides) fn tree_literals(&self) -> BTreeSet<String> {
        self.c_defs
            .values()
            .filter(|d| ops(&d.body).iter().eq(WRITE_TREE.split_whitespace()))
            .flat_map(|d| self.statics(d))
            .filter(|n| short(n).starts_with("str_"))
            .collect()
    }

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
        let c = CSide {
            name: &c_def.name,
            objects: &objects(&c_def.body, &statics),
            print: (h, &h_va),
        };
        let script = script(t, &site, &c)?;
        let mut s = Scripted::of(script, &callees);
        s.folded.extend(statics);
        s.imports.insert(t.module.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The callees' theorems and the tactic of `t`.
fn script(t: &Writer, site: &Site<'_>, c: &CSide<'_>) -> Option<String> {
    let tactic = (t.tactic)(site, c)?;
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
