//! The templates whose proof takes one step of the C side and of the port
//! at a time (`Equiv/Sim.lean`). The other templates run the C side
//! through the simplifier, which goes over what is left of the function
//! after every step; these keep the rest as it is, so they take functions
//! with many steps, a call only one side makes, or a loop inside a loop.
//!
//! Each template is a tactic of a module under `equiv/Equiv` that has a
//! step for each operation of the C side, in order. So a template takes
//! the functions whose arguments pass as it says and whose C side does
//! that list of operations ([`ops`]); the locals' names, the constants and
//! the functions called may be any. A function called is a step by its
//! theorem.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::{Row, Scripted, Sides, cache, loops, sha256};
use crate::equiv::blocks::with_block;
use crate::equiv::calls::{self, Summary};
use crate::equiv::cstr_views;
use crate::equiv::lean::Def;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;

/// The module of the templates that look for the parts of a path in
/// place.
pub(super) const PATHS: &str = "Equiv.SimCStr";

/// The module of the template that decodes a string character by
/// character.
pub(super) const UTF8: &str = "Equiv.SimUtf8";

/// A template: the functions it takes, and how its tactic is called.
struct Template {
    module: &'static str,
    /// How the function's arguments pass, in order.
    passed: &'static [Passed],
    /// What the C side does, a word for each operation ([`ops`]).
    ops: &'static str,
    /// The end of the script, after the callees' theorems; none where the
    /// port or a callee does not fit.
    tactic: fn(&Site<'_>) -> Option<String>,
}

const TEMPLATES: [Template; 4] = [
    Template {
        module: PATHS,
        passed: &[Passed::Bstr],
        ops: "Mem.alloca Mem.alloca do Mem.storeAgg Mem.undefine Mem.loadAgg call Mem.store \
              Mem.load if< Mem.loadAgg return Mem.loadAgg Mem.load SInt.add Ptr.add Mem.load call \
              return Mem.popFrame pure",
        tactic: after_last,
    },
    Template {
        module: PATHS,
        passed: &[Passed::CStr],
        ops: "let call call Agg.get return",
        tactic: start_of,
    },
    Template {
        module: PATHS,
        passed: &[Passed::CStr],
        ops: "Mem.alloca do let Mem.store call Ptr.diff Ptr.add Mem.store Ptr.add Mem.load if== \
              call return Mem.loadAgg return Mem.popFrame pure",
        tactic: measured,
    },
    Template {
        module: UTF8,
        passed: &[Passed::Bstr],
        ops: "Mem.alloca do Mem.storeAgg loop Ptr.add Mem.load break-if!= Mem.loadAgg call if< \
              Mem.load Ptr.add Mem.load let call let let if> Ptr.add Mem.load set< if let loop \
              break-if< let once Ptr.add Mem.load if≥ Ptr.add Mem.load return Mem.load Ptr.add \
              Mem.load let if!= set break break-if let SInt.add set return return Mem.popFrame \
              pure",
        tactic: validated,
    },
];

/// What a template's tactic is called with.
struct Site<'a> {
    /// The names of the function's parameters.
    params: Vec<&'a str>,
    /// The theorems of the functions it calls, in the order of their
    /// first call.
    callees: &'a [Summary],
    /// The port's function.
    rust: &'a str,
    r_defs: &'a BTreeMap<String, Def>,
}

impl Site<'_> {
    /// The hypothesis of the `i`th callee's theorem.
    fn callee(&self, i: usize) -> Option<String> {
        self.callees.get(i).map(|h| format!("h_{}", h.name))
    }

    fn param(&self, i: usize) -> Option<&str> {
        self.params.get(i).copied()
    }

    /// The crate of the port's function.
    fn root(&self) -> &str {
        self.rust.split('.').next().unwrap_or(self.rust)
    }

    /// The functions and constants of the port that the definition `name`
    /// names, by their full names.
    fn names(&self, name: &str) -> BTreeSet<String> {
        let Some(d) = self.r_defs.get(name) else {
            return BTreeSet::new();
        };
        d.body
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
            .map(|w| format!("{}.{w}", self.root()))
            .filter(|n| self.r_defs.contains_key(n))
            .collect()
    }
}

/// The end of a `bstr` after the last of a byte: the first callee finds
/// the byte, the second cuts the string there.
fn after_last(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    Some(format!(
        "sim_after_last h_{p} s_{p} find {} cut {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// Where the view starts that a callee takes on from the `bstr` of a C
/// string argument.
fn start_of(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    Some(format!(
        "sim_start_of h_{p} view {} tail {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// The bytes of a C string before the pointer a callee returns into it, or
/// a literal where there are none: the port's literal is a constant of its
/// own.
fn measured(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let names = s.names(s.rust);
    let mut literals = names.iter().filter(|n| {
        s.r_defs
            .get(*n)
            .is_some_and(|d| d.params.is_empty() && d.ret.starts_with("Array Std.U8 "))
    });
    let (Some(literal), None) = (literals.next(), literals.next()) else {
        return None;
    };
    Some(format!(
        "sim_measured h_{p} s_{p} h_{p}_short tail {} view {} port {} literal {literal}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// A string decoded character by character, and its end looked at once
/// more where that fails: the port has the loop for that in a function of
/// its own.
fn validated(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let names = s.names(&r_loop);
    let mut cutoffs = names
        .iter()
        .filter(|n| **n != s.rust)
        .map(|n| format!("{n}_loop"))
        .filter(|n| s.r_defs.contains_key(n));
    let (Some(cutoff), None) = (cutoffs.next(), cutoffs.next()) else {
        return None;
    };
    Some(format!(
        "sim_validate h_{p} s_{p} decode {} length {} port {r_loop} cutoff {cutoff}",
        s.callee(0)?,
        s.callee(1)?
    ))
}

impl Sides {
    /// The script of the first template that takes `c_def`, with the
    /// theorems of the functions it calls, each stated with where the view
    /// it returns lies. None where no template does.
    pub(super) fn sim_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, Passed)],
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if row.adjacency || !reach.axioms.is_empty() {
            return None;
        }
        let t = template(c_def, passed)?;
        let summaries = self.summaries(c_def);
        calls::all_have_theorems(c_def, &summaries, &self.c_defs, None).ok()?;
        let statics = self.statics(c_def);
        let script = script(t, rust, passed, &summaries, &statics, &self.r_defs)?;
        let mut s = Scripted::of(script, &summaries);
        s.folded.extend(statics);
        s.imports.insert(t.module.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }

    /// The texts of the templates' modules that `imports` names, each with
    /// those of the library's modules it builds on, in the theorem's
    /// sources.
    pub(super) fn add_sim_modules(&self, imports: &BTreeSet<String>, sources: &mut String) {
        let (dir, lib) = self.project.library();
        for module in [PATHS, UTF8].iter().filter(|m| imports.contains(**m)) {
            let files = cache::imported(&dir, lib, &[(*module).to_owned()]).unwrap_or_default();
            for file in files {
                let text = crate::fsx::read_to_string(&file).unwrap_or_default();
                *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
            }
        }
    }
}

/// The template that takes `c`, whose parameters pass as `passed`.
fn template(c: &Def, passed: &[(String, Passed)]) -> Option<&'static Template> {
    let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
    let ops = ops(&c.body);
    TEMPLATES
        .iter()
        .find(|t| t.passed == kinds.as_slice() && t.ops.split_whitespace().eq(ops.iter()))
}

/// The script of the template `t`: the callees' theorems, the string
/// literals of both sides, and the tactic.
fn script(
    t: &Template,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    statics: &[String],
    r_defs: &BTreeMap<String, Def>,
) -> Option<String> {
    let site = Site {
        params: passed.iter().map(|(n, _)| n.as_str()).collect(),
        callees: summaries,
        rust,
        r_defs,
    };
    let tactic = (t.tactic)(&site)?;
    let mut out = String::new();
    for h in summaries {
        let have = with_block(h).have(passed);
        for (i, l) in have.lines().enumerate() {
            // The theorem's own line; those under it are its proof.
            let line = (i == 0).then(|| cstr_views::tail_in_have(l)).flatten();
            out.push_str(line.as_deref().unwrap_or(l));
            out.push('\n');
        }
    }
    if !statics.is_empty() {
        let _ = writeln!(out, "static_strings [{}, {rust}]", statics.join(", "));
    }
    out.push_str(&tactic);
    Some(out)
}

/// The operations of the C side's `body` in order, a word for each: the
/// name of an operation of the runtime, `call` for a call of an emitted
/// function, `let` and `set` for a variable made and set, `if` with the
/// comparison it makes, and the loops and jumps by their own names. An
/// `if` that only leaves the loop is `break-if`.
fn ops(body: &str) -> Vec<String> {
    body.lines().map(str::trim).filter_map(op).collect()
}

/// The comparisons of a condition, the longer spellings first.
const COMPARISONS: [&str; 6] = ["==", "!=", "≤", "≥", "<", ">"];

/// `word` with the comparison the condition or value `e` makes, if any.
fn compared(word: &str, e: &str) -> String {
    let found = COMPARISONS.iter().find(|c| e.contains(&format!(" {c} ")));
    format!("{word}{}", found.unwrap_or(&""))
}

/// The operation of one line of a body ([`ops`]); none for a line that
/// only closes a block.
fn op(line: &str) -> Option<String> {
    if line.is_empty() || line.starts_with(": M ") {
        return None;
    }
    if line == loops::FUEL_LOOP {
        return Some("loop".to_owned());
    }
    if line == "for _ in Once.mk do" {
        return Some("once".to_owned());
    }
    if let Some(cond) = line.strip_prefix("if ") {
        let word = if cond.ends_with(" then break") {
            "break-if"
        } else {
            "if"
        };
        return Some(compared(word, cond));
    }
    if let Some((_, value)) = line.split_once(" ← ") {
        return Some(value_op(value));
    }
    if line.starts_with("let ") {
        return Some("let".to_owned());
    }
    if let Some((_, value)) = line.split_once(" := ") {
        return Some(compared("set", value));
    }
    Some(value_op(line))
}

/// The operation at the head of `e`.
fn value_op(e: &str) -> String {
    if e.split_whitespace()
        .any(|w| w.trim_end_matches(')') == "fuel")
    {
        return "call".to_owned();
    }
    let head = e.split_whitespace().next().unwrap_or(e);
    head.trim_start_matches('(').to_owned()
}

#[cfg(test)]
#[path = "sims_tests.rs"]
mod tests;
