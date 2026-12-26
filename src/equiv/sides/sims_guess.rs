//! The step template of a function that names what a text is written in,
//! and logs which answer it took (`misc/`'s `mp_charset_guess`): a cascade
//! of tests in which the first that holds gives the answer
//! (`Equiv/SimGuess.lean`). The port finds the answer in one function and
//! logs in another ([`crate::equiv::logged`]). The check of the text can be
//! a function of the other selection, or of this one.
//!
//! The string a callee looks up in static tables (`ms_bom_guess`) is in the
//! memory of the call by its own theorem, and so could be a local of the
//! caller's. The template takes what the callee does itself, by the theorem
//! of the function that it tests with, and states that the string is in
//! the memory before the caller's locals.

use super::Site;
use crate::equiv::calls::{self, Summary};
use crate::equiv::lean::Def;
use crate::equiv::logged;
use crate::equiv::shape::Passed;
use crate::equiv::sides::Sides;
use crate::equiv::sides::short_name;

/// The module of the template's tactic.
pub(crate) const MODULE: &str = "Equiv.SimGuess";

/// The cascade: the name's first byte, a callee's string, a check of the
/// text, a flag, and the name compared with a literal.
const OPS: &str = "Mem.alloca do let let Mem.storeAgg let let Ptr.add Mem.load if== \
    Ptr.add Ext.mp_msg.call Ptr.add return Mem.loadAgg call let if!= Ext.mp_msg.call return \
    Mem.loadAgg CHECK let if!= Libc.strcmp let if!= call set if \
    Ext.mp_msg.call return let Ext.strcasecmp.call if== if!= Ext.mp_msg.call let set else set \
    Ext.mp_msg.call return Mem.popFrame pure";

/// The check of the text, for `CHECK`: a function of this selection, or of
/// the other.
const CHECKS: [&str; 2] = ["call", "Ext.bstr_validate_utf8.call"];

/// Whether the template takes a C side whose parameters pass as `passed`
/// and that does `ops`.
pub(super) fn takes(passed: &[Passed], ops: &[String]) -> bool {
    let kinds = [
        Passed::Dropped,
        Passed::Dropped,
        Passed::Bstr,
        Passed::CStr,
        Passed::Scalar,
    ];
    let is = |check: &str| {
        let words = OPS.split_whitespace();
        words
            .map(|w| if w == "CHECK" { check } else { w })
            .eq(ops.iter())
    };
    passed == kinds && CHECKS.into_iter().any(is)
}

/// A lookup in static tables: the first of `n` keys that the argument
/// starts with, by a callee, gives the value at its place, and none NULL.
const FIRST: &str = "Mem.alloca do Mem.storeAgg let loop break-if< once Mem.loadAgg Ptr.add \
    Mem.load call if Ptr.add Mem.load return let SInt.add set return Mem.popFrame pure";

/// The literals the C side names, in the order it makes them.
const TEXTS: usize = 8;

/// What the template uses besides the callees' theorems.
pub(super) struct Guess {
    /// The theorem of the function [`FIRST`] tests with.
    pub(super) test: Summary,
    /// The facts of the tables [`FIRST`] reads, and the tactic that states
    /// what it does, up to the caller's argument.
    pub(super) tables: String,
    pub(super) first: String,
    /// The theorem of the check, where it is a function of the other
    /// selection.
    pub(super) valid: Option<Summary>,
}

impl Guess {
    /// The theorems that the script states and the callees' list has not.
    pub(super) fn steps(&self) -> impl Iterator<Item = Summary> + use<> {
        [Some(self.test.clone()), self.valid.clone()]
            .into_iter()
            .flatten()
    }
}

impl Sides {
    /// What [`guess`] needs of `c_def`'s callees and literals, where they
    /// are as it says. `emitted` are the functions of the other selection
    /// that the C side calls.
    pub(super) fn guess(&self, c_def: &Def, emitted: &[String]) -> Option<Guess> {
        let callees = calls::callees(c_def, &self.c_defs);
        let first = self.c_defs.get(callees.first()?)?;
        if !super::ops(&first.body).iter().eq(FIRST.split_whitespace()) {
            return None;
        }
        let rust = self.pair(self.emitted.get(&first.name)?).0.rust?;
        let mut tables = self.globals(first, &rust).ok()?;
        tables.sort_by_key(|g| first.body.find(&format!("Statics.{}", short_name(&g.c))));
        let [keys, values] = tables.as_slice() else {
            return None;
        };
        let n = keys
            .fact
            .strip_prefix(&format!("Equiv.StrTable m {} ", keys.c))?
            .split_whitespace()
            .next()?;
        let [test] = <[String; 1]>::try_from(calls::callees(first, &self.c_defs)).ok()?;
        let test = self.summary(&test, false)?;
        let valid = match emitted {
            [] => None,
            [valid] => Some(self.linked_summary(valid)?),
            _ => return None,
        };
        if !self.r_defs.contains_key(&format!("{rust}_loop")) {
            return None;
        }
        Some(Guess {
            first: format!(
                "fun {} port {rust} loop {rust}_loop length {n} keys h_{} values h_{} test h_{}",
                first.name,
                short_name(&keys.c),
                short_name(&values.c),
                test.name
            ),
            tables: keys.have() + &values.have(),
            test,
            valid,
        })
    }
}

/// The cascade's script. The first callee's own theorem has no use here.
pub(super) fn guess(s: &Site<'_>) -> Option<String> {
    let g = s.guess.as_ref()?;
    let (text, name, flags) = (s.param(2)?, s.param(3)?, s.param(4)?);
    let inner = format!("{}.{}", s.root(), logged::answer(s.r_defs.get(s.rust)?)?);
    // The check is the last but one callee, where it is one.
    let own = usize::from(g.valid.is_none());
    let valid = match &g.valid {
        Some(h) => format!("h_{}", h.name),
        None => s.callee(1)?,
    };
    let first = format!("h_{}_first", s.callees.first()?.name);
    let names = s.names(&inner);
    let words = names.iter().filter(|n| {
        s.r_defs
            .get(*n)
            .is_some_and(|d| d.params.is_empty() && d.ret.starts_with("Array Std.U8 "))
    });
    let words: Vec<&str> = words.map(String::as_str).collect();
    let mut logs: Vec<&Def> = s
        .names(s.rust)
        .iter()
        .filter_map(|n| s.r_defs.get(n))
        .filter(|d| d.body.contains(".mp_msg "))
        .collect();
    logs.sort_by_key(|d| d.params.len());
    let ([_, _], [none, one]) = (words.as_slice(), logs.as_slice()) else {
        return None;
    };
    let (msg, _) = s.host.iter().find(|(_, of)| of == "Equiv.Host.mpMsg")?;
    let (case, _) = s
        .contracts
        .iter()
        .find(|(_, f)| f.ends_with(".strcasecmp"))?;
    if s.texts.len() != TEXTS {
        return None;
    }
    Some(format!(
        "{}{}static_first {first} of {text} s_{text} {}\nsim_guess text h_{text} {text} s_{text} \
         name h_{name} s_{name} flags {flags} {} first {first} utf8 {} valid {valid} port {} inner \
         {inner} content {} get {} compare {} names {} one {} none {} log {msg} case {case} \
         texts {}",
        s.text_facts(),
        g.tables,
        g.first,
        s.constant(&inner, "Std.I32")?,
        s.callee(1 + own)?,
        s.rust,
        s.named(&inner, "bstr0")?,
        s.named(&inner, "cstr_at")?,
        s.named(s.rust, "strcmp")?,
        words.join(" "),
        one.name,
        none.name,
        used(s)?
    ))
}

/// The hypotheses of the C side's literals in the order its body first uses
/// them. Their names tell no order: a literal another file has too is made
/// with that file's.
fn used(s: &Site<'_>) -> Option<String> {
    let body = &s.c_def.body;
    let mut at: Vec<(usize, String)> = Vec::new();
    for (name, _) in s.texts {
        let short = short_name(name);
        let (i, _) = body
            .match_indices(short)
            .find(|(i, _)| !body[i + short.len()..].starts_with(|c: char| c.is_ascii_digit()))?;
        at.push((i, format!("h_{short}")));
    }
    at.sort();
    let names: Vec<String> = at.into_iter().map(|(_, n)| n).collect();
    Some(names.join(" "))
}
