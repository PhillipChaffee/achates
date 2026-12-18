//! The theorem of a callee as a step of its caller, and the loop tier's
//! scripts for the functions whose work is such steps.
//!
//! A C function a caller calls stays folded on both sides when it has a
//! theorem of its own: the caller's script states that theorem again
//! (`have h_<name> ..`), proves it there by the callee's own tactic, and
//! `call_step` uses it where the call comes. What the callee does to
//! memory is then known only as `Unchanged`, so a loop around such calls
//! has an invariant that says `Unchanged` from the memory at the loop's
//! start, in normal form, and not which memory it is.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::blocks::with_block;
use crate::equiv::lean::Def;
use crate::equiv::loops::{self, Alloca, block, bstr_local, cut, has, rust_loop, short};
use crate::equiv::shape::Passed;

/// The theorem of a C function the caller calls, for use as a step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Summary {
    /// The theorem's name, which is the C function's.
    pub(crate) name: String,
    /// The binders of the statement, as the generator writes them.
    pub(crate) binders: String,
    /// The statement after the binders.
    pub(crate) statement: String,
    /// The tactic that proves it, one step to the line.
    pub(crate) tactic: String,
    /// The definitions the callee's own proof unfolds.
    pub(crate) unfold: Vec<String>,
    /// The Rust function.
    pub(crate) rust: String,
    /// Modules of other selections' proofs the tactic uses.
    pub(crate) imports: Vec<String>,
    /// Its proof merges the branches (`equiv_tier2m`): unfolded in a
    /// caller, it would cost the caller as much. For a theorem proved by
    /// another selection's theorem of the same function, that theorem's
    /// proof.
    pub(crate) merged: bool,
    /// Where `tactic` applies another selection's theorem of the same
    /// function: the tactic that proves this theorem stated again with
    /// more facts than that theorem has (`blocks::with_block`), by that
    /// theorem's own script.
    pub(crate) restated: Option<String>,
}

impl Summary {
    /// Reads the binders and the statement out of a generated theorem
    /// whose proof is `TACTIC`.
    pub(crate) fn of(
        name: &str,
        text: &str,
        tactic: String,
        unfold: Vec<String>,
        rust: &str,
    ) -> Option<Self> {
        let after = text.split_once(&format!("theorem {name} "))?.1;
        let (binders, after) = after.split_once(" :\n")?;
        let (statement, _) = after.split_once(" := by\n")?;
        Some(Self {
            name: name.to_owned(),
            binders: explicit_instances(super::world::shared_world(binders.trim())),
            statement: statement.split_whitespace().collect::<Vec<_>>().join(" "),
            merged: tactic.starts_with("equiv_tier2m "),
            tactic,
            unfold,
            rust: rust.to_owned(),
            imports: Vec::new(),
            restated: None,
        })
    }

    /// The theorem as a hypothesis `h_<name>` of the caller's script,
    /// proved where it is stated, without the caller's hypotheses about
    /// its own arguments (`passed`) in the way.
    pub(crate) fn have(&self, passed: &[(String, Passed)]) -> String {
        let Self {
            name,
            binders,
            statement,
            tactic,
            ..
        } = self;
        let mut s = format!("have h_{name} {binders} : {statement} := by\n");
        // A name the statement binds again already hides the caller's.
        let own: Vec<String> = passed
            .iter()
            .filter(|(_, k)| *k != Passed::Scalar)
            .map(|(n, _)| format!("h_{n}"))
            .filter(|h| !binders.contains(&format!("({h} : ")))
            .collect();
        if !own.is_empty() {
            let _ = writeln!(s, "  clear {}", own.join(" "));
        }
        for l in tactic.lines() {
            let _ = writeln!(s, "  {l}");
        }
        s
    }
}

/// The C functions `c` calls by name that are among `c_defs`, in the
/// order of their first call.
pub(crate) fn callees(c: &Def, c_defs: &BTreeMap<String, Def>) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for n in c.body.lines().flat_map(|l| called(l, c, c_defs)) {
        if !out.contains(n) {
            out.push(n.clone());
        }
    }
    out
}

/// The functions among `c_defs` other than `c` that the line `l` of `c`
/// calls by name (`Misc.Bstr_h.bstr0 fuel tok_v`).
pub(crate) fn called<'a>(l: &str, c: &Def, c_defs: &'a BTreeMap<String, Def>) -> Vec<&'a String> {
    let words: Vec<&str> = l.split_whitespace().collect();
    words
        .windows(2)
        .filter_map(|pair| match pair {
            [w, "fuel"] => Some(w.trim_start_matches('(')),
            _ => None,
        })
        .filter_map(|w| {
            c_defs
                .keys()
                .find(|n| n.as_str() == w || n.ends_with(&format!(".{w}")))
        })
        .filter(|n| **n != c.name)
        .collect()
}

/// Fails unless every function `c` calls has a theorem among `summaries`;
/// `none` is what to say where it calls none, if that is a failure too.
pub(crate) fn all_have_theorems(
    c: &Def,
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
    none: Option<&str>,
) -> Result<(), String> {
    let called = callees(c, c_defs);
    let missing: Vec<&str> = called
        .iter()
        .filter(|n| {
            !summaries
                .iter()
                .any(|s| n.ends_with(&format!(".{}", s.name)))
        })
        .map(String::as_str)
        .collect();
    match none {
        Some(none) if called.is_empty() => Err(none.to_owned()),
        _ if missing.is_empty() => Ok(()),
        _ => Err(format!(
            "no theorem to use as a step for `{}`",
            missing.join("`, `")
        )),
    }
}

/// The memory at the start of a loop in a function whose locals are
/// copies of its `bstr` arguments: the caller's blocks and one block for
/// each, with the bytes `d0`, `d1`, ..
pub(crate) fn start_memory(n: usize) -> String {
    let mut blocks = "m.blocks".to_owned();
    for i in 0..n {
        let b = block(&format!("d{i}"), 8);
        blocks = if i == 0 {
            format!("{blocks}.push {b}")
        } else {
            format!("({blocks}).push {b}")
        };
    }
    format!("{{ m with blocks := {blocks} }}")
}

/// The script of a search by calls (`bstr_find`): the locals are the
/// copies of the `bstr` arguments, never written; an `int` counts from 0
/// by 1 while it is below the first one's length; each pass only calls
/// functions that have theorems (`summaries`) and returns the count where
/// the last call says so; after the loop the result is -1. The Rust loop
/// has the same count, an `i32` from 0, and the same calls.
///
/// The invariant does not name the memory: the calls leave dead blocks
/// behind, so it is `Unchanged` from the memory the loop starts in.
pub(crate) fn count(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let cut = cut(c)?;
    let Some((first, _)) = passed.first() else {
        return Err("a search by calls takes a `bstr`".to_owned());
    };
    if passed.iter().any(|(_, k)| *k != Passed::Bstr) {
        return Err("a search by calls takes only `bstr` arguments".to_owned());
    }
    let copies: Vec<Alloca> = passed
        .iter()
        .map(|(n, _)| Alloca {
            name: format!("{n}_p"),
            size: 16,
            align: 8,
        })
        .collect();
    let kept = passed
        .iter()
        .all(|(n, _)| has(&cut.before, &format!("Mem.storeAgg {n}_p {n} 8")));
    let lines: Vec<&str> = c.body.lines().collect();
    let stores = lines
        .iter()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    if cut.allocas != copies || !kept || stores != passed.len() {
        return Err(
            "the locals are not the copies of the `bstr` arguments, written once".to_owned(),
        );
    }
    let counts = has(&cut.before, ": I32 := (0 : I32)")
        && has(&cut.body, &format!("Ptr.add {first}_p 1 8"))
        && has(&cut.body, "if !(decide ((SInt.toU 64 ")
        && has(&cut.body, "← SInt.add ")
        && has(&lines, "return (SInt.ofInt 32 (-1))");
    if !counts {
        return Err(
            "the loop does not count an `int` from 0 by 1 below the first `bstr`'s length, with \
             -1 after it"
                .to_owned(),
        );
    }
    all_have_theorems(c, summaries, c_defs, Some("the loop calls no function"))?;
    let r_loop = rust_loop(r_defs, rust, passed.len(), "Std.I32")?;
    let starts = r_defs.get(rust).is_some_and(|d| {
        let names: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
        d.body
            .contains(&format!("{} {} 0#i32", short(&r_loop), names.join(" ")))
    });
    let ends = r_defs
        .get(&r_loop)
        .is_some_and(|d| d.body.contains("else ok (-1)#i32"));
    if !starts || !ends {
        return Err(format!(
            "`{rust}` does not start `{r_loop}` on its arguments at 0, or the loop does not end \
             with -1"
        ));
    }
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have(passed));
    }
    s.push_str(&count_rule(first, passed, &r_loop));
    Ok(s)
}

/// The script of a function with no loop of its own whose work is calls
/// of functions that have theorems (`summaries`), one of them with a loop
/// (`bstr_find0`): the steps between the calls are run on the C side
/// alone, and the fuel that suffices is chosen at each call, where the
/// callee's arguments are known.
pub(crate) fn chain(
    c: &Def,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if c.recursive() || c.body.contains("Fuel.mk") {
        return Err("the function has a loop of its own".to_owned());
    }
    all_have_theorems(c, summaries, c_defs, Some("the function calls no function"))?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have(passed));
    }
    for (n, k) in passed {
        match k {
            Passed::Bstr => {
                let _ = writeln!(s, "bstr_cases h_{n}");
            }
            Passed::CStr => {
                let _ = writeln!(s, "cstr_cases h_{n}");
            }
            _ => {}
        }
    }
    s.push_str("ev_run [UNFOLD] 0\nloop_run");
    Ok(s)
}

/// `binders` with each instance binder `[C]` written `(inst_<name> : C)`:
/// the caller's script gives a callee's theorem one argument for each
/// binder in turn (`call_step`), and a local of a class type is an
/// instance all the same.
fn explicit_instances(binders: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    let mut class: Option<String> = None;
    for ch in binders.chars() {
        match (ch, class.as_mut()) {
            (']', Some(c)) => {
                let name = c.rsplit('.').next().unwrap_or(c);
                let _ = write!(out, "(inst_{name} : {c})");
                class = None;
            }
            (_, Some(c)) => c.push(ch),
            ('[', None) if depth == 0 => class = Some(String::new()),
            _ => {
                match ch {
                    '(' => depth += 1,
                    ')' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                out.push(ch);
            }
        }
    }
    out
}

/// The haves of the callees' theorems, what the caller's arguments hold,
/// and the run of the steps: the end of the scripts of [`steps`] and
/// [`contract_steps`].
pub(crate) fn run(
    summaries: &[Summary],
    passed: &[(String, Passed)],
    statics: &[String],
    rust: &str,
) -> String {
    let mut s = String::new();
    for h in summaries {
        s.push_str(&with_block(h).have(passed));
    }
    if !statics.is_empty() {
        let _ = writeln!(s, "static_strings [{}, {rust}]", statics.join(", "));
    }
    s.push_str(&cases(passed));
    let slots = passed
        .iter()
        .any(|(_, k)| matches!(k, Passed::BstrRef | Passed::BstrOut));
    if slots {
        s.push_str("other_facts\n");
    }
    // A `bstr` through a pointer (`Equiv/BstrRef.lean`), or a callee's
    // result that may be `(bstr){0}` (`Equiv/NullView.lean`): their run and
    // their leaves.
    if slots || s.contains("Equiv.SameBlockOrNull") {
        s.push_str("ev_run [UNFOLD] 0\nslot_run\n");
        s.push_str(SLOT_LEAVES);
    } else {
        s.push_str("ev_run [UNFOLD] 0\ncalls_run");
    }
    s
}

/// What the caller's arguments hold, one line each: the views, the C
/// strings and the `bstr`s through pointers taken apart.
fn cases(passed: &[(String, Passed)]) -> String {
    let mut s = String::new();
    for (n, k) in passed {
        let cases = match k {
            Passed::Bstr => "bstr_cases",
            Passed::CStr => "cstr_cases",
            Passed::BstrRef => "bstr_in_cases",
            Passed::BstrOut => "slot_cases",
            Passed::Scalar
            | Passed::Struct
            | Passed::Buffer
            | Passed::Parent
            | Passed::Cursor
            | Passed::TaBstr => continue,
        };
        let _ = writeln!(s, "{cases} h_{n}");
    }
    s
}

/// The script of a function that scans its `bstr` argument by a count
/// of its own (`bstrspn`'s loop, [`loops::scan_rule`]) and then calls
/// functions that have theorems (`summaries`), one of them with a loop,
/// and gives back `bstr`s through pointers (`bstr_split`). The scan runs
/// under the fuel bound (`ev_loop`), so that the fuel is chosen at the
/// callee with a loop, as in [`run`]; a store into one of the caller's
/// blocks moves below its locals (`pushed_lt_facts`), so that the leaf
/// finds the caller's memory with the stores.
pub(crate) fn scan_steps(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if !passed.iter().any(|(_, k)| *k == Passed::BstrOut) {
        return Err("the scan gives back no `bstr` through a pointer".to_owned());
    }
    all_have_theorems(c, summaries, c_defs, Some("the function calls no function"))?;
    let rule = loops::scan_rule(c, rust, passed, r_defs)?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&with_block(h).have(passed));
    }
    s.push_str(&cases(passed));
    let _ = write!(
        s,
        "other_facts\npushed_lt_facts\nev_intro [UNFOLD]\nev_steps\n{rule}\n\
         repeat' (ev_steps; first | ev_call 0 | ev_split | ((repeat call_facts); store_under) | \
         fail \"no step\")\n\
         all_goals try (refine ⟨0, fun fuel hfuel => ?_⟩)\nslot_run\n{SLOT_LEAVES}"
    );
    Ok(s)
}

/// The functions `c` calls, each of which has a theorem in `summaries`;
/// or why one cannot be a step.
fn stepped(
    c: &Def,
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
) -> Result<Vec<String>, String> {
    if c.recursive() || c.body.contains("Fuel.mk") {
        return Err("the function has a loop of its own".to_owned());
    }
    let called = callees(c, c_defs);
    let missing: Vec<&str> = called
        .iter()
        .filter(|n| {
            !summaries
                .iter()
                .any(|s| n.ends_with(&format!(".{}", s.name)))
        })
        .map(String::as_str)
        .collect();
    if !missing.is_empty() {
        return Err(format!(
            "no theorem to use as a step for `{}`",
            missing.join("`, `")
        ));
    }
    Ok(called)
}

/// The leaves of the slot run ([`run`]).
const SLOT_LEAVES: &str = "all_goals first | slot_leaf | loop_leaf";

/// The script of a function without a loop that calls a callee taken as
/// a parameter, with a contract that the caller's theorem assumes (the
/// hypotheses `contracts`, each with the definition of its contract):
/// each contract unfolded into the hypothesis `call_step` takes, the
/// theorems of the functions it calls as steps, as in [`steps`], and the
/// fuel the contracts' calls leave open (`contract_fuel`). `statics` are
/// the C string literals the function passes, as in [`steps`].
pub(crate) fn contract_steps(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    statics: &[String],
    contracts: &[(String, String)],
    c_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    stepped(c, summaries, c_defs)?;
    let mut s = String::new();
    for (h, contract) in contracts {
        let name = h.trim_start_matches("contract_");
        let _ = writeln!(s, "have h_{name} := {h}\nunfold {contract} at h_{name}");
    }
    s.push_str(&run(summaries, passed, statics, rust));
    // A leaf of the slot run is closed by its rules; the fuel a contract's
    // call leaves among the leaves is any.
    if s.ends_with(SLOT_LEAVES) {
        s.push_str(" | contract_fuel");
    }
    s.push_str("\ncontract_fuel");
    Ok(s)
}

/// The script of a function without a loop, on either side or in a
/// callee, whose work is calls of functions that have theorems
/// (`summaries`), where unfolding the callees is not the way: one of them
/// takes the tier with branches merged (`bstr_strip_linebreaks` calls
/// `bstr_splice`). The callees stay folded and their theorems are the
/// steps; `statics` are the C string literals the function passes, which
/// `static_strings` relates to the literals of `rust`. A `bstr` a callee
/// returned may be stored in a local and returned.
pub(crate) fn steps(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    statics: &[String],
    c_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if stepped(c, summaries, c_defs)?.is_empty() {
        return Err("the function calls no function".to_owned());
    }
    // A `bstr` through a pointer has no other template.
    let slots = passed
        .iter()
        .any(|(_, k)| matches!(k, Passed::BstrRef | Passed::BstrOut));
    if !slots && !summaries.iter().any(|h| h.merged) {
        return Err("no callee takes the tier with branches merged".to_owned());
    }
    Ok(run(summaries, passed, statics, rust))
}

/// A Rust search whose result is below the length of its first argument:
/// the functions from the one called down to the one that starts the
/// loop, and the loop.
struct Below {
    chain: Vec<String>,
    r_loop: String,
}

/// Whether `rust` is such a search: it takes two byte slices and its last
/// step, or that of the function it ends by calling on the same first
/// argument, starts a loop at 0 that counts an `i32` by 1 while it is
/// below the first slice's length and returns the count or -1.
fn below(rust: &str, r_defs: &BTreeMap<String, Def>) -> Option<Below> {
    let mut chain = Vec::new();
    let mut cur = rust.to_owned();
    for _ in 0..4 {
        let d = r_defs.get(&cur)?;
        if d.params.len() != 2 || d.params.iter().any(|(_, t)| t != "Slice Std.U8") {
            return None;
        }
        chain.push(cur.clone());
        if let Ok(r_loop) = rust_loop(r_defs, &cur, 2, "Std.I32") {
            let names: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
            let starts = d
                .body
                .contains(&format!("{} {} 0#i32", short(&r_loop), names.join(" ")));
            let ld = r_defs.get(&r_loop)?;
            let i = &ld.params.last()?.0;
            let counts = [
                format!("lift (IScalar.hcast .Usize {i})"),
                format!("then ok {i}"),
                format!("← {i} + 1#i32"),
                "else ok (-1)#i32".to_owned(),
            ]
            .iter()
            .all(|what| ld.body.contains(what));
            return (starts && counts).then_some(Below { chain, r_loop });
        }
        let first = &d.params.first()?.0;
        let last = d
            .body
            .lines()
            .rev()
            .map(str::trim)
            .find(|l| !l.is_empty())?;
        let mut words = last.split_whitespace();
        let (f, a) = (words.next()?, words.next()?);
        if a != first {
            return None;
        }
        cur = r_defs.keys().find(|n| short(n) == f)?.clone();
    }
    None
}

/// The byte-slice literal a Rust body binds with
/// `let <name> ← lift (Array.to_slice (Array.make ..))`: the name and the
/// literal as a Lean term.
fn slice_literal(body: &str) -> Option<(String, String)> {
    let line = body
        .lines()
        .find(|l| l.contains("← lift (Array.to_slice (Array.make "))?;
    let (head, lit) = line.trim().split_once(" ← lift (")?;
    let name = head.strip_prefix("let ")?;
    let lit = lit.strip_suffix(')')?;
    let lit = lit
        .replace("Array.to_slice", "Aeneas.Std.Array.to_slice")
        .replace("Array.make", "Aeneas.Std.Array.make");
    Some((name.to_owned(), lit))
}

/// The search a scan starts with, as the C side calls it on a `bstr` and
/// a static string, an `int` result: the name written and the static
/// object.
fn search_call<'a>(before: &[&'a str]) -> Option<(&'a str, &'a str)> {
    let line = before
        .iter()
        .find(|l| l.contains(" fuel ") && l.contains("Statics.") && l.contains(": I32 ←"))?;
    let words: Vec<&str> = line.split_whitespace().collect();
    let at = words.iter().position(|w| *w == "fuel")?;
    let object = *words.last()?;
    (at > 0 && words.len() == at + 3 && object.starts_with("Statics."))
        .then(|| (*words.get(at - 1).unwrap_or(&""), object))
}

/// The script of a scan below a search's result (`mp_is_url`): the one
/// local is the copy of the `bstr` argument; a function with a theorem
/// searches it for a static string; unless the result is below 1, an
/// `int` counts from 0 by 1 while it is below the result, each pass reads
/// the byte at the count and calls functions that have theorems, and
/// returns false where they say so; after the loop the result is true.
/// The Rust side makes the string a literal and has the same loop.
///
/// The bytes the loop reads are the argument's only if the search's
/// result is below its length. The callee's theorem does not say so; the
/// script proves it of the Rust search (`below`), from its definition.
///
/// Gives the script and the static object, which stays folded.
pub(crate) fn scan(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<(String, String), String> {
    let cut = cut(c)?;
    let [(p, Passed::Bstr)] = passed else {
        return Err("a scan below a search's result takes one `bstr`".to_owned());
    };
    let copy = Alloca {
        name: format!("{p}_p"),
        size: 16,
        align: 8,
    };
    let lines: Vec<&str> = c.body.lines().collect();
    let stores = lines
        .iter()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    if cut.allocas != [copy]
        || !has(&cut.before, &format!("Mem.storeAgg {p}_p {p} 8"))
        || stores != 1
    {
        return Err("the local is not the copy of the `bstr` argument, written once".to_owned());
    }
    let Some((written, object)) = search_call(&cut.before) else {
        return Err("no search of the `bstr` for a static string before the loop".to_owned());
    };
    let callee = summaries
        .iter()
        .find(|h| written == h.name || written.ends_with(&format!(".{}", h.name)));
    let object = c_defs.keys().find(|n| n.ends_with(&format!(".{object}")));
    let (Some(callee), Some(object)) = (callee, object) else {
        return Err(format!("no theorem to use as a step for `{written}`"));
    };
    let scans = has(&cut.before, "< (1 : I32))) then")
        && has(&cut.before, "return ((0 : I32) != 0)")
        && has(&cut.before, ": I32 := (0 : I32)")
        && has(&cut.body, "then break")
        && has(&cut.body, &format!("Mem.load Ptr {p}_p"))
        && has(&cut.body, "(SInt.toInt ")
        && has(&cut.body, "Mem.load U8 ")
        && has(&cut.body, "← SInt.add ")
        && has(&lines, "return ((1 : I32) != 0)");
    if !scans {
        return Err(
            "the loop does not read the byte at an `int` that counts from 0 by 1 below the              search's result, with false below 1 and true after it"
                .to_owned(),
        );
    }
    all_have_theorems(c, summaries, c_defs, None)?;
    let (r_loop, literal) = scan_rust(rust, &callee.rust, r_defs)?;
    let Some(found) = below(&callee.rust, r_defs) else {
        return Err(format!(
            "`{}` is not a search whose result is below the length",
            callee.rust
        ));
    };
    let mut script = String::new();
    for h in summaries {
        script.push_str(&h.have(passed));
    }
    script.push_str(&below_haves(&callee.rust, &found));
    let _ = writeln!(
        script,
        "have h_literal : Equiv.IsCStr m {object} ({literal}) := by\n  static_region h_statics"
    );
    script.push_str(&scan_rule(p, &callee.name, &r_loop));
    Ok((script, object.clone()))
}

/// The Rust side of [`scan`]: `rust` makes a byte-slice literal, calls
/// the search `callee` on its argument and the literal, returns false if
/// the result is below 1 and else starts its loop at 0 with the result;
/// the loop ends with true. Gives the loop and the literal.
fn scan_rust(
    rust: &str,
    callee: &str,
    r_defs: &BTreeMap<String, Def>,
) -> Result<(String, String), String> {
    let r_loop = format!("{rust}_loop");
    let types = |d: &Def| -> Vec<String> { d.params.iter().map(|(_, t)| t.clone()).collect() };
    let (Some(r), Some(ld)) = (r_defs.get(rust), r_defs.get(&r_loop)) else {
        return Err(format!("the Rust side has no `{r_loop}`"));
    };
    let literal = slice_literal(&r.body);
    let arg = r.params.first().map(|(n, _)| n.as_str());
    let (Some((s, literal)), Some(arg)) = (literal, arg) else {
        return Err(format!("`{rust}` makes no byte-slice literal"));
    };
    let top = r
        .body
        .lines()
        .find_map(|l| {
            l.trim()
                .strip_suffix(&format!(" ← {} {arg} {s}", short(callee)))
        })
        .and_then(|l| l.strip_prefix("let "));
    let same = top.is_some_and(|top| {
        r.body.contains(&format!("if {top} < 1#i32"))
            && r.body.contains("then ok false")
            && r.body
                .contains(&format!("else {} {arg} {top} 0#i32", short(&r_loop)))
    }) && types(ld) == ["Slice Std.U8", "Std.I32", "Std.I32"]
        && ld.body.contains("else ok true");
    if !same {
        return Err(format!(
            "`{rust}` does not search for the literal and start `{r_loop}` at 0 below the result"
        ));
    }
    Ok((r_loop, literal))
}

/// The fact that the Rust search `rust` returns less than its first
/// argument's length: of its loop, then of the function.
fn below_haves(rust: &str, found: &Below) -> String {
    let Below { chain, r_loop } = found;
    let slices = "(s n : Aeneas.Std.Slice Aeneas.Std.U8)";
    format!(
        "have h_count {slices} : ∀ (i : Aeneas.Std.I32), 0 ≤ i.val → ∀ p, {r_loop} s n i = .ok p \
         → p.val < s.val.length := by\n  \
         rust_count_below (rf := fun i => {r_loop} s n i) (len := s.val.length) (eq := \
         {r_loop}.eq_1)\n\
         have h_below {slices} (p : Aeneas.Std.I32) (h : {rust} s n = .ok p) : p.val < \
         s.val.length := by\n  \
         rust_last_call h [{}]\n  \
         exact h_count _ _ _ (by decide) _ h\n",
        chain.join(", ")
    )
}

/// The script of [`scan`] after the facts it needs: up to the loop, and
/// the loop rule with its invariant.
fn scan_rule(p: &str, callee: &str, r_loop: &str) -> String {
    let len = format!("s_{p}.val.length");
    let state = "(b : Option Bool × Achates.I32) m'";
    let start = format!("Equiv.Unchanged {} m'", start_memory(1));
    let local = bstr_local("d0", p, &format!("h_{p}_o"), &len);
    format!(
        "bstr_cases h_{p}\n\
         ev_run [UNFOLD] ({len} + 1)\n\
         have h_top := h_below _ _ _ (by assumption)\n\
         loop_run\n\
         rust_i32 r_{callee} as top\n\
         loop_rule (rf := fun (i : Aeneas.Std.I32) => {r_loop} s_{p} top i)\n  \
         (inv := fun {state} (i : Aeneas.Std.I32) => ∃ d0, {start} ∧ d0.size = 16 ∧ {local} ∧ \
         b = (none, Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ top.val)\n  \
         (post := fun {state} (y : Bool) => ∃ (d0 : Array Achates.MByte) (r : Option Bool) \
         (i : Aeneas.Std.I32), {start} ∧ b = (r, Equiv.Loop.cI32 i) ∧ \
         (r = some y ∨ (r = none ∧ y = true)))\n  \
         (measure := fun i => (top.val - i.val).toNat) (start := 0#i32)\n  \
         (eq := {r_loop}.eq_1) (out := y) [UNFOLD]\n\
         loop_run"
    )
}

/// The script of [`count`] after the callee theorems: the loop rule with
/// its invariant.
fn count_rule(first: &str, passed: &[(String, Passed)], r_loop: &str) -> String {
    let mut s = String::new();
    for (n, _) in passed {
        let _ = writeln!(s, "bstr_cases h_{n}");
    }
    let len = format!("s_{first}.val.length");
    let _ = writeln!(s, "loop_intro [UNFOLD] ({len} + 1)\nloop_run");
    let data: Vec<String> = (0..passed.len()).map(|i| format!("d{i}")).collect();
    let sizes: Vec<String> = data.iter().map(|d| format!("{d}.size = 16")).collect();
    let locals: Vec<String> = passed
        .iter()
        .zip(&data)
        .map(|((n, _), d)| bstr_local(d, n, &format!("h_{n}_o"), &format!("s_{n}.val.length")))
        .collect();
    let slices: Vec<String> = passed.iter().map(|(n, _)| format!("s_{n}")).collect();
    let state = "(b : Option Achates.I32 × Achates.I32) m'";
    let start = format!("Equiv.Unchanged {} m'", start_memory(passed.len()));
    let _ = write!(
        s,
        "loop_rule (rf := fun (i : Aeneas.Std.I32) => {r_loop} {} i)\n  \
         (inv := fun {state} (i : Aeneas.Std.I32) => ∃ {}, {start} ∧ {} ∧ {} ∧ \
         b = (none, Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ {len})\n  \
         (post := fun {state} (y : Aeneas.Std.I32) => ∃ ({} : Array Achates.MByte) \
         (r : Option Achates.I32) (i : Aeneas.Std.I32), {start} ∧ b = (r, Equiv.Loop.cI32 i) ∧ \
         (r = some (Equiv.Loop.cI32 y) ∨ (r = none ∧ y = (-1)#i32)))\n  \
         (measure := fun i => {len} - i.val.toNat) (start := 0#i32)\n  \
         (eq := {r_loop}.eq_1) (out := y) [UNFOLD]\nloop_run",
        slices.join(" "),
        data.join(" "),
        sizes.join(" ∧ "),
        locals.join(" ∧ "),
        data.join(" "),
    );
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const C: &str = include_str!("testdata/calls_c.lean");
    const RUST: &str = include_str!("testdata/calls_rust.lean");
    /// The script the generator wrote for `bstr_find`, which Lean checked
    /// with the theorem of `bstr_splice` taken as given.
    const SCRIPT: &str = include_str!("testdata/calls_script.txt");

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    const BSTR: &str = "Aeneas.Std.Slice Aeneas.Std.U8";

    fn summaries() -> Vec<Summary> {
        let arg = |n: &str| {
            format!("({n} : Achates.Agg) (s_{n} : {BSTR}) (h_{n} : Equiv.IsBstr m {n} s_{n})")
        };
        let text = |name: &str, binders: &str, rel: &str, c: &str, r: &str| {
            format!(
                "/-- doc -/\ntheorem {name} (m : Achates.Mem) {binders} :\n    \
                 Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ {rel})\n      \
                 (fun fuel => {c}) m\n      ({r}) := by\n  TACTIC\n"
            )
        };
        let splice = [
            "Misc.Misc.Bstr_c.bstr_splice".to_owned(),
            "rmpv_misc.bstr.bstr_splice".to_owned(),
        ];
        let starts = [
            "Misc.Misc.Bstr_h.bstr_startswith".to_owned(),
            "rmpv_misc.bstr.bstr_startswith".to_owned(),
            "rmpv_misc.clib.memcmp".to_owned(),
        ];
        let tier2 = |unfold: &[String]| format!("equiv_tier2 [{}]", unfold.join(", "));
        [
            Summary::of(
                "bstr_splice",
                &text(
                    "bstr_splice",
                    &format!("{} (start : Achates.I32) (v_end : Achates.I32)", arg("str")),
                    "Equiv.IsBstr m' r y",
                    "Misc.Misc.Bstr_c.bstr_splice fuel str start v_end",
                    "rmpv_misc.bstr.bstr_splice s_str (Equiv.i32 start) (Equiv.i32 v_end)",
                ),
                tier2(&splice),
                splice.to_vec(),
                "rmpv_misc.bstr.bstr_splice",
            ),
            Summary::of(
                "bstr_startswith",
                &text(
                    "bstr_startswith",
                    &format!("{} {}", arg("str"), arg("v_prefix")),
                    "y = r",
                    "Misc.Misc.Bstr_h.bstr_startswith fuel str v_prefix",
                    "rmpv_misc.bstr.bstr_startswith s_str s_v_prefix",
                ),
                tier2(&starts),
                starts.to_vec(),
                "rmpv_misc.bstr.bstr_startswith",
            ),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    fn script_of(passed: &[(&str, Passed)], hs: &[Summary]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs
            .get("Misc.Misc.Bstr_c.bstr_find")
            .ok_or("no C definition")?;
        count(c, "rmpv_misc.bstr.bstr_find", &passed, hs, &c_defs, &r_defs)
    }

    const TWO: [(&str, Passed); 2] = [("haystack", Passed::Bstr), ("needle", Passed::Bstr)];

    #[test]
    fn a_search_by_calls_gets_the_script_that_was_checked() {
        assert_eq!(
            script_of(&TWO, &summaries()).as_deref(),
            Ok(SCRIPT.trim_end())
        );
    }

    #[test]
    fn a_call_without_a_theorem_has_no_script() {
        let hs = summaries();
        let e = script_of(&TWO, hs.get(1..).unwrap_or_default()).unwrap_err();
        assert!(e.contains("no theorem to use as a step for"), "{e}");
        assert!(e.contains("bstr_splice"), "{e}");
        let e = script_of(&[("haystack", Passed::Bstr)], &hs).unwrap_err();
        assert!(e.contains("not the copies of the `bstr` arguments"), "{e}");
        let e = script_of(&[("haystack", Passed::Bstr), ("needle", Passed::CStr)], &hs);
        assert!(e.unwrap_err().contains("only `bstr` arguments"));
    }

    /// A function without a loop that calls two functions.
    const CHAIN: &str = "namespace Misc.Misc.Bstr_h\n\n\
        def bstr0 (fuel : Nat) (s : Ptr) : M Agg := do\n  pure s\n\n\
        def bstr_find (fuel : Nat) (haystack : Agg) (needle : Agg) : M I32 := do\n  \
        pure (0 : I32)\n\n\
        def bstr_find0 (fuel : Nat) (haystack : Agg) (needle : Ptr) : M I32 := do\n  \
        let t2 : Agg ← Misc.Bstr_h.bstr0 fuel needle\n  \
        let t3 : I32 ← Misc.Bstr_h.bstr_find fuel haystack t2\n  \
        return t3\n\n\
        end Misc.Misc.Bstr_h\n";

    fn chain_of(hs: &[Summary]) -> Result<String, String> {
        let c_defs = defs(CHAIN);
        let c = c_defs
            .get("Misc.Misc.Bstr_h.bstr_find0")
            .ok_or("no C definition")?;
        let passed = [
            ("haystack".to_owned(), Passed::Bstr),
            ("needle".to_owned(), Passed::CStr),
        ];
        chain(c, &passed, hs, &c_defs)
    }

    fn chain_summaries() -> Vec<Summary> {
        let theorem = |name: &str, binders: &str| {
            let text = format!(
                "theorem {name} (m : Achates.Mem) {binders} :\n    Equiv.Equal R\n      \
                 (fun fuel => C) m\n      (R) := by\n  TACTIC\n"
            );
            Summary::of(name, &text, "prove_it".to_owned(), Vec::new(), "r")
        };
        [
            theorem("bstr0", "(s : Achates.Ptr) (h_s : Equiv.IsCStr m s s_s)"),
            theorem(
                "bstr_find",
                "(h_haystack : Equiv.IsBstr m haystack s_haystack) (h_needle : Equiv.IsBstr m \
                 needle s_needle)",
            ),
        ]
        .into_iter()
        .flatten()
        .collect()
    }

    #[test]
    fn a_function_of_calls_alone_runs_them_as_steps() {
        let s = chain_of(&chain_summaries()).unwrap_or_default();
        let lines: Vec<&str> = s.lines().collect();
        // The first theorem does not bind the caller's names, the second
        // hides them.
        assert_eq!(
            lines.get(1..3),
            Some(["  clear h_haystack h_needle", "  prove_it"].as_slice())
        );
        assert_eq!(
            lines.get(3..),
            Some(
                [
                    "have h_bstr_find (m : Achates.Mem) (h_haystack : Equiv.IsBstr m haystack \
                     s_haystack) (h_needle : Equiv.IsBstr m needle s_needle) : Equiv.Equal R (fun \
                     fuel => C) m (R) := by",
                    "  prove_it",
                    "bstr_cases h_haystack",
                    "cstr_cases h_needle",
                    "ev_run [UNFOLD] 0",
                    "loop_run"
                ]
                .as_slice()
            )
        );
    }

    #[test]
    fn a_chain_needs_a_theorem_for_every_call_and_no_loop_of_its_own() {
        let hs = chain_summaries();
        let e = chain_of(hs.get(..1).unwrap_or_default()).unwrap_err();
        assert!(e.contains("no theorem to use as a step for"), "{e}");
        let c_defs = defs(C);
        let e = c_defs
            .get("Misc.Misc.Bstr_c.bstr_find")
            .map(|c| chain(c, &[], &summaries(), &c_defs));
        assert_eq!(
            e,
            Some(Err("the function has a loop of its own".to_owned()))
        );
    }

    /// A function without a loop that keeps the `bstr` a callee
    /// returned in a local, as `bstr_strip_linebreaks` does.
    const STEPS: &str = "namespace Misc.Misc.Bstr_c\n\n\
        def bstr_splice (fuel : Nat) (str : Agg) (start : I32) (v_end : I32) : M Agg := do\n  \
        return str\n\n\
        def strip (fuel : Nat) (str : Agg) : M Agg := do\n  \
        let str_p ← Mem.alloca 16 8\n  \
        let result : Agg ← (do\n    \
        Mem.storeAgg str_p str 8\n    \
        let t1 : Agg ← Misc.Bstr_c.bstr_splice fuel str (0 : I32) (1 : I32)\n    \
        Mem.storeAgg str_p t1 8\n    \
        let t2 : Agg ← Mem.loadAgg str_p 16 8\n    \
        return t2\n    \
        : M Agg)\n  \
        Mem.popFrame [str_p]\n  \
        pure result\n\n\
        end Misc.Misc.Bstr_c\n";

    fn steps_of(hs: &[Summary], statics: &[String]) -> Result<String, String> {
        let c_defs = defs(STEPS);
        let c = c_defs
            .get("Misc.Misc.Bstr_c.strip")
            .ok_or("no C definition")?;
        let passed = [("str".to_owned(), Passed::Bstr)];
        steps(c, "rmpv_misc.bstr.strip", &passed, hs, statics, &c_defs)
    }

    fn merged(mut h: Summary) -> Summary {
        h.tactic = h.tactic.replacen("equiv_tier2 ", "equiv_tier2m ", 1);
        h.merged = true;
        h
    }

    #[test]
    fn folded_callees_are_steps_and_a_returned_bstr_names_its_block() {
        let splice: Vec<Summary> = summaries().into_iter().take(1).map(merged).collect();
        let statics = ["Misc.Statics.str_19".to_owned()];
        let s = steps_of(&splice, &statics).unwrap_or_default();
        let lines: Vec<&str> = s.lines().collect();
        assert!(lines.first().is_some_and(|l| {
            l.starts_with("have h_bstr_splice ")
                && l.contains("Equiv.IsBstr m' r y ∧ Equiv.SameBlock [str] r)")
        }));
        assert_eq!(
            lines.get(lines.len().saturating_sub(4)..),
            Some(
                [
                    "static_strings [Misc.Statics.str_19, rmpv_misc.bstr.strip]",
                    "bstr_cases h_str",
                    "ev_run [UNFOLD] 0",
                    "calls_run"
                ]
                .as_slice()
            )
        );
        assert!(
            !steps_of(&splice, &[])
                .unwrap_or_default()
                .contains("static_strings")
        );
    }

    #[test]
    fn a_contract_is_unfolded_and_its_calls_leave_the_fuel() {
        let c_defs = defs(STEPS);
        let c = c_defs.get("Misc.Misc.Bstr_c.strip").expect("strip");
        let passed = [("str".to_owned(), Passed::Bstr)];
        let contracts = [(
            "contract_strncasecmp".to_owned(),
            "Equiv.Contract.strncasecmp".to_owned(),
        )];
        // Every callee needs its theorem, but none needs to merge.
        let splice: Vec<Summary> = summaries().into_iter().take(1).collect();
        let s =
            contract_steps(c, "r", &passed, &splice, &[], &contracts, &c_defs).expect("a script");
        let lines: Vec<&str> = s.lines().collect();
        assert_eq!(
            lines.get(..2),
            Some(
                [
                    "have h_strncasecmp := contract_strncasecmp",
                    "unfold Equiv.Contract.strncasecmp at h_strncasecmp"
                ]
                .as_slice()
            )
        );
        assert!(
            lines
                .get(2)
                .is_some_and(|l| l.starts_with("have h_bstr_splice "))
        );
        assert_eq!(
            lines.get(lines.len().saturating_sub(4)..),
            Some(
                [
                    "bstr_cases h_str",
                    "ev_run [UNFOLD] 0",
                    "calls_run",
                    "contract_fuel"
                ]
                .as_slice()
            )
        );
        assert!(!s.contains("static_strings"));
        // The string literals it passes are related to the Rust side's.
        let statics = ["Misc.Statics.str_19".to_owned()];
        let s = contract_steps(c, "r", &passed, &splice, &statics, &contracts, &c_defs)
            .expect("a script");
        assert!(s.contains("static_strings [Misc.Statics.str_19, r]\nbstr_cases h_str"));
        assert!(contract_steps(c, "r", &passed, &[], &[], &contracts, &c_defs).is_err());
        // With a `bstr` through a pointer, the fuel is closed among the
        // slot run's leaves, where it is left.
        let slot = [
            ("str".to_owned(), Passed::Bstr),
            ("rest".to_owned(), Passed::BstrOut),
        ];
        let s = contract_steps(c, "r", &slot, &splice, &[], &contracts, &c_defs).expect("a script");
        assert!(s.ends_with(
            "slot_run\nall_goals first | slot_leaf | loop_leaf | contract_fuel\ncontract_fuel"
        ));
    }

    #[test]
    fn a_callees_instance_binders_are_explicit_in_its_summary() {
        assert_eq!(
            explicit_instances(
                "(m : Achates.Mem) (h : Equiv.SameBlock [a] r) [Misc.Ext.strncasecmp] (c : P)"
            ),
            "(m : Achates.Mem) (h : Equiv.SameBlock [a] r) \
             (inst_strncasecmp : Misc.Ext.strncasecmp) (c : P)"
        );
    }

    #[test]
    fn steps_are_for_a_callee_that_merges_and_need_every_theorem() {
        // Unfolding is the way when no callee needs its branches merged.
        let plain: Vec<Summary> = summaries().into_iter().take(1).collect();
        assert!(steps_of(&plain, &[]).unwrap_err().contains("merged"));
        let other: Vec<Summary> = summaries().into_iter().skip(1).map(merged).collect();
        assert!(steps_of(&other, &[]).unwrap_err().contains("bstr_splice"));
    }

    #[test]
    fn a_search_that_counts_from_0_or_ends_by_calling_one_is_below_the_length() {
        let caller = "namespace rmpv_misc\n\ndef bstr.bstr_find0\n  \
            (haystack : Slice Std.U8) (needle : Slice Std.U8) : Result Std.I32 := do\n  \
            let s ← bstr.bstr0 needle\n  bstr.bstr_find haystack s\n\n\
            def bstr.other\n  \
            (haystack : Slice Std.U8) (needle : Slice Std.U8) : Result Std.I32 := do\n  \
            bstr.bstr_find needle haystack\n\nend rmpv_misc\n";
        let mut r_defs = defs(RUST);
        r_defs.extend(defs(caller));
        let found = below("rmpv_misc.bstr.bstr_find0", &r_defs).expect("a search");
        assert_eq!(
            found.chain,
            ["rmpv_misc.bstr.bstr_find0", "rmpv_misc.bstr.bstr_find"]
        );
        assert_eq!(found.r_loop, "rmpv_misc.bstr.bstr_find_loop");
        // Not on its own first argument: the bound would be the other's.
        assert!(below("rmpv_misc.bstr.other", &r_defs).is_none());
        // A loop that does not return the count.
        let other = RUST.replace("then ok i\n", "then ok 0#i32\n");
        assert!(below("rmpv_misc.bstr.bstr_find", &defs(&other)).is_none());
    }

    #[test]
    fn the_static_string_of_a_search_is_read_on_both_sides() {
        let body = "  let s ← lift (Array.to_slice (Array.make 3#usize [ 58#u8, 47#u8, 47#u8 ]))\n  \
            let proto ← bstr.bstr_find0 path s";
        assert_eq!(
            slice_literal(body),
            Some((
                "s".to_owned(),
                "Aeneas.Std.Array.to_slice (Aeneas.Std.Array.make 3#usize [ 58#u8, 47#u8, 47#u8 ])"
                    .to_owned()
            ))
        );
        assert_eq!(slice_literal("  let proto ← bstr.bstr_find0 path s"), None);
        let before = [
            "    let t1 : Agg ← Mem.loadAgg path_p 16 8",
            "    let t2 : I32 ← Misc.Bstr_h.bstr_find0 fuel t1 Statics.str_142",
        ];
        assert_eq!(
            search_call(&before),
            Some(("Misc.Bstr_h.bstr_find0", "Statics.str_142"))
        );
        // A second argument that is not a static object.
        let local = ["    let t2 : I32 ← Misc.Bstr_h.bstr_find0 fuel t1 t0"];
        assert_eq!(search_call(&local), None);
    }

    #[test]
    fn the_calls_are_read_in_order() {
        let c_defs = defs(C);
        let calls = c_defs
            .get("Misc.Misc.Bstr_c.bstr_find")
            .map(|c| callees(c, &c_defs));
        assert_eq!(
            calls,
            Some(vec![
                "Misc.Misc.Bstr_c.bstr_splice".to_owned(),
                "Misc.Misc.Bstr_h.bstr_startswith".to_owned()
            ])
        );
    }
}
