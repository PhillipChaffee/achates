//! Theorems for a world outside that goes on between calls.
//!
//! A contract of `Equiv/Host.lean` holds for every state of the world, so a
//! function outside answers by its arguments alone: a file read in a loop
//! gives the same bytes each time. The contracts of `Equiv/HostSeen.lean`
//! take a relation `sees` of the number the C memory keeps for the state of
//! the world (`Mem.world`) and the port's state, which holds before a call
//! and after it, so each call may be answered in its own way.
//!
//! The theorem of a function of the form of block ownership
//! ([`owned`](super::owned)) with these contracts is its own theorem with
//! three changes: it takes `sees` and that it holds at the start, the
//! contracts are those of `HostSeen`, and it says that `sees` holds at the
//! end too. Its proof is the same text: a template marks with `⟪` and `⟫`
//! what only this proof has. The steps themselves go by what is in the
//! context (`h_sees`).
//!
//! [`lift`] makes the goal of any other function from its own goal. Its
//! proof has marks too where a template writes it; the tactic for structs
//! goes by the contracts in the context and needs none.

use std::fmt::Write as _;

use super::prove::Goal;

/// What the name of such a theorem adds to its function's own.
const SUFFIX: &str = "_seen";

/// The binders it takes, before the C memory and after it.
pub(super) const RELATION: &str = " (sees : Nat → H → Prop)";
pub(super) const START: &str = " (h_sees : sees m.world h)";

/// The contracts `Equiv/HostSeen.lean` and `Equiv/HostSeenMore.lean` state, by
/// their names in the files of `Equiv/` that say them for every world.
const CONTRACTS: [&str; 33] = [
    "aesAlloc",
    "aesCrypt",
    "aesInit",
    "avFree",
    "avFreeEither",
    "avFreeText",
    "avOptGet",
    "avOptSet",
    "avioClose",
    "avioFlush",
    "avioReadPartial",
    "avioSeek",
    "avioSeekTime",
    "avioSize",
    "avioWrite",
    "cancelGetFd",
    "cancelTest",
    "cancelWait",
    "close",
    "closeFn",
    "configMetaCp",
    "fstat",
    "fstatfs",
    "getenvWorld",
    "lseekSet",
    "mpMsg",
    "poll",
    "read",
    "readFn",
    "seekFn",
    "sizeFn",
    "strList",
    "write",
];

/// Those that `Equiv/OpenSeen.lean` states: what the functions that open a
/// stream ask.
const OPENS: [&str; 22] = [
    "avioOpen2",
    "cancelChildCb",
    "cancelChildParent",
    "cancelNew",
    "cancelNewChild",
    "cancelSetParent",
    "configAvopts",
    "configMade",
    "configNetwork",
    "errnoReturns",
    "fcntlGetfd",
    "fcntlGetfl",
    "fcntlSetfl",
    "logMade",
    "lseekEnd",
    "msgSetMaxLevel",
    "openPath",
    "optionParseByteSize",
    "referencesMade",
    "streamCbLookup",
    "strerrorBuf",
    "userPath",
];
const OPENS_SEEN: &str = "Equiv.OpenSeen";

/// What a statement says of functions behind a pointer at once, each with the
/// module that states its like for a world that goes on: `<name>Seen`.
const BEHIND: [(&str, &str); 5] = [
    ("Equiv.StreamGen.AllFill", "StreamEquiv.TreeFill"),
    ("Equiv.StreamGen.AllOpen", "StreamEquiv.OpeningSeen"),
    ("Equiv.StreamGen.AllSeek", "StreamEquiv.TreeSeek"),
    ("Equiv.StreamGen.AllSize", "StreamEquiv.TreeSeek"),
    ("Equiv.StreamGen.AllStill", "StreamEquiv.OpeningSeen"),
];

/// The contracts of library functions that ask the world nothing, which
/// `Equiv/QuietSeen.lean` states.
const QUIET: [&str; 12] = [
    "avDictFree",
    "avDictGet",
    "avDictSet",
    "avLog2",
    "memrchr",
    "snprintfLld",
    "strcasecmp",
    "strncasecmp",
    "strstr",
    "strtoll",
    "taAppend",
    "taAsprintf",
];

/// How a contract of `Equiv/Host.lean` is written.
const HOST: &str = ": Equiv.Host.";

/// How a contract of a library function that asks the world nothing is.
const LIBRARY: &str = ": Equiv.Contract.";

/// Whether `statement`, in a proof for a world that goes on, speaks of how
/// that proof sees the world.
pub(super) fn in_callers_world(statement: &str) -> bool {
    statement.contains(START) && !statement.contains(RELATION)
}

/// The name of the theorem beside `own`.
pub(super) fn name(own: &str) -> String {
    format!("{own}{SUFFIX}")
}

/// `contract`, a binder, as its like for a world that goes on. None where
/// `Equiv/HostSeen.lean` has none.
pub(super) fn contract(contract: &str) -> Option<String> {
    let (binder, rest) = contract.split_once(HOST)?;
    let (name, args) = rest.split_once(' ')?;
    CONTRACTS
        .contains(&name)
        .then(|| format!("{binder}{HOST}Seen.{name} sees {args}"))
}

/// Whether the proof `text` has parts of its own for a world that goes on.
pub(super) fn has_marks(text: &str) -> bool {
    text.contains('⟪')
}

/// The proof `text` with what it marks, if `seen`, or else without.
pub(super) fn resolve(text: &str, seen: bool) -> String {
    let mut out = String::with_capacity(text.len());
    for part in text.split('⟪') {
        match part.split_once('⟫') {
            Some((only, rest)) => {
                out.push_str(if seen { only } else { "" });
                out.push_str(rest);
            }
            None => out.push_str(part),
        }
    }
    out
}

/// The binders of the port's state and of the C memory in a statement.
const STATE: &str = "(h : H)";
const MEMORY: &str = "(m : Achates.Mem)";

/// Where the proof of a statement starts.
const PROOF: &str = ":= by";

/// How a statement starts what it says of a run.
const SAYS: &str = "Equiv.Equal (fun ";

/// Where a statement's binders end: in a theorem, and in one for a proof.
const RUNS: [&str; 2] = [" :\n    Equiv.Equal (", " : Equiv.Equal ("];

/// What a run returns, as a statement about it names it: to the C side's
/// caller, `m'`, and to the port's.
const RETURNS: [(&str, &str); 4] = [
    ("r m' y => ", "r m' y => "),
    ("_ m' y => ", "_ m' y => "),
    ("r m' _ => ", "r m' y => "),
    ("_ m' _ => ", "_ m' y => "),
];

/// The module of what such a proof uses of its callees' theorems.
const CALLEES: &str = "Equiv.CalleeSeen";

/// How what a theorem says of a stream's blocks after a call starts.
const BLOCKS: &str = "∧ After";
/// The rule that puts the world after them, and its module.
const WORLD_LAST: &str = "Equiv.Equal.seen_last";
const WORLD_LAST_IN: &str = "Equiv.SeenLast";

/// The tactic that starts a script whose steps name the rules themselves, and
/// the module that has it.
pub(super) const ASKS: &str = "contracts_ask";
const ASKED: &str = "Equiv.SimWorld";

/// The modules of steps that state a contract's rule for every world, each
/// with the one that states it for a world that goes on, which the theorem
/// for such a world imports beside it.
const STEPS: [(&str, &str); 9] = [
    ("Equiv.CookieLine", "Equiv.CookieLineSeen"),
    ("Equiv.HostWrite", "Equiv.HostWriteSeen"),
    ("StreamEquiv.ConcatOpen", "Equiv.SimInto"),
    ("StreamEquiv.CreateHeap", "Equiv.SeenNames"),
    ("StreamEquiv.FileSteps", "Equiv.SimInto"),
    ("StreamEquiv.FileSteps", "StreamEquiv.StillSeen"),
    ("StreamEquiv.LavfOpen", "StreamEquiv.LavfOpenSeen"),
    ("StreamEquiv.TreeStill", "StreamEquiv.StillSeen"),
    ("StreamEquiv.TreeWrite", "StreamEquiv.StillSeen"),
];

/// The tactics for a whole function that go by what is in the context, as the
/// one for structs does.
const TACTICS: [&str; 8] = [
    "sim_guess ",
    "sim_known ",
    "sim_known_names ",
    "sim_other_names ",
    "sim_table_names ",
    "sim_table_find ",
    "sim_shown_names ",
    "sim_stolen ",
];

/// Those of them whose steps name the rules themselves, as a script with
/// [`ASKS`] does.
const RULES: [&str; 2] = ["sim_guess ", "sim_stolen "];

/// Whether the steps of the proof `text` name the rules themselves.
fn by_rules(text: &str) -> bool {
    text.contains(ASKS) || text.lines().any(|l| RULES.iter().any(|t| l.starts_with(t)))
}

/// The hypothesis that the port's `talloc_free` returns. The C's own asks the
/// world nothing, so the port's must leave the world seen as it was, as a
/// premise of the theorem; and the module that states it, with the steps for
/// the functions that free streams.
const FREES: &str = "(h_free : ";
const KEEPS: &str = "(contract_talloc_free : Equiv.Host.Seen.tallocFree sees inst.talloc_free)";
const FREES_SEEN: &str = "Equiv.ClosingSeen";

/// Hypotheses about methods of the port's world alone that the modules for
/// these functions name, with the methods (see [`answered`]).
const ANSWERS: [(&str, &[(&str, usize)]); 2] = [
    (
        ": Equiv.Doubles inst)",
        &[("double_gt_zero", 1), ("double_micros", 1)],
    ),
    (
        ": Equiv.Host.AvioAnswers inst ",
        &[("avio_has_av_class", 1), ("avio_seekable", 1)],
    ),
];

/// How the proof of a caller takes the theorem of a callee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Callee {
    /// The callee has a theorem for a world that goes on, of this name.
    Seen(String),
    /// It calls nothing outside.
    Inward,
}

/// What the two sides say of the functions that a goal is about.
pub(super) struct Sides<'a> {
    /// How the proof takes the theorem of this name.
    pub(super) callee: &'a dyn Fn(&str) -> Option<Callee>,
    /// The port's state after a run of the function with the theorem of this
    /// name, as a part of its result `y`.
    pub(super) state: &'a dyn Fn(&str) -> Option<String>,
}

/// The goal beside `own`, an ordinary one, for a world that goes on. None where a contract or a callee has no like of
/// its own, or where the proof is a script that marks nothing.
pub(super) fn lift(own: &Goal, sides: &Sides<'_>) -> Option<Goal> {
    let scripts = [&own.script, &own.prelude, &own.aux];
    let marked = scripts
        .into_iter()
        .flatten()
        .any(|s| has_marks(s) || s.lines().any(|l| TACTICS.iter().any(|t| l.starts_with(t))));
    let ruled = scripts.into_iter().flatten().any(|s| by_rules(s));
    let plain = own.script.is_none() && own.aux.is_none() && own.transport.is_none();
    if !own.text.contains(STATE) || !(marked || plain) {
        return None;
    }
    let lifted = |text: &Option<String>| {
        text.as_ref().map_or(Some(None), |t| {
            proof(&resolve(t, true), own, sides, ruled).map(Some)
        })
    };
    let text = started(&own.text);
    let frees = own.text.contains(FREES);
    let text = left(&text, &own.text);
    let text = said(&text, own, &(sides.state)(&own.name)?)?;
    let mut imports: Vec<String> = Vec::new();
    for i in &own.imports {
        let proved = i
            .split_once(".Proved.")
            .map(|(lib, n)| (lib, (sides.callee)(n)));
        imports.push(match proved {
            Some((lib, Some(Callee::Seen(n)))) => format!("{lib}.Proved.{n}"),
            _ => i.clone(),
        });
        let steps = STEPS.iter().filter(|(own, _)| own == i);
        imports.extend(steps.map(|(_, seen)| (*seen).to_owned()));
    }
    imports.push(CALLEES.to_owned());
    if ruled {
        imports.push(ASKED.to_owned());
    }
    if frees {
        imports.push(FREES_SEEN.to_owned());
    }
    if OPENS
        .iter()
        .any(|c| own.text.contains(&format!("{HOST}{c} ")))
    {
        imports.push(OPENS_SEEN.to_owned());
    }
    let behind = BEHIND
        .iter()
        .filter(|(all, _)| own.text.contains(&format!("{all} ")));
    for (_, module) in behind {
        if !imports.iter().any(|i| i == module) {
            imports.push((*module).to_owned());
        }
    }
    let (script, prelude, aux) = (
        lifted(&own.script)?,
        lifted(&own.prelude)?,
        lifted(&own.aux)?,
    );
    let texts = [&script, &prelude, &aux];
    if texts.into_iter().flatten().any(|t| t.contains(WORLD_LAST)) {
        imports.push(WORLD_LAST_IN.to_owned());
    }
    Some(Goal {
        name: name(&own.name),
        text,
        unfold: own.unfold.clone(),
        sources: own.sources.clone(),
        script,
        transport: None,
        imports,
        prelude,
        aux,
    })
}

/// `goal` without what it marks for the one beside it.
pub(super) fn settle(goal: &mut Goal) {
    for text in [&mut goal.script, &mut goal.prelude, &mut goal.aux]
        .into_iter()
        .flatten()
    {
        *text = resolve(text, false);
    }
}

/// The methods of the port's world that a hypothesis of the statement `text`
/// says to return, and how many arguments each takes after the state, where
/// the C side asks the world nothing in their place: no contract has them.
/// `talloc_free`, which returns the state alone, is not one (see [`FREES`]).
///
/// [`ANSWERS`] has those of the hypotheses that have a name of their own.
fn answered(text: &str) -> Vec<(String, usize)> {
    let named = ANSWERS.iter().filter(|(fact, _)| text.contains(fact));
    let mut out: Vec<(String, usize)> = named
        .flat_map(|(_, methods)| methods.iter())
        .map(|(f, n)| ((*f).to_owned(), *n))
        .collect();
    let hypotheses = text.split(" (h_").skip(1);
    for said in hypotheses
        .filter_map(|h| h.split_once("∃ "))
        .map(|(_, s)| s)
    {
        for call in said.split("inst.").skip(1) {
            let Some((call, _)) = call.split_once(" = .ok ") else {
                continue;
            };
            let mut words = call.split(' ');
            let name = words.next().unwrap_or_default();
            let args = words.count().saturating_sub(1);
            let asked = text.contains(&format!(" inst.{name})"));
            let new = name != "talloc_free" && !out.iter().any(|(f, _)| f == name);
            if new && !asked {
                out.push((name.to_owned(), args));
            }
        }
    }
    out
}

/// `text`, a statement whose form for one memory is `own`, with what it takes
/// of the methods of the port's world that only the port asks: each leaves the
/// world seen as it was.
fn left(text: &str, own: &str) -> String {
    let mut out = String::new();
    if own.contains(FREES) {
        let _ = write!(out, " {KEEPS}");
    }
    for (f, n) in answered(own) {
        let args: String = (1..=n).fold(String::new(), |all, i| format!("{all} a{i}"));
        let all = if n == 0 {
            String::new()
        } else {
            format!("∀{args}, ")
        };
        let _ = write!(
            out,
            " (answers_{f} : {all}Equiv.Host.Seen.answers sees fun h => inst.{f} h{args})"
        );
    }
    RUNS.iter().fold(text.to_owned(), |text, runs| {
        text.replacen(runs, &format!("{out}{runs}"), 1)
    })
}

/// The statement `text` with the relation and that it holds at the start.
fn started(text: &str) -> String {
    text.replacen(STATE, &format!("{STATE}{RELATION}"), 1)
        .replacen(MEMORY, &format!("{MEMORY}{START}"), 1)
}

/// `text`, statements of `own`'s, by the name beside its own, with the
/// contracts for a world that goes on, and with what each says of a run
/// followed by how the world is seen after it.
fn said(text: &str, own: &Goal, state: &str) -> Option<String> {
    let out = takes(text, own)?;
    goes_on(&out, state)
}

/// `text` by the name beside `own`'s, with the contracts for a world that
/// goes on.
fn takes(text: &str, own: &Goal) -> Option<String> {
    let out = BEHIND
        .iter()
        .fold(renamed(text, &own.name), |text, (all, _)| {
            text.replace(&format!("{all} "), &format!("{all}Seen sees "))
        });
    let out = seen_by(&out, HOST, &|c| {
        CONTRACTS.contains(&c) || OPENS.contains(&c)
    })?;
    seen_by(&out, LIBRARY, &|c| QUIET.contains(&c))
}

/// `text` with each contract that is written as `kind` says by its like, which
/// `known` must say that there is. A name with a capital is not a contract of a callee but a
/// fact about the port's world alone, and stays.
fn seen_by(text: &str, kind: &str, known: &dyn Fn(&str) -> bool) -> Option<String> {
    let mut parts = text.split(kind);
    let mut out = parts.next()?.to_owned();
    for part in parts {
        let (contract, _) = part.split_once(' ')?;
        if contract.starts_with(|c: char| c.is_ascii_uppercase()) {
            let _ = write!(out, "{kind}{part}");
            continue;
        }
        known(contract).then_some(())?;
        let _ = write!(
            out,
            "{kind}Seen.{contract} sees{}",
            part.strip_prefix(contract)?
        );
    }
    Some(out)
}

/// `text` with how the world is seen after each run that it speaks of.
fn goes_on(text: &str, state: &str) -> Option<String> {
    let mut parts = text.split(SAYS);
    let mut out = parts.next()?.to_owned();
    for part in parts {
        out.push_str(SAYS);
        let mut ways = RETURNS.iter();
        let run = ways.find_map(|(own, seen)| Some((*seen, part.strip_prefix(own)?)));
        let Some((names, rest)) = run else {
            out.push_str(part);
            continue;
        };
        let mut depth = 0_i32;
        let end = rest.find(|c: char| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth < 0
        })?;
        let (said, rest) = rest.split_at(end);
        out.push_str(names);
        out.push_str(&result(said, None, Some(state)));
        out.push_str(rest);
    }
    Some(out)
}

/// Whether `text` starts with a theorem of a callee that takes no world: a
/// line, and the lines further in until its proof.
fn worldless(text: &str) -> bool {
    let indent = |line: &str| line.len().saturating_sub(line.trim_start().len());
    let out = indent(text);
    let inner = text.lines().skip(1).take_while(|l| indent(l) > out);
    let ends = text.lines().take(1).chain(inner).scan(false, |done, line| {
        (!std::mem::replace(done, line.contains(PROOF))).then_some(line)
    });
    let stated: String = ends.collect();
    stated.trim_start().starts_with("have h_") && stated.contains(SAYS) && !stated.contains(STATE)
}

/// The proof `text` of `own`, or what it states before, with the theorems
/// of its callees as a caller in such a world takes them. Where the steps name
/// the rules themselves (`ruled`), a theorem proved here for a callee that
/// takes no world stays as it is, with its proof.
fn proof(text: &str, own: &Goal, sides: &Sides<'_>, ruled: bool) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut aside: Option<usize> = None;
    let mut rest = text;
    while let Some(line) = rest.split_inclusive('\n').next() {
        let here = rest;
        rest = rest.get(line.len()..).unwrap_or_default();
        let indent: String = line.chars().take_while(|c| *c == ' ').collect();
        let inner = |out: usize| indent.len() > out || line.trim().is_empty();
        aside = aside.filter(|out| inner(*out));
        if ruled && aside.is_none() && worldless(here) {
            aside = Some(indent.len());
        }
        if aside.is_some() {
            out.push_str(&renamed(line, &own.name));
            continue;
        }
        let stated = out.lines().next_back().unwrap_or_default();
        let line = match applied(line, stated, sides) {
            Some(seen) => seen,
            None => proof_line(line, own, sides, ruled)?,
        };
        out.push_str(&line);
    }
    Some(out)
}

/// One line of such a proof.
fn proof_line(line: &str, own: &Goal, sides: &Sides<'_>, ruled: bool) -> Option<String> {
    let state = (sides.state)(&own.name)?;
    let hypothesis = line
        .trim_start()
        .strip_prefix("have h_")
        .and_then(|l| l.split_once(' '));
    let Some((hyp, rest)) = hypothesis else {
        return said(line, own, &state);
    };
    if let Some(theorem) = rest.strip_prefix(":= @") {
        return taken(line, hyp, theorem, sides, ruled);
    }
    if !rest.contains(SAYS) {
        return said(line, own, &state);
    }
    // A callee's theorem, proved here for this proof.
    rest.contains(STATE).then_some(())?;
    let begun = line.replacen(MEMORY, &format!("{MEMORY}{START}"), 1);
    said(&left(&begun, line), own, &(sides.state)(hyp)?)
}

/// `line`, which takes `theorem` of a callee as `h_<hyp>`.
fn taken(line: &str, hyp: &str, theorem: &str, sides: &Sides<'_>, ruled: bool) -> Option<String> {
    let (space, name) = theorem.trim_end().rsplit_once('.')?;
    let callee = (sides.callee)(name);
    if ruled && !matches!(callee, Some(Callee::Seen(_))) {
        return Some(line.to_owned());
    }
    let indent: String = line.chars().take_while(|c| *c == ' ').collect();
    Some(match callee? {
        Callee::Seen(name) => format!("{indent}have h_{hyp} := @{space}.{name}\n"),
        Callee::Inward => format!(
            "{line}{indent}goes_on_callee h_{hyp} h_sees\n",
            line = with_end(line)
        ),
    })
}

/// `line`, where it is the proof of a callee's theorem by the theorem itself
/// and that has one for a world that goes on, with the latter. `stated` is the
/// line before it, which states the theorem. What a theorem says of a
/// stream's blocks comes after the world there (see [`result`]), and before
/// it in `stated`.
fn applied(line: &str, stated: &str, sides: &Sides<'_>) -> Option<String> {
    let (before, rest) = line.split_once("apply ")?;
    let (theorem, rest) = rest.split_once(" <;> assumption")?;
    let (space, name) = theorem.rsplit_once('.')?;
    let last = if stated.contains(BLOCKS) {
        format!("refine {WORLD_LAST} ?_\n{before}")
    } else {
        String::new()
    };
    match (sides.callee)(name)? {
        Callee::Seen(name) => Some(format!(
            "{before}{last}apply {space}.{name} <;> assumption{rest}"
        )),
        Callee::Inward => None,
    }
}

/// `line` with its end.
fn with_end(line: &str) -> String {
    format!("{}\n", line.trim_end_matches('\n'))
}

/// `text` with the theorem `own`, and those whose names start with its own
/// (`<own>.step`), by the name beside it. A longer name that ends in `own`
/// is not it.
fn renamed(text: &str, own: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, after)) = rest.split_once(own) {
        out.push_str(before);
        let starts = !out.ends_with(|c: char| c.is_alphanumeric() || "._".contains(c));
        out.push_str(own);
        if starts && after.starts_with([' ', '.', '\n']) {
            out.push_str(SUFFIX);
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

/// What a theorem says of a run (`said`) and of the blocks after it
/// (`end`). Where it is about a world that goes on, `state` is the port's
/// state, as which the world is seen then.
pub(super) fn result(said: &str, end: Option<&str>, state: Option<&str>) -> String {
    match (end, state) {
        (None, None) => said.to_owned(),
        (Some(end), None) => format!("{said} ∧ {end}"),
        (None, Some(h)) => format!("({said}) ∧ sees m'.world {h}"),
        (Some(end), Some(h)) => format!("({said} ∧ sees m'.world {h}) ∧ {end}"),
    }
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn a_contract_takes_the_relation_first() {
        assert_eq!(
            contract("(contract_read : Equiv.Host.read M.Ext.read.call inst.read)").as_deref(),
            Some("(contract_read : Equiv.Host.Seen.read sees M.Ext.read.call inst.read)")
        );
        assert_eq!(
            contract("(contract_open : Equiv.Host.open M.Ext.open.call inst.open)"),
            None,
            "`HostSeen.lean` has no `open`"
        );
    }

    #[test]
    fn a_proof_keeps_what_it_marks_only_where_the_world_goes_on() {
        let text = "⟪carry ⟫refine f x⟪ h_sees⟫\nexact g\n";
        assert_eq!(resolve(text, true), "carry refine f x h_sees\nexact g\n");
        assert_eq!(resolve(text, false), "refine f x\nexact g\n");
        assert!(has_marks(text));
        assert!(!has_marks("exact g\n"));
    }

    #[test]
    fn a_result_says_how_the_world_is_seen_after_the_run() {
        assert_eq!(
            result("A", Some("After m'"), Some("y.2")),
            "(A ∧ sees m'.world y.2) ∧ After m'"
        );
        assert_eq!(
            result("A ∧ B", None, Some("y.2")),
            "(A ∧ B) ∧ sees m'.world y.2"
        );
        assert_eq!(result("A", Some("After m'"), None), "A ∧ After m'");
        assert_eq!(result("A ∧ B", None, None), "A ∧ B");
    }

    /// A function that calls `own.step` and the functions of `p` and `q`,
    /// proved by `script`.
    fn a_goal(script: Option<&str>) -> Goal {
        Goal {
            name: "own".to_owned(),
            text: "theorem own (h : H) (m : Achates.Mem) (contract_read : Equiv.Host.read A.call inst.read) \
                   (down : P) :\n    \
                   Equiv.Equal (fun r m' y => Kept m m' ∧ y.1 = (i32 r)) (c) m\n      (port) := by\n  TACTIC\n"
                .to_owned(),
            unfold: Vec::new(),
            sources: String::new(),
            script: script.map(str::to_owned),
            transport: None,
            imports: vec![
                "Lib.Proved.p".to_owned(),
                "Lib.Proved.q".to_owned(),
                "Equiv.HostWrite".to_owned(),
            ],
            prelude: None,
            aux: None,
        }
    }

    fn lifted(own: &Goal) -> Option<Goal> {
        let sides = Sides {
            callee: &|thm| match thm {
                "p" => Some(Callee::Seen("p_seen".to_owned())),
                "q" => Some(Callee::Inward),
                _ => None,
            },
            state: &|thm| (thm != "q").then(|| "y.2".to_owned()),
        };
        lift(own, &sides)
    }

    #[test]
    fn the_theorem_beside_a_functions_own_says_the_world_is_seen_after_too() {
        let g = lifted(&a_goal(None)).expect("a goal");
        assert_eq!(g.name, "own_seen");
        assert_eq!(
            g.text,
            "theorem own_seen (h : H) (sees : Nat → H → Prop) (m : Achates.Mem) (h_sees : sees m.world h) \
             (contract_read : Equiv.Host.Seen.read sees A.call inst.read) (down : P) :\n    \
             Equiv.Equal (fun r m' y => (Kept m m' ∧ y.1 = (i32 r)) ∧ sees m'.world y.2) (c) m\n      (port) := by\n  \
             TACTIC\n"
        );
        assert_eq!(
            g.imports,
            [
                "Lib.Proved.p_seen",
                "Lib.Proved.q",
                "Equiv.HostWrite",
                "Equiv.HostWriteSeen",
                "Equiv.CalleeSeen"
            ]
        );
    }

    #[test]
    fn a_proof_takes_each_callee_as_a_world_that_goes_on_allows() {
        let script = "sim_known [own.step, down_own]\nhave h_p := @Gen.p\nhave h_q := @Gen.q\n\
                      have h_k (h : H) (m : Achates.Mem) : Equiv.Equal (fun r m' y => R r) (k) := by\n  tier [k]\n";
        let g = lifted(&a_goal(Some(script))).expect("a goal");
        assert_eq!(
            g.script.as_deref(),
            Some(
                "sim_known [own_seen.step, down_own]\nhave h_p := @Gen.p_seen\n\
                 have h_q := @Gen.q\ngoes_on_callee h_q h_sees\n\
                 have h_k (h : H) (m : Achates.Mem) (h_sees : sees m.world h) : \
                 Equiv.Equal (fun r m' y => (R r) ∧ sees m'.world y.2) (k) := by\n  tier [k]\n"
            )
        );
    }

    /// A theorem about a function that frees streams and asks the port's
    /// world for more than the C side asks its own.
    #[test]
    fn a_theorem_takes_of_each_method_only_the_port_asks_that_the_world_stays() {
        let mut own = a_goal(None);
        own.text = own.text.replace(
            "(down : P)",
            "(h_free : ∀ h1 v1, ∃ h2, inst.talloc_free h1 v1 = .ok h2) \
             (h_seek : ∀ h1 a b, ∃ r h2, inst.avio_has_read_seek h1 a b = .ok (r, h2)) \
             (h_read : ∀ h1 a, ∃ r h2, inst.read h1 a = .ok (r, h2))",
        );
        let g = lifted(&own).expect("a goal");
        assert!(
            g.text.contains(
                " (contract_talloc_free : Equiv.Host.Seen.tallocFree sees inst.talloc_free) \
                 (answers_avio_has_read_seek : ∀ a1 a2, Equiv.Host.Seen.answers sees \
                 fun h => inst.avio_has_read_seek h a1 a2) :\n    Equiv.Equal ("
            ),
            "`read` has a contract, which says it: {}",
            g.text
        );
        assert!(g.imports.contains(&"Equiv.ClosingSeen".to_owned()));
    }

    /// A callee's theorem that says more of the blocks says it after the
    /// world, and its caller's proof before it.
    #[test]
    fn what_a_callee_says_of_the_blocks_comes_before_the_world() {
        let script = |says: &str| {
            format!(
                "sim_known [f]\nhave h_k (h : H) (m : Achates.Mem) : Equiv.Equal (fun r m' y => {says}) (k) := by\n  \
                 apply L.p <;> assumption\n"
            )
        };
        let end = |says: &str| {
            let g = lifted(&a_goal(Some(&script(says)))).expect("a goal");
            let blocks = g.imports.contains(&WORLD_LAST_IN.to_owned());
            let script = g.script.unwrap_or_default();
            let (_, proof) = script.split_once(":= by\n").expect("a proof");
            (proof.to_owned(), blocks)
        };
        assert_eq!(
            end("R r"),
            ("  apply L.p_seen <;> assumption\n".to_owned(), false)
        );
        assert_eq!(
            end("R r ∧ After m m' K"),
            (
                "  refine Equiv.Equal.seen_last ?_\n  apply L.p_seen <;> assumption\n".to_owned(),
                true
            )
        );
    }

    #[test]
    fn a_function_has_such_a_theorem_only_where_its_proof_can() {
        assert!(
            lifted(&a_goal(Some("sim_begin\n"))).is_none(),
            "no marks, no tactic that goes by the context"
        );
        assert!(lifted(&a_goal(Some("sim_begin⟪_seen⟫\n"))).is_some());
        assert!(
            lifted(&a_goal(Some("sim_known [f]\nhave h_x := @Gen.x\n"))).is_none(),
            "the callee `x` has no theorem to take"
        );
        let mut open = a_goal(None);
        open.text = open.text.replace("Host.read", "Host.readAll");
        assert!(lifted(&open).is_none(), "`readAll` has no like");
        let mut alone = a_goal(None);
        alone.text = alone.text.replace(" (h : H)", "");
        assert!(lifted(&alone).is_none(), "it does not take the world");
    }

    #[test]
    fn a_functions_own_proof_keeps_no_mark() {
        let mut g = a_goal(Some("sim_begin⟪_seen⟫\n"));
        g.aux = Some("lemma⟪ x⟫\n".to_owned());
        settle(&mut g);
        assert_eq!(g.script.as_deref(), Some("sim_begin\n"));
        assert_eq!(g.aux.as_deref(), Some("lemma\n"));
    }
}
