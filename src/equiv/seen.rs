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

/// How a statement starts what it says of a run.
const SAYS: &str = "Equiv.Equal (fun ";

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

/// The tactic that starts a script whose steps name the rules themselves, and
/// the module that has it.
const ASKS: &str = "contracts_ask";
const ASKED: &str = "Equiv.SimWorld";

/// The modules of steps that state a contract's rule for every world, each
/// with the one that states it for a world that goes on, which the theorem
/// for such a world imports beside it.
const STEPS: [(&str, &str); 3] = [
    ("Equiv.HostWrite", "Equiv.HostWriteSeen"),
    ("StreamEquiv.TreeStill", "StreamEquiv.StillSeen"),
    ("StreamEquiv.TreeWrite", "StreamEquiv.StillSeen"),
];

/// The tactics for a whole function that go by what is in the context, as the
/// one for structs does.
const TACTICS: [&str; 6] = [
    "sim_known ",
    "sim_known_names ",
    "sim_other_names ",
    "sim_table_names ",
    "sim_table_find ",
    "sim_shown_names ",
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
    let plain = own.script.is_none() && own.aux.is_none() && own.transport.is_none();
    if !own.text.contains(STATE) || !(marked || plain) {
        return None;
    }
    let lifted = |text: &Option<String>| {
        text.as_ref().map_or(Some(None), |t| {
            proof(&resolve(t, true), own, sides).map(Some)
        })
    };
    let text = own
        .text
        .replacen(STATE, &format!("{STATE}{RELATION}"), 1)
        .replacen(MEMORY, &format!("{MEMORY}{START}"), 1);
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
    if scripts.into_iter().flatten().any(|s| s.contains(ASKS)) {
        imports.push(ASKED.to_owned());
    }
    Some(Goal {
        name: name(&own.name),
        text: said(&text, own, &(sides.state)(&own.name)?)?,
        unfold: own.unfold.clone(),
        sources: own.sources.clone(),
        script: lifted(&own.script)?,
        transport: None,
        imports,
        prelude: lifted(&own.prelude)?,
        aux: lifted(&own.aux)?,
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

/// `text`, statements of `own`'s, by the name beside its own, with the
/// contracts for a world that goes on, and with what each says of a run
/// followed by how the world is seen after it.
fn said(text: &str, own: &Goal, state: &str) -> Option<String> {
    let named = renamed(text, &own.name);
    let out = seen_by(&named, HOST, &CONTRACTS)?;
    let out = seen_by(&out, LIBRARY, &QUIET)?;
    let mut lines = String::with_capacity(out.len());
    for line in out.split_inclusive('\n') {
        lines.push_str(&goes_on(line, state)?);
    }
    Some(lines)
}

/// `text` with each contract that is written as `kind` says by its like, which
/// `known` must have. A name with a capital is not a contract of a callee but a
/// fact about the port's world alone, and stays.
fn seen_by(text: &str, kind: &str, known: &[&str]) -> Option<String> {
    let mut parts = text.split(kind);
    let mut out = parts.next()?.to_owned();
    for part in parts {
        let (contract, _) = part.split_once(' ')?;
        if contract.starts_with(|c: char| c.is_ascii_uppercase()) {
            let _ = write!(out, "{kind}{part}");
            continue;
        }
        known.contains(&contract).then_some(())?;
        let _ = write!(out, "{kind}Seen.{contract} sees{}", part.strip_prefix(contract)?);
    }
    Some(out)
}

/// `line` with how the world is seen after the run it speaks of, if it does.
fn goes_on(line: &str, state: &str) -> Option<String> {
    let run = line.split_once(SAYS).and_then(|(head, rest)| {
        let mut named = RETURNS.iter();
        named.find_map(|(own, seen)| Some((head, *seen, rest.strip_prefix(own)?)))
    });
    let Some((head, names, rest)) = run else {
        return Some(line.to_owned());
    };
    let mut depth = 0_i32;
    let end = rest.find(|c: char| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth < 0
    })?;
    let (said, rest) = rest.split_at(end);
    let said = result(said, None, Some(state));
    Some(format!("{head}{SAYS}{names}{said}{rest}"))
}

/// The proof `text` of `own`, or what it states before, with the theorems
/// of its callees as a caller in such a world takes them.
fn proof(text: &str, own: &Goal, sides: &Sides<'_>) -> Option<String> {
    let state = (sides.state)(&own.name)?;
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let indent: String = line.chars().take_while(|c| *c == ' ').collect();
        let Some((hyp, rest)) = line
            .trim_start()
            .strip_prefix("have h_")
            .and_then(|l| l.split_once(' '))
        else {
            out.push_str(&said(line, own, &state)?);
            continue;
        };
        if let Some(theorem) = rest.strip_prefix(":= @") {
            let (space, name) = theorem.trim_end().rsplit_once('.')?;
            let _ = match (sides.callee)(name)? {
                Callee::Seen(name) => writeln!(out, "{indent}have h_{hyp} := @{space}.{name}"),
                Callee::Inward => writeln!(
                    out,
                    "{line}{indent}goes_on_callee h_{hyp} h_sees",
                    line = with_end(line)
                ),
            };
        } else if rest.contains(SAYS) {
            // A callee's theorem, proved here for this proof.
            let stated = rest.contains(STATE).then(|| {
                let line = line.replacen(MEMORY, &format!("{MEMORY}{START}"), 1);
                said(&line, own, &(sides.state)(hyp)?)
            });
            out.push_str(&stated.flatten()?);
        } else {
            out.push_str(&said(line, own, &state)?);
        }
    }
    Some(out)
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
        open.text = open.text.replace("Host.read", "Host.openPath");
        assert!(lifted(&open).is_none(), "`openPath` has no like");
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
