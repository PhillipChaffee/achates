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

use super::prove::Goal;

/// What the name of such a theorem adds to its function's own.
const SUFFIX: &str = "_seen";

/// The binders it takes, before the C memory and after it.
pub(super) const RELATION: &str = " (sees : Nat → H → Prop)";
pub(super) const START: &str = " (h_sees : sees m.world h)";

/// The contracts `Equiv/HostSeen.lean` and `Equiv/HostSeenMore.lean` state, by
/// their names in the files of `Equiv/` that say them for every world.
const CONTRACTS: [&str; 28] = [
    "aesCrypt",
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

/// How a contract of `Equiv/Host.lean` is written.
const HOST: &str = ": Equiv.Host.";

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

/// How a statement starts what it says of a run that returns `r`.
const SAYS: &str = "Equiv.Equal (fun r m' y => ";

/// The module of what such a proof uses of its callees' theorems.
const CALLEES: &str = "Equiv.CalleeSeen";

/// The modules of steps that state a contract's rule for every world, each
/// with the one that states it for a world that goes on, which the theorem
/// for such a world imports beside it.
const STEPS: [(&str, &str); 3] = [
    ("Equiv.HostWrite", "Equiv.HostWriteSeen"),
    ("StreamEquiv.TreeStill", "StreamEquiv.StillSeen"),
    ("StreamEquiv.TreeWrite", "StreamEquiv.StillSeen"),
];

/// How the proof of a caller takes the theorem of a callee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Callee {
    /// The callee has a theorem for a world that goes on, of this name.
    Seen(String),
    /// It calls nothing outside.
    Inward,
}

/// The goal beside `own`, an ordinary one, for a world that goes on. `state`
/// is the port's state after the run, and `callee` how the proof takes the
/// theorem of each callee. None where a contract or a callee has no like of
/// its own, or where the proof is a script that marks nothing.
pub(super) fn lift(
    own: &Goal,
    state: &str,
    callee: &dyn Fn(&str) -> Option<Callee>,
) -> Option<Goal> {
    let scripts = [&own.script, &own.prelude, &own.aux];
    let marked = scripts.into_iter().flatten().any(|s| has_marks(s));
    let plain = own.script.is_none() && own.aux.is_none() && own.transport.is_none();
    if !own.text.contains(STATE) || !(marked || plain) {
        return None;
    }
    let lifted = |text: &Option<String>| match text {
        Some(t) => proof(&resolve(t, true), own, state, callee).map(Some),
        None => Some(None),
    };
    let text = own
        .text
        .replacen(STATE, &format!("{STATE}{RELATION}"), 1)
        .replacen(MEMORY, &format!("{MEMORY}{START}"), 1);
    let mut imports: Vec<String> = Vec::new();
    for i in &own.imports {
        let proved = i.split_once(".Proved.").map(|(lib, n)| (lib, callee(n)));
        imports.push(match proved {
            Some((lib, Some(Callee::Seen(n)))) => format!("{lib}.Proved.{n}"),
            _ => i.clone(),
        });
        let steps = STEPS.iter().filter(|(own, _)| own == i);
        imports.extend(steps.map(|(_, seen)| (*seen).to_owned()));
    }
    imports.push(CALLEES.to_owned());
    Some(Goal {
        name: name(&own.name),
        text: said(&text, own, state)?,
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
    let mut out = String::with_capacity(text.len());
    for (i, part) in renamed(text, &own.name).split(HOST).enumerate() {
        if i > 0 {
            let (contract, _) = part.split_once(' ')?;
            if !CONTRACTS.contains(&contract) {
                return None;
            }
            out.push_str(HOST);
            out.push_str("Seen.");
            out.push_str(contract);
            out.push_str(" sees");
            out.push_str(part.strip_prefix(contract)?);
        } else {
            out.push_str(part);
        }
    }
    let lines = out.split_inclusive('\n').map(|line| {
        let found = line.split_once(SAYS);
        let found = found.and_then(|(head, rest)| Some((head, rest.strip_suffix(")\n")?)));
        found.map_or_else(
            || line.to_owned(),
            |(head, said)| format!("{head}{SAYS}{})\n", result(said, None, Some(state))),
        )
    });
    Some(lines.collect())
}

/// The proof `text` of `own`, or what it states before, with the theorems
/// of its callees as a caller in such a world takes them.
fn proof(
    text: &str,
    own: &Goal,
    state: &str,
    callee: &dyn Fn(&str) -> Option<Callee>,
) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    for line in said(text, own, state)?.split_inclusive('\n') {
        let taken = line
            .trim()
            .strip_prefix("have h_")
            .and_then(|l| l.split_once(" := @"));
        let Some((hyp, theorem)) = taken else {
            out.push_str(line);
            continue;
        };
        let (space, name) = theorem.rsplit_once('.')?;
        let indent: String = line.chars().take_while(|c| *c == ' ').collect();
        let theorem = match callee(name)? {
            Callee::Seen(name) => format!("{space}.{name}\n"),
            Callee::Inward => {
                format!("{space}.{name}\n{indent}goes_on_callee h_{hyp} h_sees\n")
            }
        };
        out.push_str(&format!("{indent}have h_{hyp} := @{theorem}"));
    }
    Some(out)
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
}
