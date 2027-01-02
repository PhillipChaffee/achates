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
