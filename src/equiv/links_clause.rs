//! Clauses of libc contracts that the main one does not state, about the
//! C callee alone: each is a hypothesis of its own, named after the main
//! one, which only the proofs that need it use.

use super::{Linked, binders};
use crate::equiv::lean::Def;

/// Which theorems take a clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum When {
    Always,
    /// Those whose C side returns a `struct bstr`: their relation says what
    /// every allocation it leaves is.
    Leaves,
    /// Those whose C side frees a talloc context of its own that it handed
    /// to other functions: what they made under it goes with it, and none
    /// of that may have a destructor, which the C model does not run.
    Frees,
}

/// A clause of the contract of the callee `c`, of libc's or mpv's or of the
/// outside world.
pub(crate) struct Clause {
    pub(crate) c: &'static str,
    /// The hypothesis is the main one's name and `_suffix`.
    pub(crate) suffix: &'static str,
    /// The definition, applied to the C callee.
    pub(crate) contract: &'static str,
    pub(crate) when: When,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// What the clauses on the objects a callee leaves say of those it finds.
macro_rules! keeps {
    ($of:literal) => {
        concat!(
            "leaves every object of the memory as live as it was, of the same kind and with the \
             same talloc parent and destructor, and ",
            $of
        )
    };
}

/// What it says of the objects of a callee that leaves none.
const ENDED: &str = keeps!("what it makes for itself has ended when it returns");

/// The clauses, each checked against the compiled library
/// (`docs/research/contract-check/`).
pub(crate) const CLAUSES: &[Clause] = &[
    Clause {
        c: "vsnprintf",
        suffix: "va",
        contract: "Equiv.Contract.vaKept",
        when: When::Always,
        words: "leaves the arguments of every variadic call where they are, and every \
                `va_list` but the one it is handed as it was; that one stays open and keeps its \
                owner",
    },
    Clause {
        c: "vsnprintf",
        suffix: "blocks",
        contract: "Equiv.Contract.vsnprintfBlocks",
        when: When::Leaves,
        words: ENDED,
    },
    Clause {
        c: "getcwd",
        suffix: "blocks",
        contract: "Equiv.Contract.getcwdBlocks",
        when: When::Frees,
        words: ENDED,
    },
    Clause {
        c: "stat",
        suffix: "blocks",
        contract: "Equiv.Contract.statBlocks",
        when: When::Frees,
        words: ENDED,
    },
    Clause {
        c: "getenv",
        suffix: "blocks",
        contract: "Equiv.Contract.getenvBlocks",
        when: When::Frees,
        words: keeps!("what it adds is the environment's, no allocation of the program"),
    },
    Clause {
        c: "ta_asprintf",
        suffix: "blocks",
        contract: "Equiv.Contract.taAsprintfBlocks",
        when: When::Frees,
        words: keeps!(
            "what it adds is an allocation under the parent it is handed, with no \
                       destructor, and the object it returns is one it made"
        ),
    },
];

/// The hypothesis of the clause `suffix` of the contract hypothesis `h`.
pub(crate) fn clause_name(h: &str, suffix: &str) -> String {
    format!("{h}_{suffix}")
}

/// The binders and the words of the clauses of the contract `h` of the
/// callee `c`, called through the instance `class`; `of` says whose it is.
pub(crate) fn assume((c, of): (&str, &str), h: &str, class: &str, out: &mut Linked) {
    let clauses: Vec<&Clause> = CLAUSES
        .iter()
        .filter(|k| k.c == c)
        .filter(|k| k.when == When::Always || out.clauses.contains(&k.when))
        .collect();
    for k in clauses {
        let hc = clause_name(h, k.suffix);
        out.binders
            .push(format!("({hc} : {} {class}.call)", k.contract));
        out.contracts.push(format!(
            "`{c}` ({of}, `{hc}`, `{}`) {}",
            k.contract, k.words
        ));
    }
}

/// Which clauses the theorem of the C definition `c` takes beside those
/// every theorem takes.
pub(crate) fn taken(c: &Def) -> Vec<When> {
    [(When::Leaves, c.ret == "M Agg"), (When::Frees, frees(c))]
        .into_iter()
        .filter_map(|(w, holds)| holds.then_some(w))
        .collect()
}

/// Whether the C definition `c` frees a talloc context of its own that it
/// handed to a function that asks the outside world.
fn frees(c: &Def) -> bool {
    let body = &c.body;
    let own =
        body.contains(" ← Talloc.ta_new_context Ptr.null") && body.contains("Talloc.ta_free ");
    own && binders(c).iter().any(|b| b == "Ext.getcwd")
}
