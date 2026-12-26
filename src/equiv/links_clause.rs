//! Clauses of libc contracts that the main one does not state, about the
//! C callee alone: each is a hypothesis of its own, named after the main
//! one, which only the proofs that need it use.

use super::Linked;

/// A clause of the contract of the libc function `c`.
pub(crate) struct Clause {
    pub(crate) c: &'static str,
    /// The hypothesis is the main one's name and `_suffix`.
    pub(crate) suffix: &'static str,
    /// The definition, applied to the C callee.
    pub(crate) contract: &'static str,
    /// Only a theorem whose C side returns a `struct bstr` takes it: its
    /// relation says what every allocation it leaves is.
    pub(crate) left: bool,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The clauses, each checked against the compiled library
/// (`docs/research/contract-check/`).
pub(crate) const CLAUSES: &[Clause] = &[
    Clause {
        c: "vsnprintf",
        suffix: "va",
        contract: "Equiv.Contract.vaKept",
        left: false,
        words: "leaves the arguments of every variadic call where they are, and every \
            `va_list` but the one it is handed as it was; that one stays open and keeps its \
            owner",
    },
    Clause {
        c: "vsnprintf",
        suffix: "blocks",
        contract: "Equiv.Contract.vsnprintfBlocks",
        left: true,
        words: "leaves every object of the memory as live as it was, of the same kind and with the \
            same talloc parent, and what it makes for itself has ended when it returns",
    },
];

/// The hypothesis of the clause `suffix` of the contract hypothesis `h`.
pub(crate) fn clause_name(h: &str, suffix: &str) -> String {
    format!("{h}_{suffix}")
}

/// The binders and the words of the clauses of the contract `h` of the
/// libc function `c`, called through the instance `class`.
pub(crate) fn assume(c: &str, h: &str, class: &str, out: &mut Linked) {
    for k in CLAUSES
        .iter()
        .filter(|k| k.c == c && (out.leaves || !k.left))
    {
        let hc = clause_name(h, k.suffix);
        out.binders
            .push(format!("({hc} : {} {class}.call)", k.contract));
        out.contracts.push(format!(
            "`{c}` (libc, `{hc}`, `{}`) {}",
            k.contract, k.words
        ));
    }
}
