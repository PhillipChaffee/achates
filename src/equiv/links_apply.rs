//! A generated statement with the values a theorem gives its instance
//! binders ([`super::Linked`]).

use super::{Linked, NAMES_BINDER, callbacks};

/// The generated statement `text` of `c` with the values `l` gives its
/// instance binders: the C side applies `l.head`, the binders end with
/// the contracts, and the documentation lists them and the callees
/// linked.
pub(crate) fn apply(text: &str, c: &str, l: &Linked) -> String {
    // A statement whose last binder speaks of the C side's own run
    // (`AsksRoom`) names it twice, and takes the contracts before that.
    let room = " (h_alloc : Equiv.AsksRoom (";
    let (end, sides) = if text.contains(room) {
        (room, 2)
    } else {
        (" :\n    Equiv.Equal", 1)
    };
    let mut text = text.replacen(
        &format!("(fun fuel => {c} fuel"),
        &format!("(fun fuel => {} fuel", l.head),
        sides,
    );
    // The world's names and the client's callbacks, where the statement
    // takes them already (for a backend whose state is an object of the
    // world, or a client's registration), are bound once, and so is a
    // function called through a pointer that the statement speaks of.
    let once =
        |b: &str| b == NAMES_BINDER || b == callbacks::CALLBACKS_BINDER || b.starts_with('[');
    let bound = |b: &str| once(b) && text.contains(b);
    let binders: Vec<&str> = l
        .binders
        .iter()
        .map(String::as_str)
        .filter(|b| !bound(b))
        .collect();
    if !binders.is_empty() {
        text = text.replacen(end, &format!(" {}{end}", binders.join(" ")), 1);
    }
    let mut doc = String::new();
    if !l.emitted.is_empty() {
        doc.push_str("\nCallees given their emitted definitions: `");
        doc.push_str(&l.emitted.join("`, `"));
        doc.push_str("`.");
    }
    if !l.free.is_empty() {
        doc.push_str(
            "\nFor every function the selection does not define, called through a pointer of: ",
        );
        doc.push_str(&l.free.join(", "));
        doc.push('.');
    }
    if !l.contracts.is_empty() {
        doc.push_str("\nAssumed, each a hypothesis `contract_..`:");
        for c in &l.contracts {
            doc.push_str("\n* ");
            doc.push_str(c);
        }
    }
    text.replacen(". -/\ntheorem ", &format!(".{doc} -/\ntheorem "), 1)
}
