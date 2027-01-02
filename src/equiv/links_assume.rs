//! What a theorem assumes of a callee left a variable: the instance
//! binder and the contract's hypothesis, by where the contract comes from.

use std::collections::BTreeSet;

use super::libc::Libc;
use super::{HostCall, HostContract, Linked, NAMES_BINDER, Stated, clause};
use crate::equiv::shape::printf::placed;

/// What the contracts of `FFmpeg`'s hash functions take first, a predicate
/// that says which contexts stand for which bytes, and its binder, one for
/// all of them: a theorem holds for every such predicate.
const HASHES: &str = "hashes";
const HASHES_BINDER: &str = "(hashes : Equiv.Contract.HashState)";

/// A contract's hypothesis: the callee's statement with the callee's
/// call replaced by the variable's (`call`).
fn contract_text(h: &str, call: &str, s: &Stated) -> String {
    let statement = s.statement.replacen(
        &format!("(fun fuel => {} fuel", s.c),
        &format!("(fun _ => {call}"),
        1,
    );
    format!("({h} : ∀ {}, {statement})", s.binders)
}

/// The instance binder and the contract of a libc function, with the
/// port's model of it, where it has one, in the crate `misc_crate`. `args`
/// is what the contract takes of its own ([`Libc::args_of`]).
pub(super) fn libc(
    (l, args): (&Libc, &str),
    class: &str,
    h: &str,
    misc_crate: &str,
    out: &mut Linked,
) {
    let rust = l.model(misc_crate);
    let model = rust
        .as_deref()
        .map_or_else(String::new, |r| format!(" {r}"));
    if l.args.starts_with(HASHES) && !out.binders.iter().any(|b| b == HASHES_BINDER) {
        out.binders.push(HASHES_BINDER.to_owned());
    }
    out.binders.push(format!("[{class}]"));
    let args = placed(args, misc_crate);
    let head = if args.is_empty() {
        l.contract.to_owned()
    } else {
        format!("{} {args}", l.contract)
    };
    out.binders
        .push(format!("({h} : {head} {class}.call{model})"));
    out.contracts.push(format!(
        "`{}` ({}, `{h}`, `{}`) {}",
        l.c, l.of, l.contract, l.words
    ));
    clause::assume((l.c, "libc"), h, class, out);
    out.libc.push((h.to_owned(), l.contract.to_owned()));
    out.rust.extend(rust.map(|r| (h.to_owned(), r)));
}

/// The instance binder and the contract of a callee whose own theorem's
/// statement is the contract.
pub(super) fn stated(s: &Stated, class: &str, h: &str, out: &mut Linked) {
    out.binders.push(format!("[{class}]"));
    out.binders
        .push(contract_text(h, &format!("{class}.call"), s));
    out.contracts.push(format!(
        "{} (`{h}`) agrees with `{}` as its own theorem would state",
        s.label, s.rust
    ));
    out.rust.push((h.to_owned(), s.rust.clone()));
    out.stated = true;
    for r in &s.relations {
        if !out.relations.contains(r) {
            out.relations.push(r.clone());
        }
    }
}

/// The instance binder and the contracts of a callee the port calls
/// through its outside world: one hypothesis `h` for each method of the
/// world the Rust side reaches (`reached`; every method when it reaches
/// none), named `h_<method>` where the callee has several, after the
/// world's names where the contract takes them.
pub(super) fn host(
    hc: &HostCall,
    class: &str,
    root: &str,
    h: &str,
    reached: Option<&BTreeSet<String>>,
    out: &mut Linked,
) {
    out.binders.push(format!("[{class}]"));
    if hc.named && !out.names {
        out.binders.push(NAMES_BINDER.to_owned());
        out.names = true;
    }
    let names = if hc.named { " names" } else { "" };
    let used = |k: &HostContract| reached.is_some_and(|r| r.contains(k.method));
    let any = hc.contracts.iter().any(used);
    for k in hc.contracts.iter().filter(|k| !any || used(k)) {
        let hyp = if hc.contracts.len() > 1 {
            format!("{h}_{}", k.method)
        } else {
            h.to_owned()
        };
        let args = k.args.replace("{c_root}", root);
        let args = if args.is_empty() {
            args
        } else {
            format!(" {args}")
        };
        out.binders.push(format!(
            "({hyp} : {}{args}{names} {class}.call inst.{})",
            k.def, k.method
        ));
        out.host.push((hyp.clone(), k.def.to_owned()));
        out.contracts.push(format!(
            "`{}` (the outside world, `{hyp}`, `{}`) {}",
            hc.c, k.def, k.words
        ));
    }
    clause::assume((hc.c, "libc"), h, class, out);
}
