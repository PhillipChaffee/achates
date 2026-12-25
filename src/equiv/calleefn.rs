//! Callees that no call of the port stands for: the fourth kind of
//! contract, beside a libc function's model ([`super::links::LIBC`]), a
//! method of the world ([`super::links::HOST`]) and a function of the port
//! that takes the world ([`super::worldfn::WORLD_FNS`]).
//!
//! `stream_aes_ctr.c`'s destructor hands its AES state back to `av_free`,
//! whose library made it; the port keeps its state in the stream, and drops
//! it with the stream. The contract is about the C callee alone. It says that
//! the call writes no byte of the model's memory, so it has nothing to answer
//! for on the Rust side.

use super::links::Linked;

/// A C callee that no call of the port stands for.
pub(crate) struct CalleeFn {
    /// The C function.
    pub(crate) c: &'static str,
    /// The contract's definition, applied to the C callee.
    pub(crate) contract: &'static str,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The contract of `av_free`.
pub(crate) const AV_FREE: &str = "Equiv.Host.avFree";

/// The C callees that no call of the port stands for.
/// `docs/research/contract-check/av_free_check.c` checks the contract of
/// `av_free` against the library the build links, and
/// `docs/research/destructor-check/destructor_check.py` that the emitted C
/// calls it on what `av_aes_alloc` returned alone.
pub(crate) const CALLEE_FNS: &[CalleeFn] = &[CalleeFn {
    c: "av_free",
    contract: AV_FREE,
    words: "given NULL or a pointer to no block of the model's memory, returns and writes no \
            byte of the model's memory (what it frees is FFmpeg's own allocation), or the C is \
            undefined, on a pointer FFmpeg did not allocate",
}];

/// The index in [`CALLEE_FNS`] of the C callee `c`, if it is one.
pub(crate) fn find(c: &str) -> Option<usize> {
    CALLEE_FNS.iter().position(|w| w.c == c)
}

/// The instance binder and the contract `h` of the entry `w`, whose class
/// is `class`.
pub(crate) fn assume(w: &CalleeFn, class: &str, h: &str, out: &mut Linked) {
    out.binders.push(format!("[{class}]"));
    out.binders
        .push(format!("({h} : {} {class}.call)", w.contract));
    out.contracts.push(format!(
        "`{}` (no call of the port stands for it, `{h}`, `{}`) {}",
        w.c, w.contract, w.words
    ));
    out.host.push((h.to_owned(), w.contract.to_owned()));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_contract_on_the_c_callee_alone() {
        let w = find("av_free")
            .and_then(|i| CALLEE_FNS.get(i))
            .expect("a callee");
        assert_eq!(find("av_malloc"), None);
        let mut out = Linked::default();
        assume(w, "S.Ext.av_free", "contract_av_free", &mut out);
        assert_eq!(
            out.binders,
            [
                "[S.Ext.av_free]",
                "(contract_av_free : Equiv.Host.avFree S.Ext.av_free.call)"
            ]
        );
        // It names no function of the port, and its definition is unfolded
        // and imported as the world's contracts are.
        assert!(out.rust.is_empty());
        assert_eq!(
            out.host,
            [(
                "contract_av_free".to_owned(),
                "Equiv.Host.avFree".to_owned()
            )]
        );
    }

    #[test]
    fn every_contract_on_a_callee_alone_is_defined() {
        const DTOR_LEAN: &str = include_str!("../../equiv/Equiv/Dtor.lean");
        for w in CALLEE_FNS {
            let short = w.contract.strip_prefix("Equiv.").expect("in Equiv");
            assert!(
                DTOR_LEAN.contains(&format!("\ndef {short} ")),
                "no `{}` in Equiv/Dtor.lean",
                w.contract
            );
        }
    }
}
