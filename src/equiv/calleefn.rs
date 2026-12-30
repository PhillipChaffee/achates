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
    /// What the definition takes before the C callee: names that the
    /// statement binds.
    pub(crate) args: &'static str,
    /// The theorems that take the contract.
    pub(crate) by: By,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// Which theorems take a contract, where a callee has more than one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum By {
    /// Any.
    Any,
    /// One whose statement is written out whole
    /// ([`super::links::Linker::with_whole`]), before one that any may take.
    Whole,
    /// One of those that takes others' functions as its own terms, and whose
    /// function calls the callee itself.
    Both,
}

/// The contract of `av_free`.
pub(crate) const AV_FREE: &str = "Equiv.Host.avFree";

/// The C callees that no call of the port stands for.
/// `docs/research/contract-check/av_free_check.c` checks the contract of
/// `av_free` against the library the build links, and
/// `docs/research/destructor-check/destructor_check.py` that the emitted C
/// calls it on what `av_aes_alloc` returned alone.
/// `aes_check.rs` beside them checks the contract of `av_aes_alloc`, and
/// `av_opt_check.c` the one of `av_free` on what `av_opt_get` returned.
pub(crate) const CALLEE_FNS: &[CalleeFn] = &[
    CalleeFn {
        c: "av_free",
        contract: AV_FREE,
        args: "",
        by: By::Any,
        words: "given NULL or a pointer to no block of the model's memory, returns and writes \
                no byte of the model's memory (what it frees is FFmpeg's own allocation), or \
                the C is undefined, on a pointer FFmpeg did not allocate",
    },
    CalleeFn {
        c: "av_free",
        contract: "Equiv.Host.avFreeText",
        args: "",
        by: By::Whole,
        words: "given NULL or the start of a live allocation of the C library's, as `av_opt_get` \
                returns, does what `free` does: ends that allocation, and writes no other byte",
    },
    CalleeFn {
        c: "av_free",
        contract: "Equiv.Host.avFreeEither",
        args: "",
        by: By::Both,
        words: "given NULL or a pointer to no block of the model's memory, writes no byte of \
                that memory, or the C is undefined; and given NULL or the start of a live \
                allocation of the C library's, as `av_opt_get` returns, does what `free` does",
    },
    CalleeFn {
        c: "av_aes_alloc",
        contract: "Equiv.Host.aesAlloc",
        args: "blank",
        by: By::Whole,
        words: "returns a pointer, not NULL (the model's allocations succeed), to a new state \
                of FFmpeg's that holds no key yet (`blank`), is no block of the model's \
                memory and reads back as itself from a member it is stored in, and writes no \
                byte of that memory",
    },
];

/// The index in [`CALLEE_FNS`] of the C callee `c`, if it is one that a
/// theorem takes, which with `whole` is written out whole. One that also
/// takes others' functions as its own terms (`given`) reaches `av_free`
/// through a talloc destructor, as one of no such statement does, and through
/// its own calls only where it has some (`calls`).
pub(crate) fn find(c: &str, whole: bool, given: bool, calls: bool) -> Option<usize> {
    let order: &[By] = match (whole, given) {
        (true, true) if calls => &[By::Both, By::Any, By::Whole],
        (true, true) => &[By::Any, By::Whole],
        (true, false) => &[By::Whole, By::Any],
        (false, _) => &[By::Any],
    };
    let with = |by: &By| CALLEE_FNS.iter().position(|w| w.c == c && w.by == *by);
    order.iter().find_map(with)
}

/// The instance binder and the contract `h` of the entry `w`, whose class
/// is `class`.
pub(crate) fn assume(w: &CalleeFn, class: &str, h: &str, out: &mut Linked) {
    out.binders.push(format!("[{class}]"));
    let args = if w.args.is_empty() {
        String::new()
    } else {
        format!(" {}", w.args)
    };
    out.binders
        .push(format!("({h} : {}{args} {class}.call)", w.contract));
    out.contracts.push(format!(
        "`{}` (no call of the port stands for it, `{h}`, `{}`) {}",
        w.c, w.contract, w.words
    ));
    out.host.push((h.to_owned(), w.contract.to_owned()));
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn a_contract_on_the_c_callee_alone() {
        let w = find("av_free", false, false, false)
            .and_then(|i| CALLEE_FNS.get(i))
            .expect("a callee");
        assert_eq!(find("av_malloc", true, false, false), None);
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
    fn a_contract_on_names_the_statement_binds_is_for_a_statement_written_out_whole() {
        assert_eq!(find("av_aes_alloc", false, false, false), None);
        let w = find("av_aes_alloc", true, false, false)
            .and_then(|i| CALLEE_FNS.get(i))
            .expect("a callee");
        let mut out = Linked::default();
        assume(w, "S.Ext.av_aes_alloc", "h", &mut out);
        assert_eq!(
            out.binders.last().map(String::as_str),
            Some("(h : Equiv.Host.aesAlloc blank S.Ext.av_aes_alloc.call)")
        );
    }

    #[test]
    fn a_statement_written_out_whole_takes_its_own_contract_first() {
        let contract = |whole, given, calls| {
            find("av_free", whole, given, calls)
                .and_then(|i| CALLEE_FNS.get(i))
                .map(|w| w.contract)
        };
        assert_eq!(contract(false, false, true), Some(AV_FREE));
        assert_eq!(contract(true, false, true), Some("Equiv.Host.avFreeText"));
        // One that takes other functions as its own terms frees through
        // their destructors, and in calls of its own.
        assert_eq!(contract(true, true, false), Some(AV_FREE));
        assert_eq!(contract(true, true, true), Some("Equiv.Host.avFreeEither"));
        assert!(find("av_aes_alloc", true, true, true).is_some());
    }

    #[test]
    fn every_contract_on_a_callee_alone_is_defined() {
        const DTOR_LEAN: &str = include_str!("../../equiv/Equiv/Dtor.lean");
        const AES_LEAN: &str = include_str!("../../equiv/Equiv/Aes.lean");
        const OPT_LEAN: &str = include_str!("../../equiv/Equiv/AvOpt.lean");
        const OPEN_LEAN: &str = include_str!("../../equiv/Equiv/AvioOpen.lean");
        for w in CALLEE_FNS {
            let short = w.contract.rsplit('.').next().unwrap_or_default();
            let line = format!("\ndef {short} ");
            assert!(
                [DTOR_LEAN, OPEN_LEAN]
                    .iter()
                    .any(|l| l.contains(&format!("\ndef Host.{short} ")))
                    || AES_LEAN.contains(&line)
                    || OPT_LEAN.contains(&line),
                "no `{}`",
                w.contract
            );
        }
    }
}
