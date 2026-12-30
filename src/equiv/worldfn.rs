//! Callees the port makes as a function of its own that takes the outside
//! world: the third kind of contract, beside a libc function's model
//! ([`super::links::LIBC`]) and a method of the world
//! ([`super::links::HOST`]).
//!
//! mpv's C calls a function outside both selections (`m_option_parse`,
//! `options/m_option.c`); the port calls a function of its own instead,
//! which takes the world because it logs through it
//! (`m_option.parse_byte_size`). The contract, in `Equiv/Host.lean`,
//! relates the C callee to that function applied to the world's instance,
//! and holds for every world. A theorem takes it where its Rust side takes
//! the world and the port's translation has the function; its proof leaves
//! the function folded and takes the contract as the step of the call.
//!
//! A function of the port's that does not take the world stands for a
//! callee the same way (`av_aes_crypt`, `FFmpeg`'s `libavutil/aes.c`, which
//! the port has its own `aes.rs` for). The state such a callee keeps behind
//! a pointer is its library's own memory, so only a theorem whose statement
//! relates the two states takes the contract
//! ([`super::links::Linker::with_whole`]).

use super::links::Linked;

/// A C callee the port makes as a function of its own.
pub(crate) struct WorldFn {
    /// The C function.
    pub(crate) c: &'static str,
    /// The contract's definition.
    pub(crate) contract: &'static str,
    /// What the definition takes before the C callee: terms of the emitted
    /// C, with `{c_root}` for its namespace.
    pub(crate) args: &'static str,
    /// The port's function, under the port's root.
    pub(crate) rust: &'static str,
    /// The port's function takes the world. The contract of one that does
    /// not is for a theorem whose statement binds what `args` names.
    pub(crate) world: bool,
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The C callees the port makes as a function of its own.
/// `docs/research/contract-check/option_parse_check.rs` checks the
/// contract of `m_option_parse` against mpv's compiled C, and
/// `aes_check.rs` there those of `av_aes_init` and `av_aes_crypt` against
/// `FFmpeg`'s.
pub(crate) const WORLD_FNS: &[WorldFn] = &[OPTION_PARSE, AES_CRYPT, AES_INIT];

const AES_CRYPT: WorldFn = WorldFn {
    c: "av_aes_crypt",
    contract: "Equiv.Host.aesCrypt",
    args: "ciphers",
    rust: "aes.av_aes_crypt",
    world: false,
    words: "called as `av_aes_crypt(a, dst, dst, count, NULL, 0)` with an `a` that `av_aes_init` \
            left for the port's state (`ciphers`), and a buffer that starts with the port's \
            `16 * count` bytes, leaves there the bytes the port's `av_aes_crypt` leaves in its \
            buffer, and writes no other byte of the model's memory (the state at `a` is \
            FFmpeg's own, outside it)",
};

const AES_INIT: WorldFn = WorldFn {
    c: "av_aes_init",
    contract: "Equiv.Host.aesInit",
    args: "blank ciphers",
    rust: "aes.av_aes_init",
    world: false,
    words: "called as `av_aes_init(a, key, key_bits, 0)` with an `a` that `av_aes_alloc` made \
            (`blank`) and the port's bytes at `key`, returns a negative number where the port's \
            `av_aes_init` gives no state; where it gives one, returns a number that is not \
            negative, and `a` is then that state (`ciphers`); it writes no byte of the model's \
            memory (the state at `a` is FFmpeg's own, outside it)",
};

const OPTION_PARSE: WorldFn = WorldFn {
    c: "m_option_parse",
    contract: "Equiv.Host.optionParseByteSize",
    args: "{c_root}.Statics.x_m_option_type_byte_size",
    rust: "m_option.parse_byte_size",
    world: true,
    words: "called with an option whose `type` is `&m_option_type_byte_size` and whose \
            `flags`, `validate` and `help` are 0 or NULL, `struct bstr`s that hold the port's \
            name and text, and a pointer to an `int64_t` that holds the port's `dst`, returns \
            what the port's `parse_byte_size` returns, writes no byte of the model's memory but \
            the 8 at `dst`, and leaves there the value the port returns; the C logger and the \
            port's are not related",
};

/// The index in [`WORLD_FNS`] of the C callee `c`, if it is one.
pub(crate) fn find(c: &str) -> Option<usize> {
    WORLD_FNS.iter().position(|w| w.c == c)
}

/// The port's function of the entry `w`, under the port's root `port`.
pub(crate) fn rust_name(w: &WorldFn, port: &str) -> String {
    format!("{port}.{}", w.rust)
}

/// The instance binder and the contract `h` of the entry `w`, whose class
/// is `class`, of a selection whose namespace is `root`, for a port whose
/// root is `port`: the contract applied to the port's function, with the
/// world's instance (`inst`) if it takes the world, and the function left
/// folded.
pub(crate) fn assume(w: &WorldFn, class: &str, root: &str, port: &str, h: &str, out: &mut Linked) {
    let rust = rust_name(w, port);
    let args = w.args.replace("{c_root}", root);
    let args = if args.is_empty() {
        args
    } else {
        format!(" {args}")
    };
    out.binders.push(format!("[{class}]"));
    let (model, kind) = if w.world {
        (format!("({rust} inst)"), " that takes the world")
    } else {
        (rust.clone(), "")
    };
    out.binders
        .push(format!("({h} : {}{args} {class}.call {model})", w.contract));
    out.contracts.push(format!(
        "`{}` (a function of the port{kind}, `{h}`, `{}`) {}",
        w.c, w.contract, w.words
    ));
    out.host.push((h.to_owned(), w.contract.to_owned()));
    out.rust.push((h.to_owned(), rust));
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    #[test]
    fn a_world_function_takes_the_port_function_with_the_worlds_instance() {
        let i = find("m_option_parse").expect("a world function");
        let w = WORLD_FNS.get(i).expect("listed");
        assert_eq!(find("m_option_free"), None);
        let mut out = Linked::default();
        assume(
            w,
            "S.Ext.m_option_parse",
            "S",
            "r",
            "contract_m_option_parse",
            &mut out,
        );
        assert_eq!(
            out.binders,
            [
                "[S.Ext.m_option_parse]",
                "(contract_m_option_parse : Equiv.Host.optionParseByteSize \
                 S.Statics.x_m_option_type_byte_size S.Ext.m_option_parse.call \
                 (r.m_option.parse_byte_size inst))"
            ]
        );
        assert_eq!(
            out.rust,
            [(
                "contract_m_option_parse".to_owned(),
                "r.m_option.parse_byte_size".to_owned()
            )]
        );
        assert_eq!(out.host.len(), 1);
        assert!(out.contracts[0].contains("function of the port that takes the world"));
    }

    #[test]
    fn a_function_without_the_world_stands_for_a_callee_alone() {
        let w = &WORLD_FNS[find("av_aes_crypt").expect("listed")];
        let mut out = Linked::default();
        assume(
            w,
            "S.Ext.av_aes_crypt",
            "S",
            "r",
            "contract_av_aes_crypt",
            &mut out,
        );
        assert_eq!(
            out.binders.get(1).map(String::as_str),
            Some(
                "(contract_av_aes_crypt : Equiv.Host.aesCrypt ciphers \
                 S.Ext.av_aes_crypt.call r.aes.av_aes_crypt)"
            )
        );
        assert!(!out.contracts[0].contains("takes the world"));
    }

    #[test]
    fn every_world_function_contract_is_defined() {
        const HOST_LEAN: &str = include_str!("../../equiv/Equiv/Host.lean");
        const AES_LEAN: &str = include_str!("../../equiv/Equiv/Aes.lean");
        for w in WORLD_FNS {
            let short = w
                .contract
                .strip_prefix("Equiv.Host.")
                .expect("in Equiv.Host");
            let line = format!("\ndef {short} ");
            assert!(
                [HOST_LEAN, AES_LEAN].iter().any(|f| f.contains(&line)),
                "no `{}`",
                w.contract
            );
        }
    }
}
