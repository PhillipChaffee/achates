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

use super::links::Linked;

/// A C callee the port makes as a function of its own that takes the
/// world.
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
    /// What it claims, in words.
    pub(crate) words: &'static str,
}

/// The C callees the port makes as a function of its own that takes the
/// world. `docs/research/contract-check/option_parse_check.rs` checks the
/// contract of `m_option_parse` against mpv's compiled C.
pub(crate) const WORLD_FNS: &[WorldFn] = &[WorldFn {
    c: "m_option_parse",
    contract: "Equiv.Host.optionParseByteSize",
    args: "{c_root}.Statics.x_m_option_type_byte_size",
    rust: "m_option.parse_byte_size",
    words: "called with an option whose `type` is `&m_option_type_byte_size` and whose \
            `flags`, `validate` and `help` are 0 or NULL, `struct bstr`s that hold the port's \
            name and text, and a pointer to an `int64_t` that holds the port's `dst`, returns \
            what the port's `parse_byte_size` returns, writes no byte of the model's memory but \
            the 8 at `dst`, and leaves there the value the port returns; the C logger and the \
            port's are not related",
}];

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
/// root is `port`: the contract applied to the port's function and the
/// world's instance (`inst`), and the function left folded.
pub(crate) fn assume(w: &WorldFn, class: &str, root: &str, port: &str, h: &str, out: &mut Linked) {
    let rust = rust_name(w, port);
    let args = w.args.replace("{c_root}", root);
    let args = if args.is_empty() {
        args
    } else {
        format!(" {args}")
    };
    out.binders.push(format!("[{class}]"));
    out.binders.push(format!(
        "({h} : {}{args} {class}.call ({rust} inst))",
        w.contract
    ));
    out.contracts.push(format!(
        "`{}` (a function of the port that takes the world, `{h}`, `{}`) {}",
        w.c, w.contract, w.words
    ));
    out.host.push((h.to_owned(), w.contract.to_owned()));
    out.rust.push((h.to_owned(), rust));
}

#[cfg(test)]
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
    fn every_world_function_contract_is_defined() {
        const HOST_LEAN: &str = include_str!("../../equiv/Equiv/Host.lean");
        for w in WORLD_FNS {
            let short = w
                .contract
                .strip_prefix("Equiv.Host.")
                .expect("in Equiv.Host");
            assert!(
                HOST_LEAN.contains(&format!("\ndef {short} ")),
                "no `{}` in Equiv/Host.lean",
                w.contract
            );
        }
    }
}
