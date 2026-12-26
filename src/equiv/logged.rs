//! The port's function of a C function that logs, where the port's
//! function of the same name takes no outside world: the crate that ports
//! the C file has none (`rmpv_misc`), and the crate that calls it logs for
//! it, in a function of its own that takes the world, calls the other with
//! its own arguments first, and returns its result
//! (`network.charset_guess`, which calls `mp_charset_guess` and logs what
//! the C logs on the way).
//!
//! That function does what the C one does, so the C one is paired with it
//! wherever the port has one. Where it has none (`misc/`'s own selection),
//! no statement says that the two sides do the same.

use super::lean::Def;
use super::project;
use std::collections::BTreeMap;

/// The C callee that logs, as an emitted definition calls it.
const LOGS: &str = "Ext.mp_msg.call ";

/// The names of the C function without the prefix mpv gives a function
/// more than one file calls: the port's own function is not one.
fn own_name(c_name: &str) -> String {
    project::snake(c_name.strip_prefix("mp_").unwrap_or(c_name))
}

/// Whether `d` is a function that logs for the port's function `rust`: it
/// takes the world, and first calls `rust` with parameters of its own, in
/// their order.
fn logs_for(d: &Def, rust: &str) -> bool {
    let Some(at) = d.params.iter().position(|(n, _)| n == "h") else {
        return false;
    };
    let Some(call) = d
        .body
        .split_once(" ← ")
        .and_then(|(_, rest)| rest.lines().next())
    else {
        return false;
    };
    let mut words = call.split_whitespace();
    let mut own = d.params.iter().skip(at + 1).map(|(n, _)| n.as_str());
    // A definition names another of its file without the file's namespace.
    let callee = words.next().unwrap_or_default();
    (rust == callee || rust.ends_with(&format!(".{callee}"))) && words.all(|w| own.any(|n| n == w))
}

/// The port's function to pair the C function `c_name` with, whose
/// definition is `c` and whose name gives `rust`, if the C side logs and
/// `rust` does not: the one that logs for it, if there is exactly one.
pub(crate) fn partner<'a>(
    c: &Def,
    c_name: &str,
    rust: &str,
    defs: &'a BTreeMap<String, Def>,
) -> Option<&'a str> {
    if !c.body.contains(LOGS) || defs.get(rust)?.params.iter().any(|(n, _)| n == "h") {
        return None;
    }
    let end = format!(".{}", own_name(c_name));
    let mut found = defs
        .iter()
        .filter(|(n, d)| n.ends_with(&end) && logs_for(d, rust))
        .map(|(n, _)| n.as_str());
    found.next().filter(|_| found.next().is_none())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(name: &str, params: &[&str], body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|p| ((*p).to_owned(), "T".to_owned()))
                .collect(),
            ret: String::new(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn port(body: &str) -> BTreeMap<String, Def> {
        [
            def("r.misc.guess.mp_guess", &["buf", "cp"], "ok cp"),
            def("r.net.guess", &["hostInst", "h", "log", "buf", "cp"], body),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
    }

    const LOGGING: &str = "do\n  let res ← misc.guess.mp_guess buf cp\n  ok (res, h)";

    #[test]
    fn a_c_function_that_logs_is_paired_with_the_port_that_logs() {
        let c = def("C.mp_guess", &[], "    Ext.mp_msg.call log_v 5 str_1 []");
        let found =
            |body| partner(&c, "mp_guess", "r.misc.guess.mp_guess", &port(body)).map(str::to_owned);
        assert_eq!(found(LOGGING).as_deref(), Some("r.net.guess"));
        // The arguments in another order, and another function first.
        assert_eq!(
            found("do\n  let r ← misc.guess.mp_guess cp buf\n  ok (r, h)"),
            None
        );
        assert_eq!(found("do\n  let r ← other buf cp\n  ok (r, h)"), None);
    }

    #[test]
    fn a_c_function_that_does_not_log_keeps_its_name() {
        let c = def("C.mp_guess", &[], "    return cp_v");
        assert_eq!(
            partner(&c, "mp_guess", "r.misc.guess.mp_guess", &port(LOGGING)),
            None
        );
    }
}
