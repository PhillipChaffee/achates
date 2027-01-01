//! The port's function of a C function that logs. It takes the outside
//! world, calls a function of the C file's port that finds the answer with
//! its own arguments first, logs what the C logs on the way, and returns
//! that answer (`mp_charset_guess`, whose answer is `guess_charset`'s).
//!
//! The crate that ports the C file has the function under the C one's name.
//! A crate that calls it with a world of its own has another one, that does
//! the same with that world (`network.charset_guess`): there the C function
//! is paired with that.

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

/// The function that finds the answer of `d`, a function that takes the
/// world: the one `d` calls first, with parameters of its own but the
/// world, in their order. As `d` names it, which is without the namespace
/// of `d`'s own file.
pub(super) fn answer(d: &Def) -> Option<&str> {
    let at = d.params.iter().position(|(n, _)| n == "h")?;
    let call = d.body.split_once(" ← ")?.1.lines().next()?;
    let mut words = call.split_whitespace();
    let mut own = d.params.iter().skip(at + 1).map(|(n, _)| n.as_str());
    let callee = words.next()?;
    words.all(|w| own.any(|n| n == w)).then_some(callee)
}

/// Whether `d` logs for the port's function `rust`, or for another of its
/// file where the selection has no `rust`.
fn logs_for(d: &Def, rust: &str, defs: &BTreeMap<String, Def>) -> bool {
    // A definition names another of its crate without the crate's name.
    let Some(callee) = answer(d) else {
        return false;
    };
    let is = |f: &str| f == callee || f.ends_with(&format!(".{callee}"));
    if defs.contains_key(rust) {
        return is(rust);
    }
    let Some((file, _)) = rust.rsplit_once('.') else {
        return false;
    };
    defs.iter().any(|(n, d)| {
        n.rsplit_once('.').is_some_and(|(f, _)| f == file) && is(n) && !takes_world(d)
    })
}

/// Whether the port's function `d` takes the outside world.
fn takes_world(d: &Def) -> bool {
    d.params.iter().any(|(n, _)| n == "h")
}

/// The port's function to pair the C function `c_name` with, whose
/// definition is `c` and whose name gives `rust`, if the C side logs and
/// `rust` does not or is not there: the one that logs for it, if there is
/// exactly one.
pub(crate) fn partner<'a>(
    c: &Def,
    c_name: &str,
    rust: &str,
    defs: &'a BTreeMap<String, Def>,
) -> Option<&'a str> {
    if !c.body.contains(LOGS) || defs.get(rust).is_some_and(takes_world) {
        return None;
    }
    let end = format!(".{}", own_name(c_name));
    let mut found = defs
        .iter()
        .filter(|(n, d)| n.ends_with(&end) && logs_for(d, rust, defs))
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
    fn the_answer_can_be_another_function_of_the_file() {
        let c = def("C.mp_guess", &[], "    Ext.mp_msg.call log_v 5 str_1 []");
        let defs = |file: &str, h: &str| -> BTreeMap<String, Def> {
            [
                def(&format!("r.misc.{file}.find"), &[h, "cp"], "ok cp"),
                def(
                    "r.net.guess",
                    &["h", "log", "buf", "cp"],
                    &format!("do\n  let res ← misc.{file}.find buf cp\n  ok (res, h)"),
                ),
            ]
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
        };
        let found = |defs| partner(&c, "mp_guess", "r.misc.guess.mp_guess", &defs).is_some();
        assert!(found(defs("guess", "buf")));
        // One of another file, and one that takes the world itself.
        assert!(!found(defs("other", "buf")));
        assert!(!found(defs("guess", "h")));
    }

    #[test]
    fn a_c_function_that_does_not_log_keeps_its_name() {
        let c = def("C.mp_guess", &[], "    return cp_v");
        assert_eq!(
            partner(&c, "mp_guess", "r.misc.guess.mp_guess", &port(LOGGING)),
            None
        );
    }

    #[test]
    fn an_answer_takes_the_logging_functions_own_parameters_after_the_world() {
        let of = |params: &[&str], call: &str| {
            let d = def("r.f", params, &format!("do\n  let r ← {call}\n  ok (r, h)"));
            answer(&d).map(str::to_owned)
        };
        assert_eq!(of(&["h", "buf"], "g buf").as_deref(), Some("g"));
        assert_eq!(of(&["i", "h", "log", "buf"], "g buf").as_deref(), Some("g"));
        // The world itself, and a function that takes none.
        assert_eq!(of(&["h", "buf"], "g h buf"), None);
        assert_eq!(of(&["i", "h", "buf"], "g h buf"), None);
        assert_eq!(of(&["i", "buf"], "g buf"), None);
    }
}
