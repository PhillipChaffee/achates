use std::collections::BTreeMap;

use super::{Linked, Passed, STRING, Site, WRITERS, Writer, objects, ops, script};
use crate::equiv::calls::Summary;
use crate::equiv::lean::{self, Def};

const JSON_C: &str = include_str!("../../../pilot/misc/Misc/Misc/Json_c.lean");

const PRINT: (&str, &str) = ("contract_vsnprintf", "contract_vsnprintf_va");

fn body(text: &str, name: &str) -> Def {
    lean::parse(text)
        .into_iter()
        .find(|d| d.name.ends_with(&format!(".{name}")))
        .expect("the function")
}

/// The writer that takes the function `name` of `text`.
fn taker(text: &str, name: &str) -> Option<&'static Writer> {
    let done = ops(&body(text, name).body);
    WRITERS
        .iter()
        .find(|t| t.ops.split_whitespace().eq(done.iter()))
}

fn summary(name: &str) -> Summary {
    let text =
        format!("theorem {name} (m : Achates.Mem) :\n    Equiv.Equal {name} := by\n  TACTIC\n");
    Summary::of(name, &text, "its_proof".to_owned(), vec![], name).expect("a summary")
}

/// The script of `t` for the parameters, callees and static objects
/// named.
fn scripted(t: &Writer, params: &[&str], callees: &[&str], objects: &[&str]) -> Option<String> {
    let passed: Vec<(String, Passed)> = params
        .iter()
        .zip(t.passed)
        .map(|(n, k)| ((*n).to_owned(), *k))
        .collect();
    let callees: Vec<Summary> = callees.iter().map(|n| summary(n)).collect();
    let linked = Linked::default();
    let site = Site {
        passed: &passed,
        callees: &callees,
        rust: "r.f",
        r_defs: &BTreeMap::new(),
        tables: &BTreeMap::new(),
        init: "S.init",
        host: &linked.host,
        contracts: &linked.rust,
        moved: false,
    };
    script(t, &site, objects, PRINT)
}

const STATICS: [&str; 7] = [
    "S.g_Misc_Json_c_special_escape",
    "S.str_88",
    "S.str_90",
    "S.str_91",
    "S.str_92",
    "S.str_93",
    "S.str_94",
];

fn statics() -> Vec<String> {
    STATICS.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn the_writer_of_a_string_takes_the_function_it_was_written_for() {
    let t = taker(JSON_C, "write_json_str").expect("a writer");
    assert_eq!(t.module, STRING);
    let statics = statics();
    let used = objects(&body(JSON_C, "write_json_str").body, &statics);
    let s = scripted(
        t,
        &["b", "str"],
        &["bstr0", "bstr_xappend", "bstr_xappend_asprintf"],
        &used,
    )
    .expect("a script");
    assert!(s.contains("have h_bstr_xappend_asprintf "), "{s}");
    let end = "sim_write_str buf h_b h_b_fits str h_str s_str small h_str_small apart h_b_str \
               room h_b_room heap h_b_heap statics h_statics append h_bstr_xappend whole h_bstr0 \
               print h_bstr_xappend_asprintf by contract_vsnprintf contract_vsnprintf_va quote \
               S.str_90 quoted S.str_91 slashed S.str_92 letter S.str_93 hex S.str_94 table \
               S.g_Misc_Json_c_special_escape";
    assert!(s.ends_with(end), "{s}");
}

#[test]
fn another_c_side_is_not_the_writer_s() {
    // Another comparison with the quote, and the last quote left out.
    let last = "    Misc.Bstr_c.bstr_xappend fuel Ptr.null b_v t46\n";
    for (from, to) in [("!= (34 : I32)", "< (34 : I32)"), (last, "")] {
        assert!(JSON_C.contains(from), "{from}");
        assert!(taker(&JSON_C.replace(from, to), "write_json_str").is_none());
    }
}

#[test]
fn a_literal_more_or_less_is_no_script() {
    let t = taker(JSON_C, "write_json_str").expect("a writer");
    let all = statics();
    let used = objects(&body(JSON_C, "write_json_str").body, &all);
    let callees = ["bstr0", "bstr_xappend", "bstr_xappend_asprintf"];
    assert_eq!(scripted(t, &["b", "str"], &callees, &used[..5]), None);
    assert_eq!(scripted(t, &["b", "str"], &callees[..2], &used), None);
}
