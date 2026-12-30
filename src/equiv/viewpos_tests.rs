#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Proto, Statement, StructArgs, statement};
use crate::equiv::lean::Def;

const CUT: &str = "ptr<ptr<const unsigned char:u8>>";

fn def(name: &str, params: &[(&str, &str)], ret: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
            .collect(),
        ret: ret.to_owned(),
        body: String::new(),
        axiom: false,
        text: String::new(),
    }
}

/// `int width(<strings>, const unsigned char **cut_pos)` against a port
/// that takes the strings' slices and a position, and returns `ret`.
fn state(strings: &[&str], ret: &str) -> Result<Statement, String> {
    let mut c = vec![("fuel", "Nat")];
    c.extend(strings.iter().map(|s| (*s, "Agg")));
    c.push(("cut_pos", "Ptr"));
    let mut r: Vec<(&str, &str)> = strings.iter().map(|s| (*s, "Slice Std.U8")).collect();
    r.push(("cut_pos", "Std.Usize"));
    let mut params = vec!["struct bstr".to_owned(); strings.len()];
    params.push(CUT.to_owned());
    let proto = Proto {
        params,
        ret: "int:i32".to_owned(),
    };
    statement(
        "t",
        &def("C.width", &c, "M I32"),
        &proto,
        &def("R.width", &r, ret),
        None,
        false,
        &StructArgs::new(),
    )
}

const RET: &str = "Result (Std.I32 × Std.Usize)";

#[test]
fn a_position_comes_back_as_a_pointer_into_the_bytes_or_as_it_was() {
    let st = state(&["str"], RET).unwrap();
    let has = |s: &str| assert!(st.text.contains(s), "{}", st.text);
    has("(x_cut_pos : Aeneas.Std.Usize) (h_cut_pos : Equiv.PtrSlot m cut_pos)");
    has("(h_cut_pos_str : Equiv.OtherView cut_pos str)");
    has("Equiv.UnchangedIn m m' [(cut_pos, 8)]");
    has("Equiv.PosAfter m m' cut_pos str x_cut_pos y.2");
    has("(R.width s_str x_cut_pos)");
}

#[test]
fn a_position_the_port_loses_has_no_template() {
    let why = state(&["str"], "Result Std.I32").unwrap_err();
    assert!(why.contains("does not return the position"), "{why}");
}

#[test]
fn a_position_into_one_of_two_strings_has_no_template() {
    let why = state(&["a", "b"], RET).unwrap_err();
    assert!(why.contains("which bytes `cut_pos`"), "{why}");
}
