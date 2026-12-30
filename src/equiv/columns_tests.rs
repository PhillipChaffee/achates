#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::super::{Proto, Statement, StructArgs, statement};
use crate::equiv::lean::Def;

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

/// `int split(char **line, char *cols[4])` against a port that takes the
/// Rust parameters `line` and an array, and returns `ret`.
fn state(line: &[(&str, &str)], ret: &str) -> Result<Statement, String> {
    let mut r = line.to_vec();
    r.push(("cols", "Array Std.Usize 4#usize"));
    statement(
        "t",
        &def(
            "C.split",
            &[("fuel", "Nat"), ("line", "Ptr"), ("cols", "Ptr")],
            "M I32",
        ),
        &Proto {
            params: vec!["ptr<ptr<char:i8>>".to_owned(); 2],
            ret: "int:i32".to_owned(),
        },
        &def("R.split", &r, ret),
        None,
        false,
        &StructArgs::new(),
    )
}

const CURSOR: [(&str, &str); 2] = [("data", "Slice Std.U8"), ("ptr", "Std.Usize")];

#[test]
fn the_array_comes_back_as_offsets_into_the_cursors_string() {
    let st = state(
        &CURSOR,
        "Result (Std.I32 × Std.Usize × (Array Std.Usize 4#usize))",
    )
    .unwrap();
    let has = |s: &str| assert!(st.text.contains(s), "{}", st.text);
    has("(x_cols : Aeneas.Std.Array Aeneas.Std.Usize 4#usize) (h_cols : Equiv.PtrSlots m cols 4)");
    has("(h_line_cols : Equiv.ApartAt line 8 cols 32)");
    has("(h_cols_away : Equiv.ApartAt cols 32 (.obj b_line o_line) (s_line.length + 1))");
    has("Equiv.UnchangedIn m m' [(line, 8), (cols, 32)]");
    has("Equiv.ColumnsAre m m' cols b_line o_line x_cols.val y.2.2.val");
    has("(R.split s_line pos_line x_cols)");
}

#[test]
fn an_array_the_port_loses_has_no_template() {
    let why = state(&CURSOR, "Result (Std.I32 × Std.Usize)").unwrap_err();
    assert!(why.contains("does not give the offsets"), "{why}");
}
