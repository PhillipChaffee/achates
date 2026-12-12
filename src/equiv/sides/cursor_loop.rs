//! The loop template for a cursor the loop moves forward
//! (`Equiv/CursorLoop.lean`): a C function whose one argument is a cursor
//! into a C string (`char **s`), given back, whose C side reaches one loop
//! that reads the byte at the cursor and moves it one byte on, and whose
//! port reaches one recursive function of the bytes and the position
//! (`json.c`'s `eat_ws`). The struct tier reads the cursor's members but
//! takes no loop; the script `cursor_loop` applies the loop rule with the
//! invariant `Equiv.Cursor.At`.

use std::collections::{BTreeMap, BTreeSet};

use super::{Scripted, Sides};
use crate::equiv::lean::Def;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::{Passed, Statement};

/// The module of the template's rule and script, and its file. Only the
/// theorems it scripts import it, and its text enters only their keys.
pub(super) const MODULE: (&str, &str) = ("Equiv.CursorLoop", "Equiv/CursorLoop.lean");

/// The Rust types of the loop function's parameters (the bytes and the
/// position) and of its result (the position it stops at).
const LOOP_PARAMS: [&str; 2] = ["Slice Std.U8", "Std.Usize"];
const POSITION: &str = "Result Std.Usize";

impl Sides {
    /// The script of the statement `st` of `rust`, if it is a cursor's
    /// loop the template takes; why not, in `reach`, when the statement
    /// has a cursor and a C loop but the rest does not fit. `c_reach` and
    /// `r_reach` are what the two sides reach.
    pub(super) fn cursor_loop_script(
        &self,
        st: &Statement,
        rust: &str,
        (c_reach, r_reach): (&BTreeSet<String>, &BTreeSet<String>),
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if !st.cursor() || reach.c_loop != CLoop::Untried {
            return None;
        }
        let fits = cursor_name(st)
            .and_then(|n| {
                one_c_loop(&self.c_defs, c_reach)?;
                gives_position(&self.r_defs, rust)?;
                Ok((n, rust_loop(&self.r_defs, r_reach)?))
            })
            .map(|(n, f)| Scripted {
                script: script(n, &f),
                folded: BTreeSet::from([f]),
                imports: BTreeSet::from([MODULE.0.to_owned()]),
            });
        match fits {
            Ok(s) => {
                reach.c_loop = CLoop::Template;
                Some(s)
            }
            Err(why) => {
                reach.c_loop = CLoop::NoTemplate(format!("cursor loop: {why}"));
                None
            }
        }
    }
}

/// The cursor's name, when it is the statement's only argument and is
/// given back.
fn cursor_name(st: &Statement) -> Result<&str, String> {
    match (st.passed.as_slice(), st.back.as_slice()) {
        ([(n, Passed::Cursor)], [0]) => Ok(n),
        _ => Err("the cursor is not the only argument, given back".to_owned()),
    }
}

/// Fails unless the C side reaches exactly one loop, and no recursion.
fn one_c_loop(c_defs: &BTreeMap<String, Def>, c_reach: &BTreeSet<String>) -> Result<(), String> {
    let bodies = || c_reach.iter().filter_map(|n| c_defs.get(n));
    let loops: usize = bodies().map(|d| d.body.matches("Fuel.mk").count()).sum();
    if loops == 1 && !bodies().any(Def::recursive) {
        Ok(())
    } else {
        Err(format!(
            "the C side reaches {loops} loops, or a recursion; the template takes one loop"
        ))
    }
}

/// Fails unless the port `rust` gives back the position alone.
fn gives_position(r_defs: &BTreeMap<String, Def>, rust: &str) -> Result<(), String> {
    match r_defs.get(rust) {
        Some(d) if d.ret == POSITION => Ok(()),
        _ => Err(format!("`{rust}` does not give back the position alone")),
    }
}

/// The one recursive Rust function the port reaches, if it takes the
/// bytes and the position and gives back a position.
fn rust_loop(r_defs: &BTreeMap<String, Def>, r_reach: &BTreeSet<String>) -> Result<String, String> {
    let loops: Vec<&Def> = r_reach
        .iter()
        .filter_map(|n| r_defs.get(n))
        .filter(|d| d.recursive())
        .collect();
    match loops.as_slice() {
        [d] if d.params.iter().map(|(_, t)| t.as_str()).eq(LOOP_PARAMS) && d.ret == POSITION => {
            Ok(d.name.clone())
        }
        [d] => Err(format!(
            "`{}` does not take the bytes and the position and give a position",
            d.name
        )),
        _ => Err(format!(
            "the port reaches {} recursive functions; the template takes one",
            loops.len()
        )),
    }
}

/// The script for the cursor `n` (the statement's binders are named after
/// it) and the port's loop function `f`.
fn script(n: &str, f: &str) -> String {
    format!("cursor_loop [UNFOLD] m b_{n} o_{n} s_{n} h_{n} h_{n}_str h_{n}_pos (loop := {f})")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn def(name: &str, params: &[(&str, &str)], ret: &str, body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    fn defs(ds: Vec<Def>) -> BTreeMap<String, Def> {
        ds.into_iter().map(|d| (d.name.clone(), d)).collect()
    }

    fn names(ns: &[&str]) -> BTreeSet<String> {
        ns.iter().map(|n| (*n).to_owned()).collect()
    }

    fn statement(passed: Vec<(String, Passed)>, back: Vec<usize>) -> Statement {
        Statement {
            shape: String::new(),
            text: String::new(),
            preconditions: Vec::new(),
            bstr_arg: false,
            cstr_arg: false,
            byte_arg: false,
            relations: Vec::new(),
            passed,
            result_struct: None,
            back,
        }
    }

    const LOOP_BODY: &str =
        "let c ← clib.cstr_at src pos\n  r.json.eat_ws_loop src pos1\npartial_fixpoint";

    #[test]
    fn the_script_names_the_cursors_binders_and_the_ports_loop() {
        let s = script("src", "r.json.eat_ws_loop");
        assert_eq!(
            s,
            "cursor_loop [UNFOLD] m b_src o_src s_src h_src h_src_str h_src_pos \
             (loop := r.json.eat_ws_loop)"
        );
    }

    #[test]
    fn only_a_lone_cursor_given_back_fits() {
        let lone = statement(vec![("src".into(), Passed::Cursor)], vec![0]);
        assert_eq!(cursor_name(&lone), Ok("src"));
        let not_back = statement(vec![("src".into(), Passed::Cursor)], vec![]);
        assert!(cursor_name(&not_back).is_err());
        let two = statement(
            vec![("src".into(), Passed::Cursor), ("c".into(), Passed::Scalar)],
            vec![0],
        );
        assert!(cursor_name(&two).is_err());
    }

    #[test]
    fn the_c_side_has_one_loop_and_no_recursion() {
        let one = defs(vec![def("C.f", &[], "M Unit", "forIn {n := Fuel.mk fuel}")]);
        assert!(one_c_loop(&one, &names(&["C.f"])).is_ok());
        let two = defs(vec![def(
            "C.f",
            &[],
            "M Unit",
            "forIn (Fuel.mk fuel) forIn (Fuel.mk fuel)",
        )]);
        assert!(one_c_loop(&two, &names(&["C.f"])).is_err());
        let rec = defs(vec![
            def("C.f", &[], "M Unit", "forIn (Fuel.mk fuel)"),
            def("C.g", &[], "M Unit", "C.g fuel"),
        ]);
        assert!(one_c_loop(&rec, &names(&["C.f", "C.g"])).is_err());
    }

    #[test]
    fn the_port_gives_the_position_back_alone() {
        let r = defs(vec![
            def(
                "r.f",
                &[("s", "Slice Std.U8"), ("p", "Std.Usize")],
                POSITION,
                "r.g s p",
            ),
            def(
                "r.h",
                &[("s", "Slice Std.U8"), ("p", "Std.Usize")],
                "Result (Bool × Std.Usize)",
                "",
            ),
        ]);
        assert!(gives_position(&r, "r.f").is_ok());
        assert!(gives_position(&r, "r.h").is_err());
        assert!(gives_position(&r, "r.missing").is_err());
    }

    #[test]
    fn the_port_reaches_one_loop_of_the_bytes_and_the_position() {
        let p = [("src", "Slice Std.U8"), ("pos", "Std.Usize")];
        let r = defs(vec![
            def("r.json.eat_ws", &p, POSITION, "r.json.eat_ws_loop src pos"),
            def("r.json.eat_ws_loop", &p, POSITION, LOOP_BODY),
        ]);
        let reach = names(&["r.json.eat_ws", "r.json.eat_ws_loop"]);
        assert_eq!(rust_loop(&r, &reach), Ok("r.json.eat_ws_loop".to_owned()));
        assert!(rust_loop(&r, &names(&["r.json.eat_ws"])).is_err());
        let other = defs(vec![def(
            "r.json.eat_ws_loop",
            &[
                ("src", "Slice Std.U8"),
                ("pos", "Std.Usize"),
                ("c", "Std.U8"),
            ],
            POSITION,
            LOOP_BODY,
        )]);
        assert!(rust_loop(&other, &names(&["r.json.eat_ws_loop"])).is_err());
    }
}
