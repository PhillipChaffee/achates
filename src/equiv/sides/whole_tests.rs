//! Tests of the goals written out whole.

#![expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::{COMMON, Library, Marks, WHOLES, Whole, literals, needed_by, own_rules, whole};
use crate::equiv::calls::Summary;
use crate::equiv::lean::{self, Def};

fn def(name: &str, params: &[(&str, &str)], body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: params
            .iter()
            .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
            .collect(),
        ret: String::new(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

#[test]
fn a_goal_takes_a_function_by_its_types_and_operations() {
    let body = "  let mut s_v : Ptr := s\n  let mut b_v : Ptr := b\n  let mut n_v : I32 := n\n  \
                let t1 : Ptr ← Ptr.add s_v 1 80\n  let t2 : Ptr ← Mem.load Ptr t1\n  \
                let mut c : Ptr := t2\n  Ext.avio_write.call c b_v n_v\n  \
                Ext.avio_flush.call c\n  let t3 : Ptr ← Ptr.add c 1 84\n  \
                let t4 : I32 ← Mem.load I32 t3\n  if (t4 != 0) then\n    \
                return (SInt.ofInt 32 (-1))\n  return n_v\n";
    let c = [("fuel", "Nat"), ("s", "Ptr"), ("b", "Ptr"), ("n", "I32")];
    let r = [
        ("hostHostInst", "host.Host H"),
        ("h", "H"),
        ("s", "stream_h.Stream"),
        ("buffer", "Slice Std.U8"),
        ("len", "Std.I32"),
    ];
    let (c_def, r_def) = (def("S.put", &c, body), def("r.put", &r, ""));
    assert!(whole(&c_def, &r_def).is_some_and(|w| w.tactic.contains("lavf_writes")));
    // One operation more, or another type, is another function.
    let more = def("S.put", &c, &format!("{body}  Ext.avio_flush.call c\n"));
    assert!(whole(&more, &r_def).is_none());
    assert!(whole(&c_def, &def("r.put", &r[..4], "")).is_none());
}

#[test]
fn a_name_that_is_not_there_is_said() {
    let marks = Marks(vec![("C".to_owned(), "S.f".to_owned())]);
    assert_eq!(marks.fill("(@C@ fuel)"), Ok("(S.f fuel)".to_owned()));
    assert_eq!(
        marks.fill("@C@ by @S0@"),
        Err("nothing for `S0`".to_owned())
    );
}

/// The goals of each list a selection takes its own from.
const LISTS: [&[Whole]; 2] = [&WHOLES, &COMMON];

#[test]
fn every_goal_names_a_module_that_is_there() {
    let all = || LISTS.into_iter().flatten();
    assert!(all().all(|w| !w.preconditions.is_empty()));
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("equiv");
    for (module, file) in all().flat_map(|w| w.modules) {
        // The relations of a folder's own are in the folder of its proofs.
        let from = match module.split_once('.') {
            Some(("StreamEquiv", _)) => "stream/",
            Some(("CommonEquiv", _)) => "common/",
            _ => "",
        };
        assert_eq!(format!("{from}{}.lean", module.replace('.', "/")), *file);
        assert!(root.join(file).is_file(), "{file}");
    }
}

#[test]
fn leans_own_at_sign_is_no_mark() {
    let marks = Marks(vec![("S0".to_owned(), "h_g".to_owned())]);
    assert_eq!(
        marks.fill("exact @Equiv.f _ (@h_x a) @S0@"),
        Ok("exact @Equiv.f _ (@h_x a) h_g".to_owned())
    );
}

#[test]
fn the_literals_are_in_the_order_of_their_first_use() {
    let body =
        "  let t1 : Ptr ← f Statics.str_12 Statics.str_3\n  g Statics.str_12 Statics.str_1\n";
    assert_eq!(
        literals(body),
        ["Statics.str_12", "Statics.str_3", "Statics.str_1"]
    );
}

#[test]
fn a_script_runs_without_the_rules_of_the_goals_modules() {
    let text = "theorem g (m : Achates.Mem) :\n    Equiv.Equal (fun r m' y => y = r)\n      \
                (fun fuel => C fuel) m\n      (r.g) := by\n  TACTIC\n";
    let h = Summary::of("g", text, "one\ntwo".to_owned(), Vec::new(), "r.g").expect("a theorem");
    let h = own_rules(
        h,
        &[("Equiv.A", "Equiv/A.lean"), ("Equiv.B", "Equiv/B.lean")],
    );
    assert_eq!(h.tactic, "own_rules [Equiv.A, Equiv.B] =>\n  one\n  two");
    assert_eq!(h.imports, ["Equiv.OwnRules"]);
}

#[test]
fn a_binder_that_only_a_function_with_a_hypothesis_needs_is_free() {
    let text = "namespace S.S_x_c\n\n\
                def read [Ext.open] [Ext.close] (fuel : Nat) (p : Ptr) : M Ptr := do\n  \
                Ext.open.call p\n  Ext.close.call p\n  return p\n\n\
                def cb [Ext.poll] (fuel : Nat) (p : Ptr) : M I32 := do\n  \
                Ext.poll.call p\n\n\
                def helper [Ext.close] (fuel : Nat) (p : Ptr) : M Unit := do\n  \
                Ext.close.call p\n\n\
                def top [Ext.open] [Ext.close] [Ext.poll] (fuel : Nat) (p : Ptr) : M Ptr := do\n  \
                helper fuel p\n  let t1 : Ptr ← Ptr.fn \"S.S_x_c.cb\"\n  read fuel p\n\n\
                end S.S_x_c\n";
    let defs = lean::parse(text);
    let defs = defs.into_iter().map(|d| (d.name.clone(), d)).collect();
    let lib = Library::new("S", defs, "");
    let top = lib.defs.get("S.S_x_c.top").expect("top");
    let free =
        |given: &[&str]| -> Vec<String> { needed_by(given, top, &lib).into_iter().collect() };
    // `helper` closes too, and the address of `cb` is no call of it.
    assert_eq!(free(&[".S_x_c.read"]), ["Ext.open", "Ext.poll"]);
    assert_eq!(
        free(&[".S_x_c.read", ".S_x_c.helper"]),
        ["Ext.close", "Ext.open", "Ext.poll"]
    );
    assert!(free(&[]).is_empty());
}

#[test]
fn a_term_given_a_callee_is_one_the_statement_binds() {
    for w in LISTS.into_iter().flatten() {
        let mut seen = std::collections::BTreeSet::new();
        for (c, term) in w.given.iter().copied().flatten() {
            assert!(seen.insert(*c), "{c} has two terms");
            let head = term.split(' ').next().unwrap_or_default();
            let binder = head.split('.').next().unwrap_or_default();
            assert!(
                *term == "_"
                    || head.starts_with("Equiv.")
                    || w.statement.contains(&format!("({binder} : ")),
                "no binder `{binder}` in the statement of {}",
                w.shape
            );
        }
    }
}

#[test]
fn no_two_goals_take_the_same_functions() {
    for list in LISTS {
        for (i, a) in list.iter().enumerate() {
            for b in list.iter().skip(i + 1) {
                assert!(
                    (a.ops, a.c, a.rust) != (b.ops, b.c, b.rust),
                    "{} and {}",
                    a.shape,
                    b.shape
                );
            }
        }
    }
}
