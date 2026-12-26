use super::*;
use crate::equiv::tree::{Payload, Variant};

fn tree() -> Tree {
    Tree {
        tag: "n".to_owned(),
        rust: "r.N".to_owned(),
        size: 16,
        align: 8,
        kind_at: 8,
        kind_ty: "U32".to_owned(),
        variants: vec![Variant {
            name: "None".to_owned(),
            constant: "F_NONE".to_owned(),
            tag: 0,
            payload: Payload::Unit,
        }],
        list: None,
        whole: None,
        consts: Vec::new(),
    }
}

fn names() -> Names {
    Names {
        ns: "Equiv.Gen".to_owned(),
        c_fn: "M.one".to_owned(),
        r_fn: "r.one".to_owned(),
        parent: "up".to_owned(),
        dst: "dst".to_owned(),
        src: "src".to_owned(),
    }
}

fn two(name: &str) -> Two {
    Two {
        c: format!("M.{name}"),
        rust: format!("r.{name}"),
    }
}

fn values(of_list: bool) -> Values {
    Values {
        value: two("one"),
        list: two("many"),
        of_list,
        name: two("word"),
        string: two("quoted"),
        eat: "M.eat".to_owned(),
        space: "M.space".to_owned(),
        oom: "M.oom".to_owned(),
        places: ["S.str_2".to_owned(), "S.str_3".to_owned()],
        words: ["S.lit_4", "S.lit_5", "S.lit_6"].map(str::to_owned),
        classes: "[M.Ext.strtod]".to_owned(),
        c_root: "M".to_owned(),
        r_root: "r".to_owned(),
        init: "S.init".to_owned(),
        escapes: "r.unescape".to_owned(),
    }
}

#[test]
fn the_steps_prove_each_reader_from_the_other_with_the_callees_theorems() {
    let haves = ("have h_eat := by\n  its_proof\n", "have h_space := q\n");
    let s = aux("one", &tree(), &names(), &values(false), haves);
    assert_eq!(s.matches(STEP_BUDGET).count(), 4);
    for part in [
        "theorem one.more [M.Ext.strtod] :",
        "read_fuel_mono M.one M.many by h_name h_str h_ws h_eat",
        ":= by\n  have h_eat := by\n    its_proof\n  have h_space := q\n  have eat := h_eat",
        "sim_read_list M.many r.many Equiv.Gen.Rel_n S.init M.oom S.str_2 S.str_3",
        "sim_read_value M.one r.one M.many r.many Equiv.Gen.Rel_n S.init S.lit_4 S.lit_5 S.lit_6",
        "(hloc : Equiv.Contract.errnoWord e M.Ext.«__errno_location».call)",
        "(fun s => r.clib.strtoll s 0#i32))",
    ] {
        assert!(s.contains(part), "{part}: {s}");
    }
    assert!(
        !s.contains('@') || !s.split('@').any(|w| w.chars().all(char::is_uppercase)),
        "{s}"
    );
}

#[test]
fn the_script_takes_the_half_of_the_induction_that_the_theorem_is_about() {
    let one = script(
        "one",
        &tree(),
        &names(),
        &values(false),
        "deep",
        "have h_word := p\n",
    );
    assert!(one.starts_with("have h_word := p\nhave hid : "), "{one}");
    assert!(
        one.contains("contract_strtod_errno h hstr)).1\n  deep m up dst src v_dst b_src"),
        "{one}"
    );
    assert!(one.contains("(Equiv.Read.EscapeRoom r.unescape)"), "{one}");
    let many = script("many", &tree(), &names(), &values(true), "deep", "");
    assert!(many.contains("h hstr)).2\n"), "{many}");
}

#[test]
fn the_contracts_are_about_the_word_that_the_statement_binds() {
    let b = binders("M", "r");
    assert!(
        b.contains("[M.Ext.strtod] (contract_strtod_errno : "),
        "{b}"
    );
    assert_eq!(b.matches("p_errno").count(), 3, "{b}");
    assert!(
        words()
            .iter()
            .zip(["contract_errno", "strtoll", "strtod"])
            .all(|(w, n)| w.contains(n))
    );
}
