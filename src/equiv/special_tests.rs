#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::{BTreeMap, BTreeSet};

use super::*;
use crate::equiv::structs::Member;

const PORT: &str = "namespace r\n\n\
    inductive backend.SpecialArg where\n\
    | Null : backend.SpecialArg\n\
    | Bstr : alloc.vec.Vec Std.U8 → backend.SpecialArg\n\
    | Concat : alloc.vec.Vec stream_h.Stream → backend.SpecialArg\n\n\
    structure stream_h.StreamOpenArgs where\n  \
    url : alloc.vec.Vec Std.U8\n  \
    special_arg : backend.SpecialArg\n\n";

fn host() -> Record {
    let member = |name: &str, ty: &str, byte| Member {
        name: name.to_owned(),
        ty: ty.to_owned(),
        byte,
        bits: None,
    };
    Record {
        tag: "stream_open_args".to_owned(),
        size: 48,
        align: 8,
        members: vec![
            member("url", "ptr<const char:i8>", 16),
            member("special_arg", "ptr<void>", 40),
        ],
        owner: None,
    }
}

fn stream_relation() -> Relation {
    Relation {
        name: "Rel_stream".to_owned(),
        apart: "Apart_stream".to_owned(),
        own: None,
        text: String::new(),
        maps: BTreeMap::new(),
        size: 224,
    }
}

fn made(relations: &[Relation]) -> (Option<Relation>, SpecialArg) {
    let defs = BTreeMap::new();
    let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
    let port = Port {
        text: PORT,
        root: "r",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    };
    relate(&host(), "stream_h.StreamOpenArgs", &port, relations, "N").expect("special")
}

fn def(name: &str, body: &str) -> Def {
    Def {
        name: name.to_owned(),
        params: Vec::new(),
        ret: "M I32".to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: String::new(),
    }
}

fn statement() -> Statement {
    Statement {
        shape: "struct arguments, scalar result".to_owned(),
        text: "theorem open2 (m : Achates.Mem) (args : Achates.Ptr) (v_args : T) \
               (h_args : N.Rel_stream_open_args m args v_args) :\n    \
               Equiv.Equal (fun r m' y => True)\n      (fun fuel => C.open2 fuel args) m\n      \
               (f v_args) := by\n  TACTIC\n"
            .to_owned(),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: vec!["N.Rel_stream_open_args".to_owned()],
        passed: vec![("args".to_owned(), Passed::Struct)],
        result_struct: None,
        back: vec![0],
    }
}

/// The C side of `stream_memory.c`'s `open2`: it reads the member.
const C_READS: &str =
    "    let t9 : Ptr ← Ptr.add args_v 1 40\n    let t10 : Agg ← Mem.loadAgg t9 16 8\n";

/// The port's side: it panics on a list of streams.
const R_PANICS: &str = "  match args.special_arg with\n  \
                        | backend.SpecialArg.Null => ok 0\n  \
                        | backend.SpecialArg.Bstr arg => ok 1\n  \
                        | backend.SpecialArg.Concat _ => fail panic\n";

#[test]
fn the_member_relates_each_variant_to_what_its_record_holds() {
    let (relation, sp) = made(&[stream_relation()]);
    let text = relation.expect("relation").text;
    assert!(
        text.contains(
            "def Special_stream_open_args (m : Achates.Mem) (p : Achates.Ptr) \
             (v : r.backend.SpecialArg) : Prop :=\n  match v with\n  \
             | .Null => Equiv.FieldIs m p 40 Achates.Ptr .null\n  \
             | .Bstr b => ∃ q, Equiv.FieldIs m p 40 Achates.Ptr q ∧ Equiv.BstrField m q 0 b.val\n  \
             | .Concat l => ∃ q, Equiv.FieldIs m p 40 Achates.Ptr q ∧ \
             Equiv.PtrArray N.Rel_stream m q 0 8 l.val\n"
        ),
        "{text}"
    );
    assert_eq!(sp.rel, "N.Rel_stream_open_args");
    assert_eq!(sp.byte, 40);
    let pred = sp.pred.expect("pred");
    assert_eq!(pred.name, "N.Special_stream_open_args");
    assert_eq!(pred.field, "special_arg");
    assert_eq!(pred.en, "r.backend.SpecialArg");
}

#[test]
fn a_variant_of_structs_no_relation_relates_has_no_predicate() {
    let (relation, sp) = made(&[]);
    assert!(relation.is_none());
    assert!(sp.pred.unwrap_err().contains("Concat"));
}

#[test]
fn a_record_with_no_such_member_has_none() {
    let defs = BTreeMap::new();
    let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
    let port = Port {
        text: PORT,
        root: "r",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    };
    let mut other = host();
    other.tag = "stream".to_owned();
    assert!(relate(&other, "stream_h.Stream", &port, &[], "N").is_none());
}

#[test]
fn a_theorem_whose_c_side_reads_the_member_takes_it_and_what_the_port_panics_on() {
    let (_, sp) = made(&[stream_relation()]);
    let mut st = statement();
    let c = def("C.open2", C_READS);
    admit(
        &mut st,
        (&c, &BTreeMap::new()),
        &def("r.open2", R_PANICS),
        &[sp],
    )
    .expect("admitted");
    assert!(
        st.text.contains(
            "(h_args : N.Rel_stream_open_args m args v_args) \
             (h_args_special : N.Special_stream_open_args m args v_args.special_arg) \
             (h_args_not_concat : ∀ x, v_args.special_arg ≠ r.backend.SpecialArg.Concat x) :\n"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.relations,
        ["N.Rel_stream_open_args", "N.Special_stream_open_args"]
    );
    assert_eq!(st.preconditions.len(), 2);
}

#[test]
fn a_theorem_whose_c_side_does_not_read_the_member_is_unchanged() {
    let (_, sp) = made(&[stream_relation()]);
    let mut st = statement();
    let before = st.text.clone();
    let c = def("C.open2", "    let t9 : Ptr ← Ptr.add args_v 1 16\n");
    admit(
        &mut st,
        (&c, &BTreeMap::new()),
        &def("r.open2", R_PANICS),
        &[sp],
    )
    .expect("admitted");
    assert_eq!(st.text, before);
}

#[test]
fn a_member_with_no_predicate_leaves_a_theorem_that_reads_it_without_a_template() {
    let (_, sp) = made(&[]);
    let mut st = statement();
    let c = def("C.open2", C_READS);
    let why = admit(
        &mut st,
        (&c, &BTreeMap::new()),
        &def("r.open2", R_PANICS),
        &[sp],
    )
    .unwrap_err();
    assert!(why.starts_with("`args`'s member at byte 40: "), "{why}");
}

#[test]
fn a_theorem_that_may_take_a_list_and_calls_through_pointers_has_no_template() {
    let (_, sp) = made(&[stream_relation()]);
    let mut st = statement();
    let r = def("r.open2", &R_PANICS.replace("Concat _", "Bstr _"));
    let c = def(
        "C.open2",
        &format!("{C_READS}    let t11 : I64 ← C.stream_get_size fuel t10\n"),
    );
    let mut callee = def(
        "C.stream_get_size",
        "    let t5 : I64 ← Ext.«long(*)(struct_stream*)».call t4 s_v\n",
    );
    callee.text = callee.body.clone();
    let defs = BTreeMap::from([("C.stream_get_size".to_owned(), callee)]);
    let why = admit(&mut st, (&c, &defs), &r, std::slice::from_ref(&sp)).unwrap_err();
    assert!(why.contains("may hold `Concat`'s structs"), "{why}");
    let mut st = statement();
    admit(&mut st, (&c, &BTreeMap::new()), &r, &[sp]).expect("no call through a pointer");
    assert!(st.text.contains("h_args_not_bstr"), "{}", st.text);
}

#[test]
fn a_variant_has_an_arm_only_for_the_payload_of_its_case() {
    let list = || Case::Structs {
        record: "stream",
        list: 0,
        count: 8,
    };
    let has = |case: &Case, payload: Option<&str>| {
        arm(case, payload, 40, &[stream_relation()], "N").is_some()
    };
    let (bytes, structs) = ("alloc.vec.Vec Std.U8", "alloc.vec.Vec stream_h.Stream");
    assert!(has(&Case::Null, None) && !has(&Case::Null, Some(bytes)));
    assert!(has(&Case::Bstr, Some(bytes)) && !has(&Case::Bstr, Some(structs)));
    assert!(!has(&Case::Bstr, None));
    assert!(has(&list(), Some(structs)) && !has(&list(), Some("stream_h.Stream")));
    assert!(!has(&list(), None));
}
