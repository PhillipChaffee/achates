#![expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;

use super::*;
use crate::equiv::shape::StructArg;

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

/// The C side of an open: the record allocated under the struct.
const C_OPEN: &str = "    let t10 : Ptr ← Talloc.ta_zalloc_size s_v (16 : U64)\n\
                      \x20   Talloc.ta_set_parent t14 p_1\n";

/// The port's side: the state kept in the struct next to `STREAM_OK`.
const R_OPEN: &str = "  ok (stream_h.STREAM_OK, stream_h.Stream.mk s.info\n    \
                      backend.FillBufferFn.BsFillBuffer (backend.Priv.Bstr { data }) s.url)\n";

fn structs() -> StructArgs {
    let backend = BackendArg {
        pred: "N.Backend_stream_bstr".to_owned(),
        rel: Some("N.Rel_priv_stream_bstr".to_owned()),
        takes: None,
        field: "priv_".to_owned(),
        variant: "backend.Priv.Bstr".to_owned(),
        matchers: Vec::new(),
    };
    let arg = StructArg {
        rel: "N.Rel_stream".to_owned(),
        rust: "r.stream_h.Stream".to_owned(),
        size: 224,
        apart: "N.Apart_stream".to_owned(),
        own: Some("N.Own_stream".to_owned()),
        backends: BTreeMap::from([("stream_bstr".to_owned(), backend)]),
    };
    StructArgs {
        relations: BTreeMap::from([(
            ("stream".to_owned(), "r.stream_h.Stream".to_owned()),
            Ok(arg),
        )]),
        ..StructArgs::new()
    }
}

fn statement() -> Statement {
    Statement {
        shape: "struct arguments, scalar result".to_owned(),
        text: "/-- doc -/\ntheorem stream_bstr_open2 (m : Achates.Mem) (s : Achates.Ptr) \
               (v_s : T) (h_s : N.Rel_stream m s v_s) (h_s_own : N.Own_stream m s v_s) :\n    \
               Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 224)] ∧ \
               y.1 = (Equiv.i32 r) ∧ N.Rel_stream m' s y.2)\n      \
               (fun fuel => S.C.stream_bstr_open2 fuel s) m\n      (f v_s) := by\n  TACTIC\n"
            .to_owned(),
        preconditions: Vec::new(),
        bstr_arg: false,
        cstr_arg: false,
        byte_arg: false,
        relations: vec!["N.Rel_stream".to_owned()],
        passed: vec![("s".to_owned(), Passed::Struct)],
        result_struct: None,
        back: vec![0],
    }
}

#[test]
fn an_open_keeps_what_it_allocates_and_runs_on_its_backend_after() {
    let mut st = statement();
    let (c, r) = (def("S.C.stream_bstr_open2", C_OPEN), def("r.open2", R_OPEN));
    open(&mut st, (&c, &BTreeMap::new()), &r, &structs(), "r");
    assert!(opens(&st));
    assert!(
        st.text.contains(
            "(fun r m' y => Equiv.Opened m m' s [(s, 224)] ∧ y.1 = (Equiv.i32 r) ∧ \
             N.Rel_stream m' s y.2 ∧ (y.1 = r.stream_h.STREAM_OK → \
             N.Backend_stream_bstr m' s y.2))\n      (fun fuel =>"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.relations,
        [
            "N.Rel_stream",
            "N.Backend_stream_bstr",
            "N.Rel_priv_stream_bstr"
        ]
    );
    let names = unfold(&st, &structs(), "r");
    assert!(names.contains(&"r.backend.Priv.Bstr.injEq".to_owned()));
    assert!(names.contains(&"Equiv.run_load_wr_agg".to_owned()));
}

#[test]
fn an_open_whose_port_keeps_no_state_claims_only_the_frame() {
    let mut st = statement();
    let c = def("S.C.open2", C_OPEN);
    let r = def("r.open2", "  ok (stream_h.STREAM_OK, s)\n");
    open(&mut st, (&c, &BTreeMap::new()), &r, &structs(), "r");
    assert!(st.text.contains(
        "(fun r m' y => Equiv.Opened m m' s [(s, 224)] ∧ y.1 = (Equiv.i32 r) ∧ \
         N.Rel_stream m' s y.2)\n"
    ));
    assert_eq!(st.relations, ["N.Rel_stream"]);
    assert!(
        !unfold(&st, &structs(), "r")
            .iter()
            .any(|n| n.ends_with(".injEq"))
    );
}

#[test]
fn an_open_on_a_backend_whose_predicate_takes_the_worlds_value_claims_only_the_frame() {
    let mut st = statement();
    let (c, r) = (def("S.C.open_cb", C_OPEN), def("r.open_cb", R_OPEN));
    let mut structs = structs();
    for arg in structs.relations.values_mut().flatten() {
        for b in arg.backends.values_mut() {
            b.takes = Some(crate::equiv::world::Takes::Callbacks);
        }
    }
    open(&mut st, (&c, &BTreeMap::new()), &r, &structs, "r");
    assert!(
        st.text.contains(
            "(fun r m' y => Equiv.Opened m m' s [(s, 224)] ∧ y.1 = (Equiv.i32 r) ∧ \
             N.Rel_stream m' s y.2)\n"
        ),
        "{}",
        st.text
    );
    assert_eq!(st.relations, ["N.Rel_stream"]);
}

#[test]
fn a_call_that_allocates_under_no_argument_keeps_its_frame() {
    let before = statement();
    let mut st = statement();
    let c = def(
        "S.C.f",
        "    let t1 : Ptr ← Talloc.ta_zalloc_size ctx_v (16 : U64)\n",
    );
    open(
        &mut st,
        (&c, &BTreeMap::new()),
        &def("r.f", R_OPEN),
        &structs(),
        "r",
    );
    assert_eq!(st.text, before.text);
    assert!(!opens(&st));
}

#[test]
fn a_struct_not_given_back_is_not_opened() {
    let before = statement();
    let mut st = statement();
    st.back.clear();
    let (c, r) = (def("S.C.open2", C_OPEN), def("r.open2", R_OPEN));
    open(&mut st, (&c, &BTreeMap::new()), &r, &structs(), "r");
    assert_eq!(st.text, before.text);
}

#[test]
fn the_code_an_open_returns_is_the_constant_next_to_the_state() {
    assert_eq!(
        returned_with(R_OPEN, "backend.Priv.Bstr").as_deref(),
        Some("stream_h.STREAM_OK")
    );
    let literal = "  ok (1#i32, (backend.Priv.Bstr { data }))\n";
    assert_eq!(returned_with(literal, "backend.Priv.Bstr"), None);
    assert_eq!(returned_with(R_OPEN, "backend.Priv.File"), None);
    // `stream_slice.c`'s `open2`: a failure returns before the state is
    // kept, and a seek takes it before the return.
    let seeks = "  if i != stream_h.STREAM_OK\n  then ok (stream_h.STREAM_ERROR, h4, st1)\n  \
                 else\n    let (_, h4, st2) ← slice.seek h3 (stream_h.Stream.mk st1.info\n      \
                 (backend.Priv.Slicing (slice.Priv.mk 0#i64 inner)) st1.url) 0#i64\n    \
                 ok (stream_h.STREAM_OK, h4, st2)\n";
    assert_eq!(
        returned_with(seeks, "backend.Priv.Slicing").as_deref(),
        Some("stream_h.STREAM_OK")
    );
    let both = format!("{R_OPEN}{}", R_OPEN.replace("STREAM_OK", "STREAM_ERROR"));
    assert_eq!(returned_with(&both, "backend.Priv.Bstr"), None);
}

/// A C definition with the parameters `params` after its fuel.
fn callee(name: &str, params: &[&str], body: &str) -> (String, Def) {
    let mut d = def(name, body);
    d.params = std::iter::once("fuel")
        .chain(params.iter().copied())
        .map(|p| (p.to_owned(), "Ptr".to_owned()))
        .collect();
    (name.to_owned(), d)
}

#[test]
fn an_open_through_a_callee_that_allocates_under_its_parent_keeps_its_frame_opened() {
    let defs = BTreeMap::from([callee(
        "M.bstrdup0",
        &["talloc_ctx", "str"],
        "    let t1 : Ptr ← Talloc.ta_xstrndup talloc_ctx_v t2 t3\n",
    )]);
    let c = def(
        "S.C.open2",
        "    let t6 : Ptr ← M.bstrdup0 fuel s_v t5\n    Talloc.ta_free t6\n",
    );
    let mut st = statement();
    open(
        &mut st,
        (&c, &defs),
        &def("r.open2", "  ok (stream_h.STREAM_OK, s)\n"),
        &structs(),
        "r",
    );
    assert!(
        st.text.contains("Equiv.Opened m m' s [(s, 224)]"),
        "{}",
        st.text
    );
}

#[test]
fn an_open_through_a_callee_that_opens_its_argument_in_turn_keeps_its_frame_opened() {
    let defs = BTreeMap::from([callee(
        "S.D.inner_open2",
        &["st", "args"],
        C_OPEN.replace("s_v", "st_v").as_str(),
    )]);
    let c = def(
        "S.C.open2",
        "    let t18 : I32 ← D.inner_open2 fuel (Ptr.null) s_v\n    \
         let t19 : I32 ← D.inner_open2 fuel s_v (Ptr.null)\n",
    );
    let mut st = statement();
    open(
        &mut st,
        (&c, &defs),
        &def("r.open2", "  ok (stream_h.STREAM_OK, s)\n"),
        &structs(),
        "r",
    );
    assert!(
        st.text.contains("Equiv.Opened m m' s [(s, 224)]"),
        "{}",
        st.text
    );
}

#[test]
fn a_struct_passed_where_the_callee_allocates_under_another_parameter_is_not_opened() {
    let defs = BTreeMap::from([callee(
        "S.D.inner_open2",
        &["st", "args"],
        C_OPEN.replace("s_v", "st_v").as_str(),
    )]);
    let c = def(
        "S.C.open2",
        "    let t18 : I32 ← D.inner_open2 fuel (Ptr.add x 1 8) s_v\n",
    );
    let mut st = statement();
    let before = st.text.clone();
    open(
        &mut st,
        (&c, &defs),
        &def("r.open2", "  ok (stream_h.STREAM_OK, s)\n"),
        &structs(),
        "r",
    );
    assert_eq!(st.text, before);
}

#[test]
fn a_call_splits_into_words_outside_parentheses() {
    assert_eq!(
        words("  let t ← f fuel (0 : I32) s_v [(VArg.sint \"int\" t11)]"),
        [
            "let",
            "t",
            "←",
            "f",
            "fuel",
            "(0 : I32)",
            "s_v",
            "[(VArg.sint \"int\" t11)]"
        ]
    );
}

#[test]
fn an_allocation_is_looked_for_four_calls_deep() {
    let chain: BTreeMap<String, Def> = (1..=5)
        .map(|n| {
            let body = match n {
                5 => "    let t ← Talloc.ta_alloc_size p_v 8\n".to_owned(),
                _ => format!("    let t ← M.f{} fuel p_v\n", n + 1),
            };
            callee(&format!("M.f{n}"), &["p"], &body)
        })
        .collect();
    let under = |n: usize, depth: usize| {
        let d = &chain[&format!("M.f{n}")];
        allocates_under(d, "p", &chain, depth)
    };
    assert!(under(5, 0) && under(4, 1) && under(1, 4));
    assert!(!under(4, 0) && !under(3, 1) && !under(1, 3));
    assert!(!allocates_under(&chain["M.f5"], "q", &chain, 4));
}

#[test]
fn a_returned_code_is_a_constant_and_no_number_or_expression() {
    for (body, want) in [
        ("x; ok (m.OK, h)", Some("m.OK")),
        ("x; ok (OK, h)", None),
        ("x; ok (1.5, h)", None),
        ("x; ok (f m.OK, h)", None),
        ("x; ok m.OK", None),
    ] {
        assert_eq!(returned_after(body, 0).as_deref(), want, "{body}");
    }
    // The `ok (…)` that the place is in comes before the next one.
    let nested = "ok (m.IN, (x)) ok (m.NEXT, h)";
    let at = nested.find('x').unwrap_or_default();
    assert_eq!(returned_after(nested, at).as_deref(), Some("m.IN"));
}

#[test]
fn a_callee_that_calls_itself_and_allocates_nothing_is_followed_to_an_end() {
    let (name, d) = callee("S.C.again", &["p"], "  S.C.again fuel p\n");
    let defs = BTreeMap::from([(name, d)]);
    let c = def("S.C.f", "  S.C.again fuel s_v\n");
    assert!(!allocates_under(&c, "s", &defs, 4));
}
