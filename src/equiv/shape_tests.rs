//! Tests of the templates.

#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

pub(super) fn def(name: &str, params: &[(&str, &str)], ret: &str) -> Def {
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

#[test]
fn bstr_arguments_and_an_int_result() {
    let c = def(
        "C.bstrcmp",
        &[("fuel", "Nat"), ("a", "Agg"), ("b", "Agg")],
        "M I32",
    );
    let r = def(
        "R.bstrcmp",
        &[("a", "Slice Std.U8"), ("b", "Slice Std.U8")],
        "Result Std.I32",
    );
    let p = Proto {
        params: vec!["struct bstr".into(), "struct bstr".into()],
        ret: "int:i32".into(),
    };
    let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(s.text.contains("theorem t (m : Achates.Mem)"));
    let s = statement("t", &c, &p, &r, None, true, &StructArgs::new()).unwrap();
    assert!(
        s.text
            .contains("theorem t [Achates.Adjacency] (m : Achates.Mem)")
    );
    assert_eq!(s.shape, "bstr arguments, scalar result");
    assert!(s.text.contains("(h_a : Equiv.IsBstr m a s_a)"));
    assert!(s.text.contains("y = (Equiv.i32 r)"));
    assert!(s.text.contains("(R.bstrcmp s_a s_b)"));
    assert_eq!(s.preconditions.len(), 2);
    assert!(s.bstr_arg && !s.cstr_arg && !s.cstr_back());
    let passed = vec![
        ("a".to_owned(), Passed::Bstr),
        ("b".to_owned(), Passed::Bstr),
    ];
    assert_eq!(s.passed, passed);
}

pub(super) fn structs() -> StructArgs {
    let relations = BTreeMap::from([
        (
            ("s".to_owned(), "m.S".to_owned()),
            Ok(StructArg {
                rel: "Equiv.KGen.Rel_s".to_owned(),
                rust: "k.m.S".to_owned(),
                size: 24,
                apart: "Equiv.KGen.Apart_s".to_owned(),
                own: Some("Equiv.KGen.Own_s".to_owned()),
                backends: BTreeMap::from([(
                    "bk".to_owned(),
                    BackendArg {
                        pred: "Equiv.KGen.Backend_bk".to_owned(),
                        rel: Some("Equiv.KGen.Rel_priv_bk".to_owned()),
                        takes: None,
                        field: "priv_".to_owned(),
                        variant: "backend.Priv.Bk".to_owned(),
                        matchers: vec!["bk.priv_fd".to_owned()],
                    },
                )]),
            }),
        ),
        (
            ("t".to_owned(), "m.T".to_owned()),
            Err("no fields of `m.T` in the Aeneas output".to_owned()),
        ),
    ]);
    StructArgs {
        relations,
        ..StructArgs::new()
    }
}

#[test]
fn a_void_pointer_the_port_types_as_a_struct() {
    let c = def("C.f", &[("fuel", "Nat"), ("ctx", "Ptr")], "M I32");
    let proto = Proto {
        params: vec!["ptr<void>".into()],
        ret: "int:i32".into(),
    };
    let r = def("R.f", &[("ctx", "m.S")], "Result Std.I32");
    let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
    assert!(
        st.text
            .contains("(ctx : Achates.Ptr) (v_ctx : k.m.S) (h_ctx : Equiv.KGen.Rel_s m ctx v_ctx)"),
        "{}",
        st.text
    );
    assert_eq!(st.passed[0].1, Passed::Struct);
    // A type with no struct, or whose struct has no relation, is refused.
    let r = def("R.f", &[("ctx", "m.T")], "Result Std.I32");
    let why = statement("t", &c, &proto, &r, None, false, &structs()).unwrap_err();
    assert!(why.contains("argument `ptr<void>` ↔ `m.T`"), "{why}");
    let r = def("R.f", &[("ctx", "m.U")], "Result Std.I32");
    let why = statement("t", &c, &proto, &r, None, false, &structs()).unwrap_err();
    assert!(why.contains("argument `ptr<void>` ↔ `m.U`"), "{why}");
}

/// Of two structs of one type, the one C may write is given back; two that C
/// may write cannot be told apart.
#[test]
fn of_two_structs_the_one_c_writes_is_given_back() {
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("p", "Ptr"), ("q", "Ptr")],
        "M Unit",
    );
    let port = def("R.f", &[("p", "m.S"), ("q", "m.S")], "Result m.S");
    let given = |p: &str, q: &str| {
        let proto = Proto {
            params: vec![p.into(), q.into()],
            ret: "void".into(),
        };
        statement("t", &c, &proto, &port, None, false, &structs()).map(|st| st.text)
    };
    let text = given("ptr<const struct s>", "ptr<struct s>").unwrap();
    assert!(
        text.contains("Equiv.UnchangedIn m m' [(q, 24)] ∧ Equiv.KGen.Rel_s m' q y"),
        "{text}"
    );
    let why = given("ptr<struct s>", "ptr<struct s>").unwrap_err();
    assert!(why.contains("ambiguous"), "{why}");
}

#[test]
fn a_struct_pointer_read_and_given_back() {
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("p", "Ptr"), ("x", "I64")],
        "M I32",
    );
    let proto = Proto {
        params: vec!["ptr<struct s>".into(), "long:i64".into()],
        ret: "int:i32".into(),
    };
    let read = def("R.f", &[("p", "m.S"), ("x", "Std.I64")], "Result Std.I32");
    let st = statement("t", &c, &proto, &read, None, false, &structs()).unwrap();
    assert!(st.text.contains(
        "(p : Achates.Ptr) (v_p : k.m.S) (h_p : Equiv.KGen.Rel_s m p v_p) (x : Achates.I64)"
    ));
    assert!(st.text.contains("Equiv.Unchanged m m' ∧ y = (Equiv.i32 r)"));
    assert!(st.text.contains("(R.f v_p (Equiv.i64 x))"));
    assert_eq!(
        st.shape,
        "scalar and struct pointer arguments, scalar result"
    );
    assert_eq!(st.relations, ["Equiv.KGen.Rel_s", "Equiv.KGen.Apart_s"]);
    assert!(!st.text.contains("h_p_own"), "{}", st.text);
    assert_eq!(st.passed[0].1, Passed::Struct);
    let back = def(
        "R.f",
        &[("p", "m.S"), ("x", "Std.I64")],
        "Result (Std.I32 × m.S)",
    );
    let st = statement("t", &c, &proto, &back, None, false, &structs()).unwrap();
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(p, 24)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.KGen.Rel_s m' p y.2"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.shape,
        "scalar and struct pointer arguments, scalar result, struct given back"
    );
    // Given back, what its members point to lies outside it.
    assert!(st.text.contains("(h_p_own : Equiv.KGen.Own_s m p v_p)"));
    // A function of the backend's module that matches on the field
    // holding the backend's state: the struct runs on that backend.
    let mut on = def(
        "R.bk.f",
        &[("s", "m.S"), ("x", "Std.I64")],
        "Result Std.I32",
    );
    on.body = "match s.priv_ with\n  | m.Priv.Bk w => ok 0#i32\n  | _ => fail panic".to_owned();
    let st = statement("t", &c, &proto, &on, None, false, &structs()).unwrap();
    assert!(
        st.text.contains(
            "(h_p : Equiv.KGen.Rel_s m p v_p) (h_p_backend : Equiv.KGen.Backend_bk m p v_p)"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.relations,
        [
            "Equiv.KGen.Rel_s",
            "Equiv.KGen.Apart_s",
            "Equiv.KGen.Backend_bk",
            "Equiv.KGen.Rel_priv_bk"
        ]
    );
    // Another module's function, or one that never matches on it.
    let other = Def {
        name: "R.other.f".to_owned(),
        ..on
    };
    let st = statement("t", &c, &proto, &other, None, false, &structs()).unwrap();
    assert!(!st.text.contains("backend"), "{}", st.text);
    let plain = def(
        "R.bk.f",
        &[("s", "m.S"), ("x", "Std.I64")],
        "Result Std.I32",
    );
    let st = statement("t", &c, &proto, &plain, None, false, &structs()).unwrap();
    assert!(!st.text.contains("backend"), "{}", st.text);
    // A struct with no relation, and a pair whose second part is not
    // the struct.
    let other = def("R.f", &[("p", "m.T"), ("x", "Std.I64")], "Result Std.I32");
    let tproto = Proto {
        params: vec!["ptr<const struct t>".into(), "long:i64".into()],
        ret: "int:i32".into(),
    };
    let e = statement("t", &c, &tproto, &other, None, false, &structs()).unwrap_err();
    assert_eq!(
        e,
        "argument `ptr<const struct t>` ↔ `m.T`: no fields of `m.T` in the Aeneas output"
    );
    let pair = def(
        "R.f",
        &[("p", "m.S"), ("x", "Std.I64")],
        "Result (Std.I32 × Std.I64)",
    );
    let e = statement("t", &c, &proto, &pair, None, false, &structs()).unwrap_err();
    assert!(e.starts_with("output through a pointer"));
    assert_eq!(pair_type("(A × B) × C"), Some(("(A × B)", "C")));
}

#[test]
fn a_function_of_the_outside_world_holds_for_every_world() {
    let c = def(
        "C.seek",
        &[("fuel", "Nat"), ("p", "Ptr"), ("x", "I64")],
        "M I32",
    );
    let proto = Proto {
        params: vec!["ptr<struct s>".into(), "long:i64".into()],
        ret: "int:i32".into(),
    };
    let world = [("hostHostInst", "host.Host H"), ("h", "H")];
    let mut r = def(
        "k.bk.seek",
        &[world[0], world[1], ("s", "m.S"), ("x", "Std.I64")],
        "Result (Std.I32 × H × m.S)",
    );
    r.body = "let i ← bk.priv_fd s\n  let (i1, h1) ← hostHostInst.lseek_set h i x\n  \
              ok (i1, h1, s)"
        .to_owned();
    assert!(crate::equiv::world::takes_world(&r));
    let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
    for part in [
        "theorem t (H : Type) (inst : k.host.Host H) (h : H) (m : Achates.Mem)",
        // The backend, through the module's function that matches on
        // the field that holds its state.
        "(h_p_backend : Equiv.KGen.Backend_bk m p v_p)",
        "Equiv.UnchangedIn m m' [(p, 24)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.KGen.Rel_s m' p y.2.2",
        "(k.bk.seek inst h v_p (Equiv.i64 x))",
    ] {
        assert!(st.text.contains(part), "missing `{part}` in:\n{}", st.text);
    }
    assert_eq!(
        st.shape,
        "scalar and struct pointer arguments and the outside world, scalar result, struct \
         given back"
    );
    assert_eq!(
        crate::equiv::world::world_methods([&r]),
        std::collections::BTreeSet::from(["lseek_set".to_owned()])
    );
    // A C `void` function: the world and the struct given back.
    let cv = def("C.close", &[("fuel", "Nat"), ("p", "Ptr")], "M Unit");
    let vproto = Proto {
        params: vec!["ptr<struct s>".into()],
        ret: "void".into(),
    };
    let rv = def(
        "k.bk.close",
        &[world[0], world[1], ("s", "m.S")],
        "Result (H × m.S)",
    );
    let st = statement("t", &cv, &vproto, &rv, None, false, &structs()).unwrap();
    assert!(
        st.text
            .contains("Equiv.UnchangedIn m m' [(p, 24)] ∧ Equiv.KGen.Rel_s m' p y.2"),
        "{}",
        st.text
    );
    assert!(!st.text.contains("backend"), "{}", st.text);
    assert_eq!(
        st.shape,
        "struct pointer arguments and the outside world, no result, struct given back"
    );
    // Only the world, given back.
    let cw = def("C.log", &[("fuel", "Nat")], "M Unit");
    let wproto = Proto {
        params: vec![],
        ret: "void".into(),
    };
    let rw = def("k.m.log", &world, "Result H");
    let st = statement("t", &cw, &wproto, &rw, None, false, &structs()).unwrap();
    assert!(
        st.text
            .contains("Equiv.Equal (fun r m' y => Equiv.Unchanged m m')")
    );
    assert_eq!(st.shape, "no arguments and the outside world, no result");
}

#[test]
fn a_list_of_c_strings_the_c_side_allocates_is_the_ports_vector() {
    let c = def("C.protos", &[("fuel", "Nat")], "M Ptr");
    let proto = Proto {
        params: vec![],
        ret: "ptr<ptr<char:i8>>".into(),
    };
    let world = [("hostHostInst", "host.Host H"), ("h", "H")];
    let r = def(
        "k.m.protos",
        &world,
        "Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × H)",
    );
    let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
    assert!(
        st.text
            .contains("(fun r m' y => Equiv.NewNames 12 m m' r y.1.val)"),
        "{}",
        st.text
    );
    assert_eq!(
        st.shape,
        "no arguments and the outside world, list of C strings result"
    );
}

#[test]
fn a_list_of_c_strings_the_c_side_reads_is_the_ports_slice_of_vectors() {
    // `bstr_in_list0 (struct bstr str, char **list)`.
    let c = def(
        "C.in_list",
        &[("fuel", "Nat"), ("str", "Agg"), ("list", "Ptr")],
        "M Bool",
    );
    let proto = Proto {
        params: vec!["struct bstr".into(), "ptr<ptr<char:i8>>".into()],
        ret: "_Bool".into(),
    };
    let r = def(
        "k.m.in_list",
        &[
            ("s", "Slice Std.U8"),
            ("strings", "Slice (alloc.vec.Vec Std.U8)"),
        ],
        "Result Bool",
    );
    let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text
            .contains("(h_list : Equiv.StrList m list s_list.val)"),
        "{}",
        st.text
    );
    assert!(
        st.text.contains("(k.m.in_list s_str s_list)"),
        "{}",
        st.text
    );
    assert_eq!(
        st.passed.get(1),
        Some(&("list".to_owned(), Passed::StrList))
    );
    assert!(st.shape.contains("list of C strings"), "{}", st.shape);
}

#[test]
fn a_bool_argument_is_leans_bool() {
    // `bstr_find_in_list0`'s `bool case_sensitive`.
    let c = def(
        "C.find",
        &[("fuel", "Nat"), ("case_sensitive", "Bool")],
        "M I32",
    );
    let proto = Proto {
        params: vec!["_Bool".into()],
        ret: "int:i32".into(),
    };
    let r = def("k.m.find", &[("case_sensitive", "Bool")], "Result Std.I32");
    let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.text.contains("(case_sensitive : Bool)"), "{}", st.text);
    assert!(!st.text.contains("Achates.Bool"), "{}", st.text);
}

#[test]
fn a_tuple_result_has_no_template() {
    let c = def("C.f", &[("fuel", "Nat"), ("a", "Agg")], "M I32");
    let r = def(
        "R.f",
        &[("a", "Slice Std.U8")],
        "Result (Std.I32 × (Slice Std.U8))",
    );
    let p = Proto {
        params: vec!["struct bstr".into()],
        ret: "int:i32".into(),
    };
    let e = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("output through a pointer"));
}

#[test]
fn a_buffer_written_next_to_a_struct_read() {
    let c = def(
        "C.copy",
        &[
            ("fuel", "Nat"),
            ("s", "Ptr"),
            ("dst", "Ptr"),
            ("len", "I32"),
            ("pos", "I32"),
        ],
        "M I32",
    );
    let proto = Proto {
        params: vec![
            "ptr<struct s>".into(),
            "ptr<void>".into(),
            "int:i32".into(),
            "int:i32".into(),
        ],
        ret: "int:i32".into(),
    };
    let r = def(
        "R.copy",
        &[
            ("s", "m.S"),
            ("dst", "Slice Std.U8"),
            ("len", "Std.I32"),
            ("pos", "Std.I32"),
        ],
        "Result (Std.I32 × (Slice Std.U8))",
    );
    let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
    for part in [
        "(dst : Achates.Ptr) (s_dst : Aeneas.Std.Slice Aeneas.Std.U8) (h_dst : Equiv.Region m dst s_dst.val)",
        "(h_dst_room : 0 ≤ Achates.SInt.toInt len ∧ Achates.SInt.toInt len ≤ (s_dst.length : Int))",
        "(h_dst_s : Equiv.KGen.Apart_s m s v_s dst s_dst.length)",
        "Equiv.UnchangedIn m m' [(dst, s_dst.length)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.Region m' dst y.2.val",
        "(R.copy v_s s_dst (Equiv.i32 len) (Equiv.i32 pos))",
    ] {
        assert!(
            st.text.contains(part),
            "missing `{part}` in:
{}",
            st.text
        );
    }
    assert_eq!(
        st.shape,
        "buffer and scalar and struct pointer arguments, scalar result, buffer given back"
    );
    // The same buffer with no length after it.
    let short = Proto {
        params: vec!["ptr<struct s>".into(), "ptr<void>".into()],
        ret: "int:i32".into(),
    };
    let c2 = def(
        "C.copy",
        &[("fuel", "Nat"), ("s", "Ptr"), ("dst", "Ptr")],
        "M I32",
    );
    let r2 = def(
        "R.copy",
        &[("s", "m.S"), ("dst", "Slice Std.U8")],
        "Result (Std.I32 × (Slice Std.U8))",
    );
    let e = statement("t", &c2, &short, &r2, None, false, &structs()).unwrap_err();
    assert!(e.contains("without a length parameter"), "{e}");
}

#[test]
fn a_struct_and_a_buffer_both_given_back() {
    let c = def(
        "C.fill",
        &[
            ("fuel", "Nat"),
            ("s", "Ptr"),
            ("buf", "Ptr"),
            ("max", "I32"),
        ],
        "M I32",
    );
    let proto = Proto {
        params: vec!["ptr<struct s>".into(), "ptr<void>".into(), "int:i32".into()],
        ret: "int:i32".into(),
    };
    let r = def(
        "R.fill",
        &[("s", "m.S"), ("buf", "Slice Std.U8"), ("max", "Std.I32")],
        "Result (Std.I32 × m.S × (Slice Std.U8))",
    );
    let st = statement("t", &c, &proto, &r, None, false, &structs()).unwrap();
    assert!(
        st.text.contains(
            "Equiv.UnchangedIn m m' [(s, 24), (buf, s_buf.length)] ∧ y.1 = (Equiv.i32 r) ∧ \
         Equiv.KGen.Rel_s m' s y.2.1 ∧ Equiv.Region m' buf y.2.2.val"
        ),
        "{}",
        st.text
    );
    assert!(
        st.text
            .contains("(h_s_buf : Equiv.KGen.Apart_s m s v_s buf s_buf.length)")
    );
}

#[test]
fn a_c_string_changed_in_place_for_a_void_result() {
    let c = def("C.unescape", &[("fuel", "Nat"), ("url", "Ptr")], "M Unit");
    let proto = Proto {
        params: vec!["ptr<char:i8>".into()],
        ret: "void".into(),
    };
    let r = def(
        "R.unescape",
        &[("url", "Slice Std.U8")],
        "Result (Slice Std.U8)",
    );
    let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text
            .contains("Equiv.UnchangedIn m m' [(url, s_url.length + 1)] ∧ Equiv.IsCStr m' url y"),
        "{}",
        st.text
    );
    assert_eq!(
        st.shape,
        "C string arguments, no result, C string given back"
    );
    assert!(st.cstr_arg && st.cstr_back());
    // A `const` string cannot be the one given back.
    let read = Proto {
        params: vec!["ptr<const char:i8>".into()],
        ret: "void".into(),
    };
    let e = statement("t", &c, &read, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("output through a pointer"), "{e}");
}

#[test]
fn a_bstr_argument_the_port_takes_as_a_vector() {
    let c = def("C.f", &[("fuel", "Nat"), ("data", "Agg")], "M I32");
    let proto = Proto {
        params: vec!["struct bstr".into()],
        ret: "int:i32".into(),
    };
    let r = def("R.f", &[("data", "alloc.vec.Vec Std.U8")], "Result Std.I32");
    let st = statement("t", &c, &proto, &r, None, false, &StructArgs::new()).unwrap();
    assert!(st.text.contains(
        "(data : Achates.Agg) (s_data : (Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)) (h_data : Equiv.IsBstr m data s_data.slice)"
    ), "{}", st.text);
}

#[test]
fn the_parts_of_a_product() {
    assert_eq!(components("A × B × (C)"), ["A", "B", "C"]);
    assert_eq!(components("A × (B × C)"), ["A", "B × C"]);
    assert_eq!(results::proj(0, 1), "y");
    assert_eq!(results::proj(1, 3), "y.2.1");
    assert_eq!(results::proj(2, 3), "y.2.2");
}

#[test]
fn an_allocation_under_a_talloc_parent() {
    let c = def(
        "C.bstrdup0",
        &[("fuel", "Nat"), ("talloc_ctx", "Ptr"), ("str", "Agg")],
        "M Ptr",
    );
    let r = def(
        "R.bstrdup0",
        &[("s", "Slice Std.U8")],
        "Result (alloc.vec.Vec Std.U8)",
    );
    let p = Proto {
        params: vec!["ptr<void>".into(), "struct bstr".into()],
        ret: "ptr<char:i8>".into(),
    };
    let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(s.alloc());
    assert!(s.text.contains(
        "(talloc_ctx : Achates.Ptr) (h_talloc_ctx : Equiv.TallocParent m talloc_ctx) (str : Achates.Agg)"
    ));
    assert!(
        s.text
            .contains("(h_str_small : s_str.length < Equiv.allocBound) :")
    );
    assert!(
        s.text
            .contains("(fun r m' y => Equiv.Grown m m' talloc_ctx ∧ Equiv.IsCStr m' r y.slice)")
    );
    assert!(
        s.text
            .contains("(fun fuel => C.bstrdup0 fuel talloc_ctx str) m")
    );
    assert!(s.text.contains("(R.bstrdup0 s_str)"));
    assert_eq!(s.shape, "bstr and talloc parent arguments, C string result");
    assert_eq!(s.passed.first().map(|x| x.1), Some(Passed::Parent));
    assert_eq!(s.preconditions.len(), 3);
    // An optional C string, and a `bstr` the C side allocated.
    let opt = def(
        "R.f",
        &[("s", "Slice Std.U8")],
        "Result (Option (alloc.vec.Vec Std.U8))",
    );
    let s = statement("t", &c, &p, &opt, None, false, &StructArgs::new()).unwrap();
    assert!(
        s.text
            .contains("Equiv.Grown m m' talloc_ctx ∧ Equiv.OptCStr m' r (y.map (·.val))")
    );
    let c_bstr = def(
        "C.bstrdup",
        &[("fuel", "Nat"), ("talloc_ctx", "Ptr"), ("str", "Agg")],
        "M Agg",
    );
    let p_bstr = Proto {
        params: vec!["ptr<void>".into(), "struct bstr".into()],
        ret: "struct bstr".into(),
    };
    let s = statement("t", &c_bstr, &p_bstr, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        s.text
            .contains("Equiv.Grown m m' talloc_ctx ∧ Equiv.IsBstr m' r y.slice")
    );
    assert_eq!(
        s.shape,
        "bstr and talloc parent arguments, allocated bstr result"
    );
}

#[test]
fn what_no_allocation_template_takes() {
    let p = Proto {
        params: vec!["ptr<void>".into(), "ptr<char:i8>".into()],
        ret: "void".into(),
    };
    // A logger, which the port drops.
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("log", "Ptr"), ("s", "Ptr")],
        "M Unit",
    );
    let r = def("R.f", &[("s", "Slice Std.U8")], "Result Unit");
    let e = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(e.starts_with("logger:"), "{e}");
    // The parameter counts, the parent left out.
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("ta_parent", "Ptr"), ("s", "Ptr")],
        "M Unit",
    );
    let r2 = def(
        "R.f",
        &[("s", "Slice Std.U8"), ("t", "Slice Std.U8")],
        "Result Unit",
    );
    let e = statement("t", &c, &p, &r2, None, false, &StructArgs::new()).unwrap_err();
    assert_eq!(e, "parameter lists differ: C has 1, Rust has 2");
}

#[test]
fn an_allocation_and_a_c_string_given_back() {
    let p = Proto {
        params: vec!["ptr<void>".into(), "ptr<char:i8>".into()],
        ret: "void".into(),
    };
    let c = def(
        "C.f",
        &[("fuel", "Nat"), ("ta_parent", "Ptr"), ("s", "Ptr")],
        "M Unit",
    );
    let r = def("R.f", &[("s", "Slice Std.U8")], "Result (Slice Std.U8)");
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    // The frame names what the C side allocates and the bytes it writes.
    assert!(st.text.contains(
        "(fun r m' y => Equiv.GrownIn m m' ta_parent [(s, s_s.length + 1)] ∧ Equiv.IsCStr m' s y)"
    ));
}

#[test]
fn a_struct_allocated_under_a_parent_and_returned() {
    let c_new = def("C.s_new", &[("fuel", "Nat"), ("ta_parent", "Ptr")], "M Ptr");
    let r_new = def("R.s_new", &[], "Result m.S");
    let proto = Proto {
        params: vec!["ptr<void>".into()],
        ret: "ptr<struct s>".into(),
    };
    let st = statement("t", &c_new, &proto, &r_new, None, false, &structs()).unwrap();
    assert!(st.alloc());
    assert_eq!(st.result_struct.as_deref(), Some("Equiv.KGen.Rel_s"));
    assert!(!st.struct_tier());
    assert!(st.text.contains(
        "(fun r m' y => Equiv.Grown m m' ta_parent ∧ Equiv.KGen.Rel_s m' r y ∧ Equiv.KGen.Own_s m' r y)"
    ));
    assert!(st.text.contains("(fun fuel => C.s_new fuel ta_parent) m"));
    assert_eq!(st.relations, ["Equiv.KGen.Rel_s", "Equiv.KGen.Own_s"]);
    assert_eq!(st.shape, "talloc parent arguments, allocated struct result");
    // A struct with no member that points to memory has no `Own`.
    let mut plain = structs();
    let key = ("s".to_owned(), "m.S".to_owned());
    if let Some(Ok(a)) = plain.relations.get_mut(&key) {
        a.own = None;
    }
    let st = statement("t", &c_new, &proto, &r_new, None, false, &plain).unwrap();
    assert!(
        st.text
            .contains("(fun r m' y => Equiv.Grown m m' ta_parent ∧ Equiv.KGen.Rel_s m' r y)")
    );
    // Without a parent, the C side returns a struct it does not allocate.
    let c0 = def("C.s_get", &[("fuel", "Nat")], "M Ptr");
    let p0 = Proto {
        params: vec![],
        ret: "ptr<struct s>".into(),
    };
    let why = statement("t", &c0, &p0, &r_new, None, false, &structs()).unwrap_err();
    assert_eq!(
        why,
        "result `ptr<struct s>` ↔ `m.S`: a struct the C side does not allocate under a parent"
    );
    // A struct with no relation says why.
    let rt = def("R.t_new", &[], "Result m.T");
    let pt = Proto {
        params: vec!["ptr<void>".into()],
        ret: "ptr<struct t>".into(),
    };
    let why = statement("t", &c_new, &pt, &rt, None, false, &structs()).unwrap_err();
    assert_eq!(
        why,
        "result `ptr<struct t>` ↔ `m.T`: no fields of `m.T` in the Aeneas output"
    );
}

#[test]
fn an_optional_bstr_is_none_where_c_returns_a_null_bstr_or_its_argument() {
    let p = Proto {
        params: vec!["ptr<void>".into(), "struct bstr".into()],
        ret: "struct bstr".into(),
    };
    let r = def(
        "R.f",
        &[("s", "Slice Std.U8")],
        "Result (Option (alloc.vec.Vec Std.U8))",
    );
    let mut c = def(
        "C.f",
        &[("fuel", "Nat"), ("talloc_ctx", "Ptr"), ("s", "Agg")],
        "M Agg",
    );
    // `(bstr){0}` where nothing is allocated.
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text.contains(
            "Equiv.Grown m m' talloc_ctx ∧ \
             Equiv.OrNull Equiv.IsNullBstr (fun r v => Equiv.IsBstr m' r v.slice) r y"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.shape,
        "bstr and talloc parent arguments, allocated bstr or none result"
    );
    // The argument as it came, from its stack slot.
    c.body = "  let mut s_p : Ptr ← Mem.alloca 16 8\n  \
              Mem.storeAgg s_p s 8\n  \
              let t23 : Agg ← Mem.loadAgg s_p 16 8\n  \
              return t23\n"
        .to_owned();
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text.contains(
            "Equiv.OrNull (· = s) \
                 (fun r v => Equiv.IsBstr m' r v.slice ∧ Equiv.FreshBstr m r) r y"
        ),
        "{}",
        st.text
    );
    // Not once the C side has written the slot again.
    c.body.push_str("  Mem.storeAgg s_p t23 8\n");
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text.contains("Equiv.OrNull Equiv.IsNullBstr "),
        "{}",
        st.text
    );
}

#[test]
fn a_pointer_into_a_c_string_or_null_against_an_optional_offset() {
    let p = Proto {
        params: vec!["ptr<const char:i8>".into(), "ptr<const char:i8>".into()],
        ret: "ptr<const char:i8>".into(),
    };
    let r = def(
        "R.match_proto",
        &[("url", "Slice Std.U8"), ("proto", "Slice Std.U8")],
        "Result (Option Std.Usize)",
    );
    let mut c = def(
        "C.match_proto",
        &[("fuel", "Nat"), ("url", "Ptr"), ("proto", "Ptr")],
        "M Ptr",
    );
    c.body = "  let mut url_v : Ptr := url\n  \
              let t6 : Ptr ← Ptr.add url_v 1 (SInt.toInt l_1)\n  \
              let t7 : Ptr ← Ptr.add t6 1 (SInt.toInt (3 : I32))\n  \
              return t7\n  return url_v\n  return Ptr.null\n"
        .to_owned();
    let st = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    assert!(
        st.text.contains(
            "(h_url_short : s_url.length < 2 ^ 31) :\n    Equiv.Equal (fun r m' y => \
             Equiv.Unchanged m m' ∧ Equiv.OrNull Equiv.IsNull (Equiv.MovedBy url) r y)"
        ),
        "{}",
        st.text
    );
    assert_eq!(
        st.shape,
        "C string arguments, pointer into a C string argument or NULL result"
    );
    // A pointer from either argument: no one string it is moved from.
    c.body.push_str("  return proto\n");
    let why = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap_err();
    assert!(why.contains("no one C string argument"), "{why}");
}

#[test]
fn a_va_list_or_variadic_arguments_and_a_printf_count() {
    let res = "Result ((core.result.Result Std.I32 cprintf.PrintfError) × (alloc.vec.Vec Std.U8))";
    let r = def(
        "rmpv_misc.bstr.bstr_xappend_vasprintf",
        &[
            ("s", "alloc.vec.Vec Std.U8"),
            ("fmt", "Slice Std.U8"),
            ("args", "Slice cprintf.PrintfArg"),
        ],
        res,
    );
    let c = def(
        "C.bstr_xappend_vasprintf",
        &[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("s", "Ptr"),
            ("fmt", "Ptr"),
            ("ap", "Ptr"),
        ],
        "M I32",
    );
    let p = Proto {
        params: vec![
            "ptr<void>".into(),
            "ptr<struct bstr>".into(),
            "ptr<const char:i8>".into(),
            "ptr<struct __va_list_tag>".into(),
        ],
        ret: "int:i32".into(),
    };
    let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    let ctors = printf::ctors("rmpv_misc");
    for part in [
        "(ap : Achates.Ptr) (va_ap : List Achates.VArg) \
         (s_ap : Aeneas.Std.Slice rmpv_misc.cprintf.PrintfArg) \
         (h_ap : Equiv.Contract.VaHolds m ap va_ap)"
            .to_owned(),
        format!("(h_ap_args : Equiv.Contract.ArgsAre {ctors} m va_ap s_ap.val)"),
        "(h_s_fmt : Equiv.TaApartPtr s q_s fmt)".to_owned(),
        "(h_s_ap : Equiv.TaApartPtr s q_s ap ∧ Equiv.ArgsApart s q_s va_ap)".to_owned(),
        "(h_ap_modelled : ∀ e, rmpv_misc.cprintf.vsnprintf s_fmt s_ap = .ok (.Err e) → \
         ∃ c, e = rmpv_misc.cprintf.PrintfError.Failed c)"
            .to_owned(),
        "Equiv.TaGrown m m' s q_s ∧ Equiv.PrintfRes r y.1 ∧ ∃ q', Equiv.TaBstr m' s q' y.2.val"
            .to_owned(),
        "(fun fuel => C.bstr_xappend_vasprintf fuel talloc_ctx s fmt ap) m".to_owned(),
        "(rmpv_misc.bstr.bstr_xappend_vasprintf v_s s_fmt s_ap)".to_owned(),
    ] {
        assert!(s.text.contains(&part), "{part}\n{}", s.text);
    }
    assert_eq!(
        s.shape,
        "C string and talloc buffer and talloc parent and va_list arguments, printf count \
         result, talloc buffer given back"
    );
    assert_eq!(s.passed.last(), Some(&("ap".to_owned(), Passed::VaList)));
    // The variadic wrapper: the prototype does not list its arguments.
    let c = def(
        "C.bstr_xappend_asprintf",
        &[
            ("fuel", "Nat"),
            ("talloc_ctx", "Ptr"),
            ("s", "Ptr"),
            ("fmt", "Ptr"),
            ("«variadic args»", "List VArg"),
        ],
        "M I32",
    );
    let r = Def {
        name: "rmpv_misc.bstr.bstr_xappend_asprintf".to_owned(),
        ..r
    };
    let p = Proto {
        params: p.params[..3].to_vec(),
        ret: p.ret,
    };
    let s = statement("t", &c, &p, &r, None, false, &StructArgs::new()).unwrap();
    for part in [
        format!(
            "(args : List Achates.VArg) (s_args : Aeneas.Std.Slice \
             rmpv_misc.cprintf.PrintfArg) (h_args : Equiv.Contract.ArgsAre {ctors} m args \
             s_args.val)"
        ),
        "(h_s_args : Equiv.ArgsApart s q_s args)".to_owned(),
        "(h_args_modelled : ∀ e, rmpv_misc.cprintf.vsnprintf s_fmt s_args".to_owned(),
        "(fun fuel => C.bstr_xappend_asprintf fuel talloc_ctx s fmt args) m".to_owned(),
    ] {
        assert!(s.text.contains(&part), "{part}\n{}", s.text);
    }
    assert_eq!(s.passed.last(), Some(&("args".to_owned(), Passed::VaArgs)));
}
