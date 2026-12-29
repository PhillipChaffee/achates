use super::*;

/// The definition `name`, whose emitted text has the class binders
/// `classes`.
fn def(name: &str, classes: &str, body: &str) -> (String, Def) {
    let d = Def {
        name: name.to_owned(),
        params: Vec::new(),
        ret: "M I32".to_owned(),
        body: body.to_owned(),
        axiom: false,
        text: format!("def {name} {classes}(fuel : Nat) : M I32 := do\n{body}"),
    };
    (name.to_owned(), d)
}

/// `create` opens on a backend through a pointer, and `slice_open2`, a
/// backend, opens the stream it cuts; `aes_open2` sets a destructor.
fn defs() -> BTreeMap<String, Def> {
    BTreeMap::from([
        def(
            "S.C.create",
            "[Ext.S_A_open2] [Ext.S_B_open2] ",
            "  Ext.S_A_open2.call st\n",
        ),
        def("S.C.slice_open2", "", "  S.C.create fuel args\n"),
        def("S.A.open2", "", "  Talloc.ta_set_destructor t1 t2\n"),
        def("S.B.open2", "", "  Talloc.ta_zalloc_size s_v 16\n"),
        def("S.C.tell", "", "  Mem.load I64 t0\n"),
    ])
}

fn classes() -> BTreeMap<String, String> {
    BTreeMap::from([
        ("Ext.S_A_open2".to_owned(), "A.open2".to_owned()),
        ("Ext.S_B_open2".to_owned(), "B.open2".to_owned()),
    ])
}

fn may(name: &str) -> bool {
    may_set_destructor(name, ("S", &defs()), &classes())
}

#[test]
fn a_function_that_opens_through_a_pointer_may_set_a_destructor() {
    assert!(may("S.A.open2"));
    assert!(may("S.C.create"));
    assert!(may("S.C.slice_open2"));
}

#[test]
fn a_function_that_reaches_no_setter_sets_none() {
    assert!(!may("S.B.open2"));
    assert!(!may("S.C.tell"));
    // A class of the outside world is no function of the selection.
    let mut defs = defs();
    defs.extend([def("S.C.log", "[Ext.mp_msg] ", "  Ext.mp_msg.call l\n")]);
    assert!(!may_set_destructor("S.C.log", ("S", &defs), &classes()));
}
