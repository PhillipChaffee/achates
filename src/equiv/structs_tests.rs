#![expect(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

const PORT: &str = "namespace k\n\n\
    inductive m.HookFn where\n| Null : m.HookFn\n| Add : m.HookFn\n\n\
    inductive m.OddFn where\n| Null : m.OddFn\n| Lost : m.OddFn\n\n\
    inductive m.Rec where\n| mk :\n  Std.I64 →\n  Bool →\n  Bool →\n  alloc.vec.Vec Std.U8 →\n  \
    Option (alloc.vec.Vec Std.U8) →\n  alloc.vec.Vec Std.U8 →\n  m.HookFn →\n  m.OddFn →\n  \
    Std.U32 →\n  Bool →\n  Std.U8 →\n  m.Rec\n\n\
    def m.Rec.total (x : m.Rec) :=\n  match x with | m.Rec.mk x1 _ _ _ _ _ _ _ _ _ _ => x1\n\n\
    def m.Rec.on (x : m.Rec) :=\n  match x with | m.Rec.mk _ x1 _ _ _ _ _ _ _ _ _ => x1\n\n\
    def m.Rec.wide (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ x1 _ _ _ _ _ _ _ _ => x1\n\n\
    def m.Rec.name (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ x1 _ _ _ _ _ _ _ => x1\n\n\
    def m.Rec.label (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ x1 _ _ _ _ _ _ => x1\n\n\
    def m.Rec.data (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ x1 _ _ _ _ _ => x1\n\n\
    def m.Rec.hook (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ x1 _ _ _ _ => x1\n\n\
    def m.Rec.odd (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ x1 _ _ _ => x1\n\n\
    def m.Rec.priv_ (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ x1 _ _ => x1\n\n\
    def m.Rec.flag (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ _ x1 _ => x1\n\n\
    def m.Rec.small (x : m.Rec) :=\n  match x with | m.Rec.mk _ _ _ _ _ _ _ _ _ _ x1 => x1\n\n\
    def m.Rec.helper (y : m.Rec) : Result Std.I32 := do\n  ok 0#i32\n\n\
    structure m.Pair where\n  «fst» : Std.I32\n  snd : Std.I32\n\n\
    def m.call (r : m.Rec) (x : Std.I32) : Result Std.I32 := do\n  match r.hook with\n  \
    | m.HookFn.Null => fail panic\n  | m.HookFn.Add =>\n    m.add x\n\n\
    def m.call_odd (r : m.Rec) : Result Std.I32 := do\n  match r.odd with\n  \
    | m.OddFn.Null => fail panic\n  | m.OddFn.Lost =>\n    ok 1#i32\n\n\
    def m.add (x : Std.I32) : Result Std.I32 := do\n  x + 1#i32\n\nend k\n";

#[test]
fn a_const_void_pointer_is_what_the_function_reads_through_it() {
    let src = "struct key { int n; };\nstruct row { int a, b; };\n\
        int cmp(const void *k, const void *r) {\n  const struct row *row = r;\n  \
        return ((const struct key *)k)->n - row->a;\n}\n\
        int two(const void *p) {\n  \
        return ((const struct key *)p)->n + ((const struct row *)p)->b;\n}\n\
        const void *back(const void *p) { return ((const struct key *)p)->n ? p : 0; }\n\
        int byte(const void *p) { return *(const char *)p; }\n\
        int out(void *p) { return ((struct key *)p)->n; }\n";
    let (_dir, entries) = crate::tests::fixture(&[("main.c", src)]);
    let picked = crate::compdb::select(&entries, "main.c").expect("the file");
    let first = picked.first().expect("one entry");
    let tu = crate::frontend::load(first, true).expect("parsed").tu;
    let read = |name: &str, i: usize| {
        let f = tu.functions.iter().find(|f| f.name == name);
        read_as(f.expect("the function"), i)
    };
    assert_eq!(read("cmp", 0).as_deref(), Some("ptr<const struct key>"));
    assert_eq!(read("cmp", 1).as_deref(), Some("ptr<const struct row>"));
    // Read as two structs, handed on as it came, read as no struct, and
    // through a pointer it may write through.
    for name in ["two", "back", "byte", "out"] {
        assert_eq!(read(name, 0), None, "{name}");
    }
}

fn member(name: &str, ty: &str, byte: u64, bits: Option<(u64, u64)>) -> Member {
    Member {
        name: name.to_owned(),
        ty: ty.to_owned(),
        byte,
        bits,
    }
}

fn record() -> Record {
    Record {
        owner: None,
        tag: "rec".to_owned(),
        size: 64,
        align: 8,
        members: vec![
            member("total", "long:i64", 0, None),
            member("on", "_Bool:u8", 8, Some((0, 1))),
            member("wide", "int:i32", 8, Some((1, 3))),
            member("name", "ptr<char:i8>", 16, None),
            member("label", "const ptr<const char:i8>", 24, None),
            member("data", "ptr<unsigned char:u8>", 32, None),
            member("hook", "ptr<fn(int:i32) -> int:i32>", 40, None),
            member("odd", "ptr<fn() -> int:i32>", 48, None),
            member("priv", "ptr<void>", 56, None),
            member("flag", "_Bool:u8", 60, None),
            member("small", "unsigned char:u8", 61, None),
            member("gone", "int:i32", 62, None),
        ],
    }
}

fn with_port<T>(f: impl FnOnce(&Port<'_>) -> T) -> T {
    let defs: BTreeMap<String, Def> = crate::equiv::lean::parse(PORT)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
    let c_of = BTreeMap::from([("k.m.add".to_owned(), "C.M_c.add".to_owned())]);
    let addressed = BTreeSet::from(["M_c.add".to_owned()]);
    f(&Port {
        text: PORT,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    })
}

#[test]
fn the_pointee_of_a_struct_pointer() {
    assert_eq!(pointee_tag("ptr<struct stream>"), Some("stream"));
    assert_eq!(pointee_tag("ptr<const struct bstr>"), Some("bstr"));
    assert_eq!(pointee_tag("ptr<char:i8>"), None);
    assert_eq!(pointee_tag("struct bstr"), None);
}

#[test]
fn the_fields_of_an_inductive_and_of_a_structure() {
    let f = fields(PORT, "m.Rec").unwrap();
    assert_eq!(f.len(), 11);
    assert_eq!(f[0], ("total".to_owned(), "Std.I64".to_owned()));
    assert_eq!(
        f[4],
        (
            "label".to_owned(),
            "Option (alloc.vec.Vec Std.U8)".to_owned()
        )
    );
    assert_eq!(f[8].0, "priv_");
    let p = fields(PORT, "m.Pair").unwrap();
    assert_eq!(p[0], ("fst".to_owned(), "Std.I32".to_owned()));
    assert_eq!(fields(PORT, "m.None"), None);
    assert_eq!(arrows("A → (B → C) → D"), ["A", "B → C", "D"]);
    assert_eq!(arrows("(A) (B) → C"), ["(A) (B)", "C"]);
}

#[test]
fn each_member_relates_by_its_c_type_and_its_field() {
    let r = with_port(|p| relation(&record(), "m.Rec", p)).unwrap();
    assert_eq!(r.name, "Rel_rec");
    assert_eq!(r.size, 64);
    for fact in [
        "Equiv.FieldIs m p 0 Achates.I64 ⟨v.total.bv⟩ ∧",
        "Equiv.BitsAre m p 8 0 1 v.on.toNat ∧",
        "Equiv.CStrField m p 16 v.name.val ∧",
        "Equiv.OptCStrField m p 24 (v.label.map (·.val)) ∧",
        "Equiv.BytesField m p 32 v.data.val ∧",
        "Equiv.FieldIs m p 40 Achates.Ptr (fn_m_HookFn v.hook) ∧",
        "Equiv.FieldIs m p 60 Bool v.flag ∧",
        "Equiv.FieldIs m p 61 Achates.U8 ⟨v.small.bv⟩\n",
        "def Rel_rec (m : Achates.Mem) (p : Achates.Ptr) (v : k.m.Rec) : Prop :=",
    ] {
        assert!(r.text.contains(fact), "missing `{fact}` in:\n{}", r.text);
    }
    for left in [
        "`wide` (bit-field `int:i32` ↔ `Bool`)",
        "`odd` (no C function for `m.OddFn.Lost`)",
        "`priv` (`ptr<void>` ↔ `Std.U32`)",
        "`gone` (no Rust field of that name)",
    ] {
        assert!(r.text.contains(left), "missing `{left}` in:\n{}", r.text);
    }
    // What the members point to lies outside the record's 64 bytes.
    assert_eq!(r.own.as_deref(), Some("Own_rec"));
    for own in [
        "def Own_rec (m : Achates.Mem) (p : Achates.Ptr) (v : k.m.Rec) : Prop :=",
        "Equiv.FieldApart m p 16 (v.name.val.length + 1) p 64 ∧",
        "Equiv.FieldApart m p 24 (Equiv.optLen (v.label.map (·.val))) p 64 ∧",
        "Equiv.FieldApart m p 32 v.data.val.length p 64\n",
        "Equiv.FieldApart m p 32 v.data.val.length q k\n",
    ] {
        assert!(r.text.contains(own), "missing `{own}` in:\n{}", r.text);
    }
    let map = &r.maps["fn_m_HookFn"];
    assert!(map.contains("def fn_m_HookFn : k.m.HookFn → Achates.Ptr"));
    assert!(map.contains("| .Null => .null\n  | .Add => .fn \"M_c.add\""));
}

#[test]
fn a_function_pointer_by_the_name_the_emitted_c_gives_it() {
    let addressed = BTreeSet::from(["S.S_c.fill".to_owned(), "read".to_owned()]);
    assert_eq!(fn_pointer("S.S.S_c.fill", &addressed), Some("S.S_c.fill"));
    assert_eq!(fn_pointer("S.S.S_c.read", &addressed), Some("read"));
    assert_eq!(fn_pointer("S.S.S_c.seek", &addressed), None);
}

#[test]
fn a_record_with_nothing_to_relate_and_a_struct_without_fields() {
    let empty = Record {
        members: vec![member("gone", "int:i32", 0, None)],
        ..record()
    };
    let e = with_port(|p| relation(&empty, "m.Rec", p)).unwrap_err();
    assert_eq!(e, "no member relates: `gone` (no Rust field of that name)");
    let none = Record {
        members: vec![],
        ..record()
    };
    let r = with_port(|p| relation(&none, "m.Rec", p)).unwrap();
    assert!(r.text.contains("It leaves out no member."));
    assert!(r.text.contains(":=\n  True\n"), "{}", r.text);
    assert_eq!(r.own, None);
    assert!(!r.text.contains("Own_"), "{}", r.text);
    let e = with_port(|p| relation(&record(), "m.Missing", p)).unwrap_err();
    assert_eq!(e, "no fields of `m.Missing` in the Aeneas output");
    let e = with_port(|p| fn_map(p, "m.Rec")).unwrap_err();
    assert_eq!(e, "`m.Rec` is not an enum of names");
}

#[test]
fn a_backend_by_the_variant_that_holds_its_record() {
    let text = "namespace k\n\n\
        structure bk.Priv where\n  data : alloc.vec.Vec Std.U8\n\n\
        structure w.Hd where\n  id : Std.U64\n\n\
        inductive m.Priv where\n| Null : m.Priv\n| Bk : bk.Priv → m.Priv\n| Hd : w.Hd → m.Priv\n\n\
        structure m.Host where\n  pos : Std.I64\n  priv_ : m.Priv\n\nend k\n";
    let (defs, c_of, addressed) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
    let port = Port {
        text,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    };
    let own = Record {
        tag: "priv".to_owned(),
        size: 16,
        align: 8,
        members: vec![member("data", "struct bstr", 0, None)],
        owner: Some("bk".to_owned()),
    };
    let host = Record {
        tag: "host".to_owned(),
        size: 16,
        align: 8,
        members: vec![
            member("pos", "long:i64", 0, None),
            member("priv", "ptr<void>", 8, None),
        ],
        owner: None,
    };
    assert_eq!(payload(&own).as_deref(), Some("bk.Priv"));
    let rel = relation(&own, "bk.Priv", &port).unwrap();
    assert_eq!(rel.name, "Rel_priv_bk");
    assert!(
        rel.text.contains("Equiv.BstrField m p 0 v.data.val\n"),
        "{}",
        rel.text
    );
    assert!(
        rel.text.contains("`struct priv` of `bk.c` at `p`"),
        "{}",
        rel.text
    );
    let b = backend(&own, &rel, &host, "m.Host", &port).unwrap();
    assert_eq!((b.name.as_str(), b.field.as_str()), ("Backend_bk", "priv_"));
    assert!(b.text.contains(
        "∃ q w, v.priv_ = k.m.Priv.Bk w ∧ Equiv.FieldIs m p 8 Achates.Ptr q ∧ Rel_priv_bk m q w"
    ));
    let bare = Record {
        members: vec![member("pos", "long:i64", 0, None)],
        ..host.clone()
    };
    let e = backend(&own, &rel, &bare, "m.Host", &port).err().unwrap();
    assert_eq!(e, "`struct host` has no `void *priv`");
    // A backend whose state is an object of the world: a handle.
    let hd = Handle {
        stem: "hd",
        member: "priv",
        ty: "w.Hd",
        size: "S.contextSize",
    };
    let b = handle_backend(&hd, &host, "m.Host", &port).unwrap();
    assert_eq!((b.name.as_str(), b.field.as_str()), ("Backend_hd", "priv_"));
    assert!(
        b.text.contains(
            "∃ q k, v.priv_ = k.m.Priv.Hd k ∧ Equiv.FieldIs m p 8 Achates.Ptr q ∧\n    \
             q ≠ Achates.Ptr.null ∧ names q k.id\n"
        ),
        "{}",
        b.text
    );
    let e = handle_backend(&hd, &bare, "m.Host", &port).err().unwrap();
    assert_eq!(e, "`struct host` has no `void *priv`");
    let gone = Handle { ty: "w.Gone", ..hd };
    let e = handle_backend(&gone, &host, "m.Host", &port).err().unwrap();
    assert_eq!(e, "no variant holds `w.Gone`");
    let lost = Record {
        owner: Some("gone".to_owned()),
        ..own
    };
    let e = backend(&lost, &rel, &host, "m.Host", &port).err().unwrap();
    assert_eq!(e, "no variant holds `gone.Priv`");
}

#[test]
fn a_dispatcher_is_no_function_of_its_variant() {
    // `call_get` matches on the enum and calls each variant's function,
    // one through a bind; `get` calls the dispatcher in each arm that
    // Aeneas writes out for its `_`.
    let text = "namespace k\n\n\
        inductive m.GetFn where\n| Null : m.GetFn\n| A : m.GetFn\n| B : m.GetFn\n\n\
        def m.call_get (s : m.S) : Result Std.I32 := do\n  match s.get with\n  \
        | m.GetFn.Null => fail panic\n  | m.GetFn.A =>\n    let (i, s1) ←\n      \
        a.get s\n    ok i\n  | m.GetFn.B =>\n    b.get s\n\n\
        def m.get (s : m.S) : Result Std.I32 := do\n  match s.get with\n  \
        | m.GetFn.Null => ok 0#i32\n  | m.GetFn.A =>\n    m.call_get s\n  \
        | m.GetFn.B =>\n    m.call_get s\n\n\
        def a.get (s : m.S) : Result Std.I32 := do\n  ok 1#i32\n\n\
        def b.get (s : m.S) : Result Std.I32 := do\n  ok 2#i32\n\nend k\n";
    let defs: BTreeMap<String, Def> = crate::equiv::lean::parse(text)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
    let (c_of, addressed) = (BTreeMap::new(), BTreeSet::new());
    let port = Port {
        text,
        root: "k",
        defs: &defs,
        c_of: &c_of,
        addressed: &addressed,
    };
    assert_eq!(
        dispatched(&port, "m.GetFn", "A").as_deref(),
        Some("k.a.get")
    );
    assert_eq!(
        dispatched(&port, "m.GetFn", "B").as_deref(),
        Some("k.b.get")
    );
    assert_eq!(dispatched(&port, "m.GetFn", "Null"), None);
}

#[test]
fn the_module_holds_each_map_once() {
    let r = with_port(|p| relation(&record(), "m.Rec", p)).unwrap();
    let text = module(
        &["Equiv.Struct".to_owned()],
        "Equiv.KGen",
        [&r, &r].into_iter(),
    );
    assert!(text.starts_with("import Equiv.Struct\n"));
    assert!(text.contains("namespace Equiv.KGen\n"));
    assert!(text.ends_with("end Equiv.KGen\n"));
    assert_eq!(text.matches("def fn_m_HookFn").count(), 1);
    assert_eq!(text.matches("def Rel_rec").count(), 2);
}

#[test]
fn integer_types_by_their_ir_names() {
    assert_eq!(int_type("long:i64").as_deref(), Some("I64"));
    assert_eq!(int_type("unsigned int:u32").as_deref(), Some("U32"));
    assert_eq!(int_type("_Bool:u8"), None);
    assert_eq!(int_type("double:f64"), None);
    assert_eq!(int_type("__int128:i128"), None);
    assert_eq!(int_type("ptr<char:i8>>"), None);
    assert_eq!(char_ptr("ptr<int:i32>"), None);
}

#[test]
fn a_type_sheds_only_the_parentheses_around_all_of_it() {
    for (t, want) in [
        ("a", "a"),
        ("(a)", "a"),
        ("((a) × b)", "(a) × b"),
        ("(a) × (b)", "(a) × (b)"),
        ("((a) × b) × (c)", "((a) × b) × (c)"),
        ("(a", "(a"),
    ] {
        assert_eq!(bare(t), want);
    }
}

#[test]
fn only_a_struct_with_its_members_is_laid_out() {
    let (dir, entries) = crate::tests::fixture(&[(
        "main.c",
        "struct s { int a; long b; }; union u { int a; }; struct fwd; struct other { char c; };\n\
         int f(struct s *p, union u *q, struct fwd *r, struct other *o)\n\
         { return p->a + q->a + o->c + (r != 0); }\n",
    )]);
    let entry = entries.first().unwrap();
    let tu = crate::frontend::load(entry, false).unwrap().tu;
    assert!(defines(&tu, "s") && defines(&tu, "other"));
    for tag in ["u", "fwd", "none"] {
        assert!(!defines(&tu, tag), "{tag}");
    }
    let tags = ["s", "u", "fwd", "none"].map(str::to_owned).into();
    let laid: Vec<(String, u64)> = records(entry, &tu, &tags)
        .unwrap()
        .into_iter()
        .map(|r| (r.tag, r.size))
        .collect();
    assert_eq!(laid, [("s".to_owned(), 16)]);
    std::fs::remove_dir_all(dir).unwrap();
}
