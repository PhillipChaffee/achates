//! Tests of the tagged trees' relation and of the comparison template.

#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::path::PathBuf;

use super::*;
use crate::equiv::lean;
use crate::equiv::structs::Member;
use crate::equiv::tree_eq::{self, Names, Side};
use crate::ir::{EnumDef, Field, RecordDef};
use crate::types::{IntKind, IntType, QualType, TagName, Type};

/// The Aeneas output the misc pilot was run with.
const RUST: &str = include_str!("testdata/MiscRec/RmpvMisc.lean");

/// The tree `struct mpv_node` as clang gave it for the misc pilot.
fn mpv_node() -> CTree {
    let list: Vec<CTree> = serde_json::from_str(include_str!("testdata/misc_trees.json")).unwrap();
    list.into_iter().next().unwrap()
}

fn defs() -> BTreeMap<String, Def> {
    lean::parse(RUST)
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect()
}

fn derived(c: &CTree) -> Result<Tree, String> {
    derive(c, "node.MpvNode", RUST, "rmpv_misc", &defs())
}

fn names() -> Names {
    Names {
        ns: "Equiv.Gen".to_owned(),
        c_node: "C.equal_mpv_node".to_owned(),
        c_value: "C.equal_mpv_value".to_owned(),
        r_node: "R.equal_mpv_node".to_owned(),
        r_value: "R.equal_mpv_value".to_owned(),
        r_lists: "R.equal_lists".to_owned(),
        r_loop: "R.equal_lists_loop".to_owned(),
        r_format: "R.node_format".to_owned(),
        keyed: vec![
            ("NodeArray".to_owned(), false),
            ("NodeMap".to_owned(), true),
        ],
    }
}

#[test]
fn each_constructor_gets_its_tag_and_the_union_member_its_payload_fits() {
    let t = derived(&mpv_node()).unwrap();
    let got: Vec<(&str, i128, &Payload)> = t
        .variants
        .iter()
        .map(|v| (v.name.as_str(), v.tag, &v.payload))
        .collect();
    let scalar = |s: &str| Payload::Scalar(s.to_owned());
    assert_eq!(
        got,
        vec![
            ("None", 0, &Payload::Unit),
            ("String", 1, &Payload::CStr),
            ("Flag", 3, &scalar("I32")),
            ("Int64", 4, &scalar("I64")),
            ("Double", 5, &Payload::Bits("U64".to_owned())),
            ("NodeArray", 7, &Payload::List),
            ("NodeMap", 8, &Payload::List),
            ("ByteArray", 9, &Payload::Bytes),
        ]
    );
    assert_eq!(
        t.list,
        Some(List {
            tag: "mpv_node_list".to_owned(),
            rust: "rmpv_misc.node.MpvNodeList".to_owned(),
            count_at: 0,
            values: ("values".to_owned(), 8),
            keys: Some(("keys".to_owned(), 16)),
        })
    );
    assert_eq!(t.whole, Some(("MPV_FORMAT_NODE".to_owned(), 6)));
    assert_eq!((t.size, t.kind_at, t.kind_ty.as_str()), (16, 8, "U32"));
    assert!(
        t.consts
            .contains(&"rmpv_misc.node.MPV_FORMAT_NODE_MAP".to_owned())
    );
}

#[test]
fn the_relation_reads_each_payload_where_the_union_holds_it() {
    let t = derived(&mpv_node()).unwrap();
    let text = module(&["Equiv.Tree".to_owned()], "Equiv.Gen", &[t]);
    for line in [
        "import Equiv.Tree",
        "namespace Equiv.Gen",
        "  | .NodeMap _ => 8",
        "FieldIs m p 8 U32 (UInt.ofInt 32 (Tag_mpv_node v))",
        "    | .String x => CStrField m p 0 x.val",
        "    | .Double x => FieldIs m p 0 U64 ⟨x.bv⟩",
        "    | .NodeArray x => ∃ q, FieldIs m p 0 Ptr q ∧ \
         Rel_mpv_node_list (Rel_mpv_node P d) m q x",
        "    | .ByteArray x => ∃ q, FieldIs m p 0 Ptr q ∧ BstrField m q 0 x.val",
        "ArrayAt elem m q 16 x.values.val.length x.values.val",
        "CStrField m e 0 k.val) m q 8 x.values.val.length x.keys.val)",
        "  | .Double _ => False",
        "  | .ByteArray _ => False",
        "theorem Tag_mpv_node.bound",
        "end Equiv.Gen",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
}

#[test]
fn the_relation_survives_a_memory_that_keeps_its_blocks() {
    let t = derived(&mpv_node()).unwrap();
    let text = t.text();
    for line in [
        "theorem Rel_mpv_node.kept (P : rmpv_misc.node.MpvNode → Prop) {m m' : Mem} \
         (hk : CStr.Kept m.blocks m'.blocks) :",
        "∀ d p v, Rel_mpv_node P d m p v → Rel_mpv_node P d m' p v := by",
        "    | None =>\n      simp only [Rel_mpv_node] at h ⊢\n      \
         exact ⟨h.1, kept_fieldIs hk h.2.1, h.2.2⟩",
        "    | String x =>\n      simp only [Rel_mpv_node] at h ⊢\n      \
         exact ⟨h.1, kept_fieldIs hk h.2.1, kept_cStrField hk h.2.2⟩",
        "    | Double x =>\n      simp only [Rel_mpv_node] at h ⊢\n      \
         exact ⟨h.1, kept_fieldIs hk h.2.1, kept_fieldIs hk h.2.2⟩",
        "    | NodeMap x =>\n      simp only [Rel_mpv_node, Rel_mpv_node_list] at h ⊢",
        "kept_arrayAt hk (fun e x hx => ih e x hx) h7",
        "kept_arrayAt hk (fun e x hx => kept_cStrField hk hx) h9",
        "    | ByteArray x =>",
        "kept_bstrField hk h4⟩",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
    // Every constructor has its case.
    assert_eq!(text.matches("\n      simp only [Rel_mpv_node").count(), 8);
}

#[test]
fn a_list_without_keys_is_its_count_and_elements() {
    let mut c = mpv_node();
    let list = c.pointees.get_mut("mpv_node_list").unwrap();
    list.members.retain(|m| m.name != "keys");
    let text = RUST.replace(
        "  alloc.vec.Vec (alloc.vec.Vec Std.U8) →\n  node.MpvNodeList",
        "  node.MpvNodeList",
    );
    let text = text.replace("def node.MpvNodeList.keys", "def node.MpvNodeList.gone");
    let t = derive(&c, "node.MpvNode", &text, "rmpv_misc", &defs()).unwrap();
    let l = t.list.as_ref().unwrap();
    assert_eq!(l.keys, None);
    let rel = t.text();
    assert!(!rel.contains("CStrField m e 0"), "{rel}");
    assert!(
        rel.contains("⟨h1, h2, q, h3, h4, h5, ⟨q1, h6, h7⟩⟩"),
        "{rel}"
    );
    // The C strings of the `String` constructor alone go through `strcmp`.
    let aux = tree_eq::aux(&t, &names(), "g");
    assert_eq!(aux.matches("Equiv.Tree.strcmp_eq").count(), 1);
}

#[test]
fn a_tree_the_union_cannot_hold_is_refused_with_the_reason() {
    let refused = |edit: &dyn Fn(&mut CTree), why: &str| {
        let mut c = mpv_node();
        edit(&mut c);
        let err = derived(&c).unwrap_err();
        assert!(err.contains(why), "{err}");
    };
    refused(
        &|c| c.constants.retain(|(k, _)| k != "MPV_FORMAT_FLAG"),
        "no constant of the tag's enum for `Flag`",
    );
    refused(
        &|c| c.members.retain(|(m, _)| m != "flag"),
        "no member of the union of `struct mpv_node` holds `Flag`'s `Std.I32`",
    );
    refused(
        &|c| {
            c.members.retain(|(m, _)| m != "flag");
            c.members.push(("x".to_owned(), "int:i32".to_owned()));
            c.members.push(("y".to_owned(), "int:i32".to_owned()));
        },
        "several members of the union hold `Flag`'s `Std.I32`",
    );
    refused(
        &|c| {
            for m in &mut c.record.members {
                m.byte = 8 - m.byte;
            }
        },
        "the union of `struct mpv_node` is not at its start",
    );
    refused(
        &|c| {
            c.pointees.remove("mpv_node_list");
        },
        "no layout of the C struct of `node.MpvNodeList`",
    );
    let list = |edit: &dyn Fn(&mut Vec<Member>), why: &str| {
        refused(
            &|c| edit(&mut c.pointees.get_mut("mpv_node_list").unwrap().members),
            why,
        );
    };
    list(
        &|ms| ms.retain(|m| m.name != "values"),
        "no array of `struct mpv_node` in `node.MpvNodeList`",
    );
    list(
        &|ms| ms.retain(|m| m.name != "num"),
        "no one `int` count in `struct mpv_node_list`",
    );
    list(
        &|ms| {
            for m in ms.iter_mut().filter(|m| m.name == "keys") {
                m.ty = "ptr<void>".to_owned();
            }
        },
        "`node.MpvNodeList` has fields the relation does not know",
    );
    let err = derive(&mpv_node(), "node.Nothing", RUST, "rmpv_misc", &defs()).unwrap_err();
    assert_eq!(err, "`node.Nothing` is not an enum");
}

#[test]
fn names_are_compared_without_case_or_underscores() {
    assert_eq!(norm("Node_Array"), "nodearray");
    assert_eq!(
        common_prefix(&["MPV_FORMAT_NONE", "MPV_FORMAT_NODE"]),
        "MPV_FORMAT_"
    );
    assert_eq!(common_prefix(&["A", "B"]), "");
    assert_eq!(common_prefix(&[]), "");
    let text = "inductive T where\n| A : T\n| B : X → Y → T\n";
    assert_eq!(constructors(text, "T"), None);
    assert_eq!(constructors("inductive T where\n\nend", "T"), None);
    assert_eq!(
        constructors("inductive T where\n| A : T\n| B : X → T\n", "T"),
        Some(vec![
            ("A".to_owned(), None),
            ("B".to_owned(), Some("X".to_owned()))
        ])
    );
}

#[test]
fn the_comparison_template_has_a_step_for_each_payload() {
    let t = derived(&mpv_node()).unwrap();
    let aux = tree_eq::aux(&t, &names(), "g");
    for part in [
        "def g.NodeOK (d : Nat) : Prop :=",
        "theorem g.list_NodeArray",
        "(forIn_agree (rf := fun s => R.equal_lists_loop x y false s)",
        "theorem g.list_NodeMap",
        "(forIn_agree (rf := fun s => R.equal_lists_loop x y true s)",
        "theorem g.value_step",
        "theorem g.format_tag",
        "theorem g.node_step",
        "theorem g.both",
        "  · simp only [Equiv.Gen.Rel_mpv_node, Equiv.Gen.Cmp_mpv_node] at ha\n",
        "obtain rfl := Equiv.Tree.fmt_lit (k := 8) hfa (by norm_num)\n    \
         exact g.list_NodeMap d f m a b _ _ ih (by omega) ha hb",
        "    tree_eval [ha.2, hb.2]\n",
    ] {
        assert!(aux.contains(part), "{part}\n{aux}");
    }
    // The keys are compared in the map's loop alone; each list theorem,
    // the value step and the node step have the tier's budget.
    assert_eq!(aux.matches("vec_index_ok x.keys s").count(), 1);
    assert_eq!(aux.matches("Equiv.Tree.strcmp_eq").count(), 2);
    assert_eq!(aux.matches(crate::equiv::prove::STEP_BUDGET).count(), 4);
    let node = tree_eq::script(&t, &names(), "g", Side::Node);
    assert!(
        node.contains("(g.both (da + db)).1 m a b v_a v_b"),
        "{node}"
    );
    let value = tree_eq::script(&t, &names(), "g", Side::Value);
    assert!(value.contains("fmt_lit (k := 6) h6"), "{value}");
    assert!(value.contains("rw [R.equal_mpv_value.eq_def]"), "{value}");
}

/// A translation unit of `struct node { union { char *s; int i; struct
/// list *l; } u; enum kind k; }`.
fn unit() -> TranslationUnit {
    let target = crate::target::from_macros(
        "#define __CHAR_BIT__ 8\n#define __SHRT_WIDTH__ 16\n#define __INT_WIDTH__ 32\n\
         #define __LONG_WIDTH__ 64\n#define __LLONG_WIDTH__ 64\n#define __BOOL_WIDTH__ 8\n\
         #define __POINTER_WIDTH__ 64\n#define __SIZEOF_FLOAT__ 4\n#define __SIZEOF_DOUBLE__ 8\n",
    )
    .unwrap();
    let int = |kind, bits, signed| IntType { kind, bits, signed };
    let plain = QualType::plain;
    let ptr = |t: Type| plain(Type::Pointer(Box::new(plain(t))));
    let field = |name: &str, ty: QualType| Field {
        name: name.to_owned(),
        ty,
        bit_width: None,
    };
    let anon = TagName::Anon("t.c:1:1".to_owned());
    let union = RecordDef {
        kind: RecordKind::Union,
        name: anon.clone(),
        fields: Some(vec![
            field("s", ptr(Type::Int(int(IntKind::Char, 8, true)))),
            field("i", plain(Type::Int(int(IntKind::Int, 32, true)))),
            field(
                "l",
                ptr(Type::Record {
                    kind: RecordKind::Struct,
                    name: TagName::Tag("list".to_owned()),
                }),
            ),
        ]),
        attrs: vec![],
    };
    let kind = TagName::Tag("kind".to_owned());
    let en = EnumDef {
        name: kind.clone(),
        underlying: Ok(int(IntKind::UInt, 32, false)),
        constants: vec![("K_NONE".to_owned(), 0), ("K_S".to_owned(), 1)],
    };
    TranslationUnit {
        file: "t.c".to_owned(),
        target,
        functions: vec![],
        records: std::iter::once(((RecordKind::Union, anon), union)).collect(),
        enums: std::iter::once((kind, en)).collect(),
        globals: BTreeMap::new(),
    }
}

fn record(tag: &str, members: &[(&str, &str, u64)], owner: Option<&str>) -> Record {
    Record {
        tag: tag.to_owned(),
        size: 16,
        align: 8,
        members: members
            .iter()
            .map(|(name, ty, byte)| Member {
                name: (*name).to_owned(),
                ty: (*ty).to_owned(),
                byte: *byte,
                bits: None,
            })
            .collect(),
        owner: owner.map(str::to_owned),
    }
}

#[test]
fn a_struct_of_one_enum_and_one_union_is_a_tree() {
    let entry = Entry {
        directory: PathBuf::from("/b"),
        file: "t.c".into(),
        path: PathBuf::from("/b/t.c"),
        argv: vec!["cc".into(), "t.c".into()],
        only: None,
    };
    let node = [
        ("u", "union (anonymous at t.c:1:1)", 0),
        ("k", "enum kind", 8),
    ];
    let records: BTreeMap<String, Record> = [
        ("node".to_owned(), record("node", &node, None)),
        ("own".to_owned(), record("own", &node, Some("file"))),
        (
            "flat".to_owned(),
            record("flat", &[("k", "enum kind", 0)], None),
        ),
        (
            "two".to_owned(),
            record("two", &[("k", "enum kind", 0), ("j", "enum kind", 4)], None),
        ),
    ]
    .into_iter()
    .collect();
    let mut out = BTreeMap::new();
    add(&entry, &unit(), &records, &mut out).unwrap();
    assert_eq!(out.keys().collect::<Vec<_>>(), vec!["node"]);
    let c = &out["node"];
    assert_eq!((c.kind.as_str(), c.union.as_str()), ("k", "u"));
    assert_eq!(c.kind_ty, "U32");
    assert_eq!(
        c.members,
        vec![
            ("s".to_owned(), "ptr<char:i8>".to_owned()),
            ("i".to_owned(), "int:i32".to_owned()),
            ("l".to_owned(), "ptr<struct list>".to_owned()),
        ]
    );
    assert_eq!(c.constants.len(), 2);
    assert!(c.pointees.is_empty());
    // Added once: a second unit leaves it.
    add(&entry, &unit(), &records, &mut out).unwrap();
    assert_eq!(out.len(), 1);
}

#[test]
fn a_payload_fits_a_member_of_its_own_type_only() {
    let mut c = mpv_node();
    let bytes = |ty: &str, at: u64, n_ty: &str, n_at: u64| {
        record(
            "byte_array",
            &[("data", ty, at), ("size", n_ty, n_at)],
            None,
        )
    };
    let ty = "ptr<struct byte_array>";
    let (data, size) = ("ptr<void>", "unsigned long:u64");
    for (r, fit) in [
        (bytes(data, 0, size, 8), true),
        (bytes("long:i64", 0, size, 8), false),
        (bytes(data, 8, size, 8), false),
        (bytes(data, 0, "int:i32", 8), false),
        (bytes(data, 0, size, 16), false),
        (record("byte_array", &[("data", data, 0)], None), false),
    ] {
        c.pointees.insert("byte_array".to_owned(), r);
        let found = fits(&c, ty, "alloc.vec.Vec Std.U8", None);
        assert_eq!(found, fit.then_some(Payload::Bytes));
    }
    let list = Some("node.NodeList");
    let scalar = |t: &str| Some(Payload::Scalar(t.to_owned()));
    for (cty, rty, want) in [
        ("ptr<char:i8>", "alloc.vec.Vec Std.U8", Some(Payload::CStr)),
        (
            "double:f64",
            "Std.U64",
            Some(Payload::Bits("U64".to_owned())),
        ),
        ("float:f32", "Std.U64", None),
        ("unsigned long:u64", "Std.U64", scalar("U64")),
        ("int:i32", "Std.I32", scalar("I32")),
        ("int:i32", "Std.U32", None),
        ("_Bool:u8", "Std.U8", None),
        ("int:i32", "Bool", None),
        (
            "ptr<struct node_list>",
            "node.NodeList",
            Some(Payload::List),
        ),
        ("ptr<struct other>", "node.NodeList", None),
        ("int:i32", "node.NodeList", None),
    ] {
        assert_eq!(fits(&c, cty, rty, list), want, "{cty} {rty}");
    }
}
