#![expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]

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
        c_fn: "M.read".to_owned(),
        r_fn: "r.read".to_owned(),
        parent: "up".to_owned(),
        dst: "dst".to_owned(),
        src: "src".to_owned(),
    }
}

fn def(params: &[(&str, &str)], ret: &str) -> Def {
    Def {
        name: "M.read".to_owned(),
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

fn callee(name: &str) -> Callee {
    Callee {
        name: name.to_owned(),
        c: format!("M.{name}"),
        rust: format!("r.{name}"),
        unfold: vec![format!("r.{name}"), "r.digit".to_owned()],
    }
}

/// The tactic of a C side of the steps `ops`, whose port has the loops
/// named.
fn tactic_of(
    ops: &[String],
    more: &More,
    callees: &[&str],
    loops: &[&str],
) -> Result<String, String> {
    let callees: Vec<Callee> = callees.iter().map(|n| callee(n)).collect();
    let loops: Vec<String> = loops.iter().map(|n| (*n).to_owned()).collect();
    let site = Site {
        tree: &tree(),
        names: &names(),
        more,
        callees: &callees,
        loops: &loops,
    };
    tactic(ops, &site)
}

#[test]
fn a_reader_takes_the_node_the_text_and_the_position_and_gives_them_back() {
    let params = [("dst", "N"), ("src", "Slice Std.U8"), ("pos", "Std.Usize")];
    let ret = "Result (Std.I32 × N × (Slice Std.U8) × Std.Usize)";
    assert!(reads(&def(&params, ret), "N"));
    assert!(!reads(&def(&params, ret), "Other"));
    assert!(!reads(&def(&params, "Result (Std.I32 × N)"), "N"));
    assert!(!reads(&def(&params[..2], ret), "N"));
}

#[test]
fn the_c_side_takes_the_parent_the_node_and_the_cursor_and_returns_an_int() {
    let all = [
        ("fuel", "Nat"),
        ("up", "Ptr"),
        ("dst", "Ptr"),
        ("src", "Ptr"),
    ];
    let named = params(&def(&all, "M I32"), &tree()).unwrap();
    assert_eq!(named, ("up".to_owned(), "dst".to_owned(), "src".to_owned()));
    let why = params(&def(&all[..3], "M I32"), &tree()).unwrap_err();
    assert!(why.contains("does not take the talloc parent"), "{why}");
    let why = params(&def(&all, "M Unit"), &tree()).unwrap_err();
    assert!(why.contains("returns no `int`"), "{why}");
}

#[test]
fn a_node_of_another_layout_is_not_taken() {
    let all = [("up", "Ptr"), ("dst", "Ptr"), ("src", "Ptr")];
    let mut other = tree();
    other.kind_at = 0;
    let why = params(&def(&all, "M I32"), &other).unwrap_err();
    assert!(why.contains("laid out other"), "{why}");
}

#[test]
fn the_statement_takes_room_for_the_node_a_text_and_its_cursor() {
    let s = statement("read", &tree(), &names(), &More::default());
    for part in [
        "(h_up : Equiv.TallocParent m up)",
        "(h_dst : Equiv.Host.Writable m dst 16 8)",
        "(h_src_text : Equiv.Host.Writable m (.obj b_src o_src) s_src.length 1)",
        "(h_dst_text : Equiv.ApartAt dst 16 (.obj b_src o_src) (s_src.length + 1))",
        "Equiv.Read.Gives (Equiv.Tree.Holds (Equiv.Gen.Rel_n (fun v => ∃ x, v = .String x))) 16 8 m dst src",
        "(fun fuel => M.read fuel up dst src) m",
        "(r.read v_dst s_src pos_src) := by\n  TACTIC\n",
    ] {
        assert!(s.contains(part), "{part}: {s}");
    }
}

#[test]
fn the_preconditions_name_the_room_the_text_and_that_they_lie_apart() {
    let p = preconditions(&tree(), &names(), &More::default());
    assert_eq!(p.len(), 4);
    assert!(p[1].contains("16 bytes"), "{p:?}");
    assert!(p[2].contains("fewer than `Equiv.allocBound`"), "{p:?}");
    assert!(p[3].contains("lie apart"), "{p:?}");
}

#[test]
fn the_name_readers_tactic_names_its_two_tests_and_both_loops() {
    let ops: Vec<String> = READ_NAME.split_whitespace().map(str::to_owned).collect();
    let s = tactic_of(&ops, &More::default(), &["first", "next"], &[]).unwrap();
    assert!(
        s.starts_with("sim_read_name r.read r.read_loop0 r.read_loop1 parent h_up"),
        "{s}"
    );
    assert!(
        s.contains("first h_first next h_next r.next (by simp [r.next, r.digit]) node"),
        "{s}"
    );
    let why = tactic_of(&ops, &More::default(), &["first"], &[]).unwrap_err();
    assert!(why.contains("other steps"), "{why}");
    let why = tactic_of(&ops[1..], &More::default(), &["a", "b"], &[]).unwrap_err();
    assert!(why.contains("other steps"), "{why}");
}

fn all_values() -> More {
    More {
        escapes: Some(("S.init".to_owned(), "r.unescape".to_owned())),
        depth: Some("deep".to_owned()),
    }
}

#[test]
fn a_reader_of_values_takes_the_depth_and_errnos_word() {
    let s = statement("read", &tree(), &names(), &all_values());
    for part in [
        "theorem read [Achates.Adjacency] (m : Achates.Mem) (h_statics : Equiv.StaticsReady S.init m)",
        "(h_src_text_heap : Equiv.NotStatic S.init (.obj b_src o_src))",
        "(h_src_text_heap : Equiv.NotStatic S.init (.obj b_src o_src)) (deep : Achates.I32)",
        "(h_p_errno_dst : Equiv.ApartAt p_errno 4 dst 16)",
        "(Equiv.Gen.Rel_n (fun _ => True))) 16 8 m dst src",
        "s_src pos_src [(p_errno, 4)])",
        "(fun fuel => M.read fuel up dst src deep) m",
        "(r.read v_dst s_src pos_src (Equiv.i32 deep)) := by\n  TACTIC\n",
    ] {
        assert!(s.contains(part), "{part}: {s}");
    }
    let p = preconditions(&tree(), &names(), &all_values());
    assert_eq!(p.len(), 7);
    assert!(p[6].contains("the address of `errno`"), "{p:?}");
}

#[test]
fn a_reader_of_values_is_a_reader_that_takes_a_depth_last() {
    let mut port = [("dst", "N"), ("src", "Slice Std.U8"), ("pos", "Std.Usize")].to_vec();
    let ret = "Result (Std.I32 × N × (Slice Std.U8) × Std.Usize)";
    assert!(!reads_value(&def(&port, ret), "N"));
    port.push(("deep", "Std.I32"));
    assert!(reads_value(&def(&port, ret), "N"));
    assert!(!reads(&def(&port, ret), "N"));
    assert!(!reads_value(&def(&[], ret), "N"));

    let mut c = [
        ("fuel", "Nat"),
        ("up", "Ptr"),
        ("dst", "Ptr"),
        ("src", "Ptr"),
    ]
    .to_vec();
    let why = value_params(&def(&c, "M I32"), &tree()).unwrap_err();
    assert!(why.contains("no depth"), "{why}");
    c.push(("deep", "I32"));
    let named = value_params(&def(&c, "M I32"), &tree()).unwrap();
    assert_eq!(named.3, "deep");
    assert_eq!((named.0.as_str(), named.2.as_str()), ("up", "src"));
    assert!(value_params(&def(&[], "M I32"), &tree()).is_err());
}

#[test]
fn the_string_readers_tactic_gives_what_it_asks_of_the_escapes_reader() {
    let ops: Vec<String> = READ_QUOTED.split_whitespace().map(str::to_owned).collect();
    let more = More {
        depth: None,
        ..all_values()
    };
    let steps = ["eat", "view", "unescape"];
    let s = tactic_of(&ops, &more, &steps, &["r.scan_loop"]).unwrap();
    for part in [
        "FuelMono fun fuel => M.unescape fuel ctx d s := by",
        "have esc : Equiv.Read.EscapeSpec S.init M.unescape r.unescape := by",
        "  apply h_unescape <;> assumption\nhave h_src_room := Equiv.Read.escapeRoom h_src_small\n\
         sim_read_quoted r.read r.scan_loop parent h_up slot",
        "eat h_eat view M.view escape esc mono h_src_room node Equiv.Gen.Rel_n names up",
    ] {
        assert!(s.contains(part), "{part}: {s}");
    }
    assert!(tactic_of(&ops, &more, &steps, &[]).is_err());
    assert!(tactic_of(&ops, &More::default(), &steps, &["r.scan_loop"]).is_err());
}
