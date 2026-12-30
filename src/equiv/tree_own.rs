//! What a function that adds to the list of a tagged tree's node needs of
//! the tree besides its relation ([`tree`](super::tree)): the relation
//! says what each node reads as, and a call that moves an array of the
//! list needs to know where its elements lie.
//!
//! `Own_<tag>` is the relation and, for a list with no keys, that the
//! node owns its array of elements (`Equiv.Tree.OwnArr`,
//! `Equiv/TreeGrow.lean`): the list and the array are talloc allocations
//! in blocks of their own, and each element depends on its own bytes and
//! on neither of the two blocks. For a list with as many keys as
//! elements it says that the node owns both arrays (`Equiv.Tree.OwnMap`,
//! `Equiv/TreeMap.lean`): the same of the list, the elements' array and
//! the keys' array, three blocks, and that no element or key depends on
//! a block of a set the relation names, the empty one unless a theorem
//! gives another. For a node with no list it says that
//! the union reads as a pointer, which the C side loads before it tests
//! the tag.
//!
//! The library fixes the layout it is written for; a tree with another
//! layout gets no such relation, and no template that needs one.

use std::fmt::Write as _;

use super::tree::{Payload, Tree};

/// The library module of the ownership, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeGrow", "Equiv/TreeGrow.lean");

/// Whether `t` has the layout `Equiv/TreeGrow.lean` is written for: a
/// 16-byte node aligned to 8 with the union first and a 32-bit unsigned
/// tag at byte 8, and a list struct of the count, the elements' array
/// and the keys' array at bytes 0, 8 and 16.
pub(crate) fn fits(t: &Tree) -> bool {
    let list = t.list.as_ref().is_some_and(|l| {
        l.count_at == 0 && l.values.1 == 8 && l.keys.as_ref().is_some_and(|k| k.1 == 16)
    });
    list && t.size == 16 && t.align == 8 && t.kind_at == 8 && t.kind_ty == "U32"
}

/// The name of the relation, without the namespace.
pub(crate) fn own(t: &Tree) -> String {
    format!("Own_{}", t.tag)
}

/// The name of the lemma that gives the tree's relation of the list
/// constructor `ctor` from its ownership, without the namespace.
pub(crate) fn of_own(t: &Tree, ctor: &str) -> String {
    format!("{}.of_own_{ctor}", t.rel())
}

/// The relation of the tree with no property of its nodes, as the module
/// of the relations writes it.
fn holds(t: &Tree) -> String {
    format!("Equiv.Tree.Holds ({} (fun _ => True))", t.rel())
}

/// The library module of the ownership of a list with keys, and its file.
pub(crate) const MAP_MODULE: (&str, &str) = ("Equiv.TreeMap", "Equiv/TreeMap.lean");

/// The library module of the ownership in a memory that keeps every
/// block, and its file.
pub(crate) const KEPT_MODULE: (&str, &str) = ("Equiv.TreeCall", "Equiv/TreeCall.lean");

/// The relation of a key of a list at the place that holds its address:
/// the C string there is the port's bytes, as the tree's relation says it.
pub(crate) const KEY: &str =
    "(fun m e (k : Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) => CStrField m e 0 k.val)";

/// The name of the lemma that gives the tree's relation of the list
/// constructor `ctor` from the ownership of both its arrays, without the
/// namespace.
pub(crate) fn of_own_map(t: &Tree, ctor: &str) -> String {
    format!("{}.of_ownMap_{ctor}", t.rel())
}

/// The binders of a theorem about the map of a node that keeps the
/// elements and the keys clear of a set `Z` of the caller's blocks: what a
/// caller with a local of its own needs, whose block ends after the call.
pub(crate) const APART: &str = "(Z : Nat → Prop) (h_Z : ∀ b, Z b → b < m.blocks.size)";

/// What [`APART`] assumes, in words, for the report.
pub(crate) const APART_WORDS: &str = "`Z` is any set of blocks the memory has (`h_Z`), none of \
     which an element or a key of the map depends on; the call leaves that so. The empty set \
     is always one";

/// `OwnMap` of the elements `xs` and the keys `ks` of a list constructor
/// with the tag `tag`, clear of the blocks `Z`.
fn own_map(t: &Tree, tag: i128, xs: &str, ks: &str) -> String {
    format!(
        "OwnMap Z ({}) {KEY} (UInt.ofInt 32 {tag}) m p {xs} {ks}",
        holds(t)
    )
}

/// `OwnArr` of the elements `xs` of a list constructor with the tag `tag`.
fn own_arr(t: &Tree, tag: i128, xs: &str) -> String {
    format!("OwnArr ({}) (UInt.ofInt 32 {tag}) m p {xs}", holds(t))
}

/// The lemmas of a tree's ownership that its users' scripts take: the tag
/// member of a related node, and a node owned in a memory that keeps
/// every block.
fn moved(t: &Tree) -> String {
    let (rust, rel, own) = (&t.rust, t.rel(), own(t));
    let mut s = String::new();
    let _ = write!(
        s,
        "\n/-- The tag member of a related node holds its constructor's tag. -/\n\
         theorem {rel}.tag_member {{m : Mem}} {{p : Ptr}} {{v : {rust}}}\n    \
         (h : Equiv.Tree.Holds ({rel} (fun _ => True)) m p v) :\n    \
         FieldIs m p {kind_at} {kind_ty} (UInt.ofInt 32 ({tag_fn} v)) := by\n  \
         obtain ⟨d, hr⟩ := h\n  \
         cases d with\n  \
         | zero => exact hr.elim\n  \
         | succ d => cases v <;> simp only [{rel}] at hr <;> exact hr.2.1\n",
        kind_at = t.kind_at,
        kind_ty = t.kind_ty,
        tag_fn = t.tag_fn(),
    );
    let _ = write!(
        s,
        "\n/-- The node is owned in a memory that keeps every block of the one it was owned \
         in, and its\nelements and keys depend on no block made since. -/\n\
         theorem {own}.kept {{m m' : Mem}} {{Z Z' : Nat → Prop}} (hk : CStr.Kept m.blocks \
         m'.blocks)\n    \
         (hz : ∀ j, j < m.blocks.size → Z' j → Z j) {{p : Ptr}} {{v : {rust}}}\n    \
         (h : {own} m p v Z) : {own} m' p v Z' := by\n  \
         obtain ⟨⟨d, hr⟩, ho⟩ := h\n  \
         refine ⟨⟨d, {rel}.kept _ hk d p v hr⟩, ?_⟩\n  \
         cases v <;> first\n    \
         | exact ⟨fun h0 => ownArr_kept hk (ho.1 h0), fun hl => ownMap_kept hk hz (ho.2 hl)⟩\n    \
         | exact ho.imp (fun q hq => kept_fieldIs hk hq)\n"
    );
    s
}

/// The Lean definitions of the ownership of `t`, for the module of the
/// relations; nothing for a tree the library is not written for.
pub(crate) fn text(t: &Tree) -> Option<String> {
    let l = t.list.as_ref().filter(|_| fits(t))?;
    let (values, keys) = (&l.values.0, &l.keys.as_ref()?.0);
    let (rust, rel, own) = (&t.rust, t.rel(), own(t));
    let hold = holds(t);
    let lists: Vec<_> = t
        .variants
        .iter()
        .filter(|v| v.payload == Payload::List)
        .collect();
    let mut s = format!(
        "/-- `struct {tag}` against `{rust}`, with what a function that adds to a node's list \
         needs\nbesides the relation: a list with no keys owns its array of elements \
         (`Equiv.Tree.OwnArr`), a\nlist with as many keys as elements owns both arrays \
         (`Equiv.Tree.OwnMap`), and the union\nof a node with no list reads as a pointer. No \
         element or key of the second depends on a\nblock of `Z`. -/\n\
         def {own} (m : Mem) (p : Ptr) (v : {rust}) (Z : Nat → Prop := fun _ => False) :\n    \
         Prop :=\n  {hold} m p v ∧\n    \
         match v with\n",
        tag = t.tag
    );
    for v in &lists {
        let _ = writeln!(
            s,
            "    | .{} x => (x.{keys}.val = [] → {}) ∧\n        \
             (x.{keys}.val.length = x.{values}.val.length → {})",
            v.name,
            own_arr(t, v.tag, &format!("x.{values}.val")),
            own_map(
                t,
                v.tag,
                &format!("x.{values}.val"),
                &format!("x.{keys}.val")
            )
        );
    }
    let _ = write!(
        s,
        "    | _ => ∃ q, FieldIs m p 0 Ptr q\n\n\
         /-- The tag of a node and its union read as a pointer. -/\n\
         theorem {own}.fields {{m : Mem}} {{p : Ptr}} {{v : {rust}}} {{Z : Nat → Prop}}\n    (h : {own} m p v Z) :\n    \
         FieldIs m p 8 U32 (UInt.ofInt 32 ({tag_fn} v)) ∧ ∃ q, FieldIs m p 0 Ptr q := by\n  \
         obtain ⟨⟨d, hr⟩, ho⟩ := h\n  \
         cases d with\n  \
         | zero => exact hr.elim\n  \
         | succ d =>\n    \
         cases v <;> simp only [{rel}] at hr <;> first\n      \
         | exact ⟨hr.2.1, ho⟩\n      \
         | exact ⟨hr.2.1, hr.2.2.choose, hr.2.2.choose_spec.1⟩\n",
        tag_fn = t.tag_fn()
    );
    s.push_str(&moved(t));
    for v in &lists {
        let _ = write!(
            s,
            "\n/-- A `{name}` with no keys that owns its array is related. -/\n\
             theorem {lemma} {{m : Mem}} {{p : Ptr}} {{x : {list}}} (hk : x.{keys}.val = [])\n    \
             (h : {arr}) :\n    \
             {hold} m p (.{name} x) := by\n  \
             obtain ⟨d, l, q, h1, h2, h3, h4, h5, h6, h7⟩ :=\n    \
             OwnArr.parts (R := {rel} (fun _ => True)) (fun d d' m p v hd hv => {rel}.mono _ hd hv) h\n  \
             refine ⟨d + 1, ?_⟩\n  \
             simp only [{rel}, Rel_{ltag}, true_and]\n  \
             exact ⟨h1, l, h2, h3, h4, ⟨q, h5, h6⟩, ⟨.null, h7, .inl ⟨rfl, hk⟩⟩⟩\n\
             \n/-- A `{name}` that owns both its arrays is related. -/\n\
             theorem {map_lemma} {{m : Mem}} {{p : Ptr}} {{x : {list}}} {{Z : Nat → Prop}}\n    \
             (h : {map}) :\n    \
             {hold} m p (.{name} x) := by\n  \
             obtain ⟨d, l, q, k, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=\n    \
             OwnMap.parts (R := {rel} (fun _ => True)) (fun d d' m p v hd hv => {rel}.mono _ hd hv) h\n  \
             refine ⟨d + 1, ?_⟩\n  \
             simp only [{rel}, Rel_{ltag}, true_and]\n  \
             exact ⟨h1, l, h2, h3, h4, ⟨q, h5, h6⟩, ⟨k, h7, h8⟩⟩\n",
            name = v.name,
            lemma = of_own(t, &v.name),
            map_lemma = of_own_map(t, &v.name),
            list = l.rust,
            arr = own_arr(t, v.tag, &format!("x.{values}.val")),
            map = own_map(
                t,
                v.tag,
                &format!("x.{values}.val"),
                &format!("x.{keys}.val")
            ),
            ltag = l.tag,
        );
    }
    Some(s)
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::tree::{List, Variant};

    pub(crate) fn tree() -> Tree {
        let variant = |name: &str, tag: i128, payload: Payload| Variant {
            name: name.to_owned(),
            constant: format!("r.F_{}", name.to_uppercase()),
            tag,
            payload,
        };
        Tree {
            tag: "n".to_owned(),
            rust: "r.N".to_owned(),
            size: 16,
            align: 8,
            kind_at: 8,
            kind_ty: "U32".to_owned(),
            variants: vec![
                variant("None", 0, Payload::Unit),
                variant("Arr", 7, Payload::List),
                variant("Map", 8, Payload::List),
            ],
            list: Some(List {
                tag: "nl".to_owned(),
                rust: "r.NL".to_owned(),
                count_at: 0,
                values: ("values".to_owned(), 8),
                keys: Some(("keys".to_owned(), 16)),
            }),
            whole: None,
            consts: vec!["r.F_NONE".to_owned(), "r.F_ARR".to_owned()],
        }
    }

    #[test]
    fn a_list_with_no_keys_owns_its_array_and_another_node_reads_as_a_pointer() {
        let s = text(&tree()).expect("the library's layout");
        assert!(
            s.contains(
                "def Own_n (m : Mem) (p : Ptr) (v : r.N) (Z : Nat → Prop := fun _ => False) :\n    \
                 Prop :=\n"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "    | .Arr x => (x.keys.val = [] → OwnArr (Equiv.Tree.Holds (Rel_n (fun _ => \
                 True))) (UInt.ofInt 32 7) m p x.values.val) ∧\n"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "        (x.keys.val.length = x.values.val.length → OwnMap Z (Equiv.Tree.Holds \
                 (Rel_n (fun _ => True))) (fun m e (k : Aeneas.Std.alloc.vec.Vec \
                 Aeneas.Std.U8) => CStrField m e 0 k.val) (UInt.ofInt 32 8) m p x.values.val \
                 x.keys.val)\n"
            ),
            "{s}"
        );
        assert!(
            s.contains("    | .Map x => (x.keys.val = [] → OwnArr"),
            "{s}"
        );
        assert!(s.contains("theorem Rel_n.of_ownMap_Map "), "{s}");
        assert!(
            s.contains("theorem Own_n.kept {m m' : Mem} {Z Z' : Nat → Prop} (hk : CStr.Kept"),
            "{s}"
        );
        assert!(
            s.contains("OwnMap.parts (R := Rel_n (fun _ => True))"),
            "{s}"
        );
        assert!(s.contains("    | _ => ∃ q, FieldIs m p 0 Ptr q\n"), "{s}");
        assert!(s.contains("theorem Own_n.fields "), "{s}");
        assert!(
            s.contains("theorem Rel_n.of_own_Arr {m : Mem} {p : Ptr} {x : r.NL}"),
            "{s}"
        );
        assert!(s.contains("theorem Rel_n.of_own_Map "), "{s}");
        assert!(s.contains("simp only [Rel_n, Rel_nl, true_and]"), "{s}");
    }

    #[test]
    fn a_tree_of_another_layout_gets_no_ownership() {
        let mut t = tree();
        t.kind_at = 0;
        assert!(!fits(&t));
        assert!(text(&t).is_none());
        let mut t = tree();
        t.list.as_mut().expect("a list").keys = None;
        assert!(text(&t).is_none());
        let mut t = tree();
        t.list = None;
        assert!(text(&t).is_none());
        assert!(fits(&tree()));
    }
}
