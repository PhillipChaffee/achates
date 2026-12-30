//! The template for a function that makes one node of a tagged tree: the
//! C side writes the node through a pointer, with the tag it is given, and
//! allocates what the node points to under the pointer a parent node
//! holds (mpv's `node_init`); the port returns the new node.
//!
//! The theorem takes room for a node at the pointer, and the parent as
//! NULL or a related tree. It gives the new node related at the pointer,
//! and related wherever its bytes are in a memory that keeps the blocks
//! the call made (`Equiv.Tree.MadeAt`: a caller that moves the node
//! needs it), and the memory grown by talloc allocations under the
//! parent's pointer, written only at the node (`Equiv.Tree.MadeUnder`).
//! For a tree whose nodes own their lists (`tree_own::fits`) it gives the
//! node made owned too, whatever blocks its elements must not depend on
//! (it has none): what a function that adds to the node asks for.
//!
//! The proof splits on the parent's constructor and on the tag the caller
//! passes, one case for each tag of the tree's enum and one for every
//! other value, and runs the struct tier on each case; the relation of
//! the node made is closed member by member (`tree_made_at`,
//! `Equiv/TreeApart.lean`).

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::{Payload, Tree};
use super::tree_own;

/// The library module of the template, and its file in the Lake directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeBuild", "Equiv/TreeBuild.lean");

/// The library module of what the theorem gives of the node made
/// (`MadeAt`, `tree_made_at`), and its file.
pub(crate) const APART: (&str, &str) = ("Equiv.TreeApart", "Equiv/TreeApart.lean");

/// The library module of the ownership of the node made
/// (`tree_made_own`), and its file.
pub(crate) const OWNED: (&str, &str) = ("Equiv.TreeMade", "Equiv/TreeMade.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str =
    "output node, tag and parent node arguments, a node of a tagged tree written";

/// What the names of one pair are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the generated relations: `Equiv.Gen`.
    pub(crate) ns: String,
    /// The C function and the port's, by full name.
    pub(crate) c_fn: String,
    pub(crate) r_fn: String,
    /// What the struct tier unfolds besides the two: their callees and
    /// the constants of the tag's enum.
    pub(crate) unfold: Vec<String>,
    /// The C parameters: the node written, the tag and the parent.
    pub(crate) dst: String,
    pub(crate) format: String,
    pub(crate) parent: String,
    /// The statics' `init`: `Misc.Statics.init`.
    pub(crate) statics: String,
}

/// The C parameters of a maker, the node written, the tag and the parent;
/// or why the template does not take `c_def`.
pub(crate) fn params(c_def: &Def) -> Result<(String, String, String), String> {
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (format, "I32"), (parent, "Ptr")] = params.as_slice() else {
        return Err(
            "a maker of a tagged tree's node whose C side does not take the node, an `int` \
             tag and the parent"
                .to_owned(),
        );
    };
    if c_def.ret != "M Unit" {
        return Err("a maker of a tagged tree's node whose C side returns a value".to_owned());
    }
    Ok((
        (*dst).to_owned(),
        (*format).to_owned(),
        (*parent).to_owned(),
    ))
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    vec![
        format!(
            "`{}` points to room for a node: {} bytes of a live object of the memory at the \
             call that may be written, aligned to {} (`Equiv.Host.Writable`)",
            n.dst, tree.size, tree.align
        ),
        format!(
            "`{}` is NULL where the port takes no parent, and else a tree related to depth \
             some `d` (`Equiv.Tree.Holds`)",
            n.parent
        ),
    ]
}

/// The relation of the tree with no property of its nodes.
pub(crate) fn holds(tree: &Tree, ns: &str) -> String {
    format!("Equiv.Tree.Holds ({ns}.{} (fun _ => True))", tree.rel())
}

/// What the theorem gives: the memory and the node made, at `m'` and `y`.
pub(crate) fn post(tree: &Tree, ns: &str, dst: &str, parent: &str) -> String {
    let (size, align) = (tree.size, tree.align);
    let owned = if tree_own::fits(tree) {
        format!(" ∧ ∀ Z, {ns}.{} m' {dst} y Z", tree_own::own(tree))
    } else {
        String::new()
    };
    format!(
        "Equiv.Tree.MadeUnder m m' {parent} [({dst}, {size})] ∧ \
         Equiv.Tree.MadeAt ({}) {size} {align} m m' {dst} y{owned}",
        holds(tree, ns)
    )
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names) -> String {
    let (d, f, p) = (&n.dst, &n.format, &n.parent);
    let (size, align, rust) = (tree.size, tree.align, &tree.rust);
    let before = format!("{} m", holds(tree, &n.ns));
    let after = post(tree, &n.ns, d, p);
    format!(
        "/-- `{c}` and `{r}`. Shape: {SHAPE}. -/\n\
         theorem {thm} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {statics} m) \
         ({d} : Achates.Ptr) (h_{d} : Equiv.Host.Writable m {d} {size} {align}) \
         (v_{d} : {rust}) ({f} : Achates.I32) ({p} : Achates.Ptr) (v_{p} : Option {rust}) \
         (h_{p} : Equiv.OrNull Equiv.IsNull ({before}) {p} v_{p}) :\n    \
         Equiv.Equal (fun (_ : Unit) m' y => {after})\n      \
         (fun fuel => {c} fuel {d} {f} {p}) m\n      \
         ({r} v_{d} (Equiv.i32 {f}) v_{p}) := by\n  TACTIC\n",
        statics = n.statics,
        c = n.c_fn,
        r = n.r_fn,
    )
}

/// The struct tier on one case, and the relation of the node made.
fn run(tree: &Tree, n: &Names, indent: &str) -> String {
    let ns = &n.ns;
    let mut unfold = vec![n.c_fn.clone(), n.r_fn.clone()];
    unfold.extend(n.unfold.iter().cloned());
    unfold.extend(["Achates.Mem.zero".to_owned(), "Achates.Mem.fill".to_owned()]);
    let mut rels = vec![format!("{ns}.{}", tree.rel())];
    if let Some(l) = &tree.list {
        rels.push(format!("{ns}.Rel_{}", l.tag));
    }
    rels.push(format!("{ns}.{}", tree.tag_fn()));
    let (rels, size, align) = (rels.join(", "), tree.size, tree.align);
    let made = format!("tree_made_at [{rels}] {size} {align}");
    let made = if tree_own::fits(tree) {
        format!("first\n{indent}  | {made}\n{indent}  | tree_made_own [{rels}] {size} {align}")
    } else {
        made
    };
    format!(
        "{indent}equiv_struct [{}]\n{indent}all_goals {made}\n",
        unfold.join(", ")
    )
}

/// The cases of the tag the caller passes: each tag of the tree's enum,
/// then every other value, with the struct tier on each.
fn tags(tree: &Tree, n: &Names, indent: &str) -> String {
    let f = &n.format;
    let mut s = String::new();
    for v in &tree.variants {
        let k = v.tag;
        let _ = writeln!(s, "{indent}by_cases h_tag_{k} : {f}.bv = {k}#32");
        let _ = writeln!(s, "{indent}· obtain rfl := Equiv.sint_eq_of_bv h_tag_{k}");
        s.push_str(&run(tree, n, &format!("{indent}  ")));
        let _ = writeln!(
            s,
            "{indent}have r_tag_{k} : ¬ Equiv.i32 {f} = {k}#i32 := \
             fun e => h_tag_{k} (congrArg (·.bv) e)"
        );
    }
    s.push_str(&run(tree, n, indent));
    s
}

/// The proof of the theorem: see the module's comment.
pub(crate) fn script(tree: &Tree, n: &Names) -> String {
    let (d, p) = (&n.dst, &n.parent);
    let ns = &n.ns;
    let unfold_rel = format!(
        "simp only [{ns}.{}, {ns}.{}, true_and, Achates.UInt.ofInt, BitVec.reduceOfInt] at h_rel",
        tree.rel(),
        tree.tag_fn()
    );
    let conj = "have h_and : (0 : Nat) = 0 ∧ (1 : Nat) = 1 := ⟨rfl, rfl⟩";
    let mut s = format!(
        "obtain ⟨b_{d}, o_{d}, rfl, h_{d}⟩ := h_{d}\n\
         have h_{d}_lt := Equiv.accessOk_lt h_{d}\n\
         rcases v_{p} with _ | v\n\
         · obtain rfl : {p} = .null := h_{p}\n  \
         have h_list : Equiv.Tree.ListOf m .null .null := .inl ⟨rfl, rfl⟩\n  \
         {conj}\n"
    );
    s.push_str(&tags(tree, n, "  "));
    let _ = write!(
        s,
        "· obtain ⟨d, h_rel⟩ := h_{p}\n  \
         cases d with\n  \
         | zero => exact h_rel.elim\n  \
         | succ d =>\n  \
         cases v with\n"
    );
    for v in tree.variants.iter().filter(|v| v.payload == Payload::List) {
        let _ = write!(
            s,
            "  | {} x =>\n    \
             {unfold_rel}\n    \
             obtain ⟨h_ptag, q, h_plist, -⟩ := h_rel\n    \
             have h_list := Equiv.Tree.listOf_of_field h_plist\n",
            v.name
        );
        s.push_str(&tags(tree, n, "    "));
    }
    let _ = write!(
        s,
        "  | _ =>\n    \
         {unfold_rel}\n    \
         have h_ptag := h_rel.1\n    \
         clear h_rel\n    \
         {conj}\n"
    );
    s.push_str(&run(tree, n, "    "));
    s
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::tree::{List, Variant};

    fn tree() -> Tree {
        let variant = |name: &str, tag: i128, payload: Payload| Variant {
            name: name.to_owned(),
            constant: format!("F_{}", name.to_uppercase()),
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
            ],
            list: Some(List {
                tag: "nl".to_owned(),
                rust: "r.NL".to_owned(),
                count_at: 0,
                values: ("values".to_owned(), 8),
                keys: None,
            }),
            whole: None,
            consts: Vec::new(),
        }
    }

    fn names() -> Names {
        Names {
            ns: "Equiv.Gen".to_owned(),
            c_fn: "M.init".to_owned(),
            r_fn: "r.init".to_owned(),
            unfold: vec!["r.zero".to_owned()],
            dst: "dst".to_owned(),
            format: "format".to_owned(),
            parent: "parent".to_owned(),
            statics: "M.Statics.init".to_owned(),
        }
    }

    #[test]
    fn the_statement_takes_room_for_the_node_and_gives_it_related() {
        let s = statement("init", &tree(), &names());
        assert!(s.starts_with("/-- `M.init` and `r.init`. Shape: "), "{s}");
        assert!(
            s.contains("(h_dst : Equiv.Host.Writable m dst 16 8)"),
            "{s}"
        );
        assert!(
            s.contains(
                "(h_parent : Equiv.OrNull Equiv.IsNull (Equiv.Tree.Holds (Equiv.Gen.Rel_n \
                 (fun _ => True)) m) parent v_parent)"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "Equiv.Tree.MadeUnder m m' parent [(dst, 16)] ∧ Equiv.Tree.MadeAt \
                 (Equiv.Tree.Holds (Equiv.Gen.Rel_n (fun _ => True))) 16 8 m m' dst y"
            ),
            "{s}"
        );
        assert!(
            s.ends_with("(r.init v_dst (Equiv.i32 format) v_parent) := by\n  TACTIC\n"),
            "{s}"
        );
    }

    #[test]
    fn the_script_has_a_case_for_each_tag_and_one_for_the_rest() {
        let s = script(&tree(), &names());
        // No parent, and the one list constructor: each has the two tags
        // and the rest; every other constructor fails in one run.
        assert_eq!(s.matches("by_cases h_tag_0 : format.bv = 0#32").count(), 2);
        assert_eq!(s.matches("by_cases h_tag_7 : format.bv = 7#32").count(), 2);
        assert_eq!(
            s.matches("equiv_struct [M.init, r.init, r.zero,").count(),
            7
        );
        assert!(s.contains("  | Arr x =>\n"), "{s}");
        assert!(!s.contains("| None x"), "{s}");
        assert!(
            s.contains(
                "all_goals tree_made_at [Equiv.Gen.Rel_n, Equiv.Gen.Rel_nl, Equiv.Gen.Tag_n] 16 8"
            ),
            "{s}"
        );
    }

    #[test]
    fn a_node_that_owns_its_list_is_given_owned_for_any_set_of_blocks() {
        let mut t = tree();
        assert!(!statement("init", &t, &names()).contains("Own_n"));
        if let Some(l) = &mut t.list {
            l.keys = Some(("keys".to_owned(), 16));
        }
        let s = statement("init", &t, &names());
        assert!(
            s.contains("dst y ∧ ∀ Z, Equiv.Gen.Own_n m' dst y Z)"),
            "{s}"
        );
        let s = script(&t, &names());
        assert!(
            s.contains("| tree_made_own [Equiv.Gen.Rel_n, Equiv.Gen.Rel_nl, Equiv.Gen.Tag_n] 16 8"),
            "{s}"
        );
    }

    fn c_def(params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: "M.init".to_owned(),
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
    fn a_maker_takes_the_node_the_tag_and_the_parent_and_returns_nothing() {
        let all = [
            ("fuel", "Nat"),
            ("dst", "Ptr"),
            ("format", "I32"),
            ("parent", "Ptr"),
        ];
        let named = params(&c_def(&all, "M Unit")).unwrap();
        assert_eq!(named.0, "dst");
        assert_eq!(named.1, "format");
        assert_eq!(named.2, "parent");
        let why = params(&c_def(&all[..3], "M Unit")).unwrap_err();
        assert!(why.contains("does not take the node"), "{why}");
        let why = params(&c_def(&all, "M Ptr")).unwrap_err();
        assert!(why.contains("returns a value"), "{why}");
    }

    #[test]
    fn the_preconditions_name_the_room_and_the_parent() {
        let p = preconditions(&tree(), &names());
        assert!(p[0].contains("16 bytes"), "{p:?}");
        assert!(p[1].contains("`parent` is NULL"), "{p:?}");
    }
}
