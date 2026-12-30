//! The template for a function that adds a key and an element to the map
//! of a tagged tree's node: the C side keeps the key, a `struct bstr`, in
//! a local, asserts that it has bytes and that the node has the map's
//! tag, grows the list's array of elements and its array of keys where
//! they are full, stores a copy of the key after the last key, has the
//! maker of a node write the next element, counts it and returns its
//! address (mpv's `node_map_badd`); the port pushes the copy and the node
//! its maker returns, and returns the index and the tree.
//!
//! The theorem takes the node with its list owned (`Own_<tag>`,
//! [`tree_own`]), as many keys as elements, and a key whose bytes lie in
//! none of the list's blocks. It gives the node owned again with the
//! longer lists, the address the C side returned as the one of the
//! element at the port's index, and what the call did to the memory
//! (`Equiv.Tree.MapGrown`).
//!
//! The proof is the library's theorem of such a function
//! (`Equiv.Tree.equal_mapAdd`, `Equiv/TreeMap.lean`), whose C side is the
//! emitted function by unfolding, with the maker's theorem and the
//! theorem of the function that copies the key, stated again with the
//! block of the copy ([`with_new_block`]); every other constructor stops
//! at the C side's assertion (`Equiv.Tree.equal_mapAddReject`), where the
//! port fails.

use std::fmt::Write as _;

use super::calls::Summary;
use super::lean::Def;
use super::tree::{Payload, Tree};
use super::tree_own;

/// The library module of the script's steps, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeKey", "Equiv/TreeKey.lean");

/// The library module of the growth of one array, which the theorem's
/// module imports, and its file.
pub(crate) const GROW_MODULE: (&str, &str) = ("Equiv.TreeGrowAt", "Equiv/TreeGrowAt.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str = "tagged tree, bstr key and tag arguments, the address of a new \
     element of the node's map as the result";

/// What the theorem of a function that copies a `bstr` to a C string
/// gives, as the allocation tier states it.
const COPY: &str = "Equiv.IsCStr m' r y.slice)";

/// The tactic of the allocation tier, and the one that also proves the
/// block of the result (`Equiv/TreeKey.lean`).
const ALLOC: (&str, &str) = ("equiv_alloc [", "equiv_alloc_new [");

/// What the names of one pair are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the generated relations: `Equiv.Gen`.
    pub(crate) ns: String,
    /// The C function and the port's, by full name.
    pub(crate) c_fn: String,
    pub(crate) r_fn: String,
    /// The port's function that gives a node's tag.
    pub(crate) r_format: String,
    /// The C parameters: the node, the key and the tag of the new element.
    pub(crate) dst: String,
    pub(crate) key: String,
    pub(crate) format: String,
    /// The statics' `init`: `Misc.Statics.init`.
    pub(crate) statics: String,
    /// The constructor the function adds to.
    pub(crate) ctor: String,
    /// The port's call of the maker, on the node `({rust}.{ctor} x)`,
    /// with the names of the port's root open.
    pub(crate) rnew: String,
    /// The same call on the node `v_<dst>` the theorem takes.
    pub(crate) rmade: String,
    /// The maker's theorem, as the script's `have` names it.
    pub(crate) init: String,
    /// The port's copy of the key `s_<key>`, with the names of the
    /// port's root open, and the port's function by full name.
    pub(crate) rdup: String,
    pub(crate) r_dup: String,
    /// The theorem of the C function that copies the key, as the
    /// script's `have` names it.
    pub(crate) dup: String,
}

/// The C parameters of a map's adder, the node, the key and the tag; or
/// why the template does not take `c_def`.
pub(crate) fn params(c_def: &Def) -> Result<(String, String, String), String> {
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (key, "Agg"), (format, "I32")] = params.as_slice() else {
        return Err(
            "an adder to a tagged tree's map whose C side does not take the node, a \
             `struct bstr` key and an `int` tag"
                .to_owned(),
        );
    };
    if c_def.ret != "M Ptr" {
        return Err("an adder to a tagged tree's map whose C side returns no pointer".to_owned());
    }
    Ok(((*dst).to_owned(), (*key).to_owned(), (*format).to_owned()))
}

/// Whether `c_def` takes what a function that copies a `bstr` under a
/// talloc parent takes, and returns a pointer.
pub(crate) fn copies(c_def: &Def) -> bool {
    let tys: Vec<&str> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(_, ty)| ty.as_str())
        .collect();
    tys == ["Ptr", "Agg"] && c_def.ret == "M Ptr"
}

/// The theorem `h` of a function that copies a `bstr` to a C string
/// under a talloc parent, stated again with the block of the copy: one
/// the call made (`Equiv.Tree.NewBlk`), which the allocation tier's leaf
/// proves with the rest (`equiv_alloc_new`). None for a theorem of
/// another shape or another tier.
pub(crate) fn with_new_block(h: &Summary) -> Option<Summary> {
    let kinds = [
        " : Achates.Mem)",
        " : Achates.Ptr)",
        " : Equiv.TallocParent m ",
        " : Achates.Agg)",
        " : (Aeneas.Std.Slice Aeneas.Std.U8))",
        " : Equiv.IsBstr m ",
        ".length < Equiv.allocBound)",
    ];
    let binders: Vec<&str> = h.binders.split(") (").collect();
    // The theorem may also take the static objects ready.
    let own: Vec<&str> = binders
        .iter()
        .copied()
        .filter(|b| !b.contains(" : Equiv.StaticsReady "))
        .collect();
    let shaped = own.len() == kinds.len()
        && own
            .iter()
            .zip(kinds)
            .all(|(b, k)| format!("{b})").contains(k));
    if !shaped || !h.statement.contains(COPY) || !h.tactic.starts_with(ALLOC.0) {
        return None;
    }
    let mut out = h.clone();
    let block = format!("{} ∧ Equiv.Tree.NewBlk m r)", COPY.trim_end_matches(')'));
    out.statement = h.statement.replacen(COPY, &block, 1);
    out.tactic = h.tactic.replacen(ALLOC.0, ALLOC.1, 1);
    out.restated = None;
    Some(out)
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let (d, k) = (&n.dst, &n.key);
    vec![
        tree_own::APART_WORDS.to_owned(),
        format!(
            "`{d}` is a node related to depth some `d` (`Equiv.Tree.Holds`); where it has a \
             list with as many keys as elements, it owns the list's two arrays: the list, the \
             array of elements and the array of keys are talloc allocations that may be \
             written, in blocks of their own, and each element and each key is related \
             wherever its bytes are while the blocks other than those three are kept \
             (`Equiv.Tree.OwnMap`); the union of a node with no list reads as a pointer \
             (`{}.{}`)",
            n.ns,
            tree_own::own(tree)
        ),
        format!(
            "a `{}` has as many keys as elements (`h_{d}_keys`): the C side keeps one count \
             for both arrays",
            n.ctor
        ),
        format!(
            "it has fewer than 2^21 - 1 elements (`h_{d}_room`, `Equiv.Tree.addBound`): the C \
             side asks talloc for twice the count and two more elements of {} bytes when the \
             array is full, and the C model refuses an allocation of 2^26 bytes",
            tree.size
        ),
        format!(
            "`{k}` is a `struct bstr` of live bytes (`Equiv.IsBstr`; its start is not NULL, \
             which the C side asserts) shorter than 2^20 (`h_{k}_small`, `Equiv.allocBound`: \
             the C model refuses an allocation of 2^26 bytes)"
        ),
        format!(
            "the bytes of `{k}` lie in none of the three blocks of a `{}` (`h_{k}_out`, \
             `Equiv.Tree.BstrOut`): the C side may move the two arrays before it copies the \
             key, and the port's key is borrowed apart from the node it changes",
            n.ctor
        ),
    ]
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, f, ns, ctor, rust) = (&n.dst, &n.key, &n.format, &n.ns, &n.ctor, &tree.rust);
    let own = tree_own::own(tree);
    Ok(format!(
        "/-- `{c}` and `{r}`. Shape: {SHAPE}. -/\n\
         theorem {thm} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {statics} m) \
         {apart} \
         ({d} : Achates.Ptr) (v_{d} : {rust}) (h_{d} : {ns}.{own} m {d} v_{d} Z) \
         (h_{d}_keys : ∀ x, v_{d} = .{ctor} x → x.{keys}.val.length = x.{values}.val.length) \
         (h_{d}_room : ∀ x, v_{d} = .{ctor} x → x.{values}.val.length < Equiv.Tree.addBound) \
         ({k} : Achates.Agg) (s_{k} : (Aeneas.Std.Slice Aeneas.Std.U8)) \
         (h_{k} : Equiv.IsBstr m {k} s_{k}) (h_{k}_small : s_{k}.length < Equiv.allocBound) \
         (h_{k}_out : ∀ x, v_{d} = .{ctor} x → Equiv.Tree.BstrOut m {d} {k}) \
         ({f} : Achates.I32) :\n    \
         Equiv.Equal (fun r m' y => Equiv.Tree.MapGrown m m' {d} ∧ {ns}.{own} m' {d} y.2 Z ∧ \
         Equiv.Tree.ElemAt m' {d} r y.1.val ∧ {last})\n      \
         (fun fuel => {c} fuel {d} {k} {f}) m\n      \
         ({r} v_{d} s_{k} (Equiv.i32 {f})) := by\n  TACTIC\n",
        statics = n.statics,
        apart = tree_own::APART,
        c = n.c_fn,
        r = n.r_fn,
        last = last(tree, ctor, d, &n.rmade)?,
    ))
}

/// What the theorem says of the tree the port returns, at `y`: the node
/// `v_<dst>` it took was a `ctor`, and it returns a `ctor` with as many
/// keys as elements, whose element at the index the port returns is what
/// the port's maker `rmade` made.
pub(crate) fn last(tree: &Tree, ctor: &str, dst: &str, rmade: &str) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    Ok(format!(
        "∃ x0 x e, v_{dst} = .{ctor} x0 ∧ y.2 = .{ctor} x ∧ \
         x.{keys}.val.length = x.{values}.val.length ∧ \
         x.{values}.val[y.1.val]? = some e ∧ ({rmade}) = .ok e"
    ))
}

/// The proof of the theorem, after the theorems of the maker and of the
/// copy of the key `haves` (`have h_<name> .. := by ..`): see the
/// module's comment.
pub(crate) fn script(tree: &Tree, n: &Names, haves: &str) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, ns, ctor) = (&n.dst, &n.key, &n.ns, &n.ctor);
    let own = tree_own::own(tree);
    let of_own = tree_own::of_own_map(tree, ctor);
    let (r_fn, r_format, r_dup) = (&n.r_fn, &n.r_format, &n.r_dup);
    let mut s = String::from(haves);
    let _ = write!(
        s,
        "have h_keeps : Equiv.Keeps {statics} := by keeps_run\n\
         have h_fields := {ns}.{own}.fields h_{d}\n\
         cases v_{d} with\n\
         | {ctor} x =>\n  \
         have h_len := h_{d}_keys x rfl\n  \
         have h_own := h_{d}.2.2 h_len\n  \
         refine Equiv.Tree.equal_mapAdd\n    \
         (Kd := fun m' r y => Equiv.IsCStr m' r y.slice)\n    \
         (rnew := {rnew})\n    \
         (rdup := {rdup})\n    \
         h_keeps h_statics (by decide) h_Z h_own (h_{d}_room x rfl) h_{k} (h_{k}_out x rfl)\n    \
         (fun l => by fuel_mono)\n    \
         (fun m1 l hs1 hl1 hk1 => h_{dup} m1 l hl1 {k} s_{k} hk1 h_{k}_small)\n    \
         (by add_rust [{r_dup}, Equiv.strndup_ok, Equiv.strndup_body_ok, Equiv.miscCopy])\n    \
         (fun M r y c h hc M' e hk hf => Equiv.Tree.cstr_key h hc hk hf)\n    \
         (fun m1 e hs1 hw1 ho1 => ?_) (fun rp m' y v hy hv hs' hg ho he => ?_) \
         (fun f hf => ?_)\n  \
         · exact Equiv.Tree.equal_imp (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)\n      \
         (h_{init} _ hs1 _ hw1 _ _ _ _ ({ns}.{of_own} ho1))\n  \
         · obtain ⟨v1, h_kpush, h_kval⟩ :=\n      \
         Equiv.Tree.push_more x.{keys} v (by rw [h_len]; exact h_{d}_room x rfl)\n    \
         obtain ⟨v2, i, h_push, h_val, h_idx, h_i⟩ :=\n      \
         Equiv.Tree.push_index x.{values} y (h_{d}_room x rfl)\n    \
         rw [← h_val, ← h_kval] at ho\n    \
         rw [← h_i] at he\n    \
         refine ⟨_, by add_rust [{r_fn}, {r_format}, hy, hv, h_kpush, h_push, h_idx], hg, \
         ?_, ?_, ?_⟩\n    \
         · exact ⟨{ns}.{of_own} ho, fun h_none => by simp [h_kval] at h_none, fun _ => ho⟩\n    \
         · exact he\n    \
         · exact ⟨_, _, y, rfl, rfl, by simp [h_kval, h_val, h_len], by simp [h_val, h_i], hy⟩\n  \
         · add_rust [{r_fn}, {r_format}, hf]\n",
        statics = n.statics,
        rnew = n.rnew,
        rdup = n.rdup,
        init = n.init,
        dup = n.dup,
    );
    let consts = tree.consts.join(", ");
    for v in tree.variants.iter().filter(|v| v.name != *ctor) {
        let arg = if v.payload == Payload::Unit { "" } else { " x" };
        let _ = write!(
            s,
            "| {name}{arg} =>\n  \
             obtain ⟨h_tag, l, h_l⟩ := h_fields\n  \
             exact Equiv.Tree.equal_mapAddReject h_statics (by static_str) (by static_str) \
             (by static_str)\n    \
             rfl rfl rfl h_tag h_l h_{k} (.inl (by simp only [{ns}.{tag_fn}]; decide))\n    \
             (by add_rust [{r_fn}, {r_format}, {consts}])\n",
            name = v.name,
            tag_fn = tree.tag_fn(),
        );
    }
    Ok(s)
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::expect_used,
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
            consts: vec!["r.F_NONE".to_owned(), "r.F_MAP".to_owned()],
        }
    }

    fn names() -> Names {
        Names {
            ns: "Equiv.Gen".to_owned(),
            c_fn: "M.badd".to_owned(),
            r_fn: "r.badd".to_owned(),
            r_format: "r.format".to_owned(),
            dst: "dst".to_owned(),
            key: "key".to_owned(),
            format: "format".to_owned(),
            statics: "M.Statics.init".to_owned(),
            ctor: "Map".to_owned(),
            rnew: "open r in init N.None (Equiv.i32 format) (some (r.N.Map x))".to_owned(),
            rmade: "open r in init N.None (Equiv.i32 format) (some v_dst)".to_owned(),
            init: "init".to_owned(),
            rdup: "open r in dup s_key".to_owned(),
            r_dup: "r.dup".to_owned(),
            dup: "dup".to_owned(),
        }
    }

    fn c_def(params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: "M.badd".to_owned(),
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

    fn copy() -> Summary {
        let text = "theorem dup (m : Achates.Mem) (ctx : Achates.Ptr) \
            (h_ctx : Equiv.TallocParent m ctx) (str : Achates.Agg) \
            (s_str : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_str : Equiv.IsBstr m str s_str) \
            (h_str_small : s_str.length < Equiv.allocBound) :\n    \
            Equiv.Equal (fun r m' y => Equiv.Grown m m' ctx ∧ Equiv.IsCStr m' r y.slice)\n      \
            (fun fuel => M.dup fuel ctx str) m\n      (r.dup s_str) := by\n  TACTIC\n";
        Summary::of(
            "dup",
            text,
            "equiv_alloc [M.dup, r.dup]".to_owned(),
            Vec::new(),
            "r.dup",
        )
        .expect("a theorem")
    }

    #[test]
    fn the_statement_takes_the_node_owned_and_a_key_outside_its_blocks() {
        let s = statement("badd", &tree(), &names()).expect("a statement");
        assert!(s.starts_with("/-- `M.badd` and `r.badd`. Shape: "), "{s}");
        assert!(
            s.contains("(v_dst : r.N) (h_dst : Equiv.Gen.Own_n m dst v_dst Z)"),
            "{s}"
        );
        assert!(
            s.contains(
                "(h_dst_keys : ∀ x, v_dst = .Map x → x.keys.val.length = x.values.val.length)"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "(key : Achates.Agg) (s_key : (Aeneas.Std.Slice Aeneas.Std.U8)) (h_key : \
                 Equiv.IsBstr m key s_key) (h_key_small : s_key.length < Equiv.allocBound)"
            ),
            "{s}"
        );
        assert!(
            s.contains("(h_key_out : ∀ x, v_dst = .Map x → Equiv.Tree.BstrOut m dst key)"),
            "{s}"
        );
        assert!(
            s.contains(
                "Equiv.Tree.MapGrown m m' dst ∧ Equiv.Gen.Own_n m' dst y.2 Z ∧ \
                 Equiv.Tree.ElemAt m' dst r y.1.val"
            ),
            "{s}"
        );
        assert!(
            s.ends_with("(r.badd v_dst s_key (Equiv.i32 format)) := by\n  TACTIC\n"),
            "{s}"
        );
    }

    #[test]
    fn the_script_adds_to_one_constructor_and_refuses_the_others() {
        let haves = "have h_init (m : Achates.Mem) : True := by\n  trivial\n";
        let s = script(&tree(), &names(), haves).expect("a script");
        assert!(s.starts_with(haves), "{s}");
        assert!(s.contains("cases v_dst with\n| Map x =>\n"), "{s}");
        assert!(s.contains("have h_own := h_dst.2.2 h_len\n"), "{s}");
        assert!(s.contains("(rdup := open r in dup s_key)"), "{s}");
        assert!(
            s.contains("(fun m1 l hs1 hl1 hk1 => h_dup m1 l hl1 key s_key hk1 h_key_small)"),
            "{s}"
        );
        assert!(
            s.contains("(h_init _ hs1 _ hw1 _ _ _ _ (Equiv.Gen.Rel_n.of_ownMap_Map ho1))"),
            "{s}"
        );
        assert!(
            s.contains("by add_rust [r.badd, r.format, hy, hv, h_kpush, h_push, h_idx]"),
            "{s}"
        );
        assert!(s.contains("| None =>\n"), "{s}");
        assert!(s.contains("| Arr x =>\n"), "{s}");
        assert_eq!(s.matches("Equiv.Tree.equal_mapAddReject").count(), 2);
        assert!(
            s.contains(
                "rfl rfl rfl h_tag h_l h_key (.inl (by simp only [Equiv.Gen.Tag_n]; decide))"
            ),
            "{s}"
        );
    }

    #[test]
    fn a_map_s_adder_takes_the_node_a_bstr_and_the_tag_and_returns_a_pointer() {
        let all = [
            ("fuel", "Nat"),
            ("dst", "Ptr"),
            ("key", "Agg"),
            ("format", "I32"),
        ];
        assert_eq!(
            params(&c_def(&all, "M Ptr")),
            Ok(("dst".to_owned(), "key".to_owned(), "format".to_owned()))
        );
        let ptr_key = [("dst", "Ptr"), ("key", "Ptr"), ("format", "I32")];
        let why = params(&c_def(&ptr_key, "M Ptr")).unwrap_err();
        assert!(why.contains("does not take the node"), "{why}");
        let why = params(&c_def(&all, "M Unit")).unwrap_err();
        assert!(why.contains("returns no pointer"), "{why}");
        assert!(copies(&c_def(
            &[("f", "Nat"), ("c", "Ptr"), ("s", "Agg")],
            "M Ptr"
        )));
        assert!(!copies(&c_def(&all, "M Ptr")));
    }

    #[test]
    fn the_copy_s_theorem_is_stated_again_with_the_block_of_the_copy() {
        let h = with_new_block(&copy()).expect("the allocation tier's theorem");
        assert!(
            h.statement.contains(
                "Equiv.Grown m m' ctx ∧ Equiv.IsCStr m' r y.slice ∧ Equiv.Tree.NewBlk m r) \
                 (fun fuel => M.dup fuel ctx str)"
            ),
            "{}",
            h.statement
        );
        assert_eq!(h.tactic, "equiv_alloc_new [M.dup, r.dup]");
        // A theorem that takes the static objects ready too.
        let mut ready = copy();
        ready.binders = ready.binders.replacen(
            ") (",
            ") (h_statics : Equiv.StaticsReady M.Statics.init m) (",
            1,
        );
        assert!(with_new_block(&ready).is_some());
        let mut other = copy();
        other.tactic = "equiv_tier2 [M.dup]".to_owned();
        assert!(with_new_block(&other).is_none());
        let mut other = copy();
        other.binders = other
            .binders
            .replace(" (h_ctx : Equiv.TallocParent m ctx)", "");
        assert!(with_new_block(&other).is_none());
    }

    #[test]
    fn the_preconditions_name_the_ownership_the_counts_and_the_key() {
        let p = preconditions(&tree(), &names());
        assert!(p[0].contains("`Z` is any set of blocks"), "{p:?}");
        assert!(p[1].contains("`Equiv.Gen.Own_n`"), "{p:?}");
        assert!(
            p[2].contains("a `Map` has as many keys as elements"),
            "{p:?}"
        );
        assert!(p[3].contains("fewer than 2^21 - 1 elements"), "{p:?}");
        assert!(
            p[4].contains("`key` is a `struct bstr` of live bytes"),
            "{p:?}"
        );
        assert!(p[5].contains("none of the three blocks"), "{p:?}");
    }
}
