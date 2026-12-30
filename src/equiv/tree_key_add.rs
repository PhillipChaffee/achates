//! The template for a function that adds an element to the map of a
//! tagged tree's node under a key it takes as a C string: the C side
//! asserts that the key is not NULL, has a callee make a `struct bstr` of
//! it and returns what the map's adder ([`tree_map_add`]) returns for
//! that key (mpv's `node_map_add`); the port does the same two calls.
//!
//! The theorem is the adder's with the key as a C string (`Equiv.IsCStr`)
//! that points into none of the map's blocks (`Equiv.Tree.MapOut`).
//!
//! The proof is the library's theorem of such a function
//! (`Equiv.Tree.equal_keyAdd`, `Equiv/TreeCall.lean`), whose C side is
//! the emitted function by unfolding: the theorem of the callee that
//! makes the `struct bstr`, which leaves the memory as it was, then the
//! adder's theorem in that memory, where the node is owned as before
//! (`Own_<tag>.kept`, [`tree_own`]). The adder's theorem says what it did
//! to the memory after the first call; for the map's constructor that is
//! what it did to the memory before (`Equiv.Tree.mapGrown_unchanged`),
//! and for every other the port fails (`Equiv.Tree.equal_fails`).

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::{Payload, Tree};
use super::{tree_map_add, tree_own};

/// The library module of the script's steps, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = tree_own::KEPT_MODULE;

/// The library module of what the port's view of a C string holds, and
/// its file.
pub(crate) const VIEW_MODULE: (&str, &str) = ("Equiv.CStrViews", "Equiv/CStrViews.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str = "tagged tree, C string key and tag arguments, the address of a \
     new element of the node's map as the result";

/// What the theorem of a function that makes a `struct bstr` of a C
/// string gives, with the block of the view (`blocks::with_block`).
pub(crate) const VIEW: &str = "Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y ∧ Equiv.PtrBlock [";

/// What the theorem of a map's adder gives ([`tree_map_add::statement`]).
pub(crate) const ADDED: &str = "Equiv.Tree.MapGrown m m' ";

/// What the names of one pair are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the generated relations: `Equiv.Gen`.
    pub(crate) ns: String,
    /// The C function and the port's, by full name.
    pub(crate) c_fn: String,
    pub(crate) r_fn: String,
    /// The C parameters: the node, the key and the tag of the new element.
    pub(crate) dst: String,
    pub(crate) key: String,
    pub(crate) format: String,
    /// The statics' `init`: `Misc.Statics.init`.
    pub(crate) statics: String,
    /// The constructor the adder adds to.
    pub(crate) ctor: String,
    /// The theorem of the callee that makes the `struct bstr`, as the
    /// script's `have` names it, and the port's function by full name.
    pub(crate) view: String,
    pub(crate) r_view: String,
    /// The adder's theorem, as the script's `have` names it, the port's
    /// adder by full name and the port's function that gives a node's
    /// tag, which the adder calls.
    pub(crate) add: String,
    pub(crate) r_add: String,
    pub(crate) r_format: String,
    /// The port's call of its maker of a node in the adder, on the node
    /// `v_<dst>` and the tag the theorem takes, with the names of the
    /// port's root open.
    pub(crate) rmade: String,
}

/// The C parameters of a map's adder that takes its key as a C string,
/// the node, the key and the tag; or why the template does not take
/// `c_def`.
pub(crate) fn params(c_def: &Def) -> Result<(String, String, String), String> {
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (key, "Ptr"), (format, "I32")] = params.as_slice() else {
        return Err(
            "an adder to a tagged tree's map whose C side does not take the node, a key and \
             an `int` tag"
                .to_owned(),
        );
    };
    if c_def.ret != "M Ptr" {
        return Err("an adder to a tagged tree's map whose C side returns no pointer".to_owned());
    }
    Ok(((*dst).to_owned(), (*key).to_owned(), (*format).to_owned()))
}

/// Whether `c_def` takes a pointer and returns a `struct bstr`: what a
/// function that makes a view of a C string does.
pub(crate) fn views(c_def: &Def) -> bool {
    let tys: Vec<&str> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(_, ty)| ty.as_str())
        .collect();
    tys == ["Ptr"] && c_def.ret == "M Agg"
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let (d, k) = (&n.dst, &n.key);
    vec![
        tree_own::APART_WORDS.to_owned(),
        format!(
            "`{d}` is a node related to depth some `d` that owns the arrays of its list \
             (`{}.{}`), as the theorem of the adder it calls takes it",
            n.ns,
            tree_own::own(tree)
        ),
        format!(
            "a `{}` has as many keys as elements (`h_{d}_keys`) and fewer than 2^21 - 1 \
             elements (`h_{d}_room`, `Equiv.Tree.addBound`), as the adder's theorem takes it",
            n.ctor
        ),
        format!(
            "`{k}` is a C string of live bytes (`Equiv.IsCStr`; it is not NULL, which the C \
             side asserts) shorter than 2^20 (`h_{k}_small`, `Equiv.allocBound`: the C model \
             refuses an allocation of 2^26 bytes)"
        ),
        format!(
            "`{k}` points into none of the three blocks of a `{}` (`h_{k}_out`, \
             `Equiv.Tree.MapOut`): the adder may move the two arrays before it copies the \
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
         ({k} : Achates.Ptr) (s_{k} : (Aeneas.Std.Slice Aeneas.Std.U8)) \
         (h_{k} : Equiv.IsCStr m {k} s_{k}) (h_{k}_small : s_{k}.length < Equiv.allocBound) \
         (h_{k}_out : ∀ x, v_{d} = .{ctor} x → Equiv.Tree.MapOut m {d} {k}) \
         ({f} : Achates.I32) :\n    \
         Equiv.Equal (fun r m' y => Equiv.Tree.MapGrown m m' {d} ∧ {ns}.{own} m' {d} y.2 Z ∧ \
         Equiv.Tree.ElemAt m' {d} r y.1.val ∧ {last})\n      \
         (fun fuel => {c} fuel {d} {k} {f}) m\n      \
         ({r} v_{d} s_{k} (Equiv.i32 {f})) := by\n  TACTIC\n",
        statics = n.statics,
        apart = tree_own::APART,
        c = n.c_fn,
        r = n.r_fn,
        last = tree_map_add::last(tree, ctor, d, &n.rmade)?,
    ))
}

/// The proof of the theorem, after the theorems of the view and of the
/// adder `haves` (`have h_<name> .. := by ..`): see the module's comment.
pub(crate) fn script(tree: &Tree, n: &Names, haves: &str) -> String {
    let (d, k, f, ns, ctor) = (&n.dst, &n.key, &n.format, &n.ns, &n.ctor);
    let own = tree_own::own(tree);
    let (r_fn, r_view, r_add, r_format) = (&n.r_fn, &n.r_view, &n.r_add, &n.r_format);
    let mut out = String::from(haves);
    let _ = write!(
        out,
        "refine Equiv.Tree.equal_keyAdd\n  \
         (V := fun a m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' a y ∧ \
         Equiv.PtrBlock [{k}] a)\n  \
         (rview := {r_view} s_{k}) (radd := fun y => {r_add} v_{d} y (Equiv.i32 {f}))\n  \
         (Equiv.Tree.isCStr_ne_null h_{k}) (by fuel_mono) (h_{view} m {k} s_{k} h_{k})\n  \
         (fun a m' y hy hv => ?_) (by simp only [{r_fn}]; rfl)\n\
         obtain ⟨hu, hb, hp⟩ := hv\n\
         have hk := Equiv.Tree.kept_of_unchanged hu\n\
         have h_add := h_{add} m' (Equiv.staticsReady_unchanged h_statics hu)\n  \
         Z (fun b hb => Nat.lt_of_lt_of_le (h_Z b hb) hu.1) {d} v_{d}\n  \
         ({ns}.{own}.kept hk (fun _ _ h => h) h_{d}) h_{d}_keys h_{d}_room a y hb\n  \
         (Equiv.Tree.cnt_small (Equiv.bstr0_cnt hy) h_{k}_small)\n  \
         (fun x hx => by\n    \
         subst hx\n    \
         exact Equiv.Tree.bstrOut_view (h_{d}.2.2 (h_{d}_keys x rfl)) hk (h_{k}_out x rfl) hp)\n  \
         {f}\n\
         cases v_{d} with\n\
         | {ctor} x =>\n  \
         exact Equiv.Tree.equal_imp (fun rp m2 z hz hq =>\n    \
         ⟨Equiv.Tree.mapGrown_unchanged (h_{d}.2.2 (h_{d}_keys x rfl)) hu hq.1, hq.2⟩) h_add\n",
        view = n.view,
        add = n.add,
    );
    let consts = tree.consts.join(", ");
    for v in tree.variants.iter().filter(|v| v.name != *ctor) {
        let arg = if v.payload == Payload::Unit { "" } else { " x" };
        let _ = write!(
            out,
            "| {name}{arg} =>\n  \
             exact Equiv.Tree.equal_fails (by add_rust [{r_add}, {r_format}, {consts}]) h_add\n",
            name = v.name,
        );
    }
    out
}

#[cfg(test)]
#[expect(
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
            c_fn: "M.add".to_owned(),
            r_fn: "r.add".to_owned(),
            dst: "dst".to_owned(),
            key: "key".to_owned(),
            format: "format".to_owned(),
            statics: "M.Statics.init".to_owned(),
            ctor: "Map".to_owned(),
            view: "view0".to_owned(),
            r_view: "r.view0".to_owned(),
            add: "badd".to_owned(),
            r_add: "r.badd".to_owned(),
            r_format: "r.format".to_owned(),
            rmade: "open r in init N.None (Equiv.i32 format) (some v_dst)".to_owned(),
        }
    }

    fn def(params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: "M.add".to_owned(),
            params: params
                .iter()
                .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: String::new(),
            axiom: false,
            text: String::new(),
        }
    }

    #[test]
    fn the_c_side_takes_the_node_a_pointer_key_and_a_tag() {
        let c = [
            ("fuel", "Nat"),
            ("dst", "Ptr"),
            ("key", "Ptr"),
            ("format", "I32"),
        ];
        assert_eq!(
            params(&def(&c, "M Ptr")),
            Ok(("dst".to_owned(), "key".to_owned(), "format".to_owned()))
        );
        // The adder itself takes the key as a `struct bstr`.
        let adder = [
            ("fuel", "Nat"),
            ("dst", "Ptr"),
            ("key", "Agg"),
            ("format", "I32"),
        ];
        assert!(params(&def(&adder, "M Ptr")).is_err());
        assert!(params(&def(&c, "M Unit")).is_err());
    }

    #[test]
    fn a_view_takes_one_pointer_and_returns_a_bstr() {
        assert!(views(&def(&[("fuel", "Nat"), ("s", "Ptr")], "M Agg")));
        assert!(!views(&def(&[("s", "Ptr"), ("n", "U64")], "M Agg")));
        assert!(!views(&def(&[("s", "Ptr")], "M Ptr")));
    }

    #[test]
    fn the_statement_takes_the_key_as_a_c_string_outside_the_map() {
        let s = statement("add", &tree(), &names()).expect("a statement");
        assert!(s.contains("(h_key : Equiv.IsCStr m key s_key)"), "{s}");
        assert!(
            s.contains("(h_key_out : ∀ x, v_dst = .Map x → Equiv.Tree.MapOut m dst key)"),
            "{s}"
        );
        assert!(
            s.contains(
                "Equiv.Tree.MapGrown m m' dst ∧ Equiv.Gen.Own_n m' dst y.2 Z ∧ \
                 Equiv.Tree.ElemAt m' dst r y.1.val ∧ ∃ x0 x e, v_dst = .Map x0 ∧ y.2 = .Map x ∧ \
                 x.keys.val.length = x.values.val.length ∧ x.values.val[y.1.val]? = some e ∧ \
                 (open r in init N.None (Equiv.i32 format) (some v_dst)) = .ok e)"
            ),
            "{s}"
        );
        assert!(s.contains("(r.add v_dst s_key (Equiv.i32 format))"), "{s}");
    }

    #[test]
    fn the_script_runs_the_adders_theorem_after_the_view() {
        let s = script(&tree(), &names(), "have h_view0 := x\n");
        assert!(
            s.starts_with("have h_view0 := x\nrefine Equiv.Tree.equal_keyAdd\n"),
            "{s}"
        );
        assert!(s.contains("(h_view0 m key s_key h_key)"), "{s}");
        assert!(s.contains("have h_add := h_badd m' "), "{s}");
        assert!(
            s.contains("(Equiv.Gen.Own_n.kept hk (fun _ _ h => h) h_dst)"),
            "{s}"
        );
        // The map's constructor carries what the adder did; the port
        // fails on every other.
        assert!(
            s.contains("| Map x =>\n  exact Equiv.Tree.equal_imp"),
            "{s}"
        );
        assert!(
            s.contains(
                "| None =>\n  exact Equiv.Tree.equal_fails (by add_rust [r.badd, r.format, \
                 r.F_NONE, r.F_MAP]) h_add\n"
            ),
            "{s}"
        );
        assert!(
            s.contains("| Arr x =>\n  exact Equiv.Tree.equal_fails"),
            "{s}"
        );
    }

    #[test]
    fn the_report_says_what_the_theorem_assumes() {
        let p = preconditions(&tree(), &names());
        assert_eq!(p.len(), 5);
        assert!(p[3].contains("`key` is a C string"), "{p:?}");
        assert!(p[4].contains("Equiv.Tree.MapOut"), "{p:?}");
    }
}
