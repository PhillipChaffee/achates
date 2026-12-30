//! The template for a function that adds an element to the list of a
//! tagged tree's node: the C side asserts the node's tag, grows the
//! list's array of elements where it is full, has the maker of a node
//! write the next element, counts it and returns its address (mpv's
//! `node_array_add`); the port pushes the node its maker returns and
//! returns its index and the tree.
//!
//! The theorem takes the node with its list owned (`Own_<tag>`,
//! [`tree_own`]). It gives the node owned again with the
//! longer list, the address the C side returned as the one of the element
//! at the port's index, and what the call did to the memory
//! (`Equiv.Tree.ListGrown`).
//!
//! The proof is the library's theorem of such a function
//! (`Equiv.Tree.equal_arrayAdd`, `Equiv/TreeGrow.lean`), whose C side is
//! the emitted function by unfolding, with the maker's theorem for the
//! call; every other constructor stops at the C side's assertion
//! (`Equiv.Tree.equal_addReject`), where the port fails. The port's
//! result is what its own evaluation gives (`add_rust`), so the script
//! does not write the list's constructor.

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::{Payload, Tree};
use super::tree_own;

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str =
    "tagged tree and tag arguments, the address of a new element of the node's list as the result";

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
    /// The C parameters: the node and the tag of the new element.
    pub(crate) dst: String,
    pub(crate) format: String,
    /// The statics' `init`: `Misc.Statics.init`.
    pub(crate) statics: String,
    /// The constructor the function adds to.
    pub(crate) ctor: String,
    /// The port's call of the maker, on the node `({rust}.{ctor} x)`,
    /// with the names of the port's root open.
    pub(crate) rnew: String,
    /// The maker's theorem, as the script's `have` names it.
    pub(crate) init: String,
}

/// The C parameters of an adder, the node and the tag; or why the
/// template does not take `c_def`.
pub(crate) fn params(c_def: &Def) -> Result<(String, String), String> {
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (format, "I32")] = params.as_slice() else {
        return Err(
            "an adder to a tagged tree's list whose C side does not take the node and an \
             `int` tag"
                .to_owned(),
        );
    };
    if c_def.ret != "M Ptr" {
        return Err("an adder to a tagged tree's list whose C side returns no pointer".to_owned());
    }
    Ok(((*dst).to_owned(), (*format).to_owned()))
}

/// The constructor the port adds to: the list constructor whose tag the
/// port's assertion names, in its body `body`.
pub(crate) fn ctor(tree: &Tree, body: &str) -> Result<String, String> {
    let asserted = body
        .lines()
        .find(|l| l.contains("massert "))
        .ok_or("the port asserts no tag of the node")?;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let words: Vec<&str> = asserted.split(|c| !word(c)).collect();
    let lists: Vec<&str> = tree
        .variants
        .iter()
        .filter(|v| v.payload == Payload::List && words.contains(&v.constant.as_str()))
        .map(|v| v.name.as_str())
        .collect();
    match lists.as_slice() {
        [one] => Ok((*one).to_owned()),
        [] => Err("the port's assertion names no tag of a list".to_owned()),
        _ => Err("the port's assertion names more than one tag of a list".to_owned()),
    }
}

/// The port's call of its maker `maker` (by its name under the root) in
/// the body `body`, with each of the port's parameters replaced by what
/// the theorem gives the port for it (`given`, by name).
pub(crate) fn maker_call(
    body: &str,
    maker: &str,
    given: &[(String, String)],
) -> Result<String, String> {
    let call = body
        .lines()
        .find_map(|l| {
            let (_, call) = l.split_once("← ")?;
            call.starts_with(&format!("{maker} "))
                .then_some(call.trim())
        })
        .ok_or_else(|| format!("the port calls no `{maker}`"))?;
    let word = |c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'';
    let mut out = String::new();
    let mut token = String::new();
    let flush = |token: &mut String, out: &mut String| {
        match given.iter().find(|(n, _)| n == token) {
            Some((_, v)) => out.push_str(v),
            None => out.push_str(token),
        }
        token.clear();
    };
    for c in call.chars() {
        if word(c) {
            token.push(c);
        } else {
            flush(&mut token, &mut out);
            out.push(c);
        }
    }
    flush(&mut token, &mut out);
    Ok(out)
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let d = &n.dst;
    vec![
        format!(
            "`{d}` is a node related to depth some `d` (`Equiv.Tree.Holds`); where it has a \
             list with no keys, it owns the list's array of elements: the list and the array \
             are talloc allocations that may be written, in blocks of their own, the list \
             holds no array of keys (NULL), and each element is related wherever its {} bytes \
             are while the blocks other than the list's and the array's are kept \
             (`Equiv.Tree.OwnArr`); the union of a node with no list reads as a pointer \
             (`{}.{}`)",
            tree.size,
            n.ns,
            tree_own::own(tree)
        ),
        format!(
            "a `{}` has no keys (`h_{d}_keys`): the C side adds an element and no key, and \
             the port keeps the keys it had",
            n.ctor
        ),
        format!(
            "it has fewer than 2^21 - 1 elements (`h_{d}_room`, `Equiv.Tree.addBound`): the C \
             side asks talloc for twice the count and two more elements of {} bytes when the \
             array is full, and the C model refuses an allocation of 2^26 bytes",
            tree.size
        ),
    ]
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names) -> Result<String, String> {
    let l = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &l.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &l.values.0;
    let (d, f, ns, ctor, rust) = (&n.dst, &n.format, &n.ns, &n.ctor, &tree.rust);
    let own = tree_own::own(tree);
    Ok(format!(
        "/-- `{c}` and `{r}`. Shape: {SHAPE}. -/\n\
         theorem {thm} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {statics} m) \
         ({d} : Achates.Ptr) (v_{d} : {rust}) (h_{d} : {ns}.{own} m {d} v_{d}) \
         (h_{d}_keys : ∀ x, v_{d} = .{ctor} x → x.{keys}.val = []) \
         (h_{d}_room : ∀ x, v_{d} = .{ctor} x → x.{values}.val.length < Equiv.Tree.addBound) \
         ({f} : Achates.I32) :\n    \
         Equiv.Equal (fun r m' y => Equiv.Tree.ListGrown m m' {d} ∧ {ns}.{own} m' {d} y.2 ∧ \
         Equiv.Tree.ElemAt m' {d} r y.1.val)\n      \
         (fun fuel => {c} fuel {d} {f}) m\n      \
         ({r} v_{d} (Equiv.i32 {f})) := by\n  TACTIC\n",
        statics = n.statics,
        c = n.c_fn,
        r = n.r_fn,
    ))
}

/// The proof of the theorem, after the maker's theorem `have_init`
/// (`have h_<init> .. := by ..`): see the module's comment.
pub(crate) fn script(tree: &Tree, n: &Names, have_init: &str) -> Result<String, String> {
    let l = tree.list.as_ref().ok_or("a tree with no list")?;
    let values = &l.values.0;
    let (d, ns, ctor) = (&n.dst, &n.ns, &n.ctor);
    let own = tree_own::own(tree);
    let of_own = tree_own::of_own(tree, ctor);
    let (r_fn, r_format) = (&n.r_fn, &n.r_format);
    let mut s = String::from(have_init);
    let _ = write!(
        s,
        "have h_keeps : Equiv.Keeps {statics} := by keeps_run\n\
         have h_fields := {ns}.{own}.fields h_{d}\n\
         cases v_{d} with\n\
         | {ctor} x =>\n  \
         have h_own := h_{d}.2.1 (h_{d}_keys x rfl)\n  \
         refine Equiv.Tree.equal_arrayAdd\n    \
         (rnew := {rnew})\n    \
         h_keeps h_statics (by decide) h_own (h_{d}_room x rfl)\n    \
         (fun m1 e hs1 hw1 ho1 => ?_) (fun rp m' y hy hs' hg ho he => ?_) (fun f hf => ?_)\n  \
         · exact Equiv.Tree.equal_imp (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)\n      \
         (h_{init} _ hs1 _ hw1 _ _ _ _ ({ns}.{of_own} (h_{d}_keys x rfl) ho1))\n  \
         · obtain ⟨v', i, h_push, h_val, h_idx, h_i⟩ :=\n      \
         Equiv.Tree.push_index x.{values} y (h_{d}_room x rfl)\n    \
         rw [← h_val] at ho\n    \
         rw [← h_i] at he\n    \
         refine ⟨_, by add_rust [{r_fn}, {r_format}, hy, h_push, h_idx], hg, ?_, ?_⟩\n    \
         · exact ⟨{ns}.{of_own} (h_{d}_keys x rfl) ho, fun _ => ho, fun h_len => by\n        \
         simp [h_{d}_keys x rfl, h_val] at h_len⟩\n    \
         · exact he\n  \
         · add_rust [{r_fn}, {r_format}, hf]\n",
        statics = n.statics,
        rnew = n.rnew,
        init = n.init,
    );
    let consts = tree.consts.join(", ");
    for v in tree.variants.iter().filter(|v| v.name != *ctor) {
        let arg = if v.payload == Payload::Unit { "" } else { " x" };
        let _ = write!(
            s,
            "| {name}{arg} =>\n  \
             obtain ⟨h_tag, l, h_l⟩ := h_fields\n  \
             exact Equiv.Tree.equal_addReject h_statics (by static_str) (by static_str) \
             (by static_str)\n    \
             rfl rfl rfl h_tag h_l (.inl (by simp only [{ns}.{tag_fn}]; decide))\n    \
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
            consts: vec!["r.F_NONE".to_owned(), "r.F_ARR".to_owned()],
        }
    }

    fn names() -> Names {
        Names {
            ns: "Equiv.Gen".to_owned(),
            c_fn: "M.add".to_owned(),
            r_fn: "r.add".to_owned(),
            r_format: "r.format".to_owned(),
            dst: "dst".to_owned(),
            format: "format".to_owned(),
            statics: "M.Statics.init".to_owned(),
            ctor: "Arr".to_owned(),
            rnew: "open r in init N.None (Equiv.i32 format) (some (r.N.Arr x))".to_owned(),
            init: "init".to_owned(),
        }
    }

    const BODY: &str = "  let i ← format dst\n  massert (i = F_ARR)\n  \
        let entry ← init N.None format (some dst)\n  match dst with\n";

    #[test]
    fn the_statement_takes_the_node_owned_and_gives_the_element_s_address() {
        let s = statement("add", &tree(), &names()).expect("a statement");
        assert!(s.starts_with("/-- `M.add` and `r.add`. Shape: "), "{s}");
        assert!(
            s.contains("(v_dst : r.N) (h_dst : Equiv.Gen.Own_n m dst v_dst)"),
            "{s}"
        );
        assert!(
            s.contains("(h_dst_keys : ∀ x, v_dst = .Arr x → x.keys.val = [])"),
            "{s}"
        );
        assert!(
            s.contains(
                "(h_dst_room : ∀ x, v_dst = .Arr x → x.values.val.length < \
                 Equiv.Tree.addBound)"
            ),
            "{s}"
        );
        assert!(
            s.contains(
                "Equiv.Tree.ListGrown m m' dst ∧ Equiv.Gen.Own_n m' dst y.2 ∧ \
                 Equiv.Tree.ElemAt m' dst r y.1.val"
            ),
            "{s}"
        );
        assert!(
            s.ends_with("(r.add v_dst (Equiv.i32 format)) := by\n  TACTIC\n"),
            "{s}"
        );
    }

    #[test]
    fn the_script_adds_to_one_constructor_and_refuses_the_others() {
        let have = "have h_init (m : Achates.Mem) : True := by\n  trivial\n";
        let s = script(&tree(), &names(), have).expect("a script");
        assert!(s.starts_with(have), "{s}");
        assert!(s.contains("cases v_dst with\n| Arr x =>\n"), "{s}");
        assert!(
            s.contains("(rnew := open r in init N.None (Equiv.i32 format) (some (r.N.Arr x)))"),
            "{s}"
        );
        assert!(
            s.contains(
                "(h_init _ hs1 _ hw1 _ _ _ _ (Equiv.Gen.Rel_n.of_own_Arr (h_dst_keys x rfl) \
                 ho1))"
            ),
            "{s}"
        );
        assert!(
            s.contains("refine ⟨_, by add_rust [r.add, r.format, hy, h_push, h_idx], hg, ?_, ?_⟩"),
            "{s}"
        );
        assert!(s.contains("| None =>\n"), "{s}");
        assert!(s.contains("| Map x =>\n"), "{s}");
        assert_eq!(s.matches("Equiv.Tree.equal_addReject").count(), 2);
        assert!(
            s.contains("(by add_rust [r.add, r.format, r.F_NONE, r.F_ARR])"),
            "{s}"
        );
    }

    #[test]
    fn the_constructor_is_the_list_the_port_s_assertion_names() {
        assert_eq!(ctor(&tree(), BODY).as_deref(), Ok("Arr"));
        let why = ctor(&tree(), "  let i ← format dst\n").unwrap_err();
        assert!(why.contains("asserts no tag"), "{why}");
        let why = ctor(&tree(), "  massert (i = F_NONE)\n").unwrap_err();
        assert!(why.contains("no tag of a list"), "{why}");
        let why = ctor(&tree(), "  massert ((i = F_ARR) || (i = r.F_MAP))\n").unwrap_err();
        assert!(why.contains("more than one tag"), "{why}");
        assert_eq!(
            ctor(&tree(), "  massert (i = r.F_MAP)\n").as_deref(),
            Ok("Map")
        );
    }

    #[test]
    fn the_maker_s_call_takes_what_the_theorem_gives_the_port() {
        let given = [
            ("dst".to_owned(), "(r.N.Arr x)".to_owned()),
            ("format".to_owned(), "(Equiv.i32 fmt)".to_owned()),
        ];
        assert_eq!(
            maker_call(BODY, "init", &given).as_deref(),
            Ok("init N.None (Equiv.i32 fmt) (some (r.N.Arr x))")
        );
        let why = maker_call(BODY, "make", &given).unwrap_err();
        assert!(why.contains("calls no `make`"), "{why}");
    }

    fn c_def(params: &[(&str, &str)], ret: &str) -> Def {
        Def {
            name: "M.add".to_owned(),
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
    fn an_adder_takes_the_node_and_the_tag_and_returns_a_pointer() {
        let all = [("fuel", "Nat"), ("dst", "Ptr"), ("format", "I32")];
        assert_eq!(
            params(&c_def(&all, "M Ptr")),
            Ok(("dst".to_owned(), "format".to_owned()))
        );
        let why = params(&c_def(&all[..2], "M Ptr")).unwrap_err();
        assert!(why.contains("does not take the node"), "{why}");
        let why = params(&c_def(&all, "M Unit")).unwrap_err();
        assert!(why.contains("returns no pointer"), "{why}");
    }

    #[test]
    fn the_preconditions_name_the_ownership_the_keys_and_the_bound() {
        let p = preconditions(&tree(), &names());
        assert!(p[0].contains("`Equiv.Gen.Own_n`"), "{p:?}");
        assert!(p[1].contains("a `Arr` has no keys"), "{p:?}");
        assert!(p[2].contains("fewer than 2^21 - 1 elements"), "{p:?}");
    }
}
