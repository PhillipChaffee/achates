//! The template for a function that adds an element to the map of a
//! tagged tree's node and makes it a copy of a `struct bstr` it takes by
//! value: the C side keeps the `bstr` in a local until it returns,
//! asserts that its start is not NULL, has the map's adder
//! ([`super::tree_key_add`]) add an element, stores the string's tag in
//! it, has a function it calls copy the `bstr` under the node's list and
//! stores the copy's address in the element (mpv's `node_map_add_bstr`,
//! whose copier is `bstrto0`); the port has its adder return the index
//! and the tree and sets the element at that index to its copy.
//!
//! The theorem takes and gives what the one of a setter to a C string
//! does ([`super::tree_set_str`]), with the value as a `struct bstr` of
//! live bytes.
//!
//! The adder runs while the local is live, so its theorem is taken with
//! the local's block among the blocks no element or key of the map
//! depends on ([`tree_own::APART`]): the node it gives owned is owned
//! when the local ends. The proof is the library's theorem of such a
//! function (`Equiv.Tree.equal_setBstr`, `Equiv/TreeSetBstr.lean`), with
//! the adder's theorem and the copier's.

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::Tree;
use super::tree_own;
use super::tree_set::{Ends, ends, lines, replaced};
use super::tree_set_str::{CSide, Names, RSide};

/// The library module of the script's steps, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeSetBstr", "Equiv/TreeSetBstr.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str = "tagged tree, C string key and bstr value arguments, a new \
     element of the node's map that is a copy of the value";

/// The function that copies the `bstr`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Copier {
    /// The C function by full name, and its theorem as the script's
    /// `have` names it.
    pub(crate) c_fn: String,
    pub(crate) thm: String,
    /// Whether the theorem takes the static objects ready.
    pub(crate) statics: bool,
}

/// The C side of a setter to a copy of a `struct bstr`, with the function
/// that copies it, or why the template does not take `c_def`.
pub(crate) fn c_side(c_def: &Def) -> Result<(CSide, String), String> {
    let no = |why: &str| {
        Err(format!(
            "a setter of a map's new element to a copy of a `struct bstr` whose C side {why}"
        ))
    };
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (key, "Ptr"), (val, "Agg")] = params.as_slice() else {
        return no("does not take the node, a key and a `struct bstr`");
    };
    if c_def.ret != "M Unit" {
        return no("returns a value");
    }
    let body = lines(&c_def.body);
    let args = format!(" fuel {dst}_v {key}_v (");
    let Some(tag) = body.iter().find_map(|l| {
        let (_, called) = l.strip_prefix("let ")?.split_once(" : Ptr ← ")?;
        called.split_once(&args)?.1.strip_suffix(" : I32)")
    }) else {
        return no("does not pass an adder its node, its key and a tag it names");
    };
    let read = format!(" : Agg ← Mem.loadAgg {val}_p 16 8");
    let Some(copy) = body.iter().find_map(|l| {
        let given = format!(" {}", l.strip_prefix("let ")?.strip_suffix(&read)?);
        body.iter().find_map(|l| {
            let (_, call) = l.strip_prefix("let ")?.split_once(" : Ptr ← ")?;
            let (copier, _) = call.strip_suffix(&given)?.split_once(" fuel ")?;
            Some(copier)
        })
    }) else {
        return no("does not have a function copy the `struct bstr` it keeps");
    };
    Ok((
        CSide {
            dst: (*dst).to_owned(),
            key: (*key).to_owned(),
            val: (*val).to_owned(),
            tag: tag.to_owned(),
        },
        copy.to_owned(),
    ))
}

/// The port's side of a setter to a copy of the bytes it took, or why the
/// template does not take `r_def`.
pub(crate) fn r_side(r_def: &Def) -> Result<RSide, String> {
    let no = |why: &str| {
        Err(format!(
            "a setter of a map's new element to a copy of a `struct bstr` whose port {why}"
        ))
    };
    let Ends {
        index,
        node,
        val,
        constant,
        setter,
        element,
        between,
        last,
    } = ends(r_def)?;
    let [copy] = between.as_slice() else {
        return no("does not copy the bytes between the adder's call and the store");
    };
    let taken = format!(" {val}");
    let Some((copied, call)) = copy
        .strip_prefix("let ")
        .and_then(|l| l.split_once(" ← "))
        .filter(|(_, e)| e.ends_with(&taken))
    else {
        return no("does not copy the bytes it took");
    };
    Ok(RSide {
        constant: constant.to_owned(),
        setter: setter.to_owned(),
        tail: replaced(last, &[(index, "y.1"), (node, "y.2"), (copied, "V0")]),
        copy: replaced(call, &[(val, "SV")]),
        element: replaced(element, &[(copied, "V0")]),
    })
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val);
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
            "`{k}` is a C string of live bytes (`Equiv.IsCStr`) shorter than 2^20 \
             (`h_{k}_small`) that points into none of the three blocks of a `{}` (`h_{k}_out`, \
             `Equiv.Tree.MapOut`), as the adder's theorem takes it",
            n.ctor
        ),
        format!(
            "`{v}` is a `struct bstr` of live bytes (`Equiv.IsBstr`; its start is not NULL, \
             which the C side asserts) shorter than 2^20 (`h_{v}_small`: the C model refuses a \
             large allocation) whose bytes lie in none of the three blocks of a `{}` \
             (`h_{v}_out`, `Equiv.Tree.BstrOut`): the adder may free two of them before the C \
             side reads the bytes",
            n.ctor
        ),
    ]
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val);
    let (ns, ctor, rust) = (&n.ns, &n.ctor, &tree.rust);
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
         ({v} : Achates.Agg) (s_{v} : (Aeneas.Std.Slice Aeneas.Std.U8)) \
         (h_{v} : Equiv.IsBstr m {v} s_{v}) (h_{v}_small : s_{v}.length < Equiv.allocBound) \
         (h_{v}_out : ∀ x, v_{d} = .{ctor} x → Equiv.Tree.BstrOut m {d} {v}) :\n    \
         Equiv.Equal (fun (_ : Unit) m' y => Equiv.Tree.MapGrown m m' {d} ∧ \
         {ns}.{own} m' {d} y Z)\n      \
         (fun fuel => {c} fuel {d} {k} {v}) m\n      \
         ({r} v_{d} s_{k} s_{v}) := by\n  TACTIC\n",
        statics = n.statics,
        apart = tree_own::APART,
        c = n.c_fn,
        r = n.r_fn,
    ))
}

/// The proof of the theorem, after the adder's theorem and the copier's
/// `haves` (`have h_<name> .. := by ..`): see the module's comment.
pub(crate) fn script(
    tree: &Tree,
    n: &Names,
    copier: &Copier,
    haves: &str,
) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val);
    let (ns, ctor, root) = (&n.ns, &n.ctor, &n.root);
    let opened = format!("open Aeneas Aeneas.Std Result {root} in");
    let element = n.r.element.replace("V0", "c");
    let copy = n.r.copy.replace("SV", &format!("s_{v}"));
    let tail = n.r.tail.replace("V0", "c");
    let tag = &n.c.tag;
    let holds = format!("Equiv.Tree.Holds ({ns}.{} (fun _ => True))", tree.rel());
    let constant = format!("{root}.{}", n.r.constant);
    let (c_add, add, r_add, r_fn) = (&n.c_add, &n.add, &n.r_add, &n.r_fn);
    let setter = format!("{root}.{}", n.r.setter);
    let own = tree_own::own(tree);
    let of_own = tree_own::of_own_map(tree, ctor);
    let ready = if copier.statics { "hs1 " } else { "" };
    let mut out = String::from(haves);
    let _ = write!(
        out,
        "have h_keeps : Equiv.Keeps {statics} := by keeps_run\n\
         have h_fmt : Equiv.i32 ({tag} : Achates.I32) = {constant} := by\n  \
         simp only [Equiv.i32, {constant}]\n  \
         rfl\n\
         refine Equiv.Tree.equal_setBstr (Z := Z) (R := {holds})\n  \
         (K := {key_rel}) (tag := Achates.UInt.ofInt 32 {ctor_tag}) (dst := {d}) (s := s_{v})\n  \
         (cadd := fun fuel => {c_add} fuel {d} {k} ({tag} : Achates.I32))\n  \
         (ccopy := fun fuel l a => {c_copy} fuel l a) (τ := Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8)\n  \
         (radd := {r_add} v_{d} s_{k} (Equiv.i32 ({tag} : Achates.I32)))\n  \
         (rcopy := {opened} {copy})\n  \
         (rset := fun y c => {opened} ({tail}))\n  \
         (fun c => c.val) (fun c => {opened} {element})\n  \
         h_keeps h_statics h_Z (by fuel_mono)\n  \
         (fun m1 hs1 hk1 hz1 => h_{add} m1 hs1 (fun b => Z b ∨ b = m.blocks.size)\n    \
         (fun b hb => Equiv.Tree.with_local h_Z hz1 hb) {d} v_{d}\n    \
         ({ns}.{own}.kept hk1 (fun b hb hz => hz.resolve_right (Nat.ne_of_lt hb)) h_{d})\n    \
         h_{d}_keys h_{d}_room {k} s_{k} (Equiv.isCStr_kept hk1 h_{k}) h_{k}_small\n    \
         (fun x hx => by\n      \
         subst hx\n      \
         exact Equiv.Tree.mapOut_kept (h_{d}.2.2 (h_{d}_keys x rfl)) hk1 (h_{k}_out x rfl))\n    \
         ({tag} : Achates.I32))\n  \
         h_{v} (fun m1 l hs1 hl1 hv1 => h_{thm} m1 {ready}l hl1 {v} s_{v} hv1 h_{v}_small)\n  \
         (fun M q c hc h8 h0 => ⟨1, trivial, h8, h0⟩)\n  \
         (fun m1 rp m' y hy hq => ?_) (by simp only [{r_fn}, ← h_fmt]; rfl)\n\
         obtain ⟨hg, ho, he, x0, x, e, hv0, hy2, hlen, hget, hmk⟩ := hq\n\
         subst hv0\n\
         rw [hy2] at ho\n\
         have h_own := ho.2.2 hlen\n\
         have h_lt := Equiv.Tree.lt_of_get hget\n\
         refine ⟨x0.{values}.val, x0.{keys}.val, x.{values}.val, x.{keys}.val, y.1.val,\n  \
         h_{d}.2.2 (h_{d}_keys x0 rfl), h_{v}_out x0 rfl, hg, h_own, he, h_lt, \
         fun c m3 hc hg3 ho3 => ?_⟩\n\
         obtain ⟨x1, h_mut, h_set⟩ := Equiv.Tree.index_mut_at x.{values} y.1 h_lt\n\
         rw [← h_set] at ho3\n\
         refine ⟨_, by add_rust [{setter}, hy2, h_mut], hg3, ?_⟩\n\
         exact ⟨{ns}.{of_own} ho3, fun h_none => absurd h_none (Equiv.Tree.keys_ne hlen h_lt),\n  \
         fun _ => ho3⟩\n",
        statics = n.statics,
        key_rel = tree_own::KEY,
        ctor_tag = n.ctor_tag,
        c_copy = copier.c_fn,
        thm = copier.thm,
    );
    Ok(out)
}

#[cfg(test)]
#[expect(
    clippy::expect_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn def(params: &[(&str, &str)], ret: &str, body: &str) -> Def {
        Def {
            name: "M.set".to_owned(),
            params: params
                .iter()
                .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    const C: [(&str, &str); 4] = [
        ("fuel", "Nat"),
        ("dst", "Ptr"),
        ("key", "Ptr"),
        ("val", "Agg"),
    ];

    const C_BODY: &str = "do\n  let val_p ← Mem.alloca 16 8\n  let result : Unit ← (do\n    \
         let mut dst_v : Ptr := dst\n    let mut key_v : Ptr := key\n    \
         Mem.storeAgg val_p val 8\n    let t1 : Ptr ← Mem.load Ptr val_p\n    \
         let t3 : Ptr ← M.add fuel dst_v key_v (0 : I32)\n    let mut entry_1 : Ptr := t3\n    \
         let t6 : Ptr ← Mem.load Ptr dst_v\n    let t7 : Agg ← Mem.loadAgg val_p 16 8\n    \
         let t8 : Ptr ← B.dup fuel t6 t7\n    Mem.store entry_1 t8\n    pure ()\n    \
         : M Unit)\n  Mem.popFrame [val_p]\n  pure result\n";

    #[test]
    fn the_c_side_copies_the_struct_it_keeps_after_the_adder_s_call() {
        let (c, copier) = c_side(&def(&C, "M Unit", C_BODY)).expect("a setter");
        assert_eq!((c.tag.as_str(), c.val.as_str()), ("0", "val"));
        assert_eq!(copier, "B.dup");
        // No copy of the value, another key, a value of another type, a result.
        let other = C_BODY.replace("B.dup fuel t6 t7", "B.dup fuel t6 t1");
        assert!(c_side(&def(&C, "M Unit", &other)).is_err());
        let other = C_BODY.replace("M.add fuel dst_v key_v", "M.add fuel dst_v val_v");
        assert!(c_side(&def(&C, "M Unit", &other)).is_err());
        let mut ptr = C;
        ptr[3].1 = "Ptr";
        assert!(c_side(&def(&ptr, "M Unit", C_BODY)).is_err());
        assert!(c_side(&def(&C, "M Ptr", C_BODY)).is_err());
    }

    const R: [(&str, &str); 3] = [
        ("dst", "node.N"),
        ("key", "Slice Std.U8"),
        ("val", "Slice Std.U8"),
    ];

    const R_BODY: &str = "do\n  let (entry, dst1) ← node.add dst key node.F_NONE\n  \
         let v ← bstr.dup val\n  node.set dst1 entry (node.N.String v)\n";

    #[test]
    fn the_port_sets_the_element_to_its_copy_of_the_bytes() {
        let r = r_side(&def(&R, "Result node.N", R_BODY)).expect("a setter");
        assert_eq!(r.constant, "node.F_NONE");
        assert_eq!(r.setter, "node.set");
        assert_eq!(r.copy, "bstr.dup SV");
        assert_eq!(r.element, "(node.N.String V0)");
        assert_eq!(r.tail, "node.set y.2 y.1 (node.N.String V0)");
        // A port that copies the key.
        let other = R_BODY.replace("dup val", "dup key");
        assert!(r_side(&def(&R, "Result node.N", &other)).is_err());
    }

    fn tree() -> Tree {
        use crate::equiv::tree::{List, Payload, Variant};
        Tree {
            tag: "n".to_owned(),
            rust: "r.N".to_owned(),
            size: 16,
            align: 8,
            kind_at: 8,
            kind_ty: "U32".to_owned(),
            variants: vec![Variant {
                name: "Map".to_owned(),
                constant: "F_MAP".to_owned(),
                tag: 8,
                payload: Payload::List,
            }],
            list: Some(List {
                tag: "nl".to_owned(),
                rust: "r.NL".to_owned(),
                count_at: 0,
                values: ("values".to_owned(), 8),
                keys: Some(("keys".to_owned(), 16)),
            }),
            whole: None,
            consts: Vec::new(),
        }
    }

    fn names() -> Names {
        Names {
            ns: "Equiv.Gen".to_owned(),
            c_fn: "M.set".to_owned(),
            r_fn: "r.set_bstr".to_owned(),
            root: "r".to_owned(),
            c: c_side(&def(&C, "M Unit", C_BODY)).expect("a setter").0,
            r: r_side(&def(&R, "Result node.N", R_BODY)).expect("a setter"),
            statics: "M.Statics.init".to_owned(),
            ctor: "Map".to_owned(),
            ctor_tag: 8,
            c_add: "M.add".to_owned(),
            add: "add".to_owned(),
            r_add: "r.node.add".to_owned(),
        }
    }

    #[test]
    fn the_statement_carries_the_blocks_the_elements_do_not_depend_on() {
        let s = statement("set", &tree(), &names()).expect("a statement");
        assert!(
            s.contains("(Z : Nat → Prop) (h_Z : ∀ b, Z b → b < m.blocks.size)"),
            "{s}"
        );
        assert!(s.contains("(h_dst : Equiv.Gen.Own_n m dst v_dst Z)"), "{s}");
        assert!(
            s.contains("(h_val_out : ∀ x, v_dst = .Map x → Equiv.Tree.BstrOut m dst val)"),
            "{s}"
        );
        assert!(s.contains("∧ Equiv.Gen.Own_n m' dst y Z)"), "{s}");
        assert_eq!(preconditions(&tree(), &names()).len(), 5);
    }

    #[test]
    fn the_adder_s_theorem_is_taken_with_the_local_among_the_blocks() {
        let copier = |statics| Copier {
            c_fn: "M.B.dup".to_owned(),
            thm: "dup".to_owned(),
            statics,
        };
        let have = "have h_add (m : Achates.Mem) : True := by\n  trivial\n";
        let s = script(&tree(), &names(), &copier(true), have).expect("a script");
        assert!(s.starts_with(have), "{s}");
        assert!(
            s.contains("h_add m1 hs1 (fun b => Z b ∨ b = m.blocks.size)"),
            "{s}"
        );
        assert!(
            s.contains("h_dup m1 hs1 l hl1 val s_val hv1 h_val_small"),
            "{s}"
        );
        assert!(
            s.contains("(ccopy := fun fuel l a => M.B.dup fuel l a)"),
            "{s}"
        );
        let s = script(&tree(), &names(), &copier(false), have).expect("a script");
        assert!(
            s.contains("h_dup m1 l hl1 val s_val hv1 h_val_small"),
            "{s}"
        );
    }
}
