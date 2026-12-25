//! The template for a function that adds an element to the map of a
//! tagged tree's node and makes it a copy of a C string: the C side
//! asserts that the string is not NULL, has the map's adder
//! ([`super::tree_key_add`]) add an element, stores the string's tag in it,
//! reads the node's list, has talloc copy the string under the list
//! (`ta_xstrdup`) and stores the copy's address in the element (mpv's
//! `node_map_add_string`); the port has its adder return the index and
//! the tree and sets the element at that index to the bytes of the
//! string before its first NUL.
//!
//! The theorem takes what the adder's theorem takes, and the string as
//! live bytes that end in a NUL, shorter than `Equiv.allocBound` and in
//! none of the map's three blocks (the adder may free two of them before
//! the string is read); it gives the node owned again, with what the
//! call did to the memory (`Equiv.Tree.MapGrown`).
//!
//! The proof is the library's theorem of such a function
//! (`Equiv.Tree.equal_setStr`, `Equiv/TreeSetStr.lean`), whose C side is
//! the emitted function by unfolding, with the adder's theorem.

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::Tree;
use super::tree_own;
use super::tree_set::{lines, replaced};

/// The library module of the script's steps, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeSetStr", "Equiv/TreeSetStr.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str = "tagged tree and C string key and value arguments, a new element \
     of the node's map that is a copy of the value";

/// What the C side does, read from its body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CSide {
    /// The parameters: the node, the key and the string.
    pub(crate) dst: String,
    pub(crate) key: String,
    pub(crate) val: String,
    /// The tag it has the adder give the element, as it writes it.
    pub(crate) tag: String,
}

/// What the port does, read from its body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RSide {
    /// The constant it has its adder give the element, under the root.
    pub(crate) constant: String,
    /// The function that sets an element, under the root.
    pub(crate) setter: String,
    /// What follows the adder's call, over `y`, the pair the adder
    /// returned, and the string `VAL`.
    pub(crate) tail: String,
    /// Its copy of the bytes it took as a C string `SV`.
    pub(crate) copy: String,
    /// The element it sets, over its copy `V0`.
    pub(crate) element: String,
}

/// What the names of one pair are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Names {
    /// The namespace of the generated relations: `Equiv.Gen`.
    pub(crate) ns: String,
    /// The C function and the port's, by full name, and the port's root.
    pub(crate) c_fn: String,
    pub(crate) r_fn: String,
    pub(crate) root: String,
    pub(crate) c: CSide,
    pub(crate) r: RSide,
    /// The statics' `init`: `Misc.Statics.init`.
    pub(crate) statics: String,
    /// The constructor the adder adds to, and its tag.
    pub(crate) ctor: String,
    pub(crate) ctor_tag: i128,
    /// The C adder by full name, its theorem as the script's `have`
    /// names it, and the port's adder by full name.
    pub(crate) c_add: String,
    pub(crate) add: String,
    pub(crate) r_add: String,
}

/// The C side of a setter to a copy of a C string, or why the template
/// does not take `c_def`.
pub(crate) fn c_side(c_def: &Def) -> Result<CSide, String> {
    let no = |why: &str| {
        Err(format!(
            "a setter of a map's new element to a string whose C side {why}"
        ))
    };
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (key, "Ptr"), (val, "Ptr")] = params.as_slice() else {
        return no("does not take the node, a key and a C string");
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
    let copies = format!(" {val}_v");
    if !body
        .iter()
        .any(|l| l.contains(" : Ptr ← Talloc.ta_xstrdup ") && l.ends_with(&copies))
    {
        return no("does not have talloc copy the string");
    }
    Ok(CSide {
        dst: (*dst).to_owned(),
        key: (*key).to_owned(),
        val: (*val).to_owned(),
        tag: tag.to_owned(),
    })
}

/// The port's side of a setter to a copy of a C string, or why the
/// template does not take `r_def`.
pub(crate) fn r_side(r_def: &Def) -> Result<RSide, String> {
    let no = |why: &str| {
        Err(format!(
            "a setter of a map's new element to a string whose port {why}"
        ))
    };
    let [(dst, _), (key, _), (val, _)] = r_def.params.as_slice() else {
        return no("does not take the node, a key and a string");
    };
    let body = lines(&r_def.body);
    let [first, view, copy, last] = body.as_slice() else {
        return no("does not call an adder, cut and copy the string, and set the element");
    };
    let Some((pair, call)) = first
        .strip_prefix("let (")
        .and_then(|l| l.split_once(") ← "))
    else {
        return no("does not start with the adder's call");
    };
    let Some((index, node)) = pair.split_once(", ") else {
        return no("does not start with the adder's call");
    };
    let args = format!(" {dst} {key} ");
    let Some((_, constant)) = call.split_once(&args) else {
        return no("does not pass the adder its node, its key and a tag");
    };
    let viewed = format!(" {val}");
    let Some((cut, _)) = view
        .strip_prefix("let ")
        .and_then(|l| l.split_once(" ← "))
        .filter(|(_, e)| e.ends_with(&viewed))
    else {
        return no("does not cut the string it took");
    };
    let Some((copied, copy_call)) = copy.strip_prefix("let ").and_then(|l| l.split_once(" ← "))
    else {
        return no("does not copy the bytes it cut");
    };
    let set = format!(" {node} {index} ");
    let Some((setter, element)) = last.split_once(&set) else {
        return no("does not end by setting the element at the index the adder returned");
    };
    let given = [(index, "y.1"), (node, "y.2"), (val.as_str(), "VAL")];
    let tail: Vec<String> = [view, copy, last]
        .iter()
        .map(|l| replaced(l, &given))
        .collect();
    Ok(RSide {
        constant: constant.trim().to_owned(),
        setter: setter.trim().to_owned(),
        tail: tail.join("; "),
        copy: replaced(copy_call, &[(cut, "SV")]),
        element: replaced(element, &[(copied, "V0")]),
    })
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val);
    vec![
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
            "`{v}` is a C string of live bytes (`Equiv.IsCStr`) shorter than 2^20 \
             (`h_{v}_small`: the C model refuses a large allocation) that points into none of \
             the three blocks of a `{}` (`h_{v}_out`, `Equiv.Tree.MapOut`): the adder may free \
             two of them before the C side reads the string",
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
         ({d} : Achates.Ptr) (v_{d} : {rust}) (h_{d} : {ns}.{own} m {d} v_{d}) \
         (h_{d}_keys : ∀ x, v_{d} = .{ctor} x → x.{keys}.val.length = x.{values}.val.length) \
         (h_{d}_room : ∀ x, v_{d} = .{ctor} x → x.{values}.val.length < Equiv.Tree.addBound) \
         ({k} : Achates.Ptr) (s_{k} : (Aeneas.Std.Slice Aeneas.Std.U8)) \
         (h_{k} : Equiv.IsCStr m {k} s_{k}) (h_{k}_small : s_{k}.length < Equiv.allocBound) \
         (h_{k}_out : ∀ x, v_{d} = .{ctor} x → Equiv.Tree.MapOut m {d} {k}) \
         ({v} : Achates.Ptr) (s_{v} : (Aeneas.Std.Slice Aeneas.Std.U8)) \
         (h_{v} : Equiv.IsCStr m {v} s_{v}) (h_{v}_small : s_{v}.length < Equiv.allocBound) \
         (h_{v}_out : ∀ x, v_{d} = .{ctor} x → Equiv.Tree.MapOut m {d} {v}) :\n    \
         Equiv.Equal (fun (_ : Unit) m' y => Equiv.Tree.MapGrown m m' {d} ∧ \
         {ns}.{own} m' {d} y)\n      \
         (fun fuel => {c} fuel {d} {k} {v}) m\n      \
         ({r} v_{d} s_{k} s_{v}) := by\n  TACTIC\n",
        statics = n.statics,
        c = n.c_fn,
        r = n.r_fn,
    ))
}

/// The proof of the theorem, after the adder's theorem `haves`
/// (`have h_<name> .. := by ..`): see the module's comment.
pub(crate) fn script(tree: &Tree, n: &Names, haves: &str) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val);
    let (ns, ctor, root) = (&n.ns, &n.ctor, &n.root);
    let opened = format!("open Aeneas Aeneas.Std Result {root} in");
    let given = format!("s_{v}");
    let element = n.r.element.replace("V0", "v0");
    let copy = n.r.copy.replace("SV", "sv");
    let tail = n.r.tail.replace("VAL", &given);
    let tag = &n.c.tag;
    let holds = format!("Equiv.Tree.Holds ({ns}.{} (fun _ => True))", tree.rel());
    let constant = format!("{root}.{}", n.r.constant);
    let (c_add, add, r_add, r_fn) = (&n.c_add, &n.add, &n.r_add, &n.r_fn);
    let setter = format!("{root}.{}", n.r.setter);
    let of_own = tree_own::of_own_map(tree, ctor);
    let mut out = String::from(haves);
    let _ = write!(
        out,
        "have h_fmt : Equiv.i32 ({tag} : Achates.I32) = {constant} := by\n  \
         simp only [Equiv.i32, {constant}]\n  \
         rfl\n\
         obtain ⟨sv, h_sv⟩ := Equiv.Regrow.bstr0_ok s_{v}\n\
         have h_cnt := Equiv.bstr0_cnt h_sv\n\
         obtain ⟨v0, h_v0, h_v0v⟩ : ∃ v0, ({opened} {copy}) = .ok v0 ∧ v0.val = sv.val :=\n  \
         ⟨_, Equiv.to_vec_u8 sv, rfl⟩\n\
         refine Equiv.Tree.equal_setStr (R := {holds})\n  \
         (K := {key_rel}) (tag := Achates.UInt.ofInt 32 {ctor_tag}) (dst := {d}) (s := s_{v})\n  \
         (cadd := fun fuel => {c_add} fuel {d} {k} ({tag} : Achates.I32))\n  \
         (radd := {r_add} v_{d} s_{k} (Equiv.i32 ({tag} : Achates.I32)))\n  \
         (rset := fun y => {opened} (do {tail}))\n  \
         ({opened} {element})\n  \
         (by fuel_mono)\n  \
         (h_{add} m h_statics {d} v_{d} h_{d} h_{d}_keys h_{d}_room {k} s_{k} h_{k} h_{k}_small \
         h_{k}_out ({tag} : Achates.I32))\n  \
         h_{v} h_{v}_small\n  \
         (fun M q h8 h0 => ⟨1, trivial, h8, by rw [← h_cnt, ← h_v0v] at h0; exact h0⟩)\n  \
         (fun rp m' y hy hq => ?_) (by simp only [{r_fn}, ← h_fmt]; rfl)\n\
         obtain ⟨hg, ho, he, x0, x, e, hv0, hy2, hlen, hget, hmk⟩ := hq\n\
         subst hv0\n\
         rw [hy2] at ho\n\
         have h_own := ho.2.2 hlen\n\
         have h_lt := Equiv.Tree.lt_of_get hget\n\
         refine ⟨x0.{values}.val, x0.{keys}.val, x.{values}.val, x.{keys}.val, y.1.val,\n  \
         h_{d}.2.2 (h_{d}_keys x0 rfl), h_{v}_out x0 rfl, hg, h_own, he, h_lt, \
         fun m3 hg3 ho3 => ?_⟩\n\
         obtain ⟨x1, h_mut, h_set⟩ := Equiv.Tree.index_mut_at x.{values} y.1 h_lt\n\
         rw [← h_set] at ho3\n\
         refine ⟨_, by add_rust [{setter}, hy2, h_mut, h_sv, h_v0], hg3, ?_⟩\n\
         exact ⟨{ns}.{of_own} ho3, fun h_none => absurd h_none (Equiv.Tree.keys_ne hlen h_lt),\n  \
         fun _ => ho3⟩\n",
        key_rel = tree_own::KEY,
        ctor_tag = n.ctor_tag,
    );
    Ok(out)
}

#[cfg(test)]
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
        ("val", "Ptr"),
    ];

    const C_BODY: &str = "do\n  let mut dst_v : Ptr := dst\n  let mut key_v : Ptr := key\n  \
         let mut val_v : Ptr := val\n  let t2 : Ptr ← M.add fuel dst_v key_v (0 : I32)\n  \
         let mut entry_1 : Ptr := t2\n  let t3 : Ptr ← Ptr.add entry_1 1 8\n  \
         let t4 : U32 := (SInt.toU 32 (1 : I32))\n  Mem.store t3 t4\n  \
         let t5 : Ptr ← Mem.load Ptr dst_v\n  let t6 : Ptr ← Talloc.ta_xstrdup t5 val_v\n  \
         Mem.store entry_1 t6\n  pure ()\n";

    #[test]
    fn the_c_side_has_talloc_copy_the_string_it_took() {
        let c = c_side(&def(&C, "M Unit", C_BODY)).expect("a setter");
        assert_eq!((c.tag.as_str(), c.val.as_str()), ("0", "val"));
        // A copy of the key, a value that is no C string, a result.
        let key = C_BODY.replace("ta_xstrdup t5 val_v", "ta_xstrdup t5 key_v");
        assert!(c_side(&def(&C, "M Unit", &key)).is_err());
        let mut agg = C;
        agg[3].1 = "Agg";
        assert!(c_side(&def(&agg, "M Unit", C_BODY)).is_err());
        assert!(c_side(&def(&C, "M Ptr", C_BODY)).is_err());
    }

    const R: [(&str, &str); 3] = [
        ("dst", "node.N"),
        ("key", "Slice Std.U8"),
        ("val", "Slice Std.U8"),
    ];

    const R_BODY: &str = "do\n  let (entry, dst1) ← node.add dst key node.F_NONE\n  \
         let s ← bstr.bstr0 val\n  let v ← to_vec CloneU8 s\n  \
         node.set dst1 entry (node.N.String v)\n";

    #[test]
    fn the_port_sets_the_element_to_a_copy_of_the_bytes_it_cut() {
        let r = r_side(&def(&R, "Result node.N", R_BODY)).expect("a setter");
        assert_eq!(r.constant, "node.F_NONE");
        assert_eq!(r.setter, "node.set");
        assert_eq!(r.copy, "to_vec CloneU8 SV");
        assert_eq!(r.element, "(node.N.String V0)");
        assert_eq!(
            r.tail,
            "let s ← bstr.bstr0 VAL; let v ← to_vec CloneU8 s; node.set y.2 y.1 (node.N.String v)"
        );
        // A port that cuts the key.
        let other = R_BODY.replace("bstr0 val", "bstr0 key");
        assert!(r_side(&def(&R, "Result node.N", &other)).is_err());
    }
}
