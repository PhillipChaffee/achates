//! The template for a function that adds an element to the map of a
//! tagged tree's node and stores a scalar in it: the C side has the
//! map's adder ([`super::tree_key_add`]) add an element of a tag it names and
//! stores a value of at most eight bytes through the address it got
//! (mpv's `node_map_add_int64`, `node_map_add_double`,
//! `node_map_add_flag`); the port has its adder return the index and the
//! tree and sets the element at that index.
//!
//! The theorem takes what the adder's theorem takes and gives the node
//! owned again, with what the call did to the memory
//! (`Equiv.Tree.MapGrown`). A `double` argument is related to the port's
//! by its bits (`Equiv.Tree.BitsOf`).
//!
//! The proof is the library's theorem of such a function
//! (`Equiv.Tree.equal_setScalar`, `Equiv/TreeSet.lean`), whose C side is
//! the emitted function by unfolding, with the adder's theorem: the
//! element the adder made holds the tag the port's maker gives it, read
//! from the port's maker on the tag the C side names, and the store
//! leaves that tag.

use std::fmt::Write as _;

use super::lean::Def;
use super::tree::Tree;
use super::tree_own;

/// The library module of the script's steps, and its file in the Lake
/// directory.
pub(crate) const MODULE: (&str, &str) = ("Equiv.TreeSet", "Equiv/TreeSet.lean");

/// The shape of the theorem, for the report.
pub(crate) const SHAPE: &str = "tagged tree, C string key and scalar arguments, a new element \
     of the node's map that holds the scalar";

/// What the C side does, read from its body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CSide {
    /// The parameters: the node, the key, and the value with its type.
    pub(crate) dst: String,
    pub(crate) key: String,
    pub(crate) val: (String, String),
    /// The tag it has the adder give the element, as it writes it.
    pub(crate) tag: String,
    /// What it stores through the address, over its parameters, and the
    /// type of that.
    pub(crate) stored: (String, String),
}

/// What the port does, read from its body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RSide {
    /// The constant it has its adder give the element, under the root.
    pub(crate) constant: String,
    /// The function that sets an element, under the root.
    pub(crate) setter: String,
    /// What follows the adder's call, over `y`, the pair the adder
    /// returned, and the value `VAL`.
    pub(crate) tail: String,
    /// The element it sets, over the value `VAL`.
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
    /// The port's maker of a node and what it calls, by full name.
    pub(crate) maker: Vec<String>,
}

pub(crate) fn lines(body: &str) -> Vec<&str> {
    body.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && *l != "do")
        .collect()
}

fn word(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '.' || c == '\''
}

/// `text` with each whole name in `given` replaced.
pub(crate) fn replaced(text: &str, given: &[(&str, &str)]) -> String {
    let mut out = String::new();
    let mut token = String::new();
    let flush = |token: &mut String, out: &mut String| {
        match given.iter().find(|(n, _)| *n == token.as_str()) {
            Some((_, v)) => out.push_str(v),
            None => out.push_str(token),
        }
        token.clear();
    };
    for c in text.chars() {
        if word(c) {
            token.push(c);
        } else {
            flush(&mut token, &mut out);
            out.push(c);
        }
    }
    flush(&mut token, &mut out);
    out
}

/// The C side of a setter, or why the template does not take `c_def`.
pub(crate) fn c_side(c_def: &Def) -> Result<CSide, String> {
    let no = |why: &str| {
        Err(format!(
            "a setter of a map's new element whose C side {why}"
        ))
    };
    let params: Vec<(&str, &str)> = c_def
        .params
        .iter()
        .filter(|(_, ty)| ty != "Nat")
        .map(|(n, ty)| (n.as_str(), ty.as_str()))
        .collect();
    let [(dst, "Ptr"), (key, "Ptr"), (val, val_ty)] = params.as_slice() else {
        return no("does not take the node, a key and a value");
    };
    if c_def.ret != "M Unit" {
        return no("returns a value");
    }
    let body = lines(&c_def.body);
    if body.iter().any(|l| l.contains("← Mem.alloca ")) {
        return no(
            "keeps an argument in a local through the adder's call and is no setter to a \
             copy of a `struct bstr`",
        );
    }
    let copies: Vec<(String, &str)> = params.iter().map(|(n, _)| (format!("{n}_v"), *n)).collect();
    let given: Vec<(&str, &str)> = copies.iter().map(|(a, b)| (a.as_str(), *b)).collect();
    let rest: Vec<&str> = body
        .iter()
        .copied()
        .filter(|l| !l.starts_with("let mut "))
        .collect();
    let (call, after) = match rest.as_slice() {
        [call, after @ .., "pure ()"] => (*call, after),
        _ => return no("does more than add an element and store through its address"),
    };
    let Some((got, called)) = call
        .strip_prefix("let ")
        .and_then(|l| l.split_once(" : Ptr ← "))
    else {
        return no("does not start with the adder's call");
    };
    let args = format!(" fuel {dst}_v {key}_v (");
    let Some(tag) = called
        .split_once(&args)
        .and_then(|(_, t)| t.strip_suffix(" : I32)"))
    else {
        return no("does not pass the adder its node, its key and a tag it names");
    };
    let store = format!("Mem.store {got} ");
    let (stored, ty) = match after {
        [s] => {
            let Some(x) = s.strip_prefix(&store) else {
                return no("does not store through the address the adder returned");
            };
            (replaced(x, &given), (*val_ty).to_owned())
        }
        [bind, s] => {
            let Some(x) = s.strip_prefix(&store) else {
                return no("does not store through the address the adder returned");
            };
            let Some((ty, e)) = bind
                .strip_prefix(&format!("let {x} : "))
                .and_then(|l| l.split_once(" := "))
            else {
                return no("stores what it computed by more than one step");
            };
            (replaced(e, &given), ty.to_owned())
        }
        _ => return no("does more than add an element and store through its address"),
    };
    Ok(CSide {
        dst: (*dst).to_owned(),
        key: (*key).to_owned(),
        val: ((*val).to_owned(), (*val_ty).to_owned()),
        tag: tag.to_owned(),
        stored: (stored, ty),
    })
}

/// The first and the last step of a setter's port: the adder's call and
/// the store of the element.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Ends<'a> {
    /// The names the port gives the index and the tree the adder returns.
    pub(crate) index: &'a str,
    pub(crate) node: &'a str,
    /// The port's value.
    pub(crate) val: &'a str,
    /// The constant it has its adder give the element, under the root.
    pub(crate) constant: &'a str,
    /// The function that sets an element, under the root.
    pub(crate) setter: &'a str,
    /// The element it sets.
    pub(crate) element: &'a str,
    /// The steps between the two, and the last.
    pub(crate) between: Vec<&'a str>,
    pub(crate) last: &'a str,
}

/// The ends of the port `r_def` of a setter, or why it has other ones.
pub(crate) fn ends(r_def: &Def) -> Result<Ends<'_>, String> {
    let no = |why: &str| Err(format!("a setter of a map's new element whose port {why}"));
    let [(dst, _), (key, _), (val, _)] = r_def.params.as_slice() else {
        return no("does not take the node, a key and a value");
    };
    let body = lines(&r_def.body);
    let [first, between @ .., last] = body.as_slice() else {
        return no("does not call an adder and then set the element");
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
    let set = format!(" {node} {index} ");
    let Some((setter, element)) = last.split_once(&set) else {
        return no("does not end by setting the element at the index the adder returned");
    };
    Ok(Ends {
        index,
        node,
        val,
        constant: constant.trim(),
        setter: setter.trim(),
        element,
        between: between.to_vec(),
        last,
    })
}

/// The port's side of a setter, or why the template does not take `r_def`.
pub(crate) fn r_side(r_def: &Def) -> Result<RSide, String> {
    let no = |why: &str| Err(format!("a setter of a map's new element whose port {why}"));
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
    let mut element = element.to_owned();
    for l in &between {
        let Some((name, e)) = l
            .strip_prefix("let ")
            .and_then(|l| l.split_once(" ← lift "))
        else {
            return no("does more between the adder's call and the element it sets");
        };
        element = replaced(&element, &[(name, e)]);
    }
    let given = [(index, "y.1"), (node, "y.2"), (val, "VAL")];
    let tail: Vec<String> = between
        .iter()
        .chain([&last])
        .map(|l| replaced(l, &given))
        .collect();
    Ok(RSide {
        constant: constant.to_owned(),
        setter: setter.to_owned(),
        tail: tail.join("; "),
        element: replaced(&element, &given),
    })
}

/// How the value corresponds: the binders of the statement and what the
/// port takes; or why the template does not take the C type `ty`.
fn value(v: &str, ty: &str) -> Result<(String, String), String> {
    match ty {
        "I64" => Ok((format!("({v} : Achates.I64)"), format!("(Equiv.i64 {v})"))),
        "I32" => Ok((format!("({v} : Achates.I32)"), format!("(Equiv.i32 {v})"))),
        "Bool" => Ok((format!("({v} : Bool)"), v.to_owned())),
        "F64" => Ok((
            format!(
                "({v} : Achates.F64) (v_{v} : Aeneas.Std.U64) (h_{v} : Equiv.Tree.BitsOf {v} v_{v})"
            ),
            format!("v_{v}"),
        )),
        _ => Err(format!(
            "a setter of a map's new element that takes a `{ty}`"
        )),
    }
}

/// The value whose bytes the C side stores, as the tree's relation reads
/// them, with the proofs that the store has bytes, that they are that
/// value's, and that the value reads back; or why the template does not
/// take a store of the C type `ty`.
fn stored(c: &CSide) -> Result<[String; 4], String> {
    let (e, ty) = (&c.stored.0, c.stored.1.as_str());
    let v = &c.val.0;
    match ty {
        "I64" | "I32" => Ok([
            format!("(open Achates in {e})"),
            "rfl".to_owned(),
            "rfl".to_owned(),
            "(Equiv.Loop.decode_encode_sint (by decide) _)".to_owned(),
        ]),
        "F64" if e == v => Ok([
            format!("(⟨v_{v}.bv⟩ : Achates.U64)"),
            format!("h_{v}.noBytes"),
            format!("h_{v}.encode"),
            "(Equiv.Loop.decode_encode_uint (by decide) _)".to_owned(),
        ]),
        _ => Err(format!(
            "a setter of a map's new element that stores a `{ty}`"
        )),
    }
}

/// What the theorem assumes, in words, for the report.
pub(crate) fn preconditions(tree: &Tree, n: &Names) -> Vec<String> {
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val.0);
    let mut out = vec![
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
    ];
    if n.c.val.1 == "F64" {
        out.push(format!(
            "`{v}` is no NaN and the port's `v_{v}` is its 64 bits (`h_{v}`, \
             `Equiv.Tree.BitsOf`): the port takes a `double` by its bits, and the C model does \
             not store a NaN, whose sign and payload it does not keep"
        ));
    }
    out
}

/// The statement of the theorem `thm`, with `TACTIC` where the proof goes.
pub(crate) fn statement(thm: &str, tree: &Tree, n: &Names) -> Result<String, String> {
    let list = tree.list.as_ref().ok_or("a tree with no list")?;
    let keys = &list.keys.as_ref().ok_or("a list with no keys member")?.0;
    let values = &list.values.0;
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val.0);
    let (ns, ctor, rust) = (&n.ns, &n.ctor, &tree.rust);
    let own = tree_own::own(tree);
    let (binders, given) = value(v, &n.c.val.1)?;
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
         {binders} :\n    \
         Equiv.Equal (fun (_ : Unit) m' y => Equiv.Tree.MapGrown m m' {d} ∧ \
         {ns}.{own} m' {d} y Z)\n      \
         (fun fuel => {c} fuel {d} {k} {v}) m\n      \
         ({r} v_{d} s_{k} {given}) := by\n  TACTIC\n",
        statics = n.statics,
        apart = tree_own::APART,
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
    let (d, k, v) = (&n.c.dst, &n.c.key, &n.c.val.0);
    let (ns, ctor, root) = (&n.ns, &n.ctor, &n.root);
    let (_, given) = value(v, &n.c.val.1)?;
    let [wrote, has_bytes, bytes, reads] = stored(&n.c)?;
    let opened = format!("open Aeneas Aeneas.Std Result {root} in");
    let element = n.r.element.replace("VAL", &given);
    let tail = n.r.tail.replace("VAL", &given);
    let tag = &n.c.tag;
    let (rel, tag_fn) = (tree.rel(), tree.tag_fn());
    let holds = format!("Equiv.Tree.Holds ({ns}.{rel} (fun _ => True))");
    let constant = format!("{root}.{}", n.r.constant);
    let consts = tree.consts.join(", ");
    let maker = n.maker.join(", ");
    let (c_add, add, r_add, r_fn) = (&n.c_add, &n.add, &n.r_add, &n.r_fn);
    let setter = format!("{root}.{}", n.r.setter);
    let of_own = tree_own::of_own_map(tree, ctor);
    let mut out = String::from(haves);
    let _ = write!(
        out,
        "have h_fmt : Equiv.i32 ({tag} : Achates.I32) = {constant} := by\n  \
         simp only [Equiv.i32, {constant}]\n  \
         rfl\n\
         refine Equiv.Tree.equal_setScalar (R := {holds})\n  \
         (K := {key_rel}) (tag := Achates.UInt.ofInt 32 {ctor_tag})\n  \
         (t := Achates.UInt.ofInt 32 {tag}) (dst := {d})\n  \
         (cadd := fun fuel => {c_add} fuel {d} {k} ({tag} : Achates.I32))\n  \
         (radd := {r_add} v_{d} s_{k} (Equiv.i32 ({tag} : Achates.I32)))\n  \
         (rset := fun y => {opened} (do {tail}))\n  \
         {wrote} ({opened} {element})\n  \
         h_Z (by fuel_mono)\n  \
         (h_{add} m h_statics Z h_Z {d} v_{d} h_{d} h_{d}_keys h_{d}_room {k} s_{k} h_{k} h_{k}_small \
         h_{k}_out ({tag} : Achates.I32))\n  \
         {has_bytes} {bytes} (by first | rfl | decide) {reads} (by decide) (by decide) \
         (by decide)\n  \
         (fun M q h8 h0 => ⟨1, trivial, h8, by first | exact h0 | (cases {v} <;> exact h0)⟩)\n  \
         (fun rp m' y hy hq => ?_) (by simp only [{r_fn}, ← h_fmt]; rfl)\n\
         obtain ⟨hg, ho, he, x0, x, e, hv0, hy2, hlen, hget, hmk⟩ := hq\n\
         rw [hy2] at ho\n\
         have h_own := ho.2.2 hlen\n\
         have h_lt := Equiv.Tree.lt_of_get hget\n\
         have h_tag : {ns}.{tag_fn} e = {tag} := by\n  \
         rw [h_fmt] at hmk\n  \
         cases v_{d} <;>\n    \
         simp (config := {{decide := true}}) only [Aeneas.Std.massert, Aeneas.Std.bind_ok,\n      \
         Aeneas.Std.bind_tc_ok, Aeneas.Std.bind_fail, ↓reduceIte, {maker}, {consts}] at hmk\n  \
         all_goals first\n    \
         | exact absurd hmk Aeneas.Std.fail_not_ok\n    \
         | (change Aeneas.Std.Result.ok _ = _ at hmk\n       \
         simp only [Aeneas.Std.Result.ok.injEq] at hmk\n       \
         subst hmk\n       \
         rfl)\n\
         have h_el := {ns}.{rel}.tag_member (Equiv.Tree.OwnMap.elem_holds h_own he h_lt)\n\
         rw [Equiv.Tree.get_of_get hget, h_tag] at h_el\n\
         subst hv0\n\
         refine ⟨x0.{values}.val, x0.{keys}.val, x.{values}.val, x.{keys}.val, y.1.val,\n  \
         h_{d}.2.2 (h_{d}_keys x0 rfl), hg, h_own, he, h_lt, h_el, fun m2 hg2 ho2 => ?_⟩\n\
         obtain ⟨x1, h_mut, h_set⟩ := Equiv.Tree.index_mut_at x.{values} y.1 h_lt\n\
         rw [← h_set] at ho2\n\
         refine ⟨_, by add_rust [{setter}, hy2, h_mut, Aeneas.Std.lift], hg2, ?_⟩\n\
         exact ⟨{ns}.{of_own} ho2, fun h_none => absurd h_none (Equiv.Tree.keys_ne hlen h_lt),\n  \
         fun _ => ho2⟩\n",
        key_rel = tree_own::KEY,
        ctor_tag = n.ctor_tag,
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
        ("v", "I64"),
    ];

    const C_BODY: &str = "do\n  let mut dst_v : Ptr := dst\n  let mut key_v : Ptr := key\n  \
         let mut v_v : I64 := v\n  let t1 : Ptr ← M.add fuel dst_v key_v (4 : I32)\n  \
         Mem.store t1 v_v\n  pure ()\n";

    #[test]
    fn the_c_side_adds_an_element_and_stores_through_its_address() {
        let c = c_side(&def(&C, "M Unit", C_BODY)).expect("a setter");
        assert_eq!(c.tag, "4");
        assert_eq!(c.stored, ("v".to_owned(), "I64".to_owned()));
        assert_eq!(c.val, ("v".to_owned(), "I64".to_owned()));
        // A value it computes first, in one step.
        let flag = C_BODY.replace(
            "Mem.store t1 v_v",
            "let t2 : I32 := (SInt.ofBool 32 v_v)\n  Mem.store t1 t2",
        );
        let c = c_side(&def(&C, "M Unit", &flag)).expect("a setter");
        assert_eq!(
            c.stored,
            ("(SInt.ofBool 32 v)".to_owned(), "I32".to_owned())
        );
        // A store elsewhere, another step, a result.
        let other = C_BODY.replace("Mem.store t1 v_v", "Mem.store dst_v v_v");
        assert!(c_side(&def(&C, "M Unit", &other)).is_err());
        let more = C_BODY.replace("pure ()", "Mem.store t1 v_v\n  pure ()");
        assert!(c_side(&def(&C, "M Unit", &more)).is_err());
        assert!(c_side(&def(&C, "M Ptr", C_BODY)).is_err());
    }

    const R: [(&str, &str); 3] = [("dst", "node.N"), ("key", "Slice Std.U8"), ("v", "Std.I64")];

    const R_BODY: &str = "do\n  let (entry, dst1) ← node.add dst key node.F_INT\n  \
         node.set dst1 entry (node.N.Int v)\n";

    #[test]
    fn the_port_sets_the_element_at_the_index_its_adder_returned() {
        let r = r_side(&def(&R, "Result node.N", R_BODY)).expect("a setter");
        assert_eq!(r.constant, "node.F_INT");
        assert_eq!(r.setter, "node.set");
        assert_eq!(r.tail, "node.set y.2 y.1 (node.N.Int VAL)");
        assert_eq!(r.element, "(node.N.Int VAL)");
        // A value it lifts first.
        let flag = R_BODY.replace(
            "node.set dst1 entry (node.N.Int v)",
            "let i ← lift (cast .I32 v)\n  node.set dst1 entry (node.N.Flag i)",
        );
        let r = r_side(&def(&R, "Result node.N", &flag)).expect("a setter");
        assert_eq!(r.element, "(node.N.Flag (cast .I32 VAL))");
        assert_eq!(
            r.tail,
            "let i ← lift (cast .I32 VAL); node.set y.2 y.1 (node.N.Flag i)"
        );
        // Another index.
        let other = R_BODY.replace("dst1 entry", "dst1 key");
        assert!(r_side(&def(&R, "Result node.N", &other)).is_err());
    }

    #[test]
    fn a_double_is_related_by_its_bits() {
        let (binders, given) = value("v", "F64").expect("a double");
        assert!(
            binders.contains("(h_v : Equiv.Tree.BitsOf v v_v)"),
            "{binders}"
        );
        assert_eq!(given, "v_v");
        assert!(value("v", "Ptr").is_err());
    }

    #[test]
    fn a_value_passes_as_the_type_the_port_takes() {
        let of = |ty: &str| value("v", ty).map(|(_, arg)| arg);
        assert_eq!(of("I64").as_deref(), Ok("(Equiv.i64 v)"));
        assert_eq!(of("I32").as_deref(), Ok("(Equiv.i32 v)"));
        assert_eq!(of("Bool").as_deref(), Ok("v"));
        assert_eq!(of("F64").as_deref(), Ok("v_v"));
        assert!(of("U8").is_err());
    }

    #[test]
    fn a_double_is_stored_as_it_was_passed() {
        let side = |stored: &str, ty: &str| {
            let mut c = c_side(&def(&C, "M Unit", C_BODY)).expect("a setter");
            c.stored = (stored.to_owned(), ty.to_owned());
            stored_ok(&c)
        };
        assert!(side("v", "F64"));
        assert!(!side("(v + 1)", "F64"));
        assert!(side("(v + 1)", "I64"));
        assert!(!side("v", "U8"));
    }

    fn stored_ok(c: &CSide) -> bool {
        stored(c).is_ok()
    }
}
