//! The theorems of functions that compare two tagged trees ([`tree`]):
//! which Rust enums the selection's C trees are related to, the module of
//! their relations, and the goals of a comparison pair
//! ([`tree_eq`]).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::Result;

use super::{Def, Reached, Row, Sides, lean, sha256};
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree::{self, CTree, Payload, Tree};
use crate::equiv::tree_eq::{self, Names, Side};

/// The library module the relations and proofs of trees use, and its file
/// in the Lake directory.
const TREE_LIBRARY: (&str, &str) = ("Equiv.Tree", "Equiv/Tree.lean");

/// The shape of a comparison's theorem, for the report.
const SHAPE: &str = "tagged tree arguments, truth value result";

/// What the theorems of a comparison assume of the trees, in words.
const PRECONDITION: &str = "both trees are related to depth some `d` (`Equiv.Tree.Holds`), \
    and hold no `double` (the C model compares doubles as Lean `Float`s, which no proof can \
    evaluate) and no byte array (the C reads a byte array's size and data through the \
    address of the node's union, which holds a pointer to them, not them)";

/// What the value comparison's theorem assumes of its `format`, in words.
const FORMAT: &str = "`format` is the tag that names a whole node, or the tag both trees have";

impl Sides {
    /// Relates the C trees `trees` to the Rust enums the paired functions
    /// take where the C side takes a pointer to them, from the Aeneas file
    /// `text`.
    pub(super) fn add_trees(&mut self, trees: &BTreeMap<String, CTree>, text: &str) {
        let mut wanted = BTreeMap::new();
        for e in self.emitted.values() {
            let Some((file, function, rust)) = self.names_of(e) else {
                continue;
            };
            let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
            let (Some(proto), Some(r_def)) =
                (self.protos.get(&(base, function)), self.r_defs.get(&rust))
            else {
                continue;
            };
            for (ir, (_, rt)) in proto.params.iter().zip(&r_def.params) {
                let tag = crate::equiv::structs::pointee_tag(ir);
                if let Some(c) = tag.and_then(|t| trees.get(t)) {
                    wanted.entry(rt.clone()).or_insert(c);
                }
            }
        }
        let root = self.project.r_root.clone();
        for (rt, c) in wanted {
            if let Ok(t) = tree::derive(c, &rt, text, &root, &self.r_defs) {
                self.trees.push(t);
            }
        }
    }

    /// The module of the trees' relations, if there are any.
    fn trees_text(&self) -> Option<String> {
        if self.trees.is_empty() {
            return None;
        }
        let imports = [
            TREE_LIBRARY.0.to_owned(),
            self.project.rust_library().to_owned(),
        ];
        Some(tree::module(
            &imports,
            &self.project.namespace(),
            &self.trees,
        ))
    }

    /// Writes the module of the trees' relations, or removes one a run
    /// before wrote when there are none now.
    pub(in crate::equiv) fn write_trees(&self) -> Result<()> {
        let file = self.project.trees_file();
        match self.trees_text() {
            Some(text) => {
                if let Some(dir) = file.parent() {
                    std::fs::create_dir_all(dir)?;
                }
                std::fs::write(&file, text)?;
            }
            None if file.exists() => std::fs::remove_file(&file)?,
            None => {}
        }
        Ok(())
    }

    /// The tree the Rust type `rt` is, if one is related to it.
    fn tree_of(&self, rt: &str) -> Option<&Tree> {
        let full = format!("{}.{rt}", self.project.r_root);
        self.trees.iter().find(|t| t.rust == full)
    }

    /// The direct callees of `name` among `defs`.
    fn callees<'a>(defs: &'a BTreeMap<String, Def>, name: &str, root: &str) -> Vec<&'a Def> {
        lean::reach_until(defs, name, &[root], &|_| true)
            .into_iter()
            .filter(|n| n != name)
            .filter_map(|n| defs.get(&n))
            .collect()
    }

    /// The names of the comparison pair `c_def` (C) and `r_def` (Rust) are
    /// one side of, of the tree `t`; or why they are no such pair.
    fn tree_names(&self, c_def: &Def, r_def: &Def, t: &Tree, side: Side) -> Result<Names, String> {
        let root = self.project.r_root.as_str();
        let ptrs = |d: &Def, n: usize| {
            let p: Vec<&str> = d
                .params
                .iter()
                .filter(|(_, ty)| ty != "Nat")
                .map(|(_, ty)| ty.as_str())
                .collect();
            p.len() == n && p.iter().take(2).all(|ty| *ty == "Ptr") && d.ret == "M Bool"
        };
        let rust_ty = t.rust.strip_prefix(&format!("{root}.")).unwrap_or(&t.rust);
        let trees = |d: &Def, n: usize| {
            d.params.len() == n
                && d.params.iter().take(2).all(|(_, ty)| ty == rust_ty)
                && d.ret == "Result Bool"
        };
        let other = match side {
            Side::Node => 3,
            Side::Value => 2,
        };
        let c_other = Self::callees(&self.c_defs, &c_def.name, "")
            .into_iter()
            .find(|d| ptrs(d, other))
            .ok_or("the C side calls no comparison of the other kind")?;
        let r_other = Self::callees(&self.r_defs, &r_def.name, root)
            .into_iter()
            .find(|d| trees(d, other))
            .ok_or("the Rust side calls no comparison of the other kind")?;
        let (c_node, c_value, r_node, r_value) = match side {
            Side::Node => (c_def, c_other, r_def, r_other),
            Side::Value => (c_other, c_def, r_other, r_def),
        };
        let list_ty = t.list.as_ref().map(|l| l.rust.as_str()).unwrap_or_default();
        let list_ty = list_ty.strip_prefix(&format!("{root}.")).unwrap_or(list_ty);
        let r_lists = Self::callees(&self.r_defs, &r_value.name, root)
            .into_iter()
            .find(|d| d.params.len() >= 2 && d.params.iter().take(2).all(|(_, ty)| ty == list_ty))
            .ok_or("the Rust value comparison calls no list comparison")?;
        let r_loop = format!("{}_loop", r_lists.name);
        if !self.r_defs.contains_key(&r_loop) {
            return Err(format!("no loop `{r_loop}` of the list comparison"));
        }
        let r_format = Self::callees(&self.r_defs, &r_node.name, root)
            .into_iter()
            .find(|d| d.params.len() == 1 && d.ret == "Result Std.I32")
            .ok_or("the Rust node comparison takes no tag of a node")?;
        let short = r_lists.name.rsplit('.').next().unwrap_or(&r_lists.name);
        let keyed = t
            .variants
            .iter()
            .filter(|v| v.payload == Payload::List)
            .map(|v| Ok((v.name.clone(), keyed(&r_value.body, &v.constant, short)?)))
            .collect::<Result<Vec<_>, String>>()?;
        Ok(Names {
            ns: self.project.namespace(),
            c_node: c_node.name.clone(),
            c_value: c_value.name.clone(),
            r_node: r_node.name.clone(),
            r_value: r_value.name.clone(),
            r_lists: r_lists.name.clone(),
            r_loop,
            r_format: r_format.name.clone(),
            keyed,
        })
    }

    /// The row and goal of a pair the other templates refused for `why`:
    /// the goal of a tree comparison when [`Self::tree_goal`] makes one,
    /// else the row left without a template.
    pub(super) fn tree_pair(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        reached: &Reached,
        mut row: Row,
        why: String,
    ) -> (Row, Option<(Goal, Reach)>) {
        match self.tree_goal(thm, c_def, r_def, reached, &mut row, why) {
            Ok(goal) => (row, Some(goal)),
            Err(why) => {
                row.status = format!("no template yet: {why}");
                (row, None)
            }
        }
    }

    /// The goal of `c_def` and `r_def` when they are one side of a tree
    /// comparison, or why they have none: `why`, the reason the other
    /// templates gave, unless it is the tree argument.
    fn tree_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        reached: &Reached,
        row: &mut Row,
        why: String,
    ) -> Result<(Goal, Reach), String> {
        let Some(t) = r_def.params.iter().find_map(|(_, rt)| self.tree_of(rt)) else {
            return Err(why);
        };
        let root = format!("{}.", self.project.r_root);
        let rust_ty = t.rust.strip_prefix(&root).unwrap_or(&t.rust);
        let tys: Vec<&str> = r_def.params.iter().map(|(_, ty)| ty.as_str()).collect();
        let side = match tys.as_slice() {
            [a, b] if *a == rust_ty && *b == rust_ty => Side::Node,
            [a, b, "Std.I32"] if *a == rust_ty && *b == rust_ty => Side::Value,
            _ if why.contains(&format!("↔ `{rust_ty}`")) => {
                return Err(format!(
                    "a tagged tree argument (`{}`), which only the comparison template takes",
                    t.rel()
                ));
            }
            _ => return Err(why),
        };
        if r_def.ret != "Result Bool" {
            return Err("a comparison of tagged trees gives no truth value".to_owned());
        }
        self.tree_goal_of(thm, c_def, r_def, t, side, reached, row)
    }

    /// [`Self::tree_goal`] of the tree `t` and the comparison `side`.
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of one pair, which `pair` computed in turn"
    )]
    fn tree_goal_of(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        side: Side,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let names = self.tree_names(c_def, r_def, t, side)?;
        if side == Side::Value && t.whole.is_none() {
            return Err("no tag of the tree's enum names a whole node".to_owned());
        }
        let c_params: Vec<&str> = c_def
            .params
            .iter()
            .filter(|(_, ty)| ty != "Nat")
            .map(|(n, _)| n.as_str())
            .collect();
        let text = statement(thm, c_def, r_def, t, &names.ns, &c_params);
        let lake = &self.project.lake_dir;
        let library = crate::fsx::read_to_string(&lake.join(TREE_LIBRARY.1)).unwrap_or_default();
        let module = self.trees_text().unwrap_or_default();
        let sources = sha256::hex(format!("{}\n{library}\n{module}", reached.sources).as_bytes());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let goal = Goal {
            name: thm.to_owned(),
            text,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_eq::script(t, &names, thm, side)),
            transport: None,
            imports: vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()],
            prelude: None,
            aux: Some(tree_eq::aux(t, &names, thm)),
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(SHAPE.to_owned());
        row.preconditions = vec![PRECONDITION.to_owned()];
        if side == Side::Value {
            row.preconditions.push(FORMAT.to_owned());
        }
        Ok((goal, reach))
    }
}

/// Whether the Rust value comparison, whose body is `body`, compares the
/// keys of the lists of the tag `constant`: the list comparison `lists`
/// the arm that checks that tag calls is given `true`.
fn keyed(body: &str, constant: &str, lists: &str) -> Result<bool, String> {
    let at = body
        .find(&format!(".{constant})"))
        .ok_or_else(|| format!("no arm of the value comparison checks `{constant}`"))?;
    let call = body
        .get(at..)
        .and_then(|rest| rest.lines().find(|l| l.contains(&format!(".{lists} "))))
        .ok_or_else(|| format!("the arm of `{constant}` calls no `{lists}`"))?;
    match call.split_whitespace().last() {
        Some("true") => Ok(true),
        Some("false") => Ok(false),
        _ => Err(format!(
            "the arm of `{constant}` gives `{lists}` no literal"
        )),
    }
}

/// The statement of the comparison `c_def` (C, whose parameters past the
/// fuel are `params`) and `r_def` of the tree `t`, the theorem `thm`, the
/// relations in `ns`.
fn statement(thm: &str, c_def: &Def, r_def: &Def, t: &Tree, ns: &str, params: &[&str]) -> String {
    let holds = format!("Equiv.Tree.Holds ({ns}.{} {ns}.{})", t.rel(), t.cmp());
    let mut binders = String::from("(m : Achates.Mem)");
    let mut c_args = String::new();
    let mut r_args = String::new();
    for p in params.iter().take(2) {
        let _ = write!(
            binders,
            " ({p} : Achates.Ptr) (v_{p} : {}) (h_{p} : {holds} m {p} v_{p})",
            t.rust
        );
        let _ = write!(c_args, " {p}");
        let _ = write!(r_args, " v_{p}");
    }
    if let (Some(f), Some((a, b))) = (params.get(2), params.first().zip(params.get(1))) {
        let whole = t.whole.as_ref().map_or(0, |w| w.1);
        let tag = format!("{ns}.{}", t.tag_fn());
        let _ = write!(
            binders,
            " ({f} : Achates.I32) (h_{f} : {f}.toInt = {whole} ∨ \
             ({f}.toInt = {tag} v_{a} ∧ {f}.toInt = {tag} v_{b}))"
        );
        let _ = write!(c_args, " {f}");
        let _ = write!(r_args, " (Equiv.i32 {f})");
    }
    format!(
        "/-- `{}` and `{}`. Shape: {SHAPE}. -/\n\
         theorem {thm} {binders} :\n    \
         Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = r)\n      \
         (fun fuel => {} fuel{c_args}) m\n      \
         ({}{r_args}) := by\n  TACTIC",
        c_def.name, r_def.name, c_def.name, r_def.name
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::equiv::tree::{List, Variant};

    fn def(name: &str, params: &[(&str, &str)], ret: &str, body: &str) -> Def {
        Def {
            name: name.to_owned(),
            params: params
                .iter()
                .map(|(a, b)| ((*a).to_owned(), (*b).to_owned()))
                .collect(),
            ret: ret.to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        }
    }

    #[test]
    fn the_arm_of_a_tag_says_whether_the_keys_are_compared() {
        let body = "  massert (format = node.MPV_FORMAT_NODE_ARRAY)\n  \
                    else node.equal_lists l_a l_b false\n  \
                    massert (format = node.MPV_FORMAT_NODE_MAP)\n  \
                    else node.equal_lists l_a l_b true\n  \
                    massert (format = node.MPV_FORMAT_X)\n  \
                    else node.equal_lists l_a l_b n\n";
        assert_eq!(
            keyed(body, "MPV_FORMAT_NODE_ARRAY", "equal_lists"),
            Ok(false)
        );
        assert_eq!(keyed(body, "MPV_FORMAT_NODE_MAP", "equal_lists"), Ok(true));
        assert!(keyed(body, "MPV_FORMAT_X", "equal_lists").is_err());
        assert!(keyed(body, "MPV_FORMAT_NODE_MAP", "other").is_err());
        assert!(keyed(body, "MPV_FORMAT_Y", "equal_lists").is_err());
    }

    #[test]
    fn the_value_comparison_takes_its_tag_as_the_whole_node_or_the_trees_tag() {
        let t = Tree {
            tag: "n".to_owned(),
            rust: "R.T".to_owned(),
            size: 16,
            kind_at: 8,
            kind_ty: "U32".to_owned(),
            variants: vec![Variant {
                name: "A".to_owned(),
                constant: "K_A".to_owned(),
                tag: 0,
                payload: Payload::Unit,
            }],
            list: None::<List>,
            whole: Some(("K_N".to_owned(), 6)),
            consts: vec![],
        };
        let c = def(
            "C.eq",
            &[("fuel", "Nat"), ("a", "Ptr"), ("b", "Ptr"), ("f", "I32")],
            "M Bool",
            "",
        );
        let r = def(
            "R.eq",
            &[("a", "T"), ("b", "T"), ("f", "Std.I32")],
            "Result Bool",
            "",
        );
        let text = statement("eq", &c, &r, &t, "NS", &["a", "b", "f"]);
        for part in [
            "theorem eq (m : Achates.Mem) (a : Achates.Ptr) (v_a : R.T) \
             (h_a : Equiv.Tree.Holds (NS.Rel_n NS.Cmp_n) m a v_a)",
            "(f : Achates.I32) (h_f : f.toInt = 6 ∨ (f.toInt = NS.Tag_n v_a ∧ f.toInt = NS.Tag_n v_b))",
            "(fun fuel => C.eq fuel a b f) m",
            "(R.eq v_a v_b (Equiv.i32 f)) := by\n  TACTIC",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
    }
}
