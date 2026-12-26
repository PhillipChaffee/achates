//! The theorems of functions that compare two tagged trees ([`tree`]):
//! which Rust enums the selection's C trees are related to, the module of
//! their relations, and the goals of a comparison pair
//! ([`tree_eq`]).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use anyhow::Result;

use super::modules::OR_NULL_MODULE;
use super::{Def, Reached, Row, Sides, lean, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape;
use crate::equiv::tree::{self, CTree, Payload, Tree};
use crate::equiv::tree_eq::{self, Names, Side};
use crate::equiv::tree_get;
use crate::equiv::{opened, tree_key_add, tree_make, tree_own, tree_read};

/// The library module the relations and proofs of trees use, and its file
/// in the Lake directory.
pub(super) const TREE_LIBRARY: (&str, &str) = ("Equiv.Tree", "Equiv/Tree.lean");

/// The shape of a comparison's theorem, for the report.
const SHAPE: &str = "tagged tree arguments, truth value result";

/// What the theorems of a comparison assume of the trees, in words.
const PRECONDITION: &str = "both trees are related to depth some `d` (`Equiv.Tree.Holds`), \
    and hold no `double` (the C model compares doubles as Lean `Float`s, which no proof can \
    evaluate) and no byte array (the C reads a byte array's size and data through the \
    address of the node's union, which holds a pointer to them, not them)";

/// What the value comparison's theorem assumes of its `format`, in words.
const FORMAT: &str = "`format` is the tag that names a whole node, or the tag both trees have";

/// The shape of a lookup's theorem, for the report.
const LOOKUP_SHAPE: &str =
    "tagged tree and key arguments, a node of the tree or NULL as the result";

/// What the theorem of a lookup assumes of the tree, in words.
const LOOKUP_PRECONDITION: &str = "the tree is related to depth some `d` \
    (`Equiv.Tree.Holds`), with a property `P` of every node, which the node found has too";

/// What a lookup takes its key as.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Key {
    /// A `struct bstr`, by value.
    Bstr,
    /// A C string, which the C side makes a `struct bstr` of first.
    CStr,
}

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
                let arg = shape::TreeArg {
                    rel: format!("{}.{}", self.project.namespace(), t.rel()),
                    rust: t.rust.clone(),
                };
                self.structs.trees.insert(rt, arg);
                self.trees.push(t);
            }
        }
    }

    /// The module of the trees' relations, if there are any.
    pub(super) fn trees_text(&self) -> Option<String> {
        if self.trees.is_empty() {
            return None;
        }
        let mut imports = vec![
            TREE_LIBRARY.0.to_owned(),
            self.project.rust_library().to_owned(),
        ];
        if self.trees.iter().any(tree_own::fits) {
            imports.push(tree_own::MODULE.0.to_owned());
            imports.push(tree_own::MAP_MODULE.0.to_owned());
            imports.push(tree_own::KEPT_MODULE.0.to_owned());
        }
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
    pub(super) fn callees<'a>(
        defs: &'a BTreeMap<String, Def>,
        name: &str,
        root: &str,
    ) -> Vec<&'a Def> {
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
            [a, "Slice Std.U8"]
                if *a == rust_ty && r_def.ret == format!("Result (Option {rust_ty})") =>
            {
                return self.lookup_goal(thm, c_def, r_def, t, reached, row);
            }
            [a, "Std.I32", b]
                if *a == rust_ty
                    && *b == format!("Option {rust_ty}")
                    && r_def.ret == format!("Result {rust_ty}") =>
            {
                return self.make_goal(thm, c_def, r_def, t, reached, row);
            }
            [a, "Std.I32"]
                if *a == rust_ty && r_def.ret == format!("Result (Std.Usize × {rust_ty})") =>
            {
                return self.add_goal(thm, c_def, r_def, t, reached, row);
            }
            [a, "Slice Std.U8", "Std.I32"]
                if *a == rust_ty && r_def.ret == format!("Result (Std.Usize × {rust_ty})") =>
            {
                return if tree_key_add::params(c_def).is_ok() {
                    self.key_add_goal(thm, c_def, r_def, t, reached, row)
                } else {
                    self.map_add_goal(thm, c_def, r_def, t, reached, row)
                };
            }
            [a, "Slice Std.U8", _] if *a == rust_ty && r_def.ret == format!("Result {rust_ty}") => {
                return self.set_goal(thm, c_def, r_def, t, reached, row);
            }
            _ if tree_read::reads(r_def, rust_ty) => {
                return self.read_goal(thm, c_def, r_def, t, reached, row);
            }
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

impl Sides {
    /// The goal of `c_def` and `r_def` when the C side writes one node of
    /// the tree `t` through a pointer, with the tag it is given, under a
    /// parent node, and the port returns the node ([`tree_make`]); or why
    /// the template does not take the C side's parameters.
    fn make_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let (dst, format, parent) = tree_make::params(c_def)?;
        let (c_root, r_root) = (&self.project.c_root, &self.project.r_root);
        let mut unfold: Vec<String> = Self::callees(&self.r_defs, &r_def.name, r_root)
            .into_iter()
            .chain(Self::callees(&self.c_defs, &c_def.name, c_root))
            .map(|d| d.name.clone())
            .collect();
        unfold.extend(t.consts.iter().cloned());
        let names = tree_make::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            unfold,
            dst,
            format,
            parent,
            statics: self.project.statics_init(),
        };
        let lake = &self.project.lake_dir;
        let read = |f: &str| crate::fsx::read_to_string(&lake.join(f)).unwrap_or_default();
        let module = self.trees_text().unwrap_or_default();
        let mut sources = sha256::hex(
            format!("{}\n{}\n{module}", reached.sources, read(TREE_LIBRARY.1)).as_bytes(),
        );
        let mut imports = std::collections::BTreeSet::new();
        for m in [
            OR_NULL_MODULE,
            super::HOST_MODULE,
            super::LOCALS_MODULE,
            opened::MODULE,
            tree_make::MODULE,
            tree_make::APART,
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        if tree_own::fits(t) {
            self.add_module(tree_make::OWNED, &mut imports, &mut sources);
        }
        self.add_asserts(
            std::slice::from_ref(&c_def.name),
            &mut imports,
            &mut sources,
        );
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_make::statement(thm, t, &names),
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_make::script(t, &names)),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_make::SHAPE.to_owned());
        row.preconditions = tree_make::preconditions(t, &names);
        Ok((goal, reach))
    }

    /// The Rust lookups `r_def` calls: functions of a tree `rust_ty` and
    /// a slice that return an `Option` of the tree.
    fn rust_lookups<'a>(&'a self, r_def: &Def, rust_ty: &str) -> Vec<&'a Def> {
        let root = self.project.r_root.as_str();
        Self::callees(&self.r_defs, &r_def.name, root)
            .into_iter()
            .filter(|d| {
                d.name != r_def.name
                    && matches!(d.params.as_slice(), [(_, a), (_, b)] if a == rust_ty && b == "Slice Std.U8")
                    && d.ret == format!("Result (Option {rust_ty})")
            })
            .collect()
    }

    /// The theorem of the C callee `c_name` of a lookup whose C side
    /// takes the layout's answers when `adjacency`, with the script's
    /// `have` of it; or why it has none.
    fn lookup_callee(&self, c_name: &str, adjacency: bool) -> Result<calls::Summary, String> {
        self.summary(c_name, adjacency)
            .ok_or_else(|| format!("the C callee `{c_name}` has no theorem to use as a step"))
    }

    /// The names of the lookup by a `struct bstr` `c_def` and `r_def` in
    /// the tree `t`, and the theorem of its comparison of keys; or why
    /// they are no such lookup.
    fn lookup_names(
        &self,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
    ) -> Result<(tree_get::Names, calls::Summary), String> {
        let root = format!("{}.", self.project.r_root);
        let r_loop = format!("{}_loop", r_def.name);
        let loop_def = self
            .r_defs
            .get(&r_loop)
            .ok_or_else(|| format!("no loop `{r_loop}` of the lookup"))?;
        let short = r_loop.strip_prefix(&root).unwrap_or(&r_loop);
        let ctor = lookup_ctor(&r_def.body, short)?;
        let list = t.list.as_ref().filter(|l| l.keys.is_some());
        if list.is_none()
            || !t
                .variants
                .iter()
                .any(|v| v.name == ctor && v.payload == Payload::List)
        {
            return Err(format!(
                "the lookup loops over `{ctor}`, which is no list of the tree with keys"
            ));
        }
        let called = calls::callees(c_def, &self.c_defs);
        let [c_eq] = called.as_slice() else {
            return Err("the C lookup calls other than one comparison of keys".to_owned());
        };
        let adjacency = c_def.text.contains("[Adjacency]");
        let eq = self.lookup_callee(c_eq, adjacency)?;
        let compares = eq
            .statement
            .starts_with("Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ y = r)")
            && eq.binders.matches("Equiv.IsBstr m ").count() == 1
            && eq.binders.matches("Equiv.IsCStr m ").count() == 1;
        let r_eq_short = eq.rust.strip_prefix(&root).unwrap_or(&eq.rust);
        let r_key = loop_def.params.first().map_or("", |(n, _)| n.as_str());
        if !compares || !loop_def.body.contains(&format!("{r_eq_short} {r_key} ")) {
            return Err(format!(
                "the theorem of `{}` compares no `struct bstr` with a C string as the loop does",
                eq.name
            ));
        }
        let names = tree_get::Names {
            ns: self.project.namespace(),
            c_get: c_def.name.clone(),
            r_get: r_def.name.clone(),
            r_loop,
            c_eq: c_eq.clone(),
            r_eq: eq.rust.clone(),
            eq: eq.name.clone(),
            ctor,
        };
        Ok((names, eq))
    }

    /// The lookup by a C string `c_def` and `r_def`, which make a `struct
    /// bstr` of the key and look up by it: the names of that lookup, the
    /// theorems of the maker and of the comparison of keys, and the
    /// maker's names; or why the template does not take them.
    fn lookup_by_cstr(
        &self,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
    ) -> Result<(tree_get::Names, Vec<calls::Summary>, tree_get::Make), String> {
        let root = format!("{}.", self.project.r_root);
        let rust_ty = t.rust.strip_prefix(&root).unwrap_or(&t.rust);
        let called = calls::callees(c_def, &self.c_defs);
        let [c_mk, c_get] = called.as_slice() else {
            return Err(
                "the C lookup by a C string calls other than a maker of a `struct bstr` \
                 and a lookup"
                    .to_owned(),
            );
        };
        let lookups = self.rust_lookups(r_def, rust_ty);
        let [r_get] = lookups.as_slice() else {
            return Err("the Rust lookup by a C string calls no one lookup".to_owned());
        };
        let c_get_def = self
            .c_defs
            .get(c_get)
            .ok_or_else(|| format!("no C definition `{c_get}`"))?;
        let (names, eq) = self.lookup_names(c_get_def, r_get, t)?;
        let mk = self.lookup_callee(c_mk, c_def.text.contains("[Adjacency]"))?;
        let r_mk_short = mk.rust.strip_prefix(&root).unwrap_or(&mk.rust);
        let makes = mk
            .statement
            .starts_with("Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ Equiv.IsBstr m' r y)")
            && mk.binders.matches("Equiv.IsCStr m ").count() == 1;
        let r_key = r_def.params.get(1).map_or("", |(n, _)| n.as_str());
        if !makes || !r_def.body.contains(&format!("{r_mk_short} {r_key}")) {
            return Err(format!(
                "the theorem of `{}` makes no `struct bstr` of a C string as the lookup needs",
                mk.name
            ));
        }
        let make = tree_get::Make {
            c_mk: c_mk.clone(),
            r_mk: mk.rust.clone(),
            mk: mk.name.clone(),
            c_wrap: c_def.name.clone(),
            r_wrap: r_def.name.clone(),
        };
        Ok((names, vec![mk, eq], make))
    }

    /// The goal of a lookup in the tree `t`: `c_def` and `r_def`, which
    /// take the tree and a key; or why the template does not take them.
    fn lookup_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let params: Vec<(&str, &str)> = c_def
            .params
            .iter()
            .filter(|(_, ty)| ty != "Nat")
            .map(|(n, ty)| (n.as_str(), ty.as_str()))
            .collect();
        let (src, key, kind) = match params.as_slice() {
            [(s, "Ptr"), (k, "Agg")] => (*s, *k, Key::Bstr),
            [(s, "Ptr"), (k, "Ptr")] => (*s, *k, Key::CStr),
            _ => {
                return Err(
                    "a lookup in a tagged tree by a key that is no `struct bstr` and no C string"
                        .to_owned(),
                );
            }
        };
        let (names, mut summaries, make) = match kind {
            Key::Bstr => {
                let (names, eq) = self.lookup_names(c_def, r_def, t)?;
                (names, vec![eq], None)
            }
            Key::CStr => {
                let (names, summaries, make) = self.lookup_by_cstr(c_def, r_def, t)?;
                (names, summaries, Some(make))
            }
        };
        let haves: String = summaries.iter().map(|s| s.have(&[])).collect();
        let text = lookup_statement(
            thm,
            c_def,
            r_def,
            t,
            &names.ns,
            (src, key),
            kind,
            row.adjacency,
        );
        let lake = &self.project.lake_dir;
        let read = |f: &str| crate::fsx::read_to_string(&lake.join(f)).unwrap_or_default();
        let library = read(TREE_LIBRARY.1);
        let or_null = read(OR_NULL_MODULE.1);
        let module = self.trees_text().unwrap_or_default();
        let sources =
            sha256::hex(format!("{}\n{library}\n{or_null}\n{module}", reached.sources).as_bytes());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut imports = vec![
            TREE_LIBRARY.0.to_owned(),
            self.project.trees_module(),
            OR_NULL_MODULE.0.to_owned(),
        ];
        for s in &mut summaries {
            for i in s.imports.drain(..) {
                if !imports.contains(&i) {
                    imports.push(i);
                }
            }
        }
        let script = tree_get::script(t, &names, thm, (src, key), make.as_ref(), &haves);
        let goal = Goal {
            name: thm.to_owned(),
            text,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(script),
            transport: None,
            imports,
            prelude: None,
            aux: Some(tree_get::aux(t, &names, thm)),
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(LOOKUP_SHAPE.to_owned());
        row.preconditions = vec![
            LOOKUP_PRECONDITION.to_owned(),
            match kind {
                Key::Bstr => format!(
                    "`{key}` (`struct bstr`) is a view of `s_{key}`: its start is an object \
                     pointer to live memory holding those bytes"
                ),
                Key::CStr => format!(
                    "`{key}` (`const char *`) points to live memory holding the bytes of \
                     `s_{key}` and then a NUL"
                ),
            },
        ];
        Ok((goal, reach))
    }
}

/// The constructor whose arm of the port's lookup, whose body is `body`,
/// starts the loop `r_loop` from 0; every other arm returns `none`. Or
/// why the lookup is not of that kind.
fn lookup_ctor(body: &str, r_loop: &str) -> Result<String, String> {
    let arms: Vec<&str> = body
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("| "))
        .collect();
    let mut found = None;
    for arm in &arms {
        let (pat, rhs) = arm
            .split_once(" => ")
            .ok_or_else(|| format!("an arm of the lookup without a result: `{arm}`"))?;
        if rhs.starts_with(&format!("{r_loop} ")) && rhs.ends_with(" 0#usize") {
            if found.is_some() {
                return Err("the lookup loops over more than one constructor".to_owned());
            }
            let ctor = pat
                .trim_start_matches("| ")
                .split_whitespace()
                .next()
                .and_then(|p| p.rsplit('.').next())
                .unwrap_or_default();
            found = Some(ctor.to_owned());
        } else if rhs != "ok none" {
            return Err(format!(
                "an arm of the lookup that finds something else: `{arm}`"
            ));
        }
    }
    found.ok_or_else(|| format!("no arm of the lookup starts `{r_loop}` from 0"))
}

/// The statement of the lookup `c_def` (C, whose tree and key are
/// `params`) and `r_def` in the tree `t`, the theorem `thm`, the
/// relations in `ns`, its key `kind`; with the layout's answers when
/// `adjacency`.
#[expect(
    clippy::too_many_arguments,
    reason = "the parts of one statement, which `lookup_goal` computed in turn"
)]
fn lookup_statement(
    thm: &str,
    c_def: &Def,
    r_def: &Def,
    t: &Tree,
    ns: &str,
    (src, key): (&str, &str),
    kind: Key,
    adjacency: bool,
) -> String {
    let rel = format!("{ns}.{}", t.rel());
    let inst = if adjacency {
        " [Achates.Adjacency]"
    } else {
        ""
    };
    let key_binders = match kind {
        Key::Bstr => format!(
            "({key} : Achates.Agg) (s_{key} : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_{key} : Equiv.IsBstr m {key} s_{key})"
        ),
        Key::CStr => format!(
            "({key} : Achates.Ptr) (s_{key} : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_{key} : Equiv.IsCStr m {key} s_{key})"
        ),
    };
    format!(
        "/-- `{c}` and `{r}`. Shape: {LOOKUP_SHAPE}. -/\n\
         theorem {thm}{inst} (m : Achates.Mem) (P : {ty} → Prop) ({src} : Achates.Ptr) \
         (v_{src} : {ty}) (h_{src} : Equiv.Tree.Holds ({rel} P) m {src} v_{src}) {key_binders} :\n    \
         Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ \
         Equiv.OrNull Equiv.IsNull (Equiv.Tree.Holds ({rel} P) m') r y)\n      \
         (fun fuel => {c} fuel {src} {key}) m\n      \
         ({r} v_{src} s_{key}) := by\n  TACTIC",
        c = c_def.name,
        r = r_def.name,
        ty = t.rust,
    )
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
            align: 8,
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

    #[test]
    fn a_lookup_loops_over_the_one_constructor_whose_arm_starts_its_loop() {
        let body = "  match src with\n  \
                    | node.MpvNode.None => ok none\n  \
                    | node.MpvNode.NodeArray _ => ok none\n  \
                    | node.MpvNode.NodeMap list => node.get_loop key list 0#usize\n  \
                    | node.MpvNode.ByteArray _ => ok none\n";
        assert_eq!(lookup_ctor(body, "node.get_loop"), Ok("NodeMap".to_owned()));
        let other = body.replace("NodeArray _ => ok none", "NodeArray l => ok (some x)");
        assert!(
            lookup_ctor(&other, "node.get_loop").is_err_and(|e| e.contains("finds something else"))
        );
        let twice = body.replace(
            "NodeArray _ => ok none",
            "NodeArray l => node.get_loop key l 0#usize",
        );
        assert!(lookup_ctor(&twice, "node.get_loop").is_err_and(|e| e.contains("more than one")));
        let late = body.replace("list 0#usize", "list 1#usize");
        assert!(lookup_ctor(&late, "node.get_loop").is_err());
        assert!(lookup_ctor(body, "node.other_loop").is_err());
    }

    #[test]
    fn a_lookup_states_a_null_result_or_a_node_with_the_trees_property() {
        let t = Tree {
            tag: "n".to_owned(),
            rust: "R.T".to_owned(),
            size: 16,
            align: 8,
            kind_at: 8,
            kind_ty: "U32".to_owned(),
            variants: vec![],
            list: None::<List>,
            whole: None,
            consts: vec![],
        };
        let c = def(
            "C.get",
            &[("fuel", "Nat"), ("src", "Ptr"), ("key", "Agg")],
            "M Ptr",
            "",
        );
        let r = def(
            "R.get",
            &[("src", "T"), ("key", "Slice Std.U8")],
            "Result (Option T)",
            "",
        );
        let text = lookup_statement("get", &c, &r, &t, "NS", ("src", "key"), Key::Bstr, true);
        for part in [
            "theorem get [Achates.Adjacency] (m : Achates.Mem) (P : R.T → Prop) (src : Achates.Ptr) \
             (v_src : R.T) (h_src : Equiv.Tree.Holds (NS.Rel_n P) m src v_src) \
             (key : Achates.Agg) (s_key : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_key : Equiv.IsBstr m key s_key) :",
            "Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ \
             Equiv.OrNull Equiv.IsNull (Equiv.Tree.Holds (NS.Rel_n P) m') r y)",
            "(fun fuel => C.get fuel src key) m",
            "(R.get v_src s_key) := by\n  TACTIC",
        ] {
            assert!(text.contains(part), "{part}\n{text}");
        }
        let text = lookup_statement("get", &c, &r, &t, "NS", ("src", "name"), Key::CStr, false);
        assert!(text.contains("theorem get (m : Achates.Mem)"), "{text}");
        assert!(
            text.contains(
                "(name : Achates.Ptr) (s_name : Aeneas.Std.Slice Aeneas.Std.U8) \
                           (h_name : Equiv.IsCStr m name s_name)"
            ),
            "{text}"
        );
    }
}
