//! The goal of a function that adds an element to the map of a tagged
//! tree's node and stores a scalar in it ([`tree_set`]): the adder it
//! calls, the port's maker the adder's theorem names, and what the
//! theorem's file imports.

use std::collections::BTreeSet;

use super::super::modules::OR_NULL_MODULE;
use super::super::trees::TREE_LIBRARY;
use super::super::{Def, HOST_MODULE, LOCALS_MODULE, Reached, Row, Sides, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::tree::Tree;
use crate::equiv::{
    opened, tree_key_add, tree_make, tree_map_add, tree_own, tree_set, tree_set_bstr, tree_set_str,
};

impl Sides {
    /// The adder `c_def` calls with a C string key: its C definition, its
    /// theorem and the port's adder; or why there is none.
    pub(super) fn key_adder_of(&self, c_def: &Def) -> Result<(&Def, calls::Summary), String> {
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .filter(|d| tree_key_add::params(d).is_ok())
            .filter_map(|d| Some((d, self.summary(&d.name, false)?)))
            .find(|(_, s)| s.statement.contains(tree_key_add::ADDED))
            .ok_or_else(|| {
                "the C side calls no adder to a tagged tree's map that has a theorem".to_owned()
            })
    }

    /// The constructor the adder's theorem `add` says the port returns,
    /// and its tag in the tree `t`.
    pub(super) fn added_ctor(add: &calls::Summary, t: &Tree) -> Result<(String, i128), String> {
        let ctor = add
            .statement
            .split_once("y.2 = .")
            .and_then(|(_, s)| s.split_whitespace().next())
            .ok_or("the adder's theorem names no constructor of the tree it returns")?
            .to_owned();
        let tag = t
            .variants
            .iter()
            .find(|v| v.name == ctor)
            .map(|v| v.tag)
            .ok_or("the adder's theorem names no constructor of the tree")?;
        Ok((ctor, tag))
    }

    /// The port's maker of a node that the adder's theorem `add` names,
    /// with the functions it calls, by full name; or why there is none.
    fn makers_of(&self, add: &calls::Summary, t: &Tree) -> Result<Vec<String>, String> {
        let root = &self.project.r_root;
        let made = format!("(open {root} in ");
        let maker = add
            .statement
            .split_once(&made)
            .and_then(|(_, s)| s.split_whitespace().next())
            .map(|short| format!("{root}.{short}"))
            .ok_or("the adder's theorem names no maker of a node")?;
        let mut makers = vec![maker.clone()];
        makers.extend(
            Self::callees(&self.r_defs, &maker, root)
                .into_iter()
                .filter(|d| !d.axiom && !d.recursive())
                .map(|d| d.name.clone())
                .filter(|n| !t.consts.contains(n)),
        );
        Ok(makers)
    }

    /// The goal of `c_def` and `r_def` when the C side adds an element to
    /// the map of a node of the tree `t` and stores a scalar through its
    /// address, and the port sets the element at the index its adder
    /// returned ([`tree_set`]); or why the template does not take them.
    pub(in crate::equiv::sides) fn set_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        if !tree_own::fits(t) {
            return Err(
                "a setter of a map's element of a tagged tree of another layout than the \
                 library's (`Equiv/TreeMap.lean`)"
                    .to_owned(),
            );
        }
        if tree_set_str::c_side(c_def).is_ok() {
            return self.set_str_goal(thm, c_def, r_def, t, reached, row);
        }
        if tree_set_bstr::c_side(c_def).is_ok() {
            return self.set_bstr_goal(thm, c_def, r_def, t, reached, row);
        }
        let c = tree_set::c_side(c_def)?;
        let r = tree_set::r_side(r_def)?;
        let (c_add, add) = self.key_adder_of(c_def)?;
        let root = self.project.r_root.clone();
        let (ctor, ctor_tag) = Self::added_ctor(&add, t)?;
        let maker = self.makers_of(&add, t)?;
        let names = tree_set::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            root,
            c,
            r,
            statics: self.project.statics_init(),
            ctor,
            ctor_tag,
            c_add: c_add.name.clone(),
            add: add.name.clone(),
            r_add: add.rust.clone(),
            maker,
        };
        let lake = &self.project.lake_dir;
        let read = |f: &str| crate::fsx::read_to_string(&lake.join(f)).unwrap_or_default();
        let module = self.trees_text().unwrap_or_default();
        let mut sources = sha256::hex(
            format!("{}\n{}\n{module}", reached.sources, read(TREE_LIBRARY.1)).as_bytes(),
        );
        let mut imports = BTreeSet::new();
        for m in [
            OR_NULL_MODULE,
            HOST_MODULE,
            LOCALS_MODULE,
            opened::MODULE,
            tree_make::MODULE,
            tree_make::APART,
            tree_make::OWNED,
            tree_own::MODULE,
            tree_map_add::GROW_MODULE,
            tree_own::MAP_MODULE,
            tree_map_add::MODULE,
            tree_key_add::MODULE,
            tree_key_add::VIEW_MODULE,
            tree_set::MODULE,
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        let reach_c: Vec<String> = reached.c.iter().cloned().collect();
        self.add_asserts(&reach_c, &mut imports, &mut sources);
        imports.extend(add.imports.iter().cloned());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let passed = [
            (names.c.dst.clone(), Passed::Struct),
            (names.c.key.clone(), Passed::CStr),
        ];
        let haves = add.have(&passed);
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_set::statement(thm, t, &names)?,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_set::script(t, &names, &haves)?),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_set::SHAPE.to_owned());
        row.preconditions = tree_set::preconditions(t, &names);
        Ok((goal, reach))
    }
}
