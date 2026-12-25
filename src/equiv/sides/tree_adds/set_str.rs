//! The goal of a function that adds an element to the map of a tagged
//! tree's node and makes it a copy of a C string ([`tree_set_str`]): the
//! adder it calls and what the theorem's file imports.

use std::collections::BTreeSet;

use super::super::modules::OR_NULL_MODULE;
use super::super::trees::TREE_LIBRARY;
use super::super::{Def, HOST_MODULE, LOCALS_MODULE, Reached, Row, Sides, sha256};
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::tree::Tree;
use crate::equiv::{
    opened, tree_key_add, tree_make, tree_map_add, tree_own, tree_set, tree_set_str,
};

impl Sides {
    /// The goal of `c_def` and `r_def` when the C side adds an element to
    /// the map of a node of the tree `t` and makes it a copy of a C
    /// string, and the port sets the element at the index its adder
    /// returned to the string's bytes ([`tree_set_str`]); or why the
    /// template does not take them.
    pub(in crate::equiv::sides) fn set_str_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let c = tree_set_str::c_side(c_def)?;
        let r = tree_set_str::r_side(r_def)?;
        let (c_add, add) = self.key_adder_of(c_def)?;
        let (ctor, ctor_tag) = Self::added_ctor(&add, t)?;
        let names = tree_set_str::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            root: self.project.r_root.clone(),
            c,
            r,
            statics: self.project.statics_init(),
            ctor,
            ctor_tag,
            c_add: c_add.name.clone(),
            add: add.name.clone(),
            r_add: add.rust.clone(),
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
            tree_own::MODULE,
            tree_map_add::GROW_MODULE,
            tree_own::MAP_MODULE,
            tree_map_add::MODULE,
            tree_key_add::MODULE,
            tree_key_add::VIEW_MODULE,
            tree_set::MODULE,
            tree_set_str::MODULE,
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
            text: tree_set_str::statement(thm, t, &names)?,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_set_str::script(t, &names, &haves)?),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_set_str::SHAPE.to_owned());
        row.preconditions = tree_set_str::preconditions(t, &names);
        Ok((goal, reach))
    }
}
