//! The goal of a function that adds an element to the map of a tagged
//! tree's node and makes it a copy of a C string ([`tree_set_str`]): the
//! adder it calls and what the theorem's file imports.

use std::collections::BTreeSet;

use super::super::modules::OR_NULL_MODULE;
use super::super::trees::TREE_LIBRARY;
use super::super::{Def, HOST_MODULE, LOCALS_MODULE, Reached, Row, Sides, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree::Tree;
use crate::equiv::{
    opened, tree_key_add, tree_make, tree_map_add, tree_own, tree_set, tree_set_str,
};

/// What a template of a setter to a string says of one pair.
pub(super) struct Stated {
    /// The theorem's text and its proof.
    pub(super) text: String,
    pub(super) script: String,
    /// The shape and the hypotheses, for the report.
    pub(super) shape: &'static str,
    pub(super) preconditions: Vec<String>,
    /// The library module of the template, beside those of a setter to a
    /// C string, and what the theorems the script takes import.
    pub(super) module: Option<(&'static str, &'static str)>,
    pub(super) imports: BTreeSet<String>,
}

impl Sides {
    /// The names of one pair of a setter to a string, whose sides are `c`
    /// and `r`, with the theorem of the adder it calls; or why there is no
    /// such adder.
    pub(super) fn string_setter(
        &self,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        c: tree_set_str::CSide,
        r: tree_set_str::RSide,
    ) -> Result<(tree_set_str::Names, calls::Summary), String> {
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
        Ok((names, add))
    }

    /// The goal of a setter to a string that a template stated.
    pub(super) fn string_setter_goal(
        &self,
        thm: &str,
        (c_def, r_def): (&Def, &Def),
        reached: &Reached,
        stated: Stated,
        row: &mut Row,
    ) -> (Goal, Reach) {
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
            tree_set_str::MODULE,
        ]
        .into_iter()
        .chain(stated.module)
        {
            self.add_module(m, &mut imports, &mut sources);
        }
        let reach_c: Vec<String> = reached.c.iter().cloned().collect();
        self.add_asserts(&reach_c, &mut imports, &mut sources);
        imports.extend(stated.imports);
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let goal = Goal {
            name: thm.to_owned(),
            text: stated.text,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(stated.script),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(stated.shape.to_owned());
        row.preconditions = stated.preconditions;
        (goal, reach)
    }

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
        let (names, add) = self.string_setter(c_def, r_def, t, c, r)?;
        let haves = add.have(&tree_set_str::passed(&names));
        let stated = Stated {
            text: tree_set_str::statement(thm, t, &names)?,
            script: tree_set_str::script(t, &names, &haves)?,
            shape: tree_set_str::SHAPE,
            preconditions: tree_set_str::preconditions(t, &names),
            module: None,
            imports: add.imports.iter().cloned().collect(),
        };
        Ok(self.string_setter_goal(thm, (c_def, r_def), reached, stated, row))
    }
}
