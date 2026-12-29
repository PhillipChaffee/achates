//! The goal of a function that adds an element to the map of a tagged
//! tree's node under a key it takes as a C string ([`tree_key_add`]): the
//! callee that makes a `struct bstr` of the key, the map's adder it
//! calls, and what the theorem's file imports.

use std::collections::BTreeSet;

use super::super::modules::OR_NULL_MODULE;
use super::super::trees::TREE_LIBRARY;
use super::super::{Def, HOST_MODULE, LOCALS_MODULE, Reached, Row, Sides, blocks, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::tree::Tree;
use crate::equiv::{opened, tree_add, tree_key_add, tree_make, tree_map_add, tree_own};

impl Sides {
    /// The theorem of the callee of `c_def` that makes a `struct bstr` of
    /// a C string and leaves the memory as it was, stated with the block
    /// of the view; or why there is none.
    fn key_view_of(&self, c_def: &Def) -> Result<calls::Summary, String> {
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter(|n| self.c_defs.get(*n).is_some_and(tree_key_add::views))
            .filter_map(|n| self.summary(n, false))
            .map(|s| blocks::with_block(&s))
            .find(|s| s.statement.contains(tree_key_add::VIEW))
            .ok_or_else(|| {
                "the C side calls no function that makes a `struct bstr` of the key and \
                 leaves the memory as it was"
                    .to_owned()
            })
    }

    /// The theorem of the map's adder `c_def` calls, and the port's
    /// adder; or why there is none.
    fn map_adder_of(&self, c_def: &Def) -> Result<(calls::Summary, &Def, &Def), String> {
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .filter(|d| tree_map_add::params(d).is_ok())
            .filter_map(|d| Some((self.summary(&d.name, false)?, d)))
            .filter(|(s, _)| s.statement.contains(tree_key_add::ADDED))
            .find_map(|(s, d)| {
                let r = self.r_defs.get(&s.rust)?;
                Some((s, d, r))
            })
            .ok_or_else(|| {
                "the C side calls no adder to a tagged tree's map that has a theorem".to_owned()
            })
    }

    /// The goal of `c_def` and `r_def` when the C side makes a
    /// `struct bstr` of its C string key and returns what the adder to
    /// the map of a node of the tree `t` returns, and the port does the
    /// same two calls ([`tree_key_add`]); or why the template does not
    /// take them.
    pub(in crate::equiv::sides) fn key_add_goal(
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
                "an adder to the map of a tagged tree of another layout than the library's \
                 (`Equiv/TreeMap.lean`)"
                    .to_owned(),
            );
        }
        let (dst, key, format) = tree_key_add::params(c_def)?;
        let view = self.key_view_of(c_def)?;
        let (add, c_add, r_add) = self.map_adder_of(c_def)?;
        let ctor = tree_add::ctor(t, &r_add.body)?;
        let root = format!("{}.", self.project.r_root);
        let rust_ty = t.rust.strip_prefix(&root).unwrap_or(&t.rust);
        let (_, r_maker) = self.maker_of(c_add, t)?;
        let given = given_to_adder(r_add, &dst, &format)?;
        let made = tree_add::maker_call(&r_add.body, &r_maker, &given)?;
        let open = root.trim_end_matches('.');
        let names = tree_key_add::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            dst,
            key,
            format,
            statics: self.project.statics_init(),
            ctor,
            view: view.name.clone(),
            r_view: view.rust.clone(),
            add: add.name.clone(),
            r_add: add.rust.clone(),
            r_format: self.format_of(r_add, rust_ty)?,
            rmade: format!("open {open} in {made}"),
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
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        let mut asserting = vec![c_def.name.clone()];
        asserting.extend(calls::callees(c_def, &self.c_defs).iter().cloned());
        for n in calls::callees(c_def, &self.c_defs) {
            if let Some(d) = self.c_defs.get(&n) {
                asserting.extend(calls::callees(d, &self.c_defs).iter().cloned());
            }
        }
        self.add_asserts(&asserting, &mut imports, &mut sources);
        imports.extend(view.imports.iter().cloned());
        imports.extend(add.imports.iter().cloned());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let passed = [
            (names.dst.clone(), Passed::Struct),
            (names.key.clone(), Passed::CStr),
        ];
        let haves = format!("{}{}", view.have(&passed), add.have(&passed));
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_key_add::statement(thm, t, &names)?,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_key_add::script(t, &names, &haves)),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_key_add::SHAPE.to_owned());
        row.preconditions = tree_key_add::preconditions(t, &names);
        Ok((goal, reach))
    }
}

/// What the port's adder of a map is given for its node and its tag, by
/// the names of its parameters: the node of `dst` and the C side's tag.
fn given_to_adder(r_add: &Def, dst: &str, format: &str) -> Result<Vec<(String, String)>, String> {
    match r_add.params.as_slice() {
        [(node, _), _, (tag, _)] => Ok(vec![
            (node.clone(), format!("v_{dst}")),
            (tag.clone(), format!("(Equiv.i32 {format})")),
        ]),
        _ => Err("a map's adder whose port takes other than the node, a key and a tag".to_owned()),
    }
}
