//! The goal of a function that adds an element to the list of a tagged
//! tree's node ([`tree_add`]): which pair it takes, the maker of a node
//! it calls, and what the theorem's file imports.

use std::collections::BTreeSet;

use super::modules::OR_NULL_MODULE;
use super::trees::TREE_LIBRARY;
use super::{Def, Reached, Row, Sides, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree::Tree;
use crate::equiv::{opened, tree_add, tree_make, tree_own};

mod keyed;
mod map;
mod set;
mod set_bstr;
mod set_str;

impl Sides {
    /// The theorem of the maker of a node of `t` that `c_def` calls, and
    /// the maker's name in the port's bodies; or why there is none.
    pub(super) fn maker_of(
        &self,
        c_def: &Def,
        t: &Tree,
    ) -> Result<(calls::Summary, String), String> {
        let made = format!(
            "Equiv.Tree.MadeAt ({})",
            tree_make::holds(t, &self.project.namespace())
        );
        let root = format!("{}.", self.project.r_root);
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter(|n| {
                self.c_defs
                    .get(*n)
                    .is_some_and(|d| tree_make::params(d).is_ok())
            })
            .filter_map(|n| self.summary(n, false))
            .find(|s| s.statement.contains(&made))
            .map(|s| {
                let short = s.rust.strip_prefix(&root).unwrap_or(&s.rust).to_owned();
                (s, short)
            })
            .ok_or_else(|| {
                "the C side calls no maker of a node whose theorem gives the node wherever its \
                 bytes are"
                    .to_owned()
            })
    }

    /// The port's function that gives the tag of a node of the Rust type
    /// `rust_ty`, among the callees of `r_def`.
    pub(super) fn format_of(&self, r_def: &Def, rust_ty: &str) -> Result<String, String> {
        Self::callees(&self.r_defs, &r_def.name, &self.project.r_root)
            .into_iter()
            .find(|d| {
                matches!(d.params.as_slice(), [(_, ty)] if ty == rust_ty)
                    && d.ret == "Result Std.I32"
            })
            .map(|d| d.name.clone())
            .ok_or_else(|| "the port asks no function for the node's tag".to_owned())
    }

    /// The goal of `c_def` and `r_def` when the C side adds an element to
    /// the list of a node of the tree `t` and returns its address, and
    /// the port returns its index and the tree ([`tree_add`]); or why the
    /// template does not take them.
    pub(super) fn add_goal(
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
                "an adder to the list of a tagged tree of another layout than the library's \
                 (`Equiv/TreeGrow.lean`)"
                    .to_owned(),
            );
        }
        let (dst, format) = tree_add::params(c_def)?;
        let ctor = tree_add::ctor(t, &r_def.body)?;
        let (maker, r_maker) = self.maker_of(c_def, t)?;
        let root = format!("{}.", self.project.r_root);
        let rust_ty = t.rust.strip_prefix(&root).unwrap_or(&t.rust);
        let r_format = self.format_of(r_def, rust_ty)?;
        let given: Vec<(String, String)> = match r_def.params.as_slice() {
            [(node, _), (tag, _)] => vec![
                (node.clone(), format!("({}.{ctor} x)", t.rust)),
                (tag.clone(), format!("(Equiv.i32 {format})")),
            ],
            _ => return Err("an adder whose port takes other than the node and a tag".to_owned()),
        };
        let call = tree_add::maker_call(&r_def.body, &r_maker, &given)?;
        let module = maker.rust.strip_suffix(&r_maker).unwrap_or(&root);
        let names = tree_add::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            r_format,
            dst,
            format,
            statics: self.project.statics_init(),
            ctor,
            rnew: format!("open {} in {call}", module.trim_end_matches('.')),
            init: maker.name.clone(),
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
            super::HOST_MODULE,
            super::LOCALS_MODULE,
            opened::MODULE,
            tree_make::MODULE,
            tree_make::APART,
            tree_make::OWNED,
            tree_own::MODULE,
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        let asserting: Vec<String> = std::iter::once(&c_def.name)
            .chain(calls::callees(c_def, &self.c_defs).iter())
            .cloned()
            .collect();
        self.add_asserts(&asserting, &mut imports, &mut sources);
        imports.extend(maker.imports.iter().cloned());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_add::statement(thm, t, &names)?,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_add::script(t, &names, &maker.have(&[]))?),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_add::SHAPE.to_owned());
        row.preconditions = tree_add::preconditions(t, &names);
        Ok((goal, reach))
    }
}
