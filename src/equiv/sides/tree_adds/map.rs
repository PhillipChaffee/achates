//! The goal of a function that adds a key and an element to the map of a
//! tagged tree's node ([`tree_map_add`]): which pair it takes, the maker
//! of a node and the copy of the key it calls, and what the theorem's
//! file imports.

use std::collections::BTreeSet;

use super::super::modules::OR_NULL_MODULE;
use super::super::trees::TREE_LIBRARY;
use super::super::{Def, HOST_MODULE, LOCALS_MODULE, Reached, Row, Sides, sha256};
use crate::equiv::calls;
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::tree::Tree;
use crate::equiv::{opened, tree_add, tree_make, tree_map_add, tree_own};

impl Sides {
    /// The theorem of the function `c_def` calls to copy its key, stated
    /// with the block of the copy, and the port's function by its name
    /// under the root; or why there is none.
    fn key_copy_of(&self, c_def: &Def) -> Result<(calls::Summary, String), String> {
        let root = format!("{}.", self.project.r_root);
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter(|n| self.c_defs.get(*n).is_some_and(tree_map_add::copies))
            .filter_map(|n| self.summary(n, false))
            .find_map(|s| tree_map_add::with_new_block(&s))
            .map(|s| {
                let short = s.rust.strip_prefix(&root).unwrap_or(&s.rust).to_owned();
                (s, short)
            })
            .ok_or_else(|| {
                "the C side calls no copy of the key whose theorem the allocation tier proves"
                    .to_owned()
            })
    }

    /// The goal of `c_def` and `r_def` when the C side adds a `bstr` key
    /// and an element to the map of a node of the tree `t` and returns
    /// the element's address, and the port returns its index and the
    /// tree ([`tree_map_add`]); or why the template does not take them.
    pub(in crate::equiv::sides) fn map_add_goal(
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
        let (dst, key, format) = tree_map_add::params(c_def)?;
        let ctor = tree_add::ctor(t, &r_def.body)?;
        let (maker, r_maker) = self.maker_of(c_def, t)?;
        let (copy, r_copy) = self.key_copy_of(c_def)?;
        let root = format!("{}.", self.project.r_root);
        let rust_ty = t.rust.strip_prefix(&root).unwrap_or(&t.rust);
        let r_format = self.format_of(r_def, rust_ty)?;
        let given = given_to_port(r_def, &format!("({}.{ctor} x)", t.rust), &key, &format)?;
        let call = tree_add::maker_call(&r_def.body, &r_maker, &given)?;
        let mut given_node = given.clone();
        if let Some(first) = given_node.first_mut() {
            first.1 = format!("v_{dst}");
        }
        let made = tree_add::maker_call(&r_def.body, &r_maker, &given_node)?;
        let copied = tree_add::maker_call(&r_def.body, &r_copy, &given)?;
        if copied != format!("{r_copy} s_{key}") {
            return Err("the port copies other than its key".to_owned());
        }
        let open = root.trim_end_matches('.');
        let names = tree_map_add::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            r_format,
            dst,
            key,
            format,
            statics: self.project.statics_init(),
            ctor,
            rnew: format!("open {open} in {call}"),
            rmade: format!("open {open} in {made}"),
            init: maker.name.clone(),
            rdup: format!("open {open} in {copied}"),
            r_dup: copy.rust.clone(),
            dup: copy.name.clone(),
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
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        let asserting: Vec<String> = std::iter::once(&c_def.name)
            .chain(calls::callees(c_def, &self.c_defs).iter())
            .cloned()
            .collect();
        self.add_asserts(&asserting, &mut imports, &mut sources);
        imports.extend(maker.imports.iter().cloned());
        imports.extend(copy.imports.iter().cloned());
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let mut all = vec![TREE_LIBRARY.0.to_owned(), self.project.trees_module()];
        all.extend(imports);
        let passed = [
            (names.dst.clone(), Passed::Struct),
            (names.key.clone(), Passed::Bstr),
        ];
        let haves = format!("{}{}", maker.have(&[]), copy.have(&passed));
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_map_add::statement(thm, t, &names)?,
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_map_add::script(t, &names, &haves)?),
            transport: None,
            imports: all,
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_map_add::SHAPE.to_owned());
        row.preconditions = tree_map_add::preconditions(t, &names);
        Ok((goal, reach))
    }
}

/// What the port of a map's adder is given, by the names of its
/// parameters: the node, the key's bytes and the C side's tag.
fn given_to_port(
    r_def: &Def,
    node_value: &str,
    key: &str,
    format: &str,
) -> Result<Vec<(String, String)>, String> {
    match r_def.params.as_slice() {
        [(node, _), (key_name, _), (tag, _)] => Ok(vec![
            (node.clone(), node_value.to_owned()),
            (key_name.clone(), format!("s_{key}")),
            (tag.clone(), format!("(Equiv.i32 {format})")),
        ]),
        _ => Err("a map's adder whose port takes other than the node, a key and a tag".to_owned()),
    }
}
