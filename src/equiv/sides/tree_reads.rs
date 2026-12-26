//! The goal of a function that reads one node of a tagged tree off a text
//! ([`tree_read`]): the theorems of its callees, its tactic, and what the
//! theorem's file imports.

use std::collections::BTreeSet;

use super::trees::TREE_LIBRARY;
use super::{Def, Reached, Row, Sides, lean, sha256, sims};
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree::Tree;
use crate::equiv::{calls, tree_read};

impl Sides {
    /// The goal of `c_def` and `r_def`, which read a node of the tree `t`;
    /// or why no template takes them.
    pub(super) fn read_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let (parent, dst, src) = tree_read::params(c_def, t)?;
        let names = tree_read::Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            parent,
            dst,
            src,
        };
        let summaries = self.imported_steps(c_def);
        calls::all_have_theorems(c_def, &summaries, &self.c_defs, None)?;
        let r_root = &self.project.r_root;
        let callees: Vec<tree_read::Callee> = summaries
            .iter()
            .map(|h| tree_read::Callee {
                name: h.name.clone(),
                rust: h.rust.clone(),
                unfold: lean::reach_until(&self.r_defs, &h.rust, &[r_root], &|_| false)
                    .into_iter()
                    .filter(|n| self.r_defs.contains_key(n))
                    .collect(),
            })
            .collect();
        let tactic = tree_read::tactic(&sims::ops(&c_def.body), t, &names, &callees)?;
        let haves: String = summaries.iter().map(|h| h.have(&[])).collect();
        let module = self.trees_text().unwrap_or_default();
        let mut sources = sha256::hex(format!("{}\n{module}", reached.sources).as_bytes());
        let mut imports = BTreeSet::new();
        for m in [
            TREE_LIBRARY,
            super::HOST_MODULE,
            tree_read::MODULE,
            tree_read::STEPS,
        ] {
            self.add_module(m, &mut imports, &mut sources);
        }
        imports.insert(self.project.trees_module());
        for h in &summaries {
            imports.extend(h.imports.iter().cloned());
        }
        self.add_proved_texts(&imports, &mut sources);
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let goal = Goal {
            name: thm.to_owned(),
            text: tree_read::statement(thm, t, &names),
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(haves + &tactic),
            transport: None,
            imports: imports.into_iter().collect(),
            prelude: None,
            aux: None,
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(tree_read::SHAPE.to_owned());
        row.preconditions = tree_read::preconditions(t, &names);
        Ok((goal, reach))
    }
}
