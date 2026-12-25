//! The goal of a function that adds an element to the map of a tagged
//! tree's node and makes it a copy of a `struct bstr` it takes by value
//! ([`tree_set_bstr`]): the adder and the copier it calls and what the
//! theorem's file imports.

use super::super::{Def, Reached, Row, Sides};
use super::set_str::Stated;
use crate::equiv::prove::Goal;
use crate::equiv::search::Reach;
use crate::equiv::shape::Passed;
use crate::equiv::tree::Tree;
use crate::equiv::{calls, tree_map_add, tree_set_bstr, tree_set_str};

impl Sides {
    /// The C function that copies a `struct bstr`, which the body of
    /// `c_def` names `callee`, and its theorem stated with the block of
    /// the copy, where the port copies by the function of that theorem
    /// (`copy`, the port's call); or why there is none.
    fn bstr_copy_of(
        &self,
        c_def: &Def,
        callee: &str,
        copy: &str,
    ) -> Result<(String, calls::Summary), String> {
        let (c_fn, s) = calls::callees(c_def, &self.c_defs)
            .into_iter()
            .filter(|n| *n == callee || n.ends_with(&format!(".{callee}")))
            .find_map(|n| {
                let s = tree_map_add::with_new_block(&self.summary(&n, false)?)?;
                Some((n, s))
            })
            .ok_or_else(|| {
                "the C side copies the `struct bstr` by a function whose theorem the \
                 allocation tier does not prove"
                    .to_owned()
            })?;
        let root = format!("{}.", self.project.r_root);
        let short = s.rust.strip_prefix(&root).unwrap_or(&s.rust);
        if copy != format!("{short} SV") {
            return Err("the port copies the bytes by another function than the C side".to_owned());
        }
        Ok((c_fn, s))
    }

    /// The goal of `c_def` and `r_def` when the C side adds an element to
    /// the map of a node of the tree `t` and makes it a copy of a
    /// `struct bstr`, and the port sets the element at the index its
    /// adder returned to its copy of the bytes ([`tree_set_bstr`]); or why
    /// the template does not take them.
    pub(super) fn set_bstr_goal(
        &self,
        thm: &str,
        c_def: &Def,
        r_def: &Def,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let (c, copied_by) = tree_set_bstr::c_side(c_def)?;
        let r = tree_set_bstr::r_side(r_def)?;
        let (c_copy, copy) = self.bstr_copy_of(c_def, &copied_by, &r.copy)?;
        let (names, add) = self.string_setter(c_def, r_def, t, c, r)?;
        let copier = tree_set_bstr::Copier {
            c_fn: c_copy,
            thm: copy.name.clone(),
            statics: copy.binders.contains(" : Equiv.StaticsReady "),
        };
        let mut haves = add.have(&tree_set_str::passed(&names));
        haves.push_str(&copy.have(&[(names.c.val.clone(), Passed::Bstr)]));
        let stated = Stated {
            text: tree_set_bstr::statement(thm, t, &names)?,
            script: tree_set_bstr::script(t, &names, &copier, &haves)?,
            shape: tree_set_bstr::SHAPE,
            preconditions: tree_set_bstr::preconditions(t, &names),
            module: Some(tree_set_bstr::MODULE),
            imports: add.imports.iter().chain(&copy.imports).cloned().collect(),
        };
        Ok(self.string_setter_goal(thm, (c_def, r_def), reached, stated, row))
    }
}
