//! Which functions of the selection have a theorem for a world that goes on
//! between calls ([`seen`]), and their goals.

use serde_json::Value;

use super::{Reached, Sides, short_name};
use crate::equiv::owned::Form;
use crate::equiv::prove::Goal;
use crate::equiv::search::Reach;
use crate::equiv::seen;

impl Sides {
    /// The goal of the function of the `status.json` entry `e` for a world
    /// that goes on between calls. A function has one where it reads into a
    /// caller's buffer or a function that has one calls it, and where its
    /// callees that take the world can have one.
    pub(in crate::equiv) fn seen_pair(&self, e: &Value) -> Option<(Goal, Reach)> {
        let lean_name = e.get("lean")?.as_str()?;
        self.seen_read(lean_name)
            .then(|| self.seen_goal(lean_name))?
    }

    /// Whether the C function `lean_name` is such a read or a callee of one.
    fn seen_read(&self, lean_name: &str) -> bool {
        self.goes_on(lean_name)
            && (self.with_form(lean_name, |f, _| f.reads()) == Some(true)
                || self.callers(lean_name).iter().any(|n| self.seen_read(n)))
    }

    /// The functions of this form that call the C function `lean_name`.
    fn callers(&self, lean_name: &str) -> Vec<&str> {
        let calls = |n: &&str| {
            let c = self.c_defs.get(*n);
            c.is_some_and(|c| self.called(c).iter().any(|d| d.name == lean_name))
        };
        self.emitted
            .keys()
            .map(String::as_str)
            .filter(|n| self.owned_shape(n).is_some())
            .filter(calls)
            .collect()
    }

    /// Whether the C function `lean_name`, and each it calls that takes the
    /// world, has a proof for a world that goes on.
    fn goes_on(&self, lean_name: &str) -> bool {
        let Some(c) = self.c_defs.get(lean_name) else {
            return false;
        };
        self.with_form(lean_name, |f, _| f.goes_on()) == Some(true)
            && self
                .called(c)
                .iter()
                .filter(|d| self.owned_shape(&d.name).is_some())
                .all(|d| self.takes_no_world(&d.name) || self.goes_on(&d.name))
    }

    fn takes_no_world(&self, lean_name: &str) -> bool {
        self.with_form(lean_name, |f, _| !f.hosted()) == Some(true)
    }

    fn seen_goal(&self, lean_name: &str) -> Option<(Goal, Reach)> {
        self.with_form(lean_name, |f, reached| {
            let thm = seen::name(f.thm);
            let form = Form {
                thm: &thm,
                seen: true,
                ..f
            };
            let text = form.statement().ok()?;
            Some(self.owned_goal(&form, text, reached))
        })?
    }

    /// The module of the proof of that theorem of the C function
    /// `lean_name`, if the last search proved the goal it has now.
    pub(super) fn seen_module(&self, lean_name: &str) -> Option<String> {
        let (goal, _) = self.seen_pair(self.emitted.get(lean_name)?)?;
        self.proved_module(&goal)
    }

    /// `read` of the C function `lean_name` as its own theorem takes it, and
    /// of what both sides reach.
    fn with_form<T>(
        &self,
        lean_name: &str,
        read: impl FnOnce(Form<'_>, &Reached) -> T,
    ) -> Option<T> {
        let shape = self.owned_shape(lean_name)?;
        let (_, _, rust) = self.names_of(self.emitted.get(lean_name)?)?;
        let (c, r) = (self.c_defs.get(lean_name)?, self.r_defs.get(&rust)?);
        let reached = self.reached(lean_name, &rust);
        let linked = self.link(c, self.methods(r, &reached.r)).ok()?;
        let thm = self
            .theorems
            .get(lean_name)
            .map_or_else(|| short_name(lean_name).to_owned(), Clone::clone);
        Some(read(
            self.owned_form(&thm, (c, r), shape, &linked),
            &reached,
        ))
    }
}
