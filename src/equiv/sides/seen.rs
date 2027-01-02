//! Which functions of the selection have a theorem for a world that goes on
//! between calls ([`seen`]), and their goals.

use serde_json::Value;

use super::{Reached, Sides, short_name};
use crate::equiv::owned::{self, Form};
use crate::equiv::prove::Goal;
use crate::equiv::search::Reach;
use crate::equiv::seen::{self, Callee};
use crate::equiv::sha256;

impl Sides {
    /// The goal of the function of the `status.json` entry `e` for a world
    /// that goes on between calls, where it and its callees that take the
    /// world can have one.
    pub(in crate::equiv) fn seen_pair(&self, e: &Value) -> Option<(Goal, Reach)> {
        let lean_name = e.get("lean")?.as_str()?;
        if self.owned_shape(lean_name).is_none() {
            return self.lifted(e);
        }
        self.goes_on(lean_name).then(|| self.seen_goal(lean_name))?
    }

    /// The goal of a function of no form of block ownership, made from its
    /// own goal ([`seen::lift`]).
    fn lifted(&self, e: &Value) -> Option<(Goal, Reach)> {
        let (own, reach) = self.pair(e).1?;
        let (_, _, rust) = self.names_of(e)?;
        let returned = owned::parts(&self.r_defs.get(&rust)?.ret);
        let (_, state) = returned.into_iter().find(|(ty, _)| ty == "H")?;
        let mut goal = seen::lift(&own, &state, &|thm| self.taken(thm))?;
        let new = goal.imports.iter().filter(|i| !own.imports.contains(i));
        for file in self.library_files(&new.cloned().collect::<Vec<_>>()) {
            let text = crate::fsx::read_to_string(&file).unwrap_or_default();
            goal.sources = sha256::hex(format!("{}\n{text}", goal.sources).as_bytes());
        }
        Some((goal, reach))
    }

    /// How a proof for a world that goes on takes the theorem `thm` of this
    /// selection.
    fn taken(&self, thm: &str) -> Option<Callee> {
        let mut named = self.theorems.iter();
        let (lean_name, _) = named.find(|(_, name)| *name == thm)?;
        let e = self.emitted.get(lean_name)?;
        if let Some((goal, _)) = self.seen_pair(e) {
            return self.proved_module(&goal).map(|_| Callee::Seen(goal.name));
        }
        let (own, _) = self.pair(e).1?;
        (!own.text.contains("host.Host H")).then_some(Callee::Inward)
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
