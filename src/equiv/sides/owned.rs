//! Which functions of the selection take the form of block ownership
//! ([`owned`]), and their goals.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use super::{Def, Linked, Proto, Reached, Row, Sides, cache, lean, links, sha256, short_name};
use crate::equiv::dispatch;
use crate::equiv::owned::{self, Around, Backend, Form, Shape, Value};
use crate::equiv::prove::Goal;
use crate::equiv::ring::{self, Ring};
use crate::equiv::search::{CLoop, Given, Reach};
use crate::equiv::structs;

/// What the callers of a function in this form ask of it, by its Lean
/// name, once asked for.
#[derive(Debug, Default)]
pub(super) struct Known {
    /// Its shape; none for a function of another form.
    shapes: RefCell<BTreeMap<String, Option<Shape>>>,
    /// The module of its proof, if the last search proved its goal.
    modules: RefCell<BTreeMap<String, Option<String>>>,
}

impl Sides {
    /// The ring of the struct the C function `lean_name` takes first, where
    /// the port's function takes the Rust struct.
    fn ring_of(&self, lean_name: &str) -> Option<&'static Ring> {
        let (file, c_name, rust) = self.names_of(self.emitted.get(lean_name)?)?;
        let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
        let proto: &Proto = self.protos.get(&(base, c_name))?;
        let tag = structs::pointee_tag(proto.params.first()?)?;
        let port = self.r_defs.get(&rust)?;
        let first = port
            .params
            .iter()
            .find(|(_, t)| !t.contains("host.Host H") && t != "H")?;
        ring::RINGS
            .iter()
            .find(|r| r.record == tag && first.1.to_lowercase().ends_with(&format!(".{tag}")))
    }

    /// The members of the struct that hold a backend's functions which the
    /// C definition `c` calls through itself.
    fn members_called(&self, c: &Def) -> Vec<&str> {
        dispatch::dispatched(&self.dispatch, &[c.body.as_str()])
            .into_iter()
            .filter(|m| {
                self.relations
                    .iter()
                    .find(|r| m.rel.ends_with(&format!(".{}", r.name)))
                    .and_then(|r| dispatch::map_at(r, &m.field))
                    .is_some_and(|(_, byte)| c.body.contains(&format!("Ptr.add s_v 1 {byte}\n")))
            })
            .map(|m| m.field.as_str())
            .collect()
    }

    /// The functions of the selection that the C definition `c` calls; it
    /// may name others, whose address it takes.
    pub(super) fn called(&self, c: &Def) -> Vec<&Def> {
        lean::named_in(&self.c_defs, &c.name, &c.body)
            .iter()
            .filter(|n| **n != c.name && owned::calls(c, short_name(n)))
            .filter_map(|n| self.c_defs.get(n))
            .collect()
    }

    /// The backend that the C function `lean_name` is a function of, and the
    /// struct's member that points to it.
    fn backend_of(&self, lean_name: &str) -> Option<Backend> {
        self.dispatch.iter().find_map(|m| {
            let (variant, _) = m
                .variants
                .iter()
                .find(|(_, k)| lean_name == format!("{}.{k}", self.project.c_root))?;
            Some(Backend {
                member: m.field.clone(),
                variant: variant.clone(),
                wraps: self
                    .called(self.c_defs.get(lean_name)?)
                    .iter()
                    .any(|d| self.owned_shape(&d.name).is_some()),
            })
        })
    }

    /// The shape of the C function `lean_name` where it takes the form of
    /// block ownership: it copies out of the ring or replaces it, reads,
    /// writes or seeks through the backend, or calls such a function on the
    /// struct it was given.
    pub(super) fn owned_shape(&self, lean_name: &str) -> Option<Shape> {
        // The members' pointers are not known yet.
        if self.dispatch.is_empty() {
            return None;
        }
        if let Some(known) = self.owned.shapes.borrow().get(lean_name) {
            return *known;
        }
        // A function that calls itself has no shape of its own.
        self.owned
            .shapes
            .borrow_mut()
            .insert(lean_name.to_owned(), None);
        let shape = self.find_shape(lean_name);
        self.owned
            .shapes
            .borrow_mut()
            .insert(lean_name.to_owned(), shape);
        shape
    }

    fn find_shape(&self, lean_name: &str) -> Option<Shape> {
        let ring = self.ring_of(lean_name)?;
        let (_, _, rust) = self.names_of(self.emitted.get(lean_name)?)?;
        if !owned::takes_only_streams(self.r_defs.get(&rust)?) {
            return None;
        }
        let c = self.c_defs.get(lean_name)?;
        let members = self.members_called(c);
        let called: Vec<Shape> = self
            .called(c)
            .into_iter()
            .filter_map(|d| self.owned_shape(&d.name))
            .collect();
        let backend = self.backend_of(lean_name);
        if let Some(b) = &backend
            && !(b.wraps && matches!(b.member.as_str(), "fill_buffer" | "seek")
                || b.member == "fill_buffer" && owned::reads_outside(c))
        {
            return None;
        }
        let itself = backend.is_none()
            && (lean_name.ends_with(&format!(".{}", ring.replacer))
                || members.iter().any(|m| *m != "get_size")
                || c.body.contains("Libc.memcpy") && self.ring_read(c, ring));
        (itself || backend.is_some() || !called.is_empty()).then(|| {
            Shape::of(
                c,
                &Around {
                    ring,
                    members: &members,
                    fills: called.contains(&Shape::Fill),
                    backend: backend.as_ref(),
                },
            )
        })
    }

    /// Whether the C definition `c` reads the member that points to the ring.
    fn ring_read(&self, c: &Def, ring: &Ring) -> bool {
        let (_, record) = (ring.member, ring.record);
        let byte = self.relations.iter().find_map(|r| {
            let (_, after) = r.text.split_once(&format!("{} m p ", ring::FIELD))?;
            r.name
                .ends_with(record)
                .then(|| after.split_whitespace().next())?
        });
        byte.is_some_and(|b| c.body.contains(&format!("Ptr.add s_v 1 {b}\n")))
    }

    /// The parameter of the C function `lean_name` that the ring is asked
    /// for: the one [`Shape::Grow`] takes, handed on.
    fn ring_ask(&self, lean_name: &str) -> Option<String> {
        let c = self.c_defs.get(lean_name)?;
        if self.owned_shape(lean_name)? == Shape::Grow {
            return c
                .params
                .iter()
                .find(|(_, t)| t == "I32")
                .map(|(n, _)| n.clone());
        }
        self.called(c).into_iter().find_map(|d| {
            self.ring_ask(&d.name)?;
            owned::handed(c, short_name(&d.name)).map(str::to_owned)
        })
    }

    /// The value of each instance binder of `c`, whose values the linker
    /// made `linked`. Of the functions a client's callbacks may be, only a
    /// backend's own knows anything.
    fn owned_values(&self, c: &Def, linked: &Linked, backend: Option<&Backend>) -> Vec<Value> {
        let mut binders = linked.binders.clone();
        if backend.is_some_and(|b| !b.wraps) {
            binders.extend(linked.callbacks.iter().map(|k| k.binder.clone()));
        }
        let mut used = BTreeSet::new();
        for n in &lean::reach(&self.c_defs, &c.name, &[]) {
            if let Some(d) = self.c_defs.get(n) {
                used.extend(self.members_called(d));
            }
        }
        let given = values(&linked.head);
        links::binders(c)
            .into_iter()
            .enumerate()
            .map(|(i, class)| {
                let target = self.own.classes.get(&class).and_then(|key| {
                    self.dispatch.iter().find_map(|m| {
                        let (v, _) = m.variants.iter().find(|(_, k)| k == key)?;
                        Some((m.field.as_str(), v.clone()))
                    })
                });
                let full = format!("{}.{class}", self.project.c_root);
                match target {
                    Some((m, v)) if used.contains(m) => Value::Backend(m.to_owned(), v),
                    Some(_) => Value::Taken(full, None),
                    None => given.get(i).filter(|v| *v != "_").map_or_else(
                        || Value::Taken(full.clone(), contract(&binders, &full)),
                        |v| Value::Given(v.clone()),
                    ),
                }
            })
            .collect()
    }

    /// The goal of the C function `c`, paired with `r`, in the form of block
    /// ownership, and what its row says.
    pub(super) fn owned_pair(
        &self,
        thm: &str,
        (c, r): (&Def, &Def),
        shape: Shape,
        reached: &Reached,
        linked: &Linked,
        row: &mut Row,
    ) -> Option<(Goal, Reach)> {
        let form = self.owned_form(thm, (c, r), shape, linked);
        let text = match form.statement() {
            Ok(t) => t,
            Err(why) => {
                row.status = format!("no template yet: {why}");
                return None;
            }
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm.to_owned());
        row.shape = Some(shape.label().to_owned());
        row.preconditions = form.preconditions();
        row.contracts = form.contracts();
        Some(self.owned_goal(&form, text, reached))
    }

    /// The C function `c`, paired with `r`, as a theorem of this form of the
    /// name `thm` takes it.
    pub(super) fn owned_form<'a>(
        &'a self,
        thm: &'a str,
        (c, r): (&'a Def, &'a Def),
        shape: Shape,
        linked: &Linked,
    ) -> Form<'a> {
        let backend = self.backend_of(&c.name);
        Form {
            thm,
            c,
            r,
            shape,
            root: &self.project.r_root,
            init: self.project.statics_init(),
            values: self.owned_values(c, linked, backend.as_ref()),
            ask: self.ring_ask(&c.name),
            backend,
            seen: false,
        }
    }

    /// The goal of `form`, whose statement is `text`.
    pub(super) fn owned_goal(
        &self,
        form: &Form<'_>,
        text: String,
        reached: &Reached,
    ) -> (Goal, Reach) {
        let shape = form.shape;
        let lib = self.project.proved_lib();
        let mut imports = BTreeSet::from([
            self.project.structs_module(),
            format!("{lib}.{}", shape.engine()),
        ]);
        for d in self.called(form.c) {
            if matches!(shape, Shape::Looks | Shape::Changes) || self.owned_shape(&d.name).is_some()
            {
                imports.extend(self.owned_module(&d.name));
            }
            if form.seen {
                imports.extend(self.seen_module(&d.name));
            }
        }
        let imports: Vec<String> = imports.into_iter().collect();
        let goal = Goal {
            name: form.thm.to_owned(),
            text,
            unfold: Vec::new(),
            sources: self.owned_sources(reached, &imports),
            script: Some(form.script()),
            transport: None,
            imports,
            prelude: None,
            aux: Some(owned::OPEN.to_owned()),
        };
        let reach = Reach {
            given: Given::Chain,
            c_loop: match reached.reach.c_loop {
                CLoop::None => CLoop::None,
                _ => CLoop::Template,
            },
            ..reached.reach.clone()
        };
        (goal, reach)
    }

    /// The module of the proof of the C function `lean_name`, if the last
    /// search proved the goal it has now.
    fn owned_module(&self, lean_name: &str) -> Option<String> {
        if let Some(known) = self.owned.modules.borrow().get(lean_name) {
            return known.clone();
        }
        let goal = self.pair(self.emitted.get(lean_name)?).1;
        let module = goal.and_then(|(g, _)| self.proved_module(&g));
        let mut modules = self.owned.modules.borrow_mut();
        modules.insert(lean_name.to_owned(), module.clone());
        module
    }

    /// The digest of what a proof in this form depends on: the relations,
    /// the modules of the relation and the proof engine, the callees'
    /// proofs, and what both sides reach.
    fn owned_sources(&self, reached: &Reached, imports: &[String]) -> String {
        let read = |f: &std::path::Path| crate::fsx::read_to_string(f).unwrap_or_default();
        let mut text = reached.sources.clone();
        text.push_str(&self.structs_text().unwrap_or_default());
        for f in owned::FILES {
            text.push_str(&read(&self.project.lake_dir.join(f)));
        }
        let lib = self.project.out.join(self.project.proved_lib());
        for m in owned::MODULES {
            text.push_str(&read(&lib.join(format!("{m}.lean"))));
        }
        for name in imports.iter().filter_map(|m| self.proved_name(m)) {
            let path = self.project.proved_dir().join(format!("{name}.lean"));
            text.push_str(&read(&path));
        }
        text.push_str(&cache::defs_digest(&self.c_defs, &reached.c));
        text.push_str(&cache::defs_digest(&self.r_defs, &reached.r));
        sha256::hex(text.as_bytes())
    }
}

/// The values in `head`, a definition applied to its instances
/// (`@f _ ⟨g fuel⟩ ..`).
fn values(head: &str) -> Vec<String> {
    let mut out = vec![String::new()];
    let mut depth = 0usize;
    for ch in head.chars() {
        match ch {
            '⟨' | '(' => depth += 1,
            '⟩' | ')' => depth = depth.saturating_sub(1),
            _ => {}
        }
        if ch == ' ' && depth == 0 {
            out.push(String::new());
        } else if let Some(last) = out.last_mut() {
            last.push(ch);
        }
    }
    out.remove(0);
    out
}

/// What a theorem says of the relation's keys beside a cipher's contract: a
/// state without one belongs to no stream that wraps another, which is
/// opened after the key is made.
const KEYED: &str = " (h_keyed : ∀ a, ¬ wd.keys a none)";

/// The contract with the outside world that `binders` give the class
/// `class`, with the world's names, callbacks and keys taken from the
/// relation's (`wd`). A cipher's contract is about states with a key.
fn contract(binders: &[String], class: &str) -> Option<String> {
    let call = format!(" {class}.call ");
    let text = binders.iter().find(|b| b.contains(&call))?;
    let at = text.find("(contract_")?;
    text.contains(": Equiv.Host.").then(|| {
        let own = text[at..]
            .replace(" names ", " wd.names ")
            .replace(" cbs ", " wd.cbs ");
        if own.contains(" ciphers ") {
            own.replace(" ciphers ", " (fun a k => wd.keys a (some k)) ") + KEYED
        } else {
            own
        }
    })
}

#[cfg(test)]
#[path = "owned_tests.rs"]
mod tests;
