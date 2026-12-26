//! The goals of the functions that read a tagged tree off a text: one node
//! ([`tree_read`]), or any value, whose reader and that of a list call each
//! other ([`tree_read_value`]). The theorems of the callees, the tactic,
//! and what the theorem's file imports.

use std::collections::{BTreeMap, BTreeSet};

use super::trees::TREE_LIBRARY;
use super::{Def, Reached, Row, Sides, lean, sha256, short_name, sims};
use crate::equiv::calls::{self, Summary};
use crate::equiv::links::{self, Linked};
use crate::equiv::prove::Goal;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::tree::Tree;
use crate::equiv::tree_read::{self, More, Names};
use crate::equiv::tree_read_value::{self, Two, Values};

/// The two readers that call each other.
struct Readers<'a> {
    value: (&'a Def, &'a Def),
    list: (&'a Def, &'a Def),
}

/// The definition `c` without its calls of `other`, for the theorems of the
/// functions it calls besides.
fn without(c: &Def, other: &str) -> Def {
    let call = format!("{} fuel ", short_name(other));
    let body = c.body.lines().filter(|l| !l.contains(&call));
    Def {
        body: body.flat_map(|l| [l, "\n"]).collect(),
        ..c.clone()
    }
}

/// The types of the parameters of `d`, but for the fuel.
fn types(d: &Def) -> Vec<&str> {
    d.params
        .iter()
        .map(|(_, ty)| ty.as_str())
        .filter(|ty| *ty != "Nat")
        .collect()
}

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
        let names = Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            parent,
            dst,
            src,
        };
        let ops = sims::ops(&c_def.body);
        let quoted = tree_read::quoted(&ops);
        let mut summaries = self.imported_steps(c_def, quoted);
        let mut more = More::default();
        let mut linked = Linked {
            head: c_def.name.clone(),
            ..Linked::default()
        };
        if quoted {
            linked = self.link(c_def, None)?;
            let (escape, rust) = self.escapes(c_def)?;
            more.escapes = Some((self.project.statics_init(), rust));
            // It is called on the caller's locals, which the steps of
            // `sim_read_quoted` read and end themselves.
            let h = self.ended(escape)?;
            summaries.retain(|s| s.name != h.name);
            summaries.push(h);
        }
        calls::all_have_theorems(c_def, &summaries, &self.c_defs, None)?;
        let steps: Vec<(String, &Summary)> = calls::callees(c_def, &self.c_defs)
            .into_iter()
            .filter_map(|n| {
                let h = summaries.iter().find(|h| h.name == short_name(&n))?;
                Some((n, h))
            })
            .collect();
        let r_root = &self.project.r_root;
        let callees: Vec<tree_read::Callee> = steps
            .iter()
            .map(|(c, h)| tree_read::Callee {
                name: h.name.clone(),
                c: c.clone(),
                rust: h.rust.clone(),
                unfold: lean::reach_until(&self.r_defs, &h.rust, &[r_root], &|_| false)
                    .into_iter()
                    .filter(|n| self.r_defs.contains_key(n))
                    .collect(),
            })
            .collect();
        let past = |n: &str| callees.iter().any(|c| c.rust == n);
        let loops: Vec<String> = lean::reach_until(&self.r_defs, &r_def.name, &[r_root], &past)
            .into_iter()
            .filter(|n| n.ends_with("_loop"))
            .collect();
        let site = tree_read::Site {
            tree: t,
            names: &names,
            more: &more,
            callees: &callees,
            loops: &loops,
        };
        let tactic = tree_read::tactic(&ops, &site)?;
        let haves: String = summaries.iter().map(|h| h.have(&[])).collect();
        let module = self.trees_text().unwrap_or_default();
        let mut sources = sha256::hex(format!("{}\n{module}", reached.sources).as_bytes());
        let mut imports = BTreeSet::new();
        for m in [
            TREE_LIBRARY,
            super::HOST_MODULE,
            tree_read::MODULE,
            tree_read::STEPS,
        ]
        .into_iter()
        .chain(quoted.then_some(tree_read::QUOTED))
        {
            self.add_module(m, &mut imports, &mut sources);
        }
        imports.insert(self.project.trees_module());
        for h in &summaries {
            imports.extend(h.imports.iter().cloned());
        }
        self.add_proved_texts(&imports, &mut sources);
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let text = tree_read::statement(thm, t, &names, &more);
        let goal = Goal {
            name: thm.to_owned(),
            text: links::apply(&text, &c_def.name, &linked),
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
        row.preconditions = tree_read::preconditions(t, &names, &more);
        row.contracts = linked.contracts;
        Ok((goal, reach))
    }

    /// The theorem of the function `c` that reads escapes into a talloc
    /// buffer, as it is stated, with the NUL after the buffer's bytes
    /// (`ended::stated`): by its module where that states it so, else proved
    /// again by its own script, whose modules it takes along.
    fn ended(&self, c: &Def) -> Result<Summary, String> {
        let none = || format!("no theorem to use as a step for `{}`", c.name);
        let mut h = self.summary(&c.name, true).ok_or_else(none)?;
        if let Some((_, modules, _)) = self.callee_have(&c.name, true) {
            let ns = self.project.namespace();
            h.tactic = format!("apply {ns}.{} <;> assumption", h.name);
            h.imports.extend(modules);
        } else {
            h.imports.extend(self.own_modules(c).ok_or_else(none)?);
        }
        Ok(sims::unescape::copied_to(h))
    }

    /// The modules that the script of the theorem of `c` takes.
    fn own_modules(&self, c: &Def) -> Option<Vec<String>> {
        let goal = self.emitted.get(&c.name).and_then(|e| self.pair(e).1);
        Some(goal?.0.imports)
    }

    /// The row and goal of a pair whose C side has a callee without a value
    /// or a contract, `why`: that of a reader of any value of a tagged tree
    /// or of a list of values, which take contracts of their own for
    /// `errno`, else the row left with `why`.
    pub(super) fn unlinked(
        &self,
        c_def: &Def,
        r_def: &Def,
        reached: &Reached,
        mut row: Row,
        why: &str,
    ) -> (Row, Option<(Goal, Reach)>) {
        let made = self
            .readers(c_def, r_def)
            .map(|(readers, tree)| self.value_goal(c_def, &readers, tree, reached, &mut row));
        match made {
            None => row.status = format!("not generated: {why}"),
            Some(Err(why)) => row.status = format!("no template yet: {why}"),
            Some(Ok(goal)) => return (row, Some(goal)),
        }
        (row, None)
    }

    /// The readers of a value and of a list, if `c_def` and `r_def` are one
    /// of them, and the tree they read.
    fn readers<'a>(&'a self, c_def: &'a Def, r_def: &'a Def) -> Option<(Readers<'a>, &'a Tree)> {
        let tree = self.trees.iter().find(|t| {
            let root = format!("{}.", self.project.r_root);
            tree_read::reads_value(r_def, t.rust.strip_prefix(&root).unwrap_or(&t.rust))
        })?;
        let is = |d: &Def, steps: &str| sims::ops(&d.body).iter().eq(steps.split_whitespace());
        let of_list = is(c_def, tree_read_value::LIST);
        let (own, others) = if of_list {
            (tree_read_value::LIST, tree_read_value::ONE)
        } else {
            (tree_read_value::ONE, tree_read_value::LIST)
        };
        let other = calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .find(|d| is(d, others))
            .filter(|_| is(c_def, own))?;
        let (_, _, rust) = self.names_of(self.emitted.get(&other.name)?)?;
        let (this, that) = ((c_def, r_def), (other, self.r_defs.get(&rust)?));
        let readers = if of_list {
            Readers {
                value: that,
                list: this,
            }
        } else {
            Readers {
                value: this,
                list: that,
            }
        };
        Some((readers, tree))
    }

    /// The goal of the reader `c_def`, one of `readers`, of a value of the
    /// tree `t`; or why the template does not take the two.
    fn value_goal(
        &self,
        c_def: &Def,
        readers: &Readers<'_>,
        t: &Tree,
        reached: &Reached,
        row: &mut Row,
    ) -> Result<(Goal, Reach), String> {
        let thm = self
            .theorems
            .get(&c_def.name)
            .map_or_else(|| short_name(&c_def.name).to_owned(), Clone::clone);
        let of_list = c_def.name == readers.list.0.name;
        let r_def = if of_list {
            readers.list.1
        } else {
            readers.value.1
        };
        let (parent, dst, src, depth) = tree_read::value_params(c_def, t)?;
        let names = Names {
            ns: self.project.namespace(),
            c_fn: c_def.name.clone(),
            r_fn: r_def.name.clone(),
            parent,
            dst,
            src,
        };
        let (steps, v, string) = self.values(readers, of_list)?;
        let more = More {
            escapes: Some((v.init.clone(), v.escapes.clone())),
            depth: Some(depth.clone()),
        };
        let mut linked = self.link(string, None)?;
        linked.head.clone_from(&c_def.name);
        linked
            .binders
            .push(tree_read_value::binders(&v.c_root, &v.r_root));
        linked.contracts.extend(tree_read_value::words());
        let step = |n: &str| steps.iter().find(|h| h.name == short_name(n));
        let have = |n: &str| step(n).map_or_else(String::new, |h| h.have(&[]));
        let mut imports = BTreeSet::from([self.project.trees_module()]);
        let module = self.trees_text().unwrap_or_default();
        let mut sources = sha256::hex(format!("{}\n{module}", reached.sources).as_bytes());
        for m in [
            TREE_LIBRARY,
            super::HOST_MODULE,
            tree_read::MODULE,
            tree_read::STEPS,
        ]
        .into_iter()
        .chain(tree_read_value::MODULES)
        {
            self.add_module(m, &mut imports, &mut sources);
        }
        if let Some((main, parts)) = self.literals_texts() {
            imports.insert(self.project.literals_module());
            for text in std::iter::once(main).chain(parts.into_iter().map(|(_, t)| t)) {
                sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
            }
        }
        for h in &steps {
            imports.extend(h.imports.iter().cloned());
        }
        self.add_proved_texts(&imports, &mut sources);
        let mut reach = reached.reach.clone();
        reach.c_loop = CLoop::Template;
        let text = tree_read::statement(&thm, t, &names, &more);
        let haves = have(&v.name.c) + &have(&v.string.c);
        let goal = Goal {
            name: thm.clone(),
            text: links::apply(&text, &c_def.name, &linked),
            unfold: vec![c_def.name.clone(), r_def.name.clone()],
            sources,
            script: Some(tree_read_value::script(&thm, t, &names, &v, &depth, &haves)),
            transport: None,
            imports: imports.into_iter().collect(),
            prelude: None,
            aux: Some(tree_read_value::aux(
                &thm,
                t,
                &names,
                &v,
                (&have(&v.eat), &have(&v.space)),
            )),
        };
        "generated".clone_into(&mut row.status);
        row.theorem = Some(thm);
        row.shape = Some(tree_read::SHAPE.to_owned());
        row.preconditions = tree_read::preconditions(t, &names, &more);
        row.contracts = linked.contracts;
        Ok((goal, reach))
    }

    /// What the scripts of `readers` name, the theorems of the functions
    /// the two call, and the C side of the reader of a string; or what is
    /// missing.
    fn values(
        &self,
        readers: &Readers<'_>,
        of_list: bool,
    ) -> Result<(Vec<Summary>, Values, &Def), String> {
        let (value, list) = (readers.value.0, readers.list.0);
        let cut = [without(list, &value.name), without(value, &list.name)];
        // A step whose module does not state it as now is proved again.
        let again: BTreeMap<String, Vec<String>> = cut
            .iter()
            .flat_map(|c| calls::callees(c, &self.c_defs))
            .filter(|n| self.callee_have(n, true).is_none())
            .filter_map(|n| {
                Some((
                    short_name(&n).to_owned(),
                    self.own_modules(self.c_defs.get(&n)?)?,
                ))
            })
            .collect();
        let mut steps: Vec<Summary> = Vec::new();
        for mut h in cut.iter().flat_map(|c| self.imported_steps(c, true)) {
            h.imports
                .extend(again.get(&h.name).into_iter().flatten().cloned());
            if steps.iter().all(|s| s.name != h.name) {
                steps.push(h);
            }
        }
        let called: Vec<&Def> = cut
            .iter()
            .flat_map(|c| calls::callees(c, &self.c_defs))
            .filter_map(|n| self.c_defs.get(&n))
            .collect();
        let find = |tys: &[&str], ret: &str, what: &str| {
            called
                .iter()
                .find(|d| types(d) == tys && d.ret == ret)
                .copied()
                .ok_or_else(|| format!("a reader of values that calls no {what}"))
        };
        let node = ["Ptr", "Ptr", "Ptr"];
        let name = find(&node, "M I32", "reader of a name")?;
        let string = called
            .iter()
            .find(|d| types(d) == node && d.ret == "M I32" && d.name != name.name)
            .copied()
            .ok_or("a reader of values that calls no reader of a string")?;
        let eat = find(&["Ptr", "I8"], "M Bool", "function that takes a byte")?;
        let space = find(&["Ptr"], "M Unit", "function that steps over spaces")?;
        let oom = find(&["Ptr"], "M Ptr", "function that stops without memory")?;
        let two = |d: &Def| {
            let step = steps.iter().find(|h| h.name == short_name(&d.name));
            step.map(|h| Two {
                c: d.name.clone(),
                rust: h.rust.clone(),
            })
            .ok_or_else(|| format!("no theorem to use as a step for `{}`", d.name))
        };
        for d in [eat, space] {
            two(d)?;
        }
        let list_objects = self.string_literals(list);
        let value_objects = self.string_literals(value);
        let ([_, keys, values], [null, yes, no]) = (&*list_objects, &*value_objects) else {
            return Err("a reader of values with other string literals".to_owned());
        };
        let word = |o: &String| {
            super::tree_args::theorem(o).ok_or_else(|| format!("no theorem of the literal `{o}`"))
        };
        let both = |(c, r): (&Def, &Def)| Two {
            c: c.name.clone(),
            rust: r.name.clone(),
        };
        let v = Values {
            value: both(readers.value),
            list: both(readers.list),
            of_list,
            name: two(name)?,
            string: two(string)?,
            eat: eat.name.clone(),
            space: space.name.clone(),
            oom: oom.name.clone(),
            places: [keys.clone(), values.clone()],
            words: [word(null)?, word(yes)?, word(no)?],
            classes: self.classes(value),
            c_root: self.project.c_root.clone(),
            r_root: self.project.r_root.clone(),
            init: self.project.statics_init(),
            escapes: self.escapes(string)?.1,
        };
        Ok((steps, v, string))
    }

    /// The C function that reads the escapes of the string that `string`
    /// reads, and the port's.
    fn escapes(&self, string: &Def) -> Result<(&Def, String), String> {
        calls::callees(string, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .filter(|d| types(d) == ["Ptr", "Ptr", "Ptr"] && d.ret == "M Bool")
            .find_map(|d| Some((d, self.names_of(self.emitted.get(&d.name)?)?.2)))
            .ok_or_else(|| {
                "a reader of a string whose escapes no function with a port reads".to_owned()
            })
    }

    /// The instance binders of `c`, in brackets, by full name.
    fn classes(&self, c: &Def) -> String {
        let full = |b: &String| match b.as_str() {
            "Adjacency" => "[Achates.Adjacency]".to_owned(),
            b => format!("[{}.{b}]", self.project.c_root),
        };
        let all: Vec<String> = links::binders(c).iter().map(full).collect();
        all.join(" ")
    }
}
