//! The relations of the C structs the paired C functions take by pointer
//! and of the Rust structs their counterparts take there, and the module
//! that holds them.

use std::collections::{BTreeMap, BTreeSet};

use anyhow::Result;

use super::closings::{Around, Dispatching};
use super::{Port, Record, Relation, Sides, addressed, handles, pointers, short_name, structs};
use crate::equiv::byvalue;
use crate::equiv::dispatch;
use crate::equiv::shape::StructArg;

impl Sides {
    /// Relates each C struct a paired C function takes a pointer to and
    /// the Rust struct its counterpart takes there, from the layouts of
    /// `records` and the Aeneas file `text`.
    pub(super) fn relate(&mut self, records: &BTreeMap<String, Record>, text: &str) {
        let c_of: BTreeMap<String, String> = self
            .emitted
            .iter()
            .filter_map(|(lean, e)| Some((self.names_of(e)?.2, lean.clone())))
            .collect();
        let (wanted, returned) = self.asked();
        let addressed = addressed(&self.c_defs);
        let targets = self.targets(&addressed);
        let port = Port {
            text,
            root: &self.project.r_root,
            defs: &self.r_defs,
            c_of: &c_of,
            addressed: &addressed,
        };
        let ns = self.project.namespace();
        let mut hosts = Vec::new();
        for (tag, rt) in wanted {
            let host = records
                .get(&tag)
                .ok_or_else(|| format!("no layout of `struct {tag}` from clang"));
            let made = host.and_then(|r| Ok((r, structs::relation(r, &rt, &port)?)));
            let arg = made.map(|(host, rel)| {
                let arg = StructArg {
                    rel: format!("{ns}.{}", rel.name),
                    rust: format!("{}.{rt}", self.project.r_root),
                    size: rel.size,
                    apart: format!("{ns}.{}", rel.apart),
                    own: rel.own.as_ref().map(|o| format!("{ns}.{o}")),
                    backends: BTreeMap::new(),
                };
                self.relations.push(rel.clone());
                if returned.contains(&tag) {
                    let value = value_of(&rel, &arg, &ns, &mut self.relations);
                    self.structs
                        .relations
                        .insert((byvalue::key(&tag), rt.clone()), value);
                }
                let (relations, found) = (&mut self.relations, &mut self.handles);
                handles::relate(relations, found, host, &rt, &port, &arg.rel, &ns);
                let backends = pointers::backends(records, host, &rt, &port, &ns, relations);
                let target = |k: &str| targets.get(k).cloned();
                for (m, text) in dispatch::members(&rel, &arg.rust, &backends, &ns, &target) {
                    let name = short_name(&m.pred).to_owned();
                    let maps = BTreeMap::new();
                    let (apart, own, size) = (String::new(), None, 0);
                    self.relations.push(Relation {
                        name,
                        apart,
                        own,
                        text,
                        maps,
                        size,
                    });
                    self.dispatch.push(m.clone());
                    let arg = StructArg {
                        backends: backends.clone(),
                        ..arg.clone()
                    };
                    hosts.push(Dispatching {
                        record: host,
                        rel: rel.clone(),
                        arg,
                        rust: rt.clone(),
                        member: m,
                    });
                }
                StructArg { backends, ..arg }
            });
            self.structs.relations.insert((tag, rt), arg);
        }
        let around = Around {
            records,
            targets: &targets,
            port: &port,
        };
        (self.cycles, self.closings) = self.close_cycles(&hosts, &around);
        let chains = self.chain_relations();
        self.relations.extend(chains);
        for ((tag, rt), arg) in &self.structs.relations {
            let Some(host) = records.get(tag).filter(|_| arg.is_ok()) else {
                continue;
            };
            let made = crate::equiv::special::relate(host, rt, &port, &self.relations, &ns);
            if let Some((relation, sp)) = made {
                self.relations.extend(relation);
                self.specials.push(sp);
            }
        }
    }

    /// Each C struct a paired C function takes a pointer to, by its tag,
    /// with the Rust type its counterpart takes there, and the tags of the
    /// structs such a function returns by value.
    fn asked(&self) -> (BTreeSet<(String, String)>, BTreeSet<String>) {
        let mut wanted = BTreeSet::new();
        let mut returned = BTreeSet::new();
        for e in self.emitted.values() {
            let Some((file, function, rust)) = self.names_of(e) else {
                continue;
            };
            let base = file.rsplit('/').next().unwrap_or(&file).to_owned();
            let (Some(proto), Some(r_def)) =
                (self.protos.get(&(base, function)), self.r_defs.get(&rust))
            else {
                continue;
            };
            for (ir, (_, rt)) in proto.params.iter().zip(&r_def.params) {
                if let Some(tag) = structs::pointee_tag(ir) {
                    wanted.insert((tag.to_owned(), rt.clone()));
                }
            }
            returned.extend(byvalue::tag(&proto.ret).map(ToOwned::to_owned));
        }
        (wanted, returned)
    }

    /// The module of the relations, if there are any.
    pub(super) fn structs_text(&self) -> Option<String> {
        if self.relations.is_empty() {
            return None;
        }
        let mut imports = crate::equiv::ring::imports(&self.relations, self.project.rust_library());
        if self
            .relations
            .iter()
            .any(|r| r.text.contains("Equiv.Host."))
        {
            imports.push(crate::equiv::handles::MODULE.to_owned());
        }
        if self
            .relations
            .iter()
            .any(|r| r.text.contains(crate::equiv::special::ARRAY))
        {
            imports.push(crate::equiv::special::MODULE.0.to_owned());
        }
        if self
            .relations
            .iter()
            .any(|r| crate::equiv::arrays::named(&r.text))
        {
            imports.push(crate::equiv::arrays::MODULE.0.to_owned());
        }
        if self.relations.iter().any(|r| byvalue::named(&r.text)) {
            imports.push(byvalue::MODULE.0.to_owned());
        }
        Some(structs::module(
            &imports,
            &self.project.namespace(),
            self.relations.iter(),
        ))
    }

    /// Writes the module of the relations, or removes one a run before
    /// wrote when there are none now.
    pub(crate) fn write_structs(&self) -> Result<()> {
        let file = self.project.structs_file();
        match self.structs_text() {
            Some(text) => {
                if let Some(dir) = file.parent() {
                    std::fs::create_dir_all(dir)?;
                }
                std::fs::write(&file, text)?;
            }
            None if file.exists() => std::fs::remove_file(&file)?,
            None => {}
        }
        Ok(())
    }
}

/// The relation of the value of a struct a C function returns, whose
/// relation in memory is `rel` (`arg`), added to `relations`.
fn value_of(
    rel: &Relation,
    arg: &StructArg,
    ns: &str,
    relations: &mut Vec<Relation>,
) -> Result<StructArg, String> {
    let value = byvalue::relation(rel)?;
    let out = StructArg {
        rel: format!("{ns}.{}", value.name),
        apart: String::new(),
        own: None,
        ..arg.clone()
    };
    relations.push(value);
    Ok(out)
}
