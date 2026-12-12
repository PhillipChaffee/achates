//! The hypothesis that a struct argument's member points to the object of
//! the outside world its port's handle names ([`crate::equiv::handles`]),
//! where the theorem reaches a call that hands the member on.

use std::collections::BTreeMap;

use super::{Def, Port, Record, Relation, Sides, lean, shape};
use crate::equiv::handles::{self, HandleArg};

/// Adds the relations of the members of `host` (the port's struct `rt`)
/// that point to an object of the outside world to `relations`, once
/// each, and their predicates to `found` under `rel`, the full name of
/// the struct's relation; `ns` is the namespace they are written in.
pub(super) fn relate(
    relations: &mut Vec<Relation>,
    found: &mut BTreeMap<String, Vec<HandleArg>>,
    host: &Record,
    rt: &str,
    port: &Port<'_>,
    rel: &str,
    ns: &str,
) {
    for (r, h) in handles::relations(host, rt, port.text, port.root, ns) {
        if !relations.iter().any(|x| x.name == r.name) {
            relations.push(r);
        }
        let hs = found.entry(rel.to_owned()).or_default();
        if !hs.contains(&h) {
            hs.push(h);
        }
    }
}

impl Sides {
    /// Adds to `st`, for each struct argument whose struct has a member
    /// that points to an object of the outside world, the predicate that
    /// names it, where `c_def` or a function of its own file it calls
    /// (which its proof unfolds) calls a callee the member is handed to.
    pub(super) fn require_handles(&self, st: &mut shape::Statement, c_def: &Def) {
        if self.handles.is_empty() {
            return;
        }
        let reached = lean::reach(&self.c_defs, &c_def.name, &[]);
        let bodies: Vec<&str> = reached
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .map(|d| d.body.as_str())
            .chain([c_def.body.as_str()])
            .collect();
        for (rel, hs) in &self.handles {
            for h in hs.iter().filter(|h| handles::calls_any(&bodies, h.calls)) {
                let Some(why) = handles::require(&mut st.text, rel, h) else {
                    continue;
                };
                if !st.relations.contains(&h.pred) {
                    st.relations.push(h.pred.clone());
                }
                st.preconditions.push(why);
            }
        }
    }
}
