//! Which C functions may open another struct on a backend, inside the
//! call: `stream_slice.c`'s `open2`, which opens the stream it cuts, and
//! everything that reaches `stream_create_instance`. The struct opened
//! inside may be on any backend, and `stream_aes_ctr.c`'s `open2` sets a
//! destructor on its record. `Equiv.Opened` and `Equiv.Rebuffered`, which
//! say that no block a call leaves has one, are false of such a function:
//! its theorem states its memory after by `Equiv.OpenedInner`
//! (`Equiv/Dtor.lean`).

use std::collections::{BTreeMap, BTreeSet};

use super::lean::{self, Def};
use super::links;
use super::opened;
use super::shape::Statement;

/// The module of the frame, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.Dtor", "Equiv/Dtor.lean");

/// The frame of a function that opens a struct and may open another inside,
/// before the struct's name.
pub(crate) const OPENED: &str = "Equiv.OpenedInner m m' ";

/// The talloc call that sets a destructor.
const SETTER: &str = "Talloc.ta_set_destructor ";

/// Whether the C function `name` may leave a block with a destructor: it
/// sets one, or a callee does, or a function of the selection that it or a
/// callee calls through a pointer or a prototype. `defs` are the
/// selection's emitted definitions under the namespace `root`, `classes`
/// its `Ext.` classes with the C function each stands for.
pub(crate) fn may_set_destructor(
    name: &str,
    (root, defs): (&str, &BTreeMap<String, Def>),
    classes: &BTreeMap<String, String>,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = vec![name.to_owned()];
    while let Some(n) = todo.pop() {
        for d in lean::reach(defs, &n, &[])
            .into_iter()
            .filter(|r| seen.insert(r.clone()))
            .filter_map(|r| defs.get(&r))
        {
            if d.body.contains(SETTER) {
                return true;
            }
            todo.extend(
                links::binders(d)
                    .iter()
                    .filter_map(|c| classes.get(c))
                    .map(|key| format!("{root}.{key}")),
            );
        }
    }
    false
}

/// `st`, the statement of a function that may open another struct inside
/// the call, with the frame that allows the destructor it may leave.
pub(crate) fn frame(st: &mut Statement) {
    st.text = st.text.replacen(opened::OPENED, OPENED, 1);
}

#[cfg(test)]
#[path = "inner_tests.rs"]
mod tests;
