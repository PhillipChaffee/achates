//! The templates over a static array of structs ([`RowTable`]): the
//! function that compares a key with an entry, `bsearch`, which calls it
//! through a pointer, and the function that looks a string up with them
//! (`misc/language.c`'s `lang_compare` and `canonicalize`). The port has
//! the search as a loop of its own.

use super::{Site, ops};
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::shape::entry::RowTable;

/// The module of the templates' facts and tactics, and its file.
pub(crate) const MODULE: (&str, &str) = ("Equiv.SimRows", "Equiv/SimRows.lean");

/// What the C side does that compares the `struct bstr` behind one pointer
/// with the string of the entry behind another.
pub(super) const COMPARE: &str = "Mem.alloca do let let let Mem.loadAgg Mem.undefine Mem.store \
    Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg call return Mem.popFrame pure";

/// What the C side does that searches a static array for its argument and
/// returns a string of the entry found, or its argument.
pub(super) const LOOKUP: &str = "Mem.alloca Mem.alloca do Mem.storeAgg UInt.div call let let if!= \
    Mem.undefine Ptr.add Mem.store Ptr.add Mem.load Ptr.add Mem.store Mem.loadAgg set else \
    Mem.loadAgg set return Mem.popFrame pure";

/// What glibc's `bsearch` does (`bits/stdlib-bsearch.h`).
const SEARCH: &str = "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let let let let let \
    Mem.undefine Mem.undefine Mem.undefine Mem.undefine Mem.undefine let Mem.store Mem.store loop \
    Mem.load Mem.load break-if< Mem.load Mem.load UInt.div Mem.store Mem.load Ptr.add Mem.store \
    Mem.load match | | | Mem.store Mem.load if< Mem.load Mem.store else Mem.load if> Mem.load let \
    Mem.store else Mem.load return return Mem.popFrame pure";

/// Whether `c` is glibc's `bsearch`.
pub(super) fn searches(c: &Def) -> bool {
    SEARCH.split_whitespace().eq(ops(&c.body).iter())
}

/// The end of the script of the function that compares.
pub(super) fn compare(s: &Site<'_>) -> Option<String> {
    let (key, entry) = (s.param(0)?, s.param(1)?);
    let body = &s.r_defs.get(s.rust)?.body;
    let (table, text) = s
        .tables
        .values()
        .find_map(|t| Some((t, t.text_of(body)?)))?;
    Some(format!(
        "{}{}sim_row_compare h_{key} h_{entry} rows h_rows text h_text compare {} port {}",
        table.have(s.init),
        table.have_text(text),
        s.callee(0)?,
        s.rust
    ))
}

/// The end of the script of the function that looks up, after the theorem
/// of the search.
pub(super) fn lookup(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let body = &s.r_defs.get(&format!("{}_loop", s.rust))?.body;
    let (table, text) = s
        .tables
        .values()
        .find_map(|t| Some((t, t.text_of(body)?)))?;
    Some(format!(
        "{}{}sim_find_row h_{p} rows h_rows {} {} text h_text search {} port {}",
        table.have(s.init),
        table.have_text(text),
        table.size,
        table.len,
        s.callee(0)?,
        s.rust
    ))
}

/// The search that `caller` makes with `bsearch`: in `table`, with the
/// function of the theorem `compare`, against the port's loop `port`.
pub(super) struct Search<'a> {
    pub(super) caller: &'a Def,
    /// `bsearch`, and its instance arguments.
    pub(super) c: (&'a Def, &'a Linked),
    pub(super) table: &'a RowTable,
    pub(super) compare: &'a Summary,
    pub(super) port: &'a Def,
}

impl Search<'_> {
    /// Its theorem: null and the port's key, or a pointer to an entry and
    /// the string of that entry that the port returns. `init` builds the
    /// static objects. None where the call or the function called is
    /// another.
    pub(super) fn theorem(&self, init: &str) -> Option<Summary> {
        let (c, linked) = self.c;
        let Self {
            caller,
            table,
            compare,
            port,
            ..
        } = self;
        let text = table.text_of(&port.body)?;
        let (size, len) = (table.size, table.len);
        // The call: the table, its entries' size and the function.
        let name = c.name.rsplit('.').next()?;
        let array = table.c.rsplit('.').next()?;
        let call = caller
            .body
            .lines()
            .find(|l| l.contains(&format!(".{name} fuel ")))?;
        let function = call.split_once("(Ptr.fn \"")?.1.split_once("\")")?.0;
        if !call.contains(&format!("Statics.{array} "))
            || !call.contains(&format!(" ({size} : U64) "))
            || function.rsplit('.').next() != Some(compare.name.as_str())
        {
            return None;
        }
        let found = table.found(text, "s_key");
        let (head, rust) = (&linked.head, &port.name);
        let text_of_theorem = format!(
            "theorem {name} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {init} m) \
             (key : Achates.Ptr) (s_key : Aeneas.Std.Slice Aeneas.Std.U8) \
             (h_key : Equiv.BstrIn m key s_key) {} :\n    \
             Equiv.Equal (fun r m' y => Equiv.Unchanged m m' ∧ {found} r y)\n      \
             (fun fuel => {head} fuel key {} ({len} : Achates.U64) ({size} : Achates.U64) \
             (Achates.Ptr.fn \"{function}\")) m\n      \
             ({rust} s_key 0#usize {len}#usize) := by\n  TACTIC\n",
            linked.binders.join(" "),
            table.c
        );
        let tactic = format!(
            "{}{}{}sim_bsearch h_key s_key rows h_rows {size} {len} text h_text compare h_{} \
             found {found} port {rust}",
            compare.have(&[]),
            table.have(init),
            table.have_text(text),
            compare.name
        );
        Summary::of(name, &text_of_theorem, tactic, vec![c.name.clone()], rust)
    }
}

#[cfg(test)]
#[path = "sims_rows_tests.rs"]
mod tests;
