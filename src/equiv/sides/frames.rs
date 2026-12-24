//! The memory after a call, as a theorem's statement says it, where the
//! template's frame is false: a call that may replace a ring buffer
//! ([`rebuffer`]), one that opens a struct on a backend ([`opened`]), and
//! one that may open another inside ([`inner`]).

use super::{Def, Sides, shape};
use crate::equiv::{inner, opened, rebuffer};

impl Sides {
    /// `st`, the statement of `c_def` and the port's `r_def`, with the
    /// frame of what its C side does to the memory past the regions the
    /// template names.
    pub(super) fn frame(&self, st: &mut shape::Statement, c_def: &Def, r_def: &Def) {
        let c = (c_def, &self.c_defs);
        let emitted = (self.own.root.as_str(), &self.c_defs);
        let inside = inner::may_set_destructor(&c_def.name, emitted, &self.own.classes);
        // The ring such a function replaces is of the struct it opens
        // inside, never of an argument.
        if !inside {
            rebuffer::rebuffer(st, c_def, &self.c_defs, &self.relations);
        }
        shape::parents::reached(st, c_def, &self.c_defs);
        opened::open(st, c, r_def, &self.structs, &self.project.r_root);
        if inside {
            inner::frame(st);
        }
    }
}
