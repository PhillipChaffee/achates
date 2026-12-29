//! The memory after a call, as a theorem's statement says it, where the
//! template's frame is false: a call that may replace a ring buffer
//! ([`rebuffer`]), one that opens a struct on a backend ([`opened`]), and
//! one that may open another inside ([`inner`]). And a callee's whole
//! statement, for the contract of a caller.

use super::{Def, Proto, Sides, shape};
use crate::equiv::{carry, errno, inner, nullbstr, opened, rebuffer, special};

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
        shape::strlist::counted(st, c_def, &self.c_defs);
        opened::open(st, c, r_def, &self.structs, &self.project.r_root);
        if inside {
            inner::frame(st);
        }
    }
    /// The statement of the theorem of the C function `c_def` and the
    /// port's `r_def`, named `name`, for the contract of a caller, with the
    /// relations it takes; or why there is none.
    pub(super) fn stated_text(
        &self,
        name: &str,
        (c_def, proto, r_def): (&Def, &Proto, &Def),
        adjacency: bool,
    ) -> Result<(String, Vec<String>), String> {
        let reached = self.reached(&c_def.name, &r_def.name);
        let init = self.project.statics_init();
        let reads = shape::Reads {
            statics: reached.reach.reads_statics.then_some(init.as_str()),
            adjacency,
            errno: errno::kept(self.methods(r_def, &reached.r).as_ref(), c_def),
        };
        let mut st = self
            .statement(name, (c_def, proto, r_def), reads)
            .map_err(|why| format!("no template yet: {why}"))?;
        self.require_backends(&mut st, c_def);
        self.require_handles(&mut st, c_def);
        special::admit(&mut st, (c_def, &self.c_defs), r_def, &self.specials)
            .map_err(|why| format!("no template yet: {why}"))?;
        nullbstr::admit_null(&mut st, c_def, &self.c_defs);
        carry::carry_short(&mut st, c_def, &self.c_defs, &|n| self.bounds_of(n));
        self.frame(&mut st, c_def, r_def);
        Ok((st.text, st.relations))
    }
}
