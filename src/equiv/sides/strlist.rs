//! The script of a search of a list of C strings by calls
//! ([`strloop::script`]): `bstr_find_in_list0` walks a `char **` list and
//! calls a callee of the selection on each string.

use super::{Scripted, Sides};
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::{shape, strloop};

impl Sides {
    /// The script of a search of a list of C strings by calls
    /// ([`strloop::script`]): libc's contracts reach only the callees'
    /// theorems, which take them as arguments. Where it does not fit, why
    /// is the loop's reason, unless a later template fits.
    pub(super) fn strlist_script(
        &self,
        c_def: &Def,
        rust: &str,
        st: &shape::Statement,
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        let own_loop = c_def.recursive() || c_def.body.contains("Fuel.mk");
        let given = !linked.emitted.is_empty() || linked.stated || !linked.host.is_empty();
        if !own_loop || given || !reach.axioms.is_empty() {
            return None;
        }
        let summaries = self.summaries(c_def);
        let script = strloop::rust_args(&st.text, rust)
            .ok_or_else(|| "the statement's Rust call has no arguments to read".to_owned())
            .and_then(|args| {
                strloop::script(
                    c_def,
                    rust,
                    &st.passed,
                    &args,
                    &summaries,
                    &self.c_defs,
                    &self.r_defs,
                )
            });
        match script {
            Ok(script) => {
                reach.c_loop = CLoop::Template;
                let mut s = Scripted::of(script, &summaries);
                s.imports.insert(strloop::MODULE.0.to_owned());
                Some(s)
            }
            Err(why) => {
                reach.c_loop = CLoop::NoTemplate(format!("a walk of a list of C strings: {why}"));
                None
            }
        }
    }
}
