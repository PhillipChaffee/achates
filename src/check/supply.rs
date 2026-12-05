//! What the check gives an emitted definition for the functions it takes as
//! parameters: a model of the check, the function's own emitted definition,
//! or a stand-in that stops as unsupported when it is reached.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::check::harness;
use crate::emit::project::{emitted, ext_class};
use crate::emit::{Analysis, Row, names};

/// A function outside the selection that the check supplies a model for.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ExtModel {
    pub(crate) name: &'static str,
    pub(crate) lean: &'static str,
    /// The Lean type the model has; a C declaration that maps to another
    /// type is not this function.
    sig: &'static str,
    pub(crate) what: &'static str,
}

pub(crate) const EXT_MODELS: &[ExtModel] = &[
    ExtModel {
        name: "vsnprintf",
        lean: "AchatesCheck.Printf.vsnprintf",
        sig: "Ptr → U64 → Ptr → Ptr → M I32",
        what: "C vsnprintf in the C locale for the conversions d i u o x X c s f F %, with glibc's spelling of infinities and NaNs; other conversions are unsupported",
    },
    ExtModel {
        name: "vsscanf",
        lean: "AchatesCheck.Scanf.vsscanf",
        sig: "Ptr → Ptr → Ptr → M I32",
        what: "C vsscanf in the C locale for the conversions d i u o x X c s n and %, with C23's %i; floating-point conversions and the cases where glibc and C differ are unsupported",
    },
    ExtModel {
        name: "strncasecmp",
        lean: "AchatesCheck.Models.strncasecmp",
        sig: "Ptr → Ptr → U64 → M I32",
        what: "POSIX strncasecmp in the C locale, returning the difference of the lower-cased bytes as glibc does",
    },
    ExtModel {
        name: "strcasecmp",
        lean: "AchatesCheck.Models.strcasecmp",
        sig: "Ptr → Ptr → M I32",
        what: "POSIX strcasecmp in the C locale, returning the difference of the lower-cased bytes as glibc does",
    },
    ExtModel {
        name: "memrchr",
        lean: "AchatesCheck.Models.memrchr",
        sig: "Ptr → I32 → U64 → M Ptr",
        what: "GNU memrchr",
    },
    ExtModel {
        name: "mp_log2",
        lean: "AchatesCheck.Models.mp_log2",
        sig: "U32 → M U32",
        what: "mpv's mp_log2 (common/common.c)",
    },
    ExtModel {
        name: "mp_round_next_power_of_2",
        lean: "AchatesCheck.Models.mp_round_next_power_of_2",
        sig: "U32 → M U32",
        what: "mpv's mp_round_next_power_of_2 (common/common.c)",
    },
    ExtModel {
        name: "strtoll",
        lean: "AchatesCheck.Models.strtoll",
        sig: "Ptr → Ptr → I32 → M I64",
        what: "glibc's __isoc23_strtoll, which the compiled C calls for strtoll: C23 strtoll with the 0b prefix; errno is not modelled",
    },
    ExtModel {
        name: "mp_msg",
        lean: "AchatesCheck.Models.mp_msg",
        sig: "Ptr → I32 → Ptr → List VArg → M Unit",
        what: "mpv's mp_msg (common/msg.c) on mp_null_log, the log every stream of the check has: nothing happens; another log or a negative level is unsupported",
    },
    ExtModel {
        name: "mp_cancel_test",
        lean: "AchatesCheck.Models.mp_cancel_test",
        sig: "Ptr → M Bool",
        what: "mpv's mp_cancel_test (misc/thread_tools.c) without a cancel object: false; with one it is unsupported",
    },
    ExtModel {
        name: "ta_xmemdup",
        lean: "AchatesCheck.Models.ta_xmemdup",
        sig: "Ptr → Ptr → U64 → M Ptr",
        what: "talloc's ta_xmemdup (ta/ta_utils.c)",
    },
];

/// How one function an emitted definition takes as a parameter is supplied.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum How {
    Model(&'static ExtModel),
    /// A function of the selection, emitted but taken as a parameter (it is
    /// reached through a pointer from a file that cannot import it): its
    /// own definition.
    Own,
    /// Nothing the check has: an input that reaches it ends as unsupported
    /// with this text, and is not compared.
    Stub(String),
}

/// The decision for every function the targets take as a parameter. One
/// decision per function for the whole run, because the driver has one
/// instance of each class.
#[derive(Debug, Default)]
pub(crate) struct Supply {
    decided: BTreeMap<String, How>,
    /// The functions supplied by their own definition, each after what it
    /// needs.
    own: Vec<String>,
}

/// What one function's definition is given, for the report.
#[derive(Debug, Default)]
pub(crate) struct Needs {
    pub(crate) models: Vec<&'static ExtModel>,
    pub(crate) own: Vec<String>,
    pub(crate) stubs: Vec<String>,
}

/// How deep calls through pointers among a group of definitions that reach
/// each other go before the model stops as unsupported.
const DEPTH: usize = 8;

/// The instances of a group of definitions that reach each other through
/// pointers: a structure with one of each, defined by recursion on the
/// depth of such calls, each level given the one below.
fn group_instances(
    inst: &mut String,
    root: &str,
    a: &Analysis,
    n: usize,
    adj: &str,
    rows: &[&Row],
    def: &dyn Fn(&Row) -> String,
) {
    let sig = |r: &Row| {
        a.world
            .exts
            .get(&r.key)
            .and_then(|x| x.as_ref().ok())
            .cloned()
            .unwrap_or_default()
    };
    let _ = writeln!(inst, "structure Group{n} where");
    for (i, r) in rows.iter().enumerate() {
        let _ = writeln!(inst, "  f{i} : {}", sig(r));
    }
    let stops: Vec<String> = rows
        .iter()
        .map(|r| {
            let b = blanks(&sig(r));
            let body =
                "unsupported \"calls through pointers nested deeper than the check follows\"";
            if b.is_empty() {
                body.to_owned()
            } else {
                format!("fun{b} => {body}")
            }
        })
        .collect();
    let _ = writeln!(
        inst,
        "def group{n} {adj}: Nat → Group{n}\n  | 0 => ⟨{}⟩\n  | d + 1 =>\n    let r := group{n} d",
        stops.join(", ")
    );
    for (i, r) in rows.iter().enumerate() {
        let _ = writeln!(inst, "    letI : {root}.{} := ⟨r.f{i}⟩", ext_class(&r.key));
    }
    let defs: Vec<String> = rows.iter().map(|r| def(r)).collect();
    let _ = writeln!(inst, "    ⟨{}⟩", defs.join(", "));
    for (i, r) in rows.iter().enumerate() {
        let _ = writeln!(
            inst,
            "instance {adj}: {root}.{} := ⟨(group{n} {DEPTH}).f{i}⟩",
            ext_class(&r.key)
        );
    }
}

/// The parameters of the Lean type `sig`, as that many `_`.
fn blanks(sig: &str) -> String {
    " _".repeat(sig.matches('→').count())
}

impl Supply {
    /// Decides how `e` is supplied; false when it has no Lean type, so that
    /// not even a stand-in can be written.
    pub(crate) fn provide(&mut self, a: &Analysis, e: &str, open: &mut Vec<String>) -> bool {
        if self.decided.contains_key(e) {
            return true;
        }
        let Some(Ok(arrow)) = a.world.exts.get(e) else {
            return false;
        };
        let how = EXT_MODELS
            .iter()
            .find(|m| m.name == e && m.sig == arrow)
            .map_or_else(|| self.own_or_stub(a, e, open), How::Model);
        if how == How::Own && !self.own.iter().any(|o| o == e) {
            self.own.push(e.to_owned());
        }
        self.decided.entry(e.to_owned()).or_insert(how);
        true
    }

    /// The decision for a function the check has no model for. One that
    /// reaches itself through pointers is supplied all the same: its group
    /// is defined by recursion on the depth of such calls ([`Self::instances`]).
    fn own_or_stub(&mut self, a: &Analysis, e: &str, open: &mut Vec<String>) -> How {
        let Some(row) = a.rows.iter().find(|r| r.key == e) else {
            return How::Stub(format!("the check has no model of {e}"));
        };
        if !emitted(row) {
            return How::Stub(format!("{e} is not emitted"));
        }
        open.push(e.to_owned());
        let ok = row
            .res
            .exts
            .iter()
            .all(|x| open.contains(x) || self.provide(a, x, open));
        open.pop();
        if ok {
            How::Own
        } else {
            How::Stub(format!("{e} needs a function without a Lean type"))
        }
    }

    /// For each function supplied by its own definition, the others of
    /// them it reaches through pointers.
    fn reaches(&self, a: &Analysis) -> BTreeMap<String, BTreeSet<String>> {
        let deps = |e: &str| -> Vec<&String> {
            a.rows
                .iter()
                .find(|r| r.key == e)
                .map(|r| r.res.exts.iter().filter(|x| self.own.contains(x)).collect())
                .unwrap_or_default()
        };
        let reach = |from: &str| -> BTreeSet<String> {
            let mut seen = BTreeSet::new();
            let mut todo = deps(from);
            while let Some(x) = todo.pop() {
                if seen.insert(x.clone()) {
                    todo.extend(deps(x));
                }
            }
            seen
        };
        self.own.iter().map(|e| (e.clone(), reach(e))).collect()
    }

    /// The functions supplied by their own definition, in groups that reach
    /// each other through pointers, each group after the groups it needs.
    fn groups(&self, a: &Analysis) -> Vec<Vec<String>> {
        let reaches = self.reaches(a);
        let each_other = |x: &String, e: &String| {
            x == e
                || (reaches.get(e).is_some_and(|r| r.contains(x))
                    && reaches.get(x).is_some_and(|r| r.contains(e)))
        };
        let mut done: BTreeSet<String> = BTreeSet::new();
        let mut out = Vec::new();
        loop {
            let before = done.len();
            for e in &self.own {
                let Some(mine) = reaches.get(e).filter(|_| !done.contains(e)) else {
                    continue;
                };
                let group: Vec<String> = self
                    .own
                    .iter()
                    .filter(|x| each_other(x, e))
                    .cloned()
                    .collect();
                if mine.iter().all(|x| done.contains(x) || group.contains(x)) {
                    done.extend(group.iter().cloned());
                    out.push(group);
                }
            }
            if done.len() == before {
                return out;
            }
        }
    }

    /// Everything the definition of `row` is given, with what the
    /// definitions among it are given in turn.
    pub(crate) fn needs(&self, a: &Analysis, row: &Row) -> Needs {
        let mut out = Needs::default();
        let mut seen = BTreeSet::new();
        let mut todo: Vec<&String> = row.res.exts.iter().collect();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.decided.get(e) {
                Some(How::Model(m)) => out.models.push(m),
                Some(How::Own) => {
                    out.own.push(e.clone());
                    if let Some(r) = a.rows.iter().find(|r| r.key == *e) {
                        todo.extend(&r.res.exts);
                    }
                }
                Some(How::Stub(_)) => out.stubs.push(e.clone()),
                None => {}
            }
        }
        out.models.sort_by_key(|m| m.name);
        out.own.sort();
        out.stubs.sort();
        out
    }

    /// `Check/Instances.lean`: an instance of the class of every function
    /// decided on. Models and stand-ins first, then the definitions, each
    /// after what it needs; one that takes `Adjacency` passes on the answer
    /// of the function it is supplied to.
    pub(crate) fn instances(&self, root: &str, a: &Analysis) -> String {
        let mut inst = format!(
            "import {root}\nimport AchatesCheck\n\n/-! What `achates check` supplies for the functions the emitted code\ntakes as parameters. Written by `achates check`; do not edit. -/\n\nopen Achates\n\n"
        );
        for (e, how) in &self.decided {
            let class = ext_class(e);
            match how {
                How::Model(m) => {
                    let _ = writeln!(inst, "instance : {root}.{class} := ⟨{}⟩", m.lean);
                }
                How::Stub(why) => {
                    let sig = a.world.exts.get(e).and_then(|x| x.as_ref().ok());
                    let blanks = blanks(sig.map_or("", String::as_str));
                    let body = format!("unsupported {why:?}");
                    let _ = writeln!(
                        inst,
                        "instance : {root}.{class} := ⟨{}⟩",
                        if blanks.is_empty() {
                            body
                        } else {
                            format!("fun{blanks} => {body}")
                        }
                    );
                }
                How::Own => {}
            }
        }
        for (n, group) in self.groups(a).into_iter().enumerate() {
            let rows: Vec<&Row> = group
                .iter()
                .filter_map(|e| a.rows.iter().find(|r| r.key == *e))
                .collect();
            let adj = if rows.iter().any(|r| r.res.adjacency) {
                "[Adjacency] "
            } else {
                ""
            };
            let def = |r: &Row| {
                format!(
                    "{root}.{}.{} {}",
                    r.module,
                    names::ident(&r.name),
                    harness::FUEL
                )
            };
            match rows.as_slice() {
                [r] if !r.res.exts.contains(&r.key) => {
                    let _ = writeln!(
                        inst,
                        "instance {adj}: {root}.{} := ⟨{}⟩",
                        ext_class(&r.key),
                        def(r)
                    );
                }
                _ => group_instances(&mut inst, root, a, n, adj, &rows, &def),
            }
        }
        inst
    }
}
