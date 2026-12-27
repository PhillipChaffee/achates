//! The templates whose proof takes one step of the C side and of the port
//! at a time (`Equiv/Sim.lean`). The other templates run the C side
//! through the simplifier, which goes over what is left of the function
//! after every step; these keep the rest as it is, so they take functions
//! with many steps, a call only one side makes, or a loop inside a loop.
//!
//! Each template is a tactic of a module under `equiv/Equiv` that has a
//! step for each operation of the C side, in order. So a template takes
//! the functions whose arguments pass as it says and whose C side does
//! that list of operations ([`ops`]); the locals' names, the constants and
//! the functions called may be any. A function called is a step by its
//! theorem.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use super::{Row, Scripted, Sides, asprintf, cache, loops, sha256};
use crate::equiv::blocks::with_block;
use crate::equiv::calls::{self, Summary};
use crate::equiv::cstr_views;
use crate::equiv::ended::with_nul;
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::entry::RowTable;
use crate::equiv::shape::strlist;
use crate::equiv::shape::{Passed, Statement};

#[path = "sims_match.rs"]
pub(super) mod parts;

#[path = "sims_rows.rs"]
pub(super) mod rows;

#[path = "sims_ends.rs"]
mod ends;

#[path = "sims_escape.rs"]
pub(super) mod escape;

#[path = "sims_writer.rs"]
pub(super) mod writer;

#[path = "sims_text.rs"]
pub(super) mod text;

#[path = "sims_scan.rs"]
pub(super) mod scan;

#[path = "sims_percent.rs"]
pub(super) mod percent;

#[path = "sims_columns.rs"]
pub(super) mod columns;

#[path = "sims_known.rs"]
pub(super) mod known;

#[path = "sims_null.rs"]
pub(super) mod null;

#[path = "sims_listed.rs"]
pub(super) mod listed;

#[path = "sims_lists.rs"]
pub(super) mod lists;

#[path = "sims_guess.rs"]
pub(super) mod guess;
#[path = "sims_hand_on.rs"]
pub(super) mod hand_on;

#[path = "sims_hash.rs"]
pub(super) mod hash;

#[path = "sims_lang.rs"]
pub(super) mod lang;

#[path = "sims_name.rs"]
pub(super) mod name;

#[path = "sims_normal.rs"]
pub(super) mod normal;

#[path = "sims_save.rs"]
pub(super) mod save;

#[path = "sims_seed.rs"]
pub(super) mod seed;
#[path = "sims_stolen.rs"]
pub(super) mod stolen;

#[path = "sims_split.rs"]
pub(super) mod split;

#[path = "sims_unescape.rs"]
pub(super) mod unescape;

#[path = "sims_width.rs"]
pub(super) mod width;

/// The module of the templates that look for the parts of a path in
/// place.
pub(super) const PATHS: &str = "Equiv.SimCStr";

/// The module of the template that decodes a string character by
/// character.
pub(super) const UTF8: &str = "Equiv.SimUtf8";

/// The module of the template that cuts a copy of a C string in place.
pub(super) const COPY: &str = "Equiv.SimCopy";

/// The module of the template that fills a `struct bstr` of its own with
/// talloc memory.
pub(super) const FILL: &str = "Equiv.SimFill";

/// Which functions a template takes.
enum Takes {
    /// Those whose arguments pass so, in order, and whose C side does
    /// these operations, a word for each ([`ops`]).
    Exact(&'static [Passed], &'static str),
    /// Those it says, from how the arguments pass and the C side's
    /// operations.
    Class(fn(&[Passed], &[String]) -> bool),
}

impl Takes {
    fn takes(&self, passed: &[Passed], ops: &[String]) -> bool {
        match self {
            Self::Exact(kinds, words) => {
                *kinds == passed && words.split_whitespace().eq(ops.iter())
            }
            Self::Class(takes) => takes(passed, ops),
        }
    }
}

/// A template: the functions it takes, and how its tactic is called.
struct Template {
    module: &'static str,
    takes: Takes,
    /// The C side may compare two pointers, which the layout may answer
    /// (`Achates.Adjacency`): the template shows that both point into one
    /// block, where the answer is the offsets', or leaves the comparison
    /// to a callee's theorem.
    layout: bool,
    /// The script needs where in its argument the view a callee returns
    /// starts ([`cstr_views::tail_in_have`]). A callee that takes a
    /// position from the end (`bstr_cut`) has no such theorem.
    tails: bool,
    /// A callee's theorem with the facts the script needs besides: where
    /// the view it returns lies ([`with_block`]), and in some templates
    /// more, as where that view ends ([`with_end`]).
    facts: fn(&Summary) -> Summary,
    /// The script names each string literal of the C side
    /// ([`Site::text_facts`]), so it does not match them with the port's.
    texts: bool,
    /// The functions the C side calls that have no port of their own, by
    /// their names in C, whose definitions the script unfolds.
    unfolded: &'static [&'static str],
    /// The end of the script, after the callees' theorems; none where the
    /// port or a callee does not fit.
    tactic: fn(&Site<'_>) -> Option<String>,
}

impl Template {
    /// The functions `missing` have no theorem to be a step by: as they
    /// are if the script unfolds each, none otherwise.
    fn unfolded(&self, missing: Vec<String>) -> Option<Vec<String>> {
        missing
            .iter()
            .all(|n| self.unfolded.iter().any(|u| n.ends_with(&format!(".{u}"))))
            .then_some(missing)
    }
}

const TEMPLATES: [Template; 37] = [
    Template {
        module: PATHS,
        takes: Takes::Exact(
            &[Passed::Bstr],
            "Mem.alloca Mem.alloca do Mem.storeAgg Mem.undefine Mem.loadAgg call Mem.store \
              Mem.load if< Mem.loadAgg return Mem.loadAgg Mem.load SInt.add Ptr.add Mem.load call \
              return Mem.popFrame pure",
        ),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: after_last,
    },
    Template {
        module: PATHS,
        takes: Takes::Exact(&[Passed::CStr], "let call call Agg.get return"),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: start_of,
    },
    Template {
        module: PATHS,
        takes: Takes::Exact(
            &[Passed::CStr],
            "Mem.alloca do let Mem.store call Ptr.diff Ptr.add Mem.store Ptr.add Mem.load if== \
              call return Mem.loadAgg return Mem.popFrame pure",
        ),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: measured,
    },
    Template {
        module: UTF8,
        takes: Takes::Exact(
            &[Passed::Bstr],
            "Mem.alloca do Mem.storeAgg loop Ptr.add Mem.load break-if!= Mem.loadAgg call if< \
              Mem.load Ptr.add Mem.load let call let let if> Ptr.add Mem.load set< if let loop \
              break-if< let once Ptr.add Mem.load if≥ Ptr.add Mem.load return Mem.load Ptr.add \
              Mem.load let if!= set break break-if let SInt.add set return return Mem.popFrame \
              pure",
        ),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: validated,
    },
    Template {
        module: COPY,
        takes: Takes::Exact(
            &[Passed::CStr],
            "let call if return Talloc.ta_xstrdup let Ptr.add let loop break-if!= Libc.strchr \
              set if!= let Mem.store Ext.mkdir.call if!= let Ptr.add set let Mem.store \
              Talloc.ta_free pure",
        ),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: directories,
    },
    Template {
        module: FILL,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::Bstr],
            "Mem.alloca Mem.alloca Mem.alloca Mem.alloca Mem.alloca do let Mem.storeAgg \
              Mem.store Ptr.add Mem.zero Mem.loadAgg Mem.storeAgg Mem.load let loop Ptr.add \
              Mem.load break-if!= Mem.loadAgg call let if< Mem.undefine Mem.store Mem.load \
              Ptr.diff Ptr.add Mem.store Mem.loadAgg call Mem.load Ptr.add Mem.load call Mem.load \
              Ptr.add Mem.store Ptr.add Mem.load let Mem.store Mem.load set Mem.load if!= \
              Mem.loadAgg return Mem.load Ptr.ne if Mem.undefine Mem.store Mem.load Ptr.diff \
              Ptr.add Mem.store Mem.loadAgg call Mem.loadAgg return Mem.popFrame pure",
        ),
        layout: true,
        tails: true,
        facts: with_end,
        texts: false,
        unfolded: &[],
        tactic: filled,
    },
    Template {
        module: rows::MODULE.0,
        takes: Takes::Exact(&[Passed::BstrRead, Passed::Entry], rows::COMPARE),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: rows::compare,
    },
    Template {
        module: rows::MODULE.0,
        takes: Takes::Exact(&[Passed::Bstr], rows::LOOKUP),
        layout: false,
        tails: true,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: rows::lookup,
    },
    Template {
        module: escape::MODULE,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::TaBstr, Passed::BstrRef],
            escape::OPS,
        ),
        layout: false,
        tails: false,
        facts: |h| with_nul(with_block(h)),
        texts: false,
        unfolded: &[],
        tactic: escape::escape,
    },
    Template {
        module: text::MODULE,
        takes: Takes::Exact(&[Passed::CStr], text::DECODE),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: text::decode,
    },
    Template {
        module: text::COPIES,
        takes: Takes::Exact(&[Passed::Parent, Passed::CStr], text::COPIED),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: text::copied,
    },
    Template {
        module: text::GROWN,
        takes: Takes::Exact(&[Passed::Parent, Passed::Bstr], text::REST),
        layout: false,
        tails: false,
        facts: text::made,
        texts: false,
        unfolded: &[],
        tactic: text::rest,
    },
    Template {
        module: text::GROWN,
        takes: Takes::Exact(&[Passed::Parent, Passed::Bstr], text::EITHER),
        layout: false,
        tails: false,
        facts: text::made,
        texts: false,
        unfolded: &[],
        tactic: text::either,
    },
    Template {
        module: scan::MODULE,
        takes: Takes::Exact(&[Passed::Bstr], scan::OPS),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: scan::scan,
    },
    Template {
        module: percent::MODULE,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::CStr, Passed::OptStr],
            percent::OPS,
        ),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &["ta_oom_p"],
        tactic: percent::percent,
    },
    Template {
        module: listed::MODULE,
        takes: Takes::Exact(&[Passed::Parent, Passed::CStr], listed::OPS),
        layout: true,
        tails: false,
        facts: text::made,
        texts: false,
        unfolded: &[],
        tactic: listed::listed,
    },
    Template {
        module: known::MODULE,
        takes: Takes::Exact(&[Passed::Scalar], known::OPS),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: known::known,
    },
    Template {
        module: columns::MODULE,
        takes: Takes::Exact(&[Passed::Cursor, Passed::Columns], columns::OPS),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: columns::columns,
    },
    Template {
        module: lists::WORLD,
        takes: Takes::Exact(&[], lists::KNOWN),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: lists::known,
    },
    Template {
        module: lists::WORLD,
        takes: Takes::Exact(&[], lists::OTHER),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: lists::other,
    },
    Template {
        module: lists::TABLES,
        takes: Takes::Exact(&[Passed::Scalar], lists::COLLECT),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: lists::collect,
    },
    Template {
        module: lists::TABLES,
        takes: Takes::Exact(&[Passed::CStr], lists::FIND),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: lists::find,
    },
    Template {
        module: lists::SHOWN,
        takes: Takes::Exact(&[Passed::Dropped], lists::SHOW),
        layout: false,
        tails: false,
        facts: with_block,
        texts: true,
        unfolded: &[],
        tactic: lists::show,
    },
    Template {
        module: guess::MODULE,
        takes: Takes::Class(guess::takes),
        layout: false,
        tails: false,
        facts: with_block,
        texts: true,
        unfolded: &[],
        tactic: guess::guess,
    },
    Template {
        module: split::MODULE,
        takes: Takes::Exact(&[Passed::Bstr, Passed::BstrOut], split::OPS),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: split::split,
    },
    Template {
        module: split::CHAR_MODULE,
        takes: Takes::Exact(
            &[Passed::Bstr, Passed::BstrOut, Passed::Scalar],
            split::CHAR_OPS,
        ),
        layout: false,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: split::split_char,
    },
    Template {
        module: hand_on::MODULE,
        takes: Takes::Class(hand_on::takes),
        layout: true,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: hand_on::hand_on,
    },
    Template {
        module: stolen::MODULE,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::Struct, Passed::Bstr, Passed::CStr],
            stolen::OPS,
        ),
        layout: true,
        tails: false,
        facts: with_block,
        texts: false,
        unfolded: &[],
        tactic: stolen::steal,
    },
    Template {
        module: unescape::MODULE.0,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::TaBstr, Passed::BstrRef],
            unescape::OPS,
        ),
        layout: true,
        tails: false,
        facts: |h| unescape::with_moved(with_block(h)),
        texts: false,
        unfolded: &[],
        tactic: unescape::around,
    },
    Template {
        module: parts::MODULE,
        takes: Takes::Exact(&[Passed::StrList, Passed::CStr], parts::OPS),
        layout: false,
        tails: false,
        facts: parts::as_stated,
        texts: false,
        unfolded: &["ta_oom_p"],
        tactic: parts::matched,
    },
    Template {
        module: seed::MODULE,
        takes: Takes::Exact(&[Passed::Scalar], seed::OPS),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[],
        tactic: seed::seed,
    },
    Template {
        module: width::MODULE,
        takes: Takes::Exact(&[Passed::Bstr, Passed::Scalar, Passed::ViewPos], width::OPS),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[],
        tactic: width::width,
    },
    Template {
        module: lang::MODULE,
        takes: Takes::Exact(&[Passed::Bstr, Passed::IntOut, Passed::IntOut], lang::OPS),
        layout: false,
        tails: false,
        texts: false,
        facts: with_block,
        unfolded: &[],
        tactic: lang::lang,
    },
    Template {
        module: name::MODULE,
        takes: Takes::Exact(&[Passed::CStr, Passed::Scalar, Passed::Scalar], name::OPS),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[name::SEED],
        tactic: name::name,
    },
    Template {
        module: save::MODULE,
        takes: Takes::Exact(&[Passed::CStr, Passed::Bytes, Passed::Count], save::OPS),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[save::CHECKED],
        tactic: save::save,
    },
    Template {
        module: hash::MODULE,
        takes: Takes::Exact(
            &[Passed::Parent, Passed::Bytes, Passed::Count, Passed::CStr],
            hash::OPS,
        ),
        layout: false,
        tails: false,
        texts: false,
        facts: Summary::clone,
        unfolded: &[],
        tactic: hash::hash,
    },
    Template {
        module: normal::MODULE,
        takes: Takes::Exact(&[Passed::Parent, Passed::CStr], normal::OPS),
        layout: false,
        tails: false,
        texts: true,
        facts: Summary::clone,
        unfolded: &[normal::CHECKED],
        tactic: normal::normal,
    },
];

/// A callee's theorem with where the view it returns lies, and where it
/// ends.
fn with_end(h: &Summary) -> Summary {
    crate::equiv::blocks::with_end(with_block(h))
}

/// What a template's tactic is called with.
struct Site<'a> {
    /// The C side.
    c_def: &'a Def,
    /// The function's parameters, and how each passes.
    passed: &'a [(String, Passed)],
    /// The theorems of the functions it calls, in the order of their
    /// first call.
    callees: &'a [Summary],
    /// The functions it calls whose definitions the script unfolds.
    unfolded: &'a [String],
    /// The port's function.
    rust: &'a str,
    r_defs: &'a BTreeMap<String, Def>,
    /// The static arrays of structs, by the struct's tag.
    tables: &'a BTreeMap<String, RowTable>,
    /// The definition that builds the static objects.
    init: &'a str,
    /// The hypotheses of the contracts with the outside world, each with
    /// the definition of its contract.
    host: &'a [(String, String)],
    /// The hypotheses of the contracts that name a function of the port,
    /// each with that function.
    contracts: &'a [(String, String)],
    /// The hypotheses of the contracts with libc and mpv's allocator, each
    /// with the definition of its contract.
    libc: &'a [(String, String)],
    /// The static objects the C side names, but for the arrays of structs.
    statics: &'a [String],
    /// The first selection has a theorem of its copy of the port's
    /// function: the lemmas of the template's module are about that copy.
    moved: bool,
    /// The string literals the C side names, each with its bytes, in the
    /// order it makes them.
    texts: &'a [asprintf::Literal],
    /// What the template [`guess`] needs besides.
    guess: Option<guess::Guess>,
}

impl Site<'_> {
    /// The hypothesis of the `i`th callee's theorem.
    fn callee(&self, i: usize) -> Option<String> {
        self.callees.get(i).map(|h| format!("h_{}", h.name))
    }

    /// The static objects the C side names, in the order it does.
    fn statics(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        let words = self
            .c_def
            .body
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'));
        for w in words.filter(|w| w.contains("Statics.g_")) {
            let full = format!("{}.{w}", self.c_def.name.split('.').next().unwrap_or(""));
            if !out.contains(&full) {
                out.push(full);
            }
        }
        out
    }

    /// That each string literal of the C side is at its static object, for
    /// every memory that holds the static objects, so that each proof
    /// becomes a theorem of its own (`prove::hoist`): two of them in one
    /// theorem take a gigabyte.
    fn text_facts(&self) -> String {
        let mut out = String::new();
        for (name, bytes) in self.texts {
            let short = super::short_name(name);
            let list: Vec<String> = bytes.iter().map(|b| format!("{b}#u8")).collect();
            let _ = write!(
                out,
                "have h_{short} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {} m) : \
                 Equiv.IsCStr m {name} (Aeneas.Std.Array.make {}#usize [{}]).to_slice := by\n  \
                 static_region h_statics\nspecialize h_{short} m h_statics\n",
                self.init,
                bytes.len(),
                list.join(", ")
            );
        }
        out
    }

    /// The hypotheses of [`Site::text_facts`].
    fn text_names(&self) -> String {
        let names = self.texts.iter();
        let names: Vec<String> = names
            .map(|(n, _)| format!("h_{}", super::short_name(n)))
            .collect();
        names.join(" ")
    }

    fn param(&self, i: usize) -> Option<&str> {
        self.passed.get(i).map(|(n, _)| n.as_str())
    }

    /// The crate of the port's function.
    fn root(&self) -> &str {
        self.rust.split('.').next().unwrap_or(self.rust)
    }

    /// The prefix of the functions of the crate that holds the port's
    /// function inside this selection's (`rmpv_stream.rmpv_misc.`), and
    /// the prefix of that crate's own file (`rmpv_misc.`).
    fn crates(&self) -> Option<(String, String)> {
        let mut parts = self.rust.split('.');
        let (root, inner) = (parts.next()?, parts.next()?);
        Some((format!("{root}.{inner}."), format!("{inner}.")))
    }

    /// That this selection's copy `f` of a function of the port is the
    /// first selection's: the two are Aeneas's translations of the same
    /// Rust function, equal by unfolding. None for a function of another
    /// crate.
    fn copy_of(&self, f: &str) -> Option<String> {
        let (here, home) = self.crates()?;
        let name = f.strip_prefix(&here)?;
        Some(format!(
            "show @{f} = @{home}{name} by with_unfolding_all rfl"
        ))
    }

    /// The template's tactic where the lemmas of its module fit: as it is,
    /// or, for a copy of a function the first selection has a theorem of,
    /// after the rewrites that take the callees' theorems, the contracts
    /// that name a function of the port, and the goal to that selection's
    /// copies, which the lemmas name.
    fn placed(&self, tactic: &str) -> String {
        if !self.moved {
            return tactic.to_owned();
        }
        let mut out = String::new();
        for h in self.callees {
            let named = self
                .contracts
                .iter()
                .map(|(_, f)| f.as_str())
                .filter(|f| *f != h.rust && h.binders.contains(*f));
            let eqs: Vec<String> = std::iter::once(h.rust.as_str())
                .chain(named)
                .filter_map(|f| self.copy_of(f))
                .collect();
            if !eqs.is_empty() {
                let _ = writeln!(out, "rw [{}] at h_{}", eqs.join(", "), h.name);
            }
        }
        for (hyp, f) in self.contracts {
            if let Some(eq) = self.copy_of(f) {
                let _ = writeln!(out, "rw [{eq}] at {hyp}");
            }
        }
        if let Some(eq) = self.copy_of(self.rust) {
            let _ = writeln!(out, "rw [{eq}]");
        }
        match self.crates() {
            Some((here, home)) => out + &tactic.replace(&here, &home),
            None => out + tactic,
        }
    }

    /// The functions of the port that hold its string literals: the port's
    /// function, or, where it has none, those Aeneas made of its loops.
    fn literals(&self) -> Vec<&str> {
        const LITERAL: &str = "Array.to_slice (Array.make ";
        let holds = |d: &Def| d.body.contains(LITERAL);
        let loops = format!("{}_loop", self.rust);
        let own = self.r_defs.get(self.rust).is_some_and(holds);
        let in_loops: Vec<&str> = self
            .r_defs
            .values()
            .filter(|d| !own && d.name.starts_with(&loops) && holds(d))
            .map(|d| d.name.as_str())
            .collect();
        if in_loops.is_empty() {
            vec![self.rust]
        } else {
            in_loops
        }
    }

    /// The functions and constants of the port that the definition `name`
    /// names, by their full names.
    fn names(&self, name: &str) -> BTreeSet<String> {
        let Some(d) = self.r_defs.get(name) else {
            return BTreeSet::new();
        };
        d.body
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
            .map(|w| format!("{}.{w}", self.root()))
            .filter(|n| self.r_defs.contains_key(n))
            .collect()
    }

    /// The one constant that the definition `name` of the port names and
    /// that is an array of bytes.
    fn bytes_of(&self, name: &str) -> Option<String> {
        self.constant(name, "Array Std.U8 ")
    }

    /// The one constant that the definition `name` of the port names and
    /// whose type starts with `ty`.
    fn constant(&self, name: &str, ty: &str) -> Option<String> {
        let names = self.names(name);
        let mut found = names.iter().filter(|n| {
            self.r_defs
                .get(*n)
                .is_some_and(|d| d.params.is_empty() && d.ret.starts_with(ty))
        });
        match (found.next(), found.next()) {
            (Some(n), None) => Some(n.clone()),
            _ => None,
        }
    }

    /// The one function or constant that the definition `name` of the port
    /// names and whose own name ends in `last`.
    fn named(&self, name: &str, last: &str) -> Option<String> {
        let names = self.names(name);
        let mut found = names.iter().filter(|n| n.rsplit('.').next() == Some(last));
        match (found.next(), found.next()) {
            (Some(n), None) => Some(n.clone()),
            _ => None,
        }
    }
}

/// The end of a `bstr` after the last of a byte: the first callee finds
/// the byte, the second cuts the string there.
fn after_last(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    Some(format!(
        "sim_after_last h_{p} s_{p} find {} cut {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// Where the view starts that a callee takes on from the `bstr` of a C
/// string argument.
fn start_of(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    Some(format!(
        "sim_start_of h_{p} view {} tail {} port {}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// The bytes of a C string before the pointer a callee returns into it, or
/// a literal where there are none: the port's literal is a constant of its
/// own.
fn measured(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let literal = s.bytes_of(s.rust)?;
    Some(format!(
        "sim_measured h_{p} s_{p} h_{p}_short tail {} view {} port {} literal {literal}",
        s.callee(0)?,
        s.callee(1)?,
        s.rust
    ))
}

/// A string decoded character by character, and its end looked at once
/// more where that fails: the port has the loop for that in a function of
/// its own.
fn validated(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let names = s.names(&r_loop);
    let mut cutoffs = names
        .iter()
        .filter(|n| **n != s.rust)
        .map(|n| format!("{n}_loop"))
        .filter(|n| s.r_defs.contains_key(n));
    let (Some(cutoff), None) = (cutoffs.next(), cutoffs.next()) else {
        return None;
    };
    Some(format!(
        "sim_validate h_{p} s_{p} decode {} length {} port {r_loop} cutoff {cutoff}",
        s.callee(0)?,
        s.callee(1)?
    ))
}

/// A directory made for each part of the path that a C string argument is,
/// unless the callee finds the path there. The C side cuts a copy of the
/// path in place, and frees the copy.
fn directories(s: &Site<'_>) -> Option<String> {
    let p = s.param(0)?;
    let r_loop = format!("{}_loop", s.rust);
    let (mkdir, _) = s.host.iter().find(|(_, of)| of == "Equiv.Host.mkdir")?;
    if !s.r_defs.contains_key(&r_loop) {
        return None;
    }
    Some(format!(
        "sim_mkdirs h_{p} s_{p} short h_{p}_small parents h_parents exists {} mkdir {mkdir} \
         port {} loop {r_loop}",
        s.callee(0)?,
        s.rust
    ))
}

/// A copy of a `bstr` argument with each byte that is no UTF-8 replaced:
/// the first callee decodes a character, the second appends the bytes
/// before a wrong byte to the function's own `struct bstr`, the third the
/// byte as a character. The port has the loop in a function of its own.
fn filled(s: &Site<'_>) -> Option<String> {
    let (ctx, p) = (s.param(0)?, s.param(1)?);
    let r_loop = format!("{}_loop", s.rust);
    if !s.r_defs.contains_key(&r_loop) {
        return None;
    }
    Some(format!(
        "sim_fill h_{p} s_{p} short h_{p}_small parent {ctx} h_{ctx} parents h_parents statics \
         h_statics mem m arg {p} decode {} append {} put {} port {} loop {r_loop}",
        s.callee(0)?,
        s.callee(1)?,
        s.callee(2)?,
        s.rust
    ))
}

impl Sides {
    /// The script of the first template that takes `c_def`, with the
    /// theorems of the functions it calls, each stated with where the view
    /// it returns lies. `linked` is what its instance arguments are. None
    /// where no template does.
    pub(super) fn sim_script(
        &self,
        c_def: &Def,
        rust: &str,
        (st, linked): (&Statement, &Linked),
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if !reach.axioms.is_empty() {
            return None;
        }
        let passed = st.passed.as_slice();
        if let Some(s) = self.writer_script(c_def, rust, (passed, linked), reach) {
            return Some(s);
        }
        let t = template(c_def, passed)?;
        if row.adjacency && !t.layout {
            return None;
        }
        let mut summaries = self.steps_of(c_def, row.adjacency, &linked.emitted);
        if t.module == width::MODULE {
            // The script follows a pointer through what every callee that
            // moves the string on leaves.
            summaries = self.all_with_ends(c_def, &summaries, &linked.emitted);
        }
        if t.module == name::MODULE {
            // Its theorem says nothing of `errno`, which this caller's asks
            // for; the script unfolds it.
            summaries.retain(|h| h.name != name::SEED);
        }
        summaries.splice(..0, self.work(c_def, rust, st, linked));
        summaries.extend(self.search(c_def, rust, linked));
        // The functions a static table points to are values of `c_def`'s
        // instance arguments.
        let pointed = strlist::through(c_def);
        let pointed = pointed.iter().filter(|n| linked.emitted.contains(n));
        summaries.extend(pointed.filter_map(|n| self.callee(n, t.layout, &linked.emitted)));
        let unfolded = t.unfolded(calls::missing(c_def, &summaries, &self.c_defs))?;
        let guess = (t.module == guess::MODULE)
            .then(|| self.guess(c_def, &linked.emitted))
            .flatten();
        let tables = &self.structs.tables;
        let mut statics = self.statics(c_def);
        statics.retain(|n| !tables.values().any(|t| t.c == *n));
        if t.module == lang::MODULE {
            lang::with_elements(&mut statics, c_def, &self.c_defs);
        }
        let site = Site {
            c_def,
            passed,
            callees: &summaries,
            unfolded: &unfolded,
            rust,
            r_defs: &self.r_defs,
            tables,
            init: &self.project.statics_init(),
            host: &linked.host,
            contracts: &linked.rust,
            libc: &linked.libc,
            statics: &statics,
            moved: self.moved(rust),
            texts: &asprintf::literals(&self.c_defs, c_def),
            guess,
        };
        let script = script(t, &site)?;
        let more = site.guess.iter().flat_map(guess::Guess::steps);
        let more: Vec<Summary> = more.collect();
        summaries.extend(more);
        let mut s = Scripted::of(script, &summaries);
        s.folded.extend(statics);
        s.imports.insert(t.module.to_owned());
        // A callee's theorem that relates structs, or that of a callee of
        // its own, names the relation.
        let relation = format!("{}.Rel_", self.project.namespace());
        let related = |h: &Summary| {
            let texts = [&h.binders, &h.statement, &h.tactic];
            texts.iter().any(|t| t.contains(&relation))
        };
        if summaries.iter().any(related) {
            s.imports.insert(self.project.structs_module());
        }
        reach.c_loop = CLoop::Template;
        Some(s)
    }

    /// Whether `rust` is this selection's copy of a function of the port
    /// that the first selection has a theorem of.
    fn moved(&self, rust: &str) -> bool {
        let root = format!("{}.", self.project.r_root);
        rust.strip_prefix(&root)
            .is_some_and(|other| self.proofs.iter().any(|p| p.rust == other))
    }

    /// The theorems of the functions `c_def` calls, in the order of their
    /// first call ([`Sides::callee`]), each as `c_def` uses it
    /// (`blocks::at_calls`).
    pub(super) fn steps_of(&self, c_def: &Def, adjacency: bool, given: &[String]) -> Vec<Summary> {
        calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| {
                let h = self.callee(n, adjacency, given)?;
                let h = crate::equiv::blocks::at_calls(h, c_def, n, &self.c_defs)?;
                Some(null::at_null(h, self.c_defs.get(n)?))
            })
            .collect()
    }

    /// The theorem of the function `n`: [`Sides::summary`], or the other
    /// selection's theorem of a callee that takes a function of that
    /// selection as an instance, or this selection's where the caller's
    /// theorem gives its binders the same values, `given`. With
    /// `adjacency`, the caller takes the layout's answers, and so may the
    /// callee.
    fn callee(&self, n: &str, adjacency: bool, given: &[String]) -> Option<Summary> {
        self.summary(n, adjacency)
            .or_else(|| self.linked_summary_of(n, adjacency))
            .or_else(|| self.given_summary(n, adjacency, given))
    }

    /// The theorem of the search that `c_def` makes with `bsearch` in a
    /// static array of structs, if it makes one: `linked` gives the
    /// function that compares, and the port has the search as a loop of
    /// its function `rust`.
    fn search(&self, c_def: &Def, rust: &str, linked: &Linked) -> Option<Summary> {
        let [compare] = linked.emitted.as_slice() else {
            return None;
        };
        let c = calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .find(|d| rows::searches(d))?;
        let port = self.r_defs.get(&format!("{rust}_loop"))?;
        let tables = self.structs.tables.values();
        let search = rows::Search {
            caller: c_def,
            c: (c, &self.link(c, None).ok()?),
            table: tables
                .into_iter()
                .find(|t| t.text_of(&port.body).is_some())?,
            compare: &self.summary(compare, false)?,
            port,
        };
        search.theorem(&self.project.statics_init())
    }

    /// The texts of the templates' modules that `imports` names, each with
    /// those of the library's modules it builds on, in the theorem's
    /// sources.
    pub(super) fn add_sim_modules(&self, imports: &BTreeSet<String>, sources: &mut String) {
        let (dir, lib) = self.project.library();
        let modules = [
            PATHS,
            UTF8,
            COPY,
            FILL,
            rows::MODULE.0,
            escape::MODULE,
            writer::STRING,
            writer::TREE,
            writer::TALLOC_STRING,
            text::MODULE,
            text::COPIES,
            text::GROWN,
            scan::MODULE,
            percent::MODULE,
            listed::MODULE,
            null::MODULE,
            known::MODULE,
            columns::MODULE,
            lists::WORLD,
            lists::TABLES,
            lists::SHOWN,
            guess::MODULE,
            hand_on::MODULE,
            stolen::MODULE,
            split::MODULE,
            split::CHAR_MODULE,
            unescape::MODULE.0,
            parts::MODULE,
            seed::MODULE,
            width::MODULE,
            lang::MODULE,
            name::MODULE,
            save::MODULE,
            hash::MODULE,
            normal::MODULE,
        ];
        for module in modules.iter().filter(|m| imports.contains(**m)) {
            let files = cache::imported(&dir, lib, &[(*module).to_owned()]).unwrap_or_default();
            for file in files {
                let text = crate::fsx::read_to_string(&file).unwrap_or_default();
                *sources = sha256::hex(format!("{sources}\n{text}").as_bytes());
            }
        }
        self.add_imported_callees(imports, sources);
    }
}

/// The template that takes `c`, whose parameters pass as `passed`.
fn template(c: &Def, passed: &[(String, Passed)]) -> Option<&'static Template> {
    let kinds: Vec<Passed> = passed.iter().map(|(_, k)| *k).collect();
    let ops = ops(&c.body);
    TEMPLATES.iter().find(|t| t.takes.takes(&kinds, &ops))
}

/// The script of the template `t`: the callees' theorems, the string
/// literals of both sides, and the tactic.
fn script(t: &Template, site: &Site<'_>) -> Option<String> {
    let tactic = (t.tactic)(site)?;
    let mut out = String::new();
    // The template states what the first callee does itself.
    let own = usize::from(site.guess.is_some());
    let more = site.guess.iter().flat_map(guess::Guess::steps);
    for h in site.callees.iter().skip(own).cloned().chain(more) {
        let have = (t.facts)(&h).have(site.passed);
        for (i, l) in have.lines().enumerate() {
            // The theorem's own line; those under it are its proof.
            let line = (i == 0 && t.tails)
                .then(|| cstr_views::tail_in_have(l))
                .flatten();
            out.push_str(line.as_deref().unwrap_or(l));
            out.push('\n');
        }
    }
    // A tactic that names a string literal proves itself what the static
    // objects hold; one that names only a table does not.
    let named = site
        .statics
        .iter()
        .any(|n| super::short_name(n).starts_with("str_") && tactic.contains(n));
    if !site.statics.is_empty() && !named && !t.texts {
        let _ = writeln!(
            out,
            "static_strings [{}, {}]",
            site.statics.join(", "),
            site.literals().join(", ")
        );
    }
    out.push_str(&site.placed(&tactic));
    Some(out)
}

/// The operations of the C side's `body` in order, a word for each: the
/// name of an operation of the runtime, `call` for a call of an emitted
/// function, `let` and `set` for a variable made and set, `if` with the
/// comparison it makes, and the loops and jumps by their own names. An
/// `if` that only leaves the loop is `break-if`.
pub(super) fn ops(body: &str) -> Vec<String> {
    body.lines().map(str::trim).filter_map(op).collect()
}

/// The comparisons of a condition, the longer spellings first.
const COMPARISONS: [&str; 6] = ["==", "!=", "≤", "≥", "<", ">"];

/// `word` with the comparison the condition or value `e` makes, if any.
fn compared(word: &str, e: &str) -> String {
    let found = COMPARISONS.iter().find(|c| e.contains(&format!(" {c} ")));
    format!("{word}{}", found.unwrap_or(&""))
}

/// The operation of one line of a body ([`ops`]); none for a line that
/// only closes a block, or that starts or ends a group of functions that
/// call each other, which the parser leaves in the body before it.
fn op(line: &str) -> Option<String> {
    if matches!(line, "" | "mutual" | "end") || line.starts_with(": M ") {
        return None;
    }
    if line == loops::FUEL_LOOP {
        return Some("loop".to_owned());
    }
    if line == "for _ in Once.mk do" {
        return Some("once".to_owned());
    }
    if let Some(cond) = line.strip_prefix("if ") {
        let word = if cond.ends_with(" then break") {
            "break-if"
        } else {
            "if"
        };
        return Some(compared(word, cond));
    }
    if let Some((_, value)) = line.split_once(" ← ") {
        return Some(value_op(value));
    }
    if line.starts_with("let ") {
        return Some("let".to_owned());
    }
    if let Some((_, value)) = line.split_once(" := ") {
        return Some(compared("set", value));
    }
    Some(value_op(line))
}

/// The operation at the head of `e`.
fn value_op(e: &str) -> String {
    if e.split_whitespace()
        .any(|w| w.trim_end_matches(')') == "fuel")
    {
        return "call".to_owned();
    }
    let head = e.split_whitespace().next().unwrap_or(e);
    head.trim_start_matches('(').to_owned()
}

#[cfg(test)]
#[path = "sims_tests.rs"]
mod tests;
