//! How a theorem is searched for: the tier it starts at, chosen from what
//! the generator knows of both sides before any Lean runs, and what a
//! failed try says about the tier to try next. A theorem gets at most
//! [`TRIES`] tries.

use crate::equiv::prove::Tier;

/// The most tries any theorem gets.
pub(crate) const TRIES: usize = 2;

/// The index of tier 3 in [`tiers`].
pub(crate) const TIER3: usize = 3;
/// The index of the tables tier in [`tiers`].
pub(crate) const TABLES: usize = 4;
/// The index of the loop tier in [`tiers`].
pub(crate) const LOOP: usize = 5;
/// The index of tier 2 with branches merged in [`tiers`].
pub(crate) const MERGED: usize = 6;
/// The index of the enumeration tier in [`tiers`].
pub(crate) const ENUM: usize = 7;
/// The index of the transport tier in [`tiers`].
pub(crate) const TRANSPORT: usize = 8;
/// The index of the struct tier in [`tiers`].
pub(crate) const STRUCT: usize = 9;
/// The index of the allocation tier in [`tiers`].
pub(crate) const ALLOC: usize = 10;
/// The index of the chain tier in [`tiers`].
pub(crate) const CHAIN: usize = 11;

/// The tiers, by index: 0, 1, 2, 3, then the tables tier, the loop tier,
/// tier 2 with branches merged, the enumeration tier, the transport tier,
/// the struct tier, the allocation tier and the chain tier.
///
/// Each has its own heartbeat budget, the most a try at that tier is
/// allowed, set from measurement (`docs/equiv-report.md`, "Budgets"), in
/// the units of `maxHeartbeats` (about 12,000 to the second per Lean
/// process on the machine measured, four at a time):
///
/// * tier 0, 400 thousand (about 30 s): its one proof needs 316, and a
///   theorem it runs out on goes to tier 1, which splits;
/// * tier 1, 8 million (about 11 min): the largest proof measured,
///   `h_to_i`, needs 4.2 million;
/// * tier 2, 4 million (about 5 min): its proofs need at most 262
///   thousand, no theorem that ran out closed with several times more, and
///   three of them grew past 5 GB before twice this, too much for four
///   tries at once on 16 GB;
/// * tier 3, 1 million (about 80 s): its proofs need at most 72 thousand;
/// * the tables tier, 8 million: as measured by the proofs of `ucdLookup`
///   and `ucdGraphemeJoins`;
/// * the loop tier, 3 million (about 4 min): the largest proof,
///   `bstr_strip` with two loops, needs 770 thousand. Its script is the
///   theorem's own (`SCRIPT`), written from the invariant template; a
///   theorem without one never runs at this tier;
/// * tier 2 with branches merged, 4 million as tier 2: its one proof,
///   `bstr_splice`, needs 320 thousand, where tier 2 runs out of 4 million
///   on the paths that three assignments under an `if` make. A theorem
///   comes here only when tier 2 ran out: the proofs tier 2 finds cost
///   less there;
/// * the enumeration tier, 4 million as tier 2: a function of one 8-bit
///   argument, checked on each of its 256 values, where tier 1 decides
///   each path for all values at once (`hex2dec` grows past 3 GB at tier
///   1);
/// * the transport tier, 1 million as tier 3: the theorem another
///   selection proved for the same two functions (`TRANSPORT`), applied
///   once both sides are rewritten to that selection's copies. A theorem
///   without one never runs at this tier;
/// * the struct tier, 4 million as tier 2: tier 1 once the relation of
///   each struct argument is taken apart into its members' reads, which
///   then rewrite the C side's. Only theorems with a struct argument run
///   at this tier;
/// * the allocation tier, 4 million as tier 2: tier 2 with the steps of
///   talloc's allocations and the port's library functions that allocate,
///   and the closers of `Grown` and of the allocated result. Its proofs
///   need from 6 thousand (`bstrdup0`) to 1.78 million (`bstr_xappend`,
///   with the steps of a talloc buffer that grows). Only theorems
///   whose C side takes a talloc parent run at this tier; one whose C
///   side loops runs at the loop tier when a template takes the loop, with
///   a script that ends in this tier's steps (`alloc_rest`);
/// * the chain tier, 8 million: the theorem's own script (`SCRIPT`), the
///   induction over a chain of structs that wrap one another (`chain`),
///   whose file also proves the chain's steps, each at the struct tier's
///   tactic, and the callees' theorems of its first step. The heartbeats
///   of a file add up: `stream_slice_get_size`'s needs 4.3 million in
///   all, more than the struct tier's 4 million, while its largest
///   declaration (the theorem of `stream_file.c`'s `get_size`, which it
///   proves again) needs 1.6 million. Only the theorems of a chain's
///   dispatcher and wrapping backends run at this tier.
pub(crate) fn tiers() -> Vec<Tier> {
    let t = |label: &str, tactic: &str, budget: u64| Tier {
        label: label.to_owned(),
        tactic: tactic.to_owned(),
        budget,
    };
    vec![
        t("tier 0", "equiv_tier0 [UNFOLD]", 400_000),
        t("tier 1", "equiv_tier1 [UNFOLD]", 8_000_000),
        t("tier 2", "equiv_tier2 [UNFOLD]", 4_000_000),
        t("tier 3", "equiv_tier3 [UNFOLD]", 1_000_000),
        t("tables", "equiv_tables_auto [UNFOLD]", 8_000_000),
        t("loop", "SCRIPT", 3_000_000),
        t("tier 2m", "equiv_tier2m [UNFOLD]", 4_000_000),
        t("enum", "equiv_enum [UNFOLD]", 4_000_000),
        t("transport", "TRANSPORT", 1_000_000),
        t("struct", "equiv_struct [UNFOLD]", 4_000_000),
        t("alloc", "equiv_alloc [UNFOLD]", 4_000_000),
        t("chain", "SCRIPT", 8_000_000),
    ]
}

/// How a statement passes memory.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Args {
    /// Scalars only, in and out.
    #[default]
    Scalars,
    /// C strings, no `bstr` argument; tier 2's script takes `IsCStr` apart.
    CStrings,
    /// A `bstr` argument, which tier 2's script takes apart.
    Bstrs,
    /// One 8-bit integer, and a scalar result: 256 cases to compute.
    Byte,
    /// A pointer to a struct, which the struct tier's script takes apart.
    Struct,
    /// A talloc parent: the C side allocates, which only the allocation
    /// tier's script follows.
    Alloc,
}

impl Args {
    /// The statement passes memory: a `bstr` or a C string, or the C side
    /// allocates.
    const fn memory(self) -> bool {
        matches!(self, Self::Bstrs | Self::CStrings | Self::Alloc)
    }
}

/// The library scans only tier 3 has a rule for, as the C side names
/// them.
pub(crate) const SCANS: [&str; 2] = ["Libc.memchr", "Libc.strchr"];

/// The C side's own loops, and whether the invariant template takes them.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) enum CLoop {
    /// No loop (a recursive or fuelled definition) is reached.
    #[default]
    None,
    /// The template fits: the theorem has a loop script.
    Template,
    /// No template fits, and why.
    NoTemplate(String),
    /// A loop is reached, and no template was tried: the theorem's shape
    /// takes a struct apart, which the loop templates do not.
    Untried,
}

/// What both sides reach, and how the statement passes memory: what the
/// tier is predicted from.
#[derive(Debug, Clone, Default)]
pub(crate) struct Reach {
    pub(crate) c_loop: CLoop,
    /// The C side calls a library scan ([`SCANS`]).
    pub(crate) c_scans: bool,
    /// The C side reads objects with static storage.
    pub(crate) reads_statics: bool,
    /// Aeneas declarations without a body the Rust side reaches.
    pub(crate) axioms: Vec<String>,
    /// A body either side reaches has an `if`, a `match` or a bind (`←`,
    /// a step that can fail, which the rewriting turns into an `if`).
    pub(crate) branches: bool,
    pub(crate) args: Args,
    /// [`Def::merges`](super::lean::Def::merges) of the C function itself.
    pub(crate) merges: usize,
    /// The script the theorem comes with, if any.
    pub(crate) given: Given,
}

/// Where a theorem's script comes from when it comes with one.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Given {
    /// It does not: each tier's own tactic.
    #[default]
    No,
    /// The theorem another selection proved of the same two functions,
    /// which the transport tier applies.
    Transport,
    /// The induction over a chain of structs that wrap one another.
    Chain,
}

/// From this many merges on, tier 2 with branches merged is the first
/// try: tier 2 runs what follows a merge once for each path, sixteen times
/// and more here.
pub(crate) const MERGES: usize = 4;

/// The tier a theorem's first try runs at.
///
/// * A chain's theorem whose Rust side reaches no Aeneas axiom: the chain
///   tier, the only one that has its script.
/// * A transport script: the transport tier, which does no work of its
///   own.
/// * A Rust side that reaches an Aeneas axiom: tier 0, the cheapest, since
///   no proof of it counts; the try still checks the statement.
/// * A C loop a template fits: the loop tier, the only one with a loop
///   rule. For a talloc parent its script ends in the allocation tier's
///   steps; for a cursor (`eat_ws`) it reads the cursor's member itself.
/// * A struct argument: the struct tier, the only one that takes its
///   relation apart.
/// * A talloc parent: the allocation tier, the only one that follows an
///   allocation.
/// * Only scalars, static objects read and no C loop: the tables tier,
///   the only one that relates static tables to the Aeneas constants.
/// * A library scan (`memchr`, `strchr`) and no C loop: tier 3, the only
///   one with their rules against the port's loops.
/// * A `bstr` or C string argument: tier 2, the only script that takes
///   `IsBstr` and `IsCStr` apart and executes the C side's memory.
/// * Only scalars, and no `if`, `match` or bind on either side: tier 0,
///   since there is nothing to split.
/// * One 8-bit argument, with branches: the enumeration tier, where each
///   value leaves literals to compute.
/// * Otherwise tier 1: scalars with branches.
pub(crate) fn predict(r: &Reach) -> usize {
    if r.given == Given::Chain && r.axioms.is_empty() {
        return CHAIN;
    }
    if r.given == Given::Transport {
        return TRANSPORT;
    }
    // A theorem whose Rust side reaches an Aeneas axiom cannot count,
    // whatever proves it: the cheapest tier, which still checks the
    // statement.
    if !r.axioms.is_empty() {
        return 0;
    }
    if r.c_loop == CLoop::Template {
        return LOOP;
    }
    if r.args == Args::Struct {
        return STRUCT;
    }
    if r.args == Args::Alloc {
        return ALLOC;
    }
    if !r.args.memory() && r.reads_statics && r.c_loop == CLoop::None {
        return TABLES;
    }
    if r.c_scans && r.c_loop == CLoop::None {
        return TIER3;
    }
    match r.args {
        Args::Bstrs | Args::CStrings if r.merges >= MERGES => MERGED,
        Args::Bstrs | Args::CStrings => 2,
        Args::Scalars | Args::Byte if !r.branches => 0,
        Args::Byte if r.c_loop == CLoop::None => ENUM,
        Args::Scalars | Args::Byte | Args::Struct | Args::Alloc => 1,
    }
}

/// How a try failed, read from Lean's messages for the theorem.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Failure {
    /// Out of heartbeats, at the named step (`whnf`, `isDefEq`, ...).
    Budget { at: String },
    /// A step of the script failed before its end, with the first line.
    Script(String),
    /// The script ran to its end and left goals; what they mention.
    Unsolved(Residual),
    /// No error, but the axioms are not Lean's own, or never came.
    Axioms(String),
    /// Lean stopped without a word on the theorem (killed, out of
    /// memory). Not a property of the theorem: its cache entry is kept but
    /// never taken as the outcome (`cache::Entry::stopped`).
    Stopped(String),
}

/// The memory the goals a script left mention.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) enum Left {
    #[default]
    Nothing,
    /// The C side's memory (`StateT.run`, `Mem.`, `Region`, `IsBstr`) or
    /// a library call over it (`memcmp`).
    Memory,
    /// A C string: `IsCStr`, or `strlen` on either side.
    CString,
}

/// What the goals a script left mention.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct Residual {
    /// An `if` or `match` is left on either side.
    pub(crate) branch: bool,
    pub(crate) memory: Left,
    /// A static object.
    pub(crate) statics: bool,
    /// The Rust recursions named, other than those a tier has a lemma or
    /// a reason for (`clib.memcmp_loop`, `clib.strlen_loop`).
    pub(crate) loops: Vec<String>,
}

/// The Rust recursions tier 2 has a lemma for, or that `Residual::cstr`
/// accounts for.
const KNOWN_LOOPS: [&str; 2] = ["clib.memcmp_loop", "clib.strlen_loop"];

impl Failure {
    /// The failure the errors of one try describe, first error first.
    pub(crate) fn read(errors: &[String]) -> Self {
        if let Some(e) = errors
            .iter()
            .find(|e| e.contains("maximum number of heartbeats"))
        {
            let at = e
                .split_once("timeout at `")
                .and_then(|(_, r)| r.split_once('`'))
                .map_or("", |(a, _)| a);
            return Self::Budget { at: at.to_owned() };
        }
        let Some(first) = errors.first() else {
            return Self::Axioms(String::new());
        };
        if !first.starts_with("unsolved goals") {
            let line = first.lines().next().unwrap_or("");
            return Self::Script(line.to_owned());
        }
        let has = |k: &[&str]| k.iter().any(|k| first.contains(k));
        let mut loops: Vec<String> = first
            .split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
            .filter(|t| t.ends_with("_loop") && !KNOWN_LOOPS.iter().any(|k| t.ends_with(k)))
            .map(str::to_owned)
            .collect();
        loops.sort();
        loops.dedup();
        let memory = if has(&["IsCStr", "strlen"]) {
            Left::CString
        } else if has(&["StateT.run", "Mem.", "Region", "IsBstr", "memcmp"]) {
            Left::Memory
        } else {
            Left::Nothing
        };
        Self::Unsolved(Residual {
            branch: has(&["if ", "match "]),
            memory,
            statics: has(&["Statics."]),
            loops,
        })
    }
}

/// What to do after a failed try.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Next {
    /// Try again at this tier.
    Tier(usize),
    /// No tier would help; the reason, as the report gives it.
    Stop(String),
}

pub(crate) const AXIOM: &str = "Aeneas axiom reached";
pub(crate) const C_LOOP: &str = "loop: no invariant template fits the C loop";
pub(crate) const LOOP_SCRIPT: &str =
    "loop: the script with the template's invariant does not close the theorem";
pub(crate) const RUST_LOOP: &str =
    "loop: a Rust recursion tier 3 has no lemma for, or a use of one it does not cover";
pub(crate) const STATICS: &str = "memory: static tables against Aeneas constants";
pub(crate) const CSTR: &str =
    "memory: a C string argument (a use of it tier 2's C string rules do not cover)";
pub(crate) const MEMORY: &str = "memory correspondence";
pub(crate) const BUDGET: &str = "budget: out of heartbeats at the top tier for its shape";
pub(crate) const STRUCT_LEFT: &str =
    "struct: what the members' reads leave is not closed by tier 1's steps";
pub(crate) const ARITH: &str = "arithmetic or unfolding";
pub(crate) const ALLOC_LOOP: &str =
    "allocation: the C side loops, and no loop template of the allocation tier fits";
pub(crate) const ALLOC_LEFT: &str =
    "allocation: what the allocation tier's steps leave is not closed by its closers";
pub(crate) const CHAIN_LEFT: &str =
    "chain: a step of the chain or the theorem's own case of it does not close";

/// The tier a failure at `tier` points to, or why none would help.
///
/// What no tier has comes first, whatever the failure: an Aeneas axiom;
/// at the struct or the chain tier, its own failure; a C loop the
/// invariant template does not fit. After the transport or the
/// enumeration tier, the theorem goes on as if it had neither: at the tier
/// its shape predicts without them. A theorem at the loop tier
/// or the tables tier has no other tier to go to. Then a Rust recursion
/// named in the goals left: tier 3, which has the lemmas for the library's
/// scans, if it was not tried; a static object: no tier. Then the failure
/// itself:
///
/// * out of heartbeats at tier 0, which does not split: tier 1, whose
///   leaves are smaller (tier 2 with a `bstr` or C string argument); at
///   tier 1 with such an argument: tier 2; at tier 2: tier 2 with
///   branches merged, which runs the code after an `if` that assigns a
///   variable once, not once for each branch; otherwise this was the top
///   tier for the theorem's shape;
/// * goals left that mention memory: tier 2 if there is a `bstr` or C
///   string argument and it was not tried; else a C string, or a memory
///   form tier 2 does not cover;
/// * goals left with an `if` or `match` after tier 0: tier 1;
/// * anything else: arithmetic tier 1's closer does not finish, or a
///   script step that does not apply.
pub(crate) fn decide(tier: usize, failure: &Failure, r: &Reach) -> Next {
    if let Some(n) = unhelped(failure, r) {
        return n;
    }
    if tier == TRANSPORT || tier == ENUM {
        return after_shortcut(tier, r);
    }
    if let Some(n) = final_stop(tier, failure, r) {
        return n;
    }
    let residual = match failure {
        Failure::Unsolved(res) => Some(res),
        _ => None,
    };
    if residual.is_some_and(|res| !res.loops.is_empty()) {
        return if tier < TIER3 {
            Next::Tier(TIER3)
        } else {
            stop(RUST_LOOP)
        };
    }
    if tier == TIER3 {
        return tier3_stop(failure, r);
    }
    if r.reads_statics || residual.is_some_and(|res| res.statics) {
        return stop(STATICS);
    }
    if tier == MERGED {
        return merged_stop(failure, r);
    }
    climb(tier, failure, r)
}

/// After the transport or the enumeration tier: the tier the theorem's
/// shape predicts without them (an 8-bit argument counts as a scalar).
fn after_shortcut(tier: usize, r: &Reach) -> Next {
    let args = if tier == ENUM && r.args == Args::Byte {
        Args::Scalars
    } else {
        r.args
    };
    Next::Tier(predict(&Reach {
        given: Given::No,
        args,
        ..r.clone()
    }))
}

/// Why tier 3, the last tier for a Rust recursion, left the theorem open.
fn tier3_stop(failure: &Failure, r: &Reach) -> Next {
    match failure {
        Failure::Budget { .. } => stop(BUDGET),
        Failure::Script(line) => {
            Next::Stop(format!("tier {TIER3}'s script does not apply: {line}"))
        }
        _ if r.reads_statics => stop(STATICS),
        _ => stop(MEMORY),
    }
}

/// Why tier 2m, the last of the memory tiers, left the theorem open.
fn merged_stop(failure: &Failure, r: &Reach) -> Next {
    match failure {
        Failure::Budget { .. } => stop(BUDGET),
        Failure::Script(line) => Next::Stop(format!("tier 2m's script does not apply: {line}")),
        Failure::Unsolved(res) if res.memory == Left::CString || r.args == Args::CStrings => {
            stop(CSTR)
        }
        Failure::Unsolved(res) if res.memory != Left::Nothing => stop(MEMORY),
        _ => stop(ARITH),
    }
}

fn stop(s: &str) -> Next {
    Next::Stop(s.to_owned())
}

/// The stops that no tier could change, whatever the tier: an axiom the
/// theorem rests on, a run that reported nothing usable.
fn unhelped(failure: &Failure, r: &Reach) -> Option<Next> {
    if !r.axioms.is_empty() {
        return Some(stop(AXIOM));
    }
    match failure {
        Failure::Axioms(a) => Some(Next::Stop(format!(
            "no error, but the theorem's axioms are not Lean's own (or were never reported){}",
            if a.is_empty() {
                String::new()
            } else {
                format!(": {a}")
            }
        ))),
        Failure::Stopped(why) => Some(Next::Stop(why.clone())),
        _ => None,
    }
}

/// The stops of the shapes no other tier serves: a loop with no template,
/// and the last tiers of the loop, table, struct and chain shapes.
fn final_stop(tier: usize, failure: &Failure, r: &Reach) -> Option<Next> {
    // The budget ran out, or the script left `why`.
    let left = |why: &str| {
        let budget = matches!(failure, Failure::Budget { .. });
        Some(stop(if budget { BUDGET } else { why }))
    };
    // A chain's theorem has no other script.
    if tier == CHAIN {
        return left(CHAIN_LEFT);
    }
    // The struct tier walks the loops it meets: its own failure is the
    // one to report.
    if tier == STRUCT {
        return left(STRUCT_LEFT);
    }
    if tier == ALLOC {
        return Some(alloc_stop(failure, r));
    }
    if let CLoop::NoTemplate(why) = &r.c_loop {
        return Some(Next::Stop(format!("{C_LOOP}: {why}")));
    }
    if tier == LOOP || r.c_loop == CLoop::Template {
        return left(LOOP_SCRIPT);
    }
    if tier == TABLES {
        return left(STATICS);
    }
    None
}

/// The allocation tier's stop: a loop on the C side first, which no loop
/// template took (a theorem one takes runs at the loop tier), then what
/// its failure says.
fn alloc_stop(failure: &Failure, r: &Reach) -> Next {
    match failure {
        _ if r.c_loop != CLoop::None => match &r.c_loop {
            CLoop::NoTemplate(why) => Next::Stop(format!("{ALLOC_LOOP}: {why}")),
            _ => stop(ALLOC_LOOP),
        },
        Failure::Budget { .. } => stop(BUDGET),
        Failure::Script(line) => Next::Stop(format!(
            "the allocation tier's script does not apply: {line}"
        )),
        _ => stop(ALLOC_LEFT),
    }
}

/// The next step when goals that mention memory are left: tier 2 for a
/// `bstr` or C string argument below it, else a stop that says which
/// memory.
fn memory_left(tier: usize, res: &Residual, r: &Reach) -> Next {
    if r.args.memory() && tier < 2 {
        Next::Tier(2)
    } else if res.memory == Left::CString || r.args == Args::CStrings {
        stop(CSTR)
    } else {
        stop(MEMORY)
    }
}

/// The next tier of the plain shapes, from tier 0, 1 or 2.
fn climb(tier: usize, failure: &Failure, r: &Reach) -> Next {
    let bstr = r.args.memory();
    let up = |t: usize| {
        if t > tier {
            Next::Tier(t)
        } else {
            stop(BUDGET)
        }
    };
    match failure {
        Failure::Budget { .. } => match (tier, bstr) {
            (0, true) => up(2),
            (0, false) | (1, true) => up(tier + 1),
            (2, true) => Next::Tier(MERGED),
            _ => stop(BUDGET),
        },
        Failure::Unsolved(res) if res.memory != Left::Nothing => memory_left(tier, res, r),
        Failure::Unsolved(res) if res.branch && tier == 0 => up(1),
        Failure::Script(_) if bstr && tier < 2 => up(2),
        Failure::Script(line) => Next::Stop(format!("tier {tier}'s script does not apply: {line}")),
        _ => stop(ARITH),
    }
}

#[cfg(test)]
#[expect(
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    fn scalar(branches: bool) -> Reach {
        Reach {
            branches,
            ..Reach::default()
        }
    }

    fn bstr() -> Reach {
        Reach {
            args: Args::Bstrs,
            branches: true,
            ..Reach::default()
        }
    }

    fn cstr_only() -> Reach {
        Reach {
            args: Args::CStrings,
            branches: true,
            ..Reach::default()
        }
    }

    #[test]
    fn the_prediction_on_the_shapes_of_misc() {
        // `ucdGraphemeDone`: one comparison, nothing to split.
        assert_eq!(predict(&scalar(false)), 0);
        // The `ctype.h` tests and `ucdToCharacterWidth` (a shift, which
        // can fail).
        assert_eq!(predict(&scalar(true)), 1);
        // `bstrcmp`, `bstr_startswith`.
        assert_eq!(predict(&bstr()), 2);
        // C strings only (`bstr0`, `mp_natural_sort_cmp`).
        assert_eq!(predict(&cstr_only()), 2);
        // A loop no template fits does not change the start: the first
        // try is what tells.
        let looping = Reach {
            c_loop: CLoop::NoTemplate("two loops".into()),
            ..bstr()
        };
        assert_eq!(predict(&looping), 2);
        // `bstr_splice`: four places where paths meet or more start
        // with the branches merged; `bstr_cut` has three and does not.
        let merging = |merges| Reach { merges, ..bstr() };
        assert_eq!(predict(&merging(MERGES)), MERGED);
        assert_eq!(predict(&merging(MERGES - 1)), 2);
        assert_eq!(
            predict(&Reach {
                merges: MERGES,
                ..scalar(true)
            }),
            1
        );
        // `bstrspn`: a loop with a script starts at the loop tier.
        let template = Reach {
            c_loop: CLoop::Template,
            ..bstr()
        };
        assert_eq!(predict(&template), LOOP);
        // `hex2dec`: one `char`, with branches.
        let byte = |branches| Reach {
            args: Args::Byte,
            ..scalar(branches)
        };
        assert_eq!(predict(&byte(true)), ENUM);
        assert_eq!(predict(&byte(false)), 0);
        // `bstr_cut` of a selection that holds a copy of `misc`.
        let moved = Reach {
            given: Given::Transport,
            ..template
        };
        assert_eq!(predict(&moved), TRANSPORT);
        // `stream_get_size`, whose Rust side reaches `os.fstat`.
        let opaque = Reach {
            axioms: vec!["rmpv_stream.os.fstat".into()],
            args: Args::Struct,
            ..bstr()
        };
        assert_eq!(predict(&opaque), 0);
        // `eat_ws`: a cursor, at the struct tier, whose loop has a
        // script; `eat_c`, a cursor and no loop.
        let cursor = |c_loop| Reach {
            c_loop,
            args: Args::Struct,
            ..bstr()
        };
        assert_eq!(predict(&cursor(CLoop::Template)), LOOP);
        assert_eq!(predict(&cursor(CLoop::None)), STRUCT);
        // `ucdLookup`: scalars and static tables.
        let tables = Reach {
            reads_statics: true,
            ..scalar(true)
        };
        assert_eq!(predict(&tables), TABLES);
        // `bstr_strip_linebreaks`: a `bstr` and static strings, no scan.
        let bstr_statics = Reach {
            reads_statics: true,
            ..bstr()
        };
        assert_eq!(predict(&bstr_statics), 2);
        // `bstrchr` (`memchr`) and `mp_path_is_absolute` (`strchr` on a
        // static string).
        let scan = Reach {
            c_scans: true,
            ..bstr_statics
        };
        assert_eq!(predict(&scan), TIER3);
    }

    #[test]
    fn a_tier_never_repeats_or_goes_down() {
        let budget = Failure::Budget { at: "whnf".into() };
        for tier in 0..3 {
            for r in [scalar(false), scalar(true), bstr()] {
                if let Next::Tier(t) = decide(tier, &budget, &r) {
                    assert!(t > tier);
                }
            }
        }
        // Tier 2 that ran out goes on with branches merged, once.
        assert_eq!(decide(2, &budget, &bstr()), Next::Tier(MERGED));
        assert_eq!(decide(MERGED, &budget, &bstr()), Next::Stop(BUDGET.into()));
    }

    #[test]
    fn a_shortcut_that_fails_gives_way_to_the_shapes_tier() {
        let script = Failure::Script("apply failed".into());
        let moved = |r: Reach| Reach {
            given: Given::Transport,
            ..r
        };
        let template = Reach {
            c_loop: CLoop::Template,
            ..bstr()
        };
        assert_eq!(decide(TRANSPORT, &script, &moved(bstr())), Next::Tier(2));
        assert_eq!(
            decide(TRANSPORT, &script, &moved(template)),
            Next::Tier(LOOP)
        );
        let byte = Reach {
            args: Args::Byte,
            ..scalar(true)
        };
        assert_eq!(decide(ENUM, &script, &byte), Next::Tier(1));
        assert_eq!(decide(TRANSPORT, &script, &moved(byte)), Next::Tier(ENUM));
        // What no tier could change still stops.
        let stopped = Failure::Stopped("killed".into());
        assert_eq!(
            decide(ENUM, &stopped, &scalar(true)),
            Next::Stop("killed".into())
        );
    }

    #[test]
    fn a_struct_argument_goes_to_the_struct_tier_and_stops_there() {
        let r = Reach {
            args: Args::Struct,
            ..scalar(true)
        };
        assert_eq!(predict(&r), STRUCT);
        let script = Failure::Script("simp failed".into());
        assert_eq!(decide(STRUCT, &script, &r), stop(STRUCT_LEFT));
        let budget = Failure::Budget { at: "whnf".into() };
        assert_eq!(decide(STRUCT, &budget, &r), stop(BUDGET));
        // Without the struct tier's shortcut, a transport would go there.
        let moved = Reach {
            given: Given::Transport,
            ..r
        };
        assert_eq!(decide(TRANSPORT, &script, &moved), Next::Tier(STRUCT));
        assert_eq!(tiers()[STRUCT].label, "struct");
        // A loop the struct tier walked: its failure is the struct
        // tier's, not a loop template's (`stream_resize_buffer`'s callees
        // loop).
        let looping = Reach {
            c_loop: CLoop::Untried,
            ..moved
        };
        assert_eq!(predict(&looping), TRANSPORT);
        assert_eq!(decide(STRUCT, &script, &looping), stop(STRUCT_LEFT));
        assert_eq!(decide(STRUCT, &budget, &looping), stop(BUDGET));
    }

    #[test]
    fn a_chains_theorem_goes_to_the_chain_tier_and_stops_there() {
        // A chain's theorem has its own script, whatever else it has: a
        // struct argument here.
        let r = Reach {
            args: Args::Struct,
            given: Given::Chain,
            ..scalar(true)
        };
        assert_eq!(predict(&r), CHAIN);
        assert_eq!(tiers()[CHAIN].label, "chain");
        assert_eq!(tiers()[CHAIN].tactic, "SCRIPT");
        let script = Failure::Script("simp failed".into());
        assert_eq!(decide(CHAIN, &script, &r), stop(CHAIN_LEFT));
        let budget = Failure::Budget { at: "whnf".into() };
        assert_eq!(decide(CHAIN, &budget, &r), stop(BUDGET));
        // An Aeneas axiom still comes first.
        let axiom = Reach {
            axioms: vec!["Aeneas.x".into()],
            ..r
        };
        assert_eq!(predict(&axiom), 0);
        assert_eq!(decide(CHAIN, &script, &axiom), stop(AXIOM));
    }

    #[test]
    fn each_last_tier_stops_with_its_reason() {
        let budget = Failure::Budget { at: "whnf".into() };
        let script = Failure::Script("simp failed".into());
        let left = |memory, statics, loops: &[&str]| {
            Failure::Unsolved(Residual {
                branch: false,
                memory,
                statics,
                loops: loops.iter().map(|l| (*l).to_owned()).collect(),
            })
        };
        let at = |s: &str| Next::Stop(s.to_owned());
        let axioms = Reach {
            axioms: vec!["sorryAx".into()],
            ..bstr()
        };
        let statics = Reach {
            reads_statics: true,
            ..bstr()
        };
        let cases: Vec<(usize, Failure, Reach, Next)> = vec![
            (0, budget.clone(), axioms, at(AXIOM)),
            (
                1,
                Failure::Axioms(String::new()),
                bstr(),
                at(
                    "no error, but the theorem's axioms are not Lean's own (or were never reported)",
                ),
            ),
            (
                1,
                Failure::Axioms("sorryAx".into()),
                bstr(),
                at(
                    "no error, but the theorem's axioms are not Lean's own (or were never reported): sorryAx",
                ),
            ),
            (1, Failure::Stopped("killed".into()), bstr(), at("killed")),
            (LOOP, budget.clone(), bstr(), at(BUDGET)),
            (TABLES, budget.clone(), bstr(), at(BUDGET)),
            (TABLES, script.clone(), bstr(), at(STATICS)),
            (
                1,
                left(Left::Nothing, false, &["f_loop"]),
                bstr(),
                Next::Tier(TIER3),
            ),
            (
                TIER3,
                left(Left::Nothing, false, &["f_loop"]),
                bstr(),
                at(RUST_LOOP),
            ),
            (TIER3, budget.clone(), bstr(), at(BUDGET)),
            (
                TIER3,
                script.clone(),
                bstr(),
                at("tier 3's script does not apply: simp failed"),
            ),
            (
                TIER3,
                left(Left::Memory, false, &[]),
                statics.clone(),
                at(STATICS),
            ),
            (TIER3, left(Left::Memory, false, &[]), bstr(), at(MEMORY)),
            (1, left(Left::Memory, true, &[]), bstr(), at(STATICS)),
            (1, budget.clone(), statics, at(STATICS)),
            (MERGED, budget, bstr(), at(BUDGET)),
            (
                MERGED,
                script,
                bstr(),
                at("tier 2m's script does not apply: simp failed"),
            ),
            (MERGED, left(Left::CString, false, &[]), bstr(), at(CSTR)),
            (
                MERGED,
                left(Left::Nothing, false, &[]),
                cstr_only(),
                at(CSTR),
            ),
            (MERGED, left(Left::Memory, false, &[]), bstr(), at(MEMORY)),
            (MERGED, left(Left::Nothing, false, &[]), bstr(), at(ARITH)),
        ];
        for (tier, failure, r, want) in cases {
            assert_eq!(decide(tier, &failure, &r), want, "tier {tier}, {failure:?}");
        }
    }

    /// First errors of the measured run (`lean --json`, the theorem's
    /// first error message), with the tier of the try.
    const FAILURES: &str = include_str!("testdata/failures.json");

    fn failure(theorem: &str, tier: usize) -> Failure {
        let all: serde_json::Value = serde_json::from_str(FAILURES).unwrap_or_default();
        let error = all
            .as_array()
            .into_iter()
            .flatten()
            .find(|f| {
                f.get("theorem").and_then(serde_json::Value::as_str) == Some(theorem)
                    && f.get("tier").and_then(serde_json::Value::as_u64) == Some(tier as u64)
            })
            .and_then(|f| f.get("error")?.as_str())
            .unwrap_or_default()
            .to_owned();
        assert!(!error.is_empty(), "no error for {theorem} at tier {tier}");
        Failure::read(&[error])
    }

    #[test]
    fn real_failures_map_to_the_tier_that_addresses_them() {
        let scalar_statics = Reach {
            reads_statics: true,
            ..scalar(true)
        };
        let bstr_loop = Reach {
            c_loop: CLoop::NoTemplate("two loops".into()),
            ..bstr()
        };
        let template = Reach {
            c_loop: CLoop::Template,
            ..bstr()
        };
        let bstr_statics = Reach {
            reads_statics: true,
            ..bstr()
        };
        let cases: [(&str, usize, Reach, Next); 14] = [
            // Out of heartbeats at tier 0, which does not split: tier 1
            // (measured: proved there in 245 s).
            ("mp_isalnum", 0, scalar(true), Next::Tier(1)),
            // An `if` left by tier 0: tier 1 splits it.
            ("mp_isupper", 0, scalar(true), Next::Tier(1)),
            // Memory left by tier 1, a `bstr` argument: tier 2.
            ("bstrcmp", 1, bstr(), Next::Tier(2)),
            // Out of heartbeats at tier 1 with scalars only: the top tier
            // for the shape.
            ("h_to_i", 1, scalar(true), Next::Stop(BUDGET.into())),
            // Out of heartbeats at tier 2: once more with branches merged.
            ("bstr_splice", 2, bstr(), Next::Tier(MERGED)),
            // An arithmetic goal tier 1's closer leaves.
            ("rotl_u64", 1, scalar(true), Next::Stop(ARITH.into())),
            (
                "ucdGraphemeJoins",
                1,
                scalar_statics.clone(),
                Next::Stop(STATICS.into()),
            ),
            ("ucdLookup", 2, scalar_statics, Next::Stop(STATICS.into())),
            // `memchr_loop`, a recursion tier 3 has the lemma for; static
            // objects do not come first.
            ("bstrchr", 2, bstr(), Next::Tier(TIER3)),
            ("bstrchr", 2, bstr_statics, Next::Tier(TIER3)),
            (
                "bstrcspn",
                2,
                bstr_loop,
                Next::Stop(format!("{C_LOOP}: two loops")),
            ),
            // A loop script that fails has no other tier.
            ("bstrcspn", 2, template, Next::Stop(LOOP_SCRIPT.into())),
            // Only `memcmp_loop`, which tier 2 has: another memory form.
            ("bstr_endswith", 2, bstr(), Next::Stop(MEMORY.into())),
            // A C string left by tier 1: tier 2 takes `IsCStr` apart.
            ("bstr0", 1, cstr_only(), Next::Tier(2)),
        ];
        for (thm, tier, r, want) in cases {
            assert_eq!(decide(tier, &failure(thm, tier), &r), want, "{thm}");
        }
    }

    #[test]
    fn the_last_tiers_have_no_next() {
        let rust_loop = failure("bstrchr", 2);
        assert_eq!(
            decide(TIER3, &rust_loop, &bstr()),
            Next::Stop(RUST_LOOP.into())
        );
        let budget = Failure::Budget { at: "whnf".into() };
        let tables = Reach {
            reads_statics: true,
            ..scalar(true)
        };
        assert_eq!(decide(TABLES, &budget, &tables), Next::Stop(BUDGET.into()));
        let left = Failure::Unsolved(Residual::default());
        assert_eq!(decide(TABLES, &left, &tables), Next::Stop(STATICS.into()));
        assert_eq!(decide(TIER3, &left, &bstr()), Next::Stop(MEMORY.into()));
        let template = Reach {
            c_loop: CLoop::Template,
            ..bstr()
        };
        assert_eq!(decide(LOOP, &budget, &template), Next::Stop(BUDGET.into()));
        for (i, label) in [(TIER3, "tier 3"), (TABLES, "tables"), (LOOP, "loop")] {
            assert_eq!(tiers().get(i).map(|t| t.label.as_str()), Some(label));
        }
    }

    #[test]
    fn reading_a_failure() {
        assert_eq!(failure("h_to_i", 1), Failure::Budget { at: "whnf".into() });
        let residual = |f: Failure| match f {
            Failure::Unsolved(r) => Some(r),
            _ => None,
        };
        let r = residual(failure("bstrchr", 2)).unwrap_or_default();
        assert_eq!(r.loops, vec!["rmpv_misc.clib.memchr_loop".to_owned()]);
        assert!(r.memory == Left::Memory && r.branch);
        let r = residual(failure("rotl_u64", 1));
        assert!(r.is_some_and(|r| r.branch && r.memory == Left::Nothing && r.loops.is_empty()));
        assert!(
            matches!(failure("ucdLookup", 2), Failure::Script(l) if l.contains("did not unfold"))
        );
    }

    #[test]
    fn an_allocation_runs_at_the_allocation_tier_only() {
        let r = Reach {
            args: Args::Alloc,
            branches: true,
            ..Reach::default()
        };
        assert_eq!(predict(&r), ALLOC);
        assert_eq!(tiers()[ALLOC].label, "alloc");
        let script = Failure::Script("tier 2: symbolic execution stopped".into());
        assert_eq!(
            decide(ALLOC, &script, &r),
            Next::Stop(
                "the allocation tier's script does not apply: tier 2: symbolic execution stopped"
                    .into()
            )
        );
        let budget = Failure::Budget { at: "whnf".into() };
        assert_eq!(decide(ALLOC, &budget, &r), stop(BUDGET));
        let left = Failure::Unsolved(Residual::default());
        assert_eq!(decide(ALLOC, &left, &r), stop(ALLOC_LEFT));
        let looping = Reach {
            c_loop: CLoop::NoTemplate("two loops".into()),
            ..r.clone()
        };
        assert_eq!(
            decide(ALLOC, &left, &looping),
            Next::Stop(format!("{ALLOC_LOOP}: two loops"))
        );
        // A loop a template takes: the loop tier, with the template's
        // script, which ends in the allocation tier's steps.
        let counted = Reach {
            c_loop: CLoop::Template,
            ..r.clone()
        };
        assert_eq!(predict(&counted), LOOP);
        assert_eq!(decide(LOOP, &left, &counted), stop(LOOP_SCRIPT));
        // A transport comes first; after it, the allocation tier.
        let moved = Reach {
            given: Given::Transport,
            ..r
        };
        assert_eq!(predict(&moved), TRANSPORT);
        assert_eq!(decide(TRANSPORT, &left, &moved), Next::Tier(ALLOC));
    }

    #[test]
    fn memory_left_says_which_memory_once_no_tier_reads_more_of_it() {
        let with = |args| Reach {
            args,
            branches: true,
            ..Reach::default()
        };
        let left = |memory| {
            Failure::Unsolved(Residual {
                memory,
                ..Residual::default()
            })
        };
        for (tier, memory, args, want) in [
            (0, Left::Memory, Args::Bstrs, Next::Tier(2)),
            (1, Left::CString, Args::Bstrs, Next::Tier(2)),
            (2, Left::Memory, Args::Bstrs, stop(MEMORY)),
            (2, Left::CString, Args::Bstrs, stop(CSTR)),
            (2, Left::Memory, Args::CStrings, stop(CSTR)),
        ] {
            assert_eq!(climb(tier, &left(memory), &with(args)), want);
        }
        let script = Failure::Script("simp failed".into());
        let why = |t: usize| Next::Stop(format!("tier {t}'s script does not apply: simp failed"));
        assert_eq!(climb(1, &script, &bstr()), Next::Tier(2));
        assert_eq!(climb(2, &script, &bstr()), why(2));
        assert_eq!(climb(1, &script, &scalar(true)), why(1));
    }

    #[test]
    fn a_byte_with_a_loop_is_not_enumerated() {
        let looping = |c_loop| Reach {
            args: Args::Byte,
            c_loop,
            ..scalar(true)
        };
        assert_eq!(predict(&looping(CLoop::None)), ENUM);
        assert_eq!(predict(&looping(CLoop::Untried)), 1);
    }
}
