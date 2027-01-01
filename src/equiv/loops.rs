//! The loop tier's script for one theorem: the fuel bound, the loop rule
//! and its invariant, written from the C function's locals in the order
//! it allocates them. Three shapes of scan over a `bstr` have a template,
//! one count over a C string before an allocation, whose script ends in
//! the allocation tier's steps, and a counting scan before calls to
//! functions with theorems, whose rule is one step of the call steps; any
//! other C loop has none, and the reason is reported. A script is never a
//! guess: every condition a template's invariant relies on is checked on
//! both sides first.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::equiv::blocks::with_block;
use crate::equiv::calls;
use crate::equiv::lean::Def;
use crate::equiv::shape::Passed;

/// One `Mem.alloca` of a C function: the local's name, size and
/// alignment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Alloca {
    pub(super) name: String,
    pub(super) size: u32,
    pub(super) align: u32,
}

/// A C function with one loop of its own, cut at the loop.
#[derive(Debug)]
pub(super) struct Cut<'a> {
    pub(super) allocas: Vec<Alloca>,
    /// The lines before the loop.
    pub(super) before: Vec<&'a str>,
    /// The lines of the loop's body.
    pub(super) body: Vec<&'a str>,
}

pub(super) const FUEL_LOOP: &str = "for _ in Fuel.mk fuel do";

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Whether a definition has a loop of its own.
fn loops(d: &Def) -> bool {
    d.recursive() || d.body.contains("Fuel.mk")
}

pub(super) fn cut(c: &Def) -> Result<Cut<'_>, String> {
    if c.recursive() {
        return Err("the C function is recursive".to_owned());
    }
    let lines: Vec<&str> = c.body.lines().collect();
    let heads: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, l)| l.trim() == FUEL_LOOP)
        .map(|(i, _)| i)
        .collect();
    let &[head] = heads.as_slice() else {
        return Err(if heads.is_empty() {
            "the loop is in a function the C function calls, not its own".to_owned()
        } else {
            format!(
                "the C function has {} loops of its own, a template takes one",
                heads.len()
            )
        });
    };
    let depth = lines.get(head).map_or(0, |l| indent(l));
    let mut allocas = Vec::new();
    for l in &lines {
        let Some((name, rest)) = l
            .trim()
            .strip_prefix("let ")
            .and_then(|l| l.split_once(" ← Mem.alloca "))
        else {
            continue;
        };
        let mut nums = rest.split_whitespace().map(str::parse::<u32>);
        let (Some(Ok(size)), Some(Ok(align)), None) = (nums.next(), nums.next(), nums.next())
        else {
            return Err(format!("a local of a size not read: `{}`", l.trim()));
        };
        allocas.push(Alloca {
            name: name.to_owned(),
            size,
            align,
        });
    }
    Ok(Cut {
        allocas,
        before: lines.get(..head).unwrap_or_default().to_vec(),
        body: lines
            .get(head + 1..)
            .unwrap_or_default()
            .iter()
            .take_while(|l| l.trim().is_empty() || indent(l) > depth)
            .copied()
            .collect(),
    })
}

pub(super) fn has(lines: &[&str], what: &str) -> bool {
    lines.iter().any(|l| l.contains(what))
}

/// The C definitions with a loop that `lines` call, by the name written.
fn looping_calls(lines: &[&str], own: &str, c_defs: &BTreeMap<String, Def>) -> Vec<String> {
    let mut out = Vec::new();
    for l in lines {
        for t in l.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')) {
            if t.is_empty() || !t.contains('.') {
                continue;
            }
            let found = c_defs.iter().find(|(n, _)| {
                n.as_str() != own && (n.as_str() == t || n.ends_with(&format!(".{t}")))
            });
            if let Some((n, d)) = found
                && loops(d)
                && !out.contains(n)
            {
                out.push(n.clone());
            }
        }
    }
    out
}

/// The Rust loop function of `rust` (Aeneas names it `rust_loop`), if its
/// parameters are `slices` slices of bytes and then a state of type
/// `state`.
pub(super) fn rust_loop(
    r_defs: &BTreeMap<String, Def>,
    rust: &str,
    slices: usize,
    state: &str,
) -> Result<String, String> {
    let name = format!("{rust}_loop");
    let Some(d) = r_defs.get(&name) else {
        return Err(format!("the Rust side has no `{name}`"));
    };
    let fits = d.params.len() == slices + 1
        && d.params
            .iter()
            .take(slices)
            .all(|(_, t)| t == "Slice Std.U8")
        && d.params.last().is_some_and(|(_, t)| t == state);
    if fits {
        Ok(name)
    } else {
        Err(format!(
            "`{name}` does not take {slices} byte slices and a `{state}`"
        ))
    }
}

/// The name a Rust body writes for `full`: without the crate's prefix.
pub(super) fn short(full: &str) -> &str {
    full.split_once('.').map_or(full, |(_, s)| s)
}

/// One `loop_rule` step: the Rust loop as a function of its state, the
/// invariant (also the postcondition), the measure, the start state and
/// the name the end state gets.
struct Rule<'a> {
    rf: String,
    state: &'a str,
    ty: &'a str,
    inv: String,
    measure: String,
    start: String,
    eq: &'a str,
    out: &'a str,
}

impl Rule<'_> {
    /// The rule at a loop that keeps its variables in locals, and the run
    /// up to the next loop or the end.
    fn text(&self) -> String {
        self.apply("_ : PUnit", "UNFOLD") + "\nloop_run"
    }

    /// The rule, where the C loop's state is `c_state` and a pass is run
    /// with the simp set `simp`.
    fn apply(&self, c_state: &str, simp: &str) -> String {
        self.apply_as("loop_rule", c_state, simp)
    }

    /// [`Rule::apply`] as the tactic `tactic`, which takes the same
    /// arguments (`ev_loop`).
    fn apply_as(&self, tactic: &str, c_state: &str, simp: &str) -> String {
        let Self {
            rf,
            state,
            ty,
            inv,
            measure,
            start,
            eq,
            out,
        } = self;
        let rel = format!("fun ({c_state}) m' ({state} : Aeneas.Std.{ty}) => {inv}");
        format!(
            "{tactic} (rf := fun {state} => {rf} {state})\n  \
             (inv := {rel})\n  (post := {rel})\n  \
             (measure := fun {state} => {measure}) (start := {start})\n  \
             (eq := {eq}.eq_1) (out := {out}) [{simp}]"
        )
    }
}

/// The memory after `m` with one block pushed per local, innermost last.
fn frames(blocks: &[String]) -> String {
    let mut mem = "m.blocks".to_owned();
    for (i, b) in blocks.iter().enumerate() {
        mem = if i == 0 {
            format!("{mem}.push {b}")
        } else {
            format!("({mem}).push {b}")
        };
    }
    format!("m' = {{ m with blocks := {mem} }}")
}

pub(super) fn block(data: &str, align: u32) -> String {
    format!("{{ data := {data}, align := {align}, kind := .stack }}")
}

/// A `bstr` local in the bytes `d`: its pointer and its length.
pub(super) fn bstr_local(d: &str, p: &str, offset: &str, len: &str) -> String {
    format!(
        "Achates.Agg.get Achates.Ptr ⟨{d}⟩ 0 = .ok (.obj h_{p}_b {offset}) ∧ \
         Achates.Agg.get Achates.U64 ⟨{d}⟩ 8 = .ok (Achates.UInt.ofNat 64 {len})"
    )
}

/// The start of every script: what the hypotheses hold, the fuel bound
/// (one pass per byte of `p`, and the pass that leaves), both sides
/// unfolded and run up to the loop.
fn intro(p: &str, cstrs: &[&str]) -> String {
    let mut s = format!("bstr_cases h_{p}\n");
    for c in cstrs {
        let _ = writeln!(s, "cstr_cases h_{c}");
    }
    let _ = writeln!(s, "loop_intro [UNFOLD] (s_{p}.val.length + 1)\nloop_run");
    s
}

/// The loop of an advancing scan (`bstr_lstrip`): the only local is the
/// `bstr` argument's copy, and each pass moves its start one byte on and
/// takes one from its length. The Rust loop counts the bytes passed, a
/// `usize` from 0. `outer` are the blocks of the caller's locals, when
/// the scan is a call.
fn advance_rule<'a>(p: &str, r_loop: &'a str, outer: &[String]) -> Rule<'a> {
    let mut blocks = outer.to_vec();
    blocks.push(block("d", 8));
    Rule {
        rf: format!("{r_loop} s_{p}"),
        state: "i",
        ty: "Usize",
        inv: format!(
            "∃ {}d, {} ∧ {}d.size = 16 ∧ {} ∧ i.val ≤ s_{p}.val.length",
            if outer.is_empty() { "" } else { "d0 " },
            frames(&blocks),
            if outer.is_empty() {
                ""
            } else {
                "d0.size = 16 ∧ "
            },
            bstr_local(
                "d",
                p,
                &format!("(h_{p}_o + i.val)"),
                &format!("(s_{p}.val.length - i.val)")
            ),
        ),
        measure: format!("s_{p}.val.length - i.val"),
        start: "0#usize".to_owned(),
        eq: r_loop,
        out: "y",
    }
}

/// Whether `c` is an advancing scan of its one `bstr` parameter, against
/// the Rust function `rust`; its Rust loop if so.
fn advance(
    c: &Def,
    rust: &str,
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<(String, String), String> {
    let cut = cut(c)?;
    let params: Vec<&(String, String)> = c.params.iter().filter(|(n, _)| n != "fuel").collect();
    let &[(p, ty)] = params.as_slice() else {
        return Err("an advancing scan takes one `bstr`".to_owned());
    };
    let local = format!("{p}_p");
    let own = [Alloca {
        name: local.clone(),
        size: 16,
        align: 8,
    }];
    if ty != "Agg" || cut.allocas != own {
        return Err("the locals are not the `bstr` argument's copy alone".to_owned());
    }
    let calls = looping_calls(&c.body.lines().collect::<Vec<_>>(), &c.name, c_defs);
    if !calls.is_empty() {
        return Err(format!(
            "it calls `{}`, which has a loop",
            calls.join("`, `")
        ));
    }
    let moves = has(&cut.body, &format!("Mem.store {local} "))
        && has(&cut.body, "Ptr.add")
        && has(&cut.body, " - 1)");
    if !has(&cut.before, &format!("Mem.storeAgg {local} {p} 8")) || !moves {
        return Err("the loop does not move the `bstr`'s start one byte on".to_owned());
    }
    let r_loop = rust_loop(r_defs, rust, 1, "Std.Usize")?;
    let starts = r_defs.get(rust).is_some_and(|d| {
        d.params.len() == 1
            && d.body.contains(&format!(
                "{} {} 0#usize",
                short(&r_loop),
                d.params.first().map_or("", |(n, _)| n.as_str())
            ))
    });
    if !starts {
        return Err(format!("`{rust}` does not start `{r_loop}` at 0"));
    }
    Ok((p.clone(), r_loop))
}

/// A counting scan (`bstrspn`): the locals are the `bstr` argument's
/// copy, never written, and an `int` counter from 0 that each pass adds 1
/// to; the other arguments are C strings. The Rust loop has the same
/// counter, an `i32` from 0.
fn count(
    c: &Def,
    cut: &Cut<'_>,
    rust: &str,
    passed: &[(String, Passed)],
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let Some((p, cstrs)) = passed.split_first().and_then(|((p, k), rest)| {
        let cstrs: Vec<&str> = rest
            .iter()
            .filter(|(_, k)| *k == Passed::CStr)
            .map(|(n, _)| n.as_str())
            .collect();
        (*k == Passed::Bstr && cstrs.len() == rest.len()).then_some((p, cstrs))
    }) else {
        return Err("a counting scan takes a `bstr` and then only C strings".to_owned());
    };
    let r_loop = counted(cut, p, rust, passed.len(), r_defs)?;
    let slices: Vec<String> = passed.iter().map(|(n, _)| format!("s_{n}")).collect();
    let len = format!("s_{p}.val.length");
    let rule = Rule {
        rf: format!("{r_loop} {}", slices.join(" ")),
        state: "i",
        ty: "I32",
        inv: format!(
            "∃ d0 d1, {} ∧ d0.size = 16 ∧ {} ∧ d1 = Achates.CVal.encode (Equiv.Loop.cI32 i) ∧ \
             0 ≤ i.val ∧ i.val ≤ {len}",
            frames(&[block("d0", 8), block("d1", 4)]),
            bstr_local("d0", p, &format!("h_{p}_o"), &len),
        ),
        measure: format!("{len} - i.val.toNat"),
        start: "0#i32".to_owned(),
        eq: &r_loop,
        out: "y",
    };
    let _ = c;
    Ok(intro(p, &cstrs) + &rule.text())
}

/// The checks of a counting scan (`bstrspn`'s loop) on both sides: the
/// locals are the copy of the `bstr` argument `p`, never written, and an
/// `int` counter from 0 that each pass adds 1 to; the Rust function starts
/// its loop, which takes `slices` byte slices and an `i32`, at 0 on its
/// arguments. The Rust loop if so.
fn counted(
    cut: &Cut<'_>,
    p: &str,
    rust: &str,
    slices: usize,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let (local, counter) = match cut.allocas.as_slice() {
        [a, b] if a.name == format!("{p}_p") && (b.size, b.align) == (4, 4) => (&a.name, &b.name),
        _ => return Err("the locals are not a `bstr` copy and an `int` counter".to_owned()),
    };
    let zeroed = has(&cut.before, &format!("Mem.storeAgg {local} {p} 8"))
        && has(&cut.before, ": I32 := (0 : I32)")
        && has(&cut.before, &format!("Mem.store {counter} "));
    let stores = cut
        .body
        .iter()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    let counts = stores == 1
        && has(&cut.body, &format!("Mem.store {counter} "))
        && has(&cut.body, "← SInt.add ")
        && has(&cut.body, &format!("Mem.load I32 {counter}"));
    if !zeroed || !counts {
        return Err(
            "the loop does not count an `int` from 0 by 1 and write nothing else".to_owned(),
        );
    }
    let r_loop = rust_loop(r_defs, rust, slices, "Std.I32")?;
    let starts = r_defs.get(rust).is_some_and(|d| {
        let names: Vec<&str> = d.params.iter().map(|(n, _)| n.as_str()).collect();
        d.body
            .contains(&format!("{} {} 0#i32", short(&r_loop), names.join(" ")))
    });
    if !starts {
        return Err(format!(
            "`{rust}` does not start `{r_loop}` on its arguments at 0"
        ));
    }
    Ok(r_loop)
}

/// A counting scan (`bstrspn`'s loop) that the function runs before it
/// calls functions that have theorems (`bstr_split`): the checks of
/// [`count`] on the `bstr` argument it scans and the C strings, with
/// `bstr`s through pointers besides, which the Rust loop does not take;
/// the loop's rule under the fuel bound (`ev_loop`), which leaves the
/// bound open for a callee with a loop. The pass calls nothing at the fuel.
/// The invariant names the copy's bytes, the argument's own, so that a
/// view a callee makes of the copy after the loop is a view of the
/// argument.
pub(crate) fn scan_rule(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let cut = cut(c)?;
    let scanned: Vec<&(String, Passed)> = passed
        .iter()
        .filter(|(_, k)| !matches!(k, Passed::BstrRef | Passed::BstrOut))
        .collect();
    let Some(((p, first), others)) = scanned.split_first() else {
        return Err("a counting scan takes a `bstr`".to_owned());
    };
    if *first != Passed::Bstr || others.iter().any(|(_, k)| *k != Passed::CStr) {
        return Err("a counting scan takes a `bstr` and then only C strings".to_owned());
    }
    if has(&cut.body, " fuel ") {
        return Err("a pass of the scan calls a function with a loop".to_owned());
    }
    let r_loop = counted(&cut, p, rust, scanned.len(), r_defs)?;
    let slices: Vec<String> = scanned.iter().map(|(n, _)| format!("s_{n}")).collect();
    let len = format!("s_{p}.val.length");
    let rule = Rule {
        rf: format!("{r_loop} {}", slices.join(" ")),
        state: "i",
        ty: "I32",
        inv: format!(
            "∃ d1, {} ∧ d1 = Achates.CVal.encode (Equiv.Loop.cI32 i) ∧ 0 ≤ i.val ∧ i.val ≤ {len}",
            frames(&[block(&format!("{p}.bytes"), 8), block("d1", 4)]),
        ),
        measure: format!("{len} - i.val.toNat"),
        start: "0#i32".to_owned(),
        eq: &r_loop,
        out: "y",
    };
    Ok(rule.apply_as("ev_loop", "_ : PUnit", "UNFOLD"))
}

/// The script of a function that scans its `bstr` argument by a count
/// of its own (`bstrspn`'s loop, [`scan_rule`]) and then calls
/// functions that have theorems (`summaries`), one of them with a loop,
/// and gives back `bstr`s through pointers (`bstr_split`). The scan runs
/// under the fuel bound (`ev_loop`), so that the fuel is chosen at the
/// callee with a loop, as in [`calls::run`]; a store into one of the caller's
/// blocks moves below its locals (`pushed_lt_facts`), so that the leaf
/// finds the caller's memory with the stores.
pub(crate) fn scan_steps(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[calls::Summary],
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if !passed.iter().any(|(_, k)| *k == Passed::BstrOut) {
        return Err("the scan gives back no `bstr` through a pointer".to_owned());
    }
    calls::all_have_theorems(c, summaries, c_defs, Some("the function calls no function"))?;
    let rule = scan_rule(c, rust, passed, r_defs)?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&with_block(h).have(passed));
    }
    s.push_str(&calls::cases(passed));
    let _ = write!(
        s,
        "other_facts\npushed_lt_facts\nev_intro [UNFOLD]\nev_steps\n{rule}\n\
         repeat' (ev_steps; first | ev_call 0 | ev_split | ((repeat call_facts); store_under) | \
         fail \"no step\")\n\
         all_goals try (refine ⟨0, fun fuel hfuel => ?_⟩)\nslot_run\n{}",
        calls::SLOT_LEAVES
    );
    Ok(s)
}

/// A shrinking scan after an advancing one (`bstr_strip`): the only local
/// is the `bstr` argument's copy; before the loop it is passed to an
/// advancing scan and takes the result; each pass of the loop takes one
/// from its length. The Rust side calls the advancing scan's port and
/// runs its own loop on the result from that length.
fn shrink(
    c: &Def,
    cut: &Cut<'_>,
    rust: &str,
    p: &str,
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let local = format!("{p}_p");
    let calls = looping_calls(&cut.before, &c.name, c_defs);
    let [callee] = calls.as_slice() else {
        return Err(format!(
            "{} calls to functions with a loop before the loop, a template takes one",
            calls.len()
        ));
    };
    let all = looping_calls(&c.body.lines().collect::<Vec<_>>(), &c.name, c_defs);
    if all.len() != 1 {
        return Err("a function with a loop is called in or after the loop".to_owned());
    }
    let callee_short = callee.rsplit('.').next().unwrap_or(callee);
    let through = has(&cut.before, &format!("Mem.loadAgg {local} 16 8"))
        && has(&cut.before, " fuel t")
        && cut
            .before
            .iter()
            .filter(|l| l.contains(&format!("Mem.storeAgg {local} ")))
            .count()
            == 2;
    if !through {
        return Err(format!(
            "`{callee_short}` is not called on the `bstr` and its result stored back"
        ));
    }
    let stores = cut
        .body
        .iter()
        .filter(|l| l.trim().starts_with("Mem.store"))
        .count();
    let shrinks = stores == 1
        && !has(&cut.body, &format!("Mem.store {local} "))
        && has(&cut.body, &format!("Ptr.add {local} 1 8"))
        && has(&cut.body, " - 1)");
    if !shrinks {
        return Err("the loop does not only take one from the `bstr`'s length".to_owned());
    }
    // The port of the callee, by the same naming rule: the module of
    // `rust` and the callee's name.
    let module = rust.rsplit_once('.').map_or("", |(m, _)| m);
    let callee_rust = format!("{module}.{callee_short}");
    let Some(callee_def) = c_defs.get(callee) else {
        return Err(format!("`{callee}` not found"));
    };
    let (_, callee_loop) = advance(callee_def, &callee_rust, c_defs, r_defs)
        .map_err(|why| format!("`{callee_short}` is not an advancing scan: {why}"))?;
    let r_loop = rust_loop(r_defs, rust, 1, "Std.Usize")?;
    let ported = r_defs.get(rust).is_some_and(|d| {
        d.params.len() == 1
            && d.body.contains(&format!("← {} ", short(&callee_rust)))
            && d.body.contains(":= Slice.len ")
            && d.body.contains(&format!("← {} ", short(&r_loop)))
    });
    if !ported {
        return Err(format!(
            "`{rust}` does not call `{callee_rust}` and run `{r_loop}` from the result's length"
        ));
    }
    let first = advance_rule(p, &callee_loop, &[block("d0", 8)]);
    let len = format!("s_{p}.val.length");
    let second = Rule {
        rf: format!("{r_loop} (s_{p}.drop y)"),
        state: "n",
        ty: "Usize",
        inv: format!(
            "∃ d0 d, {} ∧ d0.size = 16 ∧ {} ∧ y.val + n.val ≤ {len}",
            frames(&[block("d0", 8), format!("(Equiv.kill {})", block("d", 8))]),
            bstr_local("d0", p, &format!("(h_{p}_o + y.val)"), "n.val"),
        ),
        measure: "n.val".to_owned(),
        start: format!("Aeneas.Std.Slice.len (s_{p}.drop y)"),
        eq: &r_loop,
        out: "z",
    };
    Ok(intro(p, &[]) + &first.text() + "\n" + &second.text())
}

/// The loop script of the theorem for the C function `c` and the Rust
/// function `rust`, whose arguments pass as `passed` says; or why no
/// template takes the pair. `special` names what the statement has that
/// no template was checked with.
pub(crate) fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    special: Option<&str>,
    c_defs: &BTreeMap<String, Def>,
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    if let Some(what) = special {
        return Err(what.to_owned());
    }
    let cut = cut(c)?;
    if let [(p, Passed::Bstr)] = passed {
        if cut.allocas.len() != 1 {
            return Err("one `bstr` argument, but other locals than its copy".to_owned());
        }
        if looping_calls(&cut.before, &c.name, c_defs).is_empty() {
            let (p, r_loop) = advance(c, rust, c_defs, r_defs)?;
            return Ok(intro(&p, &[]) + &advance_rule(&p, &r_loop, &[]).text());
        }
        return shrink(c, &cut, rust, p, c_defs, r_defs);
    }
    let calls = looping_calls(&c.body.lines().collect::<Vec<_>>(), &c.name, c_defs);
    if !calls.is_empty() {
        return Err(format!(
            "it calls `{}`, which has a loop",
            calls.join("`, `")
        ));
    }
    count(c, &cut, rust, passed, r_defs)
}

/// The port's library functions the allocation template's lemmas name
/// (`cstr_at_eq`, `strndup_ok`), by their names in the crate that defines
/// them.
const ALLOC_LIBRARY: [&str; 2] = ["clib.cstr_at", "clib.strndup"];

/// The lemmas a pass and the allocation after the loop are run with: the
/// port's `strndup`, a helper's `lift` and bind, and a byte tested as
/// `i8`.
const ALLOC_LEMMAS: &str = "Equiv.strndup_ok, Aeneas.Std.lift, Aeneas.Std.bind_ok, \
    Equiv.result_bind_ok, Equiv.Loop.hcast_i8_gt";

/// The script of a theorem whose C side counts over a C string before it
/// allocates (`col_dup`), with the definitions it leaves folded; or why
/// the template does not take the pair.
///
/// The C function takes a talloc parent and one C string and has no
/// locals. Its loop keeps an `int` from 0 in its state, reads the
/// string's byte at it, leaves on a test of that byte, adds 1 and writes
/// nothing. The Rust function starts its loop at 0, a `usize` count of
/// the same bytes. The invariant: the memory is the caller's, the `int` is
/// the count, and the count is at most the string's length. After the
/// loop, the allocation tier's steps run (`alloc_rest`).
///
/// `misc` is where the selection has the port's library functions. Where
/// that is not their own crate (a copy, `rmpv_stream.rmpv_misc`), the
/// script rewrites each copy to the crate's function, which the lemmas
/// name and which it equals by unfolding.
pub(crate) fn alloc_count(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    misc: &str,
    r_defs: &BTreeMap<String, Def>,
) -> Result<(String, Vec<String>), String> {
    let cut = cut(c)?;
    let cstrs: Vec<&str> = passed
        .iter()
        .filter(|(_, k)| *k == Passed::CStr)
        .map(|(n, _)| n.as_str())
        .collect();
    let parent_and_cstr = passed
        .iter()
        .all(|(_, k)| matches!(k, Passed::CStr | Passed::Parent));
    let (&[p], true) = (cstrs.as_slice(), parent_and_cstr) else {
        return Err("a count before an allocation takes a talloc parent and one C string".into());
    };
    if !cut.allocas.is_empty() {
        return Err("the C function has locals".into());
    }
    let Some(counter) = cut.before.iter().find_map(|l| {
        l.trim()
            .strip_prefix("let mut ")?
            .strip_suffix(" : I32 := (0 : I32)")
    }) else {
        return Err("the loop keeps no `int` from 0".into());
    };
    let reads = has(
        &cut.body,
        &format!("Ptr.add {p}_v 1 (SInt.toInt {counter})"),
    ) && has(&cut.body, "← Mem.load I8 ")
        && has(&cut.body, "then break");
    let assigned = cut
        .body
        .iter()
        .filter(|l| {
            let t = l.trim();
            !t.starts_with("let ") && t.contains(" := ")
        })
        .count();
    let counts = assigned == 1
        && has(&cut.body, &format!("{counter} := "))
        && has(&cut.body, "← SInt.add ")
        && !has(&cut.body, "Mem.store");
    if !reads || !counts {
        return Err(format!(
            "the loop does not read `{p}` at the `int` it adds 1 to and write nothing else"
        ));
    }
    let r_loop = rust_loop(r_defs, rust, 1, "Std.Usize")?;
    let starts = r_defs.get(rust).is_some_and(|d| {
        let [(s, _)] = d.params.as_slice() else {
            return false;
        };
        d.body.contains(&format!("{} {s} 0#usize", short(&r_loop)))
    });
    let walks = r_defs
        .get(&r_loop)
        .is_some_and(|d| d.body.contains("clib.cstr_at "));
    if !starts || !walks {
        return Err(format!(
            "`{rust}` does not start `{r_loop}` at 0 on its slice, reading it with `cstr_at`"
        ));
    }
    let mut s = String::new();
    let mut lemmas = Vec::new();
    for f in ALLOC_LIBRARY {
        if misc != "rmpv_misc" {
            let h = format!("h_copy_{}", short(f));
            let _ = writeln!(
                s,
                "have {h} : @{misc}.{f} = @rmpv_misc.{f} := by with_unfolding_all rfl"
            );
            lemmas.push(h);
        }
    }
    lemmas.push(ALLOC_LEMMAS.to_owned());
    let simp = format!("UNFOLD, {}", lemmas.join(", "));
    let len = format!("s_{p}.val.length");
    let rule = Rule {
        rf: format!("{r_loop} s_{p}"),
        state: "i",
        ty: "Usize",
        inv: format!(
            "∃ j : Aeneas.Std.I32, m' = m ∧ n = Equiv.Loop.cI32 j ∧ \
             j.val = (i.val : Int) ∧ i.val ≤ {len}"
        ),
        measure: format!("{len} - i.val"),
        start: "0#usize".to_owned(),
        eq: &r_loop,
        out: "y",
    };
    let _ = write!(
        s,
        "cstr_cases h_{p}\nloop_intro [{simp}] ({len} + 1)\nloop_run\n{}\nalloc_rest",
        rule.apply("n : Achates.I32", &simp)
    );
    let folded = ALLOC_LIBRARY
        .iter()
        .map(|f| format!("{misc}.{f}"))
        .collect();
    Ok((s, folded))
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;
    use crate::equiv::lean;

    const C: &str = include_str!("testdata/loops_c.lean");
    const RUST: &str = include_str!("testdata/loops_rust.lean");

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    fn script_of(name: &str, passed: &[(&str, Passed)]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs
            .get(&format!("Misc.Misc.Bstr_c.{name}"))
            .ok_or("no C definition")?;
        script(
            c,
            &format!("rmpv_misc.bstr.{name}"),
            &passed,
            None,
            &c_defs,
            &r_defs,
        )
    }

    /// The scripts the checked files under `equiv/wip/loops` hold, and the
    /// loop rule of `bstr_split`'s proved attempt.
    const SCRIPTS: &str = include_str!("testdata/loops_scripts.txt");

    fn checked(name: &str) -> String {
        SCRIPTS
            .split("== ")
            .find_map(|part| part.strip_prefix(&format!("{name}\n")))
            .unwrap_or_default()
            .trim_end()
            .to_owned()
    }

    #[test]
    fn the_templates_write_the_scripts_that_were_checked() {
        let bstr = [("str", Passed::Bstr)];
        for name in ["bstr_lstrip", "bstr_strip"] {
            assert_eq!(script_of(name, &bstr), Ok(checked(name)), "{name}");
        }
        for (name, set) in [("bstrspn", "accept"), ("bstrcspn", "reject")] {
            let passed = [("str", Passed::Bstr), (set, Passed::CStr)];
            assert_eq!(script_of(name, &passed), Ok(checked(name)), "{name}");
        }
    }

    #[test]
    fn a_loop_no_template_takes_has_a_reason() {
        // Two loops of its own.
        let e = script_of("two_loops", &[("str", Passed::Bstr)]).unwrap_err();
        assert!(e.contains("2 loops of its own"), "{e}");
        // A counter, but the loop also writes the `bstr`.
        let passed = [("str", Passed::Bstr), ("accept", Passed::CStr)];
        let e = script_of("count_and_write", &passed).unwrap_err();
        assert!(e.contains("write nothing else"), "{e}");
        // A scalar argument.
        let passed = [("str", Passed::Bstr), ("c", Passed::Scalar)];
        let e = script_of("bstrspn", &passed).unwrap_err();
        assert!(e.contains("only C strings"), "{e}");
        // What the statement has that no template was checked with.
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let c = c_defs.get("Misc.Misc.Bstr_c.bstr_lstrip");
        let e = c.map(|c| script(c, "r", &[], Some("static objects"), &c_defs, &r_defs));
        assert_eq!(e, Some(Err("static objects".to_owned())));
    }

    fn scan_of(name: &str, rust: &str, passed: &[(&str, Passed)]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs
            .get(&format!("Misc.Misc.Bstr_c.{name}"))
            .ok_or("no C definition")?;
        scan_rule(c, &format!("rmpv_misc.bstr.{rust}"), &passed, &r_defs)
    }

    #[test]
    fn a_scan_before_calls_with_loops_gets_the_loop_rule_as_a_bind() {
        // The rule `bstr_split`'s proved attempt ran.
        let split = [
            ("str", Passed::Bstr),
            ("sep", Passed::CStr),
            ("rest", Passed::BstrOut),
        ];
        let rule = scan_of("bstr_split", "bstr_split", &split);
        assert_eq!(rule, Ok(checked("bstr_split")));
        // A scalar among the scanned arguments.
        let scalar = [("str", Passed::Bstr), ("sep", Passed::Scalar)];
        let e = scan_of("bstr_split", "bstr_split", &scalar).unwrap_err();
        assert!(e.contains("only C strings"), "{e}");
        // A counter, but the loop also writes the `bstr`.
        let passed = [("str", Passed::Bstr), ("accept", Passed::CStr)];
        let e = scan_of("count_and_write", "bstrspn", &passed).unwrap_err();
        assert!(e.contains("write nothing else"), "{e}");
    }

    const ALLOC_C: &str = include_str!("testdata/alloc_loop_c.lean");
    const ALLOC_RUST: &str = include_str!("testdata/alloc_loop_rust.lean");
    /// The script `col_dup`'s theorem was checked with in the stream
    /// selection, before `UNFOLD` is filled in.
    const ALLOC_SCRIPT: &str = include_str!("testdata/alloc_loop_script.txt");

    fn alloc_of(name: &str, passed: &[(&str, Passed)], misc: &str) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(ALLOC_C), defs(ALLOC_RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        let c = c_defs
            .get(&format!("Stream.Stream.Cookies_c.{name}"))
            .ok_or("no C definition")?;
        let rust = "rmpv_stream.cookies.col_dup";
        let (script, folded) = alloc_count(c, rust, &passed, misc, &r_defs)?;
        let library = ["clib.cstr_at", "clib.strndup"].map(|f| format!("{misc}.{f}"));
        assert_eq!(folded, library.to_vec(), "{name}");
        Ok(script)
    }

    #[test]
    fn a_count_before_an_allocation_gets_the_loop_rule_then_the_allocation_steps() {
        let passed = [("talloc_ctx", Passed::Parent), ("src", Passed::CStr)];
        let stream = alloc_of("col_dup", &passed, "rmpv_stream.rmpv_misc");
        assert_eq!(stream, Ok(ALLOC_SCRIPT.trim_end().to_owned()));
        // In the crate that defines the library functions, no copy to
        // rewrite.
        let own = alloc_of("col_dup", &passed, "rmpv_misc").unwrap_or_default();
        assert!(own.starts_with("cstr_cases h_src\n"), "{own}");
        assert!(own.contains("[UNFOLD, Equiv.strndup_ok, "), "{own}");
        assert!(own.ends_with("\nalloc_rest"), "{own}");
    }

    #[test]
    fn a_count_before_an_allocation_the_template_does_not_take_has_a_reason() {
        let passed = [("talloc_ctx", Passed::Parent), ("src", Passed::CStr)];
        let misc = "rmpv_stream.rmpv_misc";
        let e = alloc_of("two_counters", &passed, misc).unwrap_err();
        assert!(e.contains("write nothing else"), "{e}");
        let e = alloc_of("with_local", &passed, misc).unwrap_err();
        assert!(e.contains("has locals"), "{e}");
        let bstr = [("talloc_ctx", Passed::Parent), ("src", Passed::Bstr)];
        let e = alloc_of("col_dup", &bstr, misc).unwrap_err();
        assert!(e.contains("one C string"), "{e}");
    }

    #[test]
    fn a_call_with_a_loop_is_one_of_a_definition_that_loops() {
        let def = |name: &str, body: &str| Def {
            name: name.to_owned(),
            params: Vec::new(),
            ret: "M Unit".to_owned(),
            body: body.to_owned(),
            axiom: false,
            text: String::new(),
        };
        let c_defs: BTreeMap<String, Def> = [
            def("M.A.own", "  for _ in Fuel.mk fuel do"),
            def("M.A.walk", "  for _ in Fuel.mk fuel do"),
            def("M.A.plain", "  pure ()"),
        ]
        .into_iter()
        .map(|d| (d.name.clone(), d))
        .collect();
        let lines = [
            "  let a ← A.walk fuel",
            "  M.A.walk fuel",
            "  A.plain fuel",
            "  A.own fuel",
        ];
        assert_eq!(looping_calls(&lines, "M.A.own", &c_defs), ["M.A.walk"]);
    }
}
