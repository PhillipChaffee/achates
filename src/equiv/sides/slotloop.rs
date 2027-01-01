//! The loop tier's template for a function of one `struct bstr` through a
//! pointer whose loop moves that `bstr` and may return from inside it
//! (`bstr_decode_partial_utf8`): each pass reads the byte at the start and
//! moves the start one byte on (`s->start++; s->len--`). The port's loop
//! is a recursive function over an offset into the slice that sets a flag
//! where the C side returns, and returns at its next call.
//!
//! The invariant: the 16 bytes of the `bstr` hold the view of the slice
//! from the offset, each local the C loop sets holds the port's value of
//! the same name, and the C side has not returned (the flag is clear). The
//! steps are in `Equiv/SlotLoop.lean`, which only the theorems of this
//! template, and the callers that take them as steps, import.
//!
//! A caller that passes its local copy of a `bstr` argument and copies it
//! back through an out pointer (`bstr_decode_utf8`) needs to know that the
//! view still points into the argument's block, which is not the out
//! pointer's. In such a caller's script the callee's theorem says so
//! ([`restated`]); the template's leaves prove it.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Row, Scripted, Sides, calls, lean, loops};
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;

/// The module of the steps, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.SlotLoop", "Equiv/SlotLoop.lean");

/// The module of the facts the steps build on, and its file. The step
/// logic builds on it too (`Equiv/SimOut.lean`), without the steps, which
/// extend the loop tier's tactics and so leave a callee's loop of another
/// shape unproved.
pub(super) const FACTS: (&str, &str) = ("Equiv.SlotFacts", "Equiv/SlotFacts.lean");

/// The C types of the locals the template relates to the port's.
const SCALARS: [&str; 8] = ["U8", "U16", "U32", "U64", "I8", "I16", "I32", "I64"];

/// The template's first step after the facts, which tells its theorems
/// from others' in a caller's script.
const INTRO: &str = "slot_intro [";

impl Sides {
    /// The template's script for `c_def`, if it fits, with the definitions
    /// its callees' theorems leave folded and the module of its steps.
    pub(super) fn slot_loop_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, Passed)],
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if row.adjacency || !reach.axioms.is_empty() {
            return None;
        }
        let summaries = self.summaries(c_def);
        let sides = (&self.c_defs, &self.r_defs, self.project.r_root.as_str());
        let script = script(c_def, rust, passed, &summaries, sides).ok()?;
        let mut s = Scripted::of(script, &summaries);
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// `s`, a caller's script, with each theorem of a callee the template
/// proves restated to say where its `bstr`'s view points after
/// (`Equiv.ViewStays`). The script is unchanged where it has none.
pub(super) fn restated(mut s: Scripted) -> Scripted {
    s.script = restate(&s.script);
    s
}

/// The theorem `h` of a callee with where its `bstr`'s view points after,
/// as [`restated`] says it; `h` as it is where the template does not prove
/// it.
pub(super) fn stays(h: &Summary) -> Summary {
    let text = h.have(&[]);
    let lines: Vec<&str> = text.lines().collect();
    let line = lines
        .split_first()
        .and_then(|(first, rest)| stays_have(first, rest));
    let head = format!("have h_{} {} : ", h.name, h.binders);
    let stated = line
        .as_deref()
        .and_then(|l| l.strip_prefix(&head)?.strip_suffix(" := by"));
    let mut out = h.clone();
    if let Some(s) = stated {
        s.clone_into(&mut out.statement);
    }
    out
}

/// `script` with `Equiv.ViewStays` of the `bstr` added to each `have` of a
/// theorem whose steps, a level in, are the template's ([`INTRO`]).
fn restate(script: &str) -> String {
    let lines: Vec<&str> = script.lines().collect();
    let mut changed = false;
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    for (i, line) in lines.iter().enumerate() {
        let rest = lines.get(i + 1..).unwrap_or_default();
        if let Some(l) = stays_have(line, rest) {
            changed = true;
            out.push(l);
        } else {
            out.push((*line).to_owned());
        }
    }
    if !changed {
        return script.to_owned();
    }
    let mut text = out.join("\n");
    if script.ends_with('\n') {
        text.push('\n');
    }
    text
}

/// The number of spaces `line` starts with.
fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// `line`, a callee's `have` whose steps are the lines of `rest` deeper
/// than it, with `Equiv.ViewStays m m' x` after `Equiv.BstrIn m' x y.2`,
/// where `x` is its `bstr` and the steps are the template's.
fn stays_have(line: &str, rest: &[&str]) -> Option<String> {
    let base = indent(line);
    line.trim_start().strip_prefix("have h_")?;
    let x = line
        .split_once(" : Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(")?
        .1
        .split_once(", 16)]")?
        .0;
    let ours = rest
        .iter()
        .take_while(|l| indent(l) > base)
        .any(|l| indent(l) == base + 2 && l.trim_start().starts_with(INTRO));
    let bstr = format!("Equiv.BstrIn m' {x} y.2) (fun fuel");
    (ours && line.contains(&bstr)).then(|| {
        let stays = format!("Equiv.BstrIn m' {x} y.2 ∧ Equiv.ViewStays m m' {x}) (fun fuel");
        line.replacen(&bstr, &stays, 1)
    })
}

/// A local the C loop sets, which the loop keeps in its state.
#[derive(Debug, PartialEq, Eq)]
struct Local<'a> {
    /// Its type, one of [`SCALARS`].
    ty: &'a str,
    /// The name the port gives it: the C name without the number the
    /// emitter adds (`codepoint_1` is `codepoint`).
    port: &'a str,
}

/// What a part of the port loop's state is to the C side.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    /// The C local of that index.
    Local(usize),
    /// The offset into the slice, where the `bstr` starts.
    Offset,
    /// Set where the C side returns from inside the loop.
    Flag,
}

/// The port's loop: the recursive function, the number of its leading
/// parameters every call passes on as they are, and its state's parts
/// (the parameters after those) as `(name, type)`.
#[derive(Debug)]
struct PortLoop<'a> {
    name: &'a str,
    fixed: usize,
    state: &'a [(String, String)],
    /// The names of the parts it returns, in order.
    result: Vec<String>,
}

/// The script of `c`, whose parameters pass as `passed`, against `rust`,
/// with the callees' theorems `summaries` as steps; `sides` are the C and
/// Rust definitions and the port's root namespace. Fails, with the reason,
/// where the template does not fit.
fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    sides: (&BTreeMap<String, Def>, &BTreeMap<String, Def>, &str),
) -> Result<String, String> {
    let (c_defs, r_defs, root) = sides;
    let [(p, Passed::BstrRef)] = passed else {
        return Err("the template takes one `struct bstr` through a pointer alone".to_owned());
    };
    calls::all_have_theorems(c, summaries, c_defs, None)?;
    let cut = loops::cut(c)?;
    if !cut.allocas.is_empty() {
        return Err("the C function has locals in memory".to_owned());
    }
    let ret = inner_return(&cut.body)?;
    let ret_ty = c
        .ret
        .strip_prefix("M ")
        .filter(|t| SCALARS.contains(t))
        .ok_or_else(|| format!("the C result `{}` is not a scalar", c.ret))?;
    let locals = loop_locals(&cut)?;
    let port = port_loop(r_defs, rust, root)?;
    let roles = roles(&locals, port.state)?;
    let rule = Rule {
        p,
        ret_ty,
        ret,
        locals: &locals,
        port: &port,
        roles: &roles,
    };
    let mut s = String::new();
    for h in summaries {
        s.push_str(&h.have(passed));
    }
    let _ = write!(
        s,
        "bstr_in_cases h_{p}\nother_facts\nslot_intro [UNFOLD] (s_{p}.val.length + 1)\n\
         slot_run\nloop_run\nall_goals try slot_at_leaf\nall_goals (\n  \
         slot_loop (f := {}) (fixed := {})\n    (inv := {})\n    (post := {})\n    \
         (measure := {})\n    [UNFOLD]\n  slot_rest [UNFOLD])",
        port.name,
        port.fixed,
        rule.inv(),
        rule.post(),
        rule.measure(),
    );
    Ok(s)
}

/// The value the C loop returns from inside, the same at each `return`,
/// as the invariant writes it.
fn inner_return(body: &[&str]) -> Result<String, String> {
    let values: Vec<&str> = body
        .iter()
        .filter_map(|l| l.trim().strip_prefix("return (")?.strip_suffix(')'))
        .collect();
    let Some(&first) = values.first() else {
        return Err("the C loop does not return from inside".to_owned());
    };
    if values.iter().any(|v| *v != first) {
        return Err("the C loop returns different values from inside".to_owned());
    }
    first
        .strip_prefix("SInt.ofInt ")
        .map(|v| format!("Achates.SInt.ofInt {v}"))
        .ok_or_else(|| format!("the C loop returns `{first}`, not a constant"))
}

/// The C locals the loop sets: those declared before it (`let mut`) that
/// its body assigns, in the order of their declarations, which is the
/// order of the loop's state after the value it may return.
fn loop_locals<'a>(cut: &loops::Cut<'a>) -> Result<Vec<Local<'a>>, String> {
    let mut out = Vec::new();
    for l in &cut.before {
        let Some((name, rest)) = l
            .trim()
            .strip_prefix("let mut ")
            .and_then(|d| d.split_once(" : "))
        else {
            continue;
        };
        let set = format!("{name} := ");
        if !cut.body.iter().any(|b| b.trim().starts_with(&set)) {
            continue;
        }
        let ty = rest.split_whitespace().next().unwrap_or_default();
        if !SCALARS.contains(&ty) {
            return Err(format!(
                "the C loop sets `{name}`, of type `{ty}`, not a scalar"
            ));
        }
        let port = name
            .rsplit_once('_')
            .filter(|(_, n)| n.chars().all(|c| c.is_ascii_digit()))
            .map_or(name, |(base, _)| base);
        out.push(Local { ty, port });
    }
    if out.is_empty() {
        return Err("the C loop sets no local".to_owned());
    }
    Ok(out)
}

/// The one recursive function `rust` reaches, as a loop over a state.
fn port_loop<'a>(
    r_defs: &'a BTreeMap<String, Def>,
    rust: &str,
    root: &str,
) -> Result<PortLoop<'a>, String> {
    let found: Vec<&Def> = lean::reach(r_defs, rust, &[root])
        .iter()
        .filter_map(|n| r_defs.get(n))
        .filter(|d| d.recursive())
        .collect();
    let &[d] = found.as_slice() else {
        return Err(format!(
            "the Rust side reaches {} loops, the template takes one",
            found.len()
        ));
    };
    let calls = recursive_calls(d);
    let fixed = calls
        .iter()
        .map(|args| {
            args.iter()
                .zip(&d.params)
                .take_while(|(a, (n, _))| *a == n)
                .count()
        })
        .min()
        .unwrap_or(0);
    let state = d.params.get(fixed..).unwrap_or_default();
    if calls.is_empty() || state.is_empty() {
        return Err(format!("`{}` does not call itself on a new state", d.name));
    }
    let result = loop_result(d, state)?;
    Ok(PortLoop {
        name: &d.name,
        fixed,
        state,
        result,
    })
}

/// The arguments of each call `d` makes of itself, a word each.
fn recursive_calls(d: &Def) -> Vec<Vec<&str>> {
    let words: Vec<&str> = d.body.split_whitespace().collect();
    let own = |w: &str| d.name == w || d.name.ends_with(&format!(".{w}"));
    words
        .iter()
        .enumerate()
        .filter(|(_, w)| own(w))
        .map(|(i, _)| {
            words
                .iter()
                .skip(i + 1)
                .take(d.params.len())
                .copied()
                .collect()
        })
        .collect()
}

/// The names of the parts of the state the loop `d` returns: each of its
/// results is the same tuple of them.
fn loop_result(d: &Def, state: &[(String, String)]) -> Result<Vec<String>, String> {
    let tuples: Vec<&str> = d
        .body
        .lines()
        .filter_map(|l| l.split_once("ok (")?.1.strip_suffix(')'))
        .collect();
    let Some(&first) = tuples.first() else {
        return Err(format!("`{}` returns no tuple of its state", d.name));
    };
    let names: Vec<String> = first.split(", ").map(str::to_owned).collect();
    let known = |n: &String| state.iter().any(|(s, _)| s == n);
    if tuples.iter().any(|t| *t != first) || !names.iter().all(known) {
        return Err(format!(
            "`{}` returns other than parts of its state",
            d.name
        ));
    }
    Ok(names)
}

/// The role of each part of the port loop's `state`: the C local of the
/// same name and type, else the offset (a `usize`) or the flag (a
/// `bool`), one of each; every C local has its part.
fn roles(locals: &[Local<'_>], state: &[(String, String)]) -> Result<Vec<Role>, String> {
    let roles: Vec<Role> = state
        .iter()
        .map(|(n, t)| {
            let local = locals
                .iter()
                .position(|l| l.port == n && t.strip_prefix("Std.") == Some(l.ty));
            match (local, t.as_str()) {
                (Some(i), _) => Ok(Role::Local(i)),
                (None, "Std.Usize") => Ok(Role::Offset),
                (None, "Bool") => Ok(Role::Flag),
                (None, _) => Err(format!("the port's `{n}` is no C local the loop sets")),
            }
        })
        .collect::<Result<_, _>>()?;
    let count = |r: Role| roles.iter().filter(|x| **x == r).count();
    if count(Role::Offset) != 1 || count(Role::Flag) != 1 {
        return Err("the port's loop needs one offset and one flag".to_owned());
    }
    if (0..locals.len()).any(|i| count(Role::Local(i)) != 1) {
        return Err("a local the C loop sets is not in the port's loop".to_owned());
    }
    Ok(roles)
}

/// Part `i` of the tuple `x` of `n` parts.
fn part(x: &str, i: usize, n: usize) -> String {
    let rest = ".2".repeat(i.min(n - 1));
    if i + 1 < n {
        format!("{x}{rest}.1")
    } else {
        format!("{x}{rest}")
    }
}

/// The C value of a port value `x` of the C local type `ty`.
fn c_value(ty: &str, x: &str) -> String {
    if ty == "I32" {
        format!("Equiv.Loop.cI32 {x}")
    } else {
        format!("⟨{x}.bv⟩")
    }
}

/// The port's type `t` as a statement writes it.
fn port_type(t: &str) -> String {
    t.strip_prefix("Std.")
        .map_or_else(|| t.to_owned(), |s| format!("Aeneas.Std.{s}"))
}

/// The parts of the rule: the pointer parameter `p`, the C result's type
/// and the value the loop returns from inside, the C locals and the port
/// loop with the role of each part of its state.
struct Rule<'a> {
    p: &'a str,
    ret_ty: &'a str,
    ret: String,
    locals: &'a [Local<'a>],
    port: &'a PortLoop<'a>,
    roles: &'a [Role],
}

impl Rule<'_> {
    /// The C loop's state: the value it may return, then the locals.
    fn c_state(&self) -> String {
        let mut s = format!("Option Achates.{}", self.ret_ty);
        for l in self.locals {
            let _ = write!(s, " × Achates.{}", l.ty);
        }
        s
    }

    /// The name of the part of the port's state in the role `r`.
    fn named(&self, r: Role) -> &str {
        self.roles
            .iter()
            .zip(self.port.state)
            .find(|(x, _)| **x == r)
            .map_or("", |(_, (n, _))| n.as_str())
    }

    /// The bytes of the `bstr` after the start moved to `offset`, in the
    /// memory `m'`.
    fn moved(&self, offset: &str) -> String {
        let p = self.p;
        format!(
            "Equiv.Unchanged (Equiv.setBstr m h_{p}_b h_{p}_o (.obj h_{p}_view_b po) k) m' ∧ \
             po = h_{p}_view_o + ({offset}.val : Int) ∧ \
             k = Achates.UInt.ofNat 64 (s_{p}.val.length - {offset}.val)"
        )
    }

    fn inv(&self) -> String {
        let names: Vec<String> = self
            .port
            .state
            .iter()
            .map(|(n, _)| format!("r_{n}"))
            .collect();
        let types: Vec<String> = self.port.state.iter().map(|(_, t)| port_type(t)).collect();
        let locals: Vec<String> = self
            .locals
            .iter()
            .enumerate()
            .map(|(i, l)| c_value(l.ty, &format!("r_{}", self.named(Role::Local(i)))))
            .collect();
        let offset = format!("r_{}", self.named(Role::Offset));
        format!(
            "fun (cst : {}) m' (({}) : {}) => ∃ (po : Int) (k : Achates.U64), {} ∧ \
             cst = (none, {}) ∧ r_{} = false ∧ {offset}.val ≤ s_{}.val.length",
            self.c_state(),
            names.join(", "),
            types.join(" × "),
            self.moved(&offset),
            locals.join(", "),
            self.named(Role::Flag),
            self.p,
        )
    }

    /// The part of the loop's result named `n`.
    fn result(&self, n: &str) -> Option<String> {
        let r = &self.port.result;
        let i = r.iter().position(|x| x == n)?;
        Some(part("y", i, r.len()))
    }

    fn post(&self) -> String {
        let types: Vec<String> = self
            .port
            .result
            .iter()
            .filter_map(|n| self.port.state.iter().find(|(s, _)| s == n))
            .map(|(_, t)| port_type(t))
            .collect();
        let mut binders = format!(
            "(po : Int) (k : Achates.U64) (ret : Option Achates.{})",
            self.ret_ty
        );
        let mut locals = Vec::new();
        for (i, l) in self.locals.iter().enumerate() {
            if let Some(y) = self.result(self.named(Role::Local(i))) {
                locals.push(c_value(l.ty, &y));
            } else {
                let _ = write!(binders, " (c_{} : Achates.{})", l.port, l.ty);
                locals.push(format!("c_{}", l.port));
            }
        }
        let offset = self.result(self.named(Role::Offset)).unwrap_or_default();
        let flag = self.result(self.named(Role::Flag)).unwrap_or_default();
        format!(
            "fun (cst : {}) m' (y : {}) => ∃ {binders}, {} ∧ cst = (ret, {}) ∧ \
             {offset}.val ≤ s_{}.val.length ∧ ((ret = some ({}) ∧ {flag} = true) ∨ \
             (ret = none ∧ {flag} = false))",
            self.c_state(),
            types.join(" × "),
            self.moved(&offset),
            locals.join(", "),
            self.p,
            self.ret,
        )
    }

    fn measure(&self) -> String {
        let state = self.port.state;
        let i = self
            .roles
            .iter()
            .position(|r| *r == Role::Offset)
            .unwrap_or(0);
        format!(
            "fun st => s_{}.val.length - {}.val",
            self.p,
            part("st", i, state.len())
        )
    }
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::*;

    const C: &str = include_str!("../testdata/slotloop_c.lean");
    const RUST: &str = include_str!("../testdata/slotloop_rust.lean");
    /// The script the generator wrote for `bstr_decode_partial_utf8`,
    /// which Lean checked with the theorem of
    /// `bstr_parse_utf8_code_length` (`TACTIC` here) proved at the
    /// enumeration tier.
    const SCRIPT: &str = include_str!("../testdata/slotloop_script.txt");

    fn defs(text: &str) -> BTreeMap<String, Def> {
        lean::parse(text)
            .into_iter()
            .map(|d| (d.name.clone(), d))
            .collect()
    }

    fn callee() -> Summary {
        let text = "/-- doc -/\ntheorem bstr_parse_utf8_code_length (m : Achates.Mem) \
                    (b : Achates.U8) :\n    Equiv.Equal (fun r m' y => Equiv.Unchanged m m' \
                    ∧ y = (Equiv.i32 r))\n      (fun fuel => \
                    Misc.Misc.Bstr_c.bstr_parse_utf8_code_length fuel b) m\n      \
                    (rmpv_misc.bstr.bstr_parse_utf8_code_length (Equiv.u8 b)) := by\n  TACTIC\n";
        Summary::of(
            "bstr_parse_utf8_code_length",
            text,
            "TACTIC".to_owned(),
            Vec::new(),
            "rmpv_misc.bstr.bstr_parse_utf8_code_length",
        )
        .unwrap()
    }

    fn script_of(c: &Def, passed: &[(&str, Passed)], hs: &[Summary]) -> Result<String, String> {
        let (c_defs, r_defs) = (defs(C), defs(RUST));
        let passed: Vec<(String, Passed)> =
            passed.iter().map(|(n, k)| ((*n).to_owned(), *k)).collect();
        script(
            c,
            "rmpv_misc.bstr.bstr_decode_partial_utf8",
            &passed,
            hs,
            (&c_defs, &r_defs, "rmpv_misc"),
        )
    }

    fn decode() -> Def {
        defs(C)["Misc.Misc.Bstr_c.bstr_decode_partial_utf8"].clone()
    }

    #[test]
    fn a_loop_that_moves_a_bstr_and_returns_from_inside_gets_the_script_lean_checked() {
        let s = script_of(&decode(), &[("s", Passed::BstrRef)], &[callee()]).unwrap();
        assert_eq!(s, SCRIPT.trim_end());
    }

    #[test]
    fn the_template_needs_every_callees_theorem_and_one_bstr_through_a_pointer() {
        let c = decode();
        let e = script_of(&c, &[("s", Passed::BstrRef)], &[]).unwrap_err();
        assert!(e.contains("no theorem to use as a step"), "{e}");
        let e = script_of(&c, &[("s", Passed::Bstr)], &[callee()]).unwrap_err();
        assert!(e.contains("one `struct bstr` through a pointer"), "{e}");
    }

    /// `c`'s definition with `from` replaced by `to`.
    fn edited(from: &str, to: &str) -> Def {
        let mut d = decode();
        assert!(d.body.contains(from), "{from}");
        d.body = d.body.replace(from, to);
        d
    }

    #[test]
    fn the_c_loop_must_return_one_constant_and_set_scalars_the_port_keeps() {
        let one = &[("s", Passed::BstrRef)];
        let cases = [
            (
                edited(
                    "return (SInt.ofInt 32 (-2))\n        let t16",
                    "return (SInt.ofInt 32 (-3))\n        let t16",
                ),
                "different values",
            ),
            (
                edited("return (SInt.ofInt 32 (-2))", "return (t15)"),
                "not a constant",
            ),
            (
                edited("return (SInt.ofInt 32 (-2))", "pure ()"),
                "does not return from inside",
            ),
            (
                edited("n_3 := t27", "pure ()"),
                "the port's `n` is no C local",
            ),
            (
                edited("n_3 := t27", "n_3 := t27\n      bytes_2 := t27"),
                "is not in the port's loop",
            ),
            (
                edited("let mut n_3 : I32", "let mut n_3 : Ptr"),
                "not a scalar",
            ),
            (
                edited("let mut codepoint_1 : U32", "let mut codepoint_1 : U64"),
                "no C local the loop sets",
            ),
        ];
        for (c, why) in cases {
            let e = script_of(&c, one, &[callee()]).unwrap_err();
            assert!(e.contains(why), "{why}: {e}");
        }
        let mut c = decode();
        c.ret = "M Agg".to_owned();
        let e = script_of(&c, one, &[callee()]).unwrap_err();
        assert!(e.contains("not a scalar"), "{e}");
        let c = edited("codepoint_1 := t20", "pure ()");
        let c = Def {
            body: c.body.replace("n_3 := t27", "pure ()"),
            ..c
        };
        let e = script_of(&c, one, &[callee()]).unwrap_err();
        assert!(e.contains("sets no local"), "{e}");
    }

    /// The port loop `rust` reaches in the test data with each `(from, to)`
    /// of `edits` made.
    fn port_of(rust: &str, edits: &[(&str, &str)]) -> Result<String, String> {
        let text = edits
            .iter()
            .fold(RUST.to_owned(), |t, (from, to)| t.replace(from, to));
        let r_defs = defs(&text);
        port_loop(&r_defs, rust, "rmpv_misc")
            .map(|p| format!("{} {} {:?}", p.name, p.fixed, p.result))
    }

    fn port_with(edits: &[(&str, &str)]) -> Result<String, String> {
        port_of("rmpv_misc.bstr.bstr_decode_partial_utf8", edits)
    }

    #[test]
    fn the_port_loop_is_the_one_recursive_function_reached_with_its_fixed_parameters() {
        assert_eq!(
            port_with(&[]).unwrap(),
            "rmpv_misc.bstr.decode_utf8_sequence_loop 2 [\"codepoint\", \"pos\", \"truncated\"]"
        );
        let e = port_of("rmpv_misc.bstr.check_decoded_utf8", &[]).unwrap_err();
        assert!(e.contains("reaches 0 loops"), "{e}");
        let same = "codepoint pos n truncated";
        let e = port_with(&[
            ("codepoint1 pos1 n1 truncated", same),
            ("codepoint pos n true", same),
        ])
        .unwrap_err();
        assert!(e.contains("on a new state"), "{e}");
        let e = port_with(&[(
            "then ok (codepoint, pos, truncated)",
            "then ok (codepoint, pos, true)",
        )])
        .unwrap_err();
        assert!(e.contains("returns other than parts of its state"), "{e}");
        let e = port_with(&[("ok (codepoint, pos, truncated)", "ok codepoint")]).unwrap_err();
        assert!(e.contains("returns no tuple"), "{e}");
    }

    #[test]
    fn the_port_state_needs_one_offset_and_one_flag() {
        let locals = [Local {
            ty: "U32",
            port: "codepoint",
        }];
        let st = |xs: &[(&str, &str)]| -> Vec<(String, String)> {
            xs.iter()
                .map(|(n, t)| ((*n).to_owned(), (*t).to_owned()))
                .collect()
        };
        let ok = roles(
            &locals,
            &st(&[
                ("codepoint", "Std.U32"),
                ("pos", "Std.Usize"),
                ("b", "Bool"),
            ]),
        );
        assert_eq!(ok.unwrap(), [Role::Local(0), Role::Offset, Role::Flag]);
        let e = roles(
            &locals,
            &st(&[("codepoint", "Std.U32"), ("pos", "Std.Usize")]),
        )
        .unwrap_err();
        assert!(e.contains("one offset and one flag"), "{e}");
        let e = roles(&locals, &st(&[("x", "Std.I8"), ("pos", "Std.Usize")])).unwrap_err();
        assert!(e.contains("no C local"), "{e}");
    }

    #[test]
    fn a_callee_the_template_proves_says_where_its_view_points_in_a_caller() {
        let have = "have h_f (m : Achates.Mem) (s : Achates.Ptr) (s_s : Aeneas.Std.Slice Aeneas.Std.U8) (h_s : Equiv.BstrIn m s s_s) : Equiv.Equal (fun r m' y => Equiv.UnchangedIn m m' [(s, 16)] ∧ y.1 = (Equiv.i32 r) ∧ Equiv.BstrIn m' s y.2) (fun fuel => C.f fuel s) m (R.f s_s) := by";
        let ours = format!(
            "{have}\n  bstr_in_cases h_s\n  slot_intro [C.f] (s_s.val.length + 1)\n  slot_run\nbstr_cases h_x\n"
        );
        let script = restate(&ours);
        assert!(
            script.contains(
                "Equiv.BstrIn m' s y.2 ∧ Equiv.ViewStays m m' s) (fun fuel => C.f fuel s)"
            )
        );
        assert_eq!(script.lines().count(), ours.lines().count());
        assert!(script.ends_with("bstr_cases h_x\n"));
        assert_eq!(restate(&script), script, "restated once");
        // Another template's theorem, and the template's steps a level
        // further in (a callee's callee), stay as they are.
        for other in [
            format!("{have}\n  bstr_in_cases h_s\n  ev_run [C.f] 0\nslot_intro [C.g] 1\n"),
            format!("{have}\n  have h_g := by\n    slot_intro [C.g] 1\n"),
        ] {
            assert_eq!(restate(&other), other);
        }
    }

    #[test]
    fn parts_of_a_tuple_are_read_by_projections() {
        assert_eq!(part("y", 0, 1), "y");
        assert_eq!(part("y", 0, 3), "y.1");
        assert_eq!(part("y", 1, 3), "y.2.1");
        assert_eq!(part("y", 2, 3), "y.2.2");
        assert_eq!(c_value("U8", "x"), "⟨x.bv⟩");
        assert_eq!(port_type("Bool"), "Bool");
    }

    #[test]
    fn a_loop_returns_the_same_parts_of_its_state_everywhere() {
        let state = [("a", "Std.U32"), ("b", "Bool")].map(|(n, t)| (n.to_owned(), t.to_owned()));
        let of = |body: &str| {
            let text =
                format!("namespace k\n\ndef f (a : Std.U32) : Result Unit :=\n{body}\n\nend k\n");
            loop_result(defs(&text).get("k.f").unwrap(), &state)
        };
        assert_eq!(
            of("  if a\n  then ok (b, a)\n  else ok (b, a)").unwrap(),
            ["b", "a"]
        );
        for body in [
            "  if a\n  then ok (b, a)\n  else ok (a, b)",
            "  if a\n  then ok (b, c)\n  else ok (b, c)",
            "  ok a",
        ] {
            assert!(of(body).is_err(), "{body}");
        }
        assert_eq!(part("y", 1, 2), "y.2");
    }
}
