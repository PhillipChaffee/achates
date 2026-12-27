//! The loop tier's template for a function that decodes pairs of bytes of
//! a `struct bstr` into a talloc array it allocates before the loop
//! (`bstr_decode_hex`): `talloc_array(ctx, char, hex.len / 2)`; then, while
//! two bytes are left, a value of each from a callee that has a theorem
//! (`h_to_i`), the `bstr` moved two bytes on (`bstr_splice(hex, 2,
//! hex.len)`), `talloc_free(arr)` and false where a value is negative, and
//! `arr[len++] = (a << 4) | b`; after the loop, `*out = (struct bstr){arr,
//! len}` and true. The port reserves a vector of the same capacity, pushes
//! the same bytes in a recursive loop over the slice left, and returns
//! `Some` of the vector, or `None`.
//!
//! The invariant (`Equiv.FillInv`): the memory is the caller's with the C
//! side's three blocks (`Equiv.fillMem`), the copy of the argument holds a
//! view of the bytes left, the array holds the port's vector and the count
//! is its length. The steps are in `Equiv/FillTactic.lean`, over the
//! lemmas of `Equiv/Fill.lean`; only the theorems of this template import
//! them. Freeing the array frees it alone where every live allocation's
//! parent is a block of the caller's memory, which the statement assumes
//! (`Equiv.ParentsIn`, `equiv/parents.rs`).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Row, Scripted, Sides, calls, loops};
use crate::equiv::blocks::with_block;
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;
use crate::equiv::views;

/// The module of the tactics, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.FillTactic", "Equiv/FillTactic.lean");

/// The module of the lemmas the tactics use, and its file.
pub(super) const LEMMAS: (&str, &str) = ("Equiv.Fill", "Equiv/Fill.lean");

/// The Rust types of the port's slice, vector and result.
const SLICE: &str = "Slice Std.U8";
const VEC: &str = "alloc.vec.Vec Std.U8";
const RESULT: &str = "Result (Option (alloc.vec.Vec Std.U8))";

/// The C side's `2` as the code compares and divides with it, and as it
/// passes it to `bstr_splice`.
const TWO_U64: &str = "(SInt.toU 64 (2 : I32))";

impl Sides {
    /// The script of the template, where it fits ([`script`]): it imports
    /// the tactics' module.
    pub(super) fn fill_loop_script(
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
        let script = script(
            c_def,
            rust,
            passed,
            &summaries,
            (&self.c_defs, &self.r_defs),
        )
        .ok()?;
        let mut s = Scripted::of(script, &summaries);
        s.imports.insert(MODULE.0.to_owned());
        reach.c_loop = CLoop::Template;
        Some(s)
    }
}

/// The names the C side gives: the `bstr` argument and the pointer the
/// result goes through (parameters), the array and its count (variables)
/// and the local that builds the result.
struct Names<'a> {
    x: &'a str,
    out: &'a str,
    arr: &'a str,
    len: &'a str,
    local: &'a str,
}

/// The script of `c` against `rust`, with the callees' theorems
/// `summaries` as steps; `sides` are the C and Rust definitions. Fails,
/// with the reason, where the template does not fit.
fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    sides: (&BTreeMap<String, Def>, &BTreeMap<String, Def>),
) -> Result<String, String> {
    let (c_defs, r_defs) = sides;
    let (parent, x, out) = params(passed)?;
    let cut = loops::cut(c)?;
    let [copy, local] = cut.allocas.as_slice() else {
        return Err("the C function's locals are not two `struct bstr`s".to_owned());
    };
    let bstr = |a: &loops::Alloca| a.size == 16 && a.align == 8;
    if copy.name != format!("{x}_p") || !bstr(copy) || !bstr(local) {
        return Err("the C function's locals are not two `struct bstr`s".to_owned());
    }
    let (arr, len) = allocated(&cut.before, parent, out)?;
    let n = Names {
        x,
        out,
        arr,
        len,
        local: &local.name,
    };
    pass(&cut.body, &n)?;
    built(&after(c, &cut), &n)?;
    steps(c, &cut, summaries, c_defs)?;
    let r_loop = port(rust, r_defs)?;
    let mut s = String::new();
    for h in summaries {
        s.push_str(&with_tail(&with_block(h).have(passed)));
    }
    let _ = write!(
        s,
        "bstr_cases h_{x}\n\
         slot_cases h_{out}\n\
         loop_intro [UNFOLD, Equiv.fill_obj_bne_null] (s_{x}.val.length + 1)\n\
         fill_start\n\
         loop_apply (rf := fun (st : Aeneas.Std.Slice Aeneas.Std.U8 × \
         Aeneas.Std.alloc.vec.Vec Aeneas.Std.U8) => {r_loop} st.1 st.2)\n  \
         (inv := Equiv.FillInv m h_{x}_b s_{x}.val.length {parent})\n  \
         (post := Equiv.FillPost m s_{x}.val.length {parent})\n  \
         (measure := fun st => st.1.val.length)\n  \
         (start := (s_{x}, Aeneas.Std.alloc.vec.Vec.new Aeneas.Std.U8))\n\
         case step => fill_pass {r_loop}.eq_1 h_{x}_small\n\
         case init => fill_begin\n\
         case fuel => fill_fuel\n\
         case rest => fill_after h_{x}_small",
    );
    Ok(s)
}

/// The parameters: a talloc parent, one `bstr` and one pointer a `bstr`
/// is written through, in any order, and nothing else.
fn params(passed: &[(String, Passed)]) -> Result<(&str, &str, &str), String> {
    let one = |k: Passed| {
        let mut it = passed.iter().filter(|(_, p)| *p == k);
        match (it.next(), it.next()) {
            (Some((n, _)), None) => Some(n.as_str()),
            _ => None,
        }
    };
    match (
        one(Passed::Parent),
        one(Passed::Bstr),
        one(Passed::BstrOut),
        passed.len(),
    ) {
        (Some(p), Some(x), Some(o), 3) => Ok((p, x, o)),
        _ => Err(
            "the template takes a talloc parent, one `bstr` and one pointer a `bstr` is \
             written through"
                .to_owned(),
        ),
    }
}

/// The value `let v : T ← f` or `let mut v : T := f` gives `v`, where a
/// line of `lines` names `v` so.
fn value<'a>(lines: &[&'a str], prefix: &str, sep: &str) -> Option<(&'a str, &'a str)> {
    lines.iter().find_map(|l| {
        let (lhs, rhs) = l.trim().strip_prefix(prefix)?.split_once(sep)?;
        Some((lhs, rhs))
    })
}

/// Before the loop: false where the pointer the result goes through is
/// NULL, the array of half the argument's length under the parent, and
/// the count from 0. Returns the array's and the count's names.
fn allocated<'a>(
    before: &[&'a str],
    parent: &str,
    out: &str,
) -> Result<(&'a str, &'a str), String> {
    let not = || {
        "before the loop the C side does not allocate an array of half the `bstr`'s length \
         under the parent"
            .to_owned()
    };
    let checks = loops::has(before, &format!("if (!({out}_v != Ptr.null)) then"))
        && loops::has(before, "← UInt.div ")
        && loops::has(before, TWO_U64)
        && loops::has(before, "← Talloc.ta_calc_array_size (1 : U64) ")
        && loops::has(before, &format!("← Talloc.ta_alloc_size {parent}_v "))
        && loops::has(before, "← Talloc.ta_dbg_set_loc ");
    if !checks {
        return Err(not());
    }
    let (oom, _) = before
        .iter()
        .find_map(|l| {
            let (lhs, rhs) = l.trim().strip_prefix("let ")?.split_once(" : Ptr ← ")?;
            rhs.contains("ta_oom_p fuel ").then_some((lhs, rhs))
        })
        .ok_or_else(not)?;
    let arr = before
        .iter()
        .find_map(|l| {
            l.trim()
                .strip_prefix("let mut ")?
                .strip_suffix(&format!(" : Ptr := {oom}"))
        })
        .ok_or_else(not)?;
    let len = before
        .iter()
        .find_map(|l| {
            l.trim()
                .strip_prefix("let mut ")?
                .strip_suffix(" : I32 := (0 : I32)")
        })
        .ok_or_else(|| "the loop keeps no `int` count from 0".to_owned())?;
    let _ = value(before, "let ", " : U64 ← UInt.div ").ok_or_else(not)?;
    Ok((arr, len))
}

/// A pass: it stops where fewer than two bytes are left, moves the `bstr`
/// two bytes on, frees the array and returns false at its only `return`,
/// and stores `(a << 4) | b` at the count, which goes up by 1.
fn pass(body: &[&str], n: &Names<'_>) -> Result<(), String> {
    let Names { x, arr, len, .. } = *n;
    let lines: Vec<&str> = body
        .iter()
        .map(|l| l.trim())
        .filter(|l| !l.is_empty())
        .collect();
    let test = match lines.as_slice() {
        [add, load, test, ..] => {
            let (t, _) = add
                .strip_prefix("let ")
                .and_then(|r| r.split_once(&format!(" : Ptr ← Ptr.add {x}_p 1 8")))
                .unwrap_or_default();
            let (u, _) = load
                .strip_prefix("let ")
                .and_then(|r| r.split_once(&format!(" : U64 ← Mem.load U64 {t}")))
                .unwrap_or_default();
            !t.is_empty()
                && !u.is_empty()
                && *test == format!("if !(decide ({u} ≥ {TWO_U64})) then break")
        }
        _ => false,
    };
    if !test {
        return Err(
            "the loop does not stop where fewer than two bytes of the `bstr` are left".to_owned(),
        );
    }
    let freed = lines
        .windows(2)
        .any(|w| matches!(w, [f, r] if *f == format!("Talloc.ta_free {arr}") && *r == "return ((0 : I32) != 0)"));
    let one_return = lines.iter().filter(|l| l.starts_with("return ")).count() == 1
        && lines.iter().filter(|l| l.contains("break")).count() == 1;
    if !freed || !one_return {
        return Err(
            "the loop's only way out but its test is not `talloc_free` of the array and false"
                .to_owned(),
        );
    }
    let (old, _) = value(&lines, "let ", &format!(" : I32 := {len}")).unwrap_or_default();
    let (new, _) = value(&lines, "let ", &format!(" : I32 ← SInt.add {old} 1")).unwrap_or_default();
    let counted = !old.is_empty()
        && !new.is_empty()
        && lines.contains(&format!("{len} := {new}").as_str())
        && loops::has(&lines, &format!("← Ptr.add {arr} 1 (SInt.toInt {old})"));
    let byte = loops::has(&lines, "← SInt.shl ")
        && loops::has(&lines, " (SInt.toInt (4 : I32))")
        && loops::has(&lines, " : I8 := (SInt.toS 8 (SInt.bor ")
        && lines.iter().filter(|l| l.starts_with("Mem.store ")).count() == 1;
    let moved = loops::has(&lines, "bstr_splice fuel ")
        && loops::has(&lines, " (2 : I32) (UInt.toS 32 ")
        && loops::has(&lines, &format!("Mem.storeAgg {x}_p "));
    let sets: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.split_once(" := "))
        .filter(|(lhs, _)| !lhs.starts_with("let "))
        .map(|(lhs, _)| lhs)
        .collect();
    if !counted || !byte || !moved || sets != [len] {
        return Err(
            "a pass does not store `(a << 4) | b` at the count and move the `bstr` two bytes on"
                .to_owned(),
        );
    }
    Ok(())
}

/// The lines of `c` after its loop.
fn after<'a>(c: &'a Def, cut: &loops::Cut<'a>) -> Vec<&'a str> {
    let lines: Vec<&str> = c.body.lines().collect();
    let head = lines
        .iter()
        .position(|l| l.trim() == "for _ in Fuel.mk fuel do")
        .unwrap_or(lines.len());
    lines
        .get(head + 1 + cut.body.len()..)
        .unwrap_or_default()
        .iter()
        .map(|l| l.trim())
        .take_while(|l| !l.starts_with(": M "))
        .filter(|l| !l.is_empty())
        .collect()
}

/// After the loop: `(struct bstr){arr, len}` built in the local, copied
/// through the pointer, and true.
fn built(lines: &[&str], n: &Names<'_>) -> Result<(), String> {
    let Names {
        arr,
        len,
        local,
        out,
        ..
    } = *n;
    let (member, _) =
        value(lines, "let ", &format!(" : Ptr ← Ptr.add {local} 1 8")).unwrap_or_default();
    let (whole, _) =
        value(lines, "let ", &format!(" : Agg ← Mem.loadAgg {local} 16 8")).unwrap_or_default();
    let want = [
        format!("Mem.undefine {local} 16"),
        format!("Mem.store {local} {arr}"),
        format!("let {member} : Ptr ← Ptr.add {local} 1 8"),
        format!("Mem.store {member} (SInt.toU 64 {len})"),
        format!("let {whole} : Agg ← Mem.loadAgg {local} 16 8"),
        format!("Mem.storeAgg {out}_v {whole} 8"),
        "return ((1 : I32) != 0)".to_owned(),
    ];
    if member.is_empty()
        || whole.is_empty()
        || lines != want.iter().map(String::as_str).collect::<Vec<_>>()
    {
        return Err("after the loop the C side does not write `(struct bstr){arr, len}` through the pointer and return true".to_owned());
    }
    Ok(())
}

/// The functions `c` calls: in the loop only ones with theorems, before
/// it only `ta_oom_p`, which the script unfolds.
fn steps(
    c: &Def,
    cut: &loops::Cut<'_>,
    summaries: &[Summary],
    c_defs: &BTreeMap<String, Def>,
) -> Result<(), String> {
    let called = |lines: &[&str]| -> Vec<String> {
        lines
            .iter()
            .flat_map(|l| calls::called(l, c, c_defs))
            .cloned()
            .collect()
    };
    if called(&cut.before)
        .iter()
        .any(|n| !n.ends_with(".ta_oom_p"))
    {
        return Err("before the loop the C side calls a function other than `ta_oom_p`".to_owned());
    }
    let missing: Vec<String> = called(&cut.body)
        .into_iter()
        .filter(|n| {
            !summaries
                .iter()
                .any(|s| n.ends_with(&format!(".{}", s.name)))
        })
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "no theorem to use as a step for `{}`",
            missing.join("`, `")
        ))
    }
}

/// The port's loop: `rust` reserves half the slice's length and calls
/// `rust_loop` on the slice and the vector, which pushes `(a << 4) | b`
/// while two bytes are left, after `bstr_splice` two bytes on, and returns
/// `None` or `Some` of the vector.
fn port(rust: &str, r_defs: &BTreeMap<String, Def>) -> Result<String, String> {
    let r_loop = format!("{rust}_loop");
    let not = || format!("`{r_loop}` is not a loop that pushes a byte for two of the slice");
    let (Some(top), Some(lp)) = (r_defs.get(rust), r_defs.get(&r_loop)) else {
        return Err(not());
    };
    let ([(s, ts)], [(ls, lts), (v, lvt)]) = (top.params.as_slice(), lp.params.as_slice()) else {
        return Err(not());
    };
    let call = format!("{} {s} ", loops::short(&r_loop));
    let reserves = ts == SLICE
        && top.ret == RESULT
        && top.body.contains("/ 2#usize")
        && top.body.contains("alloc.vec.Vec.with_capacity Std.U8 ")
        && top.body.lines().any(|l| l.trim().starts_with(&call));
    let pushes = lts == SLICE
        && lvt == VEC
        && lp.ret == RESULT
        && lp.body.contains(&format!("Slice.len {ls}"))
        && lp.body.contains(">= 2#usize")
        && lp.body.contains(&format!(" {ls} 2#i32 "))
        && lp.body.contains("<<< 4#i32")
        && lp.body.contains("|||")
        && lp.body.contains("IScalar.hcast .U8 ")
        && lp.body.contains(&format!("alloc.vec.Vec.push {v} "))
        && lp.body.contains("ok none")
        && lp.body.contains(&format!("ok (some {v})"))
        && lp.body.contains(&format!("{} ", loops::short(&r_loop)));
    if reserves && pushes {
        Ok(r_loop)
    } else {
        Err(not())
    }
}

/// A callee's theorem as a `have`, with where its view lies in the `bstr`
/// it was given (`Equiv.TailAt`, [`views::tail_have`]): a pass measures
/// the bytes left by it.
pub(super) fn with_tail(have: &str) -> String {
    let mut lines = have.lines();
    let first = lines.next().unwrap_or_default();
    let mut out = views::tail_have(first).unwrap_or_else(|| first.to_owned());
    for l in lines {
        out.push('\n');
        out.push_str(l);
    }
    if have.ends_with('\n') {
        out.push('\n');
    }
    out
}

#[cfg(test)]
#[path = "fill_tests.rs"]
mod tests;
