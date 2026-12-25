//! The loop tier's template for a function that replaces each byte of its
//! `struct bstr` argument, in place, by what a callee gives for it
//! (`bstr_lower`): `for (int i = 0; i < str.len; i++) str.start[i] =
//! f(str.start[i])`, against the port's loop that updates its slice.
//!
//! The invariant (`Equiv.PlaceInv`): the memory is the caller's with the
//! port's slice where the argument's `start` points and the C side's copy
//! of the argument after the caller's blocks (`Equiv.placeMem`), and both
//! sides count the same `int`. The steps are in `Equiv/InPlace.lean`; only
//! the theorems of this template import it.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Row, Scripted, Sides};
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::loops::short;
use crate::equiv::pattern::{Holes, matched};
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Passed;

/// The module of the template's steps, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.InPlace", "Equiv/InPlace.lean");

/// The C side.
const C: &str = "\
let $copy ← Mem.alloca 16 8
let result : Unit ← (do
Mem.storeAgg $copy $x 8
let mut $i : I32 := (0 : I32)
for _ in Fuel.mk fuel do
let $at_len : Ptr ← Ptr.add $copy 1 8
let $len : U64 ← Mem.load U64 $at_len
if !(decide ((SInt.toU 64 $i) < $len)) then break
for _ in Once.mk do
let $start : Ptr ← Mem.load Ptr $copy
let $to : Ptr ← Ptr.add $start 1 (SInt.toInt $i)
let $again : Ptr ← Mem.load Ptr $copy
let $from : Ptr ← Ptr.add $again 1 (SInt.toInt $i)
let $old : U8 ← Mem.load U8 $from
let $new : I8 ← $f fuel (UInt.toS 8 $old)
let $byte : U8 := (SInt.toU 8 $new)
Mem.store $to $byte
let $was : I32 := $i
let $next : I32 ← SInt.add $was 1
$i := $next
pure ()
: M Unit)
Mem.popFrame [$copy]
pure result";

/// The port's loop.
const PORT: &str = "\
let $a ← lift (IScalar.hcast .Usize $i)
let $len := Slice.len $s
if $a < $len
then
let $b ← lift (IScalar.hcast .Usize $i)
let $old ← Slice.index_usize $s $b
let $new ← $f $old
let $c ← lift (IScalar.hcast .Usize $i)
let $t ← Slice.update $s $c $new
let $next ← $i + 1#i32
$loop $t $next
else ok $s
partial_fixpoint";

impl Sides {
    /// The script of the template, where it fits ([`script`]): it imports
    /// the steps' module.
    pub(super) fn inplace_script(
        &self,
        c_def: &Def,
        rust: &str,
        passed: &[(String, Passed)],
        row: &Row,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if row.adjacency || reach.reads_statics || !reach.axioms.is_empty() {
            return None;
        }
        let summaries = self.summaries(c_def);
        match script(c_def, rust, passed, &summaries, &self.r_defs) {
            Ok(script) => {
                let mut s = Scripted::of(script, &summaries);
                s.imports.insert(MODULE.0.to_owned());
                reach.c_loop = CLoop::Template;
                Some(s)
            }
            Err(why) => {
                reach.c_loop = CLoop::NoTemplate(why);
                None
            }
        }
    }
}

/// The callee of the C side and that of the port's loop, both of which the
/// theorem `h` names.
fn names(h: &Summary, c: &Holes<'_>, r: &Holes<'_>) -> bool {
    let ends = |full: &str, f: Option<&&str>| {
        f.is_some_and(|f| full == *f || full.ends_with(&format!(".{f}")))
    };
    ends(
        &h.name,
        c.get("f")
            .map(|f| f.rsplit('.').next().unwrap_or(f))
            .as_ref(),
    ) && ends(&h.rust, r.get("f"))
}

/// The script of `c` against `rust`, with the theorem of the callee that
/// gives each byte, among `summaries`, as a step. Fails, with the reason,
/// where the template does not fit.
fn script(
    c: &Def,
    rust: &str,
    passed: &[(String, Passed)],
    summaries: &[Summary],
    r_defs: &BTreeMap<String, Def>,
) -> Result<String, String> {
    let [(x, Passed::BstrBytes)] = passed else {
        return Err("the template takes one `bstr`, whose bytes the C side writes".to_owned());
    };
    let c_holes = matched(&c.body, C)
        .filter(|h| h.get("x") == Some(&x.as_str()))
        .ok_or("the C side does not replace each byte of the `bstr` by a callee's result")?;
    let r_loop = format!("{rust}_loop");
    let not = || format!("`{r_loop}` does not update each byte of the slice by a callee's result");
    let (top, looped) = (
        r_defs.get(rust).ok_or_else(not)?,
        r_defs.get(&r_loop).ok_or_else(not)?,
    );
    let [(s, _)] = top.params.as_slice() else {
        return Err(not());
    };
    let [(ls, _), (li, _)] = looped.params.as_slice() else {
        return Err(not());
    };
    let r_holes = matched(&looped.body, PORT)
        .filter(|h| {
            h.get("s") == Some(&ls.as_str())
                && h.get("i") == Some(&li.as_str())
                && h.get("loop") == Some(&short(&r_loop))
        })
        .ok_or_else(not)?;
    if top.body.trim() != format!("{} {s} 0#i32", short(&r_loop)) {
        return Err(not());
    }
    let callee = summaries
        .iter()
        .find(|h| names(h, &c_holes, &r_holes))
        .ok_or_else(|| {
            format!(
                "no theorem to use as a step for `{}`",
                c_holes.get("f").unwrap_or(&"")
            )
        })?;
    let mut out = callee.have(passed);
    let _ = write!(
        out,
        "bstr_cases h_{x}\n\
         obtain rfl := Equiv.place_start_eq h_{x}_ptr h_{x}_start\n\
         loop_intro [UNFOLD] (s_{x}.val.length + 1)\n\
         loop_run\n\
         loop_apply (rf := fun (st : Aeneas.Std.Slice Aeneas.Std.U8 × Aeneas.Std.I32) => \
         {r_loop} st.1 st.2)\n  \
         (inv := Equiv.PlaceInv m {x} h_{x}_b h_{x}_o s_{x}.val.length)\n  \
         (post := Equiv.PlacePost m {x} h_{x}_b h_{x}_o s_{x}.val.length)\n  \
         (measure := fun st => s_{x}.val.length - st.2.val.toNat)\n  \
         (start := (s_{x}, 0#i32))\n\
         case step => place_pass {r_loop}.eq_1 h_{x}_reg\n\
         case init => exact Equiv.place_init h_{x}_reg\n\
         case fuel => place_arith\n\
         case rest => place_after h_{x}_reg",
    );
    Ok(out)
}

#[cfg(test)]
#[path = "inplace_tests.rs"]
mod tests;
