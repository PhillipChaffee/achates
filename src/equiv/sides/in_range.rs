//! The template of a function that draws random numbers until one is in
//! range (`mp_rand_in_range32`): the whole of both sides, with the two
//! callees, the generator's state and its relation left open.
//!
//! The C side draws and tests in one loop, whose number is a local; the
//! port draws once and calls a loop function, which tests and draws again.
//! The theorem of a function of this shape is `Equiv.Reject.equal_in_range`
//! at its own callees, so the script only names them and states their
//! theorems; what is proved about the shape is in `Equiv/InRange.lean`,
//! which only the theorems of this template import.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{Scripted, Sides, short_name};
use crate::equiv::calls::{self, Summary};
use crate::equiv::lean::Def;
use crate::equiv::pattern::{Holes, matched};
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::{Passed, Statement};

/// The module of the shape's theorem, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.InRange", "Equiv/InRange.lean");

/// The modules it builds on that no other shape of these theorems imports,
/// in order.
pub(super) const LEMMAS: [(&str, &str); 3] = [
    ("Equiv.Framed", "Equiv/Framed.lean"),
    ("Equiv.FrameSteps", "Equiv/FrameSteps.lean"),
    ("Equiv.Reject", "Equiv/Reject.lean"),
];

/// The C side: `Equiv.Reject.cInRange`, with the state's pointer.
const C: &str = "\
let $ret ← Mem.alloca 4 4
let result : U32 ← (do
let mut $s_v : Ptr := $s
let mut $min_v : U32 := $min
let mut $max_v : U32 := $max
let mut $done : Unit := default
if (decide ($min_v < $max_v)) then
$done := ()
else
Libc.«__assert_fail» $what $file (SInt.toU 32 ($line : I32)) $function
$done := ()
let mut $range : U32 := ($max_v - $min_v)
let $pow : U32 ← $round fuel $range
let mut $mask : U32 := ($pow - (SInt.toU 32 (1 : I32)))
Mem.undefine $ret 4
for _ in Fuel.mk fuel do
for _ in Once.mk do
let $draw : U64 ← $next fuel $s_v
let $low : U32 := (UInt.toU 32 (UInt.band $draw (UInt.toU 64 $mask)))
Mem.store $ret $low
let $got : U32 ← Mem.load U32 $ret
if !(decide ($got ≥ $range)) then break
let $last : U32 ← Mem.load U32 $ret
return ($min_v + $last)
: M U32)
Mem.popFrame [$ret]
pure result";

/// The port: `Equiv.Reject.rInRange`.
const PORT: &str = "\
massert ($min < $max)
let $range ← $max - $min
let $pow ← $round $range
let $mask ← lift (core.num.U32.wrapping_sub $pow 1#u32)
let ($draw, $s1) ← $next $s
let $low ← lift (UScalar.cast .U32 $draw)
let $ret ← lift ($low &&& $mask)
let ($s2, $last) ← $loop $s1 $range $mask $ret
let $sum ← lift (core.num.U32.wrapping_add $min $last)
ok ($sum, $s2)";

/// Its loop function.
const PORT_LOOP: &str = "\
if $ret >= $range
then
let ($draw, $s1) ← $next $s
let $low ← lift (UScalar.cast .U32 $draw)
let $ret1 ← lift ($low &&& $mask)
$loop $s1 $range $mask $ret1
else ok ($s, $ret)
partial_fixpoint";

impl Sides {
    /// The script of the template, where both sides have its shape: it
    /// imports the shape's module.
    pub(super) fn in_range_script(
        &self,
        c_def: &Def,
        rust: &str,
        st: &Statement,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if reach.c_loop != CLoop::Untried || !reach.axioms.is_empty() {
            return None;
        }
        let c = matched(&c_def.body, C)?;
        let summaries = self.summaries(c_def);
        let found = Shape {
            c: &c,
            rust,
            r_defs: &self.r_defs,
            callees: &calls::callees(c_def, &self.c_defs),
            summaries: &summaries,
            statics: &self.statics(c_def),
        };
        match found.script(st) {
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

/// A C side of the template's shape, and what its script is written from.
struct Shape<'a> {
    /// What the holes of [`C`] stand for.
    c: &'a Holes<'a>,
    /// The Rust function.
    rust: &'a str,
    r_defs: &'a BTreeMap<String, Def>,
    /// The C functions the C side calls, by their full names.
    callees: &'a [String],
    /// Their theorems.
    summaries: &'a [Summary],
    /// The string literals it names, by their full names.
    statics: &'a [String],
}

impl Shape<'_> {
    /// The full name of the C callee in the hole `h`, and its theorem.
    fn callee(&self, h: &str) -> Result<(&str, &Summary), String> {
        let f = self.c.get(h).copied().unwrap_or_default();
        let missing = || format!("no theorem to use as a step for `{f}`");
        let full = self
            .callees
            .iter()
            .find(|n| n.ends_with(&format!(".{f}")))
            .ok_or_else(missing)?;
        let theorem = self
            .summaries
            .iter()
            .find(|s| s.name == short_name(full))
            .ok_or_else(missing)?;
        Ok((full, theorem))
    }

    /// The full name of the string literal in the hole `h`.
    fn literal(&self, h: &str) -> Result<&str, String> {
        let f = self.c.get(h).copied().unwrap_or_default();
        self.statics
            .iter()
            .find(|n| n.ends_with(&format!(".{f}")))
            .map(String::as_str)
            .ok_or_else(|| format!("`{f}` is no static object the C side reaches"))
    }

    /// Fails unless the port has the template's shape too, with the Rust
    /// functions of the theorems `round` and `next` as its callees.
    fn port(&self, round: &Summary, next: &Summary) -> Result<(), String> {
        let looped = format!("{}_loop", self.rust);
        let not = |f: &str| {
            format!("`{f}` does not draw a number, mask it and test it as the template does")
        };
        let holes = |f: &str, pattern: &'static str| {
            let d = self.r_defs.get(f)?;
            let owned: BTreeMap<String, String> = matched(&d.body, pattern)?
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect();
            Some((d, owned))
        };
        let names = |h: &BTreeMap<String, String>, k: &str, full: &str| {
            h.get(k)
                .is_some_and(|f| full == *f || full.ends_with(&format!(".{f}")))
        };
        let params = |d: &Def, h: &BTreeMap<String, String>, wanted: &[&str]| {
            d.params.len() == wanted.len()
                && d.params
                    .iter()
                    .zip(wanted)
                    .all(|((n, _), k)| h.get(*k) == Some(n))
        };
        let top = holes(self.rust, PORT).filter(|(d, h)| {
            names(h, "round", &round.rust)
                && names(h, "next", &next.rust)
                && names(h, "loop", &looped)
                && params(d, h, &["s", "min", "max"])
        });
        let inner = holes(&looped, PORT_LOOP).filter(|(d, h)| {
            names(h, "next", &next.rust)
                && names(h, "loop", &looped)
                && params(d, h, &["s", "range", "mask", "ret"])
        });
        match (top, inner) {
            (Some(_), Some(_)) => Ok(()),
            (None, _) => Err(not(self.rust)),
            (_, None) => Err(not(&looped)),
        }
    }

    /// The script of the statement `st`.
    fn script(&self, st: &Statement) -> Result<String, String> {
        let [
            (s, Passed::Struct),
            (min, Passed::Scalar),
            (max, Passed::Scalar),
        ] = st.passed.as_slice()
        else {
            return Err("the template takes a state and the two bounds".to_owned());
        };
        let in_order = [("s", s), ("min", min), ("max", max)]
            .iter()
            .all(|(k, n)| self.c.get(k) == Some(&n.as_str()));
        if !in_order {
            return Err("the C side does not take the state and the bounds in order".to_owned());
        }
        let between = |a: &str, b: &str| {
            let (inner, _) = st.text.split_once(a)?.1.split_once(b)?;
            Some(inner)
        };
        let (Some(rel), Some(size)) = (
            between(&format!("(h_{s} : "), &format!(" m {s} v_{s})")),
            between(&format!("Equiv.UnchangedIn m m' [({s}, "), ")]"),
        ) else {
            return Err("the statement does not say that only the state is written".to_owned());
        };
        let ((c_round, round), (c_next, next)) = (self.callee("round")?, self.callee("next")?);
        self.port(round, next)?;
        let (what, file, function) = (
            self.literal("what")?,
            self.literal("file")?,
            self.literal("function")?,
        );
        let line = self.c.get("line").copied().unwrap_or_default();
        let looped = format!("{}_loop", self.rust);
        // The callees' own proofs, without what this theorem assumes of
        // the port's call: on the one line that clears the caller's
        // hypotheses, which `prove::hoist` drops with the rest of it.
        let have = |h: &Summary| {
            let own = h.have(&st.passed);
            if own.contains(" := by\n  clear h_") {
                own.replacen(" := by\n  clear h_", " := by\n  clear h_ends h_", 1)
            } else {
                own.replacen(" := by\n", " := by\n  clear h_ends\n", 1)
            }
        };
        let mut out = have(round) + &have(next);
        let _ = write!(
            out,
            "refine Equiv.Reject.equal_in_range (p := {s}) (k := {size})\n    \
             (stop := Achates.Libc.«__assert_fail» {what} {file} \
             (Achates.SInt.toU 32 ({line} : Achates.I32)) {function})\n    \
             (cround := {c_round}) (rround := {})\n    \
             (cnext := fun fuel => {c_next} fuel {s}) (rnext := {})\n    \
             (rloop := {looped}) (Rel := fun M w => {rel} M {s} w)\n    \
             (v := v_{s}) (min := {min}) (max := {max})\n    \
             ?stop ?round ?next ?rel ?old ?loop ?div h_{s} h_ends\n\
             case stop => intro R f; assert_step\n\
             case round =>\n  \
             intro M x fuel\n  \
             exact Equiv.equal_any_fuel (fun _ _ => rfl) (h_{} M x) fuel\n\
             case next =>\n  \
             intro M w fuel h\n  \
             exact Equiv.equal_any_fuel (fun _ _ => rfl) (h_{} M {s} w h) fuel\n\
             case rel => rel_same [{rel}]\n\
             case old => rel_old [{rel}] h_{s}\n\
             case loop => in_range_eq {looped}.eq_def\n\
             case div => in_range_div {looped}.fixpoint_induct",
            round.rust, next.rust, round.name, next.name,
        );
        Ok(out)
    }
}

#[cfg(test)]
#[path = "in_range_tests.rs"]
mod tests;
