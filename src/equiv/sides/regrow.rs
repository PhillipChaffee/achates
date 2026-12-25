//! The template of a function that returns the value of an environment
//! variable where it names the working directory, and otherwise asks for
//! the directory's path with a talloc buffer that doubles until the path
//! fits (`mp_getcwd`): the whole of both sides, with the callees, the
//! string literals and the outside world left open.
//!
//! The C side reads `errno` to tell a buffer that is too small from another
//! error, so every fact it uses later must hold through calls that write
//! that word; and the port has one loop function for each place its loop is
//! reached from. The theorem of a function of this shape is
//! `Equiv.Regrow.equal_envOrCwd` at its own callees, so the script only
//! names them and states what the theorem asks of each; what is proved
//! about the shape is in `Equiv/Regrow.lean`, which only the theorems of
//! this template import.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::asprintf::{Literal, literals};
use super::{Scripted, Sides, short_name};
use crate::equiv::calls::Summary;
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::pattern::{Holes, matched};
use crate::equiv::search::{CLoop, Reach};
use crate::equiv::shape::Statement;

/// The module of the shape's theorem, and its file.
pub(super) const MODULE: (&str, &str) = ("Equiv.Regrow", "Equiv/Regrow.lean");

/// The modules it builds on that the statement does not import, in order.
pub(super) const LEMMAS: [(&str, &str); 12] = [
    ("Equiv.Ring", "Equiv/Ring.lean"),
    ("Equiv.RingSteps", "Equiv/RingSteps.lean"),
    ("Equiv.TaBuf", "Equiv/TaBuf.lean"),
    ("Equiv.Outs", "Equiv/Outs.lean"),
    ("Equiv.Views", "Equiv/Views.lean"),
    ("Equiv.CStrViews", "Equiv/CStrViews.lean"),
    ("Equiv.Fill", "Equiv/Fill.lean"),
    ("Equiv.TaGrow", "Equiv/TaGrow.lean"),
    ("Equiv.Dispatch", "Equiv/Dispatch.lean"),
    ("Equiv.Chain", "Equiv/Chain.lean"),
    ("Equiv.ByValue", "Equiv/ByValue.lean"),
    ("Equiv.Passes", "Equiv/Passes.lean"),
];

/// The C side: `Equiv.Regrow.envOrCwd`.
const C: &str = "\
let $pwd ← Mem.alloca 144 8
let $here ← Mem.alloca 144 8
let result : Ptr ← (do
let mut $ctx_v : Ptr := $ctx
let $t1 : Ptr ← Ext.getenv.call $name
let mut $env : Ptr := $t1
Mem.undefine $pwd 144
Mem.undefine $here 144
let mut $t4 : Bool := false
if ($env != Ptr.null) then
let $t2 : Agg ← $bstr fuel $env
let $t3 : Bool ← $absolute fuel $t2
$t4 := ((SInt.ofBool 32 $t3) != 0)
let mut $t6 : Bool := false
if $t4 then
let $t5 : I32 ← Ext.stat.call $env $pwd
$t6 := ($t5 == (0 : I32))
let mut $t8 : Bool := false
if $t6 then
let $t7 : I32 ← Ext.stat.call $dot $here
$t8 := ($t7 == (0 : I32))
let mut $t11 : Bool := false
if $t8 then
let $t9 : U64 ← Mem.load U64 $pwd
let $t10 : U64 ← Mem.load U64 $here
$t11 := ($t9 == $t10)
let mut $t16 : Bool := false
if $t11 then
let $t12 : Ptr ← Ptr.add $pwd 1 8
let $t13 : U64 ← Mem.load U64 $t12
let $t14 : Ptr ← Ptr.add $here 1 8
let $t15 : U64 ← Mem.load U64 $t14
$t16 := ($t13 == $t15)
if $t16 then
let $t17 : Ptr ← Talloc.ta_xstrdup $ctx_v $env
return $t17
let $t18 : U64 ← Talloc.ta_calc_array_size (1 : U64) (SInt.toU 64 (20 : I32))
let $t19 : Ptr ← Talloc.ta_alloc_size $ctx_v $t18
let $t20 : Ptr ← Talloc.ta_dbg_set_loc $t19 $first
let $t21 : Ptr ← $oom fuel $t20
let mut $wd : Ptr := $t21
for _ in Fuel.mk fuel do
let $t22 : U64 ← Talloc.ta_get_size $wd
let $t23 : Ptr ← Ext.getcwd.call $wd $t22
let $t24 : Bool ← Ptr.isNull $t23
if !$t24 then break
let $t25 : Ptr ← Ext.«__errno_location».call
let $t26 : I32 ← Mem.load I32 $t25
if ($t26 != (34 : I32)) then
Talloc.ta_free $wd
return Ptr.null
let $t27 : U64 ← Talloc.ta_get_size $wd
let $t28 : U64 ← Talloc.ta_calc_array_size (1 : U64) ($t27 * (SInt.toU 64 (2 : I32)))
let $t29 : Ptr ← Talloc.ta_xrealloc_size $ctx_v $wd $t28
let $t30 : Ptr ← Talloc.ta_dbg_set_loc $t29 $again
$wd := $t30
return $wd
: M Ptr)
Mem.popFrame [$pwd, $here]
pure result";

/// The port after its first line, which names the variable:
/// `Equiv.Regrow.portSide`.
const PORT: &str = "\
let ($o, $h1) ← $getenv $h $s
match $o with
| none =>
let ($wd0, $h20) ← $getcwd $h1 20#usize
$loop0 $inst $h20 20#usize $wd0 false
| some $env =>
let $s1 := alloc.vec.Vec.deref $env
let $copy ← $dup $s1
let $s2 := alloc.vec.Vec.deref $copy
let $b ← $absolute $s2
if $b
then
let $s3 := alloc.vec.Vec.deref $copy
let ($b1, $h21) ← $same $inst $h1 $s3
if $b1
then ok (some $copy, $h21)
else
let ($wd1, $h31) ← $getcwd $h21 20#usize
$loop1 $inst $h31 20#usize $wd1 false
else
let ($wd2, $h22) ← $getcwd $h1 20#usize
$loop2 $inst $h22 20#usize $wd2 false";

/// Its comparison of the two directories: `Equiv.Regrow.samePort`.
const PORT_SAME: &str = "\
let (($ok, _, $dev, $ino), $h1) ← $stat $h $path
if $ok
then
let $s ← lift (Array.to_slice $dot)
let (($dot_ok, _, $dot_dev, $dot_ino), $h2) ← $stat $h1 $s
if $dot_ok
then if $dev = $dot_dev
then ok ($ino = $dot_ino, $h2)
else ok (false, $h2)
else ok (false, $h2)
else ok (false, $h1)";

/// Each of its loop functions: `Equiv.Regrow.stepR`.
const PORT_LOOP: &str = "\
let $b := core.option.Option.is_none $wd
if $b
then
if $failed
then ok ($wd, $h)
else
let ($i, $h1) ← $errno $h
if $i = $erange
then
let $size1 ← $size * 2#usize
let ($wd1, $h2) ← $getcwd $h1 $size1
$loop $inst $h2 $size1 $wd1 $failed
else $loop $inst $h1 $size $wd true
else ok ($wd, $h)
partial_fixpoint";

/// The hypotheses of the statement that the shape's theorem takes, in its
/// order, without the talloc parent's.
const HELD: [&str; 6] = [
    "h_parents",
    "h_errno",
    "h_errno_static",
    "h_errno_cwd",
    "h_getenv_small",
    "h_statics",
];

/// The contracts it takes, in its order.
const CONTRACTS: [&str; 4] = [
    "Equiv.Host.errnoLocation",
    "Equiv.Host.WithErrno.getcwd",
    "Equiv.Host.WithErrno.getenv",
    "Equiv.Host.WithErrno.stat",
];

impl Sides {
    /// The script of the template, where both sides have its shape: it
    /// imports the shape's module.
    pub(super) fn regrow_script(
        &self,
        c_def: &Def,
        rust: &str,
        st: &Statement,
        linked: &Linked,
        reach: &mut Reach,
    ) -> Option<Scripted> {
        if !reach.axioms.is_empty() {
            return None;
        }
        let c = matched(&c_def.body, C)?;
        let summaries = self.summaries(c_def);
        let found = Shape {
            c: &c,
            rust,
            c_defs: &self.c_defs,
            r_defs: &self.r_defs,
            summaries: &summaries,
            literals: &literals(&self.c_defs, c_def),
        };
        match found.script(st, linked) {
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
    c_defs: &'a BTreeMap<String, Def>,
    r_defs: &'a BTreeMap<String, Def>,
    /// The theorems of the C side's callees.
    summaries: &'a [Summary],
    /// The string literals the C side names.
    literals: &'a [Literal],
}

/// What a port of the template's shape gives the script: full names.
struct Port {
    absolute: String,
    /// The variable's name, as the port writes its array.
    name: String,
    dot: String,
    erange: String,
    loops: [String; 3],
}

/// The only full name among `defs` that ends in the name `f`.
fn full<'a>(defs: &'a BTreeMap<String, Def>, f: &str) -> Option<&'a str> {
    let end = format!(".{f}");
    let mut found = defs.keys().filter(|n| *n == f || n.ends_with(&end));
    let first = found.next()?;
    found.next().is_none().then_some(first)
}

impl Shape<'_> {
    /// What the hole `h` of the C side stands for.
    fn hole(&self, h: &str) -> &str {
        self.c.get(h).copied().unwrap_or_default()
    }

    /// The full name of the C function in the hole `h`.
    fn callee(&self, h: &str) -> Result<&str, String> {
        let f = self.hole(h);
        full(self.c_defs, f).ok_or_else(|| format!("no definition of `{f}`"))
    }

    /// Its theorem.
    fn theorem(&self, h: &str) -> Result<&Summary, String> {
        let short = short_name(self.hole(h));
        self.summaries
            .iter()
            .find(|s| s.name == short)
            .ok_or_else(|| format!("no theorem to use as a step for `{short}`"))
    }

    /// The string literal in the hole `h`.
    fn literal(&self, h: &str) -> Result<&Literal, String> {
        let f = self.hole(h);
        self.literals
            .iter()
            .find(|(n, _)| n.ends_with(&format!(".{f}")))
            .ok_or_else(|| format!("`{f}` is no string literal the C side names"))
    }

    /// The port's parts, where it has the template's shape too.
    fn port(&self) -> Result<Port, String> {
        let not = |f: &str| format!("`{f}` is not what the template takes there");
        let body = |f: &str| {
            let d = self.r_defs.get(f).ok_or_else(|| not(f))?;
            Ok::<&str, String>(d.body.trim_start())
        };
        let named = |f: &str| {
            full(self.r_defs, f)
                .map(str::to_owned)
                .ok_or_else(|| not(f))
        };
        let (first, rest) = body(self.rust)?
            .split_once('\n')
            .ok_or_else(|| not(self.rust))?;
        let name = first
            .split_once(" ← lift (Array.to_slice (")
            .and_then(|(_, n)| n.strip_suffix("))"))
            .filter(|n| n.starts_with("Array.make "))
            .ok_or_else(|| not(self.rust))?;
        let top = matched(rest, PORT).ok_or_else(|| not(self.rust))?;
        let part =
            |holes: &Holes<'_>, k: &str| holes.get(k).copied().unwrap_or_default().to_owned();
        let same_name = named(&part(&top, "same"))?;
        let same = matched(body(&same_name)?, PORT_SAME).ok_or_else(|| not(&same_name))?;
        let mut loops = [String::new(), String::new(), String::new()];
        let mut erange = String::new();
        for (k, l) in loops.iter_mut().enumerate() {
            *l = named(&part(&top, &format!("loop{k}")))?;
            let inner = matched(body(l)?, PORT_LOOP).ok_or_else(|| not(l))?;
            if named(&part(&inner, "loop"))? != *l {
                return Err(not(l));
            }
            erange = named(&part(&inner, "erange"))?;
        }
        Ok(Port {
            absolute: named(&part(&top, "absolute"))?,
            name: format!("(Aeneas.Std.{name})"),
            dot: named(&part(&same, "dot"))?,
            erange,
            loops,
        })
    }

    /// The bytes of the literal in the hole `h` in every memory that holds
    /// the static objects, as the port writes them in `array`, whose
    /// definitions are `unfold`: the hypotheses `h_<h>` and `h_<h>_0`. The
    /// first is on one line, so that its proof becomes a theorem of its own
    /// (`prove::hoist`).
    fn bytes(&self, h: &str, array: &str, unfold: &str) -> Result<String, String> {
        let (literal, bytes) = self.literal(h)?;
        let (statics, _) = literal
            .rsplit_once('.')
            .ok_or_else(|| format!("`{literal}` is no static object"))?;
        let list: Vec<String> = bytes.iter().map(|b| format!("{b}#u8")).collect();
        Ok(format!(
            "have h_{h} (m : Achates.Mem) (h_statics : Equiv.StaticsReady {statics}.init m) : \
             Equiv.IsCStr m {literal} (Aeneas.Std.Array.to_slice {array}) := by\n  \
             have h_bytes : Equiv.Region m {literal} \
             (([{list}] : List Aeneas.Std.U8) ++ [⟨0⟩]) := by\n    \
             static_region h_statics\n  \
             regrow_literal h_bytes [{unfold}]\n\
             have h_{h}_0 : ∀ b ∈ (Aeneas.Std.Array.to_slice {array}).val, b ≠ ⟨0⟩ := by\n  \
             regrow_no_nul [{unfold}]\n",
            list = list.join(", "),
        ))
    }

    /// The script of the statement `st`.
    fn script(&self, st: &Statement, linked: &Linked) -> Result<String, String> {
        let ctx = self.hole("ctx");
        let mut held: Vec<String> = HELD.map(str::to_owned).to_vec();
        held.push(format!("h_{ctx}"));
        if let Some(h) = held.iter().find(|h| !st.text.contains(&format!("({h} : "))) {
            return Err(format!("the statement has no hypothesis `{h}`"));
        }
        let contracts = CONTRACTS
            .iter()
            .map(|c| {
                let found = linked.host.iter().find(|(_, d)| d == c);
                found
                    .map(|(h, _)| h.as_str())
                    .ok_or_else(|| format!("the statement has no contract `{c}`"))
            })
            .collect::<Result<Vec<_>, _>>()?
            .join(" ");
        let port = self.port()?;
        let (bstr, absolute) = (self.theorem("bstr")?, self.theorem("absolute")?);
        let mut out = bstr.have(&st.passed) + &absolute.have(&st.passed);
        out += &self.bytes("name", &port.name, "")?;
        out += &self.bytes("dot", &port.dot, &port.dot)?;
        for (k, l) in port.loops.iter().enumerate() {
            let _ = write!(
                out,
                "have h_loop{k} : ∀ h size wd failed, {l} inst h size wd failed =\n    \
                 Equiv.Regrow.stepR inst.errno inst.getcwd ({l} inst) h size wd failed := by\n  \
                 regrow_eq {l}.eq_def, {}\n",
                port.erange,
            );
        }
        let literal = |h: &str| self.literal(h).map(|(n, _)| n.as_str());
        let [l0, l1, l2] = &port.loops;
        let _ = write!(
            out,
            "exact (Equiv.Regrow.equal_envOrCwd (nm := {name}) (dot := {dot})\n    \
             (loc1 := {first}) (loc2 := {again})\n    \
             (toBstr := {c_bstr}) (isAbs := {c_absolute})\n    \
             (oom := {oom}) (gabs := {r_absolute})\n    \
             (loop0 := {l0} inst) (loop1 := {l1} inst)\n    \
             (loop2 := {l2} inst)\n    \
             (nameR := {r_name}) (dotR := {r_dot})\n    \
             h_statics h_{ctx} h_parents h_errno h_errno_static h_errno_cwd h_getenv_small\n    \
             {contracts}\n    \
             h_name h_name_0 h_dot h_dot_0\n    \
             (fun fuel M p s h => Equiv.equal_any_fuel (fun _ _ => rfl) (h_{h_bstr} M p s h) fuel)\n    \
             (fun fuel M a s hs h =>\n      \
             Equiv.equal_any_fuel (fun _ _ => rfl) (h_{h_absolute} M hs a s h) fuel)\n    \
             (fun _ _ _ _ => rfl) h_loop0 h_loop1 h_loop2 h :)",
            name = literal("name")?,
            dot = literal("dot")?,
            first = literal("first")?,
            again = literal("again")?,
            c_bstr = self.callee("bstr")?,
            c_absolute = self.callee("absolute")?,
            oom = self.callee("oom")?,
            r_absolute = port.absolute,
            r_name = port.name,
            r_dot = port.dot,
            h_bstr = bstr.name,
            h_absolute = absolute.name,
        );
        Ok(out)
    }
}

#[cfg(test)]
#[path = "regrow_tests.rs"]
mod tests;
