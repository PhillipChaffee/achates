//! The template of a string with escapes appended to a talloc buffer up to
//! its closing quote (`common/common.c`'s `mp_append_escaped_string`,
//! `Equiv/SimUnescape.lean`). The C side does the work in a function that
//! has no port of its own: the port's function has that function's loop,
//! and leaves out the copy that the C side's caller of it makes. So the
//! work's theorem is the caller's own statement about the other C
//! function, with two facts more ([`Sides::work`]), and it is a step of the
//! caller like a callee's theorem.

use super::{Site, Takes, Template, ops, script};
use crate::equiv::blocks::with_block;
use crate::equiv::calls::{self, Summary};
use crate::equiv::ended::{ESCAPES, with_nul};
use crate::equiv::lean::Def;
use crate::equiv::links::Linked;
use crate::equiv::shape::{Passed, Statement};
use crate::equiv::sides::{Sides, short_name};

/// The module of the template's facts and tactics, and its file.
pub(crate) const MODULE: (&str, &str) = (ESCAPES, "Equiv/SimUnescape.lean");

/// What the C side does: the work, and where it returned true and left the
/// buffer a view, a copy of the view's bytes.
pub(super) const OPS: &str = "Mem.alloca Mem.alloca do let let let call if Mem.load let if!= Mem.load Mem.load Ptr.eq \
    set if Mem.loadAgg Mem.storeAgg Mem.undefine Mem.store Ptr.add Mem.zero Mem.loadAgg \
    Mem.storeAgg Mem.loadAgg call return return Mem.popFrame pure";

/// What the function that does the work does: a loop over the bytes of a
/// local copy of the `struct bstr`, which ends at a quote or the end of the
/// bytes, and takes an escape off the copy at a backslash.
const WORK_OPS: &str = "Mem.alloca Mem.alloca do let let let once Mem.loadAgg Mem.storeAgg Mem.store let loop \
    break-if!= Mem.load Ptr.add Mem.load let if≥ Mem.load Mem.load Ptr.add Mem.load set== if \
    Mem.loadAgg Mem.load call Mem.storeAgg Mem.loadAgg Mem.load call Mem.storeAgg Mem.load \
    Ptr.isNull if Mem.loadAgg Mem.storeAgg else Mem.loadAgg call return else Mem.load \
    Mem.load Ptr.add Mem.load if== Mem.loadAgg Mem.load call call Mem.loadAgg Mem.load \
    SInt.add call Mem.storeAgg let Mem.store call if set break else Mem.load SInt.add \
    Mem.store break-if return Mem.popFrame pure";

/// The template of the work.
pub(super) const WORK: Template = Template {
    module: MODULE.0,
    takes: Takes::Exact(&[Passed::Parent, Passed::TaBstr, Passed::BstrRef], WORK_OPS),
    layout: false,
    tails: false,
    facts: with_block,
    texts: false,
    unfolded: &[],
    tactic: work,
};

/// The callee's theorem `h` with the facts the scripts need besides: a view
/// appended may be as long as the vector the port returns, a `struct bstr`
/// moved is still in its block, and a buffer grown has a NUL after its bytes
/// if it had one. The callee's own script proves them.
pub(super) fn with_moved(h: Summary) -> Summary {
    let mut h = with_nul(h);
    h.binders = h.binders.replace(
        ".length < Equiv.allocBound)",
        ".length < 2 * Equiv.allocBound)",
    );
    let given_back = "y.1.1 = r ∧ Equiv.BstrIn m' ";
    if let Some((before, after)) = h.statement.split_once(given_back)
        && let Some((moved, rest)) = after.split_once(" y.1.2 ∧ ")
    {
        h.statement =
            format!("{before}{given_back}{moved} y.1.2 ∧ Equiv.SlotSame m m' {moved} ∧ {rest}");
    }
    h
}

/// The hypotheses both scripts take, but for those on the parent and the
/// static objects.
fn buffer_and_code(buf: &str, code: &str) -> [String; 2] {
    [
        format!("room h_{buf}_room heap h_{buf}_heap beside h_{buf}_ctx held h_{buf}_held"),
        format!("apart h_{buf}_{code} moved h_{code}_heap"),
    ]
}

/// The end of the work's script. The callees are, in the order of their
/// first call: the cut, the splice, the append of a `bstr`, and the escape
/// taken off a `bstr`.
fn work(s: &Site<'_>) -> Option<String> {
    let (ctx, buf, code) = (s.param(0)?, s.param(1)?, s.param(2)?);
    let r_loop = format!("{}_loop", s.rust);
    let [cut, splice, append, escape] = s.callees else {
        return None;
    };
    if !s.r_defs.contains_key(&r_loop) {
        return None;
    }
    let (_, append_c) = append.statement.split_once("(fun fuel => ")?;
    let append_c = append_c.split_whitespace().next()?;
    let [held, apart] = buffer_and_code(buf, code);
    Some(format!(
        "sim_unescape h_{buf} buffer {buf} q_{buf} v_{buf} fits h_{buf}_fits {held} code h_{code} \
         s_{code} {apart} parent h_{ctx} {ctx} statics h_statics {} mem m cut h_{} splice h_{} \
         xappend h_{} {append_c} escape h_{} port {} loop {r_loop}",
        s.init, cut.name, splice.name, append.name, escape.name, s.rust
    ))
}

/// The end of the script of the function around the work. The callees are
/// the work and the append of a `bstr`.
pub(super) fn around(s: &Site<'_>) -> Option<String> {
    let (ctx, buf, code) = (s.param(0)?, s.param(1)?, s.param(2)?);
    let [work, append] = s.callees else {
        return None;
    };
    let [held, apart] = buffer_and_code(buf, code);
    Some(format!(
        "sim_unescaped h_{buf} fits h_{buf}_fits short h_{buf}_short {held} code h_{code} {apart} \
         parent h_{ctx} statics h_statics {} work h_{} xappend h_{}",
        s.init, work.name, append.name
    ))
}

/// The statement `text` of the C function `c`, as `links` leaves it, about
/// the function `work` that does its work, with the facts `c`'s script
/// needs of it: the `struct bstr` moved is still in its block, and the
/// buffer is no NULL where the work returned true. `work` compares no
/// pointers.
pub(super) fn restated(text: &str, c: &str, work: &str) -> Option<String> {
    let (call, frame, buffer) = (
        format!("(fun fuel => {c} fuel "),
        " [(",
        "∃ q', Equiv.TaBstr ",
    );
    let (head, after) = text.split_once(frame)?;
    let (moved, rest) = after.split_once(", 16)] ∧ ")?;
    let out = format!("{head}{frame}{moved}, 16)] ∧ Equiv.SlotSame m m' {moved} ∧ {rest}");
    (out.contains(&call) && out.contains(buffer)).then(|| {
        out.replacen(&call, &format!("(fun fuel => {work} fuel "), 1)
            .replacen(
                buffer,
                "∃ q', (r = true → q' ≠ Achates.Ptr.null) ∧ Equiv.TaBstr ",
                1,
            )
            .replacen("[Achates.Adjacency] ", "", 1)
    })
}

impl Sides {
    /// The theorem of the function without a port that does the work of
    /// `c_def`, if it calls one: what `st`, the statement of `c_def` and
    /// the port's `rust`, says of it. `linked` is what the instance
    /// arguments of both are.
    pub(super) fn work(
        &self,
        c_def: &Def,
        rust: &str,
        st: &Statement,
        linked: &Linked,
    ) -> Option<Summary> {
        let kinds: Vec<Passed> = st.passed.iter().map(|(_, k)| *k).collect();
        let d = calls::callees(c_def, &self.c_defs)
            .iter()
            .filter_map(|n| self.c_defs.get(n))
            .find(|d| WORK.takes.takes(&kinds, &ops(&d.body)))?;
        // The local handed to the callee that moves it holds a view, which
        // the script knows to be apart from the buffer.
        let steps: Vec<Summary> = calls::callees(d, &self.c_defs)
            .iter()
            .filter_map(|n| self.callee(n, false, &linked.emitted))
            .map(with_moved)
            .collect();
        calls::all_have_theorems(d, &steps, &self.c_defs, None).ok()?;
        let site = Site {
            c_def: d,
            passed: &st.passed,
            callees: &steps,
            unfolded: &[],
            rust,
            r_defs: &self.r_defs,
            tables: &self.structs.tables,
            init: &self.project.statics_init(),
            host: &linked.host,
            contracts: &linked.rust,
            libc: &linked.libc,
            statics: &[],
            moved: self.moved(rust),
            texts: &[],
            guess: None,
        };
        let tactic = script(&WORK, &site)?;
        let text = crate::equiv::links::apply(&st.text, &c_def.name, linked);
        let text = restated(&text, &c_def.name, &d.name)?;
        let (_, theorem) = text.split_once("theorem ")?;
        let name = theorem.split(' ').next()?;
        let unfold = steps.iter().flat_map(|h| h.unfold.clone()).collect();
        let mut work = Summary::of(name, &text, tactic, unfold, rust)?;
        work.imports = steps.iter().flat_map(|h| h.imports.clone()).collect();
        short_name(&d.name).clone_into(&mut work.name);
        Some(work)
    }
}
