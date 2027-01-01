//! Two analyses of a function's IR that decide what the emitter may do:
//! which variables can be Lean values instead of memory, and whether an
//! expression's value depends on the order C leaves unspecified.

use std::collections::BTreeSet;

use super::fresh::Fresh;
use crate::ir::{CastKind, Decl, Expr, ExprKind, Function, Stmt, Storage, UnaryOp, VarRef};
use crate::scan::{Part, children, parts};
use crate::types::{QualType, Type};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum VarKey {
    Param(usize),
    Local(u32),
}

pub(crate) const fn var_key(v: &VarRef) -> Option<VarKey> {
    match v {
        VarRef::Param { index, .. } => Some(VarKey::Param(*index)),
        VarRef::Local { id, .. } => Some(VarKey::Local(*id)),
        VarRef::Global { .. } => None,
    }
}

/// The variable an lvalue expression is a part of, when it names one
/// without going through a pointer.
pub(crate) fn root(e: &Expr) -> Option<VarKey> {
    match &e.kind {
        ExprKind::Var(v) => var_key(v),
        ExprKind::Member {
            base, arrow: false, ..
        } => root(base),
        ExprKind::Index { lhs, rhs } => decayed_root(lhs).or_else(|| decayed_root(rhs)),
        ExprKind::Unary {
            op: UnaryOp::Extension,
            operand,
        }
        | ExprKind::Cast {
            kind: CastKind::NoOp,
            operand,
            ..
        } => root(operand),
        _ => None,
    }
}

fn decayed_root(e: &Expr) -> Option<VarKey> {
    match &e.kind {
        ExprKind::Cast {
            kind: CastKind::ArrayToPointerDecay,
            operand,
            ..
        } => root(operand),
        _ => None,
    }
}

const fn scalar_value(t: &QualType) -> bool {
    !t.quals.is_volatile
        && matches!(
            t.ty,
            Type::Bool { .. }
                | Type::Int(_)
                | Type::Float { .. }
                | Type::Pointer(_)
                | Type::Enum(_)
        )
}

#[derive(Debug, Default)]
pub(crate) struct Classes {
    /// Variables held as Lean values: scalars whose address is never taken
    /// and that are initialised where they are declared.
    pub(crate) temps: BTreeSet<VarKey>,
    /// Locals with static storage, by number.
    pub(crate) statics: BTreeSet<u32>,
    /// Every other local, with its type, in declaration order.
    pub(crate) memory: Vec<(u32, String, QualType)>,
    /// Scalars whose address is never taken, held as Lean values or in
    /// memory: nothing but the function's own text reads or writes them.
    pub(crate) own: BTreeSet<VarKey>,
}

#[derive(Default)]
struct Scan {
    addressed: BTreeSet<VarKey>,
    /// Local, type, initialised, static, declared in a block that has labels.
    locals: Vec<(u32, String, QualType, bool, bool, bool)>,
}

impl Scan {
    fn local(&mut self, v: &crate::ir::LocalVar, labelled: bool) {
        self.locals.push((
            v.id,
            v.name.clone(),
            v.ty.clone(),
            v.init.is_some(),
            v.storage == Storage::Static,
            labelled,
        ));
        if let Some(e) = &v.init {
            self.expr(e);
        }
    }

    fn stmt(&mut self, s: &Stmt, labelled: bool) {
        let label = |s: &Stmt| {
            matches!(
                s,
                Stmt::Label { .. } | Stmt::Case { .. } | Stmt::Default { .. }
            )
        };
        if let Stmt::Decl(ds) = s {
            for v in ds.iter().filter_map(var) {
                self.local(v, labelled);
            }
            return;
        }
        let has = label(s) || matches!(s, Stmt::Compound(v) if v.iter().any(label));
        for p in parts(s) {
            match p {
                Part::Expr(e) => self.expr(e),
                Part::Stmt(s) => self.stmt(s, has),
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Unary {
                op: UnaryOp::AddrOf,
                operand,
            }
            | ExprKind::Cast {
                kind: CastKind::ArrayToPointerDecay,
                operand,
                ..
            } => self.addressed.extend(root(operand)),
            _ => {}
        }
        for c in children(e) {
            self.expr(c);
        }
    }
}

pub(crate) fn classify(f: &Function) -> Classes {
    let mut s = Scan::default();
    s.stmt(&f.body, false);
    let mut c = Classes::default();
    for (i, p) in f.params.iter().enumerate() {
        let k = VarKey::Param(i);
        if scalar_value(&p.ty) && !s.addressed.contains(&k) {
            c.temps.insert(k);
            c.own.insert(k);
        }
    }
    for (id, name, ty, init, is_static, labelled) in s.locals {
        let k = VarKey::Local(id);
        if is_static {
            c.statics.insert(id);
            continue;
        }
        let own = scalar_value(&ty) && !s.addressed.contains(&k);
        if own {
            c.own.insert(k);
        }
        if own && init && !labelled {
            c.temps.insert(k);
        } else {
            c.memory.push((id, name, ty));
        }
    }
    c
}

/// Bytes `start..end` of the object a pointer held in a Lean value points
/// to. Two such locations with the same pointer and disjoint ranges are
/// different memory, whatever the pointer points to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Field {
    base: VarKey,
    start: u64,
    end: u64,
}

/// A set of memory locations: everything, or some fields.
#[derive(Debug, Default, Clone)]
pub(crate) struct Locs {
    any: bool,
    fields: Vec<Field>,
}

impl Locs {
    const fn is_empty(&self) -> bool {
        !self.any && self.fields.is_empty()
    }

    fn add(&mut self, f: Option<Field>) {
        match f {
            Some(f) => self.fields.push(f),
            None => self.any = true,
        }
    }

    fn join(&mut self, o: &Self) {
        self.any |= o.any;
        self.fields.extend(&o.fields);
    }

    fn overlaps(&self, o: &Self) -> bool {
        if self.is_empty() || o.is_empty() {
            return false;
        }
        self.any
            || o.any
            || self.fields.iter().any(|a| {
                // Through two different pointers, any two locations may be
                // the same memory.
                o.fields
                    .iter()
                    .any(|b| a.base != b.base || (a.start < b.end && b.start < a.end))
            })
    }
}

/// What evaluating an expression reads and writes.
#[derive(Debug, Default, Clone)]
pub(crate) struct Effects {
    temps_read: BTreeSet<VarKey>,
    temps_written: BTreeSet<VarKey>,
    reads: Locs,
    /// Memory that existed before the expression and may be written.
    writes: Locs,
    /// Creates objects that outlive the expression (heap allocations).
    allocates: bool,
    /// Calls a function the selection takes as a parameter.
    calls_external: bool,
    /// What it relies on external functions for.
    relies: Facts,
    /// Memory the expression writes itself, not inside the functions it
    /// calls (a variable it writes is in `temps_written`). C does not
    /// sequence such a write with another operand's access to the same
    /// object at all (undefined behaviour), where a call's body is
    /// sequenced before or after the other operand.
    own_writes: Locs,
}

/// The atomic operation that writes nothing.
pub(crate) const ATOMIC_LOAD: &str = "__c11_atomic_load";

/// What a call is taken to do only because the specification of an
/// external function says so.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Facts {
    /// It writes no memory (`EXT_READS`).
    pub(crate) reads: bool,
    /// It writes only objects it makes (`EXT_MAKES`).
    pub(crate) makes: bool,
    /// It returns one value throughout a run (`EXT_CONSTANT`).
    pub(crate) constant: bool,
}

impl Facts {
    pub(crate) const NONE: Self = Self {
        reads: false,
        makes: false,
        constant: false,
    };

    #[must_use]
    const fn join(self, o: Self) -> Self {
        Self {
            reads: self.reads || o.reads,
            makes: self.makes || o.makes,
            constant: self.constant || o.constant,
        }
    }

    const fn is_empty(self) -> bool {
        !self.reads && !self.makes && !self.constant
    }

    fn assumes(self) -> impl Iterator<Item = Assume> {
        [
            (self.reads, Assume::ExternalReads),
            (self.makes, Assume::ExternalMakes),
            (self.constant, Assume::ExternalConstant),
        ]
        .into_iter()
        .filter_map(|(on, a)| on.then_some(a))
    }
}

/// What a call may do to memory that existed before it: the summary of a
/// function's body, of a model, or of every function a pointer may call.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(crate) struct Summary {
    /// May write memory that existed before the call. Its own local
    /// variables do not count: they are created by the call and gone when
    /// it returns.
    pub(crate) writes: bool,
    /// May create objects that outlive the call.
    pub(crate) allocates: bool,
    /// What the two above rest on external functions' specifications for.
    pub(crate) relies: Facts,
}

impl Summary {
    pub(crate) const WRITES: Self = Self {
        writes: true,
        allocates: true,
        relies: Facts::NONE,
    };

    #[must_use]
    pub(crate) const fn join(self, o: Self) -> Self {
        Self {
            writes: self.writes || o.writes,
            allocates: self.allocates || o.allocates,
            relies: self.relies.join(o.relies),
        }
    }
}

/// What a call may do to memory the caller can see.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CallEffect {
    Known(Summary),
    /// A function taken as a parameter: nothing is known about it.
    External,
}

/// What accepting an order of two operands rests on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Assume {
    /// The only possible interference is an external function writing
    /// memory that another operand reads.
    ExternalOrder,
    /// Two operands both create objects, so the two orders number the new
    /// blocks differently.
    BlockNumbering,
    /// An operand writes no memory only by an external's specification.
    ExternalReads,
    /// An operand writes only new objects, by an external's specification.
    ExternalMakes,
    /// An operand is a constant of the run, by an external's specification.
    ExternalConstant,
}

/// The outcome of checking one full expression.
#[derive(Debug, Default)]
pub(crate) struct Verdict {
    /// Two operands C does not sequence may interfere.
    pub(crate) refused: bool,
    pub(crate) assumes: BTreeSet<Assume>,
    /// Operands that only read, beside the one operand that writes what
    /// they read: by the address of the call or binary expression, the
    /// addresses of those operands. C reads each either before that
    /// operand or after it; the model reads it before all the operands and
    /// after them, and stops as unsupported unless the two agree.
    pub(crate) rechecks: Vec<(usize, Vec<usize>)>,
}

/// The identity of an expression node, for [`Verdict::rechecks`].
pub(crate) fn node(e: &Expr) -> usize {
    std::ptr::from_ref(e).addr()
}

/// A value the model can read twice and compare: a scalar that is not a
/// floating-point number, which can differ from itself.
const fn comparable(t: &QualType) -> bool {
    matches!(
        t.ty,
        Type::Bool { .. } | Type::Int(_) | Type::Pointer(_) | Type::Enum(_)
    )
}

/// Offset and size of a member of a record type, when known.
pub(crate) type MemberRange<'a> = &'a dyn Fn(&QualType, &str) -> Option<(u64, u64)>;

impl Effects {
    fn join(&mut self, o: &Self) {
        self.temps_read.extend(&o.temps_read);
        self.temps_written.extend(&o.temps_written);
        self.reads.join(&o.reads);
        self.writes.join(&o.writes);
        self.allocates |= o.allocates;
        self.calls_external |= o.calls_external;
        self.relies = self.relies.join(o.relies);
        self.own_writes.join(&o.own_writes);
    }

    /// Writes nothing outside the bodies of the functions it calls.
    fn writes_only_in_calls(&self) -> bool {
        self.own_writes.is_empty() && self.temps_written.is_empty()
    }

    /// Evaluating it changes nothing: reading it again gives the value it
    /// would have had at that point.
    fn only_reads(&self) -> bool {
        self.temps_written.is_empty()
            && self.writes.is_empty()
            && !self.allocates
            && !self.calls_external
            && self.relies.is_empty()
    }

    const fn touches_memory(&self) -> bool {
        !self.reads.is_empty() || !self.writes.is_empty() || self.allocates || self.calls_external
    }

    fn interferes(&self, o: &Self) -> bool {
        let one_way = |a: &Self, b: &Self| {
            a.temps_written
                .iter()
                .any(|v| b.temps_read.contains(v) || b.temps_written.contains(v))
                || a.writes.overlaps(&b.reads)
                || a.writes.overlaps(&b.writes)
                || (!a.writes.is_empty() && b.calls_external)
                || (a.calls_external && b.calls_external)
        };
        one_way(self, o) || one_way(o, self)
    }

    /// An external call beside an operand that only reads memory.
    const fn external_beside_read(&self, o: &Self) -> bool {
        (self.calls_external && !o.reads.is_empty()) || (o.calls_external && !self.reads.is_empty())
    }

    /// Both operands may create objects.
    const fn both_allocate(&self, o: &Self) -> bool {
        (self.allocates || self.calls_external) && (o.allocates || o.calls_external)
    }
}

/// What the analysis needs to know about the world outside the expression.
pub(crate) struct OrderCx<'a> {
    /// The variables no pointer reaches ([`Classes::own`]).
    pub(crate) own: &'a BTreeSet<VarKey>,
    /// What a call may do, given the call expression.
    pub(crate) call_effect: &'a dyn Fn(&Expr) -> CallEffect,
    /// Offset and size of a member of a record type.
    pub(crate) member: MemberRange<'a>,
}

impl OrderCx<'_> {
    /// The variable of its own an lvalue names.
    fn own_var(&self, lv: &Expr) -> Option<VarKey> {
        match &lv.kind {
            ExprKind::Var(v) => var_key(v).filter(|k| self.own.contains(k)),
            ExprKind::Unary {
                op: UnaryOp::Extension,
                operand,
            } => self.own_var(operand),
            _ => None,
        }
    }

    /// The pointer value held in a Lean variable that `e` reads, through
    /// casts that keep the value.
    fn pointer_temp(&self, e: &Expr) -> Option<VarKey> {
        match &e.kind {
            ExprKind::Cast {
                kind: CastKind::NoOp | CastKind::BitCast,
                operand,
                ..
            } => self.pointer_temp(operand),
            ExprKind::Cast {
                kind: CastKind::LValueToRValue,
                operand,
                ..
            } => self.own_var(operand),
            _ => None,
        }
    }

    /// The location an lvalue designates, when it is a member reached from
    /// a pointer held in a Lean variable: `p->a`, `p->a.b`.
    fn field(&self, lv: &Expr) -> Option<Field> {
        let ExprKind::Member { base, field, arrow } = &lv.kind else {
            return None;
        };
        let (start, record) = if *arrow {
            let Type::Pointer(record) = &base.ty.ty else {
                return None;
            };
            let k = self.pointer_temp(base)?;
            (
                Field {
                    base: k,
                    start: 0,
                    end: 0,
                },
                (**record).clone(),
            )
        } else {
            (self.field(base)?, base.ty.clone())
        };
        let (off, size) = (self.member)(&record, field)?;
        let first = start.start.checked_add(off)?;
        Some(Field {
            base: start.base,
            start: first,
            end: first.checked_add(size)?,
        })
    }

    /// Effects of computing the address an lvalue designates.
    fn place(&self, lv: &Expr, bad: &mut Verdict) -> Effects {
        if self.own_var(lv).is_some() || matches!(lv.kind, ExprKind::Var(_)) {
            return Effects::default();
        }
        self.eval(lv, bad)
    }

    fn write(&self, lv: &Expr, bad: &mut Verdict, read: bool) -> Effects {
        let mut e = self.place(lv, bad);
        if let Some(k) = self.own_var(lv) {
            e.temps_written.insert(k);
            if read {
                e.temps_read.insert(k);
            }
        } else {
            let f = self.field(lv);
            e.writes.add(f);
            e.own_writes.add(f);
            if read {
                e.reads.add(f);
            }
        }
        e
    }

    /// Records what running `a` and `b` in either order refuses or assumes.
    fn unsequenced_pair(a: &Effects, b: &Effects, bad: &mut Verdict) {
        if a.interferes(b) {
            bad.refused = true;
            return;
        }
        if a.external_beside_read(b) {
            bad.assumes.insert(Assume::ExternalOrder);
        }
        if a.both_allocate(b) {
            bad.assumes.insert(Assume::BlockNumbering);
        }
        if b.touches_memory() {
            bad.assumes.extend(a.relies.assumes());
        }
        if a.touches_memory() {
            bad.assumes.extend(b.relies.assumes());
        }
    }

    fn unsequenced(parts: &[Effects], bad: &mut Verdict) -> Effects {
        let mut all = Effects::default();
        for (i, a) in parts.iter().enumerate() {
            for b in parts.iter().skip(i + 1) {
                Self::unsequenced_pair(a, b, bad);
            }
            all.join(a);
        }
        all
    }

    /// [`Self::unsequenced`] for the operands of a call or of a binary
    /// expression `whole`, which the emitter can read again: where the only
    /// interference is between one operand that writes and operands that
    /// only read a comparable value, those are rechecked instead of the
    /// expression being refused.
    fn unsequenced_operands(
        whole: &Expr,
        parts: &[(&Expr, Effects)],
        bad: &mut Verdict,
    ) -> Effects {
        let writers: Vec<usize> = (0..parts.len())
            .filter(|i| parts.get(*i).is_some_and(|p| !p.1.only_reads()))
            .collect();
        // Only a write inside a called function's body is sequenced before
        // or after the other operands.
        let in_calls = |w: usize| parts.get(w).is_some_and(|p| p.1.writes_only_in_calls());
        let mut again = Vec::new();
        let mut all = Effects::default();
        for (i, (_, a)) in parts.iter().enumerate() {
            for (j, (_, b)) in parts.iter().enumerate().skip(i + 1) {
                let reader = match writers.as_slice() {
                    [w] if *w == i && in_calls(i) => Some(j),
                    [w] if *w == j && in_calls(j) => Some(i),
                    _ => None,
                };
                match reader.and_then(|r| parts.get(r)) {
                    Some((e, eff)) if a.interferes(b) && eff.only_reads() && comparable(&e.ty) => {
                        again.push(node(e));
                    }
                    _ => Self::unsequenced_pair(a, b, bad),
                }
            }
            all.join(a);
        }
        if !again.is_empty() {
            again.sort_unstable();
            again.dedup();
            bad.rechecks.push((node(whole), again));
        }
        all
    }

    /// Effects of the assignment `whole`. C evaluates where `lhs` is, and
    /// for a compound assignment what it holds, either before `rhs` or
    /// after it; the emitter can look again after `rhs`.
    fn assignment(
        &self,
        whole: &Expr,
        lhs: &Expr,
        rhs: &Expr,
        compound: bool,
        bad: &mut Verdict,
    ) -> Effects {
        let r = self.eval(rhs, bad);
        // `x = x++`: the assignment's own store is unsequenced with the
        // side effect in its operand.
        if self
            .own_var(lhs)
            .is_some_and(|k| r.temps_written.contains(&k))
        {
            bad.refused = true;
        }
        let mut l = self.place(lhs, bad);
        if compound {
            l.join(&self.read(lhs, &mut Verdict::default()));
        }
        let mut all = if r.writes_only_in_calls()
            && l.only_reads()
            && l.interferes(&r)
            && (!compound || comparable(&lhs.ty))
        {
            bad.rechecks.push((node(whole), vec![node(lhs)]));
            l.join(&r);
            l
        } else {
            Self::unsequenced(&[l, r], bad)
        };
        all.join(&self.write(lhs, &mut Verdict::default(), compound));
        all
    }

    /// Effects of reading the object an lvalue designates.
    fn read(&self, lv: &Expr, bad: &mut Verdict) -> Effects {
        let mut x = self.place(lv, bad);
        match self.own_var(lv) {
            Some(k) => {
                x.temps_read.insert(k);
            }
            None => x.reads.add(self.field(lv)),
        }
        x
    }

    /// Effects of evaluating `e`; records in `bad` when two operands that C
    /// does not sequence could interfere, so that the result may depend on
    /// the order the compiler chose (or the behaviour is undefined).
    pub(crate) fn eval(&self, e: &Expr, bad: &mut Verdict) -> Effects {
        match &e.kind {
            ExprKind::Cast {
                kind: CastKind::LValueToRValue,
                operand,
                ..
            } => self.read(operand, bad),
            ExprKind::Unary {
                op: UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec,
                operand,
            } => self.write(operand, bad, true),
            ExprKind::Unary {
                op: UnaryOp::AddrOf,
                operand,
            } => self.place(operand, bad),
            ExprKind::Assign { lhs, rhs } => self.assignment(e, lhs, rhs, false, bad),
            ExprKind::CompoundAssign { lhs, rhs, .. } => self.assignment(e, lhs, rhs, true, bad),
            ExprKind::Binary { lhs, rhs, .. } => Self::unsequenced_operands(
                e,
                &[(lhs, self.eval(lhs, bad)), (rhs, self.eval(rhs, bad))],
                bad,
            ),
            ExprKind::Index { lhs, rhs } => {
                Self::unsequenced(&[self.eval(lhs, bad), self.eval(rhs, bad)], bad)
            }
            ExprKind::Call {
                callee,
                args,
                direct,
            } => {
                let mut parts: Vec<(&Expr, Effects)> =
                    args.iter().map(|a| (a, self.eval(a, bad))).collect();
                if direct.is_none() {
                    parts.push((callee, self.eval(callee, bad)));
                }
                let mut all = Self::unsequenced_operands(e, &parts, bad);
                all.reads.any = true;
                match (self.call_effect)(e) {
                    CallEffect::Known(s) => {
                        if s.writes {
                            all.writes.any = true;
                        }
                        all.allocates |= s.allocates;
                        all.relies = all.relies.join(s.relies);
                    }
                    CallEffect::External => all.calls_external = true,
                }
                all
            }
            ExprKind::InitList { elems, .. } => {
                let parts: Vec<Effects> = elems.iter().map(|a| self.eval(a, bad)).collect();
                Self::unsequenced(&parts, bad)
            }
            ExprKind::Atomic { op, operands } => {
                let mut all = Effects::default();
                for o in operands {
                    all.join(&self.eval(o, bad));
                }
                all.reads.any = true;
                if op != ATOMIC_LOAD {
                    all.writes.any = true;
                    all.own_writes.any = true;
                }
                all
            }
            ExprKind::VaArg(list) => {
                // Reads the list's position and advances it.
                let mut all = self.eval(list, bad);
                all.reads.any = true;
                all.writes.any = true;
                all.own_writes.any = true;
                all
            }
            ExprKind::TypeTrait { .. } => Effects::default(),
            _ => {
                // Sequenced operands (`&&`, `||`, `?:`, comma) and
                // single-operand nodes: effects accumulate in order.
                let mut all = Effects::default();
                for c in children(e) {
                    all.join(&self.eval(c, bad));
                }
                all
            }
        }
    }
}

/// What `f` may do to memory its caller can observe: stores through a
/// pointer or to a global, atomic stores, and what the calls it makes may
/// do. `call` gives the summary of one call expression. What it stores in
/// the objects of `fresh` does not count.
pub(crate) fn summary(f: &Function, fresh: &Fresh, call: &dyn Fn(&Expr) -> Summary) -> Summary {
    let mut out = Summary::default();
    let mut expr = |e: &Expr| {
        let here = match &e.kind {
            ExprKind::Assign { lhs, .. } | ExprKind::CompoundAssign { lhs, .. } => {
                root(lhs).is_none() && !fresh.holds(lhs)
            }
            ExprKind::Unary {
                op: UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec,
                operand,
            } => root(operand).is_none() && !fresh.holds(operand),
            // A destructor is kept in the allocation it is for.
            ExprKind::Call {
                direct: Some(name),
                args,
                ..
            } if name == "ta_set_destructor" && args.first().is_some_and(|a| fresh.points(a)) => {
                false
            }
            // The variadic macros write only the state of the list they are
            // given, which is the function's own when the list is a local.
            ExprKind::Call {
                direct: Some(name),
                args,
                ..
            } if matches!(
                name.as_str(),
                "__builtin_va_start" | "__builtin_va_end" | "__builtin_va_copy"
            ) =>
            {
                args.first().is_none_or(|a| decayed_root(a).is_none())
            }
            ExprKind::Call { .. } => {
                out = out.join(call(e));
                false
            }
            ExprKind::VaArg(list) => decayed_root(list).is_none(),
            ExprKind::Atomic { op, .. } => op != ATOMIC_LOAD,
            ExprKind::Unsupported(_) => true,
            _ => false,
        };
        out.writes |= here;
    };
    for_each_expr(&f.body, &mut expr);
    // A static local keeps its value across calls: memory the next call sees.
    let mut statics = false;
    for_each_decl(&f.body, &mut |v| statics |= v.storage == Storage::Static);
    // So does anything the IR does not represent.
    out.writes |= statics || unrepresented(&f.body);
    if out.writes {
        out.allocates = true;
    }
    out
}

fn unrepresented(s: &Stmt) -> bool {
    match s {
        Stmt::Unsupported(_) => true,
        Stmt::Decl(ds) => ds.iter().any(|d| matches!(d, Decl::Unsupported(_))),
        _ => parts(s)
            .iter()
            .any(|p| matches!(p, Part::Stmt(s) if unrepresented(s))),
    }
}

/// The variable a declaration declares, if it is one.
fn var(d: &Decl) -> Option<&crate::ir::LocalVar> {
    match d {
        Decl::Var(v) => Some(v),
        Decl::Unsupported(_) => None,
    }
}

/// Calls `f` on every local variable the statement declares.
pub(crate) fn for_each_decl(s: &Stmt, f: &mut dyn FnMut(&crate::ir::LocalVar)) {
    if let Stmt::Decl(ds) = s {
        ds.iter().filter_map(var).for_each(&mut *f);
    }
    for p in parts(s) {
        if let Part::Stmt(s) = p {
            for_each_decl(s, f);
        }
    }
}

/// Every function whose address is taken in `f`, by C name, with the
/// number of parameters its type has: the functions a call through a
/// pointer may reach.
pub(crate) fn addresses_taken(e: &Expr, out: &mut BTreeSet<(String, usize)>) {
    match &e.kind {
        ExprKind::Func {
            name,
            builtin: false,
        } => {
            if let Type::Function(ft) = &e.ty.ty {
                out.insert((name.clone(), ft.params.len()));
            }
        }
        ExprKind::Call {
            args,
            direct: Some(_),
            ..
        } => {
            for a in args {
                addresses_taken(a, out);
            }
        }
        _ => {
            for c in children(e) {
                addresses_taken(c, out);
            }
        }
    }
}

/// The number of parameters of the function a call expression calls.
pub(crate) fn call_arity(callee: &Expr) -> Option<usize> {
    match &callee.ty.ty {
        Type::Pointer(p) => match &p.ty {
            Type::Function(ft) => Some(ft.params.len()),
            _ => None,
        },
        _ => None,
    }
}

/// Calls `f` on every expression of the statement, at every depth.
pub(crate) fn for_each_expr(s: &Stmt, f: &mut dyn FnMut(&Expr)) {
    fn deep(e: &Expr, f: &mut dyn FnMut(&Expr)) {
        f(e);
        for c in children(e) {
            deep(c, f);
        }
    }
    for_each_full_expr(s, &mut |e| deep(e, f));
}

/// Calls `f` on every expression of the statement that is not part of
/// another.
pub(crate) fn for_each_full_expr(s: &Stmt, f: &mut dyn FnMut(&Expr)) {
    for p in parts(s) {
        match p {
            Part::Expr(e) => f(e),
            Part::Stmt(s) => for_each_full_expr(s, f),
        }
    }
}

/// The functions `f` calls by name.
pub(crate) fn direct_calls(f: &Function) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for_each_expr(&f.body, &mut |e| {
        if let ExprKind::Call {
            direct: Some(name), ..
        } = &e.kind
        {
            out.insert(name.clone());
        }
    });
    out
}
