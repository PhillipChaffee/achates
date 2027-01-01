//! Which writes of a function reach only an object the function made
//! itself. Its caller cannot see them: the object did not exist before the
//! call, so they cannot change what another operand reads.

use std::collections::BTreeSet;

use crate::ir::{CastKind, Expr, ExprKind, Function, Stmt, UnaryOp};
use crate::scan::{Part, parts};

use super::order::{VarKey, for_each_decl, for_each_expr, root, var_key};

/// What the analysis asks about the function a call names: the number of
/// the argument it returns, or that it returns an object it made.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Gives {
    New,
    Argument(usize),
}

/// The variable whose value `e` is, through casts that keep a pointer.
fn read_of(e: &Expr) -> Option<VarKey> {
    match &e.kind {
        ExprKind::Cast {
            kind: CastKind::NoOp | CastKind::BitCast,
            operand,
            ..
        } => read_of(operand),
        ExprKind::Cast {
            kind: CastKind::LValueToRValue,
            operand,
            ..
        } => match &operand.kind {
            ExprKind::Var(v) => var_key(v),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `e` is a pointer to an object made where `e` is evaluated.
fn makes(e: &Expr, gives: &dyn Fn(&str) -> Option<Gives>) -> bool {
    match &e.kind {
        ExprKind::Cast {
            kind: CastKind::NoOp | CastKind::BitCast,
            operand,
            ..
        } => makes(operand, gives),
        ExprKind::Call {
            direct: Some(name),
            args,
            ..
        } => match gives(name) {
            Some(Gives::New) => true,
            Some(Gives::Argument(i)) => args.get(i).is_some_and(|a| makes(a, gives)),
            None => false,
        },
        _ => false,
    }
}

/// The variables `f` gives a value to after their declaration, or whose
/// address it takes.
fn changed(f: &Function) -> BTreeSet<VarKey> {
    let mut out = BTreeSet::new();
    for_each_expr(&f.body, &mut |e| match &e.kind {
        ExprKind::Assign { lhs: x, .. }
        | ExprKind::CompoundAssign { lhs: x, .. }
        | ExprKind::Unary {
            op:
                UnaryOp::AddrOf
                | UnaryOp::PreInc
                | UnaryOp::PreDec
                | UnaryOp::PostInc
                | UnaryOp::PostDec,
            operand: x,
        } => out.extend(root(x)),
        _ => {}
    });
    out
}

/// The pointer variables of a function that hold, from their declaration
/// on, an object the function made.
#[derive(Debug, Default)]
pub(crate) struct Fresh(BTreeSet<VarKey>);

impl Fresh {
    pub(crate) fn of(f: &Function, gives: &dyn Fn(&str) -> Option<Gives>) -> Self {
        let mut made = BTreeSet::new();
        for_each_decl(&f.body, &mut |v| {
            if v.init.as_ref().is_some_and(|e| makes(e, gives)) {
                made.insert(VarKey::Local(v.id));
            }
        });
        if !made.is_empty() {
            for k in changed(f) {
                made.remove(&k);
            }
        }
        Self(made)
    }

    /// Whether the pointer `e` is one of these variables.
    pub(crate) fn points(&self, e: &Expr) -> bool {
        read_of(e).is_some_and(|k| self.0.contains(&k))
    }

    /// Whether the lvalue `lv` is a part of an object one of these
    /// variables points to.
    pub(crate) fn holds(&self, lv: &Expr) -> bool {
        match &lv.kind {
            ExprKind::Member {
                base, arrow: true, ..
            } => self.points(base),
            ExprKind::Member { base, .. } => self.holds(base),
            ExprKind::Unary {
                op: UnaryOp::Deref,
                operand,
            } => self.points(operand),
            _ => false,
        }
    }
}

/// The parameter `f` returns on every path, if it is one and keeps the
/// value the caller gave it.
pub(crate) fn returned(f: &Function) -> Option<usize> {
    let mut out = BTreeSet::new();
    returns(&f.body, &mut out);
    let mut it = out.into_iter();
    match (it.next(), it.next()) {
        (Some(Some(k @ VarKey::Param(i))), None) if !changed(f).contains(&k) => Some(i),
        _ => None,
    }
}

fn returns(s: &Stmt, out: &mut BTreeSet<Option<VarKey>>) {
    if let Stmt::Return(e) = s {
        out.insert(e.as_ref().and_then(read_of));
    }
    for p in parts(s) {
        if let Part::Stmt(s) = p {
            returns(s, out);
        }
    }
}
