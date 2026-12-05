//! The value of an integer constant expression, computed as C defines it.
//! Anything C leaves undefined, and anything not plainly an integer
//! constant expression, has no value here.

use super::{FnEmitter, K};
use crate::ir::{BinOp, CastKind, Expr, ExprKind, LogicalOp, UnaryOp};
use crate::types::{IntType, QualType};

/// `v` if a value of type `i` can be `v`.
fn fits(v: i128, i: IntType) -> Option<i128> {
    let (lo, hi) = if i.signed {
        (-(1i128 << (i.bits - 1)), (1i128 << (i.bits - 1)) - 1)
    } else {
        (0, (1i128 << i.bits) - 1)
    };
    (lo..=hi).contains(&v).then_some(v)
}

/// `v` converted to type `i`: reduced modulo two to the width, which C
/// requires for an unsigned type and clang does for a signed one.
fn wrap(v: i128, i: IntType) -> i128 {
    let m = v.rem_euclid(1i128 << i.bits);
    if i.signed && m >= (1i128 << (i.bits - 1)) {
        m - (1i128 << i.bits)
    } else {
        m
    }
}

/// The result of an operation whose exact value is `v`: undefined for a
/// signed type that cannot hold it, reduced for an unsigned one.
fn result(v: i128, i: IntType) -> Option<i128> {
    if i.signed {
        fits(v, i)
    } else {
        Some(wrap(v, i))
    }
}

fn arith(op: BinOp, a: i128, b: i128, i: IntType, count: i128) -> Option<i128> {
    match op {
        BinOp::Add => result(a + b, i),
        BinOp::Sub => result(a - b, i),
        BinOp::Mul => result(a.checked_mul(b)?, i),
        BinOp::Div if b != 0 => result(a / b, i),
        BinOp::Rem if b != 0 => {
            fits(a / b, i)?;
            Some(a % b)
        }
        BinOp::BitAnd => Some(a & b),
        BinOp::BitOr => Some(a | b),
        BinOp::BitXor => Some(a ^ b),
        BinOp::Shl if (0..i128::from(i.bits)).contains(&count) && a >= 0 => result(a << count, i),
        BinOp::Shr if (0..i128::from(i.bits)).contains(&count) => Some(a >> count),
        _ => None,
    }
}

fn compare(op: BinOp, a: i128, b: i128) -> Option<bool> {
    Some(match op {
        BinOp::Lt => a < b,
        BinOp::Gt => a > b,
        BinOp::Le => a <= b,
        BinOp::Ge => a >= b,
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        _ => return None,
    })
}

impl FnEmitter<'_> {
    /// The integer type of `t`, when it has one of at most 64 bits.
    fn fold_type(&mut self, t: &QualType) -> Option<IntType> {
        match self.kind(t) {
            K::Int(i) if i.bits <= 64 => Some(i),
            _ => None,
        }
    }

    fn fold_binary(&mut self, e: &Expr, op: BinOp, lhs: &Expr, rhs: &Expr) -> Option<i128> {
        let (a, b) = (self.fold(lhs)?, self.fold(rhs)?);
        let i = self.fold_type(&e.ty)?;
        if let Some(c) = compare(op, a, b) {
            return Some(i128::from(c));
        }
        // A shift's operands keep their own types; the others share the
        // result's.
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        arith(op, a, if shift { 0 } else { b }, i, b)
    }

    /// The value of the integer constant expression `e`.
    pub(crate) fn fold(&mut self, e: &Expr) -> Option<i128> {
        let i = self.fold_type(&e.ty)?;
        match &e.kind {
            ExprKind::IntLit(v) => fits(i128::try_from(*v).ok()?, i),
            // clang prints a character constant as the unsigned reading of
            // its bits.
            ExprKind::CharLit(v) => Some(wrap(i128::from(*v), i)),
            ExprKind::EnumConst { value, .. } => fits(*value, i),
            ExprKind::TypeTrait { value, .. } => fits(i128::from(*value), i),
            ExprKind::Unary { op, operand } => {
                let a = self.fold(operand)?;
                match op {
                    UnaryOp::Plus | UnaryOp::Extension => Some(a),
                    UnaryOp::Minus => result(-a, i),
                    UnaryOp::BitNot => Some(wrap(!a, i)),
                    UnaryOp::Not => Some(i128::from(a == 0)),
                    _ => None,
                }
            }
            ExprKind::Binary { op, lhs, rhs } => self.fold_binary(e, *op, lhs, rhs),
            ExprKind::Logical { op, lhs, rhs } => {
                let a = self.fold(lhs)? != 0;
                match (op, a) {
                    (LogicalOp::And, false) => Some(0),
                    (LogicalOp::Or, true) => Some(1),
                    _ => Some(i128::from(self.fold(rhs)? != 0)),
                }
            }
            ExprKind::Cond { cond, then, els } => {
                if self.fold(cond)? != 0 {
                    self.fold(then)
                } else {
                    self.fold(els)
                }
            }
            ExprKind::Cast {
                kind: CastKind::IntegralCast | CastKind::NoOp,
                operand,
                ..
            } => Some(wrap(self.fold(operand)?, i)),
            _ => None,
        }
    }
}
