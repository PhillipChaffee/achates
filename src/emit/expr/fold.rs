//! The value of an integer constant expression, computed as C defines it.
//! Anything C leaves undefined, and anything not plainly an integer
//! constant expression, has no value here.

use super::{FnEmitter, K};
use crate::ir::{BinOp, CastKind, Expr, ExprKind, LogicalOp, UnaryOp};
use crate::types::{IntType, QualType};

/// `v` if a value of type `i` can be `v`.
pub(super) fn fits(v: i128, i: IntType) -> Option<i128> {
    let (lo, hi) = if i.bits >= 128 {
        (if i.signed { i128::MIN } else { 0 }, i128::MAX)
    } else if i.signed {
        (-(1i128 << (i.bits - 1)), (1i128 << (i.bits - 1)) - 1)
    } else {
        (0, (1i128 << i.bits) - 1)
    };
    (lo..=hi).contains(&v).then_some(v)
}

/// `v` converted to type `i`: reduced modulo two to the width, which C
/// requires for an unsigned type and clang does for a signed one.
pub(super) const fn wrap(v: i128, i: IntType) -> i128 {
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

const fn compare(op: BinOp, a: i128, b: i128) -> Option<bool> {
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

#[cfg(test)]
mod tests {
    use super::{arith, compare, fits, result, wrap};
    use crate::ir::BinOp;
    use crate::types::{IntKind, IntType};

    const fn int(bits: u32, signed: bool) -> IntType {
        IntType {
            kind: if signed { IntKind::Int } else { IntKind::UInt },
            bits,
            signed,
        }
    }

    #[test]
    fn a_value_fits_only_inside_the_range_of_its_type() {
        assert_eq!(fits(127, int(8, true)), Some(127));
        assert_eq!(fits(128, int(8, true)), None);
        assert_eq!(fits(-128, int(8, true)), Some(-128));
        assert_eq!(fits(255, int(8, false)), Some(255));
        assert_eq!(fits(-1, int(8, false)), None);
    }

    #[test]
    fn a_conversion_reduces_modulo_the_width() {
        assert_eq!(wrap(300, int(8, false)), 44);
        assert_eq!(wrap(-1, int(8, false)), 255);
        assert_eq!(wrap(200, int(8, true)), -56);
        assert_eq!(wrap(-200, int(8, true)), 56);
    }

    #[test]
    fn signed_overflow_has_no_value_and_unsigned_wraps() {
        let (s, u) = (int(32, true), int(32, false));
        assert_eq!(result(1 << 31, s), None);
        assert_eq!(result(1 << 32, u), Some(0));
        assert_eq!(arith(BinOp::Add, i128::from(i32::MAX), 1, s, 0), None);
        assert_eq!(arith(BinOp::Sub, 5, 6, u, 0), Some(0xffff_ffff));
        assert_eq!(arith(BinOp::Mul, 1 << 20, 1 << 20, s, 0), None);
        assert_eq!(arith(BinOp::Mul, i128::MAX, 2, s, 0), None);
    }

    #[test]
    fn division_is_undefined_by_zero_and_for_the_least_value_by_minus_one() {
        let s = int(32, true);
        let min = i128::from(i32::MIN);
        assert_eq!(arith(BinOp::Div, 7, -2, s, 0), Some(-3));
        assert_eq!(arith(BinOp::Rem, -7, 2, s, 0), Some(-1));
        assert_eq!(arith(BinOp::Div, 7, 0, s, 0), None);
        assert_eq!(arith(BinOp::Rem, 7, 0, s, 0), None);
        assert_eq!(arith(BinOp::Div, min, -1, s, 0), None);
        assert_eq!(arith(BinOp::Rem, min, -1, s, 0), None);
    }

    #[test]
    fn a_shift_needs_a_count_below_the_width_and_a_left_operand_that_fits() {
        let s = int(32, true);
        assert_eq!(arith(BinOp::Shl, 3, 0, s, 4), Some(48));
        assert_eq!(arith(BinOp::Shl, 3, 0, s, 32), None);
        assert_eq!(arith(BinOp::Shl, 3, 0, s, -1), None);
        assert_eq!(arith(BinOp::Shl, -3, 0, s, 1), None);
        assert_eq!(arith(BinOp::Shl, 1, 0, s, 31), None);
        assert_eq!(arith(BinOp::Shl, 1, 0, int(32, false), 31), Some(1 << 31));
        assert_eq!(arith(BinOp::Shr, -16, 0, s, 2), Some(-4));
        assert_eq!(arith(BinOp::Shr, 16, 0, s, 32), None);
    }

    #[test]
    fn bit_operations_and_comparisons() {
        let s = int(32, true);
        assert_eq!(arith(BinOp::BitAnd, 12, 10, s, 0), Some(8));
        assert_eq!(arith(BinOp::BitOr, 12, 10, s, 0), Some(14));
        assert_eq!(arith(BinOp::BitXor, 12, 10, s, 0), Some(6));
        assert_eq!(arith(BinOp::Lt, 1, 2, s, 0), None);
        assert_eq!(compare(BinOp::Lt, 1, 2), Some(true));
        assert_eq!(compare(BinOp::Gt, 1, 2), Some(false));
        assert_eq!(compare(BinOp::Le, 2, 2), Some(true));
        assert_eq!(compare(BinOp::Ge, 1, 2), Some(false));
        assert_eq!(compare(BinOp::Eq, 2, 2), Some(true));
        assert_eq!(compare(BinOp::Ne, 2, 2), Some(false));
        assert_eq!(compare(BinOp::Add, 2, 2), None);
    }
}
