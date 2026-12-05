//! Operands that only read, beside a call that may write what they read
//! (`mp_msg(s->log, ..., stream_get_size(s))`). C reads such an operand
//! either before the call's body or after it. The model reads it before
//! all the operands and again after them, and stops as unsupported unless
//! the two agree; the value then does not depend on the order.

use crate::emit::func::FnEmitter;
use crate::emit::order::node;
use crate::ir::{Expr, ExprKind};

/// What an operand read before the others gave, to compare after them.
pub(crate) struct Before<'e> {
    reads: Vec<(&'e Expr, String)>,
}

impl Before<'_> {
    pub(crate) const fn is_empty(&self) -> bool {
        self.reads.is_empty()
    }
}

impl FnEmitter<'_> {
    /// Reads, before anything of `e` is evaluated, the operands of `e` that
    /// `check_order` asked to read again.
    pub(crate) fn read_before<'e>(&mut self, e: &'e Expr) -> Before<'e> {
        let at = node(e);
        let Some(i) = self.rechecks.iter().position(|(n, _)| *n == at) else {
            return Before { reads: Vec::new() };
        };
        let (_, wanted) = self.rechecks.swap_remove(i);
        let operands: Vec<&Expr> = match &e.kind {
            ExprKind::Binary { lhs, rhs, .. } => vec![lhs, rhs],
            ExprKind::Call { callee, args, .. } => std::iter::once(&**callee).chain(args).collect(),
            _ => Vec::new(),
        };
        let reads = operands
            .into_iter()
            .filter(|o| wanted.contains(&node(o)))
            .map(|o| (o, self.rv(o)))
            .collect();
        Before { reads }
    }

    /// Reads the operands of `before` again, after every operand was
    /// evaluated, and stops unless each reads as it did before.
    pub(crate) fn read_after(&mut self, before: Before<'_>) {
        for (o, was) in before.reads {
            let now = self.rv(o);
            self.line(format!(
                "if {now} != {was} then unsupported \"operands C does not sequence: a call changed what another operand reads\""
            ));
        }
    }
}
