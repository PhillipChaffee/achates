//! Which talloc destructors a tree may hold when it is freed, by the C type
//! of the pointer that is freed. The Lean runtime cannot call back into
//! emitted code, so the definition that frees such a tree passes `ta_free`
//! the destructors it may have to run.

use std::collections::{BTreeMap, BTreeSet};

use crate::ir::{CastKind, Expr, ExprKind, Function, VarRef};
use crate::types::{TagName, Type};

use super::order;

/// The destructors a tree may hold, by the tag of the struct at its root:
/// each a selection key, or a C name outside the selection.
pub(crate) type Owners = BTreeMap<TagName, BTreeSet<String>>;

/// The talloc functions whose first argument is the parent of the
/// allocation they return.
const UNDER_PARENT: &[&str] = &["ta_alloc_size", "ta_zalloc_size", "ta_new_context"];

fn strip(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Cast {
            kind:
                CastKind::LValueToRValue
                | CastKind::NoOp
                | CastKind::BitCast
                | CastKind::FunctionToPointerDecay,
            operand,
            ..
        } => strip(operand),
        _ => e,
    }
}

/// The tag of the struct the pointer `e` points to, whatever type the
/// call it is passed to gives it.
pub(crate) fn pointee(e: &Expr) -> Option<&TagName> {
    match &strip(e).ty.ty {
        Type::Pointer(p) => match &p.ty {
            Type::Record { name, .. } => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// Calls `use_it` on every value `f` gives the local variable `id`: its
/// initialiser and the right side of each assignment to it.
fn values(f: &Function, id: u32, use_it: &mut dyn FnMut(&Expr)) {
    order::for_each_decl(&f.body, &mut |v| {
        if v.id == id
            && let Some(e) = &v.init
        {
            use_it(e);
        }
    });
    order::for_each_expr(&f.body, &mut |e| {
        if let ExprKind::Assign { lhs, rhs } = &e.kind
            && matches!(&lhs.kind, ExprKind::Var(VarRef::Local { id: i, .. }) if *i == id)
        {
            use_it(rhs);
        }
    });
}

/// The struct types of the talloc parents that `e`, or a part of it,
/// allocates under.
fn parents(e: &Expr, out: &mut BTreeSet<TagName>) {
    if let ExprKind::Call {
        direct: Some(name),
        args,
        ..
    } = &e.kind
        && UNDER_PARENT.contains(&name.as_str())
        && let Some(t) = args.first().and_then(pointee)
    {
        out.insert(t.clone());
    }
    for c in crate::scan::children(e) {
        parents(c, out);
    }
}

/// Adds each destructor `f` sets to the struct type it is set on, and to
/// the struct type of the talloc parent that allocation was made under.
/// `key` gives a destructor's C name the name the world knows it by.
pub(crate) fn owners(f: &Function, key: &dyn Fn(&str) -> String, out: &mut Owners) {
    order::for_each_expr(&f.body, &mut |e| {
        let ExprKind::Call {
            direct: Some(name),
            args,
            ..
        } = &e.kind
        else {
            return;
        };
        let [on, dtor] = args.as_slice() else { return };
        if name != "ta_set_destructor" {
            return;
        }
        let ExprKind::Func {
            name: dtor,
            builtin: false,
        } = &strip(dtor).kind
        else {
            return;
        };
        let mut roots: BTreeSet<TagName> = pointee(on).cloned().into_iter().collect();
        if let ExprKind::Var(VarRef::Local { id, .. }) = &strip(on).kind {
            values(f, *id, &mut |v| parents(v, &mut roots));
        }
        for r in roots {
            out.entry(r).or_default().insert(key(dtor));
        }
    });
}
