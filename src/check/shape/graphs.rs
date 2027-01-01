//! Parameters that reach records pointing to records: taken from the plan's
//! [`Heap`](crate::check::heap::Heap).

use super::{Shape, Shapes, Uses, is_param, unqualified};
use crate::check::heap::Elem;
use crate::emit::order::for_each_expr;
use crate::ir::{CastKind, ExprKind, Function};
use crate::types::{QualType, Type, to_c};

/// The type a function takes its `void *` parameter for, when all it does
/// with the parameter is to convert it to that type.
fn taken_for(f: &Function, index: usize, u: &Uses) -> Option<QualType> {
    let mut to: Vec<QualType> = Vec::new();
    for_each_expr(&f.body, &mut |e| {
        if let ExprKind::Cast {
            kind: CastKind::BitCast,
            operand,
            ..
        } = &e.kind
            && is_param(operand, index)
        {
            to.push(e.ty.clone());
        }
    });
    let first = to.first()?;
    (to.len() == u.total && to.iter().all(|t| t == first)).then(|| first.clone())
}

impl Shapes<'_> {
    /// The record of the heap a pointer `t` to `p` leads to, when `p` is a
    /// record that a plain value of the check cannot be: one that points
    /// to others, that holds a lock or a bit-field, or that only another
    /// file of the selection defines.
    pub(super) fn graph(&self, key: &str, t: &QualType, p: &QualType) -> Option<Shape> {
        let rec = self.graph_record(key, p)?;
        Some(Shape::Obj {
            rec,
            c_type: to_c(&unqualified(t)).unwrap_or_else(|| "void *".into()),
        })
    }

    fn graph_record(&self, key: &str, p: &QualType) -> Option<usize> {
        let Type::Record { kind, name } = &p.ty else {
            return None;
        };
        let (_, tu, lay) = self.a.function(key)?;
        if let Ok(s) = self.value(tu, lay, p)
            && (!s.any(&|x| *x == Shape::Null) || s.any(&|x| matches!(x, Shape::Stream(_))))
        {
            return None;
        }
        let unit = self.a.unit_of(key)?;
        let mut heap = self.heap.borrow_mut();
        let rec = heap.add(self.a, &self.named, unit, *kind, name)?;
        heap.records
            .get(rec)
            .is_some_and(|r| !r.members.is_empty())
            .then_some(rec)
    }

    /// The shape of the pointer parameter `index` of `f`, when it leads to
    /// the heap.
    pub(super) fn graph_param(
        &self,
        key: &str,
        f: &Function,
        index: usize,
        t: &QualType,
        u: &Uses,
    ) -> Option<Shape> {
        let Type::Pointer(p) = &t.ty else {
            return None;
        };
        if matches!(p.ty, Type::Void) {
            let to = taken_for(f, index, u)?;
            let Type::Pointer(p) = &to.ty else {
                return None;
            };
            return self.graph_pointer(key, &to, p);
        }
        let name = f.params.get(index).map(|p| format!("num_{}", p.name));
        let counted = f
            .params
            .get(index + 1)
            .is_some_and(|n| name.as_ref() == Some(&n.name) && matches!(n.ty.ty, Type::Int(_)));
        if counted {
            let elem = match &p.ty {
                Type::Pointer(p) => Elem::Obj(self.graph_record(key, p)?),
                _ => Elem::Value(self.graph_record(key, p)?),
            };
            return Some(Shape::Items {
                elem,
                c_type: to_c(&unqualified(t))?,
            });
        }
        if u.arithmetic > 0 {
            return None;
        }
        self.graph_pointer(key, t, p)
    }

    /// A pointer to a record, or to a pointer to one.
    fn graph_pointer(&self, key: &str, t: &QualType, p: &QualType) -> Option<Shape> {
        match &p.ty {
            Type::Pointer(inner) => Some(Shape::Ptr {
                pointee: Box::new(self.graph(key, p, inner)?),
                size: 8,
                align: 8,
            }),
            _ => self.graph(key, t, p),
        }
    }
}
