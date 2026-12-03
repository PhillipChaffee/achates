//! Initializers: the stores that give an object its initial value.

use super::{Expr, ExprKind, FnEmitter, K, QualType, RecordKind, Type};

impl FnEmitter<'_> {
    fn init_array(
        &mut self,
        ptr: &str,
        off: u64,
        elem: &QualType,
        len: u64,
        elems: &[Expr],
        filler: Option<&Expr>,
    ) {
        let Some((esize, _)) = self.size_align(elem) else {
            return;
        };
        let scalar = !matches!(self.kind(elem), K::Agg | K::Void | K::Bad);
        let mut batch: Vec<String> = Vec::new();
        let mut batch_at = off;
        let mut at = off;
        for e in elems {
            let direct = scalar
                && !matches!(
                    e.kind,
                    ExprKind::InitList { .. } | ExprKind::ImplicitValueInit
                );
            if direct {
                let (v, lines) = self.capture(0, |s| s.rv(e));
                if !lines.is_empty() || batch.len() >= 64 {
                    self.flush(ptr, batch_at, &mut batch);
                    batch_at = at;
                }
                self.out.extend(lines);
                batch.push(v);
            } else {
                self.flush(ptr, batch_at, &mut batch);
                self.init_at(ptr, at, elem, e);
                batch_at = at + esize;
            }
            at += esize;
        }
        self.flush(ptr, batch_at, &mut batch);
        let rest = len.saturating_sub(elems.len() as u64);
        match filler {
            _ if rest == 0 => {}
            Some(f) if matches!(f.kind, ExprKind::ImplicitValueInit) => {
                let p = self.at(ptr, at);
                self.line(format!("Mem.zero {p} {}", rest * esize));
            }
            Some(f) if rest <= 64 => {
                for i in 0..rest {
                    self.init_at(ptr, at + i * esize, elem, f);
                }
            }
            _ => {
                self.refuse("array initialiser with a long non-zero filler");
            }
        }
    }

    fn flush(&mut self, ptr: &str, off: u64, batch: &mut Vec<String>) {
        if batch.is_empty() {
            return;
        }
        let p = self.at(ptr, off);
        self.line(format!("Mem.storeList {p} [{}]", batch.join(", ")));
        batch.clear();
    }

    fn init_record(
        &mut self,
        ptr: &str,
        off: u64,
        t: &QualType,
        elems: &[Expr],
        union_field: Option<&str>,
    ) {
        let Some(key) = self.record_of(t) else { return };
        let fields = self
            .u
            .tu
            .records
            .get(&key)
            .and_then(|d| d.fields.clone())
            .unwrap_or_default();
        if fields.iter().any(|f| f.bit_width.is_some()) {
            self.refuse("initialiser of a record with bit-fields");
            return;
        }
        if key.0 == RecordKind::Union {
            let f = union_field.and_then(|n| fields.iter().find(|f| f.name == n));
            match (f, elems.first()) {
                (Some(f), Some(e)) => {
                    let field_off = self.field_offset(t, &f.name, &f.ty);
                    self.init_at(ptr, off + field_off, &f.ty, e);
                }
                (None, None) => {}
                _ => {
                    self.refuse("union initialiser Achates cannot match to a member");
                }
            }
            return;
        }
        if elems.len() > fields.len() {
            self.refuse("more initialisers than members");
        }
        for (f, e) in fields.iter().zip(elems) {
            let field_off = self.field_offset(t, &f.name, &f.ty);
            self.init_at(ptr, off + field_off, &f.ty, e);
        }
    }

    /// Initialises the object of type `t` at `ptr + off` from `e`.
    pub(crate) fn init_at(&mut self, ptr: &str, off: u64, t: &QualType, e: &Expr) {
        match (&e.kind, &t.ty) {
            (ExprKind::InitList { elems, filler, .. }, Type::Array { elem, len: Some(n) }) => {
                self.init_array(ptr, off, elem, *n, elems, filler.as_deref());
            }
            (
                ExprKind::InitList {
                    elems, union_field, ..
                },
                Type::Record { .. },
            ) => {
                self.init_record(ptr, off, t, elems, union_field.as_deref());
            }
            (ExprKind::InitList { elems, .. }, _) => match elems.first() {
                Some(e) if elems.len() == 1 => self.init_at(ptr, off, t, e),
                _ => {
                    self.refuse("braced initialiser of a scalar");
                }
            },
            (ExprKind::ImplicitValueInit, _) => {
                if let Some((size, _)) = self.size_align(t) {
                    let p = self.at(ptr, off);
                    self.line(format!("Mem.zero {p} {size}"));
                }
            }
            (ExprKind::StringLit(bytes), Type::Array { len: Some(n), .. }) => {
                let p = self.at(ptr, off);
                let keep: Vec<String> = bytes
                    .iter()
                    .take(usize::try_from(*n).unwrap_or(0))
                    .map(u8::to_string)
                    .collect();
                self.line(format!("Mem.zero {p} {n}"));
                if !keep.is_empty() {
                    self.line(format!("Mem.storeRaw {p} [{}]", keep.join(", ")));
                }
            }
            _ => {
                let v = self.rv(e);
                self.store_to(ptr, off, t, &v);
            }
        }
    }
}
