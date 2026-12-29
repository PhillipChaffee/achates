//! Initializers: the stores that give an object its initial value.

use super::{Expr, ExprKind, FnEmitter, K, Lv, QualType, RecordKind, Type};
use crate::emit::func::elem_const;
use crate::emit::names;
use crate::ir::{CastKind, Field, Storage};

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
        // An unnamed bit-field is padding: no initialiser is for it.
        let fields: Vec<_> = fields
            .into_iter()
            .filter(|f| f.bit_width.is_none() || !f.name.is_empty())
            .collect();
        if key.0 == RecordKind::Union {
            let f = union_field.and_then(|n| fields.iter().find(|f| f.name == n));
            match (f, elems.first()) {
                (Some(f), Some(e)) => self.init_member(ptr, off, t, f, e),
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
            self.init_member(ptr, off, t, f, e);
        }
    }

    /// Initialises the member `f` of the record of type `t` at `ptr + off`.
    fn init_member(&mut self, ptr: &str, off: u64, rec: &QualType, f: &Field, init: &Expr) {
        let at = self.field_at(rec, &f.name, &f.ty);
        match Self::member_lv(ptr.to_owned(), off, at) {
            lv @ Lv::Bits { .. } => {
                let v = match &init.kind {
                    ExprKind::InitList { elems, .. } => match elems.first() {
                        Some(e) if elems.len() == 1 => self.rv(e),
                        _ => self.refuse("braced initialiser of a scalar"),
                    },
                    ExprKind::ImplicitValueInit => match self.kind(&f.ty) {
                        K::Int(i) => self.lit(0, i),
                        _ => "false".to_owned(),
                    },
                    _ => self.rv(init),
                };
                self.init_bits(lv, &f.ty, &v);
            }
            Lv::Mem(p, o) => match self.loose_member(rec, o - off, &f.ty) {
                Some(align) => self.init_loose(&p, o, align, &f.ty, init),
                None => self.init_at(&p, o, &f.ty, init),
            },
            Lv::Temp(_) | Lv::Loose { .. } => {}
        }
    }

    /// The truth of `e` when it is an integer constant in a static
    /// initialiser, where the branch it decides is taken at compile time:
    /// mpv's option macros check types with `0 && (...)`, which must not
    /// leave a branch in `Statics.init`.
    pub(crate) fn static_truth(&self, e: &Expr) -> Option<bool> {
        if !self.in_static {
            return None;
        }
        let mut e = e;
        loop {
            match &e.kind {
                ExprKind::IntLit(v) => return Some(*v != 0),
                ExprKind::CharLit(v) => return Some(*v != 0),
                ExprKind::EnumConst { value, .. } => return Some(*value != 0),
                ExprKind::Cast {
                    kind: CastKind::IntegralCast | CastKind::IntegralToBoolean | CastKind::NoOp,
                    operand,
                    ..
                } => e = operand,
                _ => return None,
            }
        }
    }

    /// The address of the file-scope object `name`. An initialiser may name
    /// an object whose definition comes later, in this file or another of
    /// the selection, and a function one that a file given beside the
    /// selection defines: it gets its storage here and its value there.
    pub(crate) fn global_term(&mut self, name: &str) -> Result<String, String> {
        let Some(key) = self.u.globals.get(name).cloned() else {
            return self.outside_term(name);
        };
        if self.w.statics.undefined(&key)
            && let Some(g) = self.u.tu.globals.get(name)
            && let Ok((size, align)) = self.u.lay.size_align(&g.ty)
        {
            let lean = names::ident(&format!("g_{}", key.replace('.', "_")));
            self.w.statics.declare(&key, lean, size, align);
        }
        if self.in_static {
            let owner = self.static_owner.clone();
            self.w.statics.depends(&owner, &key);
        }
        self.w
            .statics
            .term(&key)
            .map_err(|e| format!("object `{name}`: {e}"))
    }

    /// The address of an object with external linkage that no file of the
    /// selection defines: a block of the size and alignment clang gives its
    /// type, whose bytes the model does not know.
    fn outside_term(&mut self, name: &str) -> Result<String, String> {
        let outside = || format!("object `{name}` is defined outside the selection");
        let g = self
            .u
            .tu
            .globals
            .get(name)
            .filter(|g| g.storage != Storage::Static)
            .ok_or_else(outside)?;
        let (size, align) = self
            .u
            .lay
            .size_align(&g.ty)
            .map_err(|e| format!("{}: {e}", outside()))?;
        let readonly = g.ty.quals.is_const || elem_const(&g.ty);
        let lean = names::ident(&format!("x_{name}"));
        self.w.statics.outside(name, lean, size, align, readonly)
    }

    /// A compound literal in the initialiser of an object with static
    /// storage: an unnamed object with static storage itself (C11 6.5.2.5p5).
    pub(crate) fn static_literal(&mut self, e: &Expr, init: &Expr) -> Lv {
        let Some((size, align)) = self.size_align(&e.ty) else {
            return Lv::Mem("default".into(), 0);
        };
        let id = self.w.statics.blocks.len();
        let lean = format!("cl_{id}");
        let readonly = e.ty.quals.is_const || elem_const(&e.ty);
        let key = format!("compound literal {id}");
        self.w
            .statics
            .object(&key, lean.clone(), size, align, readonly);
        let term = format!("Statics.{lean}");
        self.init_at(&term, 0, &e.ty, init);
        Lv::Mem(term, 0)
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
