//! Expressions: each C expression becomes the statements that compute it,
//! in source order, and one Lean term for its value.
//!
//! Every operation that can fail or touches memory gets a line of its own,
//! so the order of effects is the order of the lines. Terms returned here
//! are atomic: a name, or something in parentheses.

use crate::emit::func::{FnEmitter, VarInfo};
use crate::emit::names::{self, Sig, float_ty, int_ns, int_ty};
use crate::emit::order::var_key;
use crate::emit::world::{ATOMIC, SIGNED_ZERO, Target};
use crate::ir::{BinOp, CastKind, Expr, ExprKind, LogicalOp, UnaryOp, VarRef};
use crate::types::{FloatKind, FnType, IntType, QualType, RecordKind, TagName, Type};

mod bits;
mod call;
mod fold;
mod init;
mod loose;
pub(crate) mod recheck;

/// The term of a null pointer constant.
const NULL: &str = "Ptr.null";

/// A C type as the emitter treats it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum K {
    Void,
    Bool,
    Int(IntType),
    Float(FloatKind),
    Ptr,
    Agg,
    Bad,
}

pub(crate) enum Lv {
    Temp(String),
    /// An address term and a constant offset still to be added to it.
    Mem(String, u64),
    /// The same, for an object known to be aligned only to `align`, less
    /// than its type asks: a member of a packed record.
    Loose {
        ptr: String,
        off: u64,
        align: u64,
    },
    /// A bit-field: `width` bits starting `shift` bits into the byte at
    /// the address term plus the offset.
    Bits {
        ptr: String,
        off: u64,
        shift: u64,
        width: u64,
    },
}

impl FnEmitter<'_> {
    pub(crate) fn kind(&mut self, t: &QualType) -> K {
        match &t.ty {
            Type::Void => K::Void,
            Type::Bool { .. } => K::Bool,
            Type::Int(i) => K::Int(*i),
            Type::Float { kind, .. } => K::Float(*kind),
            Type::Pointer(_) => K::Ptr,
            Type::Array { .. } | Type::Record { .. } => K::Agg,
            Type::Enum(n) => {
                if let Some(Ok(i)) = self.u.tu.enums.get(n).map(|e| e.underlying.clone()) {
                    K::Int(i)
                } else {
                    self.refuse(format!("enum {n} without a known integer type"));
                    K::Bad
                }
            }
            Type::Atomic(inner) => {
                self.res.assumptions.insert(ATOMIC.to_owned());
                self.kind(inner)
            }
            Type::Function(_) | Type::Unsupported { .. } => {
                self.refuse(format!("type {t} has no Lean counterpart"));
                K::Bad
            }
        }
    }

    pub(crate) fn lty(&mut self, t: &QualType) -> String {
        match self.kind(t) {
            K::Void | K::Bad => "Unit".into(),
            K::Bool => "Bool".into(),
            K::Int(i) => int_ty(i),
            K::Float(k) => float_ty(k).into(),
            K::Ptr => "Ptr".into(),
            K::Agg => "Agg".into(),
        }
    }

    pub(crate) fn size_align(&mut self, t: &QualType) -> Option<(u64, u64)> {
        let t = match &t.ty {
            Type::Enum(_) => match self.kind(t) {
                K::Int(i) => QualType::plain(Type::Int(i)),
                _ => return None,
            },
            _ => t.clone(),
        };
        match self.u.lay.size_align(&t) {
            Ok(x) => Some(x),
            Err(e) => {
                self.refuse(format!("layout: {e}"));
                None
            }
        }
    }

    /// Size of the type a pointer or array type refers to; `void` counts
    /// as one byte, the GNU rule the build relies on.
    fn elem_size(&mut self, t: &QualType) -> u64 {
        match &t.ty {
            Type::Pointer(p) if matches!(p.ty, Type::Void) => 1,
            Type::Pointer(p) | Type::Array { elem: p, .. } => self.size_align(p).map_or(1, |x| x.0),
            _ => {
                self.refuse("pointer arithmetic on a non-pointer");
                1
            }
        }
    }

    pub(crate) fn lit(&mut self, v: i128, i: IntType) -> String {
        let (lo, hi) = if i.signed {
            (
                -(1i128 << (i.bits - 1).min(126)),
                (1i128 << (i.bits - 1).min(126)) - 1,
            )
        } else {
            (
                0,
                if i.bits >= 127 {
                    i128::MAX
                } else {
                    (1i128 << i.bits) - 1
                },
            )
        };
        if v < lo || v > hi {
            return self.refuse(format!("constant {v} outside its type"));
        }
        if v >= 0 {
            format!("({v} : {})", int_ty(i))
        } else {
            format!("(SInt.ofInt {} ({v}))", i.bits)
        }
    }

    fn at(&mut self, ptr: &str, off: u64) -> String {
        if off == 0 {
            ptr.to_owned()
        } else {
            self.bind("Ptr", &format!("Ptr.add {ptr} 1 {off}"))
        }
    }

    fn addr(&mut self, lv: Lv) -> String {
        match lv {
            Lv::Mem(p, off) | Lv::Loose { ptr: p, off, .. } => self.at(&p, off),
            Lv::Temp(_) => self.refuse("address of a variable held as a value (Achates bug)"),
            Lv::Bits { .. } => self.refuse("address of a bit-field"),
        }
    }

    fn load(&mut self, lv: Lv, t: &QualType) -> String {
        let ptr = match lv {
            Lv::Temp(name) => return name,
            Lv::Mem(p, off) => self.at(&p, off),
            Lv::Loose { ptr, off, align } => return self.load_loose(&ptr, off, align, t),
            Lv::Bits { .. } => return self.load_bits(lv, t),
        };
        let ty = self.lty(t);
        match self.kind(t) {
            K::Agg => match self.size_align(t) {
                Some((s, a)) => self.bind("Agg", &format!("Mem.loadAgg {ptr} {s} {a}")),
                None => "default".into(),
            },
            K::Void | K::Bad => self.refuse("load of a value without a type"),
            _ => self.bind(&ty, &format!("Mem.load {ty} {ptr}")),
        }
    }

    pub(crate) fn store_to(&mut self, ptr: &str, off: u64, t: &QualType, v: &str) {
        let p = self.at(ptr, off);
        match self.kind(t) {
            K::Agg => {
                if let Some((_, a)) = self.size_align(t) {
                    self.line(format!("Mem.storeAgg {p} {v} {a}"));
                }
            }
            K::Void | K::Bad => {
                self.refuse("store of a value without a type");
            }
            _ => self.line(format!("Mem.store {p} {v}")),
        }
    }

    /// Stores `v` and gives the value the object then holds, which is the
    /// value of an assignment expression.
    fn store_lv(&mut self, lv: Lv, t: &QualType, v: &str) -> String {
        match lv {
            Lv::Temp(name) => {
                self.line(format!("{name} := {v}"));
                name
            }
            Lv::Mem(p, off) => {
                self.store_to(&p, off, t, v);
                v.to_owned()
            }
            Lv::Loose { ptr, off, align } => {
                self.store_loose(&ptr, off, align, t, v);
                v.to_owned()
            }
            Lv::Bits { .. } => self.store_bits(lv, t, v),
        }
    }

    fn record_of(&mut self, t: &QualType) -> Option<(RecordKind, TagName)> {
        match &t.ty {
            Type::Record { kind, name } => Some((*kind, name.clone())),
            Type::Atomic(inner) => self.record_of(inner),
            _ => {
                self.refuse(format!("member access on {t}"));
                None
            }
        }
    }

    fn var_lv(&mut self, v: &VarRef) -> Lv {
        if let Some(info) = var_key(v).and_then(|k| self.vars.get(&k)) {
            return match info {
                VarInfo::Temp(n) => Lv::Temp(n.clone()),
                VarInfo::Mem(p) => Lv::Mem(p.clone(), 0),
            };
        }
        let term = match v {
            VarRef::Local { id, .. } => self
                .statics
                .get(id)
                .cloned()
                .ok_or_else(|| "local without storage".to_owned()),
            VarRef::Global { name } => self.global_term(name),
            VarRef::Param { name, .. } => Err(format!("parameter `{name}` without storage")),
        };
        match term {
            Ok(t) => Lv::Mem(t, 0),
            Err(e) => Lv::Mem(self.refuse(e), 0),
        }
    }

    fn index_lv(&mut self, e: &Expr, lhs: &Expr, rhs: &Expr) -> Lv {
        let (p, i) = if self.kind(&lhs.ty) == K::Ptr {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        let pt = self.rv(p);
        let it = self.rv(i);
        let n = self.int_value(&it, &i.ty);
        let size = self.size_align(&e.ty).map_or(1, |x| x.0);
        Lv::Mem(self.bind("Ptr", &format!("Ptr.add {pt} {size} {n}")), 0)
    }

    pub(crate) fn lv(&mut self, e: &Expr) -> Lv {
        match &e.kind {
            ExprKind::Var(v) => self.var_lv(v),
            ExprKind::Member { base, field, arrow } => self.member_of(e, base, field, *arrow),
            ExprKind::Index { lhs, rhs } => self.index_lv(e, lhs, rhs),
            ExprKind::Unary {
                op: UnaryOp::Deref,
                operand,
            } => Lv::Mem(self.rv(operand), 0),
            ExprKind::Unary {
                op: UnaryOp::Extension,
                operand,
            }
            | ExprKind::Cast {
                kind: CastKind::NoOp,
                operand,
                ..
            } => self.lv(operand),
            ExprKind::StringLit(bytes) => {
                let size = self.size_align(&e.ty).map_or(0, |x| x.0);
                Lv::Mem(self.w.statics.string(bytes, size), 0)
            }
            ExprKind::Predefined { value, .. } => self.lv(value),
            ExprKind::CompoundLiteral(init) => self.compound_literal(e, init),
            _ => Lv::Mem(
                self.refuse("expression used as an object that Achates does not treat as one"),
                0,
            ),
        }
    }

    fn compound_literal(&mut self, e: &Expr, init: &Expr) -> Lv {
        if self.in_static {
            return self.static_literal(e, init);
        }
        let name = self.fresh("cl");
        if let Some((size, align)) = self.size_align(&e.ty) {
            self.frame_objs.push((name.clone(), size, align));
            self.line(format!("Mem.undefine {name} {size}"));
        }
        self.init_at(&name, 0, &e.ty, init);
        Lv::Mem(name, 0)
    }

    fn int_value(&mut self, term: &str, t: &QualType) -> String {
        match self.kind(t) {
            K::Int(i) => format!("({}.toInt {term})", int_ns(i)),
            _ => self.refuse("integer expected"),
        }
    }

    fn of_bool(&mut self, c: &str, t: &QualType) -> String {
        match self.kind(t) {
            K::Int(i) => format!("({}.ofBool {} {c})", int_ns(i), i.bits),
            K::Bool => c.to_owned(),
            _ => self.refuse("truth value of a non-integer type"),
        }
    }

    fn float_op(&mut self) {
        for f in &self.u.float_flags {
            if f == "-fno-signed-zeros" {
                self.res.assumptions.insert(SIGNED_ZERO.to_owned());
            } else {
                let r = format!("floating-point arithmetic compiled with {f}");
                if !self.res.reasons.contains(&r) {
                    self.res.reasons.push(r);
                }
            }
        }
    }

    /// Converts between scalar types the way the C conversion does.
    pub(crate) fn convert(&mut self, val: &str, from: &QualType, to: &QualType) -> String {
        let (src, dst) = (self.kind(from), self.kind(to));
        match (src, dst) {
            _ if src == dst => val.to_owned(),
            (K::Int(x), K::Int(y)) => {
                format!(
                    "({}.to{} {} {val})",
                    int_ns(x),
                    if y.signed { 'S' } else { 'U' },
                    y.bits
                )
            }
            (K::Bool, K::Int(y)) => format!("({}.ofBool {} {val})", int_ns(y), y.bits),
            (K::Int(_) | K::Float(_), K::Bool) => format!("({val} != 0)"),
            (K::Ptr, K::Bool) => format!("({val} != Ptr.null)"),
            (K::Int(x), K::Float(k)) => {
                let conv = if x.signed { "ofS" } else { "ofU" };
                self.bind(float_ty(k), &format!("{}.{conv} {val}", float_ty(k)))
            }
            (K::Float(k), K::Int(y)) => {
                let conv = if y.signed { "toS" } else { "toU" };
                self.bind(
                    &int_ty(y),
                    &format!("{}.{conv} {} {val}", float_ty(k), y.bits),
                )
            }
            (K::Float(FloatKind::Float), K::Float(FloatKind::Double)) => {
                format!("(Float32.toFloat {val})")
            }
            (K::Float(FloatKind::Double), K::Float(FloatKind::Float)) => {
                format!("(Float.toFloat32 {val})")
            }
            (K::Bool, K::Float(k)) => format!("(if {val} then (1 : {}) else 0)", float_ty(k)),
            _ => self.refuse(format!("conversion from {from} to {to}")),
        }
    }

    fn cast(&mut self, e: &Expr, kind: CastKind, operand: &Expr) -> String {
        match kind {
            CastKind::LValueToRValue => {
                let l = self.lv(operand);
                self.load(l, &e.ty)
            }
            CastKind::NoOp | CastKind::NonAtomicToAtomic | CastKind::AtomicToNonAtomic => {
                self.rv(operand)
            }
            CastKind::BitCast => {
                if self.kind(&operand.ty) != K::Ptr || self.kind(&e.ty) != K::Ptr {
                    return self.refuse("bit cast between non-pointer types");
                }
                self.rv(operand)
            }
            CastKind::IntegralCast
            | CastKind::IntegralToBoolean
            | CastKind::IntegralToFloating
            | CastKind::FloatingToIntegral
            | CastKind::FloatingToBoolean
            | CastKind::FloatingCast
            | CastKind::PointerToBoolean => {
                let v = self.rv(operand);
                self.convert(&v, &operand.ty, &e.ty)
            }
            CastKind::IntegralToPointer => {
                let v = self.rv(operand);
                match self.kind(&operand.ty) {
                    K::Int(i) => format!("(Ptr.ofNat (UInt.toNat ({}.toU 64 {v})))", int_ns(i)),
                    _ => self.refuse("non-integer converted to a pointer"),
                }
            }
            CastKind::PointerToIntegral => {
                let v = self.rv(operand);
                let n = self.bind("Nat", &format!("Ptr.toNat {v}"));
                match self.kind(&e.ty) {
                    K::Int(i) if i.signed => format!("(SInt.ofInt {} {n})", i.bits),
                    K::Int(i) => format!("(UInt.ofNat {} {n})", i.bits),
                    _ => self.refuse("pointer converted to a non-integer"),
                }
            }
            CastKind::NullToPointer => {
                self.effect(operand);
                NULL.into()
            }
            CastKind::ArrayToPointerDecay => {
                let l = self.lv(operand);
                self.addr(l)
            }
            CastKind::FunctionToPointerDecay | CastKind::BuiltinFnToFnPtr => self.fn_value(operand),
            CastKind::ToVoid => {
                self.effect(operand);
                "()".into()
            }
        }
    }

    /// The address of a function: a pointer that carries the function's key.
    fn fn_value(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Func {
                name,
                builtin: false,
            } => {
                let id = self
                    .u
                    .fn_key(self.w, name)
                    .cloned()
                    .unwrap_or_else(|| name.clone());
                let sig = match &e.ty.ty {
                    Type::Function(ft) => {
                        self.w
                            .addressed_types
                            .entry(id.clone())
                            .or_insert_with(|| (**ft).clone());
                        self.sig_of(ft)
                    }
                    _ => None,
                };
                self.w.addressed.entry(id.clone()).or_insert(sig);
                format!("(Ptr.fn \"{id}\")")
            }
            ExprKind::Unary {
                op: UnaryOp::Deref | UnaryOp::Extension,
                operand,
            } => self.rv(operand),
            _ => self.refuse("function designator Achates does not recognise"),
        }
    }

    pub(crate) fn sig_of(&mut self, ft: &FnType) -> Option<Sig> {
        if !ft.prototyped {
            self.refuse("call through a function type without a prototype");
            return None;
        }
        let params = ft.params.iter().map(|p| self.lty(p)).collect();
        let ret = self.lty(&ft.ret);
        Some(Sig {
            params,
            variadic: ft.variadic,
            ret,
        })
    }

    fn arith(&mut self, op: BinOp, t: &QualType, lhs: &str, rhs: &str, bt: &QualType) -> String {
        let name = match op {
            BinOp::Add => "add",
            BinOp::Sub => "sub",
            BinOp::Mul => "mul",
            BinOp::Div => "div",
            BinOp::Rem => "rem",
            BinOp::Shl => "shl",
            BinOp::Shr => "shr",
            BinOp::BitAnd => "band",
            BinOp::BitOr => "bor",
            BinOp::BitXor => "bxor",
            _ => return self.refuse("comparison where arithmetic was expected"),
        };
        let sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            _ => "/",
        };
        match self.kind(t) {
            K::Int(i) => {
                let ns = int_ns(i);
                let ty = int_ty(i);
                match op {
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                        format!("({ns}.{name} {lhs} {rhs})")
                    }
                    BinOp::Shl | BinOp::Shr => {
                        let n = self.int_value(rhs, bt);
                        self.bind(&ty, &format!("{ns}.{name} {lhs} {n}"))
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul if !i.signed => {
                        format!("({lhs} {sym} {rhs})")
                    }
                    _ => self.bind(&ty, &format!("{ns}.{name} {lhs} {rhs}")),
                }
            }
            K::Float(_) if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) => {
                self.float_op();
                format!("({lhs} {sym} {rhs})")
            }
            _ => self.refuse(format!("operator on {t}")),
        }
    }

    fn compare(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let a = self.rv(lhs);
        let b = self.rv(rhs);
        let (sym, name) = match op {
            BinOp::Lt => ("<", "lt"),
            BinOp::Gt => (">", "gt"),
            BinOp::Le => ("≤", "le"),
            BinOp::Ge => ("≥", "ge"),
            BinOp::Eq => ("==", "eq"),
            _ => ("!=", "ne"),
        };
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        match (self.kind(&lhs.ty), self.kind(&rhs.ty)) {
            (K::Ptr, K::Ptr) => self.compare_pointers(op, name, &a, &b),
            (x, y) if x == y && matches!(x, K::Int(_) | K::Float(_) | K::Bool) => {
                if equality {
                    format!("({a} {sym} {b})")
                } else {
                    format!("(decide ({a} {sym} {b}))")
                }
            }
            _ => self.refuse("comparison of operands of different types"),
        }
    }

    /// The comparison `name` (`lt`, `eq`, ...) of the pointers `a` and `b`.
    fn compare_pointers(&mut self, op: BinOp, name: &str, a: &str, b: &str) -> String {
        let equality = matches!(op, BinOp::Eq | BinOp::Ne);
        // Equality with a null pointer constant never reaches the case the
        // layout decides (`Ptr.eq_null`, `Ptr.null_eq`).
        if equality && (a == NULL || b == NULL) {
            let other = if a == NULL { b } else { a };
            let t = self.bind("Bool", &format!("Ptr.isNull {other}"));
            return if op == BinOp::Eq {
                t
            } else {
                format!("(!{t})")
            };
        }
        if equality {
            self.res.adjacency = true;
        }
        self.bind("Bool", &format!("Ptr.{name} {a} {b}"))
    }

    fn pointer_arith(&mut self, e: &Expr, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        let (lk, rk) = (self.kind(&lhs.ty), self.kind(&rhs.ty));
        let lv = self.rv(lhs);
        let rv = self.rv(rhs);
        match (op, lk, rk) {
            (BinOp::Sub, K::Ptr, K::Ptr) => {
                let size = self.elem_size(&lhs.ty);
                let d = self.bind("I64", &format!("Ptr.diff {lv} {rv} {size}"));
                let long = QualType::plain(Type::Int(IntType {
                    kind: crate::types::IntKind::Long,
                    bits: 64,
                    signed: true,
                }));
                self.convert(&d, &long, &e.ty)
            }
            (BinOp::Add | BinOp::Sub, K::Ptr, K::Int(_)) => {
                let size = self.elem_size(&lhs.ty);
                let n = self.int_value(&rv, &rhs.ty);
                let func = if op == BinOp::Add { "add" } else { "sub" };
                self.bind("Ptr", &format!("Ptr.{func} {lv} {size} {n}"))
            }
            (BinOp::Add, K::Int(_), K::Ptr) => {
                let size = self.elem_size(&rhs.ty);
                let n = self.int_value(&lv, &lhs.ty);
                self.bind("Ptr", &format!("Ptr.add {rv} {size} {n}"))
            }
            _ => self.refuse("pointer arithmetic Achates does not recognise"),
        }
    }

    fn binary(&mut self, e: &Expr, op: BinOp, lhs: &Expr, rhs: &Expr) -> String {
        if matches!(
            op,
            BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne
        ) {
            let c = self.compare(op, lhs, rhs);
            return self.of_bool(&c, &e.ty);
        }
        if self.kind(&lhs.ty) == K::Ptr || self.kind(&rhs.ty) == K::Ptr {
            return self.pointer_arith(e, op, lhs, rhs);
        }
        let a = self.rv(lhs);
        let b = self.rv(rhs);
        self.arith(op, &e.ty, &a, &b, &rhs.ty)
    }

    /// Runs `f` with its statements collected apart, `deeper` levels in.
    fn capture<R>(&mut self, deeper: usize, f: impl FnOnce(&mut Self) -> R) -> (R, Vec<String>) {
        let saved = std::mem::take(&mut self.out);
        self.ind += deeper;
        let r = f(self);
        self.ind -= deeper;
        (r, std::mem::replace(&mut self.out, saved))
    }

    /// The truth of `e` when it is an integer constant in a static
    /// initialiser, where the branch it decides is taken at compile time:
    /// mpv's option macros check types with `0 && (...)`, which must not
    /// leave a branch in `Statics.init`.
    fn static_truth(&self, e: &Expr) -> Option<bool> {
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

    fn logical(&mut self, op: LogicalOp, lhs: &Expr, rhs: &Expr) -> String {
        let and = op == LogicalOp::And;
        match self.static_truth(lhs) {
            Some(decides) if decides != and => return decides.to_string(),
            Some(_) => return self.cond(rhs),
            None => {}
        }
        let a = self.cond(lhs);
        let (b, lines) = self.capture(1, |s| s.cond(rhs));
        if lines.is_empty() {
            return format!("({a} {} {b})", if and { "&&" } else { "||" });
        }
        let t = self.fresh("t");
        self.line(format!("let mut {t} : Bool := {}", !and));
        self.line(format!("if {}{a} then", if and { "" } else { "!" }));
        self.out.extend(lines);
        self.line(format!("  {t} := {b}"));
        t
    }

    fn conditional(&mut self, e: &Expr, cond: &Expr, then: &Expr, els: &Expr) -> String {
        if let Some(yes) = self.static_truth(cond) {
            return self.rv(if yes { then } else { els });
        }
        let c = self.cond(cond);
        let (yes, la) = self.capture(1, |s| s.rv(then));
        let (no, lb) = self.capture(1, |s| s.rv(els));
        let void = self.kind(&e.ty) == K::Void;
        if la.is_empty() && lb.is_empty() && !void {
            return format!("(if {c} then {yes} else {no})");
        }
        let ty = self.lty(&e.ty);
        let t = self.fresh("t");
        self.line(format!("let mut {t} : {ty} := default"));
        self.line(format!("if {c} then"));
        self.out.extend(la);
        self.line(format!("  {t} := {yes}"));
        self.line("else");
        self.out.extend(lb);
        self.line(format!("  {t} := {no}"));
        t
    }

    /// The value `old ± 1` as `++` and `--` compute it: in `int` for
    /// narrower types, since the operand is promoted first.
    fn step(&mut self, old: &str, t: &QualType, up: bool) -> String {
        let f = if up { "add" } else { "sub" };
        match self.kind(t) {
            K::Int(i) if i.bits < self.u.tu.target.int_bits => {
                let int = QualType::plain(Type::Int(IntType {
                    kind: crate::types::IntKind::Int,
                    bits: self.u.tu.target.int_bits,
                    signed: true,
                }));
                let wide = self.convert(old, t, &int);
                let ty = self.lty(&int);
                let sum = self.bind(&ty, &format!("SInt.{f} {wide} 1"));
                self.convert(&sum, &int, t)
            }
            K::Int(i) if i.signed => self.bind(&int_ty(i), &format!("SInt.{f} {old} 1")),
            K::Int(_) => format!("({old} {} 1)", if up { '+' } else { '-' }),
            K::Float(_) => {
                self.float_op();
                format!("({old} {} 1)", if up { '+' } else { '-' })
            }
            K::Ptr => {
                let size = self.elem_size(t);
                self.bind("Ptr", &format!("Ptr.{f} {old} {size} 1"))
            }
            _ => self.refuse(format!("increment of {t}")),
        }
    }

    fn incdec(&mut self, op: UnaryOp, operand: &Expr) -> String {
        let up = matches!(op, UnaryOp::PreInc | UnaryOp::PostInc);
        let post = matches!(op, UnaryOp::PostInc | UnaryOp::PostDec);
        let target = self.place(operand);
        let cur = self.load(target.clone_lv(), &operand.ty);
        let ty = self.lty(&operand.ty);
        // A variable held as a value is about to change under this name.
        let old = if post && matches!(target, Lv::Temp(_)) {
            let t = self.fresh("t");
            self.line(format!("let {t} : {ty} := {cur}"));
            t
        } else {
            cur
        };
        let new = self.step(&old, &operand.ty, up);
        let new = self.named(&new, &ty);
        let held = self.store_lv(target, &operand.ty, &new);
        if post { old } else { held }
    }

    /// An lvalue with its address computed, so it can be used twice.
    fn place(&mut self, e: &Expr) -> Lv {
        match self.lv(e) {
            Lv::Mem(p, off) => Lv::Mem(self.at(&p, off), 0),
            Lv::Loose { ptr, off, align } => Lv::Loose {
                ptr: self.at(&ptr, off),
                off: 0,
                align,
            },
            Lv::Bits {
                ptr,
                off,
                shift,
                width,
            } => Lv::Bits {
                ptr: self.at(&ptr, off),
                off: 0,
                shift,
                width,
            },
            t @ Lv::Temp(_) => t,
        }
    }

    /// Gives a compound term a name, so that later lines see one value.
    fn named(&mut self, term: &str, ty: &str) -> String {
        if term.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return term.to_owned();
        }
        let t = self.fresh("t");
        self.line(format!("let {t} : {ty} := {term}"));
        t
    }

    fn assign(&mut self, lhs: &Expr, rhs: &Expr) -> String {
        let target = self.place(lhs);
        let v = self.rv(rhs);
        let ty = self.lty(&lhs.ty);
        let v = self.named(&v, &ty);
        self.store_lv(target, &lhs.ty, &v)
    }

    fn compound_assign(&mut self, e: &Expr) -> String {
        let ExprKind::CompoundAssign {
            op,
            lhs,
            rhs,
            compute_lhs,
            compute_result,
        } = &e.kind
        else {
            return self.refuse("not a compound assignment");
        };
        let target = self.place(lhs);
        let old = self.load(target.clone_lv(), &lhs.ty);
        let r = self.rv(rhs);
        let new = if self.kind(&lhs.ty) == K::Ptr {
            let size = self.elem_size(&lhs.ty);
            let n = self.int_value(&r, &rhs.ty);
            let f = if *op == BinOp::Add { "add" } else { "sub" };
            if !matches!(op, BinOp::Add | BinOp::Sub) {
                self.refuse("compound assignment to a pointer other than += and -=");
            }
            self.bind("Ptr", &format!("Ptr.{f} {old} {size} {n}"))
        } else {
            let a = self.convert(&old, &lhs.ty, compute_lhs);
            let v = self.arith(*op, compute_result, &a, &r, &rhs.ty);
            self.convert(&v, compute_result, &lhs.ty)
        };
        let ty = self.lty(&lhs.ty);
        let new = self.named(&new, &ty);
        self.store_lv(target, &lhs.ty, &new)
    }

    fn unary(&mut self, e: &Expr, op: UnaryOp, operand: &Expr) -> String {
        match op {
            UnaryOp::Plus | UnaryOp::Extension => self.rv(operand),
            UnaryOp::Minus => {
                if let (ExprKind::IntLit(v), K::Int(i)) = (&operand.kind, self.kind(&e.ty))
                    && i.signed
                    && let Ok(v) = i128::try_from(*v)
                {
                    return self.lit(-v, i);
                }
                let a = self.rv(operand);
                match self.kind(&e.ty) {
                    K::Int(i) if i.signed => self.bind(&int_ty(i), &format!("SInt.neg {a}")),
                    K::Int(_) => format!("(UInt.neg {a})"),
                    K::Float(_) => format!("(-{a})"),
                    _ => self.refuse("negation of a non-arithmetic value"),
                }
            }
            UnaryOp::BitNot => {
                let a = self.rv(operand);
                match self.kind(&e.ty) {
                    K::Int(i) => format!("({}.bnot {a})", int_ns(i)),
                    _ => self.refuse("`~` on a non-integer"),
                }
            }
            UnaryOp::Not => {
                let c = self.cond(operand);
                self.of_bool(&format!("(!{c})"), &e.ty)
            }
            UnaryOp::AddrOf => {
                if matches!(operand.kind, ExprKind::Func { .. }) {
                    return self.fn_value(operand);
                }
                let l = self.lv(operand);
                self.addr(l)
            }
            UnaryOp::Deref => self.refuse("dereference used as a value without a load"),
            UnaryOp::PreInc | UnaryOp::PreDec | UnaryOp::PostInc | UnaryOp::PostDec => {
                self.incdec(op, operand)
            }
        }
    }

    fn member_value(&mut self, e: &Expr, base: &Expr, field: &str) -> String {
        let a = self.rv(base);
        let off = self.field_offset(&base.ty, field, &e.ty);
        let ty = self.lty(&e.ty);
        match self.kind(&e.ty) {
            K::Agg => {
                let size = self.size_align(&e.ty).map_or(0, |x| x.0);
                format!("(Agg.sub {a} {off} {size})")
            }
            _ => self.bind(&ty, &format!("Agg.get {ty} {a} {off}")),
        }
    }

    fn atomic(&mut self, op: &str, operands: &[Expr]) -> String {
        self.res.assumptions.insert(ATOMIC.to_owned());
        let pointee = operands.first().and_then(|p| match &p.ty.ty {
            Type::Pointer(t) => Some((**t).clone()),
            _ => None,
        });
        let (Some(p), Some(t)) = (operands.first(), pointee) else {
            return self.refuse(format!("atomic operation {op}"));
        };
        let ptr = self.rv(p);
        match (op, operands.get(2)) {
            ("__c11_atomic_load", None) => self.load(Lv::Mem(ptr, 0), &t),
            ("__c11_atomic_store", Some(v)) => {
                let v = self.rv(v);
                self.store_to(&ptr, 0, &t, &v);
                "()".into()
            }
            _ => self.refuse(format!("atomic operation {op}")),
        }
    }

    fn float_lit(&mut self, e: &Expr, text: &str, bits: u64) -> String {
        match self.kind(&e.ty) {
            K::Float(FloatKind::Double) => format!("(Float.ofBits 0x{bits:016x})"),
            // Parsed again at single precision: rounding the double would round twice.
            K::Float(FloatKind::Float) => text.parse::<f32>().map_or_else(
                |_| self.refuse(format!("float literal `{text}`")),
                |f| format!("(Float32.ofBits 0x{:08x})", f.to_bits()),
            ),
            _ => self.refuse("floating literal of a non-floating type"),
        }
    }

    pub(crate) fn int_const(&mut self, e: &Expr, v: i128) -> String {
        match self.kind(&e.ty) {
            K::Int(i) => self.lit(v, i),
            _ => self.refuse(format!("integer constant of type {}", e.ty)),
        }
    }

    /// clang prints a character constant as the unsigned reading of its
    /// bits, so `'\xff'`, an `int` of value -1, arrives as 4294967295.
    fn char_const(&mut self, e: &Expr, v: i128) -> String {
        match self.kind(&e.ty) {
            K::Int(i)
                if i.signed
                    && i.bits < 127
                    && v >= (1i128 << (i.bits - 1))
                    && v < (1i128 << i.bits) =>
            {
                self.lit(v - (1i128 << i.bits), i)
            }
            _ => self.int_const(e, v),
        }
    }

    /// The value of `e`, after emitting whatever computes it.
    pub(crate) fn rv(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::IntLit(v) => match i128::try_from(*v) {
                Ok(v) => self.int_const(e, v),
                Err(_) => self.refuse("integer literal too large"),
            },
            ExprKind::CharLit(v) => self.char_const(e, i128::from(*v)),
            ExprKind::EnumConst { value, .. } => self.int_const(e, *value),
            ExprKind::TypeTrait { value, .. } => self.int_const(e, i128::from(*value)),
            ExprKind::FloatLit { text, bits } => self.float_lit(e, text, *bits),
            ExprKind::Unary { op, operand } => self.unary(e, *op, operand),
            ExprKind::Binary { op, lhs, rhs } => {
                let before = self.read_before(e);
                let v = self.binary(e, *op, lhs, rhs);
                self.read_after(before);
                v
            }
            ExprKind::Logical { op, lhs, rhs } => {
                let c = self.logical(*op, lhs, rhs);
                self.of_bool(&c, &e.ty)
            }
            ExprKind::Comma { lhs, rhs } => {
                self.effect(lhs);
                self.rv(rhs)
            }
            ExprKind::Assign { lhs, rhs } => self.assign(lhs, rhs),
            ExprKind::CompoundAssign { .. } => self.compound_assign(e),
            ExprKind::Cond { cond, then, els } => self.conditional(e, cond, then, els),
            ExprKind::Call {
                callee,
                args,
                direct,
            } => self.call(e, callee, args, direct.as_deref()),
            ExprKind::Member {
                base,
                field,
                arrow: false,
            } if !e.lvalue => self.member_value(e, base, field),
            ExprKind::Cast { kind, operand, .. } => self.cast(e, *kind, operand),
            ExprKind::Atomic { op, operands } => self.atomic(op, operands),
            ExprKind::VaArg(list) => self.va_arg(&e.ty, list),
            ExprKind::Unsupported(u) => self.refuse(format!("{}: {}", u.clang_kind, u.reason)),
            ExprKind::CompoundLiteral(_)
            | ExprKind::InitList { .. }
            | ExprKind::ImplicitValueInit => self.refuse("initialiser used as a value"),
            _ => self.refuse("object used as a value without a load"),
        }
    }

    /// The truth of `e` as a Lean `Bool`.
    pub(crate) fn cond(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::Binary { op, lhs, rhs }
                if matches!(
                    op,
                    BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne
                ) =>
            {
                let before = self.read_before(e);
                let c = self.compare(*op, lhs, rhs);
                self.read_after(before);
                c
            }
            ExprKind::Logical { op, lhs, rhs } => self.logical(*op, lhs, rhs),
            ExprKind::Unary {
                op: UnaryOp::Not,
                operand,
            } => {
                let c = self.cond(operand);
                format!("(!{c})")
            }
            _ => {
                let v = self.rv(e);
                match self.kind(&e.ty) {
                    K::Bool => v,
                    K::Int(_) | K::Float(_) => format!("({v} != 0)"),
                    K::Ptr => format!("({v} != Ptr.null)"),
                    _ => self.refuse("condition that is not a scalar"),
                }
            }
        }
    }

    /// Evaluates `e` for its effects.
    pub(crate) fn effect(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Comma { lhs, rhs } => {
                self.effect(lhs);
                self.effect(rhs);
            }
            ExprKind::Cast {
                kind: CastKind::ToVoid,
                operand,
                ..
            } => self.effect(operand),
            _ => {
                self.rv(e);
            }
        }
    }
}

impl Lv {
    fn clone_lv(&self) -> Self {
        match self {
            Self::Temp(n) => Self::Temp(n.clone()),
            Self::Mem(p, o) => Self::Mem(p.clone(), *o),
            Self::Loose { ptr, off, align } => Self::Loose {
                ptr: ptr.clone(),
                off: *off,
                align: *align,
            },
            Self::Bits {
                ptr,
                off,
                shift,
                width,
            } => Self::Bits {
                ptr: ptr.clone(),
                off: *off,
                shift: *shift,
                width: *width,
            },
        }
    }
}

/// The rank of an integer type as `va_arg` compares it: its C name without
/// `signed` or `unsigned`.
pub(crate) const fn va_rank(i: IntType) -> &'static str {
    use crate::types::IntKind as I;
    match i.kind {
        I::Char | I::SChar | I::UChar => "char",
        I::Short | I::UShort => "short",
        I::Int | I::UInt => "int",
        I::Long | I::ULong => "long",
        I::LongLong | I::ULongLong => "long long",
        I::Int128 | I::UInt128 => "__int128",
    }
}

/// A type's C spelling as `va_arg` compares pointee types. Types whose
/// compatibility the spelling does not decide (enums, arrays, functions,
/// anonymous records) are marked with a leading `?`, which the runtime
/// reports as unsupported unless the two spellings are equal.
pub(crate) fn va_spelling(t: &QualType) -> String {
    let mut open = false;
    crate::types::walk(t, &mut |q| {
        open |= matches!(
            q.ty,
            Type::Enum(_)
                | Type::Array { .. }
                | Type::Function(_)
                | Type::Unsupported { .. }
                | Type::Record {
                    name: TagName::Anon(_) | TagName::Typedef(_),
                    ..
                }
        );
    });
    match crate::types::to_c(t) {
        Some(s) if !open => s,
        _ => format!("?{t}"),
    }
}

/// A `va_list` as a function parameter or argument: a pointer to the one
/// `struct __va_list_tag` of the caller's object.
pub(crate) fn is_va_list_ptr(t: &QualType) -> bool {
    matches!(&t.ty, Type::Pointer(p) if is_va_tag(p))
}

pub(crate) fn is_va_tag(t: &QualType) -> bool {
    matches!(&t.ty, Type::Record { kind: RecordKind::Struct, name: TagName::Tag(n) } if n == "__va_list_tag")
}
