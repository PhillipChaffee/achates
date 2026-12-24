//! Calls: direct, through a pointer, to builtins, and the reading of
//! variable arguments.

use std::fmt::Write as _;

use crate::emit::destructors;
use crate::emit::world::DESTRUCTOR;
use crate::types::FnType;

use super::{
    Expr, ExprKind, FloatKind, FnEmitter, K, QualType, Sig, Target, Type, is_va_list_ptr, names,
    va_rank, va_spelling,
};

/// The last arm of a call through a pointer whose C type has no class: a
/// function type the selection cannot declare.
const UNKNOWN_POINTER: &str = "unsupported \"call through a pointer to a function the selection does not know with this type\"";

/// The last arm of the function that runs a freed tree's destructor.
const UNKNOWN_DESTRUCTOR: &str =
    "unsupported \"a destructor that no function of the selection sets on such a tree\"";

impl FnEmitter<'_> {
    fn builtin(&mut self, e: &Expr, name: &str, args: &[Expr]) -> String {
        match (name, args) {
            ("__builtin_expect", [x, hint]) => {
                let (_, lines) = self.capture(0, |s| s.rv(hint));
                if !lines.is_empty() {
                    self.refuse("__builtin_expect with a hint that has effects");
                }
                self.rv(x)
            }
            ("__builtin_unreachable", []) => {
                self.line("ub \"__builtin_unreachable was reached\"");
                "()".into()
            }
            ("__builtin_isfinite" | "__builtin_isnan", [x])
                if matches!(self.kind(&x.ty), K::Float(_)) =>
            {
                let v = self.rv(x);
                let f = if name == "__builtin_isnan" {
                    "isNaN"
                } else {
                    "isFinite"
                };
                self.of_bool(&format!("({v}.{f})"), &e.ty)
            }
            ("__builtin_clz" | "__builtin_clzl" | "__builtin_clzll", [x]) => self.clz(e, x),
            ("__builtin_va_start", [list, _last]) => {
                let p = self.rv(list);
                match (self.va_args.clone(), self.va_call.clone()) {
                    (Some(a), Some(c)) => self.line(format!("VaList.start {p} {a} {c}")),
                    _ => {
                        self.refuse("va_start outside a variadic function");
                    }
                }
                "()".into()
            }
            ("__builtin_va_end", [list]) => {
                let p = self.rv(list);
                let c = self.va_call.clone().unwrap_or_default();
                self.line(format!("VaList.end {p} {c}"));
                "()".into()
            }
            ("__builtin_va_copy", [dst, src]) => {
                let d = self.rv(dst);
                let s = self.rv(src);
                let c = self.va_call.clone().unwrap_or_default();
                self.line(format!("VaList.copy {d} {s} {c}"));
                "()".into()
            }
            _ => self.refuse(format!("compiler builtin `{name}` is not modelled")),
        }
    }

    /// `__builtin_clz` and its wider forms: the number of zero bits above
    /// the highest set bit of an unsigned value, undefined for 0.
    fn clz(&mut self, e: &Expr, x: &Expr) -> String {
        let (K::Int(arg), K::Int(res)) = (self.kind(&x.ty), self.kind(&e.ty)) else {
            return self.refuse("`__builtin_clz` of a value that is not an integer");
        };
        if arg.signed {
            return self.refuse("`__builtin_clz` of a signed value");
        }
        let v = self.rv(x);
        let (at, rt, ns) = (names::int_ty(arg), names::int_ty(res), names::int_ns(res));
        let top = arg.bits - 1;
        self.bind(
            &rt,
            &format!(
                "(if {v} == (0 : {at}) then ub \"__builtin_clz of 0\" \
                 else pure ({ns}.ofInt {} ({top} - (Nat.log2 {v}.toNat : Int))))",
                res.bits
            ),
        )
    }

    /// `va_arg(list, t)`: the next variadic argument, read as `t`, which
    /// must be compatible with the argument's promoted type.
    pub(super) fn va_arg(&mut self, t: &QualType, list: &Expr) -> String {
        let list = self.rv(list);
        let ty = self.lty(t);
        match (&t.ty, self.kind(t)) {
            (_, K::Int(int)) => {
                let read = if int.signed { "argS" } else { "argU" };
                let rank = va_rank(int);
                self.bind(
                    &ty,
                    &format!("VaList.{read} {list} {} \"{rank}\"", int.bits),
                )
            }
            (Type::Bool { .. }, _) | (_, K::Float(FloatKind::Float)) => {
                // The default argument promotions never pass these types.
                let spelt = va_spelling(t);
                self.bind(
                    &ty,
                    &format!("(do let a ← VaList.next {list}; VaList.mismatch \"{spelt}\" a.1)"),
                )
            }
            (_, K::Float(FloatKind::Double)) => self.bind(&ty, &format!("VaList.argF64 {list}")),
            (Type::Pointer(pointee), _) => {
                let spelt = va_spelling(pointee);
                self.bind(&ty, &format!("VaList.argPtr {list} \"{spelt}\""))
            }
            _ => self.refuse(format!("va_arg of type {t} is not modelled")),
        }
    }

    fn var_arg(&mut self, v: &str, t: &QualType) -> String {
        match (&t.ty, self.kind(t)) {
            (_, K::Int(i)) if i.signed => format!("(VArg.sint \"{}\" {v})", va_rank(i)),
            (_, K::Int(i)) => format!("(VArg.uint \"{}\" {v})", va_rank(i)),
            (_, K::Float(FloatKind::Double)) => format!("(VArg.f64 {v})"),
            (Type::Pointer(p), K::Ptr) => format!("(VArg.ptr \"{}\" {v})", va_spelling(p)),
            (_, K::Agg) => format!("(VArg.agg \"{}\" {v})", va_spelling(t)),
            _ => self.refuse(format!("argument of type {t} passed through `...`")),
        }
    }

    /// The Lean application for a call to what `name` means here.
    fn callee_text(&mut self, name: &str, sig: &Sig) -> Option<String> {
        let (u, from) = (self.u, self.key.clone());
        let target = match u.target(self.w, name, &from) {
            Target::Emitted(meta) => Ok((
                meta.key.clone(),
                meta.module.clone(),
                meta.name.clone(),
                meta.sig.clone(),
            )),
            Target::Model(m) if m.sig == sig.arrow() => {
                self.res.models.insert(m.name.to_owned());
                self.res
                    .assumptions
                    .extend(m.assumes.iter().map(|a| (*a).to_owned()));
                return Some(m.lean.to_owned());
            }
            Target::Model(m) => Err(m.name.to_owned()),
            Target::Ext(n) => Err(n),
        };
        match target {
            Ok((key, module, fname, Ok(def))) if def == *sig => {
                self.res.callees.insert(key);
                Some(format!("{module}.{} fuel", names::ident(&fname)))
            }
            Ok((key, ..)) | Err(key) => match self.w.ext(&key, sig) {
                Ok(class) => {
                    self.res.exts.insert(key);
                    Some(format!("{class}.call"))
                }
                Err(e) => {
                    self.refuse(e);
                    None
                }
            },
        }
    }

    /// The Lean application for a call of the function whose address is
    /// `Ptr.fn "<id>"`.
    fn known_text(&mut self, id: &str, sig: &Sig) -> Option<String> {
        // A key names a selection function; anything else is a C name.
        let by_key = self
            .w
            .fns
            .get(id)
            .map(|m| (m.key.clone(), m.module.clone(), m.name.clone()));
        match by_key {
            Some((key, module, fname))
                if !self.w.refused.contains(&key) && self.w.importable(&self.key, &key) =>
            {
                self.res.callees.insert(key);
                Some(format!("{module}.{} fuel", names::ident(&fname)))
            }
            Some((key, ..)) => self.w.ext(&key, sig).ok().map(|c| {
                self.res.exts.insert(key);
                format!("{c}.call")
            }),
            None => self.callee_text(id, sig),
        }
    }

    /// The head of a `ta_free` whose argument points to a struct that may
    /// have a destructor in its tree: the runtime's `ta_free_run` with
    /// what it runs, a function of the destructor and its allocation.
    fn free_run(&mut self, name: &str, args: &[Expr]) -> Option<String> {
        if name != "ta_free" {
            return None;
        }
        let root = args.first().and_then(destructors::pointee)?;
        let known = self.w.destructors.get(root)?.clone();
        let sig = Sig {
            params: vec!["Ptr".to_owned()],
            ret: "Unit".to_owned(),
            variadic: false,
        };
        let pad = "  ".repeat(self.ind);
        let mut text = "Talloc.ta_free_run (fun d p => match d with".to_owned();
        for id in known {
            if let Some(app) = self.known_text(&id, &sig) {
                let _ = write!(text, "\n{pad}  | Ptr.fn \"{id}\" => {app} p");
            }
        }
        let _ = write!(text, "\n{pad}  | _ => {UNKNOWN_DESTRUCTOR}) ARGS");
        self.res.models.insert(name.to_owned());
        self.res.assumptions.insert(DESTRUCTOR.to_owned());
        Some(text)
    }

    fn indirect(&mut self, callee: &Expr, ft: &FnType, sig: &Sig) -> String {
        let p = self.rv(callee);
        let cands: Vec<String> = self
            .w
            .addressed
            .iter()
            .filter(|(id, s)| {
                s.as_ref() == Some(sig)
                    && self
                        .w
                        .addressed_types
                        .get(*id)
                        .is_some_and(|t| compatible(t, ft))
            })
            .map(|(id, _)| id.clone())
            .collect();
        let mut text = format!("(match {p} with");
        for id in cands {
            let app = self.known_text(&id, sig);
            if let Some(app) = app {
                let _ = write!(
                    text,
                    "\n{}  | Ptr.fn \"{id}\" => {app} ARGS",
                    "  ".repeat(self.ind)
                );
            }
        }
        let pad = "  ".repeat(self.ind);
        let other = self.pointer_class(ft, sig).map_or_else(
            || UNKNOWN_POINTER.to_owned(),
            |class| format!("{class}.call {p} ARGS"),
        );
        let _ = write!(
            text,
            "\n{pad}  | Ptr.null => ub \"call through a null pointer\"\n{pad}  | _ => {other})"
        );
        text
    }

    /// The class of the calls through a pointer of type `ft` to a function
    /// the selection does not define (a client's callback): a parameter of
    /// the definition, as an external function is, that takes the pointer
    /// and then the call's arguments. None where `ft` already names a class
    /// of another Lean type.
    fn pointer_class(&mut self, ft: &FnType, sig: &Sig) -> Option<String> {
        let key = pointer_key(ft);
        let mut with = sig.clone();
        with.params.insert(0, "Ptr".to_owned());
        let class = self.w.ext(&key, &with).ok()?;
        self.res.exts.insert(key);
        Some(class)
    }

    /// The terms of the arguments `args` as `sig` takes them, the variable
    /// ones in a list, and the value of each.
    fn arguments(&mut self, args: &[Expr], sig: &Sig) -> (Vec<String>, Vec<String>) {
        let mut fixed = Vec::new();
        let mut extra = Vec::new();
        let mut values = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let v = self.rv(a);
            values.push(v.clone());
            if i < sig.params.len() {
                fixed.push(v);
            } else {
                extra.push(self.var_arg(&v, &a.ty));
            }
        }
        if sig.variadic {
            fixed.push(format!("[{}]", extra.join(", ")));
        }
        (fixed, values)
    }

    pub(super) fn call(
        &mut self,
        e: &Expr,
        callee: &Expr,
        args: &[Expr],
        direct: Option<&str>,
    ) -> String {
        let before = self.read_before(e);
        if let Some(name) = builtin_name(callee, direct) {
            if !before.is_empty() {
                return self.refuse("a compiler builtin whose operands C does not sequence");
            }
            return self.builtin(e, name, args);
        }
        if self.in_static {
            return self.refuse("function call in a static initialiser");
        }
        let Some((ft, sig)) =
            pointee_fn(&callee.ty).and_then(|ft| Some((ft.clone(), self.sig_of(ft)?)))
        else {
            return self.refuse("call of something that is not a function with a prototype");
        };
        if args.len() < sig.params.len() || (args.len() > sig.params.len() && !sig.variadic) {
            return self.refuse("call with a number of arguments its prototype does not take");
        }
        // The callee of an indirect call is evaluated first, then the
        // arguments left to right; `check_order` has refused the cases
        // where another order could give another result.
        let head = match direct {
            Some(name) => self
                .free_run(name, args)
                .or_else(|| self.callee_text(name, &sig).map(|h| format!("{h} ARGS"))),
            None => Some(self.indirect(callee, &ft, &sig)),
        };
        let (fixed, values) = self.arguments(args, &sig);
        self.read_after(before);
        let Some(head) = head else {
            return "default".into();
        };
        let applied: String = fixed.iter().flat_map(|a| [" ", a.as_str()]).collect();
        let mut app = head.replace(" ARGS", &applied);
        // A `va_list` passed by value is a pointer to the caller's object.
        for (a, v) in args.iter().zip(&values) {
            if is_va_list_ptr(&a.ty) {
                app = format!("VaList.passing {v} ({app})");
            }
        }
        if sig.ret == "Unit" {
            self.line(app);
            "()".into()
        } else {
            self.bind(&sig.ret, &app)
        }
    }
}

/// The name of the compiler builtin a call names directly, if it is one.
fn builtin_name<'a>(callee: &Expr, direct: Option<&'a str>) -> Option<&'a str> {
    direct.filter(|_| {
        matches!(&callee.kind, ExprKind::Cast { operand, .. }
            if matches!(operand.kind, ExprKind::Func { builtin: true, .. }))
    })
}

/// The name of the class of calls through a pointer of type `ft` to a
/// function the selection does not define: the pointer's C type without
/// spaces (`void(*)(void*)`, `long(*)(void*,char*,unsigned_long)`), the
/// qualifiers of the parameters and the result aside, as a call through
/// either type is the same call. A type C cannot spell at file scope (an
/// anonymous struct) is spelt as Achates prints it.
pub(crate) fn pointer_key(ft: &FnType) -> String {
    let bare = |q: &QualType| QualType::plain(q.ty.clone());
    let canon = FnType {
        ret: bare(&ft.ret),
        params: ft.params.iter().map(bare).collect(),
        variadic: ft.variadic,
        prototyped: ft.prototyped,
        noreturn: false,
    };
    let fun = QualType::plain(Type::Function(Box::new(canon.clone())));
    let spelt = crate::types::to_c(&QualType::plain(Type::Pointer(Box::new(fun))))
        .unwrap_or_else(|| canon.to_string());
    let mut out = String::new();
    let mut chars = spelt.chars().peekable();
    while let Some(c) = chars.next() {
        if c != ' ' {
            out.push(c);
            continue;
        }
        let before = out.chars().last().unwrap_or('(');
        let after = chars.peek().copied().unwrap_or(')');
        let word = |c: char| c.is_alphanumeric() || c == '_';
        if word(before) && word(after) {
            out.push('_');
        }
    }
    out
}

/// Whether a function of type `a` may be called through a pointer to `b`:
/// the same return type, the same parameter types (their own qualifiers
/// aside) and both variadic or neither. Types the rule does not equate,
/// such as an enum and its integer type, count as incompatible, which
/// leaves the call `unsupported` there.
fn compatible(a: &FnType, b: &FnType) -> bool {
    a.prototyped
        && b.prototyped
        && a.variadic == b.variadic
        && a.ret.ty == b.ret.ty
        && a.params.len() == b.params.len()
        && a.params.iter().zip(&b.params).all(|(p, q)| p.ty == q.ty)
}

/// The function type a callee of pointer type points to.
fn pointee_fn(t: &QualType) -> Option<&FnType> {
    match &t.ty {
        Type::Pointer(p) => match &p.ty {
            Type::Function(ft) => Some(ft.as_ref()),
            _ => None,
        },
        _ => None,
    }
}
