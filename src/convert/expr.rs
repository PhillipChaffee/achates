//! Turns clang's expression nodes into the IR.

use serde_json::Value;

use super::{FnCx, bin_op, flag, inner, kind, text, type_of, unknown_key, unsupported};
use crate::clang::node_loc;
use crate::ir::{CastKind, Expr, ExprKind, LogicalOp, TraitArg, TypeTrait, UnaryOp, VarRef};
use crate::types::{QualType, Type};

impl FnCx<'_, '_> {
    pub(super) fn unsup_expr(&mut self, v: &Value, reason: impl Into<String>) -> Expr {
        let ty = self.ty(v);
        Expr {
            kind: ExprKind::Unsupported(unsupported(v, reason)),
            ty,
            lvalue: false,
            loc: node_loc(v),
        }
    }

    fn mk(&mut self, v: &Value, kind: ExprKind) -> Expr {
        let ty = self.ty(v);
        Expr {
            kind,
            ty,
            lvalue: text(v, "valueCategory") == Some("lvalue"),
            loc: node_loc(v),
        }
    }

    fn boxed(&mut self, v: &Value, i: usize) -> Box<Expr> {
        Box::new(self.sub_expr(v, i))
    }

    pub(crate) fn expr(&mut self, v: &Value) -> Expr {
        if let Some(k) = unknown_key(v) {
            return self.unsup_expr(v, format!("clang attribute `{k}` is not understood"));
        }
        match kind(v) {
            // Parentheses and constant-evaluation markers carry no meaning
            // of their own: clang has already applied them.
            "ParenExpr" | "ConstantExpr" => self.sub_expr(v, 0),
            "IntegerLiteral" | "CharacterLiteral" | "FloatingLiteral" | "StringLiteral"
            | "PredefinedExpr" | "DeclRefExpr" => self.leaf(v),
            "ImplicitCastExpr" | "CStyleCastExpr" => self.cast(v),
            "UnaryOperator" | "BinaryOperator" | "CompoundAssignOperator" => self.operator(v),
            _ => self.other(v),
        }
    }

    fn cast(&mut self, v: &Value) -> Expr {
        let ck = text(v, "castKind").unwrap_or("");
        match CastKind::from_clang(ck) {
            Some(k) => {
                let operand = self.boxed(v, 0);
                let explicit = kind(v) == "CStyleCastExpr";
                self.mk(
                    v,
                    ExprKind::Cast {
                        kind: k,
                        explicit,
                        operand,
                    },
                )
            }
            None => self.unsup_expr(v, format!("cast kind {ck}")),
        }
    }

    fn leaf(&mut self, v: &Value) -> Expr {
        match kind(v) {
            "IntegerLiteral" => match text(v, "value").map(str::parse::<u128>) {
                Some(Ok(n)) => self.mk(v, ExprKind::IntLit(n)),
                _ => self.unsup_expr(v, "integer literal without a readable value"),
            },
            "CharacterLiteral" => match v.get("value").and_then(Value::as_i64) {
                Some(c) => self.mk(v, ExprKind::CharLit(c)),
                None => self.unsup_expr(v, "character literal without a value"),
            },
            "FloatingLiteral" => self.float_lit(v),
            "StringLiteral" => self.string_lit(v),
            "PredefinedExpr" => {
                let name = text(v, "name").unwrap_or("").to_owned();
                let value = self.boxed(v, 0);
                self.mk(v, ExprKind::Predefined { name, value })
            }
            _ => self.decl_ref(v),
        }
    }

    fn float_lit(&mut self, v: &Value) -> Expr {
        let t = text(v, "value").unwrap_or("").to_owned();
        let ty = self.ty(v);
        let bits = match &ty.ty {
            Type::Float {
                kind: crate::types::FloatKind::Float,
                ..
            } => t.parse::<f32>().ok().map(|f| u64::from(f.to_bits())),
            Type::Float {
                kind: crate::types::FloatKind::Double,
                ..
            } => t.parse::<f64>().ok().map(f64::to_bits),
            _ => None,
        };
        match bits {
            Some(bits) => self.mk(v, ExprKind::FloatLit { text: t, bits }),
            None => self.unsup_expr(v, format!("floating literal `{t}` of type {ty}")),
        }
    }

    fn string_lit(&mut self, v: &Value) -> Expr {
        let raw = text(v, "value").unwrap_or("");
        let body = raw.strip_prefix("u8").unwrap_or(raw);
        if !body.starts_with('"') {
            return self.unsup_expr(v, "wide or UTF-16/32 string literal");
        }
        let ty = self.ty(v);
        let Some(bytes) = decode_c_string(body) else {
            return self.unsup_expr(v, format!("string literal {raw} could not be decoded"));
        };
        match &ty.ty {
            // A literal initializing a sized array takes that array's type:
            // `char b[7] = ""` gives `char[7]`, `char c[3] = "abc"` drops the NUL.
            Type::Array { len: Some(n), .. }
                if u64::try_from(bytes.len()).is_ok_and(|l| l <= *n) =>
            {
                self.mk(v, ExprKind::StringLit(bytes))
            }
            _ => self.unsup_expr(
                v,
                format!("string literal {raw} does not match its type {ty}"),
            ),
        }
    }

    /// A reference to the parameter, local or global with the id `id`.
    fn var_ref(&mut self, v: &Value, id: &str, name: String) -> Expr {
        let var = if let Some((index, n)) = self.params.get(id) {
            VarRef::Param {
                index: *index,
                name: n.clone(),
            }
        } else if let Some((lid, n)) = self.locals.get(id) {
            VarRef::Local {
                id: *lid,
                name: n.clone(),
            }
        } else if self.unit.globals.contains_key(id) {
            self.globals.insert(name.clone());
            VarRef::Global { name }
        } else {
            return self.unsup_expr(
                v,
                format!("reference to `{name}`, declared nowhere Achates saw"),
            );
        };
        self.mk(v, ExprKind::Var(var))
    }

    fn decl_ref(&mut self, v: &Value) -> Expr {
        let Some(r) = v.get("referencedDecl") else {
            return self.unsup_expr(v, "reference without a declaration");
        };
        let id = text(r, "id").unwrap_or("");
        let name = text(r, "name").unwrap_or("").to_owned();
        match kind(r) {
            "ParmVarDecl" | "VarDecl" => self.var_ref(v, id, name),
            "FunctionDecl" => {
                let builtin = text(v.get("type").unwrap_or(&Value::Null), "qualType")
                    == Some("<builtin fn type>");
                let mut e = self.mk(v, ExprKind::Func { name, builtin });
                if builtin {
                    // clang gives builtins a placeholder type; the
                    // declaration carries the real one.
                    e.ty = type_of(&mut self.unit.types, r.get("type"));
                }
                e
            }
            "EnumConstantDecl" => match self.unit.enum_consts.get(id).cloned() {
                Some((n, Ok(value))) => self.mk(v, ExprKind::EnumConst { name: n, value }),
                Some((_, Err(e))) => self.unsup_expr(v, e),
                None => self.unsup_expr(v, format!("enumerator `{name}` not found")),
            },
            k => self.unsup_expr(v, format!("reference to a {k}")),
        }
    }

    fn operator(&mut self, v: &Value) -> Expr {
        let op = text(v, "opcode").unwrap_or("");
        match kind(v) {
            "UnaryOperator" => {
                let post = flag(v, "isPostfix");
                let u = match (op, post) {
                    ("+", _) => UnaryOp::Plus,
                    ("-", _) => UnaryOp::Minus,
                    ("~", _) => UnaryOp::BitNot,
                    ("!", _) => UnaryOp::Not,
                    ("*", _) => UnaryOp::Deref,
                    ("&", _) => UnaryOp::AddrOf,
                    ("++", false) => UnaryOp::PreInc,
                    ("--", false) => UnaryOp::PreDec,
                    ("++", true) => UnaryOp::PostInc,
                    ("--", true) => UnaryOp::PostDec,
                    ("__extension__", _) => UnaryOp::Extension,
                    _ => return self.unsup_expr(v, format!("unary operator `{op}`")),
                };
                let operand = self.boxed(v, 0);
                self.mk(v, ExprKind::Unary { op: u, operand })
            }
            "CompoundAssignOperator" => {
                let Some(b) = op.strip_suffix('=').and_then(bin_op) else {
                    return self.unsup_expr(v, format!("compound assignment `{op}`"));
                };
                let compute_lhs = type_of(&mut self.unit.types, v.get("computeLHSType"));
                let compute_result = type_of(&mut self.unit.types, v.get("computeResultType"));
                let (lhs, rhs) = (self.boxed(v, 0), self.boxed(v, 1));
                self.mk(
                    v,
                    ExprKind::CompoundAssign {
                        op: b,
                        lhs,
                        rhs,
                        compute_lhs,
                        compute_result,
                    },
                )
            }
            _ => {
                let (lhs, rhs) = (self.boxed(v, 0), self.boxed(v, 1));
                let k = match op {
                    "&&" => ExprKind::Logical {
                        op: LogicalOp::And,
                        lhs,
                        rhs,
                    },
                    "||" => ExprKind::Logical {
                        op: LogicalOp::Or,
                        lhs,
                        rhs,
                    },
                    "," => ExprKind::Comma { lhs, rhs },
                    "=" => ExprKind::Assign { lhs, rhs },
                    _ => match bin_op(op) {
                        Some(b) => ExprKind::Binary { op: b, lhs, rhs },
                        None => return self.unsup_expr(v, format!("binary operator `{op}`")),
                    },
                };
                self.mk(v, k)
            }
        }
    }

    fn other(&mut self, v: &Value) -> Expr {
        let ch = inner(v);
        match kind(v) {
            "ConditionalOperator" => {
                let (cond, then, els) = (self.boxed(v, 0), self.boxed(v, 1), self.boxed(v, 2));
                self.mk(v, ExprKind::Cond { cond, then, els })
            }
            "CallExpr" => {
                let callee = self.boxed(v, 0);
                let args = ch.iter().skip(1).map(|a| self.expr(a)).collect();
                let direct = match &callee.kind {
                    ExprKind::Cast {
                        kind: CastKind::FunctionToPointerDecay | CastKind::BuiltinFnToFnPtr,
                        operand,
                        ..
                    } => match &operand.kind {
                        ExprKind::Func { name, .. } => Some(name.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                self.mk(
                    v,
                    ExprKind::Call {
                        callee,
                        args,
                        direct,
                    },
                )
            }
            "MemberExpr" => {
                let base = self.boxed(v, 0);
                let field = text(v, "name").unwrap_or("").to_owned();
                self.mk(
                    v,
                    ExprKind::Member {
                        base,
                        field,
                        arrow: flag(v, "isArrow"),
                    },
                )
            }
            "ArraySubscriptExpr" => {
                let (lhs, rhs) = (self.boxed(v, 0), self.boxed(v, 1));
                self.mk(v, ExprKind::Index { lhs, rhs })
            }
            "UnaryExprOrTypeTraitExpr" => self.type_trait(v),
            "InitListExpr" => self.init_list(v),
            "CompoundLiteralExpr" => {
                let init = self.boxed(v, 0);
                self.mk(v, ExprKind::CompoundLiteral(init))
            }
            "ImplicitValueInitExpr" => self.mk(v, ExprKind::ImplicitValueInit),
            "OffsetOfExpr" => self.offset_of(v),
            "AtomicExpr" => {
                let op = text(v, "name").unwrap_or("").to_owned();
                let operands = ch.iter().map(|a| self.expr(a)).collect();
                self.mk(v, ExprKind::Atomic { op, operands })
            }
            "VAArgExpr" => {
                let list = self.boxed(v, 0);
                self.mk(v, ExprKind::VaArg(list))
            }
            k => {
                let reason = match k {
                    "StmtExpr" => "GNU statement expression `({ ... })`".to_owned(),
                    "BinaryConditionalOperator" => "GNU `a ?: b`".to_owned(),
                    "GenericSelectionExpr" => "`_Generic` selection".to_owned(),
                    "AddrLabelExpr" => "address of a label (`&&label`)".to_owned(),
                    "ChooseExpr" => "`__builtin_choose_expr`".to_owned(),
                    _ => format!("expression kind {k} is not represented"),
                };
                self.unsup_expr(v, reason)
            }
        }
    }

    fn init_list(&mut self, v: &Value) -> Expr {
        let union_field = v
            .get("field")
            .and_then(|f| text(f, "name"))
            .map(String::from);
        // clang prints the elements of a list with a filler inside the
        // `array_filler` array, after the filler itself.
        let (filler, elems) = match v.get("array_filler").and_then(Value::as_array) {
            Some(a) => {
                let mut it = a.iter();
                let filler = it.next().map(|f| Box::new(self.expr(f)));
                (filler, it.map(|e| self.expr(e)).collect())
            }
            None => (None, inner(v).iter().map(|e| self.expr(e)).collect()),
        };
        self.mk(
            v,
            ExprKind::InitList {
                elems,
                filler,
                union_field,
            },
        )
    }

    /// `offsetof`, as the constant clang computes for it.
    fn offset_of(&mut self, v: &Value) -> Expr {
        let id = text(v, "id").unwrap_or("");
        let q = self.unit.offsetofs.get(id).cloned();
        match q.map(|q| q.map(|q| self.unit.probes.get(&q).cloned())) {
            Some(Ok(Some(Ok(n)))) => self.mk(v, ExprKind::IntLit(u128::from(n))),
            Some(Ok(Some(Err(e)))) => {
                self.unsup_expr(v, format!("`offsetof`: clang could not evaluate it: {e}"))
            }
            Some(Err(e)) => self.unsup_expr(v, e),
            Some(Ok(None)) | None => {
                self.unsup_expr(v, "`offsetof`: no probe was made for it (Achates bug)")
            }
        }
    }

    fn type_trait(&mut self, v: &Value) -> Expr {
        let trait_ = match text(v, "name") {
            Some("sizeof") => TypeTrait::Size,
            Some("alignof") => TypeTrait::Align,
            Some("__alignof") => TypeTrait::PreferredAlign,
            other => return self.unsup_expr(v, format!("type trait {other:?}")),
        };
        let (arg, measured) = if let Some(t) = v.get("argType") {
            let q = type_of(&mut self.unit.types, Some(t));
            (TraitArg::Type(q.clone()), q)
        } else {
            let e = self.sub_expr(v, 0);
            let q = e.ty.clone();
            (TraitArg::Expr(Box::new(e)), q)
        };
        match probe_key(trait_, &measured).map(|k| self.unit.probes.get(&k).cloned()) {
            Some(Some(Ok(value))) => self.mk(v, ExprKind::TypeTrait { trait_, arg, value }),
            Some(Some(Err(e))) => self.unsup_expr(v, format!("clang could not evaluate it: {e}")),
            Some(None) => self.unsup_expr(v, "no probe was made for it (Achates bug)"),
            None => self.unsup_expr(v, format!("operand type {measured} cannot be named at file scope, so its value cannot be asked of clang")),
        }
    }
}

/// The C expression a probe evaluates for a type trait.
pub(crate) fn probe_key(t: TypeTrait, ty: &QualType) -> Option<String> {
    let c = crate::types::to_c(ty)?;
    Some(match t {
        TypeTrait::Size => format!("sizeof({c})"),
        TypeTrait::Align => format!("_Alignof({c})"),
        TypeTrait::PreferredAlign => format!("__alignof__({c})"),
    })
}

/// Decodes a C string literal as clang prints it, quotes included.
fn decode_c_string(s: &str) -> Option<Vec<u8>> {
    let body = s.strip_prefix('"')?.strip_suffix('"')?;
    let mut out = Vec::new();
    let b = body.as_bytes();
    let mut i = 0;
    while let Some(&c) = b.get(i) {
        i += 1;
        if c == b'\\' {
            out.push(escape(b, &mut i)?);
        } else {
            out.push(c);
        }
    }
    Some(out)
}

/// The byte the escape after the backslash at `*i - 1` stands for; moves
/// `i` past it. `None` for an escape C does not have.
fn escape(b: &[u8], i: &mut usize) -> Option<u8> {
    let e = *b.get(*i)?;
    *i += 1;
    let simple = match e {
        b'n' => Some(b'\n'),
        b't' => Some(b'\t'),
        b'r' => Some(b'\r'),
        b'a' => Some(0x07),
        b'b' => Some(0x08),
        b'f' => Some(0x0c),
        b'v' => Some(0x0b),
        b'e' => Some(0x1b),
        b'\\' | b'\'' | b'"' | b'?' => Some(e),
        _ => None,
    };
    if simple.is_some() {
        return simple;
    }
    let (start, radix, max) = match e {
        b'x' => (*i, 16, usize::MAX),
        b'0'..=b'7' => (*i - 1, 8, 3),
        _ => return None,
    };
    while *i - start < max && b.get(*i).is_some_and(|d| char::from(*d).is_digit(radix)) {
        *i += 1;
    }
    let digits = std::str::from_utf8(b.get(start..*i)?).ok()?;
    u8::try_from(u32::from_str_radix(digits, radix).ok()?).ok()
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]
mod tests {
    use super::decode_c_string;

    #[test]
    fn decodes_each_kind_of_escape() {
        assert_eq!(
            decode_c_string(r#""a\n\t\r\a\b\f\v\e\\\'\"\?""#).unwrap(),
            b"a\n\t\r\x07\x08\x0c\x0b\x1b\\'\"?"
        );
        assert_eq!(decode_c_string(r#""\x41\x7a!""#).unwrap(), b"Az!");
        assert_eq!(decode_c_string(r#""\0\101\1012""#).unwrap(), b"\0AA2");
        for bad in [
            r#""\q""#,
            r#""\x""#,
            r#""\x100""#,
            r#""\777""#,
            r#""\""#,
            "abc",
        ] {
            assert_eq!(decode_c_string(bad), None, "{bad}");
        }
    }
}
