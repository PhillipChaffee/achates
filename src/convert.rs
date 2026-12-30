//! Turns clang's JSON nodes into the IR.

use std::collections::{BTreeSet, HashMap};

use serde_json::Value;

use crate::clang::{FnDeclInfo, RawTu, node_loc, range_lines};
use crate::ir::{
    BinOp, Decl, EnumDef, Expr, Field, Function, Global, Linkage, LocalVar, Origin, Param,
    RecordDef, Stmt, Storage, Unsupported,
};
use crate::types::{IntType, QualType, RecordKind, TagKind, TagName, Type, TypeCtx};

mod expr;

pub(crate) use expr::probe_key;

pub(crate) fn kind(v: &Value) -> &str {
    v.get("kind").and_then(Value::as_str).unwrap_or("")
}

pub(crate) fn inner(v: &Value) -> &[Value] {
    v.get("inner")
        .and_then(Value::as_array)
        .map_or(&[], Vec::as_slice)
}

pub(crate) fn text<'a>(v: &'a Value, key: &str) -> Option<&'a str> {
    v.get(key).and_then(Value::as_str)
}

fn flag(v: &Value, key: &str) -> bool {
    v.get(key).and_then(Value::as_bool).unwrap_or(false)
}

fn is_attr(v: &Value) -> bool {
    kind(v).ends_with("Attr")
}

fn attr_names(v: &Value) -> Vec<String> {
    inner(v)
        .iter()
        .filter(|c| is_attr(c))
        .map(|c| kind(c).trim_end_matches("Attr").to_owned())
        .collect()
}

const COMMON_KEYS: &[&str] = &[
    "id",
    "kind",
    "loc",
    "range",
    "inner",
    "type",
    "valueCategory",
];

/// The keys the converter understands on each node kind it converts. A key
/// outside this list may carry meaning, so the node is reported instead of
/// being converted without it.
fn known_keys(kind: &str) -> Option<&'static [&'static str]> {
    Some(match kind {
        "CompoundStmt"
        | "DeclStmt"
        | "NullStmt"
        | "ReturnStmt"
        | "BreakStmt"
        | "ContinueStmt"
        | "DoStmt"
        | "ForStmt"
        | "DefaultStmt"
        | "AttributedStmt"
        | "ParenExpr"
        | "CallExpr"
        | "ConditionalOperator"
        | "ArraySubscriptExpr"
        | "CompoundLiteralExpr"
        | "ImplicitValueInitExpr" => &[],
        "CaseStmt" => &["isGNURange"],
        "SwitchStmt" => &["hasInit", "hasVar"],
        "WhileStmt" => &["hasVar"],
        "IfStmt" => &["hasElse", "hasInit", "hasVar"],
        "LabelStmt" => &["declId", "name"],
        "GotoStmt" => &["targetLabelDeclId"],
        "ConstantExpr" | "IntegerLiteral" | "CharacterLiteral" | "FloatingLiteral"
        | "StringLiteral" => &["value"],
        "PredefinedExpr" | "AtomicExpr" => &["name"],
        "DeclRefExpr" => &["referencedDecl", "nonOdrUseReason"],
        "ImplicitCastExpr" => &["castKind", "isPartOfExplicitCast"],
        "CStyleCastExpr" => &["castKind"],
        "UnaryOperator" => &["opcode", "isPostfix", "canOverflow"],
        "BinaryOperator" => &["opcode"],
        "CompoundAssignOperator" => &["opcode", "computeLHSType", "computeResultType"],
        "MemberExpr" => &["name", "isArrow", "referencedMemberDecl", "nonOdrUseReason"],
        "UnaryExprOrTypeTraitExpr" => &["name", "argType"],
        "InitListExpr" => &["array_filler", "field"],
        "VarDecl" => &[
            "name",
            "init",
            "isUsed",
            "isReferenced",
            "storageClass",
            "nrvo",
            "mangledName",
            "tls",
        ],
        _ => return None,
    })
}

fn unknown_key(v: &Value) -> Option<String> {
    let known = known_keys(kind(v))?;
    v.as_object()?
        .keys()
        .find(|k| !COMMON_KEYS.contains(&k.as_str()) && !known.contains(&k.as_str()))
        .cloned()
}

fn loc_string(v: &Value) -> Option<String> {
    node_loc(v).map(|l| l.to_string())
}

/// Parses the spelling of a `type` object, falling back to clang's
/// desugared spelling when the sugared one cannot be read.
pub(crate) fn type_of(types: &mut TypeCtx, t: Option<&Value>) -> QualType {
    let Some(t) = t else {
        return QualType::unsupported("", "node has no type");
    };
    let q = text(t, "qualType").unwrap_or("");
    let first = types.parse(q);
    if matches!(first.ty, Type::Unsupported { .. })
        && let Some(d) = text(t, "desugaredQualType")
    {
        let second = types.parse(d);
        if !matches!(second.ty, Type::Unsupported { .. }) {
            return second;
        }
    }
    first
}

#[derive(Debug)]
struct RawTag<'r> {
    node: &'r Value,
    complete: bool,
}

/// Translation-unit-wide tables, built before any function is converted.
#[derive(Debug)]
pub(crate) struct Unit<'r> {
    pub(crate) types: TypeCtx,
    records: HashMap<(RecordKind, TagName), RawTag<'r>>,
    enums: HashMap<TagName, RawTag<'r>>,
    enum_consts: HashMap<String, (String, Result<i128, String>)>,
    globals: HashMap<String, &'r Value>,
    globals_by_name: HashMap<String, Vec<&'r Value>>,
    fn_decls: &'r HashMap<String, FnDeclInfo>,
    /// Results of the clang probes, keyed by the C expression probed.
    pub(crate) probes: HashMap<String, Result<u64, String>>,
    /// The `__builtin_offsetof` expression of each `OffsetOfExpr`, by node
    /// id (`crate::offsetof`).
    pub(crate) offsetofs: HashMap<String, Result<String, String>>,
}

fn tag_kind(keyword: &str) -> Option<TagKind> {
    TagKind::from_keyword(keyword)
}

/// Records `node` under `key`. The one complete definition a tag has stays,
/// whatever declarations come before or after it.
fn keep_complete<'r, K: std::hash::Hash + Eq>(
    map: &mut HashMap<K, RawTag<'r>>,
    key: K,
    node: &'r Value,
    complete: bool,
) {
    let tag = RawTag { node, complete };
    if complete {
        map.insert(key, tag);
    } else {
        map.entry(key).or_insert(tag);
    }
}

impl<'r> Unit<'r> {
    pub(crate) fn new(types: TypeCtx, raw: &'r RawTu) -> Self {
        let mut u = Self {
            types,
            records: HashMap::new(),
            enums: HashMap::new(),
            enum_consts: HashMap::new(),
            globals: HashMap::new(),
            globals_by_name: HashMap::new(),
            fn_decls: &raw.fn_decls,
            probes: HashMap::new(),
            offsetofs: HashMap::new(),
        };
        let mut typedef_owned: HashMap<String, String> = HashMap::new();
        for d in &raw.decls {
            if kind(d) != "TypedefDecl" {
                continue;
            }
            let (Some(name), Some(spelling)) = (
                text(d, "name"),
                d.get("type").and_then(|t| text(t, "qualType")),
            ) else {
                continue;
            };
            u.types.add_typedef(name, spelling);
            for c in inner(d) {
                let Some(owned) = c.get("ownedTagDecl") else {
                    continue;
                };
                if text(owned, "name").unwrap_or("").is_empty()
                    && let (Some(id), Some(kw)) = (text(owned, "id"), spelling.split(' ').next())
                {
                    typedef_owned.insert(id.to_owned(), name.to_owned());
                    if let Some(k) = tag_kind(kw) {
                        u.types.add_typedef_tag(k, name);
                    }
                }
            }
        }
        for d in &raw.decls {
            u.index_decl(d, &typedef_owned);
        }
        u
    }

    fn tag_key(
        &mut self,
        d: &Value,
        k: TagKind,
        owned: &HashMap<String, String>,
    ) -> Option<TagName> {
        match text(d, "name").filter(|n| !n.is_empty()) {
            Some(n) => {
                self.types.add_tag(k, n);
                Some(TagName::Tag(n.to_owned()))
            }
            None => text(d, "id").and_then(|id| owned.get(id)).map_or_else(
                || loc_string(d).map(TagName::Anon),
                |t| Some(TagName::Typedef(t.clone())),
            ),
        }
    }

    fn index_decl(&mut self, d: &'r Value, owned: &HashMap<String, String>) {
        match kind(d) {
            "RecordDecl" => {
                self.index_record(d, owned);
                for c in inner(d) {
                    self.index_decl(c, owned);
                }
            }
            "EnumDecl" => {
                if let Some(name) = self.tag_key(d, TagKind::Enum, owned) {
                    keep_complete(&mut self.enums, name, d, !inner(d).is_empty());
                }
                self.index_enum_consts(d);
            }
            "VarDecl" => {
                if let Some(id) = text(d, "id") {
                    self.globals.insert(id.to_owned(), d);
                }
                if let Some(n) = text(d, "name") {
                    self.globals_by_name
                        .entry(n.to_owned())
                        .or_default()
                        .push(d);
                }
            }
            _ => {}
        }
    }

    fn index_record(&mut self, d: &'r Value, owned: &HashMap<String, String>) {
        let (k, tk) = match text(d, "tagUsed") {
            Some("union") => (RecordKind::Union, TagKind::Union),
            _ => (RecordKind::Struct, TagKind::Struct),
        };
        if let Some(name) = self.tag_key(d, tk, owned) {
            keep_complete(
                &mut self.records,
                (k, name),
                d,
                flag(d, "completeDefinition"),
            );
        }
    }

    fn index_enum_consts(&mut self, d: &Value) {
        let mut next: Result<i128, String> = Ok(0);
        for c in inner(d).iter().filter(|c| kind(c) == "EnumConstantDecl") {
            let name = text(c, "name").unwrap_or("").to_owned();
            let value = inner(c).first().map_or_else(
                || next.clone(),
                |init| {
                    text(init, "value")
                        .and_then(|t| t.parse::<i128>().ok())
                        .ok_or_else(|| format!("clang gave no value for enumerator `{name}`"))
                },
            );
            next = value.as_ref().map(|v| v + 1).map_err(Clone::clone);
            if let Some(id) = text(c, "id") {
                self.enum_consts.insert(id.to_owned(), (name, value));
            }
        }
    }

    /// Enums whose compatible integer type the probes should ask for.
    pub(crate) fn probe_enums(&self) -> Vec<TagName> {
        let mut v: Vec<TagName> = self
            .enums
            .iter()
            .filter(|(n, t)| t.complete && !matches!(n, TagName::Anon(_)))
            .map(|(n, _)| n.clone())
            .collect();
        v.sort();
        v
    }

    /// The linkage of the function `node` declares: internal where it or a
    /// declaration before it is `static`.
    fn linkage(&self, node: &Value) -> Linkage {
        let mut is_static = text(node, "storageClass") == Some("static");
        let mut before = text(node, "previousDecl");
        while let Some(info) = before.and_then(|p| self.fn_decls.get(p)) {
            is_static |= info.is_static;
            before = info.previous.as_deref();
        }
        if is_static {
            Linkage::Internal
        } else {
            Linkage::External
        }
    }

    pub(crate) fn function(&mut self, v: &Value, origin: Origin, def_file: String) -> Function {
        let mut fx = FnCx::new(self);
        fx.collect_labels(v);
        let fty = type_of(&mut fx.unit.types, v.get("type"));
        let (ret, noreturn_ty) = match &fty.ty {
            Type::Function(ft) => (ft.ret.clone(), ft.noreturn),
            _ => (
                QualType::unsupported("", "function without a function type"),
                false,
            ),
        };
        let mut params = Vec::new();
        for p in inner(v).iter().filter(|c| kind(c) == "ParmVarDecl") {
            let name = text(p, "name").unwrap_or("").to_owned();
            if let Some(id) = text(p, "id") {
                fx.params
                    .insert(id.to_owned(), (params.len(), name.clone()));
            }
            params.push(Param {
                name,
                ty: type_of(&mut fx.unit.types, p.get("type")),
            });
        }
        let body = inner(v)
            .iter()
            .find(|c| kind(c) == "CompoundStmt")
            .map_or(Stmt::Null, |b| fx.stmt(b));
        let attrs = attr_names(v);
        let noreturn = noreturn_ty || attrs.iter().any(|a| a == "NoReturn" || a == "C11NoReturn");
        let lines = range_lines(v).map_or(0, |(a, b)| b.saturating_sub(a) + 1);
        Function {
            name: text(v, "name").unwrap_or("").to_owned(),
            origin,
            def_file,
            linkage: fx.unit.linkage(v),
            inline: flag(v, "inline"),
            params,
            ret,
            variadic: flag(v, "variadic"),
            noreturn,
            attrs,
            body,
            globals: std::mem::take(&mut fx.globals).into_iter().collect(),
            loc: node_loc(v),
            lines,
        }
    }

    pub(crate) fn record_def(&mut self, key: &(RecordKind, TagName)) -> RecordDef {
        let node = self.records.get(key).filter(|t| t.complete).map(|t| t.node);
        let fields = node.map(|n| {
            inner(n)
                .iter()
                .filter(|c| kind(c) == "FieldDecl")
                .map(|c| Field {
                    name: text(c, "name").unwrap_or("").to_owned(),
                    ty: type_of(&mut self.types, c.get("type")),
                    bit_width: if flag(c, "isBitfield") {
                        inner(c)
                            .first()
                            .and_then(|w| text(w, "value"))
                            .and_then(|w| w.parse().ok())
                    } else {
                        None
                    },
                })
                .collect()
        });
        RecordDef {
            kind: key.0,
            name: key.1.clone(),
            fields,
            attrs: node.map(attr_names).unwrap_or_default(),
        }
    }

    pub(crate) fn enum_def(&self, name: &TagName, underlying: Result<IntType, String>) -> EnumDef {
        let constants = self
            .enums
            .get(name)
            .map(|t| {
                inner(t.node)
                    .iter()
                    .filter_map(|c| text(c, "id"))
                    .filter_map(|id| self.enum_consts.get(id))
                    .filter_map(|(n, v)| v.as_ref().ok().map(|v| (n.clone(), *v)))
                    .collect()
            })
            .unwrap_or_default();
        EnumDef {
            name: name.clone(),
            underlying,
            constants,
        }
    }

    /// The file-scope variable `name`, with the file-scope variables its
    /// initialiser names.
    pub(crate) fn global(
        &mut self,
        name: &str,
        main: &dyn Fn(&str) -> bool,
    ) -> Option<(Global, BTreeSet<String>)> {
        let decls = self.globals_by_name.get(name)?.clone();
        let def = decls
            .iter()
            .rev()
            .find(|d| text(d, "init").is_some())
            .or_else(|| decls.last())?;
        let storages: Vec<Option<&str>> = decls.iter().map(|d| text(d, "storageClass")).collect();
        let storage = if storages.contains(&Some("static")) {
            Storage::Static
        } else if storages.iter().all(|s| *s == Some("extern")) {
            Storage::Extern
        } else {
            Storage::None
        };
        let ty = type_of(&mut self.types, def.get("type"));
        let in_main_file = node_loc(def).is_some_and(|l| main(&l.file));
        let mut named = BTreeSet::new();
        let init = if text(def, "init").is_some() {
            let mut fx = FnCx::new(self);
            let init = inner(def).iter().find(|c| !is_attr(c)).map(|e| fx.expr(e));
            named = std::mem::take(&mut fx.globals);
            init
        } else {
            None
        };
        Some((
            Global {
                name: name.to_owned(),
                ty,
                storage,
                init,
                in_main_file,
            },
            named,
        ))
    }
}

/// State for converting one function body.
struct FnCx<'u, 'r> {
    unit: &'u mut Unit<'r>,
    params: HashMap<String, (usize, String)>,
    locals: HashMap<String, (u32, String)>,
    next_local: u32,
    labels: HashMap<String, String>,
    globals: BTreeSet<String>,
}

fn unsupported(v: &Value, reason: impl Into<String>) -> Unsupported {
    Unsupported {
        clang_kind: kind(v).to_owned(),
        reason: reason.into(),
        loc: node_loc(v),
    }
}

fn bin_op(op: &str) -> Option<BinOp> {
    Some(match op {
        "*" => BinOp::Mul,
        "/" => BinOp::Div,
        "%" => BinOp::Rem,
        "+" => BinOp::Add,
        "-" => BinOp::Sub,
        "<<" => BinOp::Shl,
        ">>" => BinOp::Shr,
        "<" => BinOp::Lt,
        ">" => BinOp::Gt,
        "<=" => BinOp::Le,
        ">=" => BinOp::Ge,
        "==" => BinOp::Eq,
        "!=" => BinOp::Ne,
        "&" => BinOp::BitAnd,
        "^" => BinOp::BitXor,
        "|" => BinOp::BitOr,
        _ => return None,
    })
}

impl<'u, 'r> FnCx<'u, 'r> {
    fn new(unit: &'u mut Unit<'r>) -> Self {
        Self {
            unit,
            params: HashMap::new(),
            locals: HashMap::new(),
            next_local: 1,
            labels: HashMap::new(),
            globals: BTreeSet::new(),
        }
    }

    fn collect_labels(&mut self, v: &Value) {
        if kind(v) == "LabelStmt"
            && let (Some(id), Some(name)) = (text(v, "declId"), text(v, "name"))
        {
            self.labels.insert(id.to_owned(), name.to_owned());
        }
        for c in inner(v) {
            self.collect_labels(c);
        }
    }

    fn ty(&mut self, v: &Value) -> QualType {
        type_of(&mut self.unit.types, v.get("type"))
    }

    fn opt_stmt(&mut self, v: Option<&Value>) -> Option<Stmt> {
        v.filter(|c| !kind(c).is_empty()).map(|c| self.stmt(c))
    }

    fn opt_expr(&mut self, v: Option<&Value>) -> Option<Expr> {
        v.filter(|c| !kind(c).is_empty()).map(|c| self.expr(c))
    }

    fn sub_stmt(&mut self, v: &Value, i: usize) -> Box<Stmt> {
        Box::new(inner(v).get(i).map_or_else(
            || Stmt::Unsupported(unsupported(v, "missing sub-statement")),
            |c| self.stmt(c),
        ))
    }

    fn sub_expr(&mut self, v: &Value, i: usize) -> Expr {
        match inner(v).get(i) {
            Some(c) => self.expr(c),
            None => self.unsup_expr(v, "missing operand"),
        }
    }

    fn stmt(&mut self, v: &Value) -> Stmt {
        if v.get("valueCategory").is_some() {
            return Stmt::Expr(self.expr(v));
        }
        if let Some(k) = unknown_key(v) {
            return Stmt::Unsupported(unsupported(
                v,
                format!("clang attribute `{k}` is not understood"),
            ));
        }
        let ch = inner(v);
        match kind(v) {
            "CompoundStmt" => Stmt::Compound(ch.iter().map(|c| self.stmt(c)).collect()),
            "DeclStmt" => Stmt::Decl(ch.iter().map(|c| self.decl(c)).collect()),
            "NullStmt" => Stmt::Null,
            "ReturnStmt" => Stmt::Return(self.opt_expr(ch.first())),
            "BreakStmt" => Stmt::Break,
            "ContinueStmt" => Stmt::Continue,
            "IfStmt" | "SwitchStmt" | "WhileStmt" | "DoStmt" | "ForStmt" | "CaseStmt"
            | "DefaultStmt" => self.control(v),
            "LabelStmt" => Stmt::Label {
                name: text(v, "name").unwrap_or("").to_owned(),
                body: self.sub_stmt(v, 0),
            },
            "GotoStmt" => text(v, "targetLabelDeclId")
                .and_then(|id| self.labels.get(id))
                .map_or_else(
                    || {
                        Stmt::Unsupported(unsupported(
                            v,
                            "goto to a label not found in the function",
                        ))
                    },
                    |l| Stmt::Goto(l.clone()),
                ),
            "AttributedStmt" => {
                let attrs = attr_names(v);
                if attrs.iter().all(|a| a == "FallThrough") {
                    ch.iter()
                        .find(|c| !is_attr(c))
                        .map_or(Stmt::Null, |s| self.stmt(s))
                } else {
                    Stmt::Unsupported(unsupported(v, format!("statement attributes {attrs:?}")))
                }
            }
            "GCCAsmStmt" | "MSAsmStmt" => Stmt::Unsupported(unsupported(v, "inline assembly")),
            "IndirectGotoStmt" => Stmt::Unsupported(unsupported(v, "computed goto (`goto *p`)")),
            k => Stmt::Unsupported(unsupported(
                v,
                format!("statement kind {k} is not represented"),
            )),
        }
    }

    /// Statements with sub-statements: branches, loops and switch labels.
    fn control(&mut self, v: &Value) -> Stmt {
        let ch = inner(v);
        match kind(v) {
            "IfStmt" | "SwitchStmt" | "WhileStmt" if flag(v, "hasInit") || flag(v, "hasVar") => {
                Stmt::Unsupported(unsupported(
                    v,
                    "condition with an init statement or variable",
                ))
            }
            "IfStmt" => {
                let cond = self.sub_expr(v, 0);
                let then = self.sub_stmt(v, 1);
                let els = if flag(v, "hasElse") {
                    Some(self.sub_stmt(v, 2))
                } else {
                    None
                };
                Stmt::If { cond, then, els }
            }
            "WhileStmt" => Stmt::While {
                cond: self.sub_expr(v, 0),
                body: self.sub_stmt(v, 1),
            },
            "DoStmt" => {
                let body = self.sub_stmt(v, 0);
                Stmt::DoWhile {
                    body,
                    cond: self.sub_expr(v, 1),
                }
            }
            "ForStmt" if ch.get(1).is_some_and(|c| !kind(c).is_empty()) => {
                Stmt::Unsupported(unsupported(v, "for with a condition variable"))
            }
            "ForStmt" => Stmt::For {
                init: self.opt_stmt(ch.first()).map(Box::new),
                cond: self.opt_expr(ch.get(2)).map(Box::new),
                inc: self.opt_expr(ch.get(3)).map(Box::new),
                body: self.sub_stmt(v, 4),
            },
            "SwitchStmt" => Stmt::Switch {
                cond: self.sub_expr(v, 0),
                body: self.sub_stmt(v, 1),
            },
            "CaseStmt" if flag(v, "isGNURange") => {
                Stmt::Unsupported(unsupported(v, "GNU case range `case a ... b`"))
            }
            "CaseStmt" => {
                let value = ch
                    .first()
                    .and_then(|c| text(c, "value"))
                    .and_then(|s| s.parse().ok());
                let expr = self.sub_expr(v, 0);
                Stmt::Case {
                    expr,
                    value,
                    body: self.sub_stmt(v, 1),
                }
            }
            "DefaultStmt" => Stmt::Default {
                body: self.sub_stmt(v, 0),
            },
            k => Stmt::Unsupported(unsupported(
                v,
                format!("statement kind {k} is not represented"),
            )),
        }
    }

    fn decl(&mut self, v: &Value) -> Decl {
        match kind(v) {
            "VarDecl" => self.local_var(v),
            "RecordDecl" | "EnumDecl" => Decl::Unsupported(unsupported(
                v,
                "struct, union or enum declared inside a function (its name would shadow file scope)",
            )),
            "TypedefDecl" => Decl::Unsupported(unsupported(v, "typedef inside a function")),
            "FunctionDecl" => {
                Decl::Unsupported(unsupported(v, "function declared inside a function"))
            }
            k => Decl::Unsupported(unsupported(
                v,
                format!("declaration kind {k} is not represented"),
            )),
        }
    }

    fn local_var(&mut self, v: &Value) -> Decl {
        const HARMLESS: &[&str] = &["Unused", "Used", "Aligned"];
        if let Some(k) = unknown_key(v) {
            return Decl::Unsupported(unsupported(
                v,
                format!("clang attribute `{k}` is not understood"),
            ));
        }
        let attrs = attr_names(v);
        if let Some(a) = attrs.iter().find(|a| !HARMLESS.contains(&a.as_str())) {
            return Decl::Unsupported(unsupported(v, format!("variable attribute `{a}`")));
        }
        let storage = match text(v, "storageClass") {
            None => Storage::None,
            Some("static") => Storage::Static,
            Some("register") => Storage::Register,
            Some(s) => {
                return Decl::Unsupported(unsupported(v, format!("block-scope `{s}` variable")));
            }
        };
        if flag(v, "tls") || text(v, "tls").is_some() {
            return Decl::Unsupported(unsupported(v, "thread-local variable"));
        }
        let name = text(v, "name").unwrap_or("").to_owned();
        let id = self.next_local;
        self.next_local += 1;
        if let Some(cid) = text(v, "id") {
            self.locals.insert(cid.to_owned(), (id, name.clone()));
        }
        let ty = self.ty(v);
        let init = if text(v, "init").is_some() {
            inner(v).iter().find(|c| !is_attr(c)).map(|c| self.expr(c))
        } else {
            None
        };
        Decl::Var(Box::new(LocalVar {
            id,
            name,
            ty,
            storage,
            init,
            attrs,
        }))
    }
}

/// The record and enum names a type mentions, without looking inside
/// records.
pub(crate) fn tags_in(
    t: &QualType,
    records: &mut BTreeSet<(RecordKind, TagName)>,
    enums: &mut BTreeSet<TagName>,
) {
    crate::types::walk(t, &mut |q| match &q.ty {
        Type::Record { kind, name } => {
            records.insert((*kind, name.clone()));
        }
        Type::Enum(n) => {
            enums.insert(n.clone());
        }
        _ => {}
    });
}

/// Names of the functions `v` refers to, called or with their address taken.
pub(crate) fn raw_function_refs(v: &Value, out: &mut BTreeSet<String>) {
    if kind(v) == "DeclRefExpr"
        && let Some(r) = v.get("referencedDecl")
        && kind(r) == "FunctionDecl"
        && let Some(n) = text(r, "name")
    {
        out.insert(n.to_owned());
    }
    for c in inner(v) {
        raw_function_refs(c, out);
    }
    if let Some(a) = v.get("array_filler").and_then(Value::as_array) {
        for c in a {
            raw_function_refs(c, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::{Map, json};

    use super::*;

    #[test]
    fn a_key_clang_adds_to_a_node_is_noticed() {
        // Each kind, with every key the converter reads on it.
        for (kind, known) in [
            ("ReturnStmt", &[][..]),
            ("CaseStmt", &["isGNURange"]),
            ("SwitchStmt", &["hasInit", "hasVar"]),
            ("WhileStmt", &["hasVar"]),
            ("IfStmt", &["hasElse", "hasInit", "hasVar"]),
            ("LabelStmt", &["declId", "name"]),
            ("GotoStmt", &["targetLabelDeclId"]),
            ("ConstantExpr", &["value"]),
            ("PredefinedExpr", &["name"]),
            ("DeclRefExpr", &["referencedDecl", "nonOdrUseReason"]),
            ("ImplicitCastExpr", &["castKind", "isPartOfExplicitCast"]),
            ("CStyleCastExpr", &["castKind"]),
            ("UnaryOperator", &["opcode", "isPostfix", "canOverflow"]),
            ("BinaryOperator", &["opcode"]),
            (
                "CompoundAssignOperator",
                &["opcode", "computeLHSType", "computeResultType"],
            ),
            ("MemberExpr", &["name", "isArrow", "referencedMemberDecl"]),
            ("UnaryExprOrTypeTraitExpr", &["name", "argType"]),
            ("InitListExpr", &["array_filler", "field"]),
            ("VarDecl", &["init", "storageClass", "tls"]),
        ] {
            let node = |more: &[&str]| {
                let read = ["id", "type"].iter().chain(known).chain(more);
                let mut keys: Map<String, Value> =
                    read.map(|k| ((*k).to_owned(), true.into())).collect();
                keys.insert("kind".to_owned(), kind.into());
                Value::Object(keys)
            };
            assert_eq!(unknown_key(&node(&[])), None, "{kind}");
            assert_eq!(
                unknown_key(&node(&["added"])).as_deref(),
                Some("added"),
                "{kind}"
            );
        }
        // A kind the converter does not take is reported as a whole.
        assert_eq!(unknown_key(&json!({"kind": "New", "added": true})), None);
    }
}
