#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use super::*;

pub(crate) fn x86_64() -> Target {
    Target {
        char_bits: 8,
        char_signed: true,
        short_bits: 16,
        int_bits: 32,
        long_bits: 64,
        long_long_bits: 64,
        int128_bits: Some(128),
        bool_bits: 8,
        pointer_bits: 64,
        float_bits: 32,
        double_bits: 64,
    }
}

fn show(ctx: &mut TypeCtx, s: &str) -> String {
    ctx.parse(s).to_string()
}

#[test]
fn parses_declarators() {
    let mut c = TypeCtx::new(x86_64());
    c.add_typedef("size_t", "unsigned long");
    c.add_typedef("va_list", "struct __va_list_tag[1]");
    c.add_tag(TagKind::Struct, "bstr");
    assert_eq!(show(&mut c, "unsigned char"), "unsigned char:u8");
    assert_eq!(show(&mut c, "char"), "char:i8");
    assert_eq!(show(&mut c, "long long"), "long long:i64");
    assert_eq!(
        show(&mut c, "const size_t *"),
        "ptr<const unsigned long:u64>"
    );
    assert_eq!(
        show(&mut c, "char *const[3]"),
        "array<const ptr<char:i8>; 3>"
    );
    assert_eq!(show(&mut c, "int (*)[4]"), "ptr<array<int:i32; 4>>");
    assert_eq!(
        show(&mut c, "struct bstr (*)(struct bstr, int, ...)"),
        "ptr<fn(struct bstr, int:i32, ...) -> struct bstr>"
    );
    assert_eq!(
        show(&mut c, "void (*(*)(int))(void)"),
        "ptr<fn(int:i32) -> ptr<fn() -> void>>"
    );
    assert_eq!(show(&mut c, "int ()"), "fn(?) -> int:i32");
    assert_eq!(
        show(&mut c, "void (*)(void) __attribute__((noreturn))"),
        "ptr<fn() -> void noreturn>"
    );
    assert_eq!(
        show(
            &mut c,
            "const union mpv_node::(unnamed at ../x/client.h:765:5) *"
        ),
        "ptr<const union (anonymous at ../x/client.h:765:5)>"
    );
    assert_eq!(show(&mut c, "va_list"), "array<struct __va_list_tag; 1>");
    assert_eq!(show(&mut c, "_Atomic(bool)"), "_Atomic<_Bool:u8>");
    assert!(matches!(c.parse("int[n]").ty, Type::Unsupported { .. }));
    assert!(matches!(
        c.parse("long double").ty,
        Type::Unsupported { .. }
    ));
    assert!(matches!(c.parse("mystery_t").ty, Type::Unsupported { .. }));
}

#[test]
fn prints_c_type_names() {
    let mut c = TypeCtx::new(x86_64());
    for s in [
        "int (*)[4]",
        "char *const[3]",
        "void (*(*)(int))(void)",
        "const char *",
        "int",
    ] {
        let t = c.parse(s);
        let back = to_c(&t).unwrap();
        assert_eq!(c.parse(&back), t, "{s} -> {back}");
    }
}

/// The reason a spelling is refused, or the type it reads as.
fn reason(ctx: &mut TypeCtx, s: &str) -> String {
    match ctx.parse(s).ty {
        Type::Unsupported { reason, .. } => reason,
        t => format!("read as {t}"),
    }
}

#[test]
fn names_every_spelling_it_reads() {
    let mut c = TypeCtx::new(x86_64());
    assert_eq!(show(&mut c, "__int128"), "__int128:i128");
    assert_eq!(show(&mut c, "unsigned __int128"), "unsigned __int128:u128");
    assert_eq!(show(&mut c, "int[]"), "array<int:i32; ?>");
    assert_eq!(show(&mut c, "int (...)"), "fn(...) -> int:i32");
    for s in [
        "volatile int *restrict",
        "_Bool",
        "double",
        "_Atomic(int)",
        "int (*)(int, ...)",
    ] {
        let t = c.parse(s);
        let back = to_c(&t).unwrap();
        assert_eq!(c.parse(&back), t, "{s} -> {back}");
    }
    assert_eq!(TagKind::from_keyword("class"), None);
}

#[test]
fn typedefs_that_conflict_or_loop_are_refused() {
    let mut c = TypeCtx::new(x86_64());
    c.add_typedef("same_t", "int");
    c.add_typedef("same_t", "int");
    assert_eq!(show(&mut c, "same_t"), "int:i32");
    for spelling in ["int", "long", "short"] {
        c.add_typedef("two_t", spelling);
    }
    assert_eq!(
        reason(&mut c, "two_t"),
        "typedef `two_t` has conflicting definitions: int / long / short"
    );
    c.add_typedef("loop_t", "loop_t *");
    assert_eq!(
        reason(&mut c, "loop_t"),
        "typedef `loop_t`: typedef `loop_t` refers to itself"
    );
    c.add_tag(TagKind::Struct, "both");
    c.add_typedef_tag(TagKind::Struct, "both");
    assert_eq!(
        reason(&mut c, "struct both"),
        "`both` names both a tag and a typedef'd anonymous tag"
    );
    let mut narrow = TypeCtx::new(Target {
        int128_bits: None,
        ..x86_64()
    });
    assert_eq!(
        reason(&mut narrow, "__int128"),
        "__int128 on a target without it"
    );
}

#[test]
fn malformed_spellings_say_why() {
    let mut c = TypeCtx::new(x86_64());
    c.add_typedef("size_t", "unsigned long");
    for (s, why) in [
        ("int)", "unexpected RParen after type"),
        ("_Atomic int", "expected LParen, found Some(Ident(\"int\"))"),
        ("_Complex double", "`_Complex` types are not represented"),
        ("size_t int", "type specifiers mixed with a named type"),
        ("const", "no type specifier"),
        ("*", "no type specifier"),
        (
            "struct *",
            "expected a tag name after `struct`, found Some(Star)",
        ),
        (
            "signed unsigned",
            "unrecognised builtin type `signed unsigned`",
        ),
        ("short long", "unrecognised builtin type `short long`"),
        ("void int", "unrecognised builtin type `void int`"),
        ("int x", "unexpected Ident(\"x\") after type"),
        ("int (*)(int; ", "unexpected `;` in type"),
        (
            "int (*)(int x)",
            "expected `,` or `)` in parameters, found Some(Ident(\"x\"))",
        ),
        ("int __attribute__((packed))", "type attribute `packed`"),
        ("int __attribute__((x)", "unbalanced attribute"),
    ] {
        assert_eq!(reason(&mut c, s), why, "{s}");
    }
}

#[test]
fn a_qualifier_on_a_typedef_adds_to_its_own() {
    let mut c = TypeCtx::new(x86_64());
    c.add_typedef("plain_t", "int *");
    for (own, outer) in [
        ("const", "const"),
        ("volatile", "volatile"),
        ("restrict", "restrict"),
    ] {
        c.add_typedef(&format!("{own}_t"), &format!("int *{own}"));
        let want = c.parse(&format!("int *{own}"));
        assert_eq!(c.parse(&format!("{own}_t")), want);
        assert_eq!(c.parse(&format!("{outer} plain_t")), want);
    }
    assert_eq!(c.parse("volatile const_t"), c.parse("int *const volatile"));
}

#[test]
fn a_typedef_named_bool_is_the_type_it_names() {
    let mut c = TypeCtx::new(x86_64());
    assert_eq!(show(&mut c, "bool"), "_Bool:u8");
    let mut own = TypeCtx::new(x86_64());
    own.add_typedef("bool", "int");
    assert_eq!(show(&mut own, "bool"), "int:i32");
}

#[test]
fn only_noreturn_is_read_of_a_function_types_attributes() {
    let mut c = TypeCtx::new(x86_64());
    for a in ["(noreturn)", "((__noreturn__))"] {
        let t = c.parse(&format!("void (int) __attribute__({a})"));
        assert!(matches!(&t.ty, Type::Function(f) if f.noreturn), "{t}");
    }
    assert_eq!(
        reason(&mut c, "void (int) __attribute__((cdecl))"),
        "type attribute `cdecl`"
    );
}

#[test]
fn walk_visits_what_a_function_type_takes_and_returns() {
    let mut c = TypeCtx::new(x86_64());
    let mut seen = Vec::new();
    walk(&c.parse("char (*)(short *, int[2])"), &mut |t| {
        seen.push(t.to_string());
    });
    assert_eq!(seen.len(), 7, "{seen:?}");
    assert_eq!(seen.iter().filter(|t| *t == "short:i16").count(), 1);
}
