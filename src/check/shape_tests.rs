//! How the check calls a function, decided from its parameters' types and
//! what its body does with them: a table row per C form.

#![expect(
    clippy::unwrap_used,
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use std::fmt::Write as _;

use super::shape::{Plan, Shape, Shapes};
use super::stream::{called_member, wires};
use crate::emit::order::for_each_expr;
use crate::emit::{self, Analysis};
use crate::tests::fixture;

fn analysis(c: &str) -> Analysis {
    let (_dir, entries) = fixture(&[("main.c", c)]);
    emit::analyse(&entries.iter().collect::<Vec<_>>(), &[]).unwrap()
}

fn plan(a: &Analysis, name: &str) -> Result<Plan, Vec<String>> {
    let row = a.rows.iter().find(|r| r.name == name).unwrap();
    Shapes::new(a).plan(&row.key)
}

/// The name of a shape, and of what it points to.
fn brief(s: &Shape) -> String {
    let debug = format!("{s:?}");
    let name = debug.split([' ', '(', '{']).next().unwrap().to_owned();
    match s {
        Shape::Ptr { pointee, .. } => format!("{name} {}", brief(pointee)),
        _ => name,
    }
}

/// The shapes of the parameters of `name`, or why it cannot be called.
fn params(a: &Analysis, name: &str) -> String {
    match plan(a, name) {
        Ok(p) => p
            .params
            .iter()
            .map(|(_, s)| brief(s))
            .collect::<Vec<_>>()
            .join(", "),
        Err(why) => why.join("; "),
    }
}

/// What a `char **` can be depends on every use the body makes of it: a
/// list that is indexed, a cursor that is read and moved, or a slot that is
/// only written. One use that is none of those and it is refused, whatever
/// the function does with its other parameters.
#[test]
fn a_pointer_to_strings_is_what_its_uses_make_it() {
    const LIST: &str = "StrList";
    const CURSOR: &str = "Ptr CStr";
    const SLOT: &str = "Ptr Slot";
    let uses = [
        ("return **p;", LIST),
        ("return *p[0];", LIST),
        ("return *p[1];", LIST),
        ("return **(p + 1);", LIST),
        ("return **(1 + p);", LIST),
        ("return **(p - 1);", LIST),
        ("p++; return 0;", LIST),
        ("--p; return 0;", LIST),
        ("p += 1; return 0;", LIST),
        ("*p += 1; return 0;", CURSOR),
        ("(*p)++; return 0;", CURSOR),
        ("p[0]++; return 0;", CURSOR),
        ("*p = 0; return 0;", SLOT),
        ("p[0] = 0; return 0;", SLOT),
        ("return !p;", SLOT),
        ("return p && 1;", SLOT),
        ("return 1 || p;", SLOT),
        ("return p == 0;", SLOT),
        ("return 0 != p;", SLOT),
        ("_Bool b = p; return b;", SLOT),
    ];
    let mut c = "int g(char **p);\nchar **k;\n".to_owned();
    for (i, (body, _)) in uses.iter().enumerate() {
        writeln!(c, "int own{i}(char **p) {{ {body} }}").unwrap();
        writeln!(c, "int other{i}(char **p, char **q) {{ k = q; {body} }}").unwrap();
    }
    c.push_str("int hands(char **p) { return g(p); }\n");
    let a = analysis(&c);
    let refused = "parameter type: ptr<ptr<char:i8>>: a pointer to a pointer that the function reads or passes on";
    for (i, (body, want)) in uses.iter().enumerate() {
        assert_eq!(params(&a, &format!("own{i}")), *want, "{body}");
        assert_eq!(params(&a, &format!("other{i}")), refused, "{body}");
    }
    assert_eq!(params(&a, "hands"), refused);
}

#[test]
fn a_pointer_to_one_object_is_not_an_array() {
    let a = analysis(
        "struct s { int x; };
int *k;
int one(int *p) { return *p; }
int next(int *p) { return p[1]; }
int kept(int *p) { k = p; return 0; }
int member(struct s *p) { return p->x; }
int members(struct s *p) { return p[1].x; }
",
    );
    let array = |t: &str| {
        format!("parameter type: ptr<{t}>: a pointer used as an array without an evident length")
    };
    assert_eq!(params(&a, "one"), "Ptr Int");
    assert_eq!(params(&a, "next"), array("int:i32"));
    assert_eq!(params(&a, "kept"), array("int:i32"));
    assert_eq!(params(&a, "member"), "Ptr Struct");
    // Of records there is an array then, and what reads past it is not
    // compared.
    assert_eq!(params(&a, "members"), "Items");
}

/// A `void *` is a talloc parent when all a function does with it, or the
/// functions it calls do, is hand it to talloc as one.
#[test]
fn a_talloc_parent_is_known_by_where_it_goes() {
    let a = analysis(
        "void *ta_alloc_size(void *parent, unsigned long size);
void *ta_steal_(void *parent, void *child);
void *direct(void *p) { return ta_alloc_size(p, 1); }
void *through(void *p) { return direct(p); }
void *chars(char *p) { return ta_alloc_size(p, 1); }
void *through_chars(void *p) { return chars(p); }
void *child(void *p) { return ta_steal_(0, p); }
void *tested(void *p) { return p ? ta_alloc_size(p, 1) : 0; }
int unused(void *p) { return 0; }
",
    );
    for (name, want) in [
        ("direct", "TallocCtx"),
        ("through", "TallocCtx"),
        ("chars", "CStr"),
        ("through_chars", "Bytes"),
        ("child", "Bytes"),
        ("tested", "Bytes"),
        ("unused", "Bytes"),
    ] {
        assert_eq!(params(&a, name), want, "{name}");
    }
}

#[test]
fn a_buffer_given_to_talloc_is_owned() {
    let a = analysis(
        "struct buf { char *start; int n; };
void ta_free(void *p);
void keep(void *p);
void frees(int x, struct buf b) { ta_free(b.start); }
void keeps(int x, struct buf b) { keep(b.start); }
void behind(int x, struct buf *b) { ta_free(b->start); }
void other(struct buf b, char *p) { ta_free(p); }
",
    );
    let owned = |name: &str| {
        plan(&a, name)
            .unwrap()
            .owned
            .into_iter()
            .collect::<Vec<_>>()
    };
    assert_eq!(owned("frees"), [1]);
    for name in ["keeps", "behind", "other"] {
        assert_eq!(owned(name), <[usize; 0]>::default(), "{name}");
    }
}

/// Only the record mpv declares is its byte string.
#[test]
fn a_bstr_is_known_by_its_name_and_its_members() {
    for (record, want) in [
        (
            "struct bstr { unsigned char *start; unsigned long len; }",
            "Bstr",
        ),
        (
            "struct text { unsigned char *start; unsigned long len; }",
            "Struct",
        ),
        (
            "struct bstr { unsigned char *begin; unsigned long len; }",
            "Struct",
        ),
        (
            "struct bstr { unsigned char *start; unsigned long size; }",
            "Struct",
        ),
        (
            "struct bstr { unsigned short *start; unsigned long len; }",
            "Struct",
        ),
        ("struct bstr { unsigned char *start; long len; }", "Struct"),
        (
            "struct bstr { unsigned char *start; unsigned len; }",
            "Struct",
        ),
        (
            "struct bstr { unsigned long start; unsigned long len; }",
            "Struct",
        ),
    ] {
        let a = analysis(&format!(
            "typedef {record} t;\nint f(t b) {{ return 0; }}\n"
        ));
        assert_eq!(params(&a, "f"), want, "{record}");
    }
}

/// The check makes the arguments of a format, which has to be the last
/// named parameter and to reach `vsnprintf` or `vsscanf`.
#[test]
fn variadic_arguments_need_a_format_just_before_them() {
    let a = analysis(
        "#include <stdarg.h>
#include <stdio.h>
int list(char *d, const char *f, va_list ap) { return vsnprintf(d, 1, f, ap); }
int scan(const char *s, const char *f, va_list ap) { return vsscanf(s, f, ap); }
int early(const char *f, va_list ap, int n) { return vsnprintf(0, 0, f, ap); }
int lone(va_list ap) { return vsnprintf(0, 0, \"\", ap); }
int number(int n, va_list ap) { return vsnprintf(0, 0, \"\", ap); }
int neither(const char *f, va_list ap) { return 0; }
",
    );
    assert_eq!(params(&a, "list"), "CStr, Format, VaList");
    assert_eq!(params(&a, "scan"), "CStr, Format, VaList");
    for name in ["early", "lone", "number", "neither"] {
        assert!(
            params(&a, name).starts_with("variadic arguments: "),
            "{name}"
        );
    }
}

/// `struct stream` with the members the check knows it by and `more`.
fn stream(more: &str) -> String {
    format!(
        "enum e {{ A, B }};
struct stream {{
    int (*fill_buffer)(struct stream *s); int (*seek)(struct stream *s); void *priv; void *log; long pos;
    unsigned buf_start, buf_cur, buf_end, buffer_mask; unsigned char *buffer; {more}
}};
int f(struct stream *s) {{ return 0; }}
"
    )
}

#[test]
fn a_stream_member_gets_a_value_by_its_type() {
    for (member, want) in [
        ("unsigned x : 2;", Some("Bits")),
        ("_Bool x : 1;", Some("Bits")),
        ("int x : 2;", None),
        ("_Bool x;", None),
        ("enum e x;", Some("Int")),
        ("short x;", Some("Int")),
        ("enum e x : 2;", None),
        ("float x;", None),
        ("char *x;", Some("Str")),
        ("unsigned char *x;", Some("Null")),
        ("void *x;", Some("Null")),
        ("int (*x)(void);", Some("Fn")),
    ] {
        let a = analysis(&stream(member));
        let got = match plan(&a, "f") {
            Ok(p) => {
                let Some((_, Shape::Stream(st))) = p.params.first() else {
                    panic!("{member}: not a stream")
                };
                let role = format!("{:?}", st.members.last().unwrap().role);
                Some(role.split(' ').next().unwrap().to_owned())
            }
            Err(why) => {
                assert!(why.concat().contains("member `x` has a type"), "{why:?}");
                None
            }
        };
        assert_eq!(got.as_deref(), want, "{member}");
    }
}

/// A record that lacks a member mpv's has, or has another name, is a plain
/// one, whose callbacks the check has no value for.
#[test]
fn another_record_is_not_a_stream() {
    let whole = stream("");
    for c in [
        whole.replace("void *log;", ""),
        whole.replace("struct stream", "struct other"),
        whole.replace("struct stream", "union stream"),
    ] {
        let a = analysis(&c);
        assert!(!params(&a, "f").starts_with("Stream"), "{c}");
    }
    assert_eq!(params(&analysis(&whole), "f"), "Stream");
}

/// A callback is known when the file stores one function of its own there,
/// and only in a stream.
#[test]
fn a_streams_callbacks_are_those_its_file_stores() {
    let c = format!(
        "{}struct other {{ int (*seek)(struct stream *s); int (*fill_buffer)(struct stream *s); }};
int outside(struct stream *s);
void one(struct stream *s, struct other *o) {{ s->fill_buffer = f; o->seek = f; }}
void again(struct stream *s) {{ s->fill_buffer = f; }}
",
        stream("int (*a)(struct stream *s); int (*b)(struct stream *s);")
    );
    let members = |c: &str| {
        let a = analysis(c);
        let key = &a.rows.iter().find(|r| r.name == "f").unwrap().key;
        let (_, tu, _) = a.function(key).unwrap();
        wires(&a, key, tu)
            .into_iter()
            .map(|w| format!("{} = {}", w.member, w.function))
            .collect::<Vec<_>>()
    };
    assert_eq!(members(&c), ["fill_buffer = f"]);
    let more = "int g(struct stream *s) { return 1; }
void two(struct stream *s) { s->fill_buffer = g; s->a = g; s->b = outside; }
";
    assert_eq!(members(&format!("{c}{more}")), ["a = g"]);
}

/// A call through a member is a callback's only when the member is a
/// stream's.
#[test]
fn a_callback_is_called_through_a_stream() {
    let c = format!(
        "{}struct other {{ int (*seek)(struct stream *s); }};
void calls(struct stream *s, struct other *o, int (*p)(struct stream *)) {{
    f(s); p(s); o->seek(s); s->fill_buffer(s); ((int (*)(struct stream *))s->seek)(s);
}}
",
        stream("")
    );
    let a = analysis(&c);
    let key = &a.rows.iter().find(|r| r.name == "calls").unwrap().key;
    let (f, _, _) = a.function(key).unwrap();
    let mut called = Vec::new();
    for_each_expr(&f.body, &mut |e| {
        called.extend(called_member(e).map(str::to_owned));
    });
    assert_eq!(called, ["fill_buffer", "seek"]);
}

#[test]
fn any_looks_into_every_shape_that_holds_others() {
    let text = || Shape::CStr;
    let array = |elem| Shape::Array {
        elem: Box::new(elem),
        len: 1,
        elem_size: 8,
    };
    let list = |elem| Shape::List {
        elem: Box::new(elem),
    };
    let ptr = |pointee| Shape::Ptr {
        pointee: Box::new(pointee),
        size: 8,
        align: 8,
    };
    let record =
        analysis("struct s { int n; char *text; };\nint f(struct s *p) { return p->n; }\n");
    let own = analysis(&format!(
        "struct priv {{ char *text; }};\n{}",
        stream("").replace("return 0;", "struct priv *p = s->priv; return !p->text;")
    ));
    let of = |a: &Analysis| plan(a, "f").unwrap();
    let is_text = |s: &Shape| *s == Shape::CStr;
    for s in [text(), array(text()), list(text()), ptr(text())] {
        assert!(s.any(&is_text), "{s:?}");
    }
    assert!(!ptr(Shape::Bool).any(&is_text));
    assert!(of(&record).any(&is_text));
    assert!(of(&own).any(&is_text));
    assert!(!of(&analysis(&stream(""))).any(&is_text));
}

/// The harness opens a stream with the file's own opener, when it has one.
#[test]
fn a_stream_is_opened_by_a_function_of_the_selection() {
    let opener = "struct bstr { unsigned char *start; unsigned long len; };
int stream_bstr_open2(struct stream *s, void *args, struct bstr data) { return 0; }
";
    let helpers = |c: &str| plan(&analysis(c), "f").unwrap().helpers().len();
    assert_eq!(helpers(&stream("")), 0);
    assert_eq!(helpers(&format!("{}{opener}", stream(""))), 1);
}
