//! `tests/fixtures/constructs`: the C constructs `achates emit` represents
//! and the ones it refuses, with the reason for each refusal. The emitted
//! project must build, and every function must dump as text and JSON.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::compdb;
use crate::emit::{self, Options};
use crate::{dump, frontend, survey, tools};

const FILES: [(&str, &str, &str); 8] = [
    (
        "constructs.c",
        include_str!("../../tests/fixtures/constructs/constructs.c"),
        "-std=gnu11 -O1",
    ),
    (
        "floats.c",
        include_str!("../../tests/fixtures/constructs/floats.c"),
        "-O1 -fno-signed-zeros",
    ),
    (
        "fast.c",
        include_str!("../../tests/fixtures/constructs/fast.c"),
        "-O1 -ffast-math",
    ),
    (
        "edges.c",
        include_str!("../../tests/fixtures/constructs/edges.c"),
        "-std=c11 -O1",
    ),
    (
        "rare.c",
        include_str!("../../tests/fixtures/constructs/rare.c"),
        "-std=gnu11 -O1",
    ),
    (
        "rare_too.c",
        include_str!("../../tests/fixtures/constructs/rare_too.c"),
        "-std=gnu11 -O1",
    ),
    // Not units: the database's `*.c` leaves them out.
    (
        "rare.h",
        include_str!("../../tests/fixtures/constructs/rare.h"),
        "",
    ),
    (
        "rare_system.h",
        include_str!("../../tests/fixtures/constructs/rare_system.h"),
        "",
    ),
];

fn fixture() -> PathBuf {
    let dir = std::env::temp_dir().join(format!("achates-constructs-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut units = Vec::new();
    for (name, text, flags) in FILES {
        std::fs::write(dir.join(name), text).unwrap();
        units.push(format!(
            r#"{{"directory": "{}", "file": "{name}", "command": "cc {flags} -c {name}"}}"#,
            dir.display()
        ));
    }
    std::fs::write(
        dir.join("compile_commands.json"),
        format!("[{}]", units.join(",")),
    )
    .unwrap();
    dir
}

/// Each function's line of the summary, by name: `emitted`, or `not
/// emitted:` and the reasons.
fn outcomes(summary: &str) -> BTreeMap<String, String> {
    summary
        .lines()
        .filter_map(|l| {
            let (_, rest) = l.split_once(".c:").or_else(|| l.split_once(".h:"))?;
            let (_, rest) = rest.split_once(' ')?;
            let (name, what) = rest.split_once(": ")?;
            Some((name.to_owned(), what.to_owned()))
        })
        .collect()
}

const REFUSED: [(&str, &str); 44] = [
    (
        "nan_tests",
        "compiler builtin `__builtin_isinf` is not modelled",
    ),
    (
        "popcount",
        "compiler builtin `__builtin_popcount` is not modelled",
    ),
    ("scalar_braces", "initialiser used as a value"),
    (
        "anonymous_bits",
        "member `inner` of struct (anonymous at constructs.c:120:5): bit-field of a record without a C name, whose layout clang was not asked",
    ),
    (
        "bits_of_value",
        "bit-field `b` of struct bits read from a record that is a value",
    ),
    (
        "sizeofs",
        "layout: type unsupported-type(`int[n > 0 && n < 5 ? n : 1]`: unexpected `>` in type) has no size; UnaryExprOrTypeTraitExpr: operand type unsupported-type(`int[n > 0 && n < 5 ? n : 1]`: unexpected `>` in type) cannot be named at file scope, so its value cannot be asked of clang",
    ),
    (
        "goto_loop",
        "goto that is not a forward jump out to a label of an enclosing block; goto outside any statement it can leave",
    ),
    ("nested_switch", "CaseStmt: GNU case range `case a ... b`"),
    (
        "math_call",
        "an expression whose operands C does not sequence may interfere, so its value could depend on the compiler's order",
    ),
    (
        "stmt_expr",
        "StmtExpr: GNU statement expression `({ ... })`",
    ),
    (
        "wide_string",
        "expression used as an object that Achates does not treat as one",
    ),
    ("choose", "ChooseExpr: `__builtin_choose_expr`"),
    (
        "thread_counter",
        "VarDecl: thread-local variable; expression used as an object that Achates does not treat as one",
    ),
    (
        "block_extern",
        "VarDecl: clang attribute `parentDeclContextId` is not understood; expression used as an object that Achates does not treat as one",
    ),
    (
        "real_part",
        "type unsupported-type(`_Complex double`: `_Complex` types are not represented) has no Lean counterpart; layout: type unsupported-type(`_Complex double`: `_Complex` types are not represented) has no size; type unsupported-type(``: function without a function type) has no Lean counterpart; expression used as an object that Achates does not treat as one",
    ),
    (
        "label_address",
        "AddrLabelExpr: address of a label (`&&label`); IndirectGotoStmt: computed goto (`goto *p`)",
    ),
    ("generic", "GenericSelectionExpr: `_Generic` selection"),
    ("inline_asm", "GCCAsmStmt: inline assembly"),
    (
        "fast_scale",
        "floating-point arithmetic compiled with -ffast-math",
    ),
    ("switch_no_block", "switch whose body is not a block"),
    (
        "switch_stmt_first",
        "statement before the first case label of a switch",
    ),
    (
        "nested_case",
        "case label nested inside a statement of its switch",
    ),
    (
        "label_in_if",
        "label that is not directly in a block; goto that is not a forward jump out to a label of an enclosing block; goto outside any statement it can leave",
    ),
    ("aligned_local", "attribute on local `a`"),
    ("atomic_swap", "atomic operation __c11_atomic_exchange"),
    (
        "local_assert",
        "StaticAssertDecl: declaration kind StaticAssertDecl is not represented",
    ),
    (
        "local_extern",
        "VarDecl: clang attribute `parentDeclContextId` is not understood; expression used as an object that Achates does not treat as one",
    ),
    (
        "incomplete_extern",
        "object `only_incomplete` is defined outside the selection: no layout for struct never_defined",
    ),
    (
        "local_offset",
        "RecordDecl: struct, union or enum declared inside a function (its name would shadow file scope); OffsetOfExpr: `offsetof`: clang could not evaluate it: offsetof of incomplete type 'struct loc'",
    ),
    (
        "tail_call",
        "AttributedStmt: statement attributes [\"MustTail\"]",
    ),
    ("atomic_add", "atomic operation __atomic_fetch_add"),
    (
        "complex_add",
        "layout: type unsupported-type(`_Complex double`: `_Complex` types are not represented) has no size; ImplicitCastExpr: cast kind FloatingRealToComplex; type unsupported-type(`_Complex double`: `_Complex` types are not represented) has no Lean counterpart; store of a value without a type; load of a value without a type; operator on unsupported-type(`_Complex double`: `_Complex` types are not represented); expression used as an object that Achates does not treat as one",
    ),
    (
        "long_double_inc",
        "type unsupported-type(`long double`: `long double` (x87 80-bit extended format) is not represented) has no Lean counterpart; layout: type unsupported-type(`long double`: `long double` (x87 80-bit extended format) is not represented) has no size; type unsupported-type(``: function without a function type) has no Lean counterpart; parameter `x` without storage; load of a value without a type; increment of unsupported-type(`long double`: `long double` (x87 80-bit extended format) is not represented); store of a value without a type; conversion from unsupported-type(`long double`: `long double` (x87 80-bit extended format) is not represented) to int:i32",
    ),
    (
        "no_prototype",
        "call through a function type without a prototype; call of something that is not a function with a prototype",
    ),
    (
        "two_externals",
        "an expression whose operands C does not sequence may interfere, so its value could depend on the compiler's order",
    ),
    (
        "packed_nested_initialiser",
        "initialiser of a record or array in a packed record",
    ),
    (
        "write_beside_read",
        "an expression whose operands C does not sequence may interfere, so its value could depend on the compiler's order",
    ),
    (
        "members_that_meet",
        "an expression whose operands C does not sequence may interfere, so its value could depend on the compiler's order",
    ),
    (
        "empty_union",
        "union initialiser Achates cannot match to a member",
    ),
    (
        "through_elsewhere",
        "object `to_that`: object `to_elsewhere`: object `elsewhere` is defined outside the selection: no layout for struct opaque",
    ),
    (
        "packed_float_write",
        "store of a floating value to a member of a packed record",
    ),
    (
        "depends_on_unit",
        "defined differently in rare.c and rare_too.c",
    ),
    (
        "use_undecided",
        "`undecided` is declared with two types: I32 → M I32 and I64 → M I64",
    ),
    (
        "use_undecided_too",
        "`undecided` is declared with two types: I32 → M I32 and I64 → M I64",
    ),
];

#[test]
fn constructs_are_emitted_or_refused_with_their_reason() {
    let dir = fixture();
    let entries = compdb::load(&dir.join("compile_commands.json")).unwrap();
    let picked = compdb::select(&entries, "*.c").unwrap();
    let opts = Options {
        out: dir.join("lean"),
        name: "Fix".into(),
        runtime: Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"),
    };
    let summary = emit::run(&picked, &[], &opts).unwrap();
    let got = outcomes(&summary);
    assert_eq!(got.len(), 166, "{summary}");
    for (name, what) in &got {
        let want = REFUSED
            .iter()
            .find(|r| r.0 == name)
            .map_or_else(|| "emitted".to_owned(), |r| format!("not emitted: {}", r.1));
        assert_eq!(what, &want, "{name}");
    }
    for assumption in [
        "sequential-atomics: ",
        "signed-zeros: ",
        // `volatile_beside_call`: the pointer reaches an outside function.
        "external-order: ",
    ] {
        assert!(summary.contains(assumption), "{summary}");
    }

    tools::build_runtime(&opts.runtime).unwrap();
    let out = Command::new(tools::lake())
        .args(["build", "--wfail"])
        .current_dir(&opts.out)
        .env("PATH", tools::path_with_lean())
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Every function dumps, and the survey lists it.
    let mut dumped = 0;
    for e in &picked {
        let loaded = frontend::load(e, true).unwrap();
        for f in &loaded.tu.functions {
            assert!(dump::function(f, &loaded.tu).contains(&f.name));
            let json: serde_json::Value =
                serde_json::from_str(&dump::json(f, &loaded.tu).unwrap()).unwrap();
            assert!(json.is_object(), "{}", f.name);
            dumped += 1;
        }
    }
    assert!(dumped >= got.len());
    let survey = |file: &str| {
        let picked = compdb::select(&entries, file).unwrap();
        survey::render(&survey::run(&picked, true).unwrap())
    };
    let listed = survey("constructs.c");
    assert!(listed.contains("atomic_bump"), "{listed}");
    // A header function with two bodies is seen in both units.
    for file in ["rare.c", "rare_too.c"] {
        let listed = survey(file);
        assert!(listed.contains("depends_on_unit"), "{listed}");
    }
    let _ = std::fs::remove_dir_all(dir);
}
