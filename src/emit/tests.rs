//! Fidelity tests: every `t_*` function of `tests/fixtures/fidelity.c` is
//! run as compiled C and as emitted Lean, and the results are compared.
//! One emission and one Lake build serve all cases.

#![expect(
    clippy::expect_used,
    clippy::panic,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use crate::compdb;
use crate::emit::{self, Options};
use crate::tools;

#[derive(Debug, Clone, Copy)]
enum Expect {
    /// The Lean result is `ok` with the value the compiled C returns,
    /// whatever `Adjacency` answers.
    SameAsC,
    /// C compares a pointer one past the end of an object with a pointer
    /// to another: the Lean result depends on `Adjacency`'s answer, and the
    /// compiled C's result is the Lean result for one of the answers.
    OneLayout,
    /// C gives the execution no meaning; Lean reports undefined behaviour
    /// with a reason containing this text.
    Ub(&'static str),
    /// Lean stops with a result starting with this text.
    Stops(&'static str),
}

struct Outcome {
    c: BTreeMap<String, String>,
    /// Per case, the Lean result when `Adjacency` always answers `false`,
    /// and when it always answers `true`.
    lean: BTreeMap<String, (String, String)>,
}

fn sh(cmd: &mut Command, what: &str) -> Result<String, String> {
    let out = cmd
        .env("PATH", tools::path_with_lean())
        .output()
        .map_err(|e| format!("{what}: {e}"))?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(format!(
            "{what} failed:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn parse(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter_map(|l| l.split_once(' '))
        .map(|(a, b)| (a.to_owned(), b.to_owned()))
        .collect()
}

/// Emits `source` as a project named `Fix` under a fresh directory and
/// returns the directory and the summary.
pub(super) fn emit_fixture(tag: &str, source: &str) -> Result<(PathBuf, String), String> {
    let dir = std::env::temp_dir().join(format!("achates-emit-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    std::fs::write(dir.join("fidelity.c"), source).map_err(|e| e.to_string())?;
    let db = dir.join("compile_commands.json");
    let entry = format!(
        r#"[{{"directory": "{}", "file": "fidelity.c", "command": "cc -std=c11 -O1 -c fidelity.c"}}]"#,
        dir.display()
    );
    std::fs::write(&db, entry).map_err(|e| e.to_string())?;
    let entries = compdb::load(&db).map_err(|e| format!("{e:#}"))?;
    let picked = compdb::select(&entries, "fidelity.c").map_err(|e| format!("{e:#}"))?;
    let opts = Options {
        out: dir.join("lean"),
        name: "Fix".into(),
        runtime: Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"),
    };
    let summary = emit::run(&picked, &[], &opts).map_err(|e| format!("{e:#}"))?;
    Ok((dir, summary))
}

const RENDER: &str = r#"import Fix
open Achates
def never : Adjacency := ⟨fun _ _ _ _ => false⟩
def always : Adjacency := ⟨fun _ _ _ _ => true⟩
def render (r : Except Err I64) : String :=
  match r with
  | .ok v => s!"ok {v}"
  | .error (.ub m) => s!"ub {m}"
  | .error (.assertFail e _ _ _) => s!"assert {e}"
  | .error .abort => "abort"
  | .error (.unsupported m) => s!"unsupported {m}"
  | .error .outOfFuel => "fuel"
def main : IO Unit := do
"#;

fn run_all() -> Result<Outcome, String> {
    let source = include_str!("../../tests/fixtures/fidelity.c");
    let (dir, summary) = emit_fixture("fidelity", source)?;
    let mut lean = BTreeMap::new();
    let mut runner = RENDER.to_owned();
    for (name, _) in CASES {
        if summary.contains(&format!(" {name}: emitted")) {
            for answer in ["never", "always"] {
                let _ = writeln!(
                    runner,
                    "  IO.println s!\"{name}/{answer} {{render (letI : Adjacency := {answer}; (do Fix.Statics.init; Fix.Fidelity_c.{name} 10000 : M I64)).eval}}\""
                );
            }
        } else {
            let why = summary
                .lines()
                .find(|l| l.contains(&format!(" {name}: ")))
                .unwrap_or("absent from the summary");
            let r = format!("refused {why}");
            lean.insert((*name).to_owned(), (r.clone(), r));
        }
    }
    let project = dir.join("lean");
    let externals =
        std::fs::read_to_string(project.join("Fix/Externals.lean")).map_err(|e| e.to_string())?;
    let runner = runner.replacen(
        "def main",
        &format!("{}def main", pointer_instances(&externals)),
        1,
    );
    std::fs::write(project.join("Run.lean"), runner).map_err(|e| e.to_string())?;
    tools::build_runtime(&Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"))
        .map_err(|e| format!("{e:#}"))?;
    sh(
        Command::new(tools::lake())
            .args(["build", "--wfail"])
            .current_dir(&project),
        "lake build of the emitted fixture",
    )?;
    let out = sh(
        Command::new(tools::lake())
            .args(["env", "lean", "--run", "Run.lean"])
            .current_dir(&project),
        "running the emitted fixture",
    )?;
    let ran = parse(&out);
    for (name, _) in CASES {
        if let (Some(f), Some(t)) = (
            ran.get(&format!("{name}/never")),
            ran.get(&format!("{name}/always")),
        ) {
            lean.insert((*name).to_owned(), (f.clone(), t.clone()));
        }
    }

    let mut main = String::from("#include <stdio.h>\n#include \"fidelity.c\"\nint main(void) {\n");
    for (name, _) in CASES.iter().filter(|c| matches!(c.1, SameAsC | OneLayout)) {
        let _ = writeln!(main, "    printf(\"{name} ok %lld\\n\", {name}());");
    }
    main.push_str("    return 0;\n}\n");
    main.push_str(OUTSIDE);
    std::fs::write(dir.join("main.c"), main).map_err(|e| e.to_string())?;
    sh(
        Command::new(tools::cc().map_err(|e| format!("{e:#}"))?)
            .args(["-std=c11", "-O1", "-o", "prog", "main.c"])
            .current_dir(&dir),
        "compiling the fixture",
    )?;
    let c = parse(&sh(
        &mut Command::new(dir.join("prog")),
        "running the compiled fixture",
    )?);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(Outcome { c, lean })
}

/// An instance of each class of calls through a pointer to a function the
/// fixture does not define (`Externals.lean`): no case makes such a call,
/// and one that did would stop as `unsupported`.
fn pointer_instances(externals: &str) -> String {
    let mut out = String::new();
    let mut lines = externals.lines();
    while let Some(l) = lines.next() {
        let Some(class) = l
            .strip_prefix("class ")
            .and_then(|r| r.strip_suffix(" where"))
            .filter(|c| c.contains("(*)"))
        else {
            continue;
        };
        let Some(sig) = lines.next().and_then(|c| c.trim().strip_prefix("call : ")) else {
            continue;
        };
        let _ = writeln!(
            out,
            "instance : Fix.{class} := ⟨fun{} => unsupported \"no function of the fixture\"⟩",
            " _".repeat(sig.matches('→').count())
        );
    }
    out
}

/// The objects `fidelity.c` declares and does not define, defined beside it
/// in the compiled C only.
const OUTSIDE: &str = "int fid_outside = 7;\nstruct ofs fid_outside_rec;\n";

fn check(name: &str) {
    static RUN: OnceLock<Result<Outcome, String>> = OnceLock::new();
    let outcome = match RUN.get_or_init(run_all) {
        Ok(o) => o,
        Err(e) => panic!("{e}"),
    };
    let expect = CASES.iter().find(|c| c.0 == name).expect("case listed").1;
    let (never, always) = outcome
        .lean
        .get(name)
        .map_or(("no result", "no result"), |(f, t)| {
            (f.as_str(), t.as_str())
        });
    let c = outcome.c.get(name).map_or("no result", String::as_str);
    if matches!(expect, OneLayout) {
        assert_ne!(
            never, always,
            "{name}: the Lean result does not depend on `Adjacency`"
        );
        assert!(
            c == never || c == always,
            "{name}: compiled C gives `{c}`, Lean `{never}` (never adjacent) or `{always}` (always adjacent)"
        );
        return;
    }
    for lean in [never, always] {
        match expect {
            SameAsC | OneLayout => assert_eq!(
                lean, c,
                "{name}: Lean (left) and compiled C (right) disagree"
            ),
            Ub(text) => assert!(
                lean.starts_with("ub ") && lean.contains(text),
                "{name}: expected undefined behaviour mentioning `{text}`, got `{lean}`"
            ),
            Stops(text) => assert!(
                lean.starts_with(text),
                "{name}: expected `{text}`, got `{lean}`"
            ),
        }
    }
}

macro_rules! cases {
    ($($name:ident => $expect:expr,)*) => {
        const CASES: &[(&str, Expect)] = &[$((stringify!($name), $expect),)*];
        $(#[test] fn $name() { check(stringify!($name)); })*
    };
}

use Expect::{OneLayout, SameAsC, Stops, Ub};

cases! {
    t_char_promotion => SameAsC,
    t_wrap_u8 => SameAsC,
    t_wrap_u16 => SameAsC,
    t_wrap_u32 => SameAsC,
    t_wrap_u64 => SameAsC,
    t_u16_mul_small => SameAsC,
    t_u16_mul_overflows_int => Ub("signed overflow in multiplication"),
    t_char_inc => SameAsC,
    t_uchar_compound => SameAsC,
    t_plain_char_is_signed => SameAsC,
    t_negate_unsigned => SameAsC,
    t_bitops => SameAsC,
    t_clz => SameAsC,
    t_clz_zero => Ub("__builtin_clz of 0"),
    t_signed_overflow => Ub("signed overflow in addition"),
    t_div_truncates => SameAsC,
    t_div_zero => Ub("division by zero"),
    t_int_min_div => Ub("signed overflow in division"),
    t_int_min_rem => Ub("MIN % -1"),
    t_negate_int_min => Ub("signed overflow in negation"),
    t_cmp_signed_unsigned => SameAsC,
    t_cmp_long_unsigned => SameAsC,
    t_shift_31 => SameAsC,
    t_shift_32 => Ub("shift by 32"),
    t_shift_negative_count => Ub("shift by -1"),
    t_shift_into_sign => Ub("signed overflow in left shift"),
    t_shift_right_negative => SameAsC,
    t_shift_count_is_long => SameAsC,
    t_short_circuit => SameAsC,
    t_conditional_side_effects => SameAsC,
    t_comma => SameAsC,
    t_for_break_continue => SameAsC,
    t_do_while_continue => SameAsC,
    t_nested_loops => SameAsC,
    t_infinite_loop => Stops("fuel"),
    t_switch => SameAsC,
    t_switch_in_loop => SameAsC,
    t_goto_cleanup => SameAsC,
    t_struct_through_pointer => SameAsC,
    t_struct_by_value => SameAsC,
    t_compound_literal => SameAsC,
    t_union => SameAsC,
    t_enum => SameAsC,
    t_array_sum => SameAsC,
    t_2d_array => SameAsC,
    t_pointer_difference => SameAsC,
    t_out_parameter => SameAsC,
    t_string_walk => SameAsC,
    t_reinterpret_bytes => SameAsC,
    t_reinterpret_struct => SameAsC,
    t_read_past_array => Ub("access of 4 bytes at offset 12 of an object of 12 bytes"),
    t_pointer_past_array => Ub("pointer arithmetic leaves the object"),
    t_uninitialised_local => Ub("uninitialised"),
    t_use_after_free => Ub("after its lifetime ended"),
    t_double_free => Ub("already freed"),
    t_null_dereference => Ub("null pointer"),
    t_write_string_literal => Ub("string literal"),
    t_recursion => SameAsC,
    t_mutual_recursion => SameAsC,
    t_function_pointer => SameAsC,
    t_function_pointer_table => SameAsC,
    t_null_function_pointer => Ub("call through a null pointer"),
    t_global_updated => SameAsC,
    t_global_table => SameAsC,
    t_static_local => SameAsC,
    t_global_string_pointers => SameAsC,
    t_memcpy => SameAsC,
    t_memmove_overlapping => SameAsC,
    t_memcpy_overlapping => Ub("memcpy between overlapping objects"),
    t_compare_functions => SameAsC,
    t_search_functions => SameAsC,
    t_memset => SameAsC,
    t_assert_fails => Stops("assert x == 2"),
    t_abort => Stops("abort"),
    t_float_to_int => SameAsC,
    t_float_to_int_out_of_range => Ub("does not fit"),
    t_int_to_float => SameAsC,
    t_u64_to_double => SameAsC,
    t_double_arithmetic => SameAsC,
    t_single_precision => SameAsC,
    t_float_compare => SameAsC,
    t_nested_members => SameAsC,
    t_bool => SameAsC,
    t_pointer_compound => SameAsC,
    t_char_literals => SameAsC,
    t_global_struct => SameAsC,
    t_unsigned_division => SameAsC,
    t_long_overflow => Ub("signed overflow in addition"),
    t_integer_pointer_round_trip => SameAsC,
    t_do_while_zero => SameAsC,
    t_conditional_pointer => SameAsC,
    t_sizeof => SameAsC,
    t_uninitialised_char => Stops("unsupported read of an uninitialised byte"),
    t_partly_initialised_struct_copy => SameAsC,
    t_misaligned_access => Ub("needs alignment 4"),
    t_address_as_integer => Stops("unsupported conversion of an object or function address"),
    t_va_sum => SameAsC,
    t_va_mixed => SameAsC,
    t_va_promotions => SameAsC,
    t_va_corresponding => SameAsC,
    t_va_copy => SameAsC,
    t_va_list_passed_on => SameAsC,
    t_va_struct_argument => SameAsC,
    t_va_past_end => Ub("va_arg past the last variadic argument"),
    t_va_wrong_type => Ub("va_arg of type int for an argument of type double"),
    t_va_long_as_long_long => Ub("va_arg of type unsigned long long for an argument of type long"),
    t_va_negative_as_unsigned => Ub("that it cannot represent"),
    t_va_int_as_pointer => Ub("va_arg of type int * for an argument of type int"),
    t_va_float => Ub("va_arg of type float for an argument of type double"),
    t_va_missing_end => Ub("did not va_end"),
    t_va_used_after_passing => Ub("passed to a function that read from it"),
    t_va_start_twice => Ub("va_start into a va_list that was not ended"),
    t_bits_layout => SameAsC,
    t_bits_each_field => SameAsC,
    t_bits_clear_each_field => SameAsC,
    t_bits_read => SameAsC,
    t_bits_sign => SameAsC,
    t_bits_truncate => SameAsC,
    t_bits_compound => SameAsC,
    t_bits_through_pointer => SameAsC,
    t_bits_static_init => SameAsC,
    t_bits_union => SameAsC,
    t_bits_whole_bytes => SameAsC,
    t_bits_partial_byte => Stops("unsupported bit-field in a byte never written"),
    t_bits_uninitialised_read => Stops("unsupported bit-field in a byte never written"),
    t_case_constant_expressions => SameAsC,
    t_static_forward_and_literals => SameAsC,
    t_static_literal_is_const => Ub("write to a string literal or a const object"),
    t_unnamed_enum_member => SameAsC,
    t_offsetof => SameAsC,
    t_offsetof_static => SameAsC,
    t_static_fold => SameAsC,
    t_outside_address => SameAsC,
    t_outside_read => Stops("unsupported read of a stored pointer's bytes as an integer"),
    t_outside_write_then_read => SameAsC,
    t_va_end_twice => Ub("va_end on an object that holds no va_list"),
    t_order_disjoint_members => SameAsC,
    t_order_allocation_beside_reads => SameAsC,
    t_order_two_allocations => SameAsC,
    t_order_indirect_readers => SameAsC,
    t_order_reread_kept => SameAsC,
    t_order_reread_binary => SameAsC,
    t_order_reread_changed => Stops("unsupported operands C does not sequence"),
    t_order_place_kept => SameAsC,
    t_order_place_moved => Stops("unsupported operands C does not sequence"),
    t_order_sum_kept => SameAsC,
    t_order_sum_changed => Stops("unsupported operands C does not sequence"),
    t_order_own_variable => SameAsC,
    t_atomic_add => SameAsC,
    t_atomic_add_wraps => SameAsC,
    t_packed_union_read => SameAsC,
    t_packed_union_write => SameAsC,
    t_packed_member => SameAsC,
    t_packed_initialiser => SameAsC,
    t_nan_bytes => Stops("unsupported store of a NaN"),
    t_va_qualified_pointer => Stops("unsupported va_arg of type const char * for an argument of type char *"),
    t_one_past_globals => OneLayout,
    t_one_past_locals => OneLayout,
    t_one_past_heap => OneLayout,
    t_one_past_answer_unused => SameAsC,
    t_distinct_objects => SameAsC,
    t_one_past_same_object => SameAsC,
}

fn refusal_of(tag: &str, source: &str, function: &str) -> String {
    let (dir, summary) = emit_fixture(tag, source).expect("emission runs");
    let _ = std::fs::remove_dir_all(dir);
    summary
        .lines()
        .find(|l| l.contains(&format!(" {function}: ")))
        .unwrap_or("")
        .to_owned()
}

#[test]
fn refuses_va_arg_of_a_struct() {
    let src = "#include <stdarg.h>\nstruct s { int a; };\nint f(int n, ...) { va_list ap; va_start(ap, n); struct s x = va_arg(ap, struct s); va_end(ap); return x.a; }\n";
    let line = refusal_of("variadic", src, "f");
    assert!(
        line.contains("not emitted") && line.contains("va_arg of type struct s"),
        "{line}"
    );
}

#[test]
fn refuses_operands_whose_order_matters() {
    let src = "static int g; static int bump(void) { return ++g; }\nint f(void) { return bump() - bump(); }\nint h(int i) { return i + i++; }\n";
    let f = refusal_of("order", src, "f");
    assert!(f.contains("not emitted") && f.contains("sequence"), "{f}");
    let h = refusal_of("order2", src, "h");
    assert!(h.contains("not emitted") && h.contains("sequence"), "{h}");
}

#[test]
fn orders_only_operands_whose_effects_cannot_meet() {
    let src = "#include <stdlib.h>\n#include <strings.h>\n\
        struct l { int *v; int n; void **k; };\n\
        union u { int a; int b; };\n\
        static int sink(int a, void *p) { free(p); return a; }\n\
        int *members(struct l *l) { return &l->v[l->n++]; }\n\
        int same_member(struct l *l) { return l->n + l->n++; }\n\
        int union_members(union u *p) { return p->a + p->b++; }\n\
        int two_pointers(struct l *l, struct l *m) { return l->n + m->n++; }\n\
        void alloc_beside_read(struct l *l) { l->k[l->n] = malloc(4); }\n\
        int alloc_beside_write(struct l *l) { return sink(l->n++, malloc(4)); }\n\
        static int pair(void *a, void *b) { free(a); free(b); return 0; }\n\
        int two_allocs(void) { return pair(malloc(1), malloc(2)); }\n\
        static int rd(int *x, int y, int z) { return *x + y + z; }\n\
        static int wr(int *x, int y, int z) { return ++*x + y + z; }\n\
        static int (*const fns[2])(int *, int, int) = {rd, wr};\n\
        int writer_behind_pointer(int *x) { return fns[0](x, 0, 0) + fns[1](x, 0, 0); }\n\
        int spec_reads(const char *a, const char *b) { return strcasecmp(a, b) + strcasecmp(b, a); }\n";
    let (dir, summary) = emit_fixture("order3", src).expect("emission runs");
    let status = std::fs::read_to_string(dir.join("lean/status.json")).expect("status written");
    let _ = std::fs::remove_dir_all(dir);
    let line = |f: &str| {
        summary
            .lines()
            .find(|l| l.contains(&format!(" {f}: ")))
            .unwrap_or("")
            .to_owned()
    };
    for f in ["members", "alloc_beside_read", "two_allocs", "spec_reads"] {
        assert!(line(f).contains(": emitted"), "{f}: {}", line(f));
    }
    for f in [
        "same_member",
        "union_members",
        "two_pointers",
        "alloc_beside_write",
        "writer_behind_pointer",
    ] {
        assert!(
            line(f).contains("not emitted") && line(f).contains("sequence"),
            "{f}: {}",
            line(f)
        );
    }
    let rows: serde_json::Value = serde_json::from_str(&status).expect("status is JSON");
    let tags = |f: &str| -> Vec<String> {
        rows.as_array()
            .into_iter()
            .flatten()
            .find(|r| r["function"] == f)
            .and_then(|r| r["assumptions"].as_array())
            .into_iter()
            .flatten()
            .filter_map(|a| a.as_str()?.split(':').next().map(str::to_owned))
            .collect()
    };
    assert!(
        tags("two_allocs").contains(&"block-numbering".to_owned()),
        "{:?}",
        tags("two_allocs")
    );
    assert!(!tags("alloc_beside_read").contains(&"block-numbering".to_owned()));
    assert!(
        tags("spec_reads").contains(&"external-reads".to_owned()),
        "{:?}",
        tags("spec_reads")
    );
    assert!(!tags("members").contains(&"external-reads".to_owned()));
}

#[test]
fn takes_adjacency_only_where_the_layout_may_decide() {
    let src = "#include <stddef.h>\n\
        int same(const int *p, const int *q) { return p == q; }\n\
        int differ(const int *p, const int *q) { return p != q; }\n\
        int caller(const int *p) { return same(p, p + 1); }\n\
        int null_left(const int *p) { return NULL == p; }\n\
        int null_right(const int *p) { return p != 0; }\n\
        int ordered(const int *p, const int *q) { return p < q; }\n";
    let (dir, _) = emit_fixture("adjacency", src).expect("emission runs");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let status = std::fs::read_to_string(dir.join("lean/status.json")).expect("status written");
    let _ = std::fs::remove_dir_all(dir);
    for f in ["same", "differ", "caller"] {
        assert!(
            module.contains(&format!("def {f} [Adjacency] (fuel : Nat)")),
            "{f}: {module}"
        );
    }
    for f in ["null_left", "null_right", "ordered"] {
        assert!(
            module.contains(&format!("def {f} (fuel : Nat)")),
            "{f}: {module}"
        );
    }
    assert!(
        module.contains("Ptr.isNull p_v") || module.contains("Ptr.isNull p"),
        "{module}"
    );
    let rows: serde_json::Value = serde_json::from_str(&status).expect("status is JSON");
    let takes = |f: &str| {
        rows.as_array()
            .into_iter()
            .flatten()
            .find(|r| r["function"] == f)
            .and_then(|r| r["adjacency"].as_bool())
    };
    assert_eq!(takes("caller"), Some(true));
    assert_eq!(takes("null_left"), Some(false));
}

#[test]
fn a_call_through_a_pointer_takes_the_class_of_its_type() {
    let src = "int twice(int x) { return 2 * x; }\nint (*pick(int k))(int) { return k ? twice : 0; }\n\
        long f(long (*cb)(void *, char *, unsigned long), void *c, char *b) { return cb(c, b, 4); }\n\
        int g(int k) { return pick(k)(3); }\n";
    let (dir, summary) = emit_fixture("pointer", src).expect("emission runs");
    let externals =
        std::fs::read_to_string(dir.join("lean/Fix/Externals.lean")).expect("externals written");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let _ = std::fs::remove_dir_all(dir);
    assert!(
        summary.contains(" f: emitted") && summary.contains(" g: emitted"),
        "{summary}"
    );
    assert!(
        externals.contains(
            "/-- Calls through a pointer of C type `long(*)(void*,char*,unsigned_long)` to a \
             function the selection does not define: the pointer, then the call's arguments. -/\n\
             class Ext.«long(*)(void*,char*,unsigned_long)» where\n  call : Ptr → Ptr → Ptr → U64 → M I64"
        ),
        "{externals}"
    );
    assert!(
        module.contains("def f [Ext.«long(*)(void*,char*,unsigned_long)»] (fuel : Nat)"),
        "{module}"
    );
    assert!(
        module.contains("| _ => Ext.«long(*)(void*,char*,unsigned_long)».call cb_v c_v b_v"),
        "{module}"
    );
    // A known function of the type keeps its own arm before the class's.
    assert!(
        module.contains("| Ptr.fn \"twice\" => Fidelity_c.twice fuel")
            && module.contains("| _ => Ext.«int(*)(int)».call"),
        "{module}"
    );
}

#[test]
fn refuses_backward_goto() {
    let src = "int f(int n) { int i = 0; again: i++; if (i < n) goto again; return i; }\n";
    let line = refusal_of("goto", src, "f");
    assert!(
        line.contains("not emitted") && line.contains("goto"),
        "{line}"
    );
}

#[test]
fn unemitted_callee_becomes_a_parameter() {
    let src = "int v(int n) { again: n--; if (n > 0) goto again; return n; }\nint f(void) { return v(1); }\nint puts(const char *);\nint g(void) { return puts(\"x\"); }\nint printf(const char *, ...);\nint h(void) { return printf(\"%d\", 1); }\n";
    let (dir, summary) = emit_fixture("param", src).expect("emission runs");
    let externals =
        std::fs::read_to_string(dir.join("lean/Fix/Externals.lean")).expect("externals written");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let _ = std::fs::remove_dir_all(dir);
    assert!(
        summary.contains(" f: emitted") && summary.contains(" g: emitted"),
        "{summary}"
    );
    assert!(
        externals.contains("class Ext.puts where\n  call : Ptr → M I32"),
        "{externals}"
    );
    assert!(
        externals.contains("class Ext.v where\n  call : I32 → M I32"),
        "{externals}"
    );
    assert!(
        externals.contains("class Ext.printf where\n  call : Ptr → List VArg → M I32"),
        "{externals}"
    );
    assert!(
        module.contains("Ext.printf.call Statics.str_1 [(VArg.sint \"int\" (1 : I32))]"),
        "{module}"
    );
    assert!(
        module.contains("def g [Ext.puts] (fuel : Nat) : M I32"),
        "{module}"
    );
}

#[test]
fn a_call_through_a_pointer_reaches_only_functions_of_a_compatible_type() {
    // Both take a pointer and return an `int`, so their Lean types are
    // the same; C calls `via_void` through an `int (*)(int *)` only with
    // undefined behaviour.
    let src = "static int via_int(int *p) { return *p + 1; }\nstatic int via_void(void *p) { return p != 0; }\nint (*keep)(void *) = via_void;\nint call(int (*f)(int *), int *x) { return f(x); }\nint take(int *x) { return call(via_int, x); }\n";
    let (dir, summary) = emit_fixture("by_type", src).expect("emission runs");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let _ = std::fs::remove_dir_all(dir);
    assert!(summary.contains(" call: emitted"), "{summary}");
    let call = module
        .split("def call")
        .nth(1)
        .and_then(|r| r.split("\ndef ").next())
        .unwrap_or("");
    assert!(call.contains("Ptr.fn \"Fidelity_c.via_int\""), "{module}");
    assert!(!call.contains("via_void"), "{module}");
}

#[test]
fn a_constant_condition_leaves_no_branch_in_a_static_initialiser() {
    let src = "static const int t[] = { 32 + (0 && ((char *)0 + 32 != 0)), 1 ? 7 : 9, 0 || 3 };\nint f(int i) { return t[i]; }\nint g(int i) { return i && (i ? 2 : 3); }\n";
    let (dir, summary) = emit_fixture("fold", src).expect("emission runs");
    let statics =
        std::fs::read_to_string(dir.join("lean/Fix/Statics.lean")).expect("statics written");
    let module =
        std::fs::read_to_string(dir.join("lean/Fix/Fidelity_c.lean")).expect("module written");
    let _ = std::fs::remove_dir_all(dir);
    assert!(summary.contains(" f: emitted"), "{summary}");
    let init = statics.split_once("def init").map_or("", |(_, rest)| rest);
    assert!(!init.contains("if "), "{statics}");
    assert!(!init.contains("let mut"), "{statics}");
    assert!(module.contains("if "), "{module}");
}

/// Emits the C files `files` (name and text) as `Fix`, the last `beside`
/// of them given beside the others, and returns the project's
/// `Statics.lean` and the module of the first file. `side.c:a,b` takes only
/// `a` and `b` of a file.
fn emit_files(tag: &str, files: &[(&str, &str)], beside: usize) -> (String, String) {
    let dir = std::env::temp_dir().join(format!("achates-emit-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("fixture directory");
    let mut db = Vec::new();
    for (name, text) in files {
        let name = name.split(':').next().unwrap_or(name);
        std::fs::write(dir.join(name), text).expect("fixture written");
        db.push(format!(
            r#"{{"directory": "{}", "file": "{name}", "command": "cc -std=c11 -O1 -c {name}"}}"#,
            dir.display()
        ));
    }
    std::fs::write(
        dir.join("compile_commands.json"),
        format!("[{}]", db.join(",")),
    )
    .expect("database written");
    let entries = compdb::load(&dir.join("compile_commands.json")).expect("database");
    let mut picked = Vec::new();
    for (name, _) in files {
        let name = [(*name).to_owned()];
        picked.extend(compdb::select_all(&entries, &name).expect("file selected"));
    }
    let given: Vec<PathBuf> = picked
        .iter()
        .skip(files.len() - beside)
        .map(|e| e.path.clone())
        .collect();
    let opts = Options {
        out: dir.join("lean"),
        name: "Fix".into(),
        runtime: Path::new(env!("CARGO_MANIFEST_DIR")).join("lean"),
    };
    let picked: Vec<&compdb::Entry> = picked.iter().collect();
    emit::run(&picked, &given, &opts).expect("emission runs");
    let read = |p: &str| std::fs::read_to_string(dir.join("lean/Fix").join(p)).expect(p);
    let out = (read("Statics.lean"), read("Main_c.lean"));
    let _ = std::fs::remove_dir_all(dir);
    out
}

#[test]
fn a_file_given_beside_numbers_its_objects_after_the_selection() {
    let main = "const char *m(int i) { return i ? \"one\" : \"two\"; }\n";
    let side = "static const int table[2] = {1, 2};\nconst char *s(int i) { return table[i] ? \"three\" : \"one\"; }\n";
    let (alone, module) = emit_files("alone", &[("main.c", main)], 0);
    let (with, module_with) = emit_files("beside", &[("main.c", main), ("side.c", side)], 1);
    let (plain, module_plain) = emit_files("plain", &[("main.c", main), ("side.c", side)], 0);
    assert_eq!(module, module_with);
    let objects = |s: &str| -> Vec<String> {
        s.lines()
            .filter(|l| l.starts_with("def str_") || l.starts_with("def g_"))
            .map(str::to_owned)
            .collect()
    };
    let (mine, all) = (objects(&alone), objects(&with));
    assert_eq!(all.get(..mine.len()), Some(mine.as_slice()), "{with}");
    assert!(
        all.iter()
            .any(|l| l.contains("table") && l.ends_with(".obj 2 0")),
        "{with}"
    );
    assert!(all.iter().any(|l| l.ends_with(".obj 3 0")), "{with}");
    assert_ne!(module, module_plain, "{plain}");
}

/// Only a part of `side.c` is taken, and the value of `size` needs an answer
/// from clang. That of `at` cannot be emitted: a function that reads it
/// must not find zeros there.
#[test]
fn an_object_given_beside_has_its_value_or_is_opaque() {
    let main = "extern const unsigned long size;\nextern const long at;\n\
                long m(int i) { return i ? (long)size : at; }\n";
    let side = "const unsigned long size = sizeof(short);\nconst long at = (long)1.5L;\n";
    let files = [("main.c", main), ("side.c:size,at", side)];
    let (statics, module) = emit_files("value", &files, 1);
    assert!(module.contains("Statics.g_at"), "{module}");
    let id = |name: &str| -> String {
        let (_, rest) = statics
            .split_once(&format!("def {name} : Ptr := .obj "))
            .expect(name);
        rest.chars().take_while(char::is_ascii_digit).collect()
    };
    assert!(
        statics.contains(&format!("  Mem.allocStatic {} 8 8\n", id("g_size"))),
        "{statics}"
    );
    assert!(
        statics.contains("  Mem.store Statics.g_size (2 : U64)\n"),
        "{statics}"
    );
    assert!(
        statics.contains(&format!("  Mem.allocOpaque {} 8 8\n", id("g_at"))),
        "{statics}"
    );
}

#[test]
fn an_object_of_a_file_given_beside_has_its_value() {
    let main = "extern int *const quiet;\nextern int loud;\n\
                int m(int i) { return i ? quiet == 0 : loud; }\n";
    let side = "int *const quiet = 0;\nint loud = 7;\nint other(void) { return loud; }\n";
    let (alone, _) = emit_files("object-alone", &[("main.c", main)], 0);
    assert!(alone.contains("def x_quiet : "), "{alone}");
    let files = [("main.c", main), ("side.c:quiet", side)];
    let (with, module) = emit_files("object", &files, 1);
    // The object asked for is one of the program's, and no other of the file.
    assert!(!with.contains("def x_quiet : "), "{with}");
    assert!(with.contains("def g_quiet : "), "{with}");
    assert!(with.contains("def x_loud : "), "{with}");
    assert!(module.contains("Statics.g_quiet"), "{module}");
}
