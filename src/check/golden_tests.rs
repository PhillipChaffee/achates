//! What `check` generates for the fixtures before anything is built, as
//! committed in `tests/fixtures/golden/check-*`: the Lean driver, the C
//! harness, the first inputs and the planted bugs of each function, and why
//! a function cannot be checked.
//!
//! `tests` and `stream_tests` build and run them; this notices any change.

#![expect(
    clippy::unwrap_used,
    reason = "a test that meets a surprise should fail there"
)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;

use super::format::Kind;
use super::harness::Driven;
use super::input::{Dictionary, Gen};
use super::shape::{Field, Shape};
use super::supply::Supply;
use super::terminal;
use super::{Options, Target, harness, mutate, names, plan_all};
use crate::emit;
use crate::golden_tests::{self as golden, Group};
use crate::types::{FloatKind, IntKind, IntType};

/// The inputs and the planted bugs of `t`.
fn cases_and_mutants(t: &Target<'_>, opts: &Options) -> String {
    let mut out = String::new();
    let mut generator = Gen::new(opts.seed, &t.row.key, &t.dict);
    for _ in 0..opts.count {
        writeln!(out, "{}", generator.case(&t.plan.params)).unwrap();
    }
    for r in &t.regions {
        let src = std::fs::read_to_string(&r.file).unwrap();
        let (candidates, picked) =
            mutate::mutants(&src, r.first_line, r.lines, opts.mutants, opts.seed);
        writeln!(out, "{r:?}: {candidates}").unwrap();
        for m in picked {
            let line = m.source.lines().nth(m.line - 1).unwrap();
            writeln!(
                out,
                "{}:{} {} `{}` -> `{}`: {}",
                m.line,
                m.column,
                m.operator,
                m.before,
                m.after,
                line.trim()
            )
            .unwrap();
        }
    }
    out
}

fn generated(name: &str, group: Group, given: &[&str]) {
    let entries = golden::entries(group);
    let picked: Vec<_> = entries.iter().collect();
    let opts = Options {
        name: "Fix".into(),
        runtime: golden::root().join("lean"),
        work: PathBuf::new(),
        functions: Vec::new(),
        count: 40,
        seed: 1,
        mutants: 1000,
        jobs: 1,
        cflags_file: None,
        link_file: None,
        given: entries
            .iter()
            .map(|e| e.path.clone())
            .filter(|p| given.iter().any(|g| p.ends_with(g)))
            .collect(),
    };
    let a = emit::analyse(&picked, &[]).unwrap();
    let mut supply = Supply::default();
    let mut results = BTreeMap::new();
    let targets = plan_all(&picked, &opts, &a, &mut supply, &mut results).unwrap();

    let mut now = BTreeMap::new();
    now.insert("Instances.lean".into(), supply.instances(&opts.name, &a));
    let modules: Vec<Driven> = targets.iter().map(Target::driven).collect();
    now.insert(
        "Main.lean".into(),
        harness::lean_main(&opts.name, &modules, &terminal::streams(&a)),
    );
    let mut refused = String::new();
    for (key, r) in &results {
        writeln!(refused, "{key}: {:?} {:?}", r.status, r.reasons).unwrap();
    }
    now.insert("refused.txt".into(), refused);
    for t in &targets {
        let lean_name = format!("Fix.{}.{}", t.row.module, names::ident(&t.row.name));
        now.insert(
            format!("{}.lean", t.module).into(),
            harness::lean_module(
                &opts.name,
                &t.module,
                &lean_name,
                &t.plan,
                true,
                t.row.res.adjacency,
            ),
        );
        let includes = [t.def_file.display().to_string()];
        now.insert(
            format!("{}.c", t.module).into(),
            harness::c_harness(&includes, &t.row.name, &t.plan),
        );
        let about = format!(
            "{} via {:?}, {:?}, {:?}\n{}",
            t.id,
            t.via,
            t.needs,
            t.cflags,
            cases_and_mutants(t, &opts)
        );
        now.insert(format!("{}.txt", t.module).into(), about);
    }
    golden::compare(name, now);
}

#[test]
fn functions() {
    generated("check-check", golden::CHECK, &[]);
}

#[test]
fn shapes() {
    generated("check-shapes", golden::SHAPES, &[]);
}

#[test]
fn records() {
    generated("check-heap", golden::HEAP, &[]);
}

#[test]
fn streams() {
    generated("check-stream", golden::STREAM, &[]);
}

#[test]
fn streams_of_another_file() {
    generated("check-through", golden::THROUGH, &[]);
    generated("check-through-given", golden::THROUGH, &["window.c"]);
}

/// The inputs made for a parameter of each kind, whatever function takes it.
#[test]
fn inputs() {
    let int = |bits, signed| Shape::Int {
        ty: IntType {
            kind: IntKind::Int,
            bits,
            signed,
        },
        c_type: String::new(),
    };
    let one = |shape: Shape| vec![("x".to_owned(), shape)];
    let member = |name: &str, shape| Field {
        name: name.into(),
        offset: 0,
        size: 0,
        shape,
    };
    let listed = Shape::Struct {
        c_type: String::new(),
        size: 0,
        align: 0,
        fields: vec![
            member("before", int(32, true)),
            member(
                "texts",
                Shape::List {
                    elem: Box::new(Shape::CStr),
                },
            ),
            member("num_texts", int(32, true)),
            member("current", int(32, true)),
        ],
    };
    let ints = [8, 16, 32, 64, 128]
        .into_iter()
        .flat_map(|bits| [(bits, false), (bits, true)])
        .map(|(bits, signed)| (format!("int-{bits}-{signed}"), one(int(bits, signed))));
    let texts = [one(Shape::Bstr), one(Shape::Bstr), one(Shape::CStr)].concat();
    let others = [
        ("float".into(), one(Shape::Float(FloatKind::Float))),
        ("double".into(), one(Shape::Float(FloatKind::Double))),
        ("texts".into(), texts),
        ("list".into(), one(listed)),
        ("printf".into(), one(Shape::Format(Kind::Printf))),
        ("scanf".into(), one(Shape::Format(Kind::Scanf))),
        (
            "room".into(),
            [one(Shape::Bytes), one(int(64, false))].concat(),
        ),
    ];
    let dict = Dictionary {
        strings: vec![b"word".to_vec()],
        ints: vec![1000, -7],
    };
    let now = ints
        .chain(others)
        .map(|(name, params): (String, Vec<(String, Shape)>)| {
            let mut generator = Gen::new(1, &name, &dict);
            let cases: Vec<String> = (0..100).map(|_| generator.case(&params) + "\n").collect();
            (format!("{name}.txt").into(), cases.concat())
        });
    golden::compare("check-inputs", now.collect());
}
